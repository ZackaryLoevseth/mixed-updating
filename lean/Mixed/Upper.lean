import Mixed.Lower

/-!
Upper bounds for the absorption time at equal fitness from stationary weights.
-/

open Finset
open scoped ENNReal

namespace Mixed

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {lam : ℝ}
  {w : V → ℝ}

/-- The weights `w` are stationary for the line. -/
def Stationary (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ) (w : V → ℝ) : Prop :=
  ∀ f : V → ℝ, ∑ x, w x * line G lam f x = ∑ x, w x * f x

theorem Balanced.stationary (h : Balanced G lam w) : Stationary G lam w := sum_line h

theorem Stationary.sum_zero (h : Stationary G lam w) (f : V → ℝ) :
    ∑ u, ∑ v, rate G lam u v * (w v * (f u - f v)) = 0 := by
  have h1 := h f
  simp_rw [line_apply, mul_add, sum_add_distrib, mul_sum] at h1
  rw [sum_comm]
  have h2 : ∑ v, ∑ u, rate G lam u v * (w v * (f u - f v)) =
      ∑ x, ∑ u, w x * (rate G lam u x * (f u - f x)) :=
    sum_congr rfl fun v _ => sum_congr rfl fun u _ => by ring
  rw [h2]
  linarith

theorem sum_replace (w : V → ℝ) (X : Finset V) (u v : V) :
    ∑ x, w x * ind (replace X u v) x = ∑ x, w x * ind X x + w v * (ind X u - ind X v) := by
  have h : ∀ x, w x * ind (replace X u v) x =
      w x * ind X x + if x = v then w v * (ind X u - ind X v) else 0 := by
    intro x
    rw [ind_replace]
    split_ifs with h
    · subst h
      ring
    · ring
  simp_rw [h, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]

/-- **One step of the squared martingale.**  With stationary weights of total weight one, the function
`w(X)(1 - w(X))` drops by the mean square change of `w(X)`. -/
theorem op_quadratic [Nonempty V] (hd : ∀ u, 0 < G.degree u) (hs : Stationary G lam w)
    (X : Finset V) :
    op G lam 1 (fun X => (∑ x, w x * ind X x) * (1 - ∑ x, w x * ind X x)) X +
      ∑ u, ∑ v, rate G lam u v * (w v * (ind X u - ind X v)) ^ 2 =
        (∑ x, w x * ind X x) * (1 - ∑ x, w x * ind X x) := by
  rw [op_neutral]
  have h0 := hs.sum_zero (ind X)
  have h1 := sum_rate (lam := lam) hd
  generalize hm : ∑ x, w x * ind X x = m
  have h2 : ∀ u v, rate G lam u v * ((∑ x, w x * ind (replace X u v) x) *
      (1 - ∑ x, w x * ind (replace X u v) x)) + rate G lam u v * (w v * (ind X u - ind X v)) ^ 2 =
      m * (1 - m) * rate G lam u v +
        (1 - 2 * m) * (rate G lam u v * (w v * (ind X u - ind X v))) := by
    intro u v
    rw [sum_replace, hm]
    ring
  rw [← sum_add_distrib]
  simp_rw [← sum_add_distrib, h2, sum_add_distrib, ← mul_sum]
  rw [h0, h1]
  ring

/-- In a connected graph some edge joins `X` to its complement. -/
theorem exists_boundary (hc : G.Connected) {X : Finset V} (h0 : X ≠ ∅) (h1 : X ≠ univ) :
    ∃ a ∈ X, ∃ b ∉ X, G.Adj a b := by
  obtain ⟨a, ha⟩ := nonempty_iff_ne_empty.2 h0
  obtain ⟨b, hb⟩ : ∃ b, b ∉ X := by
    by_contra h
    push Not at h
    exact h1 (eq_univ_iff_forall.2 h)
  obtain ⟨p⟩ := hc.preconnected a b
  obtain ⟨d, _, h3, h4⟩ := p.exists_boundary_dart (X : Set V) (by simpa using ha) (by simpa using hb)
  exact ⟨d.fst, by simpa using h3, d.snd, by simpa using h4, d.adj⟩

theorem degree_le_card (u : V) : (G.degree u : ℝ) ≤ Fintype.card V - 1 := by
  have h := G.degree_lt_card_verts u
  have : G.degree u + 1 ≤ Fintype.card V := h
  have h2 : ((G.degree u + 1 : ℕ) : ℝ) ≤ Fintype.card V := by exact_mod_cast this
  push_cast at h2
  linarith

theorem degree_pos_of_connected [Nontrivial V] (hc : G.Connected) (u : V) : 0 < G.degree u :=
  hc.preconnected.degree_pos_of_nontrivial u

/-- **The absorption time is at most `N(N-1)/(8 p²)`** when the stationary weights are at least `p`. -/
theorem absorptionTime_le_of_stationary [Nontrivial V] (hc : G.Connected) (h0 : 0 ≤ lam)
    (h1 : lam ≤ 1) (hs : Stationary G lam w) (hsum : ∑ x, w x = 1) {p : ℝ} (hp : 0 < p)
    (hpw : ∀ v, p ≤ w v) (X : Finset V) :
    absorptionTime G lam 1 X ≤
      ENNReal.ofReal (Fintype.card V * (Fintype.card V - 1) / (8 * p ^ 2)) := by
  have hd := degree_pos_of_connected hc
  have hN : (1 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.one_lt_card
  have hw : ∀ v, 0 < w v := fun v => hp.trans_le (hpw v)
  set N : ℝ := (Fintype.card V : ℝ) with hNdef
  have hN1 : 0 < N - 1 := by linarith
  set ψ : Finset V → ℝ := fun X => (∑ x, w x * ind X x) * (1 - ∑ x, w x * ind X x) with hψ
  have hm0 : ∀ X : Finset V, 0 ≤ ∑ x, w x * ind X x := fun X =>
    sum_nonneg fun x _ => mul_nonneg (hw x).le (ind_nonneg X x)
  have hm1 : ∀ X : Finset V, ∑ x, w x * ind X x ≤ 1 := fun X => by
    rw [← hsum]
    exact sum_le_sum fun x _ => mul_le_of_le_one_right (hw x).le (ind_le_one X x)
  have hψ0 : ∀ X, 0 ≤ ψ X := fun X => mul_nonneg (hm0 X) (by linarith [hm1 X])
  have hψ1 : ∀ X, ψ X ≤ 1 / 4 := fun X => by
    simp only [hψ]
    nlinarith [sq_nonneg (∑ x, w x * ind X x - 1 / 2)]
  have hdrop : ∀ X, op G lam 1 ψ X + 2 * p ^ 2 / (N * (N - 1)) * undecided X ≤ ψ X := by
    intro X
    have h2 := op_quadratic hd hs X
    have h3 : 2 * p ^ 2 / (N * (N - 1)) * undecided X ≤
        ∑ u, ∑ v, rate G lam u v * (w v * (ind X u - ind X v)) ^ 2 := by
      have hnn : ∀ u v, 0 ≤ rate G lam u v * (w v * (ind X u - ind X v)) ^ 2 := fun u v =>
        mul_nonneg (rate_nonneg h0 h1 u v) (sq_nonneg _)
      unfold undecided
      split_ifs with h
      · rw [mul_zero]
        exact sum_nonneg fun u _ => sum_nonneg fun v _ => hnn u v
      · push Not at h
        obtain ⟨a, ha, b, hb, hab⟩ := exists_boundary hc h.1.ne_empty h.2
        have hne : a ≠ b := hab.ne
        have h4 : rate G lam a b * (w b * (ind X a - ind X b)) ^ 2 +
            rate G lam b a * (w a * (ind X b - ind X a)) ^ 2 ≤
            ∑ u, ∑ v, rate G lam u v * (w v * (ind X u - ind X v)) ^ 2 := by
          have h5 : ∀ u, 0 ≤ ∑ v, rate G lam u v * (w v * (ind X u - ind X v)) ^ 2 := fun u =>
            sum_nonneg fun v _ => hnn u v
          have h6 := single_le_sum (f := fun v => rate G lam a v * (w v * (ind X a - ind X v)) ^ 2)
            (fun v _ => hnn a v) (mem_univ b)
          have h7 := single_le_sum (f := fun v => rate G lam b v * (w v * (ind X b - ind X v)) ^ 2)
            (fun v _ => hnn b v) (mem_univ a)
          have h8 := sum_le_sum_of_subset_of_nonneg (subset_univ ({a, b} : Finset V))
            (f := fun u => ∑ v, rate G lam u v * (w v * (ind X u - ind X v)) ^ 2)
            (fun u _ _ => h5 u)
          rw [sum_pair hne] at h8
          linarith
        refine le_trans ?_ h4
        rw [ind_of_mem ha, ind_of_notMem hb, mul_one]
        have hab' := hab.symm
        have e : rate G lam a b + rate G lam b a =
            (1 / (G.degree a : ℝ) + 1 / (G.degree b : ℝ)) / N := by
          unfold rate
          rw [ite_eq_left hab, ite_eq_left hab']
          ring
        have hda : 1 / (N - 1) ≤ 1 / (G.degree a : ℝ) :=
          one_div_le_one_div_of_le (by exact_mod_cast hd a) (degree_le_card a)
        have hdb : 1 / (N - 1) ≤ 1 / (G.degree b : ℝ) :=
          one_div_le_one_div_of_le (by exact_mod_cast hd b) (degree_le_card b)
        have h9 : 2 / (N * (N - 1)) ≤ rate G lam a b + rate G lam b a := by
          rw [e, le_div_iff₀ (by linarith)]
          have : 2 / (N * (N - 1)) * N = 1 / (N - 1) + 1 / (N - 1) := by
            field_simp
            norm_num
          rw [this]
          exact add_le_add hda hdb
        have hpa : p ^ 2 ≤ w a ^ 2 := pow_le_pow_left₀ hp.le (hpw a) 2
        have hpb : p ^ 2 ≤ w b ^ 2 := pow_le_pow_left₀ hp.le (hpw b) 2
        have hr1 := rate_nonneg (G := G) h0 h1 a b
        have hr2 := rate_nonneg (G := G) h0 h1 b a
        calc 2 * p ^ 2 / (N * (N - 1)) = 2 / (N * (N - 1)) * p ^ 2 := by ring
          _ ≤ (rate G lam a b + rate G lam b a) * p ^ 2 :=
              mul_le_mul_of_nonneg_right h9 (sq_nonneg p)
          _ ≤ rate G lam a b * w b ^ 2 + rate G lam b a * w a ^ 2 := by nlinarith
          _ = _ := by ring
    linarith
  have hcpos : 0 < 2 * p ^ 2 / (N * (N - 1)) := by positivity
  refine (absorptionTime_le hd h0 h1 one_pos hψ0 hcpos hdrop X).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [div_le_iff₀ hcpos]
  have e : N * (N - 1) / (8 * p ^ 2) * (2 * p ^ 2 / (N * (N - 1))) = 1 / 4 := by
    field_simp
    norm_num
  rw [e]
  exact hψ1 X

/-! ### The mixes one half, one and zero -/

omit [DecidableEq V] in
theorem card_real_pos [Nonempty V] : (0 : ℝ) < Fintype.card V := by
  exact_mod_cast Fintype.card_pos

/-- **At `λ = 1/2` the absorption time is at most `N⁴/8`.** -/
theorem absorptionTime_half [Nontrivial V] (hc : G.Connected) (X : Finset V) :
    absorptionTime G (1 / 2) 1 X ≤ ENNReal.ofReal ((Fintype.card V : ℝ) ^ 4 / 8) := by
  have hN := card_real_pos (V := V)
  have hb : Balanced G (1 / 2) fun _ : V => (Fintype.card V : ℝ)⁻¹ := by
    intro x u
    unfold rate
    by_cases h : G.Adj x u
    · rw [ite_eq_left h, ite_eq_left h.symm]
      ring
    · rw [ite_eq_right h, ite_eq_right fun h2 => h h2.symm]
  refine (absorptionTime_le_of_stationary hc (by norm_num) (by norm_num) hb.stationary ?_
    (p := (Fintype.card V : ℝ)⁻¹) (by positivity) (fun _ => le_rfl) X).trans
    (ENNReal.ofReal_le_ofReal ?_)
  · rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ hN.ne']
  · generalize (Fintype.card V : ℝ) = N at *
    have e : N * (N - 1) / (8 * N⁻¹ ^ 2) = N ^ 3 * (N - 1) / 8 := by
      field_simp
    rw [e]
    have : 0 < N ^ 3 := by positivity
    nlinarith

theorem absorptionTime_ends [Nontrivial V] (hc : G.Connected) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    {c : V → ℝ} (hb : Balanced G lam c) {a b : ℝ} (ha : 0 < a) (hca : ∀ v, a ≤ c v)
    (hcb : ∀ v, c v ≤ b) (hab : b / a ≤ Fintype.card V - 1) (X : Finset V) :
    absorptionTime G lam 1 X ≤ ENNReal.ofReal ((Fintype.card V : ℝ) ^ 6 / 8) := by
  have hN : (1 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.one_lt_card
  have hpos : ∀ v, 0 < c v := fun v => ha.trans_le (hca v)
  have hS : 0 < ∑ v, c v := sum_pos (fun v _ => hpos v) univ_nonempty
  have hS2 : ∑ v, c v ≤ Fintype.card V * b := by
    refine (sum_le_sum fun v _ => hcb v).trans ?_
    rw [sum_const, card_univ, nsmul_eq_mul]
  have hbal : Balanced G lam fun v => c v / ∑ v, c v := by
    intro x u
    have := hb x u
    dsimp only
    rw [div_mul_eq_mul_div, this, div_mul_eq_mul_div]
  have hbpos : 0 < b := by
    obtain ⟨v⟩ := (inferInstance : Nonempty V)
    exact (hpos v).trans_le (hcb v)
  generalize hNe : (Fintype.card V : ℝ) = N at *
  have hN1 : 0 < N - 1 := by linarith
  refine (absorptionTime_le_of_stationary hc h0 h1 hbal.stationary ?_
    (p := 1 / (N * (N - 1))) (by positivity) (fun v => ?_) X).trans (ENNReal.ofReal_le_ofReal ?_)
  · rw [← sum_div, div_self hS.ne']
  · rw [div_le_div_iff₀ (by positivity) hS, one_mul]
    have h2 : b ≤ (N - 1) * a := by rwa [div_le_iff₀ ha] at hab
    calc ∑ v, c v ≤ N * b := hS2
      _ ≤ N * ((N - 1) * a) := mul_le_mul_of_nonneg_left h2 (by linarith)
      _ = a * (N * (N - 1)) := by ring
      _ ≤ c v * (N * (N - 1)) := mul_le_mul_of_nonneg_right (hca v) (by positivity)
  · rw [hNe]
    have e : N * (N - 1) / (8 * (1 / (N * (N - 1))) ^ 2) = N ^ 3 * (N - 1) ^ 3 / 8 := by
      field_simp
    rw [e]
    have h2 : (N - 1) ^ 3 ≤ N ^ 3 := pow_le_pow_left₀ hN1.le (by linarith) 3
    have h3 : 0 < N ^ 3 := by positivity
    have h4 : N ^ 3 * (N - 1) ^ 3 ≤ N ^ 3 * N ^ 3 := mul_le_mul_of_nonneg_left h2 h3.le
    have h5 : N ^ 3 * N ^ 3 = N ^ 6 := by ring
    linarith

/-- **Birth-death updating (`λ = 1`): the absorption time is at most `N⁶/8`.** -/
theorem absorptionTime_one [Nontrivial V] (hc : G.Connected) (X : Finset V) :
    absorptionTime G 1 1 X ≤ ENNReal.ofReal ((Fintype.card V : ℝ) ^ 6 / 8) := by
  have hd := degree_pos_of_connected hc
  have hN : (1 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.one_lt_card
  have hN1 : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by linarith
  refine absorptionTime_ends hc zero_le_one le_rfl (c := fun v => (G.degree v : ℝ)⁻¹)
    (a := ((Fintype.card V : ℝ) - 1)⁻¹) (b := 1) ?_ (by positivity) (fun v => ?_) (fun v => ?_) ?_ X
  · intro x u
    unfold rate
    by_cases h : G.Adj x u
    · rw [ite_eq_left h, ite_eq_left h.symm]
      ring
    · rw [ite_eq_right h, ite_eq_right fun h2 => h h2.symm, mul_zero, mul_zero]
  · exact inv_anti₀ (by exact_mod_cast hd v) (degree_le_card v)
  · exact inv_le_one_of_one_le₀ (by exact_mod_cast hd v)
  · rw [div_inv_eq_mul, one_mul]

/-- **Death-birth updating (`λ = 0`): the absorption time is at most `N⁶/8`.** -/
theorem absorptionTime_zero [Nontrivial V] (hc : G.Connected) (X : Finset V) :
    absorptionTime G 0 1 X ≤ ENNReal.ofReal ((Fintype.card V : ℝ) ^ 6 / 8) := by
  have hd := degree_pos_of_connected hc
  refine absorptionTime_ends hc le_rfl zero_le_one (c := fun v => (G.degree v : ℝ))
    (a := 1) (b := (Fintype.card V : ℝ) - 1) ?_ one_pos (fun v => ?_) (fun v => degree_le_card v)
    (by rw [div_one]) X
  · intro x u
    have hx : (G.degree x : ℝ) ≠ 0 := by exact_mod_cast (hd x).ne'
    have hu : (G.degree u : ℝ) ≠ 0 := by exact_mod_cast (hd u).ne'
    unfold rate
    by_cases h : G.Adj x u
    · rw [ite_eq_left h, ite_eq_left h.symm]
      field_simp
      ring
    · rw [ite_eq_right h, ite_eq_right fun h2 => h h2.symm, mul_zero, mul_zero]
  · exact_mod_cast hd v

end Mixed
