import Mixed.Perturb
import Mixed.Stationary

/-!
On a single graph, fitness close enough to 1 behaves as expected: the fixation probability grows
with the fitness and with the set of mutants.
-/

open Finset Filter
open scoped Topology

namespace Mixed

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {lam T : ℝ} {w : V → ℝ}

/-- Every connected graph is absorbed in finite mean time at equal fitness. -/
theorem exists_fast [Nontrivial V] (hc : G.Connected) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    ∃ T : ℝ, Fast G lam T := by
  have hd := degree_pos_of_connected hc
  obtain ⟨C, hC0, hC⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ X, absorptionTime G lam 1 X ≤ ENNReal.ofReal C :=
    ⟨_, by positivity, fun X => absorptionTime_le_exp hc h0 h1 X⟩
  refine ⟨C, fun X n => ?_⟩
  have h2 := hC X
  rw [absorptionTime_eq hd h0 h1 one_pos] at h2
  have h3 := (ENNReal.sum_le_tsum (range n)).trans h2
  rw [← ENNReal.ofReal_sum_of_nonneg fun t _ => alive_nonneg h0 h1 one_pos t X] at h3
  exact (ENNReal.ofReal_le_ofReal_iff hC0).1 h3

/-! ### The step between two values of the fitness -/

theorem frac_bounds₂ {n m x s s' : ℝ} (hn : 0 < n) (hm0 : 0 ≤ m) (hm1 : m ≤ n) (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ s') :
    |(1 + s' * x) / (n + s' * m) - (1 + s * x) / (n + s * m)| ≤ (s' - s) * (1 / n) ∧
      |(1 + s' * x) / (n + s' * m) - (1 + s * x) / (n + s * m) - (s' - s) * ((x - m / n) / n)| ≤
        (s' - s) * (s + s') * (1 / n) := by
  have hs0' : 0 ≤ s' := hs.trans hs'
  have h1 : 0 ≤ m / n := by positivity
  have h2 : m / n ≤ 1 := (div_le_one hn).2 hm1
  have h3 : |x - m / n| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = m / n := ⟨_, rfl⟩
  have hm : m = n * μ := by rw [hμ]; field_simp
  rw [← hμ] at h1 h2 h3 ⊢
  have p1 : 0 < 1 + s * μ := by have := mul_nonneg hs h1; linarith
  have p2 : 0 < 1 + s' * μ := by have := mul_nonneg hs0' h1; linarith
  have e0 : ∀ t : ℝ, n + t * m = n * (1 + t * μ) := fun t => by rw [hm]; ring
  rw [e0, e0]
  have hΔ : 0 ≤ s' - s := by linarith
  set q := 1 / ((1 + s' * μ) * (1 + s * μ)) with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q ≤ 1 := by
    rw [hq, div_le_one (by positivity)]
    nlinarith [mul_nonneg hs h1, mul_nonneg hs0' h1]
  have hq2 : 1 - q ≤ s + s' := by
    have a1 : (1 - (s + s')) * ((1 + s' * μ) * (1 + s * μ)) ≤ 1 := by
      have b1 := mul_nonneg hs h1
      have b2 := mul_nonneg hs0' h1
      have b3 : s * μ ≤ s := mul_le_of_le_one_right hs h2
      have b4 : s' * μ ≤ s' := mul_le_of_le_one_right hs0' h2
      have b5 : 0 ≤ s + s' := by linarith
      nlinarith [mul_nonneg b1 b2, mul_nonneg b5 (mul_nonneg b1 b2), mul_nonneg b5 b1,
        mul_nonneg b5 b2, mul_nonneg hs b2, mul_nonneg hs0' b1]
    have a2 : 1 - (s + s') ≤ q := by
      rw [hq, le_div_iff₀ (by positivity)]
      exact a1
    linarith
  have e1 : (1 + s' * x) / (n * (1 + s' * μ)) - (1 + s * x) / (n * (1 + s * μ)) =
      (s' - s) * ((x - μ) * q * (1 / n)) := by
    rw [hq]
    field_simp
    ring
  have hn' : 0 < 1 / n := by positivity
  constructor
  · rw [e1, abs_mul, abs_of_nonneg hΔ, abs_mul, abs_of_pos hn', abs_mul, abs_of_pos hq0]
    refine mul_le_mul_of_nonneg_left ?_ hΔ
    refine mul_le_of_le_one_left hn'.le ?_
    calc |x - μ| * q ≤ 1 * 1 := mul_le_mul h3 hq1 hq0.le zero_le_one
      _ = 1 := one_mul 1
  · have e2 : (s' - s) * ((x - μ) * q * (1 / n)) - (s' - s) * ((x - μ) / n) =
        -((s' - s) * ((x - μ) * (1 - q) * (1 / n))) := by ring
    rw [e1, e2, abs_neg, abs_mul, abs_of_nonneg hΔ, abs_mul, abs_of_pos hn', abs_mul,
      abs_of_nonneg (by linarith : 0 ≤ 1 - q), mul_assoc (s' - s) (s + s')]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hn'.le) hΔ
    calc |x - μ| * (1 - q) ≤ 1 * (s + s') := mul_le_mul h3 hq2 (by linarith) zero_le_one
      _ = s + s' := one_mul _

theorem coef_expand₂ [Nonempty V] (h0 : 0 ≤ lam) (h1 : lam ≤ 1) {s s' : ℝ} (hs : 0 ≤ s)
    (hs' : s ≤ s') (X : Finset V) (u v : V) :
    |coef G lam (1 + s') X u v - coef G lam (1 + s) X u v| ≤ (s' - s) * rate G lam u v ∧
      |coef G lam (1 + s') X u v - coef G lam (1 + s) X u v - (s' - s) * dcoef G lam X u v| ≤
        (s' - s) * (s + s') * rate G lam u v := by
  have hN := card_real_pos (V := V)
  by_cases h : G.Adj u v
  · have hu : (0 : ℝ) < G.degree u := by exact_mod_cast (G.degree_pos_iff_exists_adj u).2 ⟨v, h⟩
    have hv : (0 : ℝ) < G.degree v := by
      exact_mod_cast (G.degree_pos_iff_exists_adj v).2 ⟨u, h.symm⟩
    have hS : ∀ s, ∑ w, fit (1 + s) X w = Fintype.card V + s * ∑ w, ind X w := fun s => by
      simp_rw [fit_eq, sum_add_distrib, ← mul_sum]
      simp
    have hS2 : ∀ s, ∑ w ∈ G.neighborFinset v, fit (1 + s) X w =
        G.degree v + s * ∑ w ∈ G.neighborFinset v, ind X w := fun s => by
      simp_rw [fit_eq, sum_add_distrib, ← mul_sum]
      simp
    have hm0 : 0 ≤ ∑ w, ind X w := sum_nonneg fun w _ => ind_nonneg X w
    have hm1 : ∑ w, ind X w ≤ Fintype.card V := by
      refine (sum_le_sum fun w _ => ind_le_one X w).trans (le_of_eq ?_)
      simp
    have hk0 : 0 ≤ ∑ w ∈ G.neighborFinset v, ind X w := sum_nonneg fun w _ => ind_nonneg X w
    have hk1 : ∑ w ∈ G.neighborFinset v, ind X w ≤ G.degree v := by
      refine (sum_le_sum fun w _ => ind_le_one X w).trans (le_of_eq ?_)
      simp
    obtain ⟨a2, a3⟩ := frac_bounds₂ hN hm0 hm1 (ind_nonneg X u) (ind_le_one X u) hs hs'
    obtain ⟨b2, b3⟩ := frac_bounds₂ hv hk0 hk1 (ind_nonneg X u) (ind_le_one X u) hs hs'
    unfold coef rate dcoef
    rw [ite_eq_left h, ite_eq_left h, ite_eq_left h, ite_eq_left h, fit_eq, fit_eq, hS, hS, hS2, hS2]
    generalize ∑ w, ind X w = m at *
    generalize ∑ w ∈ G.neighborFinset v, ind X w = k at *
    generalize ind X u = x at *
    generalize (Fintype.card V : ℝ) = n at *
    generalize (G.degree u : ℝ) = d at *
    generalize (G.degree v : ℝ) = e at *
    have hl : 0 ≤ lam / d := by positivity
    have hl' : 0 ≤ (1 - lam) / n := div_nonneg (by linarith) hN.le
    constructor
    · have e1 : lam * ((1 + s' * x) / (n + s' * m) * d⁻¹) +
          (1 - lam) * (n⁻¹ * ((1 + s' * x) / (e + s' * k))) -
          (lam * ((1 + s * x) / (n + s * m) * d⁻¹) +
          (1 - lam) * (n⁻¹ * ((1 + s * x) / (e + s * k)))) =
          lam / d * ((1 + s' * x) / (n + s' * m) - (1 + s * x) / (n + s * m)) +
            (1 - lam) / n * ((1 + s' * x) / (e + s' * k) - (1 + s * x) / (e + s * k)) := by ring
      rw [e1]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hl, abs_of_nonneg hl']
      refine (add_le_add (mul_le_mul_of_nonneg_left a2 hl)
        (mul_le_mul_of_nonneg_left b2 hl')).trans (le_of_eq ?_)
      ring
    · have e1 : lam * ((1 + s' * x) / (n + s' * m) * d⁻¹) +
          (1 - lam) * (n⁻¹ * ((1 + s' * x) / (e + s' * k))) -
          (lam * ((1 + s * x) / (n + s * m) * d⁻¹) +
          (1 - lam) * (n⁻¹ * ((1 + s * x) / (e + s * k)))) -
          (s' - s) * ((lam / d * (x - m / n) + (1 - lam) / e * (x - k / e)) / n) =
          lam / d * ((1 + s' * x) / (n + s' * m) - (1 + s * x) / (n + s * m) -
              (s' - s) * ((x - m / n) / n)) +
            (1 - lam) / n * ((1 + s' * x) / (e + s' * k) - (1 + s * x) / (e + s * k) -
              (s' - s) * ((x - k / e) / e)) := by ring
      rw [e1]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hl, abs_of_nonneg hl']
      refine (add_le_add (mul_le_mul_of_nonneg_left a3 hl)
        (mul_le_mul_of_nonneg_left b3 hl')).trans (le_of_eq ?_)
      ring
  · unfold coef rate dcoef
    simp [h]

theorem op_sub_op_le [Nonempty V] (hd : ∀ u, 0 < G.degree u) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    {s s' : ℝ} (hs : 0 ≤ s) (hs' : s ≤ s') {f : Finset V → ℝ} {B : ℝ} (hf : ∀ X, |f X| ≤ B)
    (X : Finset V) : |op G lam (1 + s') f X - op G lam (1 + s) f X| ≤ (s' - s) * B := by
  rw [op_apply, op_apply, ← sum_sub_distrib]
  simp_rw [← sum_sub_distrib, ← sub_mul]
  exact sum_abs_le hd (by linarith) (fun u v => (coef_expand₂ h0 h1 hs hs' X u v).1) fun u v => hf _

theorem op_sub_op_dop_le [Nonempty V] (hd : ∀ u, 0 < G.degree u) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    {s s' : ℝ} (hs : 0 ≤ s) (hs' : s ≤ s') {f : Finset V → ℝ} {B : ℝ} (hf : ∀ X, |f X| ≤ B)
    (X : Finset V) :
    |op G lam (1 + s') f X - op G lam (1 + s) f X - (s' - s) * dop G lam f X| ≤
      (s' - s) * (s + s') * B := by
  rw [op_apply, op_apply, dop, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
  simp_rw [mul_sum, ← sum_sub_distrib, ← mul_assoc, ← sub_mul]
  exact sum_abs_le hd (mul_nonneg (by linarith) (by linarith))
    (fun u v => (coef_expand₂ h0 h1 hs hs' X u v).2) fun u v => hf _

/-! ### The first-order change is positive -/

theorem drive_ge [Nonempty V] (hd : ∀ u, 0 < G.degree u) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (hw : ∀ v, 0 < w v) (X : Finset V) :
    ∑ u, ∑ v, (if G.Adj u v then lam / G.degree u * (ind X u - (∑ x, ind X x) / Fintype.card V) /
      Fintype.card V else 0) * (w v * (ind X u - ind X v)) ≤ drive G lam w X := by
  have hN := card_real_pos (V := V)
  have e : drive G lam w X - ∑ u, ∑ v, (if G.Adj u v then lam / G.degree u *
      (ind X u - (∑ x, ind X x) / Fintype.card V) / Fintype.card V else 0) *
      (w v * (ind X u - ind X v)) = ∑ v, w v * ((1 - lam) / G.degree v / Fintype.card V) *
        ∑ u ∈ G.neighborFinset v, (ind X u - (∑ x ∈ G.neighborFinset v, ind X x) / G.degree v) *
          (ind X u - ind X v) := by
    rw [drive_eq hd h0 h1, ← sum_sub_distrib]
    simp_rw [← sum_sub_distrib]
    rw [sum_comm]
    refine sum_congr rfl fun v _ => ?_
    have e2 : G.neighborFinset v = univ.filter fun u => G.Adj u v := by
      ext u
      simp [G.adj_comm]
    rw [e2, sum_filter, mul_sum]
    refine sum_congr rfl fun u _ => ?_
    unfold dcoef
    rw [e2]
    split_ifs
    · ring
    · ring
  have h2 : 0 ≤ ∑ v, w v * ((1 - lam) / G.degree v / Fintype.card V) *
      ∑ u ∈ G.neighborFinset v, (ind X u - (∑ x ∈ G.neighborFinset v, ind X x) / G.degree v) *
        (ind X u - ind X v) := by
    refine sum_nonneg fun v _ => mul_nonneg (mul_nonneg (hw v).le
      (div_nonneg (div_nonneg (by linarith) (Nat.cast_nonneg _)) hN.le)) ?_
    have hv : (0 : ℝ) < G.degree v := by exact_mod_cast hd v
    set a := (∑ x ∈ G.neighborFinset v, ind X x) / (G.degree v : ℝ) with ha
    have e3 : ∑ u ∈ G.neighborFinset v, (ind X u - a) = 0 := by
      rw [sum_sub_distrib, sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul, ha,
        mul_div_cancel₀ _ hv.ne', sub_self]
    have e4 : ∑ u ∈ G.neighborFinset v, (ind X u - a) * (ind X u - ind X v) =
        ∑ u ∈ G.neighborFinset v, (ind X u - a) ^ 2 +
          (∑ u ∈ G.neighborFinset v, (ind X u - a)) * (a - ind X v) := by
      rw [sum_mul, ← sum_add_distrib]
      exact sum_congr rfl fun u _ => by ring
    rw [e4, e3, zero_mul, add_zero]
    exact sum_nonneg fun u _ => sq_nonneg _
  linarith

theorem drive_pos [Nontrivial V] (hc : G.Connected) (h0 : 0 < lam) (h1 : lam ≤ 1)
    (hw : ∀ v, 0 < w v) {X : Finset V} (hX : X ≠ ∅) (hX' : X ≠ univ) : 0 < drive G lam w X := by
  have hd := degree_pos_of_connected hc
  have hN := card_real_pos (V := V)
  refine lt_of_lt_of_le ?_ (drive_ge hd h0.le h1 hw X)
  obtain ⟨a, ha, b, hb, hab⟩ := exists_boundary hc hX hX'
  have hμ0 : 0 ≤ (∑ x, ind X x) / (Fintype.card V : ℝ) :=
    div_nonneg (sum_nonneg fun x _ => ind_nonneg X x) hN.le
  have hμ1 : (∑ x, ind X x) / (Fintype.card V : ℝ) < 1 := by
    rw [div_lt_one hN, sum_ind]
    exact_mod_cast card_lt_univ_of_notMem hb
  generalize (∑ x, ind X x) / (Fintype.card V : ℝ) = μ at *
  have key : ∀ u v, 0 ≤ (if G.Adj u v then lam / G.degree u * (ind X u - μ) / Fintype.card V else 0) *
      (w v * (ind X u - ind X v)) := by
    intro u v
    split_ifs with h
    · have h2 : 0 ≤ (ind X u - μ) * (ind X u - ind X v) := by
        unfold ind
        split_ifs <;> nlinarith
      have h3 : 0 ≤ lam / G.degree u / Fintype.card V * w v :=
        mul_nonneg (by positivity) (hw v).le
      calc (0 : ℝ) ≤ lam / G.degree u / Fintype.card V * w v * ((ind X u - μ) * (ind X u - ind X v)) :=
            mul_nonneg h3 h2
        _ = _ := by ring
    · rw [zero_mul]
  refine sum_pos' (fun u _ => sum_nonneg fun v _ => key u v) ⟨a, mem_univ a, ?_⟩
  refine sum_pos' (fun v _ => key a v) ⟨b, mem_univ b, ?_⟩
  rw [ite_eq_left hab, ind_of_mem ha, ind_of_notMem hb]
  have : (0 : ℝ) < G.degree a := by exact_mod_cast hd a
  have := hw b
  have : 0 < 1 - μ := by linarith
  simp only [sub_zero, mul_one]
  positivity

theorem resp_pos [Nontrivial V] (hT : Fast G lam T) (hc : G.Connected) (h0 : 0 < lam)
    (h1 : lam ≤ 1) (hw : ∀ v, 0 < w v) (hsum : ∑ x, w x = 1) {X : Finset V} (hX : X ≠ ∅)
    (hX' : X ≠ univ) : 0 < resp G lam w X := by
  have hd := degree_pos_of_connected hc
  refine (drive_pos hc h0 h1 hw hX hX').trans_le ?_
  have hnn : ∀ Y, 0 ≤ drive G lam w Y := by
    intro Y
    by_cases h2 : Y = ∅
    · rw [h2]
      exact (dop_fixed hd h0.le h1 replace_empty _).ge
    by_cases h3 : Y = univ
    · rw [h3]
      exact (dop_fixed hd h0.le h1 replace_univ _).ge
    exact (drive_pos hc h0 h1 hw h2 h3).le
  exact (summable_resp hT hd h0.le h1 hw hsum X).le_tsum 0
    fun t _ => op_pow_nonneg h0.le h1 one_pos hnn t X

/-! ### The theorem -/

/-- **On a single graph, fitness close enough to 1 behaves as expected.**  For every connected graph
and every mix `0 < λ ≤ 1` there is `r₀ > 1` such that for `1 ≤ r ≤ r₀` the fixation probability grows
strictly whenever a mutant is added and grows strictly with the fitness. -/
theorem monotone_near_one [Nontrivial V] (hc : G.Connected) (h0 : 0 < lam) (h1 : lam ≤ 1) :
    ∃ r₀ : ℝ, 1 < r₀ ∧
      (∀ (r : ℝ) (S : Finset V) (v : V), 1 ≤ r → r ≤ r₀ → v ∉ S →
        fixationProb G lam r S < fixationProb G lam r (insert v S)) ∧
      ∀ (r r' : ℝ) (S : Finset V), 1 ≤ r → r < r' → r' ≤ r₀ → S ≠ ∅ → S ≠ univ →
        fixationProb G lam r S < fixationProb G lam r' S := by
  have hd := degree_pos_of_connected hc
  obtain ⟨w, hw, hsum, hb⟩ := exists_stationary hc h0.le h1
  have hs := hb.stationary
  obtain ⟨T, hT1, hT⟩ : ∃ T : ℝ, 1 ≤ T ∧ Fast G lam T := by
    obtain ⟨T, hT⟩ := exists_fast hc h0.le h1
    exact ⟨max T 1, le_max_right _ _, fun X n => (hT X n).trans (le_max_left _ _)⟩
  obtain ⟨v₀, hv₀⟩ := Finite.exists_min w
  obtain ⟨X₀, hX₀⟩ := Finite.exists_min
    fun X : Finset V => if X = ∅ ∨ X = univ then 1 else resp G lam w X
  set ρ := if X₀ = ∅ ∨ X₀ = univ then 1 else resp G lam w X₀ with hρdef
  have hρ : 0 < ρ := by
    rw [hρdef]
    split_ifs with h
    · exact one_pos
    · push Not at h
      exact resp_pos hT hc h0 h1 hw hsum h.1.ne_empty h.2
  have hρX : ∀ X : Finset V, X ≠ ∅ → X ≠ univ → ρ ≤ resp G lam w X := fun X a b => by
    have h := hX₀ X
    rwa [ite_eq_right (not_or.2 ⟨a, b⟩)] at h
  have hω := hw v₀
  set s₀ := min (1 / (2 * T)) (min (w v₀ / (4 * T)) (ρ / (2 * ((2 + 3 * T) * T)))) with hs₀def
  have hs₀ : 0 < s₀ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have b1 : s₀ * T ≤ 1 / 2 := by
    have := min_le_left (1 / (2 * T)) (min (w v₀ / (4 * T)) (ρ / (2 * ((2 + 3 * T) * T))))
    calc s₀ * T ≤ 1 / (2 * T) * T := mul_le_mul_of_nonneg_right this (by linarith)
      _ = 1 / 2 := by field_simp
  have b2 : s₀ * T ≤ w v₀ / 4 := by
    have := (min_le_right (1 / (2 * T)) _).trans
      (min_le_left (w v₀ / (4 * T)) (ρ / (2 * ((2 + 3 * T) * T))))
    calc s₀ * T ≤ w v₀ / (4 * T) * T := mul_le_mul_of_nonneg_right this (by linarith)
      _ = w v₀ / 4 := by field_simp
  have b3 : s₀ * ((2 + 3 * T) * T) ≤ ρ / 2 := by
    have := (min_le_right (1 / (2 * T)) _).trans
      (min_le_right (w v₀ / (4 * T)) (ρ / (2 * ((2 + 3 * T) * T))))
    calc s₀ * ((2 + 3 * T) * T) ≤ ρ / (2 * ((2 + 3 * T) * T)) * ((2 + 3 * T) * T) :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ = ρ / 2 := by field_simp
  refine ⟨1 + s₀, by linarith, fun r S v hr1 hr2 hv => ?_, fun r r' S hr1 hrr hr2 hS hS' => ?_⟩
  · -- adding a mutant
    obtain ⟨s, rfl⟩ : ∃ s, r = 1 + s := ⟨r - 1, by ring⟩
    have hs0 : 0 ≤ s := by linarith
    have hss : s ≤ s₀ := by linarith
    have hr : 0 < 1 + s := by linarith
    rw [fixationProb_eq hd h0.le h1 hr, fixationProb_eq hd h0.le h1 hr]
    refine (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (fp_nonneg h0.le h1 hr _)).2 ?_
    have c1 := (abs_le.1 (fp_sub_mass_le hT hd h0.le h1 hw hsum hs hs0 (insert v S))).1
    have c2 := (abs_le.1 (fp_sub_mass_le hT hd h0.le h1 hw hsum hs hs0 S)).2
    rw [mass_insert hv] at c1
    have c3 := hv₀ v
    have c4 : s * T ≤ s₀ * T := mul_le_mul_of_nonneg_right hss (by linarith)
    linarith
  · -- raising the fitness
    obtain ⟨s, rfl⟩ : ∃ s, r = 1 + s := ⟨r - 1, by ring⟩
    obtain ⟨s', rfl⟩ : ∃ s', r' = 1 + s' := ⟨r' - 1, by ring⟩
    have hs0 : 0 ≤ s := by linarith
    have hss : s < s' := by linarith
    have hss0 : s' ≤ s₀ := by linarith
    have hs0' : 0 ≤ s' := by linarith
    have hr : 0 < 1 + s := by linarith
    have hr' : 0 < 1 + s' := by linarith
    have hΔ : 0 < s' - s := by linarith
    rw [fixationProb_eq hd h0.le h1 hr, fixationProb_eq hd h0.le h1 hr']
    refine (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (fp_nonneg h0.le h1 hr _)).2 ?_
    have hF : ∀ {t : ℝ}, 0 ≤ t → ∀ Z, |fp G lam (1 + t) Z| ≤ 1 := fun {t} ht Z =>
      abs_le.2 ⟨by linarith [fp_nonneg (G := G) h0.le h1 (by linarith : 0 < 1 + t) Z],
        fp_le_one hd h0.le h1 (by linarith) Z⟩
    set h := fp G lam (1 + s') - fp G lam (1 + s) with hh
    have he : h ∅ = 0 := by
      change fp G lam (1 + s') ∅ - fp G lam (1 + s) ∅ = 0
      rw [fp_empty hd hr, fp_empty hd hr', sub_self]
    have hu : h univ = 0 := by
      change fp G lam (1 + s') univ - fp G lam (1 + s) univ = 0
      rw [fp_univ hd hr, fp_univ hd hr', sub_self]
    have e0 : ∀ Y, h Y - op G lam 1 h Y =
        (op G lam (1 + s') (fp G lam (1 + s')) Y - op G lam (1 + s) (fp G lam (1 + s')) Y) +
          (op G lam (1 + s) h Y - op G lam 1 h Y) := by
      intro Y
      rw [op_fp hd h0.le h1 hr', hh, map_sub, map_sub]
      change fp G lam (1 + s') Y - fp G lam (1 + s) Y - _ = _ +
        (op G lam (1 + s) (fp G lam (1 + s')) Y - op G lam (1 + s) (fp G lam (1 + s)) Y - _)
      rw [op_fp hd h0.le h1 hr]
      ring
    -- the size of the difference
    obtain ⟨Y₀, hY₀⟩ := Finite.exists_max fun Y => |h Y|
    set B := |h Y₀| with hB
    have hB2 : B ≤ 2 * ((s' - s) * T) := by
      have c1 := hT.bound hd h0.le h1 (h := h) (q := (s' - s) * 1 + s * B) he hu (fun Y => by
        rw [e0]
        exact (abs_add_le _ _).trans (add_le_add
          (op_sub_op_le hd h0.le h1 hs0 hss.le (hF hs0') Y) (op_sub_le hd h0.le h1 hs0 hY₀ Y))) Y₀
      rw [← hB] at c1
      have c2 : s * T ≤ 1 / 2 := by
        have : s * T ≤ s₀ * T := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        linarith
      have c3 : s * T * B ≤ 1 / 2 * B := mul_le_mul_of_nonneg_right c2 (abs_nonneg _)
      nlinarith
    have c4 := hT.bound hd h0.le h1 (h := h - (s' - s) • resp G lam w)
      (q := (s' - s) * (s + s') * 1 + (s' - s) * (s' * T) + s * B)
      (show h ∅ - (s' - s) * resp G lam w ∅ = 0 by
        rw [he, (resp_fixed hd h0.le h1).1, mul_zero, sub_self])
      (show h univ - (s' - s) * resp G lam w univ = 0 by
        rw [hu, (resp_fixed hd h0.le h1).2, mul_zero, sub_self])
      (fun Y => by
        rw [map_sub, map_smul]
        change |h Y - (s' - s) * resp G lam w Y -
          (op G lam 1 h Y - (s' - s) * op G lam 1 (resp G lam w) Y)| ≤ _
        have a1 := op_sub_op_dop_le (G := G) hd h0.le h1 hs0 hss.le (hF hs0') Y
        have a2 := dop_le (G := G) hd h0.le h1 (f := fp G lam (1 + s') - mass w) (B := s' * T)
          (fp_sub_mass_le hT hd h0.le h1 hw hsum hs hs0') Y
        rw [dop_sub] at a2
        have a3 : dop G lam (mass w) Y = resp G lam w Y - op G lam 1 (resp G lam w) Y :=
          (resp_sub hT hd h0.le h1 hw hsum Y).symm
        have a4 := op_sub_le (G := G) hd h0.le h1 hs0 hY₀ Y
        have e : h Y - (s' - s) * resp G lam w Y -
            (op G lam 1 h Y - (s' - s) * op G lam 1 (resp G lam w) Y) =
            (op G lam (1 + s') (fp G lam (1 + s')) Y - op G lam (1 + s) (fp G lam (1 + s')) Y -
              (s' - s) * dop G lam (fp G lam (1 + s')) Y) +
            (s' - s) * (dop G lam (fp G lam (1 + s')) Y - dop G lam (mass w) Y) +
            (op G lam (1 + s) h Y - op G lam 1 h Y) := by
          rw [a3]
          linear_combination e0 Y
        rw [e]
        refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add a1 ?_)) a4)
        rw [abs_mul, abs_of_pos hΔ]
        exact mul_le_mul_of_nonneg_left a2 hΔ.le) S
    have c5 : |h S - (s' - s) * resp G lam w S| ≤ (s' - s) * (ρ / 2) := by
      refine c4.trans ?_
      have d1 : (s' - s) * (s + s') * 1 + (s' - s) * (s' * T) + s * B ≤
          (s' - s) * (s₀ * (2 + 3 * T)) := by
        have d2 : s * B ≤ s₀ * (2 * ((s' - s) * T)) :=
          mul_le_mul (by linarith) hB2 (abs_nonneg _) hs₀.le
        have d3 : (s' - s) * (s + s') ≤ (s' - s) * (2 * s₀) :=
          mul_le_mul_of_nonneg_left (by linarith) hΔ.le
        have d4 : (s' - s) * (s' * T) ≤ (s' - s) * (s₀ * T) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hss0 (by linarith)) hΔ.le
        linarith
      calc _ ≤ (s' - s) * (s₀ * (2 + 3 * T)) * T := mul_le_mul_of_nonneg_right d1 (by linarith)
        _ = (s' - s) * (s₀ * ((2 + 3 * T) * T)) := by ring
        _ ≤ (s' - s) * (ρ / 2) := mul_le_mul_of_nonneg_left b3 hΔ.le
    have c6 := (abs_le.1 c5).1
    have c7 := mul_le_mul_of_nonneg_left (hρX S hS hS') hΔ.le
    have c8 : 0 < (s' - s) * ρ := mul_pos hΔ hρ
    have c9 : h S = fp G lam (1 + s') S - fp G lam (1 + s) S := rfl
    linarith

end Mixed
