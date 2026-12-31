import Mixed.Upper

/-!
When the stationary weights have a single peak, absorption at equal fitness takes polynomial time,
even if some weights are exponentially small.
-/

open Finset
open scoped ENNReal

namespace Mixed

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {lam : ℝ}
  {w : V → ℝ}

theorem ind_compl (X : Finset V) (x : V) : ind Xᶜ x = 1 - ind X x := by
  unfold ind
  by_cases hx : x ∈ X <;> simp [hx]

theorem replace_compl (X : Finset V) (u v : V) : replace Xᶜ u v = (replace X u v)ᶜ := by
  ext x
  by_cases h : x ∈ replace X u v
  · have h1 := ind_of_mem h
    rw [ind_replace] at h1
    have h2 : ind (replace Xᶜ u v) x = 0 := by
      rw [ind_replace, ind_compl, ind_compl]
      split_ifs at h1 ⊢ <;> linarith
    have h3 : x ∉ replace Xᶜ u v := fun h4 => by
      rw [ind_of_mem h4] at h2
      exact one_ne_zero h2
    simp [h, h3]
  · have h1 := ind_of_notMem h
    rw [ind_replace] at h1
    have h2 : ind (replace Xᶜ u v) x = 1 := by
      rw [ind_replace, ind_compl, ind_compl]
      split_ifs at h1 ⊢ <;> linarith
    have h3 : x ∈ replace Xᶜ u v := by
      by_contra h4
      rw [ind_of_notMem h4] at h2
      exact zero_ne_one h2
    simp [h, h3]

/-- At equal fitness the two types play the same role. -/
theorem op_compl (f : Finset V → ℝ) (X : Finset V) :
    op G lam 1 (fun Y => f Yᶜ) X = op G lam 1 f Xᶜ := by
  rw [op_neutral, op_neutral]
  exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by rw [replace_compl]

/-- The weight of a set. -/
def mass (w : V → ℝ) (X : Finset V) : ℝ := ∑ x, w x * ind X x

theorem mass_eq (w : V → ℝ) (X : Finset V) : mass w X = ∑ x ∈ X, w x := by
  unfold mass ind
  simp

theorem mass_nonneg (hw : ∀ v, 0 < w v) (X : Finset V) : 0 ≤ mass w X :=
  sum_nonneg fun x _ => mul_nonneg (hw x).le (ind_nonneg X x)

theorem mass_le_one (hw : ∀ v, 0 < w v) (hsum : ∑ x, w x = 1) (X : Finset V) : mass w X ≤ 1 := by
  rw [← hsum]
  exact sum_le_sum fun x _ => mul_le_of_le_one_right (hw x).le (ind_le_one X x)

theorem mass_replace (w : V → ℝ) (X : Finset V) (u v : V) :
    mass w (replace X u v) = mass w X + w v * (ind X u - ind X v) := sum_replace w X u v

theorem log_one_sub_le {z : ℝ} (h0 : 0 ≤ z) (h1 : z < 1) : Real.log (1 - z) ≤ -z - z ^ 2 / 2 := by
  have h := Real.hasSum_pow_div_log_of_abs_lt_one (x := z) (by rwa [abs_of_nonneg h0])
  have h2 := sum_le_hasSum (range 2) (fun i _ => by positivity) h
  rw [sum_range_succ, sum_range_one] at h2
  norm_num at h2
  linarith

/-- **The logarithm of the weight of the mutants goes down on average.** -/
theorem op_log_le [Nonempty V] (hd : ∀ u, 0 < G.degree u) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (hw : ∀ v, 0 < w v) (hs : Stationary G lam w) {ε : ℝ} (hε : 0 < ε) (X : Finset V) :
    op G lam 1 (fun Y => Real.log (mass w Y + ε)) X +
      ∑ u, ∑ v, rate G lam u v *
        (if u ∉ X ∧ v ∈ X then (w v / (mass w X + ε)) ^ 2 / 2 else 0) ≤
        Real.log (mass w X + ε) := by
  have hm : 0 < mass w X + ε := by linarith [mass_nonneg hw X]
  have hsz := hs.sum_zero (ind X)
  have hsr := sum_rate (lam := lam) hd
  rw [op_neutral, ← sum_add_distrib]
  simp_rw [← sum_add_distrib]
  have key : ∀ u v, rate G lam u v * Real.log (mass w (replace X u v) + ε) +
      rate G lam u v * (if u ∉ X ∧ v ∈ X then (w v / (mass w X + ε)) ^ 2 / 2 else 0) ≤
      Real.log (mass w X + ε) * rate G lam u v +
        (mass w X + ε)⁻¹ * (rate G lam u v * (w v * (ind X u - ind X v))) := by
    intro u v
    have hr := rate_nonneg (G := G) h0 h1 u v
    have hm2 : 0 < mass w (replace X u v) + ε := by linarith [mass_nonneg hw (replace X u v)]
    have h2 : Real.log (mass w (replace X u v) + ε) = Real.log (mass w X + ε) +
        Real.log ((mass w (replace X u v) + ε) / (mass w X + ε)) := by
      rw [Real.log_div hm2.ne' hm.ne']
      ring
    have h3 : Real.log ((mass w (replace X u v) + ε) / (mass w X + ε)) +
        (if u ∉ X ∧ v ∈ X then (w v / (mass w X + ε)) ^ 2 / 2 else 0) ≤
        (mass w X + ε)⁻¹ * (w v * (ind X u - ind X v)) := by
      split_ifs with h
      · have e : (mass w (replace X u v) + ε) / (mass w X + ε) = 1 - w v / (mass w X + ε) := by
          rw [mass_replace, ind_of_notMem h.1, ind_of_mem h.2]
          field_simp
          ring
        have hz0 : 0 ≤ w v / (mass w X + ε) := div_nonneg (hw v).le hm.le
        have hz1 : w v / (mass w X + ε) < 1 := by
          have := div_pos hm2 hm
          rw [e] at this
          linarith
        have h4 := log_one_sub_le hz0 hz1
        rw [e, ind_of_notMem h.1, ind_of_mem h.2]
        have e2 : (mass w X + ε)⁻¹ * (w v * (0 - 1)) = -(w v / (mass w X + ε)) := by
          field_simp
          ring
        rw [e2]
        linarith
      · rw [add_zero]
        have h4 := Real.log_le_sub_one_of_pos (div_pos hm2 hm)
        refine h4.trans (le_of_eq ?_)
        rw [mass_replace]
        field_simp
        ring
    rw [h2]
    nlinarith [mul_le_mul_of_nonneg_left h3 hr]
  refine (sum_le_sum fun u _ => sum_le_sum fun v _ => key u v).trans (le_of_eq ?_)
  simp_rw [sum_add_distrib, ← mul_sum]
  rw [hsz, hsr]
  ring

/-- **One peak: polynomial absorption time.**  Suppose there is a vertex `z` such that every non-empty
set `X` without `z` has a vertex `x` on its boundary with `w y ≤ K w x` for all `y ∈ X`.  Then at equal
fitness the expected absorption time is at most `4 N² (N K + 1)² log (1 + 1 / ε)`, where `ε` is a
lower bound for the weights. -/
theorem sum_alive_le_of_peak [Nontrivial V] (hc : G.Connected) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (hw : ∀ v, 0 < w v) (hs : Stationary G lam w) (hsum : ∑ x, w x = 1) {ε K : ℝ} (hε : 0 < ε)
    (hεw : ∀ v, ε ≤ w v) (hK : 0 ≤ K) {z : V}
    (hpeak : ∀ X : Finset V, X.Nonempty → z ∉ X → ∃ x ∈ X, ∃ u ∉ X, G.Adj u x ∧ ∀ y ∈ X, w y ≤ K * w x)
    (X : Finset V) (n : ℕ) :
    ∑ t ∈ range n, alive G lam 1 t X ≤
      4 * Fintype.card V ^ 2 * (Fintype.card V * K + 1) ^ 2 * Real.log (1 + 1 / ε) := by
  have hd := degree_pos_of_connected hc
  have hN := card_real_pos (V := V)
  set N : ℝ := (Fintype.card V : ℝ) with hNdef
  set A : Finset V → ℝ := fun Y => Real.log (mass w Y + ε) - Real.log ε with hA
  have hA0 : ∀ Y, 0 ≤ A Y := fun Y => by
    have := Real.log_le_log hε (by linarith [mass_nonneg hw Y] : ε ≤ mass w Y + ε)
    simp only [hA]
    linarith
  have hA1 : ∀ Y, A Y ≤ Real.log (1 + 1 / ε) := fun Y => by
    have h2 := Real.log_le_log (by linarith [mass_nonneg hw Y] : 0 < mass w Y + ε)
      (by linarith [mass_le_one hw hsum Y] : mass w Y + ε ≤ 1 + ε)
    have h3 : 1 + 1 / ε = (1 + ε) / ε := by
      field_simp
      ring
    rw [h3, Real.log_div (by linarith) hε.ne']
    simp only [hA]
    linarith
  -- the drop
  set c : ℝ := 1 / (2 * N ^ 2 * (N * K + 1) ^ 2) with hcdef
  have hcpos : 0 < c := by positivity
  have hdropA : ∀ Y, op G lam 1 A Y + (if Y.Nonempty ∧ z ∉ Y then c else 0) ≤ A Y := by
    intro Y
    have h2 := op_log_le hd h0 h1 hw hs hε Y
    have h3 : op G lam 1 A Y = op G lam 1 (fun Y => Real.log (mass w Y + ε)) Y - Real.log ε := by
      have e : A = (fun Y => Real.log (mass w Y + ε)) - fun _ => Real.log ε := rfl
      rw [e, map_sub, op_const hd one_pos]
      rfl
    have hnn : ∀ u v, 0 ≤ rate G lam u v *
        (if u ∉ Y ∧ v ∈ Y then (w v / (mass w Y + ε)) ^ 2 / 2 else 0) := fun u v => by
      refine mul_nonneg (rate_nonneg h0 h1 u v) ?_
      split_ifs <;> positivity
    have h4 : (if Y.Nonempty ∧ z ∉ Y then c else 0) ≤ ∑ u, ∑ v, rate G lam u v *
        (if u ∉ Y ∧ v ∈ Y then (w v / (mass w Y + ε)) ^ 2 / 2 else 0) := by
      split_ifs with h
      · obtain ⟨x, hx, u, hu, hadj, hmax⟩ := hpeak Y h.1 h.2
        have h5 : rate G lam u x * ((w x / (mass w Y + ε)) ^ 2 / 2) ≤ ∑ u, ∑ v, rate G lam u v *
            (if u ∉ Y ∧ v ∈ Y then (w v / (mass w Y + ε)) ^ 2 / 2 else 0) := by
          have h6 := single_le_sum (f := fun v => rate G lam u v *
            (if u ∉ Y ∧ v ∈ Y then (w v / (mass w Y + ε)) ^ 2 / 2 else 0))
            (fun v _ => hnn u v) (mem_univ x)
          have h7 := single_le_sum (f := fun u => ∑ v, rate G lam u v *
            (if u ∉ Y ∧ v ∈ Y then (w v / (mass w Y + ε)) ^ 2 / 2 else 0))
            (fun u _ => sum_nonneg fun v _ => hnn u v) (mem_univ u)
          rw [ite_eq_left ⟨hu, hx⟩] at h6
          exact h6.trans h7
        refine le_trans ?_ h5
        have hm : 0 < mass w Y + ε := by linarith [mass_nonneg hw Y]
        have h6 : mass w Y + ε ≤ (N * K + 1) * w x := by
          have h7 : mass w Y ≤ N * (K * w x) := by
            rw [mass_eq]
            refine (sum_le_sum hmax).trans ?_
            rw [sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hK (hw x).le)
            rw [hNdef]
            exact_mod_cast card_le_univ Y
          linarith [hεw x]
        have h7 : 1 / (N * K + 1) ≤ w x / (mass w Y + ε) := by
          rw [div_le_div_iff₀ (by positivity) hm]
          linarith
        have h8 : 1 / N ^ 2 ≤ rate G lam u x := by
          have hdu : (0 : ℝ) < G.degree u := by exact_mod_cast hd u
          have hdx : (0 : ℝ) < G.degree x := by exact_mod_cast hd x
          have h9 : 1 / N ≤ 1 / (G.degree u : ℝ) :=
            one_div_le_one_div_of_le hdu (by linarith [degree_le_card (G := G) u])
          have h10 : 1 / N ≤ 1 / (G.degree x : ℝ) :=
            one_div_le_one_div_of_le hdx (by linarith [degree_le_card (G := G) x])
          unfold rate
          rw [ite_eq_left hadj, le_div_iff₀ hN]
          have e : 1 / N ^ 2 * N = lam * (1 / N) + (1 - lam) * (1 / N) := by
            field_simp
            ring
          rw [e]
          have h11 := mul_le_mul_of_nonneg_left h9 h0
          have h12 := mul_le_mul_of_nonneg_left h10 (by linarith : (0 : ℝ) ≤ 1 - lam)
          rw [mul_one_div, mul_one_div] at h11 h12
          rw [mul_one_div, mul_one_div]
          exact add_le_add h11 h12
        have h9 : (1 / (N * K + 1)) ^ 2 ≤ (w x / (mass w Y + ε)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h7 2
        calc c = 1 / N ^ 2 * ((1 / (N * K + 1)) ^ 2 / 2) := by
              rw [hcdef]
              field_simp
          _ ≤ rate G lam u x * ((w x / (mass w Y + ε)) ^ 2 / 2) :=
              mul_le_mul h8 (by linarith) (by positivity) (rate_nonneg h0 h1 u x)
      · exact sum_nonneg fun u _ => sum_nonneg fun v _ => hnn u v
    rw [h3]
    simp only [hA]
    linarith
  -- both types
  set ψ : Finset V → ℝ := fun Y => A Y + A Yᶜ with hψ
  have hψ0 : ∀ Y, 0 ≤ ψ Y := fun Y => add_nonneg (hA0 Y) (hA0 Yᶜ)
  have hdrop : ∀ Y, op G lam 1 ψ Y + c * undecided Y ≤ ψ Y := by
    intro Y
    have h2 : op G lam 1 ψ Y = op G lam 1 A Y + op G lam 1 A Yᶜ := by
      rw [← op_compl]
      have e : ψ = A + fun Y => A Yᶜ := rfl
      rw [e, map_add]
      rfl
    have h3 := hdropA Y
    have h4 := hdropA Yᶜ
    have h5 : c * undecided Y ≤ (if Y.Nonempty ∧ z ∉ Y then c else 0) +
        if (Yᶜ).Nonempty ∧ z ∉ Yᶜ then c else 0 := by
      have hz1 : 0 ≤ (if Y.Nonempty ∧ z ∉ Y then c else 0) := by split_ifs <;> positivity
      have hz2 : 0 ≤ (if (Yᶜ).Nonempty ∧ z ∉ Yᶜ then c else 0) := by split_ifs <;> positivity
      unfold undecided
      by_cases h : Y = ∅ ∨ Y = univ
      · rw [ite_eq_left h, mul_zero]
        exact add_nonneg hz1 hz2
      · rw [ite_eq_right h, mul_one]
        push Not at h
        by_cases hz : z ∈ Y
        · have h6 : (Yᶜ).Nonempty := by
            rw [nonempty_iff_ne_empty]
            exact fun h7 => h.2 ((compl_eq_empty_iff Y).1 h7)
          rw [ite_eq_left (c := (Yᶜ).Nonempty ∧ z ∉ Yᶜ) ⟨h6, by simpa using hz⟩]
          linarith
        · rw [ite_eq_left (c := Y.Nonempty ∧ z ∉ Y) ⟨h.1, hz⟩]
          linarith
    rw [h2]
    simp only [hψ]
    linarith
  refine (sum_alive_le h0 h1 one_pos hψ0 hcpos hdrop X n).trans ?_
  rw [div_le_iff₀ hcpos]
  have e : 4 * N ^ 2 * (N * K + 1) ^ 2 * Real.log (1 + 1 / ε) * c = 2 * Real.log (1 + 1 / ε) := by
    rw [hcdef]
    field_simp
    ring
  rw [e]
  simp only [hψ]
  linarith [hA1 X, hA1 Xᶜ]

/-- The same bound for the expected absorption time itself. -/
theorem absorptionTime_le_of_peak [Nontrivial V] (hc : G.Connected) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (hw : ∀ v, 0 < w v) (hs : Stationary G lam w) (hsum : ∑ x, w x = 1) {ε K : ℝ} (hε : 0 < ε)
    (hεw : ∀ v, ε ≤ w v) (hK : 0 ≤ K) {z : V}
    (hpeak : ∀ X : Finset V, X.Nonempty → z ∉ X → ∃ x ∈ X, ∃ u ∉ X, G.Adj u x ∧ ∀ y ∈ X, w y ≤ K * w x)
    (X : Finset V) :
    absorptionTime G lam 1 X ≤ ENNReal.ofReal
      (4 * Fintype.card V ^ 2 * (Fintype.card V * K + 1) ^ 2 * Real.log (1 + 1 / ε)) := by
  have hd := degree_pos_of_connected hc
  rw [absorptionTime_eq hd h0 h1 one_pos]
  refine ENNReal.tsum_le_of_sum_range_le fun n => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun t _ => alive_nonneg h0 h1 one_pos t X]
  exact ENNReal.ofReal_le_ofReal (sum_alive_le_of_peak hc h0 h1 hw hs hsum hε hεw hK hpeak X n)

end Mixed
