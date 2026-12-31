import Mixed.Model

/-!
The process of mixed updating is a Markov chain with two absorbing states, and its expected
absorption time is the sum of the probabilities of being undecided.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace Mixed

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {lam r : ℝ}

/-! ### Total weight one -/

theorem sum_bd [Nonempty V] (hd : ∀ u, 0 < G.degree u) (hr : 0 < r) (X : Finset V) :
    ∑ u, ∑ v, (if G.Adj u v then fit r X u / (∑ w, fit r X w) * (G.degree u : ℝ)⁻¹ else 0) = 1 := by
  have h1 : 0 < ∑ w, fit r X w := sum_pos (fun w _ => fit_pos hr X w) univ_nonempty
  have h2 : ∀ u, ∑ v, (if G.Adj u v then fit r X u / (∑ w, fit r X w) * (G.degree u : ℝ)⁻¹ else 0) =
      fit r X u / ∑ w, fit r X w := by
    intro u
    have h3 : (G.degree u : ℝ) ≠ 0 := by exact_mod_cast (hd u).ne'
    rw [← sum_filter, ← SimpleGraph.neighborFinset_eq_filter, sum_const,
      SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
    field_simp
  simp_rw [h2]
  rw [← sum_div, div_self h1.ne']

theorem sum_db [Nonempty V] (hd : ∀ u, 0 < G.degree u) (hr : 0 < r) (X : Finset V) :
    ∑ u, ∑ v, (if G.Adj u v then (Fintype.card V : ℝ)⁻¹ *
      (fit r X u / ∑ w ∈ G.neighborFinset v, fit r X w) else 0) = 1 := by
  have hN : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [sum_comm]
  have h2 : ∀ v, ∑ u, (if G.Adj u v then (Fintype.card V : ℝ)⁻¹ *
      (fit r X u / ∑ w ∈ G.neighborFinset v, fit r X w) else 0) = (Fintype.card V : ℝ)⁻¹ := by
    intro v
    have h3 : 0 < ∑ w ∈ G.neighborFinset v, fit r X w := by
      refine sum_pos (fun w _ => fit_pos hr X w) ?_
      rw [← card_pos, SimpleGraph.card_neighborFinset_eq_degree]
      exact hd v
    simp only [G.adj_comm _ v]
    rw [← sum_filter, ← SimpleGraph.neighborFinset_eq_filter, ← mul_sum, ← sum_div,
      div_self h3.ne', mul_one]
  simp_rw [h2]
  rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ hN]

theorem coef_eq (X : Finset V) (u v : V) : coef G lam r X u v =
    lam * (if G.Adj u v then fit r X u / (∑ w, fit r X w) * (G.degree u : ℝ)⁻¹ else 0) +
      (1 - lam) * (if G.Adj u v then (Fintype.card V : ℝ)⁻¹ *
        (fit r X u / ∑ w ∈ G.neighborFinset v, fit r X w) else 0) := by
  unfold coef
  split_ifs
  · rfl
  · ring

theorem sum_coef [Nonempty V] (hd : ∀ u, 0 < G.degree u) (hr : 0 < r) (X : Finset V) :
    ∑ u, ∑ v, coef G lam r X u v = 1 := by
  simp_rw [coef_eq, sum_add_distrib, ← mul_sum]
  rw [sum_bd hd hr, sum_db hd hr]
  ring

theorem op_const [Nonempty V] (hd : ∀ u, 0 < G.degree u) (hr : 0 < r) (c : ℝ) :
    op G lam r (fun _ => c) = fun _ => c := by
  funext X
  rw [op_apply]
  simp_rw [← sum_mul]
  rw [sum_coef hd hr, one_mul]

theorem step_isProbabilityMeasure [Nonempty V] (hd : ∀ u, 0 < G.degree u) (h0 : 0 ≤ lam)
    (h1 : lam ≤ 1) (hr : 0 < r) (X : Finset V) : IsProbabilityMeasure (step G lam r X) := by
  constructor
  have h := lintegral_step hd h0 h1 hr (f := fun _ => 1) (fun _ => zero_le_one) X
  rw [op_const hd hr] at h
  simpa using h

theorem replace_univ (u v : V) : replace univ u v = univ := by simp [replace]

theorem replace_empty (u v : V) : replace ∅ u v = ∅ := by simp [replace]

theorem step_of_fixed [Nonempty V] (hd : ∀ u, 0 < G.degree u) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (hr : 0 < r) {X : Finset V} (h : ∀ u v, replace X u v = X) :
    step G lam r X = Measure.dirac X := by
  have h2 := (step_isProbabilityMeasure hd h0 h1 hr X).measure_univ
  unfold step birthDeath deathBirth at h2 ⊢
  simp only [h, _root_.add_apply, _root_.sum_apply, _root_.smul_apply, measure_univ, smul_eq_mul,
    mul_one] at h2 ⊢
  simp_rw [← Finset.sum_smul, smul_smul]
  rw [← add_smul, h2, one_smul]

theorem step_absorbing [Nonempty V] (hd : ∀ u, 0 < G.degree u) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (hr : 0 < r) : ∀ X ∈ ({∅, univ} : Set (Finset V)), step G lam r X = Measure.dirac X := by
  rintro X (rfl | rfl)
  · exact step_of_fixed hd h0 h1 hr replace_empty
  · exact step_of_fixed hd h0 h1 hr replace_univ

/-! ### Powers of the operator -/

theorem op_pow_succ (t : ℕ) (f : Finset V → ℝ) :
    (op G lam r ^ (t + 1)) f = op G lam r ((op G lam r ^ t) f) := by
  rw [pow_succ']
  rfl

theorem op_pow_nonneg (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (hr : 0 < r) {f : Finset V → ℝ}
    (hf : ∀ X, 0 ≤ f X) (t : ℕ) (X : Finset V) : 0 ≤ (op G lam r ^ t) f X := by
  induction t generalizing X with
  | zero => exact hf X
  | succ t ih =>
    rw [op_pow_succ]
    exact op_nonneg h0 h1 hr ih X

theorem op_pow_mono (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (hr : 0 < r) {f g : Finset V → ℝ}
    (h : ∀ X, f X ≤ g X) (t : ℕ) (X : Finset V) :
    (op G lam r ^ t) f X ≤ (op G lam r ^ t) g X := by
  induction t generalizing X with
  | zero => exact h X
  | succ t ih =>
    rw [op_pow_succ, op_pow_succ]
    exact op_mono h0 h1 hr ih X

theorem op_pow_const [Nonempty V] (hd : ∀ u, 0 < G.degree u) (hr : 0 < r) (c : ℝ) (t : ℕ) :
    (op G lam r ^ t) (fun _ => c) = fun _ => c := by
  induction t with
  | zero => rfl
  | succ t ih => rw [op_pow_succ, ih, op_const hd hr]

theorem op_fixed [Nonempty V] (hd : ∀ u, 0 < G.degree u) (hr : 0 < r) {X : Finset V}
    (h : ∀ u v, replace X u v = X) (f : Finset V → ℝ) : op G lam r f X = f X := by
  rw [op_apply]
  simp_rw [h, ← sum_mul]
  rw [sum_coef hd hr, one_mul]

theorem op_pow_empty [Nonempty V] (hd : ∀ u, 0 < G.degree u) (hr : 0 < r) (f : Finset V → ℝ)
    (t : ℕ) : (op G lam r ^ t) f ∅ = f ∅ := by
  induction t with
  | zero => rfl
  | succ t ih => rw [op_pow_succ, op_fixed hd hr replace_empty, ih]

theorem op_pow_univ [Nonempty V] (hd : ∀ u, 0 < G.degree u) (hr : 0 < r) (f : Finset V → ℝ)
    (t : ℕ) : (op G lam r ^ t) f univ = f univ := by
  induction t with
  | zero => rfl
  | succ t ih => rw [op_pow_succ, op_fixed hd hr replace_univ, ih]

theorem avg_iterate [Nonempty V] (hd : ∀ u, 0 < G.degree u) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (hr : 0 < r) {f : Finset V → ℝ} (hf : ∀ X, 0 ≤ f X) (t : ℕ) :
    (avg (step G lam r))^[t] (fun X => ENNReal.ofReal (f X)) =
      fun X => ENNReal.ofReal ((op G lam r ^ t) f X) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, op_pow_succ]
    funext X
    exact lintegral_step hd h0 h1 hr (op_pow_nonneg h0 h1 hr hf t) X

/-- The probability that the process started from `X` is in `B` at time `t`. -/
theorem chain_at [Nonempty V] (hd : ∀ u, 0 < G.degree u) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (hr : 0 < r) (B : Set (Finset V)) [DecidablePred (· ∈ B)] (X : Finset V) (t : ℕ) :
    chain (step G lam r) (Measure.dirac X) {ω | ω t ∈ B} =
      ENNReal.ofReal ((op G lam r ^ t) (fun Y => if Y ∈ B then 1 else 0) X) := by
  have h2 := lintegral_chain (μ₀ := Measure.dirac X) (step_isProbabilityMeasure hd h0 h1 hr) t
    (fun Y => ENNReal.ofReal (if Y ∈ B then 1 else 0))
  rw [avg_iterate hd h0 h1 hr (fun Y => by split_ifs <;> norm_num), lintegral_dirac] at h2
  rw [← h2, ← lintegral_indicator_one (measurableSet_at t _)]
  refine lintegral_congr fun ω => ?_
  by_cases h : ω t ∈ B
  · rw [Set.indicator_of_mem (by exact h), ite_eq_left h]
    simp
  · rw [Set.indicator_of_notMem (by exact h), ite_eq_right h]
    simp

/-! ### Being undecided -/

/-- One when both types are present, zero otherwise. -/
noncomputable def undecided (X : Finset V) : ℝ := if X = ∅ ∨ X = univ then 0 else 1

theorem undecided_nonneg (X : Finset V) : 0 ≤ undecided X := by
  unfold undecided
  split_ifs <;> norm_num

/-- The probability that both types are present at time `t`, started from the set `X`. -/
noncomputable def alive (G : SimpleGraph V) [DecidableRel G.Adj] (lam r : ℝ) (t : ℕ)
    (X : Finset V) : ℝ := (op G lam r ^ t) undecided X

theorem alive_nonneg (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (hr : 0 < r) (t : ℕ) (X : Finset V) :
    0 ≤ alive G lam r t X := op_pow_nonneg h0 h1 hr undecided_nonneg t X

theorem absorptionTime_eq [Nonempty V] (hd : ∀ u, 0 < G.degree u) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (hr : 0 < r) (X : Finset V) :
    absorptionTime G lam r X = ∑' t, ENNReal.ofReal (alive G lam r t X) := by
  classical
  unfold absorptionTime
  rw [lintegral_hitTime (step_isProbabilityMeasure hd h0 h1 hr) (step_absorbing hd h0 h1 hr)]
  refine tsum_congr fun t => ?_
  rw [chain_at hd h0 h1 hr]
  have e : (fun Y : Finset V => if Y ∈ ({∅, univ}ᶜ : Set (Finset V)) then (1 : ℝ) else 0) =
      undecided := by
    funext Y
    unfold undecided
    by_cases h : Y = ∅ ∨ Y = univ
    · rw [ite_eq_left h, ite_eq_right]
      exact fun h2 => h2 h
    · rw [ite_eq_right h, ite_eq_left]
      exact h
  rw [e]
  rfl

/-- A lower bound from finitely many times. -/
theorem le_absorptionTime [Nonempty V] (hd : ∀ u, 0 < G.degree u) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (hr : 0 < r) (X : Finset V) (n : ℕ) :
    ENNReal.ofReal (∑ t ∈ range n, alive G lam r t X) ≤ absorptionTime G lam r X := by
  rw [absorptionTime_eq hd h0 h1 hr, ENNReal.ofReal_sum_of_nonneg]
  · exact ENNReal.sum_le_tsum _
  · exact fun t _ => alive_nonneg h0 h1 hr t X

/-- **A function that drops while both types are present bounds the time.** -/
theorem sum_alive_le (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (hr : 0 < r) {ψ : Finset V → ℝ}
    (hψ : ∀ X, 0 ≤ ψ X) {c : ℝ} (hc : 0 < c)
    (h : ∀ X, op G lam r ψ X + c * undecided X ≤ ψ X) (X : Finset V) (n : ℕ) :
    ∑ t ∈ range n, alive G lam r t X ≤ ψ X / c := by
  have key : ∑ t ∈ range n, c * alive G lam r t X + (op G lam r ^ n) ψ X ≤ ψ X := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ]
      have h2 : (op G lam r ^ (n + 1)) ψ X + c * alive G lam r n X ≤ (op G lam r ^ n) ψ X := by
        have h3 := op_pow_mono (G := G) h0 h1 hr h n X
        have h4 : (op G lam r ^ n) (fun X => op G lam r ψ X + c * undecided X) X =
            (op G lam r ^ (n + 1)) ψ X + c * alive G lam r n X := by
          have h5 : (fun X => op G lam r ψ X + c * undecided X) =
              op G lam r ψ + c • undecided := by
            funext Y
            simp
          rw [h5, map_add, map_smul, pow_succ]
          rfl
        rw [← h4]
        exact h3
      linarith
  rw [le_div_iff₀ hc]
  have h3 := op_pow_nonneg (G := G) h0 h1 hr hψ n X
  rw [← mul_sum] at key
  linarith

/-- **An upper bound from a function that drops while undecided.** -/
theorem absorptionTime_le [Nonempty V] (hd : ∀ u, 0 < G.degree u) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (hr : 0 < r) {ψ : Finset V → ℝ} (hψ : ∀ X, 0 ≤ ψ X) {c : ℝ} (hc : 0 < c)
    (h : ∀ X, op G lam r ψ X + c * undecided X ≤ ψ X) (X : Finset V) :
    absorptionTime G lam r X ≤ ENNReal.ofReal (ψ X / c) := by
  rw [absorptionTime_eq hd h0 h1 hr]
  refine ENNReal.tsum_le_of_sum_range_le fun n => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun t _ => alive_nonneg h0 h1 hr t X]
  exact ENNReal.ofReal_le_ofReal (sum_alive_le h0 h1 hr hψ hc h X n)

end Mixed
