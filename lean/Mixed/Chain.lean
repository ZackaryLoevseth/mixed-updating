import Mathlib

/-!
Finite Markov chains as probability measures on trajectories, and the expected time to absorption.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace Mixed

set_option linter.unusedSectionVars false

variable {S : Type*} [MeasurableSpace S] [DiscreteMeasurableSpace S] [Countable S]

open Classical in
/-- The transition laws `κ` as a kernel.  A state whose law is not a probability measure is frozen;
this never happens in the chains used here. -/
noncomputable def toKernel (κ : S → Measure S) : Kernel S S :=
  Kernel.ofFunOfCountable fun s => if IsProbabilityMeasure (κ s) then κ s else Measure.dirac s

theorem toKernel_apply {κ : S → Measure S} (h : ∀ s, IsProbabilityMeasure (κ s)) (s : S) :
    toKernel κ s = κ s := by
  classical
  exact ite_eq_left (h s)

instance (κ : S → Measure S) : IsMarkovKernel (toKernel κ) := by
  classical
  refine ⟨fun s => ?_⟩
  change IsProbabilityMeasure (if IsProbabilityMeasure (κ s) then κ s else Measure.dirac s)
  split_ifs with h
  · exact h
  · infer_instance

/-- The law of the trajectory `ω 0, ω 1, ω 2, …` of the Markov chain with transition laws `κ`
and initial law `μ₀`. -/
noncomputable def chain (κ : S → Measure S) (μ₀ : Measure S) : Measure (ℕ → S) :=
  Kernel.trajMeasure (X := fun _ => S) μ₀ fun n =>
    (toKernel κ).comap (fun h : (i : Iic n) → S => h ⟨n, mem_Iic.2 le_rfl⟩) (measurable_pi_apply _)

variable {κ : S → Measure S} {μ₀ : Measure S} [IsProbabilityMeasure μ₀]

instance : IsProbabilityMeasure (chain κ μ₀) := by
  unfold chain
  infer_instance

/-- The Markov property in the form used below. -/
theorem lintegral_chain_succ (hκ : ∀ s, IsProbabilityMeasure (κ s)) (t : ℕ) (f g : S → ℝ≥0∞) :
    ∫⁻ ω, f (ω t) * g (ω (t + 1)) ∂chain κ μ₀ = ∫⁻ ω, f (ω t) * ∫⁻ y, g y ∂κ (ω t) ∂chain κ μ₀ := by
  have hf : Measurable f := measurable_of_countable f
  have hg : Measurable g := measurable_of_countable g
  have h := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure (X := fun _ => S)
    (μ₀ := μ₀) (κ := fun n => (toKernel κ).comap
      (fun h : (i : Iic n) → S => h ⟨n, mem_Iic.2 le_rfl⟩) (measurable_pi_apply _)) (a := t)
  have hF : Measurable fun p : ((i : Iic t) → S) × S =>
      f (p.1 ⟨t, mem_Iic.2 le_rfl⟩) * g p.2 := by fun_prop
  have h2 := congrArg (fun m => ∫⁻ p, f (p.1 ⟨t, mem_Iic.2 le_rfl⟩) * g p.2 ∂m) h
  beta_reduce at h2
  rw [Measure.lintegral_compProd hF, lintegral_map hF (by fun_prop),
    lintegral_map (Measurable.lintegral_kernel_prod_right' hF) (by fun_prop)] at h2
  change _ = ∫⁻ ω, f (ω t) * g (ω (t + 1)) ∂chain κ μ₀ at h2
  rw [← h2]
  refine lintegral_congr fun ω => ?_
  rw [Kernel.comap_apply, toKernel_apply hκ]
  change ∫⁻ b, f (ω t) * g b ∂κ (ω t) = _
  exact lintegral_const_mul _ hg

theorem lintegral_chain_zero (f : S → ℝ≥0∞) : ∫⁻ ω, f (ω 0) ∂chain κ μ₀ = ∫⁻ s, f s ∂μ₀ := by
  have hf : Measurable f := measurable_of_countable f
  have hf0 : Measurable fun ω : ℕ → S => f (ω 0) := hf.comp (measurable_pi_apply 0)
  have hf1 : Measurable fun h : (i : Iic 0) → S => f (h ⟨0, mem_Iic.2 le_rfl⟩) :=
    hf.comp (measurable_pi_apply _)
  unfold chain Kernel.trajMeasure
  rw [Measure.lintegral_bind (Kernel.aemeasurable _) hf0.aemeasurable,
    lintegral_map (Measurable.lintegral_kernel hf0) (MeasurableEquiv.measurable _)]
  refine lintegral_congr fun s => ?_
  have h2 : ∀ m : Measure (ℕ → S), ∫⁻ ω, f (ω 0) ∂m =
      ∫⁻ h, f (h ⟨0, mem_Iic.2 le_rfl⟩) ∂(m.map (Preorder.frestrictLe (π := fun _ => S) 0)) := by
    intro m
    rw [lintegral_map hf1 (by fun_prop)]
    rfl
  rw [h2, Kernel.traj_map_frestrictLe_apply, Kernel.partialTraj_self, Kernel.id_apply,
    lintegral_dirac' _ hf1]
  rfl

/-! ### Laws at a fixed time -/

/-- One step of the chain, acting on functions. -/
noncomputable def avg (κ : S → Measure S) (g : S → ℝ≥0∞) (s : S) : ℝ≥0∞ := ∫⁻ y, g y ∂κ s

theorem lintegral_chain (hκ : ∀ s, IsProbabilityMeasure (κ s)) (t : ℕ) (g : S → ℝ≥0∞) :
    ∫⁻ ω, g (ω t) ∂chain κ μ₀ = ∫⁻ s, (avg κ)^[t] g s ∂μ₀ := by
  induction t generalizing g with
  | zero => exact lintegral_chain_zero g
  | succ t ih =>
    have h := lintegral_chain_succ (μ₀ := μ₀) hκ t (fun _ => 1) g
    simp only [one_mul] at h
    rw [h, Function.iterate_succ_apply, ← ih]
    rfl

/-! ### Absorption -/

/-- The first time at which the trajectory is in `A`; it is `∞` if there is no such time. -/
noncomputable def hitTime (A : Set S) (ω : ℕ → S) : ℝ≥0∞ := ⨅ (t : ℕ) (_ : ω t ∈ A), (t : ℝ≥0∞)

theorem hitTime_eq_tsum (A : Set S) (ω : ℕ → S) :
    hitTime A ω = ∑' t : ℕ, {ω : ℕ → S | ∀ s ≤ t, ω s ∉ A}.indicator 1 ω := by
  classical
  by_cases h : ∃ t, ω t ∈ A
  · have h1 : hitTime A ω = (Nat.find h : ℝ≥0∞) := by
      apply le_antisymm
      · exact iInf₂_le (Nat.find h) (Nat.find_spec h)
      · refine le_iInf₂ fun t ht => ?_
        exact_mod_cast Nat.find_min' h ht
    rw [h1, tsum_eq_sum (s := range (Nat.find h))]
    · rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ≥0∞))]
      · simp
      · intro t ht
        rw [Set.indicator_of_mem]
        · rfl
        · intro s hs
          exact Nat.find_min h (hs.trans_lt (mem_range.1 ht))
    · intro t ht
      rw [Set.indicator_of_notMem]
      intro h2
      exact h2 (Nat.find h) (not_lt.1 fun h3 => ht (mem_range.2 h3)) (Nat.find_spec h)
  · push Not at h
    have h1 : hitTime A ω = ∞ := by
      simp only [hitTime, iInf_eq_top]
      exact fun t ht => absurd ht (h t)
    rw [h1, eq_comm]
    have h2 : (fun t : ℕ => {ω : ℕ → S | ∀ s ≤ t, ω s ∉ A}.indicator (1 : (ℕ → S) → ℝ≥0∞) ω) =
        fun _ => 1 := by
      funext t
      rw [Set.indicator_of_mem]
      · rfl
      · exact fun s _ => h s
    rw [h2]
    exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero

theorem measurable_at (f : S → ℝ≥0∞) (t : ℕ) : Measurable fun ω : ℕ → S => f (ω t) :=
  (measurable_of_countable f).comp (measurable_pi_apply t)

theorem measurableSet_at (t : ℕ) (B : Set S) : MeasurableSet {ω : ℕ → S | ω t ∈ B} :=
  (measurable_pi_apply t) (.of_discrete)

theorem measurableSet_before (A : Set S) (t : ℕ) :
    MeasurableSet {ω : ℕ → S | ∀ s ≤ t, ω s ∉ A} := by
  have : {ω : ℕ → S | ∀ s ≤ t, ω s ∉ A} = ⋂ s, ⋂ (_ : s ≤ t), {ω | ω s ∈ Aᶜ} := by
    ext ω
    simp
  rw [this]
  exact .iInter fun s => .iInter fun _ => measurableSet_at s _

/-- States of `A` are never left. -/
theorem ae_absorbed (hκ : ∀ s, IsProbabilityMeasure (κ s)) {A : Set S}
    (hA : ∀ a ∈ A, κ a = Measure.dirac a) :
    ∀ᵐ ω ∂chain κ μ₀, ∀ s, ω s ∈ A → ∀ t, s ≤ t → ω t = ω s := by
  classical
  have h1 : ∀ᵐ ω ∂chain κ μ₀, ∀ t, ∀ a ∈ A, ω t = a → ω (t + 1) = a := by
    rw [ae_all_iff]
    intro t
    rw [ae_ball_iff (Set.to_countable A)]
    intro a ha
    have h2 := lintegral_chain_succ (μ₀ := μ₀) hκ t (fun s => if s = a then 1 else 0)
      (fun s => if s = a then 0 else 1)
    have h3 : ∫⁻ ω, (if ω t = a then (1 : ℝ≥0∞) else 0) *
        ∫⁻ y, (if y = a then (0 : ℝ≥0∞) else 1) ∂κ (ω t) ∂chain κ μ₀ = 0 := by
      rw [← lintegral_zero (μ := chain κ μ₀)]
      refine lintegral_congr fun ω => ?_
      by_cases h : ω t = a
      · rw [h, hA a ha, lintegral_dirac]
        simp
      · simp [h]
    rw [h3, lintegral_eq_zero_iff] at h2
    · filter_upwards [h2] with ω hω h
      by_contra h4
      simp [h, h4] at hω
    · exact (measurable_at (fun s => if s = a then 1 else 0) t).mul
        (measurable_at (fun s => if s = a then 0 else 1) (t + 1))
  filter_upwards [h1] with ω hω s hs t hst
  induction t, hst using Nat.le_induction with
  | base => rfl
  | succ t _ ih => exact hω t (ω s) hs ih

/-- The trajectories that reach the state `a`. -/
def reach (a : S) : Set (ℕ → S) := {ω | ∃ t, ω t = a}

theorem measurableSet_reach (a : S) : MeasurableSet (reach a) := by
  have : reach a = ⋃ t, {ω : ℕ → S | ω t ∈ ({a} : Set S)} := by
    ext ω
    simp [reach]
  rw [this]
  exact .iUnion fun t => measurableSet_at t _

theorem measure_reach_before (hκ : ∀ s, IsProbabilityMeasure (κ s)) {A : Set S}
    (hA : ∀ a ∈ A, κ a = Measure.dirac a) {a : S} (ha : a ∈ A) (t : ℕ) :
    chain κ μ₀ (reach a ∩ {ω | ∀ s ≤ t, ω s ∉ A}) + chain κ μ₀ {ω | ω t ∈ ({a} : Set S)} =
      chain κ μ₀ (reach a) := by
  rw [← measure_union]
  · apply measure_congr
    filter_upwards [ae_absorbed (μ₀ := μ₀) hκ hA] with ω hω
    change (_ ∨ ω t = a) ↔ ω ∈ reach a
    constructor
    · rintro (h | h)
      · exact h.1
      · exact ⟨t, h⟩
    · intro h
      by_cases h1 : ∀ s ≤ t, ω s ∉ A
      · exact .inl ⟨h, h1⟩
      · push Not at h1
        obtain ⟨s, hs, hsA⟩ := h1
        obtain ⟨t', ht'⟩ := h
        right
        have h2 := hω s hsA (max s t') (le_max_left _ _)
        have h3 := hω t' (ht' ▸ ha) (max s t') (le_max_right _ _)
        rw [hω s hsA t hs, ← h2, h3, ht']
  · rw [Set.disjoint_left]
    rintro ω ⟨-, h⟩ h1
    exact h t le_rfl (by rw [Set.mem_singleton_iff.1 h1]; exact ha)
  · exact measurableSet_at t _

/-- The probability of reaching `a` is the limit of the probabilities of being there. -/
theorem measure_reach (hκ : ∀ s, IsProbabilityMeasure (κ s)) {a : S}
    (ha : κ a = Measure.dirac a) :
    chain κ μ₀ (reach a) = ⨆ t, chain κ μ₀ {ω | ω t ∈ ({a} : Set S)} := by
  have h1 : reach a = ⋃ t, {ω : ℕ → S | ω t ∈ ({a} : Set S)} := by
    ext ω
    simp [reach]
  rw [h1, measure_iUnion_eq_iSup_accumulate]
  refine iSup_congr fun t => measure_congr ?_
  filter_upwards [ae_absorbed (μ₀ := μ₀) (A := {a}) hκ (by simpa using ha)] with ω hω
  change ω ∈ Set.accumulate _ t ↔ ω t = a
  rw [Set.mem_accumulate]
  constructor
  · rintro ⟨s, hs, h⟩
    rw [hω s h t hs]
    exact h
  · exact fun h => ⟨t, le_rfl, h⟩

/-- The expected time to absorption is the sum of the probabilities of not being absorbed yet. -/
theorem lintegral_hitTime (hκ : ∀ s, IsProbabilityMeasure (κ s)) {A : Set S}
    (hA : ∀ a ∈ A, κ a = Measure.dirac a) :
    ∫⁻ ω, hitTime A ω ∂chain κ μ₀ = ∑' t, chain κ μ₀ {ω | ω t ∈ Aᶜ} := by
  simp_rw [hitTime_eq_tsum]
  rw [lintegral_tsum fun t => (measurable_one.indicator (measurableSet_before A t)).aemeasurable]
  refine tsum_congr fun t => ?_
  rw [lintegral_indicator_one (measurableSet_before A t)]
  apply measure_congr
  filter_upwards [ae_absorbed (μ₀ := μ₀) hκ hA] with ω hω
  change (∀ s ≤ t, ω s ∉ A) ↔ ω t ∈ Aᶜ
  constructor
  · exact fun h => h t le_rfl
  · intro h s hs hsA
    exact h (by rw [hω s hsA t hs]; exact hsA)

end Mixed
