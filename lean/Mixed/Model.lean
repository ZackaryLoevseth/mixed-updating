import Mixed.Chain

/-!
Mixed updating on a graph: with probability `lam` a Birth-death step, otherwise a death-Birth step.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace Mixed

variable {V : Type*} [Fintype V] [DecidableEq V]

instance : MeasurableSpace (Finset V) := ⊤
instance : DiscreteMeasurableSpace (Finset V) := ⟨fun _ => trivial⟩

/-! ### Definitions -/

/-- The fitness of `u` when `X` is the set of mutants: `r` for a mutant, `1` for a resident. -/
noncomputable def fitness (r : ℝ) (X : Finset V) (u : V) : ℝ≥0∞ :=
  if u ∈ X then ENNReal.ofReal r else 1

/-- The set of mutants after `v` has taken the type of `u`. -/
def replace (X : Finset V) (u v : V) : Finset V := if u ∈ X then insert v X else X.erase v

/-- **A Birth-death step** when `X` is the set of mutants.  An individual `u` is chosen with
probability proportional to its fitness, then a neighbour `v` of `u` uniformly at random, and `v`
takes the type of `u`. -/
noncomputable def birthDeath (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℝ) (X : Finset V) :
    Measure (Finset V) :=
  ∑ u, ∑ v ∈ G.neighborFinset u,
    (fitness r X u / (∑ w, fitness r X w) * (G.degree u : ℝ≥0∞)⁻¹) • Measure.dirac (replace X u v)

/-- **A death-Birth step** when `X` is the set of mutants.  An individual `v` is chosen uniformly at
random, then a neighbour `u` of `v` with probability proportional to its fitness, and `v` takes the
type of `u`. -/
noncomputable def deathBirth (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℝ) (X : Finset V) :
    Measure (Finset V) :=
  ∑ v, ∑ u ∈ G.neighborFinset v, ((Fintype.card V : ℝ≥0∞)⁻¹ *
    (fitness r X u / ∑ w ∈ G.neighborFinset v, fitness r X w)) • Measure.dirac (replace X u v)

/-- **One step of mixed updating**: Birth-death with probability `lam`, otherwise death-Birth. -/
noncomputable def step (G : SimpleGraph V) [DecidableRel G.Adj] (lam r : ℝ) (X : Finset V) :
    Measure (Finset V) :=
  ENNReal.ofReal lam • birthDeath G r X + ENNReal.ofReal (1 - lam) • deathBirth G r X

/-- **The expected absorption time**: the mean number of steps until the mutants have died out or
have taken over, started from the set `X₀` of mutants.  Every step counts. -/
noncomputable def absorptionTime (G : SimpleGraph V) [DecidableRel G.Adj] (lam r : ℝ)
    (X₀ : Finset V) : ℝ≥0∞ :=
  ∫⁻ ω, hitTime {∅, univ} ω ∂chain (step G lam r) (Measure.dirac X₀)

/-- **The fixation probability**: the probability that the mutants, started from the set `X₀`, take
over the whole graph. -/
noncomputable def fixationProb (G : SimpleGraph V) [DecidableRel G.Adj] (lam r : ℝ)
    (X₀ : Finset V) : ℝ≥0∞ :=
  chain (step G lam r) (Measure.dirac X₀) (reach univ)

/-! ### Real weights -/

/-- The fitness as a real number. -/
noncomputable def fit (r : ℝ) (X : Finset V) (u : V) : ℝ := if u ∈ X then r else 1

theorem fit_pos {r : ℝ} (hr : 0 < r) (X : Finset V) (u : V) : 0 < fit r X u := by
  unfold fit
  split_ifs
  · exact hr
  · exact one_pos

theorem fitness_eq (r : ℝ) (X : Finset V) (u : V) :
    fitness r X u = ENNReal.ofReal (fit r X u) := by
  unfold fitness fit
  split_ifs <;> simp

/-- The probability that in one step `v` takes the type of `u`. -/
noncomputable def coef (G : SimpleGraph V) [DecidableRel G.Adj] (lam r : ℝ) (X : Finset V)
    (u v : V) : ℝ :=
  if G.Adj u v then
    lam * (fit r X u / (∑ w, fit r X w) * (G.degree u : ℝ)⁻¹) +
      (1 - lam) * ((Fintype.card V : ℝ)⁻¹ * (fit r X u / ∑ w ∈ G.neighborFinset v, fit r X w))
  else 0

/-- One step, acting on real functions. -/
noncomputable def op (G : SimpleGraph V) [DecidableRel G.Adj] (lam r : ℝ) :
    Module.End ℝ (Finset V → ℝ) where
  toFun f X := ∑ u, ∑ v, coef G lam r X u v * f (replace X u v)
  map_add' f g := by
    funext X
    simp only [Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' c f := by
    funext X
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring

variable {G : SimpleGraph V} [DecidableRel G.Adj] {lam r : ℝ}

theorem op_apply (f : Finset V → ℝ) (X : Finset V) :
    op G lam r f X = ∑ u, ∑ v, coef G lam r X u v * f (replace X u v) := rfl

theorem coef_nonneg (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (hr : 0 < r) (X : Finset V) (u v : V) :
    0 ≤ coef G lam r X u v := by
  unfold coef
  have h := fit_pos hr X
  have h2 : 0 ≤ ∑ w, fit r X w := sum_nonneg fun w _ => (h w).le
  have h3 : 0 ≤ ∑ w ∈ G.neighborFinset v, fit r X w := sum_nonneg fun w _ => (h w).le
  have h4 := (h u).le
  split_ifs
  · have : 0 ≤ 1 - lam := by linarith
    positivity
  · exact le_rfl

theorem op_nonneg (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (hr : 0 < r) {f : Finset V → ℝ}
    (hf : ∀ X, 0 ≤ f X) (X : Finset V) : 0 ≤ op G lam r f X :=
  sum_nonneg fun u _ => sum_nonneg fun v _ => mul_nonneg (coef_nonneg h0 h1 hr X u v) (hf _)

theorem op_mono (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (hr : 0 < r) {f g : Finset V → ℝ}
    (h : ∀ X, f X ≤ g X) (X : Finset V) : op G lam r f X ≤ op G lam r g X :=
  sum_le_sum fun u _ => sum_le_sum fun v _ =>
    mul_le_mul_of_nonneg_left (h _) (coef_nonneg h0 h1 hr X u v)

/-! ### The measure and the operator -/

theorem lintegral_birthDeath [Nonempty V] (hd : ∀ u, 0 < G.degree u) (hr : 0 < r)
    {f : Finset V → ℝ} (hf : ∀ X, 0 ≤ f X) (X : Finset V) :
    ∫⁻ Y, ENNReal.ofReal (f Y) ∂birthDeath G r X = ENNReal.ofReal (∑ u, ∑ v,
      if G.Adj u v then fit r X u / (∑ w, fit r X w) * (G.degree u : ℝ)⁻¹ * f (replace X u v)
      else 0) := by
  have hS : 0 < ∑ w, fit r X w := by
    obtain ⟨a⟩ := ‹Nonempty V›
    exact sum_pos (fun u _ => fit_pos hr X u) ⟨a, mem_univ a⟩
  have hp := fit_pos hr X
  unfold birthDeath
  rw [lintegral_finsetSum_measure, ENNReal.ofReal_sum_of_nonneg]
  · refine sum_congr rfl fun u _ => ?_
    have := hp u
    rw [lintegral_finsetSum_measure, ← sum_filter, ← SimpleGraph.neighborFinset_eq_filter,
      ENNReal.ofReal_sum_of_nonneg]
    · refine sum_congr rfl fun v _ => ?_
      rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_div_of_pos hS,
        ENNReal.ofReal_inv_of_pos (by exact_mod_cast hd u), ENNReal.ofReal_natCast,
        ENNReal.ofReal_sum_of_nonneg fun w _ => (hp w).le]
      simp_rw [fitness_eq]
    · exact fun v _ => mul_nonneg (by positivity) (hf _)
  · intro u _
    have := hp u
    exact sum_nonneg fun v _ => by
      split_ifs
      · exact mul_nonneg (by positivity) (hf _)
      · exact le_rfl

theorem lintegral_deathBirth [Nonempty V] (hr : 0 < r)
    {f : Finset V → ℝ} (hf : ∀ X, 0 ≤ f X) (X : Finset V) :
    ∫⁻ Y, ENNReal.ofReal (f Y) ∂deathBirth G r X = ENNReal.ofReal (∑ u, ∑ v,
      if G.Adj u v then (Fintype.card V : ℝ)⁻¹ * (fit r X u / ∑ w ∈ G.neighborFinset v, fit r X w) *
        f (replace X u v) else 0) := by
  have hp := fit_pos hr X
  have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hs : ∀ v, 0 ≤ ∑ w ∈ G.neighborFinset v, fit r X w := fun v => sum_nonneg fun w _ => (hp w).le
  unfold deathBirth
  rw [sum_comm (γ := V), lintegral_finsetSum_measure, ENNReal.ofReal_sum_of_nonneg]
  · refine sum_congr rfl fun v _ => ?_
    have e : ∀ u, (if G.Adj u v then (Fintype.card V : ℝ)⁻¹ *
        (fit r X u / ∑ w ∈ G.neighborFinset v, fit r X w) * f (replace X u v) else 0) =
        if G.Adj v u then (Fintype.card V : ℝ)⁻¹ *
        (fit r X u / ∑ w ∈ G.neighborFinset v, fit r X w) * f (replace X u v) else 0 := by
      intro u
      simp only [G.adj_comm u v]
    simp only [e]
    rw [lintegral_finsetSum_measure, ← sum_filter, ← SimpleGraph.neighborFinset_eq_filter,
      ENNReal.ofReal_sum_of_nonneg]
    · refine sum_congr rfl fun u hu => ?_
      have := hp u
      have hS : 0 < ∑ w ∈ G.neighborFinset v, fit r X w := sum_pos (fun w _ => hp w) ⟨u, hu⟩
      rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_div_of_pos hS,
        ENNReal.ofReal_inv_of_pos hN, ENNReal.ofReal_natCast,
        ENNReal.ofReal_sum_of_nonneg fun w _ => (hp w).le]
      simp_rw [fitness_eq]
    · intro u _
      have := hp u
      have := hs v
      exact mul_nonneg (by positivity) (hf _)
  · intro v _
    exact sum_nonneg fun u _ => by
      have := hp u
      have := hs v
      split_ifs
      · exact mul_nonneg (by positivity) (hf _)
      · exact le_rfl

theorem lintegral_step [Nonempty V] (hd : ∀ u, 0 < G.degree u) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (hr : 0 < r) {f : Finset V → ℝ} (hf : ∀ X, 0 ≤ f X) (X : Finset V) :
    ∫⁻ Y, ENNReal.ofReal (f Y) ∂step G lam r X = ENNReal.ofReal (op G lam r f X) := by
  have hp := fit_pos hr X
  have hs : ∀ v, 0 ≤ ∑ w ∈ G.neighborFinset v, fit r X w := fun v => sum_nonneg fun w _ => (hp w).le
  have hS : 0 ≤ ∑ w, fit r X w := sum_nonneg fun w _ => (hp w).le
  unfold step
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_birthDeath hd hr hf, lintegral_deathBirth hr hf, smul_eq_mul, smul_eq_mul,
    ← ENNReal.ofReal_mul h0, ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_add]
  · congr 1
    rw [op_apply, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun u _ => ?_
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    unfold coef
    split_ifs
    · ring
    · ring
  · refine mul_nonneg h0 (sum_nonneg fun u _ => sum_nonneg fun v _ => ?_)
    have := hp u
    split_ifs
    · exact mul_nonneg (by positivity) (hf _)
    · exact le_rfl
  · refine mul_nonneg (by linarith) (sum_nonneg fun u _ => sum_nonneg fun v _ => ?_)
    have := hp u
    have := hs v
    split_ifs
    · exact mul_nonneg (by positivity) (hf _)
    · exact le_rfl

end Mixed
