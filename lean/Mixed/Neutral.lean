import Mixed.Process

/-!
Equal fitness (`r = 1`): the type of a single vertex is followed back in time along one line, which
is a Markov chain on the vertices.
-/

open Finset

namespace Mixed

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {lam : ℝ}

/-- At equal fitness, the probability that in one step `v` takes the type of `u`. -/
noncomputable def rate (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ) (u v : V) : ℝ :=
  if G.Adj u v then (lam / G.degree u + (1 - lam) / G.degree v) / Fintype.card V else 0

theorem rate_nonneg (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (u v : V) : 0 ≤ rate G lam u v := by
  unfold rate
  have : 0 ≤ 1 - lam := by linarith
  split_ifs
  · positivity
  · exact le_rfl

theorem coef_neutral (X : Finset V) (u v : V) : coef G lam 1 X u v = rate G lam u v := by
  unfold coef rate fit
  simp only [ite_self, sum_const, card_univ, SimpleGraph.card_neighborFinset_eq_degree,
    nsmul_eq_mul, mul_one]
  split_ifs
  · ring
  · rfl

theorem op_neutral (f : Finset V → ℝ) (X : Finset V) :
    op G lam 1 f X = ∑ u, ∑ v, rate G lam u v * f (replace X u v) := by
  rw [op_apply]
  simp_rw [coef_neutral]

theorem sum_rate [Nonempty V] (hd : ∀ u, 0 < G.degree u) : ∑ u, ∑ v, rate G lam u v = 1 := by
  rw [← sum_coef (lam := lam) hd one_pos (∅ : Finset V)]
  simp_rw [coef_neutral]

/-- The indicator of a set. -/
def ind (X : Finset V) (x : V) : ℝ := if x ∈ X then 1 else 0

theorem ind_nonneg (X : Finset V) (x : V) : 0 ≤ ind X x := by
  unfold ind
  split_ifs <;> norm_num

theorem ind_le_one (X : Finset V) (x : V) : ind X x ≤ 1 := by
  unfold ind
  split_ifs <;> norm_num

theorem ind_of_mem {X : Finset V} {x : V} (h : x ∈ X) : ind X x = 1 := ite_eq_left h

theorem ind_of_notMem {X : Finset V} {x : V} (h : x ∉ X) : ind X x = 0 := ite_eq_right h

theorem ind_replace (X : Finset V) (u v x : V) :
    ind (replace X u v) x = if x = v then ind X u else ind X x := by
  unfold ind replace
  by_cases hx : x = v
  · subst hx
    by_cases hu : u ∈ X <;> simp [hu]
  · by_cases hu : u ∈ X <;> simp [hu, hx]

/-- One step of the line: from `x` it moves to `u` when `x` takes the type of `u`. -/
noncomputable def line (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ) :
    Module.End ℝ (V → ℝ) where
  toFun f x := f x + ∑ u, rate G lam u x * (f u - f x)
  map_add' f g := by
    funext x
    simp only [Pi.add_apply]
    rw [add_add_add_comm, ← sum_add_distrib]
    exact congrArg _ (sum_congr rfl fun u _ => by ring)
  map_smul' c f := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add, mul_sum]
    exact congrArg _ (sum_congr rfl fun u _ => by ring)

theorem line_apply (f : V → ℝ) (x : V) :
    line G lam f x = f x + ∑ u, rate G lam u x * (f u - f x) := rfl

theorem line_pow_succ (t : ℕ) (f : V → ℝ) :
    (line G lam ^ (t + 1)) f = line G lam ((line G lam ^ t) f) := by
  rw [pow_succ']
  rfl

theorem op_ind [Nonempty V] (hd : ∀ u, 0 < G.degree u) (x : V) :
    op G lam 1 (fun X => ind X x) =
      fun X => ind X x + ∑ u, rate G lam u x * (ind X u - ind X x) := by
  funext X
  rw [op_neutral]
  have h1 : ∀ u v, rate G lam u v * ind (replace X u v) x =
      rate G lam u v * ind X x + if x = v then rate G lam u v * (ind X u - ind X x) else 0 := by
    intro u v
    rw [ind_replace]
    split_ifs
    · ring
    · ring
  simp_rw [h1, sum_add_distrib, sum_ite_eq, mem_univ, ite_true, ← sum_mul]
  rw [sum_rate hd, one_mul]

/-- **The type at `x` after `t` steps is the type at the start of the place where the line from `x`
is after `t` steps.** -/
theorem op_pow_ind [Nonempty V] (hd : ∀ u, 0 < G.degree u) (t : ℕ) (X : Finset V) (x : V) :
    (op G lam 1 ^ t) (fun Y => ind Y x) X = (line G lam ^ t) (ind X) x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    rw [line_pow_succ, line_apply, pow_succ]
    change (op G lam 1 ^ t) (op G lam 1 fun Y => ind Y x) X = _
    have h1 : (op G lam 1 fun Y => ind Y x) = (fun Y => ind Y x) +
        ∑ u, rate G lam u x • ((fun Y => ind Y u) - fun Y => ind Y x) := by
      rw [op_ind hd]
      funext Y
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [h1, map_add, map_sum, Pi.add_apply, Finset.sum_apply, ih]
    refine congrArg _ (sum_congr rfl fun u _ => ?_)
    rw [map_smul, map_sub, Pi.smul_apply, Pi.sub_apply, ih, ih, smul_eq_mul]

theorem sum_rate_le_one [Nonempty V] (hd : ∀ u, 0 < G.degree u) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (x : V) : ∑ u, rate G lam u x ≤ 1 := by
  rw [← sum_rate (lam := lam) hd, sum_comm]
  exact single_le_sum (f := fun x => ∑ u, rate G lam u x)
    (fun y _ => sum_nonneg fun u _ => rate_nonneg h0 h1 u y) (mem_univ x)

theorem line_mono [Nonempty V] (hd : ∀ u, 0 < G.degree u) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    {f g : V → ℝ} (h : ∀ x, f x ≤ g x) (x : V) : line G lam f x ≤ line G lam g x := by
  have e : ∀ f : V → ℝ, line G lam f x =
      (1 - ∑ u, rate G lam u x) * f x + ∑ u, rate G lam u x * f u := by
    intro f
    rw [line_apply]
    simp_rw [mul_sub, sum_sub_distrib, ← sum_mul]
    ring
  rw [e, e]
  have h2 := sum_rate_le_one hd h0 h1 x
  exact add_le_add (mul_le_mul_of_nonneg_left (h x) (by linarith))
    (sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (h u) (rate_nonneg h0 h1 u x))

theorem line_const (c : ℝ) : line G lam (fun _ => c) = fun _ => c := by
  funext x
  rw [line_apply]
  simp

theorem line_pow_const (c : ℝ) (t : ℕ) : (line G lam ^ t) (fun _ => c) = fun _ => c := by
  induction t with
  | zero => rfl
  | succ t ih => rw [line_pow_succ, ih, line_const]

theorem line_pow_mono [Nonempty V] (hd : ∀ u, 0 < G.degree u) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    {f g : V → ℝ} (h : ∀ x, f x ≤ g x) (t : ℕ) (x : V) :
    (line G lam ^ t) f x ≤ (line G lam ^ t) g x := by
  induction t generalizing x with
  | zero => exact h x
  | succ t ih =>
    rw [line_pow_succ, line_pow_succ]
    exact line_mono hd h0 h1 ih x

end Mixed
