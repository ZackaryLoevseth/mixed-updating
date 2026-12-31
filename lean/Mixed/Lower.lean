import Mixed.Neutral

/-!
Two disjoint sets of vertices that the line leaves slowly keep both types present for a long time.
-/

open Finset
open scoped ENNReal

namespace Mixed

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {lam : ℝ}
  {w : V → ℝ}

/-- Detailed balance of the weights `w` for the line. -/
def Balanced (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ) (w : V → ℝ) : Prop :=
  ∀ x u, w x * rate G lam u x = w u * rate G lam x u

/-- The flow out of `L` in one step of the line, under the weights `w`. -/
noncomputable def outflow (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ) (w : V → ℝ)
    (L : Finset V) : ℝ := ∑ x ∈ L, ∑ u ∈ Lᶜ, w x * rate G lam u x

theorem outflow_nonneg (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (hw : ∀ v, 0 ≤ w v) (L : Finset V) :
    0 ≤ outflow G lam w L :=
  sum_nonneg fun x _ => sum_nonneg fun u _ => mul_nonneg (hw x) (rate_nonneg h0 h1 u x)

theorem sum_antisymm (hb : Balanced G lam w) (L : Finset V) (f : V → ℝ) :
    ∑ x ∈ L, ∑ u ∈ L, w x * rate G lam u x * (f u - f x) = 0 := by
  have h : ∑ x ∈ L, ∑ u ∈ L, w x * rate G lam u x * (f u - f x) =
      -∑ x ∈ L, ∑ u ∈ L, w x * rate G lam u x * (f u - f x) := by
    conv_lhs => rw [sum_comm]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun u _ => ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [hb x u]
    ring
  linarith

/-- The weights are stationary. -/
theorem sum_line (hb : Balanced G lam w) (f : V → ℝ) :
    ∑ x, w x * line G lam f x = ∑ x, w x * f x := by
  have h := sum_antisymm hb univ f
  simp_rw [line_apply, mul_add, sum_add_distrib, mul_sum, ← mul_assoc]
  rw [h, add_zero]

theorem sum_line_pow (hb : Balanced G lam w) (f : V → ℝ) (t : ℕ) :
    ∑ x, w x * (line G lam ^ t) f x = ∑ x, w x * f x := by
  induction t with
  | zero => rfl
  | succ t ih => rw [line_pow_succ, sum_line hb, ih]

theorem sum_line_le (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (hw : ∀ v, 0 ≤ w v) (hb : Balanced G lam w)
    {f : V → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) (L : Finset V) :
    ∑ x ∈ L, w x * line G lam f x ≤ ∑ x ∈ L, w x * f x + outflow G lam w L := by
  have h := sum_antisymm hb L f
  have e : ∀ x, ∑ u, w x * rate G lam u x * (f u - f x) =
      ∑ u ∈ L, w x * rate G lam u x * (f u - f x) +
        ∑ u ∈ Lᶜ, w x * rate G lam u x * (f u - f x) := fun x => (sum_add_sum_compl L _).symm
  simp_rw [line_apply, mul_add, sum_add_distrib, mul_sum, ← mul_assoc, e, sum_add_distrib]
  rw [h, zero_add]
  refine add_le_add le_rfl (sum_le_sum fun x _ => sum_le_sum fun u _ => ?_)
  have h2 : f u - f x ≤ 1 := by linarith [hf0 x, hf1 u]
  exact mul_le_of_le_one_right (mul_nonneg (hw x) (rate_nonneg h0 h1 u x)) h2

/-- **The line leaves `L` slowly when the flow out of `L` is small.** -/
theorem sum_line_pow_le [Nonempty V] (hd : ∀ u, 0 < G.degree u) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (hw : ∀ v, 0 ≤ w v) (hb : Balanced G lam w) (L : Finset V) (t : ℕ) :
    ∑ x ∈ L, w x * (line G lam ^ t) (ind Lᶜ) x ≤ t * outflow G lam w L := by
  induction t with
  | zero =>
    rw [Nat.cast_zero, zero_mul]
    refine (sum_eq_zero fun x hx => ?_).le
    change w x * ind Lᶜ x = 0
    rw [ind_of_notMem (by simpa using hx), mul_zero]
  | succ t ih =>
    rw [line_pow_succ]
    refine (sum_line_le h0 h1 hw hb (fun x => ?_) (fun x => ?_) L).trans ?_
    · have h := line_pow_mono (G := G) hd h0 h1 (f := fun _ => 0) (ind_nonneg Lᶜ) t x
      rwa [line_pow_const] at h
    · have h := line_pow_mono (G := G) hd h0 h1 (g := fun _ => 1) (ind_le_one Lᶜ) t x
      rwa [line_pow_const] at h
    · push_cast
      linarith

theorem le_of_line [Nonempty V] (hd : ∀ u, 0 < G.degree u) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (hw : ∀ v, 0 < w v) (hb : Balanced G lam w) {L : Finset V} (hL : L.Nonempty) {q : ℝ} {t : ℕ}
    (h : ∀ x, q ≤ (line G lam ^ t) (ind Lᶜ) x) : q ≤ t * (outflow G lam w L / ∑ x ∈ L, w x) := by
  have h2 := sum_line_pow_le hd h0 h1 (fun v => (hw v).le) hb L t
  have h3 : 0 < ∑ x ∈ L, w x := sum_pos (fun x _ => hw x) hL
  have h4 : (∑ x ∈ L, w x) * q ≤ ∑ x ∈ L, w x * (line G lam ^ t) (ind Lᶜ) x := by
    rw [sum_mul]
    exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (hw x).le
  rw [← mul_div_assoc, le_div_iff₀ h3]
  linarith

/-! ### Dying out and taking over -/

/-- The probability of having died out by time `t`. -/
noncomputable def gone (G : SimpleGraph V) [DecidableRel G.Adj] (lam r : ℝ) (t : ℕ)
    (X : Finset V) : ℝ := (op G lam r ^ t) (fun Y => if Y = ∅ then 1 else 0) X

/-- The probability of having taken over by time `t`. -/
noncomputable def taken (G : SimpleGraph V) [DecidableRel G.Adj] (lam r : ℝ) (t : ℕ)
    (X : Finset V) : ℝ := (op G lam r ^ t) (fun Y => if Y = univ then 1 else 0) X

theorem alive_eq [Nonempty V] (hd : ∀ u, 0 < G.degree u) {r : ℝ} (hr : 0 < r) (t : ℕ)
    (X : Finset V) : alive G lam r t X = 1 - gone G lam r t X - taken G lam r t X := by
  have h : (undecided : Finset V → ℝ) = (fun _ => 1) - (fun Y => if Y = ∅ then 1 else 0) -
      fun Y => if Y = univ then 1 else 0 := by
    funext Y
    simp only [Pi.sub_apply, undecided]
    by_cases h1 : Y = ∅
    · have h2 : Y ≠ univ := by
        rw [h1]
        exact univ_nonempty.ne_empty.symm
      simp [h1, h2, h1 ▸ h2]
    · by_cases h2 : Y = univ
      · simp [h2, univ_nonempty.ne_empty]
      · simp [h1, h2]
  unfold alive gone taken
  rw [h, map_sub, map_sub, op_pow_const hd hr]
  rfl

theorem gone_le_line [Nonempty V] (hd : ∀ u, 0 < G.degree u) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (t : ℕ) (X : Finset V) (x : V) : gone G lam 1 t X ≤ (line G lam ^ t) (ind Xᶜ) x := by
  have h2 : (line G lam ^ t) (ind Xᶜ) x =
      (op G lam 1 ^ t) ((fun _ => 1) - fun Y => ind Y x) X := by
    rw [map_sub, op_pow_const hd one_pos, Pi.sub_apply, op_pow_ind hd]
    have h3 : ind Xᶜ = (fun _ => 1) - ind X := by
      funext y
      unfold ind
      by_cases hy : y ∈ X <;> simp [hy]
    rw [h3, map_sub, line_pow_const]
    rfl
  rw [h2]
  refine op_pow_mono h0 h1 one_pos (fun Y => ?_) t X
  rw [Pi.sub_apply]
  split_ifs with h
  · subst h
    simp [ind]
  · linarith [ind_le_one Y x]

theorem taken_le_line [Nonempty V] (hd : ∀ u, 0 < G.degree u) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (t : ℕ) (X : Finset V) (x : V) : taken G lam 1 t X ≤ (line G lam ^ t) (ind X) x := by
  rw [← op_pow_ind hd]
  refine op_pow_mono h0 h1 one_pos (fun Y => ?_) t X
  split_ifs with h
  · subst h
    simp [ind]
  · exact ind_nonneg Y x

theorem ind_mono {X Y : Finset V} (h : X ⊆ Y) (x : V) : ind X x ≤ ind Y x := by
  by_cases hx : x ∈ X
  · rw [ind_of_mem hx, ind_of_mem (h hx)]
  · rw [ind_of_notMem hx]
    exact ind_nonneg Y x

/-- **Started from `L`, both types are still present for a long time.** -/
theorem alive_ge_of_sets [Nonempty V] (hd : ∀ u, 0 < G.degree u) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (hw : ∀ v, 0 < w v) (hb : Balanced G lam w) {L R : Finset V} (hL : L.Nonempty)
    (hR : R.Nonempty) (hLR : Disjoint L R) (t : ℕ) :
    1 - t * (outflow G lam w L / ∑ x ∈ L, w x + outflow G lam w R / ∑ x ∈ R, w x) ≤
      alive G lam 1 t L := by
  have h2 := le_of_line hd h0 h1 hw hb hL (gone_le_line (G := G) hd h0 h1 t L)
  have h3 := le_of_line hd h0 h1 hw hb hR (q := taken G lam 1 t L) (t := t) fun x =>
    (taken_le_line hd h0 h1 t L x).trans (line_pow_mono hd h0 h1
      (ind_mono fun y hy => mem_compl.2 (disjoint_left.1 hLR hy)) t x)
  rw [alive_eq hd one_pos]
  linarith

/-- **Started from a set `X` outside `R`, both types are still present for a long time with the
probability `w(X) / w(V)`.** -/
theorem alive_ge_of_notMem [Nonempty V] (hd : ∀ u, 0 < G.degree u) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (hw : ∀ v, 0 < w v) (hb : Balanced G lam w) {X R : Finset V} (hR : R.Nonempty)
    (hX : Disjoint X R) (t : ℕ) :
    (∑ x ∈ X, w x) / ∑ x, w x - t * (outflow G lam w R / ∑ x ∈ R, w x) ≤ alive G lam 1 t X := by
  have h3 := le_of_line hd h0 h1 hw hb hR (q := taken G lam 1 t X) (t := t) fun x =>
    (taken_le_line hd h0 h1 t X x).trans (line_pow_mono hd h0 h1
      (ind_mono fun y hy => mem_compl.2 (disjoint_left.1 hX hy)) t x)
  have hW : 0 < ∑ x, w x := sum_pos (fun x _ => hw x) univ_nonempty
  have h4 : ∀ x, ind X x ≤ 1 := ind_le_one X
  have h5 : (∑ x ∈ X, w x) / ∑ x, w x ≤ 1 - gone G lam 1 t X := by
    rw [div_le_iff₀ hW]
    have h6 : ∑ x ∈ X, w x = ∑ x, w x * (line G lam ^ t) (ind X) x := by
      rw [sum_line_pow hb]
      simp [ind]
    rw [h6, mul_sum]
    refine sum_le_sum fun x _ => ?_
    have h7 := gone_le_line (G := G) hd h0 h1 t X x
    have h8 : (line G lam ^ t) (ind Xᶜ) x = 1 - (line G lam ^ t) (ind X) x := by
      have h9 : ind Xᶜ = (fun _ => 1) - ind X := by
        funext y
        unfold ind
        by_cases hy : y ∈ X <;> simp [hy]
      rw [h9, map_sub, line_pow_const]
      rfl
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith) (hw x).le
  rw [alive_eq hd one_pos]
  linarith

/-! ### From probabilities to the expected time -/

theorem exists_sum_ge {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    ∃ n : ℕ, p ^ 2 / (2 * q) ≤ ∑ t ∈ range n, (p - t * q) := by
  refine ⟨⌈p / q⌉₊, ?_⟩
  set n := ⌈p / q⌉₊
  have h1 : p / q ≤ n := Nat.le_ceil _
  have h2 : (n : ℝ) < p / q + 1 := Nat.ceil_lt_add_one (by positivity)
  have h3 : ∀ m : ℕ, ∑ t ∈ range m, (p - t * q) = m * p - q * (m * (m - 1)) / 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, ih]
      push_cast
      ring
  rw [h3]
  have h4 : p ≤ n * q := by rwa [div_le_iff₀ hq] at h1
  have h5 : (n - 1) * q ≤ p := by
    have : (n : ℝ) - 1 < p / q := by linarith
    rw [lt_div_iff₀ hq] at this
    exact this.le
  have h6 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h7 : q * (n * (n - 1)) ≤ n * p := by nlinarith
  have h8 : p ^ 2 / (2 * q) ≤ n * p / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  linarith

theorem absorptionTime_ge [Nonempty V] (hd : ∀ u, 0 < G.degree u) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) {X : Finset V}
    (h : ∀ t : ℕ, p - t * q ≤ alive G lam 1 t X) :
    ENNReal.ofReal (p ^ 2 / (2 * q)) ≤ absorptionTime G lam 1 X := by
  obtain ⟨n, hn⟩ := exists_sum_ge hp hq
  exact (ENNReal.ofReal_le_ofReal (hn.trans (sum_le_sum fun t _ => h t))).trans
    (le_absorptionTime hd h0 h1 one_pos X n)

end Mixed
