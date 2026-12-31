import Mixed.Fix

/-!
The fixation probability to first order in the fitness at `r = 1`, and why adding a mutant can lower
it.
-/

open Finset Filter
open scoped Topology

namespace Mixed

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {lam T : ℝ} {w : V → ℝ}

theorem mass_empty : mass w ∅ = 0 := by
  rw [mass_eq, sum_empty]

theorem mass_univ (hsum : ∑ x, w x = 1) : mass w univ = 1 := by
  rw [mass_eq, hsum]

theorem op_mass [Nonempty V] (hd : ∀ u, 0 < G.degree u) (hs : Stationary G lam w) (X : Finset V) :
    op G lam 1 (mass w) X = mass w X := by
  rw [op_neutral]
  simp_rw [mass_replace, mul_add, sum_add_distrib, ← sum_mul]
  rw [sum_rate hd, one_mul, hs.sum_zero (ind X), add_zero]

/-- At equal fitness the fixation probability of a set is its weight. -/
theorem fp_one [Nonempty V] (hT : Fast G lam T) (hd : ∀ u, 0 < G.degree u) (h0 : 0 ≤ lam)
    (h1 : lam ≤ 1) (hs : Stationary G lam w) (hsum : ∑ x, w x = 1) (X : Finset V) :
    fp G lam 1 X = mass w X := by
  have h := hT.bound hd h0 h1 (h := fp G lam 1 - mass w) (q := 0)
    (show fp G lam 1 ∅ - mass w ∅ = 0 by rw [fp_empty hd one_pos, mass_empty, sub_self])
    (show fp G lam 1 univ - mass w univ = 0 by rw [fp_univ hd one_pos, mass_univ hsum, sub_self])
    (fun Y => by
      rw [map_sub]
      change |fp G lam 1 Y - mass w Y - (op G lam 1 (fp G lam 1) Y - op G lam 1 (mass w) Y)| ≤ 0
      rw [op_fp hd h0 h1 one_pos, op_mass hd hs, sub_self, abs_zero]) X
  rw [zero_mul] at h
  have h2 : fp G lam 1 X - mass w X = 0 := abs_nonpos_iff.1 h
  linarith

/-! ### The source term -/

/-- The first-order change of one step, applied to the neutral fixation probability. -/
noncomputable def drive (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ) (w : V → ℝ)
    (X : Finset V) : ℝ := dop G lam (mass w) X

theorem dop_fixed [Nonempty V] (hd : ∀ u, 0 < G.degree u) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    {X : Finset V} (h : ∀ u v, replace X u v = X) (f : Finset V → ℝ) : dop G lam f X = 0 := by
  unfold dop
  simp_rw [h, ← sum_mul]
  rw [sum_dcoef hd h0 h1, zero_mul]

theorem drive_eq [Nonempty V] (hd : ∀ u, 0 < G.degree u) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (X : Finset V) : drive G lam w X =
      ∑ u, ∑ v, dcoef G lam X u v * (w v * (ind X u - ind X v)) := by
  unfold drive dop
  simp_rw [mass_replace, mul_add, sum_add_distrib, ← sum_mul]
  rw [sum_dcoef hd h0 h1, zero_mul, zero_add]

theorem drive_le [Nonempty V] (hd : ∀ u, 0 < G.degree u) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (hw : ∀ v, 0 < w v) (hsum : ∑ x, w x = 1) (X : Finset V) : |drive G lam w X| ≤ 1 :=
  dop_le hd h0 h1 (fun Y => abs_le.2 ⟨by linarith [mass_nonneg hw Y], mass_le_one hw hsum Y⟩) X

theorem dcoef_compl [Nonempty V] (X : Finset V) (u v : V) :
    dcoef G lam Xᶜ u v = -dcoef G lam X u v := by
  have hN := card_real_pos (V := V)
  unfold dcoef
  by_cases h : G.Adj u v
  · have hu : (0 : ℝ) < G.degree u := by exact_mod_cast (G.degree_pos_iff_exists_adj u).2 ⟨v, h⟩
    have hv : (0 : ℝ) < G.degree v := by
      exact_mod_cast (G.degree_pos_iff_exists_adj v).2 ⟨u, h.symm⟩
    rw [ite_eq_left h, ite_eq_left h]
    simp_rw [ind_compl, sum_sub_distrib, sum_const, card_univ,
      SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul, mul_one]
    field_simp
    ring
  · rw [ite_eq_right h, ite_eq_right h, neg_zero]

theorem drive_compl [Nonempty V] (hd : ∀ u, 0 < G.degree u) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (X : Finset V) : drive G lam w Xᶜ = drive G lam w X := by
  rw [drive_eq hd h0 h1, drive_eq hd h0 h1]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  rw [dcoef_compl, ind_compl, ind_compl]
  ring

/-! ### The first-order change of the fixation probability -/

/-- The first-order change of the fixation probability. -/
noncomputable def resp (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ) (w : V → ℝ)
    (X : Finset V) : ℝ := ∑' t, (op G lam 1 ^ t) (drive G lam w) X

section
variable [Nonempty V] (hT : Fast G lam T) (hd : ∀ u, 0 < G.degree u) (h0 : 0 ≤ lam)
  (h1 : lam ≤ 1) (hw : ∀ v, 0 < w v) (hsum : ∑ x, w x = 1)
include hT hd h0 h1 hw hsum

theorem summable_resp (X : Finset V) :
    Summable fun t => (op G lam 1 ^ t) (drive G lam w) X := by
  refine Summable.of_norm_bounded (g := fun t => alive G lam 1 t X)
    (summable_of_sum_range_le (fun t => alive_nonneg h0 h1 one_pos t X) (hT X)) fun t => ?_
  rw [Real.norm_eq_abs]
  have h := abs_op_pow_le (G := G) h0 h1 (h := drive G lam w) (q := 1)
    (dop_fixed hd h0 h1 replace_empty _) (dop_fixed hd h0 h1 replace_univ _)
    (drive_le hd h0 h1 hw hsum) t X
  rwa [one_mul] at h

theorem resp_sub (X : Finset V) :
    resp G lam w X - op G lam 1 (resp G lam w) X = drive G lam w X := by
  have h2 : resp G lam w X =
      drive G lam w X + ∑' t, (op G lam 1 ^ (t + 1)) (drive G lam w) X :=
    (summable_resp hT hd h0 h1 hw hsum X).tsum_eq_zero_add
  have h3 : op G lam 1 (resp G lam w) X = ∑' t, (op G lam 1 ^ (t + 1)) (drive G lam w) X := by
    simp_rw [op_pow_succ, op_neutral]
    have h4 : ∀ u v, Summable fun t =>
        rate G lam u v * (op G lam 1 ^ t) (drive G lam w) (replace X u v) := fun u v =>
      (summable_resp hT hd h0 h1 hw hsum _).mul_left _
    rw [Summable.tsum_finsetSum fun u _ => summable_sum fun v _ => h4 u v]
    refine sum_congr rfl fun u _ => ?_
    rw [Summable.tsum_finsetSum fun v _ => h4 u v]
    exact sum_congr rfl fun v _ => (tsum_mul_left).symm
  rw [h3, h2, add_sub_cancel_right]

omit hT h0 h1 hw hsum in
theorem resp_fixed (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    resp G lam w ∅ = 0 ∧ resp G lam w univ = 0 := by
  unfold resp
  simp_rw [op_pow_empty hd one_pos, op_pow_univ hd one_pos]
  unfold drive
  rw [dop_fixed hd h0 h1 replace_empty, dop_fixed hd h0 h1 replace_univ, tsum_zero]
  exact ⟨rfl, rfl⟩

theorem resp_le (X : Finset V) : |resp G lam w X| ≤ T := by
  have h := hT.bound hd h0 h1 (h := resp G lam w) (q := 1) (resp_fixed hd h0 h1).1
    (resp_fixed hd h0 h1).2
    (fun Y => by rw [resp_sub hT hd h0 h1 hw hsum]; exact drive_le hd h0 h1 hw hsum Y) X
  rwa [one_mul] at h

theorem resp_compl (X : Finset V) : resp G lam w Xᶜ = resp G lam w X := by
  have h := hT.bound hd h0 h1 (h := (fun Y => resp G lam w Yᶜ) - resp G lam w) (q := 0)
    (show resp G lam w ∅ᶜ - resp G lam w ∅ = 0 by
      rw [compl_empty, (resp_fixed hd h0 h1).1, (resp_fixed hd h0 h1).2, sub_self])
    (show resp G lam w univᶜ - resp G lam w univ = 0 by
      rw [compl_univ, (resp_fixed hd h0 h1).1, (resp_fixed hd h0 h1).2, sub_self])
    (fun Y => by
      rw [map_sub]
      change |resp G lam w Yᶜ - resp G lam w Y - (op G lam 1 (fun Y => resp G lam w Yᶜ) Y -
        op G lam 1 (resp G lam w) Y)| ≤ 0
      rw [op_compl]
      have e1 := resp_sub hT hd h0 h1 hw hsum Yᶜ
      have e2 := resp_sub hT hd h0 h1 hw hsum Y
      have e3 := drive_compl (G := G) (w := w) hd h0 h1 Y
      have e4 : resp G lam w Yᶜ - resp G lam w Y - (op G lam 1 (resp G lam w) Yᶜ -
        op G lam 1 (resp G lam w) Y) = 0 := by linarith
      rw [e4, abs_zero]) X
  rw [zero_mul] at h
  have h2 : resp G lam w Xᶜ - resp G lam w X = 0 := abs_nonpos_iff.1 h
  linarith

variable (hs : Stationary G lam w)
include hs

theorem fp_sub_mass_le {s : ℝ} (hs0 : 0 ≤ s) (X : Finset V) :
    |fp G lam (1 + s) X - mass w X| ≤ s * T := by
  have hr : 0 < 1 + s := by linarith
  exact hT.bound hd h0 h1 (h := fp G lam (1 + s) - mass w) (q := s)
    (show fp G lam (1 + s) ∅ - mass w ∅ = 0 by rw [fp_empty hd hr, mass_empty, sub_self])
    (show fp G lam (1 + s) univ - mass w univ = 0 by
      rw [fp_univ hd hr, mass_univ hsum, sub_self])
    (fun Y => by
      rw [map_sub]
      change |fp G lam (1 + s) Y - mass w Y -
        (op G lam 1 (fp G lam (1 + s)) Y - op G lam 1 (mass w) Y)| ≤ s
      have h := op_sub_le (G := G) hd h0 h1 hs0 (f := fp G lam (1 + s)) (B := 1)
        (fun Z => abs_le.2 ⟨by linarith [fp_nonneg (G := G) h0 h1 hr Z], fp_le_one hd h0 h1 hr Z⟩) Y
      rw [op_fp hd h0 h1 hr, mul_one] at h
      rw [op_mass hd hs]
      have e : fp G lam (1 + s) Y - mass w Y - (op G lam 1 (fp G lam (1 + s)) Y - mass w Y) =
        fp G lam (1 + s) Y - op G lam 1 (fp G lam (1 + s)) Y := by ring
      rwa [e]) X

/-- **The fixation probability to first order at `r = 1`, with an explicit error.** -/
theorem fp_expand {s : ℝ} (hs0 : 0 ≤ s) (X : Finset V) :
    |fp G lam (1 + s) X - mass w X - s * resp G lam w X| ≤ s ^ 2 * (1 + T) * T := by
  have hr : 0 < 1 + s := by linarith
  exact hT.bound hd h0 h1 (h := fp G lam (1 + s) - mass w - s • resp G lam w)
    (q := s ^ 2 * (1 + T))
    (show fp G lam (1 + s) ∅ - mass w ∅ - s * resp G lam w ∅ = 0 by
      rw [fp_empty hd hr, mass_empty, (resp_fixed hd h0 h1).1, sub_self, mul_zero, sub_self])
    (show fp G lam (1 + s) univ - mass w univ - s * resp G lam w univ = 0 by
      rw [fp_univ hd hr, mass_univ hsum, (resp_fixed hd h0 h1).2, sub_self, mul_zero, sub_self])
    (fun Y => by
      rw [map_sub, map_sub, map_smul]
      change |fp G lam (1 + s) Y - mass w Y - s * resp G lam w Y -
        (op G lam 1 (fp G lam (1 + s)) Y - op G lam 1 (mass w) Y -
          s * op G lam 1 (resp G lam w) Y)| ≤ _
      have a1 := op_sub_dop_le (G := G) hd h0 h1 hs0 (f := fp G lam (1 + s)) (B := 1)
        (fun Z => abs_le.2 ⟨by linarith [fp_nonneg (G := G) h0 h1 hr Z], fp_le_one hd h0 h1 hr Z⟩) Y
      rw [op_fp hd h0 h1 hr, mul_one] at a1
      have a2 := dop_le (G := G) hd h0 h1 (f := fp G lam (1 + s) - mass w) (B := s * T)
        (fp_sub_mass_le hT hd h0 h1 hw hsum hs hs0) Y
      rw [dop_sub] at a2
      have a3 := resp_sub hT hd h0 h1 hw hsum Y
      rw [op_mass hd hs]
      have e : fp G lam (1 + s) Y - mass w Y - s * resp G lam w Y -
          (op G lam 1 (fp G lam (1 + s)) Y - mass w Y - s * op G lam 1 (resp G lam w) Y) =
          (fp G lam (1 + s) Y - op G lam 1 (fp G lam (1 + s)) Y - s * dop G lam (fp G lam (1 + s)) Y) +
            s * (dop G lam (fp G lam (1 + s)) Y - dop G lam (mass w) Y) := by
        have a4 : dop G lam (mass w) Y = resp G lam w Y - op G lam 1 (resp G lam w) Y := a3.symm
        rw [a4]
        ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg hs0]
      have a5 := mul_le_mul_of_nonneg_left a2 hs0
      nlinarith) X

end

/-! ### Adding a mutant -/

theorem mass_insert {j : V} {Z : Finset V} (hj : j ∉ Z) :
    mass w (insert j Z) = w j + mass w Z := by
  rw [mass_eq, mass_eq, sum_insert hj]

theorem replace_insert_target {i a : V} {X : Finset V} (hi : i ∉ X) (ha : a ≠ i) :
    replace (insert i X) a i = replace X a i := by
  unfold replace
  by_cases h : a ∈ X
  · rw [ite_eq_left (mem_insert_of_mem h), ite_eq_left h, insert_idem]
  · rw [ite_eq_right (by rw [mem_insert]; tauto), ite_eq_right h, erase_insert hi,
      erase_eq_of_notMem hi]

theorem replace_insert_other {i a b : V} {X : Finset V} (ha : a ≠ i) (hb : b ≠ i) :
    replace (insert i X) a b = insert i (replace X a b) := by
  unfold replace
  by_cases h : a ∈ X
  · rw [ite_eq_left (mem_insert_of_mem h), ite_eq_left h, Finset.insert_comm]
  · rw [ite_eq_right (by rw [mem_insert]; tauto), ite_eq_right h, erase_insert_of_ne hb.symm]

/-- If the source term changes when `i` is added, the first-order change of the fixation probability
goes down by a third of that when `i` or one of its neighbours is added to some set. -/
theorem exists_drop [Nonempty V] (hT : Fast G lam T) (hd : ∀ u, 0 < G.degree u) (h0 : 0 ≤ lam)
    (h1 : lam ≤ 1) (hw : ∀ v, 0 < w v) (hsum : ∑ x, w x = 1) {i : V} {X : Finset V} (hi : i ∉ X)
    {κ : ℝ} (hκ : 3 * κ < |drive G lam w (insert i X) - drive G lam w X|) :
    ∃ (Z : Finset V) (j : V), (j = i ∨ G.Adj i j) ∧ j ∉ Z ∧
      resp G lam w (insert j Z) - resp G lam w Z < -κ := by
  by_contra hcon
  have h2 : ∀ (Z : Finset V) (j : V), (j = i ∨ G.Adj i j) → j ∉ Z →
      -κ ≤ resp G lam w (insert j Z) - resp G lam w Z := by
    intro Z j hj hZ
    by_contra h3
    exact hcon ⟨Z, j, hj, hZ, not_le.1 h3⟩
  have h3 : ∀ (Z : Finset V) (j : V), (j = i ∨ G.Adj i j) → j ∉ Z →
      |resp G lam w (insert j Z) - resp G lam w Z| ≤ κ := by
    intro Z j hj hZ
    refine abs_le.2 ⟨h2 Z j hj hZ, ?_⟩
    have h4 := h2 (insert j Z)ᶜ j hj (by simp)
    have h5 : insert j (insert j Z)ᶜ = Zᶜ := by
      ext x
      by_cases hx : x = j
      · subst hx
        simp [hZ]
      · simp [hx]
    rw [h5, resp_compl hT hd h0 h1 hw hsum, resp_compl hT hd h0 h1 hw hsum] at h4
    linarith
  have hκ0 : 0 ≤ κ := (abs_nonneg _).trans (h3 X i (Or.inl rfl) hi)
  have h4 : ∀ a b, G.Adj a b →
      |resp G lam w (replace (insert i X) a b) - resp G lam w (replace X a b)| ≤ 2 * κ := by
    intro a b hab
    by_cases hb : b = i
    · subst hb
      rw [replace_insert_target hi hab.ne, sub_self, abs_zero]
      linarith
    by_cases ha : a = i
    · subst ha
      have e1 : replace (insert a X) a b = insert b (insert a (X.erase b)) := by
        unfold replace
        rw [ite_eq_left (mem_insert_self _ _)]
        ext x
        by_cases hx : x = b
        · simp [hx]
        · simp [hx]
      have e2 : replace X a b = X.erase b := by
        unfold replace
        rw [ite_eq_right hi]
      rw [e1, e2]
      have h5 := h3 (insert a (X.erase b)) b (Or.inr hab) (by simp [hb])
      have h6 := h3 (X.erase b) a (Or.inl rfl) (by simp [hi])
      have h7 := abs_add_le
        (resp G lam w (insert b (insert a (X.erase b))) - resp G lam w (insert a (X.erase b)))
        (resp G lam w (insert a (X.erase b)) - resp G lam w (X.erase b))
      rw [sub_add_sub_cancel] at h7
      linarith
    · rw [replace_insert_other ha hb]
      refine (h3 _ i (Or.inl rfl) ?_).trans (by linarith)
      unfold replace
      split_ifs
      · simp [hi, Ne.symm hb]
      · simp [hi]
  have h5 : drive G lam w (insert i X) - drive G lam w X =
      (resp G lam w (insert i X) - resp G lam w X) - ∑ a, ∑ b, rate G lam a b *
        (resp G lam w (replace (insert i X) a b) - resp G lam w (replace X a b)) := by
    rw [← resp_sub hT hd h0 h1 hw hsum, ← resp_sub hT hd h0 h1 hw hsum, op_neutral, op_neutral]
    simp_rw [mul_sub, sum_sub_distrib]
    ring
  have h6 : |∑ a, ∑ b, rate G lam a b *
      (resp G lam w (replace (insert i X) a b) - resp G lam w (replace X a b))| ≤ 2 * κ := by
    calc _ ≤ ∑ a, ∑ b, |rate G lam a b *
          (resp G lam w (replace (insert i X) a b) - resp G lam w (replace X a b))| :=
          (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => abs_sum_le_sum_abs _ _)
      _ ≤ ∑ a, ∑ b, rate G lam a b * (2 * κ) := by
          refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
          rw [abs_mul, abs_of_nonneg (rate_nonneg h0 h1 a b)]
          by_cases hab : G.Adj a b
          · exact mul_le_mul_of_nonneg_left (h4 a b hab) (rate_nonneg h0 h1 a b)
          · have : rate G lam a b = 0 := by
              unfold rate
              rw [ite_eq_right hab]
            rw [this, zero_mul, zero_mul]
      _ = 2 * κ := by
          simp_rw [← sum_mul]
          rw [sum_rate hd, one_mul]
  rw [h5] at hκ
  have h7 := h3 X i (Or.inl rfl) hi
  have h8 := abs_sub (resp G lam w (insert i X) - resp G lam w X) (∑ a, ∑ b, rate G lam a b *
    (resp G lam w (replace (insert i X) a b) - resp G lam w (replace X a b)))
  linarith

/-- **When the source term changes enough next to a place of tiny weight, some set has a smaller
fixation probability after one more mutant is added.** -/
theorem exists_lower [Nonempty V] (hT : Fast G lam T) (hd : ∀ u, 0 < G.degree u) (h0 : 0 ≤ lam)
    (h1 : lam ≤ 1) (hw : ∀ v, 0 < w v) (hsum : ∑ x, w x = 1) (hs : Stationary G lam w) {i : V}
    {X : Finset V} (hi : i ∉ X) {κ η s : ℝ}
    (hκ : 3 * κ < |drive G lam w (insert i X) - drive G lam w X|)
    (hη : ∀ j, j = i ∨ G.Adj i j → w j ≤ η) (hs0 : 0 < s)
    (hle : η + 2 * (s ^ 2 * (1 + T) * T) ≤ s * κ) :
    ∃ (Z : Finset V) (j : V), j ∉ Z ∧ fp G lam (1 + s) (insert j Z) < fp G lam (1 + s) Z := by
  obtain ⟨Z, j, hj, hZ, h2⟩ := exists_drop hT hd h0 h1 hw hsum hi hκ
  refine ⟨Z, j, hZ, ?_⟩
  have h3 := (abs_le.1 (fp_expand hT hd h0 h1 hw hsum hs hs0.le (insert j Z))).2
  have h4 := (abs_le.1 (fp_expand hT hd h0 h1 hw hsum hs hs0.le Z)).1
  have h5 := mass_insert (w := w) hZ
  have h6 := hη j hj
  have h7 := mul_lt_mul_of_pos_left h2 hs0
  linarith

/-! ### Where the source term changes -/

/-- The part of the source term that comes from the total fitness. -/
noncomputable def bias (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ) (w : V → ℝ)
    (X : Finset V) : ℝ :=
  ∑ u, ∑ v, (if G.Adj u v then lam / G.degree u else 0) * (w v * (ind X u - ind X v))

theorem abs_ind_sub_le (X : Finset V) (u v : V) : |ind X u - ind X v| ≤ 1 :=
  abs_le.2 ⟨by linarith [ind_nonneg X u, ind_le_one X v],
    by linarith [ind_nonneg X v, ind_le_one X u]⟩

theorem sum_ind (X : Finset V) : ∑ x, ind X x = #X := by
  unfold ind
  simp

/-- Adding a mutant at `i` changes the source term by `-bias / N²`, up to the weights at `i` and
next to it. -/
theorem drive_insert [Nonempty V] (hd : ∀ u, 0 < G.degree u) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (hw : ∀ v, 0 < w v) {i : V} {X : Finset V} (hi : i ∉ X) {η : ℝ}
    (hη : ∀ j, j = i ∨ G.Adj i j → w j ≤ η) :
    |drive G lam w (insert i X) - drive G lam w X +
      bias G lam w X / (Fintype.card V : ℝ) ^ 2| ≤ 3 * η := by
  have hN := card_real_pos (V := V)
  have hN1 : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos (α := V)
  have key : ∀ u v, |dcoef G lam (insert i X) u v * (w v * (ind (insert i X) u -
      ind (insert i X) v)) - dcoef G lam X u v * (w v * (ind X u - ind X v)) +
      (if G.Adj u v then lam / G.degree u else 0) * (w v * (ind X u - ind X v)) /
        (Fintype.card V : ℝ) ^ 2| ≤ rate G lam u v * (3 * η) := by
    intro u v
    by_cases h : G.Adj u v
    · by_cases hv : v = i ∨ G.Adj i v
      · have hr := rate_nonneg (G := G) h0 h1 u v
        have b1 : ∀ Y : Finset V, |w v * (ind Y u - ind Y v)| ≤ η := fun Y => by
          rw [abs_mul, abs_of_pos (hw v)]
          exact (mul_le_of_le_one_right (hw v).le (abs_ind_sub_le Y u v)).trans (hη v hv)
        have b2 : ∀ Y : Finset V, |dcoef G lam Y u v * (w v * (ind Y u - ind Y v))| ≤
            rate G lam u v * η := fun Y => by
          rw [abs_mul]
          exact mul_le_mul (coef_expand h0 h1 le_rfl Y u v).1 (b1 Y) (abs_nonneg _) hr
        have b3 : |(if G.Adj u v then lam / G.degree u else 0) * (w v * (ind X u - ind X v)) /
            (Fintype.card V : ℝ) ^ 2| ≤ rate G lam u v * η := by
          rw [mul_div_right_comm, abs_mul]
          refine mul_le_mul ?_ (b1 X) (abs_nonneg _) hr
          unfold rate
          rw [ite_eq_left h, ite_eq_left h, abs_of_nonneg (by positivity)]
          have c1 : 0 ≤ lam / G.degree u := by positivity
          have c2 : 0 ≤ (1 - lam) / G.degree v := div_nonneg (by linarith) (Nat.cast_nonneg _)
          refine div_le_div₀ (by linarith) (by linarith) hN ?_
          nlinarith
        have b4 := abs_add_le (dcoef G lam (insert i X) u v * (w v * (ind (insert i X) u -
          ind (insert i X) v)) - dcoef G lam X u v * (w v * (ind X u - ind X v)))
          ((if G.Adj u v then lam / G.degree u else 0) * (w v * (ind X u - ind X v)) /
            (Fintype.card V : ℝ) ^ 2)
        have b5 := abs_sub (dcoef G lam (insert i X) u v * (w v * (ind (insert i X) u -
          ind (insert i X) v))) (dcoef G lam X u v * (w v * (ind X u - ind X v)))
        linarith [b2 (insert i X), b2 X]
      · have hv1 : v ≠ i := fun h => hv (Or.inl h)
        have hv2 : ¬ G.Adj i v := fun h => hv (Or.inr h)
        have hu : u ≠ i := fun h' => hv2 (h' ▸ h)
        have e0 : ∀ x, x ≠ i → ind (insert i X) x = ind X x := fun x hx => by
          unfold ind
          simp [hx]
        have e1 : ∑ x, ind (insert i X) x = ∑ x, ind X x + 1 := by
          rw [sum_ind, sum_ind, card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
        have e2 : ∑ x ∈ G.neighborFinset v, ind (insert i X) x =
            ∑ x ∈ G.neighborFinset v, ind X x := sum_congr rfl fun x hx => e0 x fun h' => by
          rw [SimpleGraph.mem_neighborFinset] at hx
          exact hv2 (h' ▸ hx.symm)
        have e3 : dcoef G lam (insert i X) u v * (w v * (ind (insert i X) u -
            ind (insert i X) v)) - dcoef G lam X u v * (w v * (ind X u - ind X v)) +
            (if G.Adj u v then lam / G.degree u else 0) * (w v * (ind X u - ind X v)) /
              (Fintype.card V : ℝ) ^ 2 = 0 := by
          unfold dcoef
          rw [ite_eq_left h, ite_eq_left h, ite_eq_left h, e0 u hu, e0 v hv1, e1, e2]
          have : (0 : ℝ) < G.degree u := by exact_mod_cast hd u
          have : (0 : ℝ) < G.degree v := by exact_mod_cast hd v
          field_simp
          ring
        rw [e3, abs_zero]
        have := (hw i).le.trans (hη i (Or.inl rfl))
        have := rate_nonneg (G := G) h0 h1 u v
        positivity
    · unfold dcoef rate
      simp [h]
  rw [drive_eq hd h0 h1, drive_eq hd h0 h1]
  unfold bias
  simp_rw [← sum_sub_distrib, sum_div, ← sum_add_distrib]
  calc _ ≤ ∑ u, ∑ v, rate G lam u v * (3 * η) :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u _ =>
          (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => key u v))
    _ = 3 * η := by
        simp_rw [← sum_mul]
        rw [sum_rate hd, one_mul]

/-- A mutant on a leaf next to a branching point has a source term of the size of its weight. -/
theorem bias_leaf (h0 : 0 < lam) (h1 : lam < 1) (hw : ∀ v, 0 < w v) (hb : Balanced G lam w)
    {j c : V} (hj : ∀ v, G.Adj j v ↔ v = c) (hc : 2 ≤ G.degree c) :
    lam * (1 - lam) * w j / 2 ≤ bias G lam w {j} := by
  have hjc : G.Adj j c := (hj c).2 rfl
  have hdj : G.degree j = 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, card_eq_one]
    exact ⟨c, by ext v; rw [SimpleGraph.mem_neighborFinset, hj, mem_singleton]⟩
  have hd : (2 : ℝ) ≤ G.degree c := by exact_mod_cast hc
  have e1 : bias G lam w {j} = lam * w c - lam / G.degree c * w j := by
    unfold bias ind
    simp_rw [mul_sub, sum_sub_distrib]
    congr 1
    · rw [sum_eq_single j (fun u _ hu => sum_eq_zero fun v _ => by simp [hu]) (by simp),
        sum_eq_single c (fun v _ hv => by simp [hj, hv]) (by simp)]
      simp [hjc, hdj]
    · rw [sum_eq_single c (fun u _ hu => ?_) (by simp),
        sum_eq_single j (fun v _ hv => by simp [hv]) (by simp)]
      · simp [hjc.symm]
      · rw [sum_eq_single j (fun v _ hv => by simp [hv]) (by simp)]
        have : ¬ G.Adj u j := fun h => hu ((hj u).1 h.symm)
        simp [this]
  have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos_iff.2 ⟨j⟩
  have e2 := hb j c
  unfold rate at e2
  rw [ite_eq_left hjc, ite_eq_left hjc.symm, hdj, Nat.cast_one, div_one, div_one, ← mul_div_assoc,
    ← mul_div_assoc, div_left_inj₀ hN.ne'] at e2
  rw [e1]
  generalize (G.degree c : ℝ) = d at *
  have hd0 : 0 < d := by linarith
  have hwj := hw j
  have hwc := hw c
  have hδ : 0 < 1 - lam := by linarith
  set z := 1 / d with hz
  have hz0 : 0 < z := by positivity
  have hz1 : z ≤ 1 / 2 := by
    rw [hz, div_le_div_iff₀ hd0 two_pos]
    linarith
  have e3 : lam / d = lam * z := by rw [hz]; ring
  have e4 : (1 - lam) / d = (1 - lam) * z := by rw [hz]; ring
  rw [e3, e4] at e2
  rw [e3]
  have hq0 : 0 < lam + (1 - lam) * z := by positivity
  have hq1 : lam + (1 - lam) * z ≤ 1 := by nlinarith
  -- both sides are multiplied by `q = lam + (1 - lam) z ≤ 1`
  have e5 : (w c - z * w j) * (lam + (1 - lam) * z) = w j * (1 - lam) * (1 - z ^ 2) := by
    linear_combination -e2
  have e6 : (1 - lam) * w j / 2 * (lam + (1 - lam) * z) ≤ (w c - z * w j) * (lam + (1 - lam) * z) := by
    rw [e5]
    have h2 : 0 < (1 - lam) * w j := by positivity
    have h3 : (lam + (1 - lam) * z) / 2 ≤ 1 - z ^ 2 := by nlinarith
    calc (1 - lam) * w j / 2 * (lam + (1 - lam) * z) =
          (1 - lam) * w j * ((lam + (1 - lam) * z) / 2) := by ring
      _ ≤ (1 - lam) * w j * (1 - z ^ 2) := mul_le_mul_of_nonneg_left h3 h2.le
      _ = w j * (1 - lam) * (1 - z ^ 2) := by ring
  have e7 := mul_le_mul_of_nonneg_left (le_of_mul_le_mul_right e6 hq0) h0.le
  linarith

end Mixed
