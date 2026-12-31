import Mixed.Perturb
import Mixed.Tree

/-!
Trees along which the balanced weights fall away from the root at a fixed rate: absorption at equal
fitness is fast, and some set has a smaller fixation probability after one more mutant is added.
-/

open Finset

namespace Mixed

theorem Fast.mono {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {lam T T' : ℝ} (h : Fast G lam T) (hT : T ≤ T') : Fast G lam T' :=
  fun X n => (h X n).trans hT

/-- The weights fall like `g ^ J`, up to the factor `A`, where the level `J` grows with the number of
the vertex and reaches `k` at the last vertex and at its parent. -/
structure Slope (par J : ℕ → ℕ) (N k : ℕ) (lam g A : ℝ) : Prop where
  par_lt : ∀ y, 0 < y → par y < y
  mono : Monotone J
  last : J (N - 1) = k
  last' : J (par (N - 1)) = k
  lower : ∀ y < N, g ^ J y ≤ A * treeWt par N lam y
  upper : ∀ y < N, treeWt par N lam y ≤ A * g ^ J y

/-- The constant in the bound for the absorption time. -/
noncomputable def slopeConst (g A : ℝ) : ℝ := 4 * (A ^ 2 + 1) ^ 2 * (A ^ 2 + Real.log (1 / g))

theorem slopeConst_nonneg {g A : ℝ} (hg0 : 0 < g) (hg1 : g < 1) : 0 ≤ slopeConst g A := by
  have h : 0 ≤ Real.log (1 / g) := Real.log_nonneg (by rw [le_div_iff₀ hg0]; linarith)
  unfold slopeConst
  positivity

variable {par J : ℕ → ℕ} {N k : ℕ} {lam g A : ℝ}

/-- The balanced weights, scaled to have the sum 1. -/
noncomputable def normWt (par : ℕ → ℕ) (N : ℕ) (lam : ℝ) (v : Fin N) : ℝ :=
  treeWt par N lam v.val / ∑ x : Fin N, treeWt par N lam x.val

section
variable (h : Slope par J N k lam g A) (hN : 2 ≤ N) (h0 : 0 < lam) (h1 : lam < 1) (hg0 : 0 < g)
  (hg1 : g < 1) (hA : 1 ≤ A)
include h hN h0 h1

theorem Slope.wt_pos (v : Fin N) : 0 < treeWt par N lam v.val :=
  treeWt_pos h.par_lt hN h0.le h1.le v.val v.isLt

theorem Slope.one_le_sum : 1 ≤ ∑ x : Fin N, treeWt par N lam x.val := by
  have h2 : treeWt par N lam (⟨0, by omega⟩ : Fin N).val = 1 := wt_zero _
  rw [← h2]
  exact single_le_sum (f := fun x : Fin N => treeWt par N lam x.val)
    (fun x _ => (h.wt_pos hN h0 h1 x).le) (mem_univ _)

theorem Slope.norm_pos (v : Fin N) : 0 < normWt par N lam v :=
  div_pos (h.wt_pos hN h0 h1 v) (one_pos.trans_le (h.one_le_sum hN h0 h1))

theorem Slope.norm_sum : ∑ v, normWt par N lam v = 1 := by
  unfold normWt
  rw [← sum_div, div_self (one_pos.trans_le (h.one_le_sum hN h0 h1)).ne']

theorem Slope.norm_balanced : Balanced (parGraph par N) lam (normWt par N lam) := by
  intro x u
  have h2 := treeWt_balanced h.par_lt hN h0.le h1.le x u
  dsimp only at h2
  unfold normWt
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, h2]

include hg0 hg1 hA

theorem Slope.sum_le : ∑ x : Fin N, treeWt par N lam x.val ≤ A * N := by
  calc ∑ x : Fin N, treeWt par N lam x.val ≤ ∑ _x : Fin N, A := by
        refine sum_le_sum fun x _ => (h.upper x.val x.isLt).trans ?_
        exact mul_le_of_le_one_right (by linarith) (pow_le_one₀ hg0.le hg1.le)
    _ = A * N := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

theorem Slope.norm_le (v : Fin N) : normWt par N lam v ≤ A * g ^ J v.val := by
  have h2 := h.one_le_sum hN h0 h1
  unfold normWt
  rw [div_le_iff₀ (one_pos.trans_le h2)]
  refine (h.upper v.val v.isLt).trans (le_mul_of_one_le_right ?_ h2)
  have := pow_pos hg0 (J v.val)
  positivity

theorem Slope.le_norm (v : Fin N) : g ^ J v.val / (A ^ 2 * N) ≤ normWt par N lam v := by
  have h2 := h.one_le_sum hN h0 h1
  have h3 := h.sum_le hN h0 h1 hg0 hg1 hA
  have h4 := h.lower v.val v.isLt
  have h5 := h.wt_pos hN h0 h1 v
  have hNr : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  unfold normWt
  rw [div_le_div_iff₀ (by positivity) (one_pos.trans_le h2)]
  calc g ^ J v.val * ∑ x : Fin N, treeWt par N lam x.val ≤
        (A * treeWt par N lam v.val) * (A * N) :=
        mul_le_mul h4 h3 (by linarith) (by positivity)
    _ = treeWt par N lam v.val * (A ^ 2 * N) := by ring

/-- The number of the last level is at least the level of every vertex. -/
theorem Slope.level_le (v : Fin N) : J v.val ≤ k := by
  rw [← h.last]
  exact h.mono (by omega)

/-- **Absorption at equal fitness takes at most a constant times `N ^ 5` steps.** -/
theorem Slope.fast (hk : k ≤ N) : Fast (parGraph par N) lam (slopeConst g A * N ^ 5) := by
  haveI : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 hN
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hNp : (0 : ℝ) < N := by linarith
  have hA2 : 0 < A ^ 2 * N := by positivity
  have hgk : 0 < g ^ k := pow_pos hg0 k
  set ε := g ^ k / (A ^ 2 * N) with hεdef
  have hε : 0 < ε := by positivity
  have hεw : ∀ v, ε ≤ normWt par N lam v := fun v => by
    refine le_trans ?_ (h.le_norm hN h0 h1 hg0 hg1 hA v)
    refine div_le_div_of_nonneg_right ?_ hA2.le
    exact pow_le_pow_of_le_one hg0.le hg1.le (h.level_le hN h0 h1 hg0 hg1 hA v)
  have hpeak : ∀ X : Finset (Fin N), X.Nonempty → (⟨0, by omega⟩ : Fin N) ∉ X →
      ∃ x ∈ X, ∃ u ∉ X, (parGraph par N).Adj u x ∧
        ∀ y ∈ X, normWt par N lam y ≤ A ^ 2 * normWt par N lam x := by
    intro X hX hz
    obtain ⟨x, hx, hmin⟩ := X.exists_minimal hX
    have hmin' : ∀ y ∈ X, x ≤ y := fun y hy => by
      rcases le_total x y with h3 | h3
      · exact h3
      · exact hmin hy h3
    have hx0 : 0 < x.val := by
      rcases Nat.eq_zero_or_pos x.val with h3 | h3
      · exact absurd (by rwa [show (⟨0, by omega⟩ : Fin N) = x from Fin.ext h3.symm]) hz
      · exact h3
    have hpx := h.par_lt x.val hx0
    refine ⟨x, hx, ⟨par x.val, hpx.trans x.isLt⟩, fun h3 => ?_, Or.inl ⟨hpx, rfl⟩, fun y hy => ?_⟩
    · have := hmin' _ h3
      rw [Fin.le_def] at this
      dsimp only at this
      omega
    · have h3 : J x.val ≤ J y.val := h.mono (Fin.le_def.1 (hmin' y hy))
      have h4 := one_pos.trans_le (h.one_le_sum hN h0 h1)
      unfold normWt
      rw [← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ h4.le
      calc treeWt par N lam y.val ≤ A * g ^ J y.val := h.upper y.val y.isLt
        _ ≤ A * g ^ J x.val :=
            mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hg0.le hg1.le h3) (by linarith)
        _ ≤ A * (A * treeWt par N lam x.val) :=
            mul_le_mul_of_nonneg_left (h.lower x.val x.isLt) (by linarith)
        _ = A ^ 2 * treeWt par N lam x.val := by ring
  intro X n
  refine (sum_alive_le_of_peak (parGraph_connected h.par_lt (by omega)) h0.le h1.le
    (h.norm_pos hN h0 h1) (h.norm_balanced hN h0 h1).stationary (h.norm_sum hN h0 h1) hε hεw
    (sq_nonneg A) hpeak X n).trans ?_
  rw [Fintype.card_fin]
  have hL : 0 ≤ Real.log (1 / g) := Real.log_nonneg (by rw [le_div_iff₀ hg0]; linarith)
  have e1 : Real.log (1 + 1 / ε) ≤ (A ^ 2 + Real.log (1 / g)) * N := by
    have hgk1 : g ^ k ≤ 1 := pow_le_one₀ hg0.le hg1.le
    have e2 : 1 + 1 / ε ≤ (1 + A ^ 2 * N) * (1 / g) ^ k := by
      rw [hεdef, one_div_div, one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ hgk, add_mul,
        div_mul_cancel₀ _ hgk.ne', one_mul]
      linarith
    calc Real.log (1 + 1 / ε) ≤ Real.log ((1 + A ^ 2 * N) * (1 / g) ^ k) :=
          Real.log_le_log (by positivity) e2
      _ = Real.log (1 + A ^ 2 * N) + k * Real.log (1 / g) := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
      _ ≤ A ^ 2 * N + N * Real.log (1 / g) := by
          refine add_le_add ?_ (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hL)
          have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + A ^ 2 * N by positivity)
          linarith
      _ = (A ^ 2 + Real.log (1 / g)) * N := by ring
  have e3 : (N * A ^ 2 + 1 : ℝ) ^ 2 ≤ ((A ^ 2 + 1) * N) ^ 2 := by
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    nlinarith
  have e4 : 0 ≤ Real.log (1 + 1 / ε) := Real.log_nonneg (by
    have : 0 ≤ 1 / ε := by positivity
    linarith)
  calc 4 * (N : ℝ) ^ 2 * (N * A ^ 2 + 1) ^ 2 * Real.log (1 + 1 / ε) ≤
        4 * (N : ℝ) ^ 2 * ((A ^ 2 + 1) * N) ^ 2 * ((A ^ 2 + Real.log (1 / g)) * N) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left e3 (by positivity)) e1 e4 (by positivity)
    _ = slopeConst g A * N ^ 5 := by
        unfold slopeConst
        ring

/-- **On such a tree, some set has a smaller fixation probability after one more mutant is added**, as
soon as the weights at the far end are small enough. -/
theorem Slope.exists_lower (hk : k ≤ N) {j c : Fin N}
    (hj : ∀ v, (parGraph par N).Adj j v ↔ v = c) (hc : 2 ≤ (parGraph par N).degree c)
    (hJ : J j.val = 0) (hjN : j.val ≠ N - 1) {e : ℝ} (he0 : 0 < e) (he1 : e ≤ 1 / 4)
    (hsmall : 2 * (A * g ^ k) * (1 + slopeConst g A * N ^ 5) ^ 2 * (N : ℝ) ^ 6 ≤
      e * (lam * (1 - lam) / (12 * A ^ 2)) ^ 2) :
    ∃ (Z : Finset (Fin N)) (v : Fin N) (s : ℝ), v ∉ Z ∧ 0 < s ∧ s ≤ e ∧
      fp (parGraph par N) lam (1 + s) (insert v Z) < fp (parGraph par N) lam (1 + s) Z := by
  haveI : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hNp : (0 : ℝ) < N := by linarith
  have hδ : 0 < 1 - lam := by linarith
  have hA0 : 0 < A := by linarith
  have hd := parGraph_degree_pos h.par_lt hN
  have hw := h.norm_pos hN h0 h1
  have hsum := h.norm_sum hN h0 h1
  have hb := h.norm_balanced hN h0 h1
  have hT := h.fast hN h0 h1 hg0 hg1 hA hk
  have hT0 := hT.nonneg
  set T := slopeConst g A * (N : ℝ) ^ 5 with hTdef
  set η := A * g ^ k with hηdef
  have hη0 : 0 ≤ η := by positivity
  -- the place of tiny weight: the last vertex
  have hN1 : N - 1 < N := by omega
  have hpl : par (N - 1) < N - 1 := h.par_lt _ (by omega)
  set i : Fin N := ⟨N - 1, hN1⟩ with hidef
  have hη : ∀ v, v = i ∨ (parGraph par N).Adj i v → normWt par N lam v ≤ η := by
    intro v hv
    have h2 : J v.val = k := by
      rcases hv with rfl | hv
      · exact h.last
      · rcases hv with hv | hv
        · have := v.isLt
          have h3 : i.val = N - 1 := rfl
          omega
        · have h3 : v.val = par (N - 1) := hv.2.symm
          rw [h3, h.last']
    rw [hηdef, ← h2]
    exact h.norm_le hN h0 h1 hg0 hg1 hA v
  have hij : i ∉ ({j} : Finset (Fin N)) := by
    rw [mem_singleton]
    exact fun h2 => hjN (congrArg Fin.val h2).symm
  -- the leaf next to the root
  set κ := lam * (1 - lam) / (12 * A ^ 2) / (N : ℝ) ^ 3 with hκdef
  have hκ0 : 0 < κ := by positivity
  have hκ1 : κ ≤ 1 := by
    have a1 : lam * (1 - lam) ≤ 1 := by nlinarith
    have a2 : (1 : ℝ) ≤ 12 * A ^ 2 := by nlinarith
    have a3 : (1 : ℝ) ≤ (N : ℝ) ^ 3 := one_le_pow₀ hNr
    rw [hκdef, div_div, div_le_one (by positivity)]
    nlinarith
  have hbias : 6 * κ ≤ bias (parGraph par N) lam (normWt par N lam) {j} / (N : ℝ) ^ 2 := by
    have a1 := bias_leaf h0 h1 hw hb hj hc
    have a2 := h.le_norm hN h0 h1 hg0 hg1 hA j
    rw [hJ, pow_zero] at a2
    rw [le_div_iff₀ (by positivity)]
    refine le_trans ?_ a1
    calc 6 * κ * (N : ℝ) ^ 2 = lam * (1 - lam) * (1 / (A ^ 2 * N)) / 2 := by
          rw [hκdef]
          field_simp
          norm_num
      _ ≤ lam * (1 - lam) * normWt par N lam j / 2 := by
          have : 0 < lam * (1 - lam) := by positivity
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left a2 this.le) (by norm_num)
  have hsm : 2 * η * (1 + T) ^ 2 ≤ e * κ ^ 2 := by
    rw [hκdef, div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity), ← pow_mul]
    exact hsmall
  have hT1 : 1 ≤ (1 + T) ^ 2 := one_le_pow₀ (by linarith)
  have hηκ : η < κ := by
    have a1 : 2 * η ≤ 2 * η * (1 + T) ^ 2 := le_mul_of_one_le_right (by positivity) hT1
    have a2 : e * κ ^ 2 ≤ 1 / 4 * κ := by
      have : κ ^ 2 ≤ κ := by nlinarith
      nlinarith [sq_nonneg κ]
    linarith
  have hdiff : 3 * κ < |drive (parGraph par N) lam (normWt par N lam) (insert i {j}) -
      drive (parGraph par N) lam (normWt par N lam) {j}| := by
    have a1 := drive_insert hd h0.le h1.le hw hij hη
    rw [Fintype.card_fin] at a1
    have a2 := (abs_le.1 a1).2
    have a3 := neg_abs_le (drive (parGraph par N) lam (normWt par N lam) (insert i {j}) -
      drive (parGraph par N) lam (normWt par N lam) {j})
    linarith
  set s := e * κ / (1 + T) ^ 2 with hsdef
  have hs0 : 0 < s := by positivity
  have hsT : s * (1 + T) ^ 2 = e * κ := div_mul_cancel₀ _ (by positivity)
  have hse : s ≤ e := by
    rw [hsdef, div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨Z, v, hv, hlt⟩ := Mixed.exists_lower hT hd h0.le h1.le hw hsum hb.stationary hij hdiff hη
    hs0 (by
      have b1 : η ≤ s * κ / 2 := by
        have : η * (1 + T) ^ 2 ≤ s * κ / 2 * (1 + T) ^ 2 := by
          calc η * (1 + T) ^ 2 ≤ e * κ ^ 2 / 2 := by linarith
            _ = s * (1 + T) ^ 2 * κ / 2 := by rw [hsT]; ring
            _ = s * κ / 2 * (1 + T) ^ 2 := by ring
        exact le_of_mul_le_mul_right this (by positivity)
      have b2 : s ^ 2 * (1 + T) * T ≤ s * κ / 4 := by
        calc s ^ 2 * (1 + T) * T ≤ s ^ 2 * (1 + T) * (1 + T) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = s * (s * (1 + T) ^ 2) := by ring
          _ = s * (e * κ) := by rw [hsT]
          _ ≤ s * (1 / 4 * κ) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he1 hκ0.le) hs0.le
          _ = s * κ / 4 := by ring
      linarith)
  exact ⟨Z, v, s, hv, hs0, hse, hlt⟩

end

end Mixed
