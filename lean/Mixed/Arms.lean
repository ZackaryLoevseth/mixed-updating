import Mixed.Tree

/-!
A tree with two arms along which the balanced weights grow is absorbed slowly.
-/

open Finset
open scoped ENNReal

namespace Mixed

/-- An arm of a tree: the vertices `p 0 = 0, p 1, p 2, …` lead away from the root, have the degrees
`d₀, d₁, d₂, d₀, …`, and `L` is a set that contains `p (3 k)` and is joined to the rest only by the
edge between `p 1` and the root. -/
structure Arm (par : ℕ → ℕ) (N k d₀ d₁ d₂ : ℕ) (L : Finset (Fin N)) (p : ℕ → ℕ) : Prop where
  zero : p 0 = 0
  lt : ∀ i ≤ 3 * k, p i < N
  par_succ : ∀ i < 3 * k, 0 < p (i + 1) ∧ par (p (i + 1)) = p i
  deg0 : ∀ j ≤ k, deg par N (p (3 * j)) = d₀
  deg1 : ∀ j < k, deg par N (p (3 * j + 1)) = d₁
  deg2 : ∀ j < k, deg par N (p (3 * j + 2)) = d₂
  mem : ∀ x : Fin N, x.val = p (3 * k) → x ∈ L
  closed : ∀ x ∈ L, ∀ u ∉ L, (parGraph par N).Adj u x → x.val = p 1 ∧ u.val = 0

/-- The growth of the weights over one period. -/
noncomputable def period (lam : ℝ) (d₀ d₁ d₂ : ℕ) : ℝ :=
  ratio lam d₀ d₁ * ratio lam d₁ d₂ * ratio lam d₂ d₀

variable {par : ℕ → ℕ} {N k d₀ d₁ d₂ : ℕ} {L R : Finset (Fin N)} {p q : ℕ → ℕ} {lam : ℝ}

theorem Arm.wt_eq (h : Arm par N k d₀ d₁ d₂ L p) (hpar : ∀ y, 0 < y → par y < y) (j : ℕ)
    (hj : j ≤ k) : treeWt par N lam (p (3 * j)) = period lam d₀ d₁ d₂ ^ j := by
  have one : ∀ i < 3 * k, treeWt par N lam (p (i + 1)) =
      treeWt par N lam (p i) * ratio lam (deg par N (p i)) (deg par N (p (i + 1))) := by
    intro i hi
    obtain ⟨h1, h2⟩ := h.par_succ i hi
    unfold treeWt
    rw [wt_of_pos hpar _ h1, h2]
  induction j with
  | zero =>
    rw [mul_zero, h.zero, pow_zero]
    exact wt_zero _
  | succ j ih =>
    have e1 := one (3 * j) (by omega)
    have e2 := one (3 * j + 1) (by omega)
    have e3 := one (3 * j + 2) (by omega)
    rw [h.deg0 j (by omega), h.deg1 j (by omega)] at e1
    rw [h.deg1 j (by omega), show 3 * j + 1 + 1 = 3 * j + 2 by ring, h.deg2 j (by omega)] at e2
    rw [h.deg2 j (by omega), show 3 * j + 2 + 1 = 3 * (j + 1) by ring, h.deg0 (j + 1) hj] at e3
    rw [e3, e2, e1, ih (by omega), pow_succ]
    unfold period
    ring

theorem Arm.nonempty (h : Arm par N k d₀ d₁ d₂ L p) : L.Nonempty :=
  ⟨⟨p (3 * k), h.lt _ le_rfl⟩, h.mem _ rfl⟩

theorem Arm.outflow_le (h : Arm par N k d₀ d₁ d₂ L p) (hpar : ∀ y, 0 < y → par y < y) (hN : 2 ≤ N)
    (hk : 1 ≤ k) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (hd0 : 2 ≤ d₀) (hd1 : 2 ≤ d₁) :
    outflow (parGraph par N) lam (fun x : Fin N => treeWt par N lam x.val) L ≤ 1 / (2 * N) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hp1 : p 1 < N := h.lt 1 (by omega)
  let a : Fin N := ⟨p 1, hp1⟩
  let z : Fin N := ⟨0, by omega⟩
  have hb := treeWt_balanced hpar hN h0 h1
  have hw : ∀ v : Fin N, 0 ≤ treeWt par N lam v.val := fun v =>
    (treeWt_pos hpar hN h0 h1 v.val v.isLt).le
  have key : ∀ x ∈ L, ∀ u ∈ Lᶜ, treeWt par N lam x.val * rate (parGraph par N) lam u x ≤
      if x = a then if u = z then treeWt par N lam a.val * rate (parGraph par N) lam z a else 0
        else 0 := by
    intro x hx u hu
    rw [mem_compl] at hu
    by_cases hA : (parGraph par N).Adj u x
    · obtain ⟨h2, h3⟩ := h.closed x hx u hu hA
      have hxa : x = a := Fin.ext h2
      have huz : u = z := Fin.ext h3
      rw [hxa, huz, ite_eq_left rfl, ite_eq_left rfl]
    · have h2 : rate (parGraph par N) lam u x = 0 := by
        unfold rate
        exact ite_eq_right hA
      rw [h2, mul_zero]
      split_ifs
      · exact mul_nonneg (hw a) (rate_nonneg h0 h1 z a)
      · exact le_rfl
      · exact le_rfl
  have h4 : outflow (parGraph par N) lam (fun x : Fin N => treeWt par N lam x.val) L ≤
      treeWt par N lam a.val * rate (parGraph par N) lam z a := by
    refine (sum_le_sum fun x hx => sum_le_sum fun u hu => key x hx u hu).trans ?_
    have hnn : 0 ≤ treeWt par N lam a.val * rate (parGraph par N) lam z a :=
      mul_nonneg (hw a) (rate_nonneg h0 h1 z a)
    have h5 : ∀ x ∈ L, ∑ u ∈ Lᶜ, (if x = a then if u = z then
        treeWt par N lam a.val * rate (parGraph par N) lam z a else 0 else 0) ≤
        if x = a then treeWt par N lam a.val * rate (parGraph par N) lam z a else 0 := by
      intro x _
      split_ifs with hx
      · rw [sum_ite_eq']
        split_ifs
        · exact le_rfl
        · exact hnn
      · simp
    refine (sum_le_sum h5).trans ?_
    rw [sum_ite_eq']
    split_ifs
    · exact le_rfl
    · exact hnn
  refine h4.trans ?_
  have h5 := hb a z
  dsimp only at h5
  rw [h5]
  have h6 : treeWt par N lam z.val = 1 := wt_zero _
  rw [h6, one_mul]
  have h7 : (parGraph par N).degree z = d₀ := by
    rw [parGraph_degree hpar]
    have := h.deg0 0 (by omega)
    rwa [mul_zero, h.zero] at this
  have h8 : (parGraph par N).degree a = d₁ := by
    rw [parGraph_degree hpar]
    exact h.deg1 0 (by omega)
  unfold rate
  split_ifs
  · rw [h7, h8, Fintype.card_fin, div_le_div_iff₀ hNr (by positivity)]
    have h9 : (2 : ℝ) ≤ d₀ := by exact_mod_cast hd0
    have h10 : (2 : ℝ) ≤ d₁ := by exact_mod_cast hd1
    have h11 : lam / d₁ ≤ lam / 2 := div_le_div_of_nonneg_left h0 (by norm_num) h10
    have h12 : (1 - lam) / d₀ ≤ (1 - lam) / 2 :=
      div_le_div_of_nonneg_left (by linarith) (by norm_num) h9
    nlinarith
  · positivity

theorem Arm.leave_le (h : Arm par N k d₀ d₁ d₂ L p) (hpar : ∀ y, 0 < y → par y < y) (hN : 2 ≤ N)
    (hk : 1 ≤ k) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (hd0 : 2 ≤ d₀) (hd1 : 2 ≤ d₁) (hd2 : 0 < d₂) :
    outflow (parGraph par N) lam (fun x : Fin N => treeWt par N lam x.val) L /
      ∑ x ∈ L, treeWt par N lam x.val ≤ 1 / (2 * N * period lam d₀ d₁ d₂ ^ k) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hg : 0 < period lam d₀ d₁ d₂ := by
    unfold period
    exact mul_pos (mul_pos (ratio_pos h0 h1 (by omega) (by omega))
      (ratio_pos h0 h1 (by omega) hd2)) (ratio_pos h0 h1 hd2 (by omega))
  have h2 : period lam d₀ d₁ d₂ ^ k ≤ ∑ x ∈ L, treeWt par N lam x.val := by
    rw [← h.wt_eq (lam := lam) hpar k le_rfl]
    exact single_le_sum (f := fun x : Fin N => treeWt par N lam x.val)
      (fun x _ => (treeWt_pos hpar hN h0 h1 x.val x.isLt).le)
      (h.mem ⟨p (3 * k), h.lt _ le_rfl⟩ rfl)
  have h3 := h.outflow_le hpar hN hk h0 h1 hd0 hd1
  have h4 : 0 < period lam d₀ d₁ d₂ ^ k := pow_pos hg k
  rw [div_le_div_iff₀ (h4.trans_le h2) (by positivity), one_mul]
  have h5 : outflow (parGraph par N) lam (fun x : Fin N => treeWt par N lam x.val) L * (2 * N) ≤
      1 := by rwa [le_div_iff₀ (by positivity)] at h3
  calc outflow (parGraph par N) lam (fun x : Fin N => treeWt par N lam x.val) L *
        (2 * N * period lam d₀ d₁ d₂ ^ k)
      = outflow (parGraph par N) lam (fun x : Fin N => treeWt par N lam x.val) L * (2 * N) *
        period lam d₀ d₁ d₂ ^ k := by ring
    _ ≤ 1 * period lam d₀ d₁ d₂ ^ k := mul_le_mul_of_nonneg_right h5 h4.le
    _ ≤ _ := by linarith

/-- **A tree with two arms is absorbed slowly**, both from one of the arms and from a single mutant
at a uniformly random vertex. -/
theorem arms_slow (hL : Arm par N k d₀ d₁ d₂ L p) (hR : Arm par N k d₀ d₁ d₂ R q)
    (hLR : Disjoint L R) (hpar : ∀ y, 0 < y → par y < y) (hN : 2 ≤ N) (hk : 1 ≤ k) (h0 : 0 ≤ lam)
    (h1 : lam ≤ 1) (hd0 : 2 ≤ d₀) (hd1 : 2 ≤ d₁) (hd2 : 0 < d₂) :
    ENNReal.ofReal (N / 2 * period lam d₀ d₁ d₂ ^ k) ≤ absorptionTime (parGraph par N) lam 1 L ∧
      ENNReal.ofReal (period lam d₀ d₁ d₂ ^ k / N) ≤
        (∑ u : Fin N, absorptionTime (parGraph par N) lam 1 {u}) / N := by
  haveI : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hNr : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hd := parGraph_degree_pos hpar hN
  have hb := treeWt_balanced hpar hN h0 h1
  have hw : ∀ v : Fin N, 0 < treeWt par N lam v.val := fun v =>
    treeWt_pos hpar hN h0 h1 v.val v.isLt
  have hg : 0 < period lam d₀ d₁ d₂ ^ k := by
    unfold period
    exact pow_pos (mul_pos (mul_pos (ratio_pos h0 h1 (by omega) (by omega))
      (ratio_pos h0 h1 (by omega) hd2)) (ratio_pos h0 h1 hd2 (by omega))) k
  have a1 := hL.leave_le hpar hN hk h0 h1 hd0 hd1 hd2
  have a2 := hR.leave_le hpar hN hk h0 h1 hd0 hd1 hd2
  generalize period lam d₀ d₁ d₂ ^ k = g at *
  constructor
  · have h2 := absorptionTime_ge (G := parGraph par N) (X := L) (p := 1) (q := 1 / (N * g)) hd h0 h1
      zero_le_one (by positivity) fun t => by
        refine le_trans ?_ (alive_ge_of_sets hd h0 h1 hw hb hL.nonempty hR.nonempty hLR t)
        have h3 : 1 / (2 * N * g) + 1 / (2 * N * g) = 1 / (N * g) := by
          field_simp
          norm_num
        have h4 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
        have := mul_le_mul_of_nonneg_left (add_le_add a1 a2) h4
        rw [h3] at this
        linarith
    have e : (1 : ℝ) ^ 2 / (2 * (1 / (N * g))) = N / 2 * g := by
      field_simp
    rwa [e] at h2
  · set W := ∑ x : Fin N, treeWt par N lam x.val with hW
    have hWpos : 0 < W := sum_pos (fun x _ => hw x) univ_nonempty
    have h2 : ∀ u : Fin N, ENNReal.ofReal (N * g * (treeWt par N lam u.val / W) ^ 2) ≤
        absorptionTime (parGraph par N) lam 1 {u} := by
      intro u
      have h3 : ∃ S : Finset (Fin N), S.Nonempty ∧ Disjoint {u} S ∧
          outflow (parGraph par N) lam (fun x : Fin N => treeWt par N lam x.val) S /
            ∑ x ∈ S, treeWt par N lam x.val ≤ 1 / (2 * N * g) := by
        by_cases h4 : u ∈ L
        · exact ⟨R, hR.nonempty, disjoint_singleton_left.2 (disjoint_left.1 hLR h4), a2⟩
        · exact ⟨L, hL.nonempty, disjoint_singleton_left.2 h4, a1⟩
      obtain ⟨S, hS1, hS2, hS3⟩ := h3
      have h5 := absorptionTime_ge (G := parGraph par N) (X := {u})
        (p := treeWt par N lam u.val / W) (q := 1 / (2 * N * g)) hd h0 h1
        (div_nonneg (hw u).le hWpos.le) (by positivity) fun t => by
          refine le_trans ?_ (alive_ge_of_notMem hd h0 h1 hw hb hS1 hS2 t)
          rw [sum_singleton]
          have h4 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
          have := mul_le_mul_of_nonneg_left hS3 h4
          linarith
      have e : (treeWt par N lam u.val / W) ^ 2 / (2 * (1 / (2 * N * g))) =
          N * g * (treeWt par N lam u.val / W) ^ 2 := by
        field_simp
      rwa [e] at h5
    have h3 : g ≤ ∑ u : Fin N, N * g * (treeWt par N lam u.val / W) ^ 2 := by
      rw [← mul_sum]
      have h4 : (∑ u : Fin N, treeWt par N lam u.val / W) ^ 2 ≤
          (#(univ : Finset (Fin N)) : ℝ) * ∑ u : Fin N, (treeWt par N lam u.val / W) ^ 2 :=
        sq_sum_le_card_mul_sum_sq
      rw [← sum_div, ← hW, div_self hWpos.ne', card_univ, Fintype.card_fin, one_pow] at h4
      nlinarith
    have h4 : ENNReal.ofReal g ≤ ∑ u : Fin N, absorptionTime (parGraph par N) lam 1 {u} := by
      refine (ENNReal.ofReal_le_ofReal h3).trans ?_
      rw [ENNReal.ofReal_sum_of_nonneg fun u _ => by positivity]
      exact sum_le_sum fun u _ => h2 u
    rw [ENNReal.ofReal_div_of_pos hNr, ENNReal.ofReal_natCast]
    exact ENNReal.div_le_div_right h4 _

end Mixed
