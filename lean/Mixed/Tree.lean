import Mixed.Lower

/-!
Trees on `0, …, N - 1` given by a parent pointer, their degrees, and the balanced weights on them.
-/

open Finset
open scoped ENNReal

namespace Mixed

/-- The graph on `0, …, N - 1` in which every `y > 0` is joined to `par y`. -/
def parGraph (par : ℕ → ℕ) (N : ℕ) : SimpleGraph (Fin N) where
  Adj x y := (x.val < y.val ∧ par y.val = x.val) ∨ (y.val < x.val ∧ par x.val = y.val)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by rcases h with h | h <;> exact lt_irrefl _ h.1⟩

instance (par : ℕ → ℕ) (N : ℕ) : DecidableRel (parGraph par N).Adj := fun x y => by
  unfold parGraph
  infer_instance

variable {par : ℕ → ℕ} {N : ℕ}

theorem parGraph_adj (x y : Fin N) : (parGraph par N).Adj x y ↔
    (x.val < y.val ∧ par y.val = x.val) ∨ (y.val < x.val ∧ par x.val = y.val) := Iff.rfl

/-- The degree of `x` in the tree cut off at `N`: its children, and its parent unless `x = 0`. -/
def deg (par : ℕ → ℕ) (N x : ℕ) : ℕ :=
  #{y ∈ range N | x < y ∧ par y = x} + if x = 0 then 0 else 1

theorem parGraph_reachable (hpar : ∀ y, 0 < y → par y < y) (h0 : 0 < N) (y : ℕ) (hy : y < N) :
    (parGraph par N).Reachable ⟨0, h0⟩ ⟨y, hy⟩ := by
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    rcases Nat.eq_zero_or_pos y with rfl | h
    · exact SimpleGraph.Reachable.refl _
    · have h1 := hpar y h
      refine (ih (par y) h1 (h1.trans hy)).trans (SimpleGraph.Adj.reachable ?_)
      exact Or.inl ⟨h1, rfl⟩

theorem parGraph_connected (hpar : ∀ y, 0 < y → par y < y) (h0 : 0 < N) :
    (parGraph par N).Connected := by
  haveI : Nonempty (Fin N) := ⟨⟨0, h0⟩⟩
  refine ⟨fun x y => ?_⟩
  exact (parGraph_reachable hpar h0 x.val x.isLt).symm.trans
    (parGraph_reachable hpar h0 y.val y.isLt)

theorem parGraph_isTree (hpar : ∀ y, 0 < y → par y < y) (h0 : 0 < N) :
    (parGraph par N).IsTree := by
  classical
  have hc := parGraph_connected hpar h0
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨hc, le_antisymm ?_ hc.card_vert_le_card_edgeSet_add_one⟩
  let g : {y : Fin N // y ≠ ⟨0, h0⟩} → Sym2 (Fin N) := fun y =>
    s(⟨par y.1.val, (hpar _ (Nat.pos_of_ne_zero fun h => y.2 (Fin.ext h))).trans y.1.isLt⟩, y.1)
  have h1 : (parGraph par N).edgeSet ⊆ Set.range g := by
    intro e
    induction e using Sym2.ind with
    | _ x y =>
      intro h
      rw [SimpleGraph.mem_edgeSet] at h
      rcases h with h | h
      · refine ⟨⟨y, fun h2 => ?_⟩, ?_⟩
        · rw [h2] at h
          exact absurd h.1 (Nat.not_lt_zero _)
        · have h3 : (⟨par y.val, (hpar _ (by omega)).trans y.isLt⟩ : Fin N) = x := Fin.ext h.2
          simp only [g, h3]
      · refine ⟨⟨x, fun h2 => ?_⟩, ?_⟩
        · rw [h2] at h
          exact absurd h.1 (Nat.not_lt_zero _)
        · have h3 : (⟨par x.val, (hpar _ (by omega)).trans x.isLt⟩ : Fin N) = y := Fin.ext h.2
          simp only [g, h3]
          exact Sym2.eq_swap
  have h2 : Nat.card (parGraph par N).edgeSet ≤ Nat.card {y : Fin N // y ≠ ⟨0, h0⟩} := by
    calc Nat.card (parGraph par N).edgeSet ≤ Nat.card (Set.range g) :=
          Nat.card_mono (Set.finite_range g) h1
      _ ≤ _ := Finite.card_range_le g
  have h3 : Nat.card {y : Fin N // y ≠ ⟨0, h0⟩} = N - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_fin,
      Fintype.card_subtype_eq]
  have h4 : Nat.card (Fin N) = N := by rw [Nat.card_eq_fintype_card, Fintype.card_fin]
  omega

theorem parGraph_degree (hpar : ∀ y, 0 < y → par y < y) (x : Fin N) :
    (parGraph par N).degree x = deg par N x.val := by
  have h1 : (parGraph par N).neighborFinset x =
      univ.filter (fun y : Fin N => x.val < y.val ∧ par y.val = x.val) ∪
        univ.filter (fun y : Fin N => y.val < x.val ∧ par x.val = y.val) := by
    ext y
    simp only [SimpleGraph.mem_neighborFinset, mem_union, mem_filter, mem_univ, true_and]
    exact Iff.rfl
  have h2 : Disjoint (univ.filter (fun y : Fin N => x.val < y.val ∧ par y.val = x.val))
      (univ.filter (fun y : Fin N => y.val < x.val ∧ par x.val = y.val)) := by
    rw [disjoint_filter]
    intro y _ h h'
    exact absurd h.1 (by omega)
  rw [← SimpleGraph.card_neighborFinset_eq_degree, h1, card_union_of_disjoint h2]
  unfold deg
  congr 1
  · refine card_bij (fun y _ => y.val) (fun y hy => ?_) (fun y _ z _ h => Fin.ext h) (fun y hy => ?_)
    · rw [mem_filter] at hy ⊢
      exact ⟨mem_range.2 y.isLt, hy.2⟩
    · rw [mem_filter, mem_range] at hy
      exact ⟨⟨y, hy.1⟩, mem_filter.2 ⟨mem_univ _, hy.2⟩, rfl⟩
  · split_ifs with h
    · rw [card_eq_zero, filter_eq_empty_iff]
      intro y _ h3
      omega
    · rw [card_eq_one]
      have h3 := hpar x.val (Nat.pos_of_ne_zero h)
      refine ⟨⟨par x.val, h3.trans x.isLt⟩, ?_⟩
      ext y
      simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]
      constructor
      · exact fun h4 => h4.2.symm
      · exact fun h4 => ⟨by omega, h4.symm⟩

theorem parGraph_degree_pos (hpar : ∀ y, 0 < y → par y < y) (hN : 2 ≤ N) (x : Fin N) :
    0 < (parGraph par N).degree x := by
  rw [parGraph_degree hpar]
  unfold deg
  split_ifs with h
  · rw [add_zero, card_pos]
    refine ⟨1, mem_filter.2 ⟨mem_range.2 (by omega), by omega, ?_⟩⟩
    have := hpar 1 one_pos
    omega
  · omega

/-! ### Balanced weights -/

/-- The ratio of the weights of two neighbours with the degrees `d` (nearer the root) and `e`. -/
noncomputable def ratio (lam : ℝ) (d e : ℕ) : ℝ :=
  (lam * d + (1 - lam) * e) / (lam * e + (1 - lam) * d)

theorem ratio_pos {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) {d e : ℕ} (hd : 0 < d) (he : 0 < e) :
    0 < ratio lam d e := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have he' : (1 : ℝ) ≤ e := by exact_mod_cast he
  have h2 : 0 ≤ 1 - lam := by linarith
  unfold ratio
  apply div_pos <;> nlinarith

/-- Weights on a tree with the prescribed ratios between children and parents. -/
noncomputable def wt (par : ℕ → ℕ) (ρ : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | y + 1 => if h : par (y + 1) < y + 1 then wt par ρ (par (y + 1)) * ρ (y + 1) else 1
decreasing_by exact h

theorem wt_zero (ρ : ℕ → ℝ) : wt par ρ 0 = 1 := by rw [wt]

theorem wt_of_pos (hpar : ∀ y, 0 < y → par y < y) (ρ : ℕ → ℝ) {y : ℕ} (hy : 0 < y) :
    wt par ρ y = wt par ρ (par y) * ρ y := by
  obtain ⟨z, rfl⟩ : ∃ z, y = z + 1 := ⟨y - 1, by omega⟩
  conv_lhs => rw [wt]
  exact dite_eq_left (hpar _ hy)

theorem wt_pos (hpar : ∀ y, 0 < y → par y < y) {ρ : ℕ → ℝ} (hρ : ∀ y, 0 < y → y < N → 0 < ρ y)
    (y : ℕ) (hy : y < N) : 0 < wt par ρ y := by
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    rcases Nat.eq_zero_or_pos y with rfl | h
    · rw [wt_zero]
      exact one_pos
    · rw [wt_of_pos hpar ρ h]
      have h1 := hpar y h
      exact mul_pos (ih _ h1 (h1.trans hy)) (hρ y h hy)

/-- The balanced weights of the tree. -/
noncomputable def treeWt (par : ℕ → ℕ) (N : ℕ) (lam : ℝ) : ℕ → ℝ :=
  wt par fun y => ratio lam (deg par N (par y)) (deg par N y)

theorem deg_pos (hpar : ∀ y, 0 < y → par y < y) (hN : 2 ≤ N) (x : ℕ) (hx : x < N) :
    0 < deg par N x := by
  have := parGraph_degree_pos hpar hN ⟨x, hx⟩
  rwa [parGraph_degree hpar] at this

theorem treeWt_pos (hpar : ∀ y, 0 < y → par y < y) (hN : 2 ≤ N) {lam : ℝ} (h0 : 0 ≤ lam)
    (h1 : lam ≤ 1) (y : ℕ) (hy : y < N) : 0 < treeWt par N lam y :=
  wt_pos hpar (fun z hz hzN => ratio_pos h0 h1
    (deg_pos hpar hN _ ((hpar z hz).trans hzN)) (deg_pos hpar hN z hzN)) y hy

theorem treeWt_balanced (hpar : ∀ y, 0 < y → par y < y) (hN : 2 ≤ N) {lam : ℝ} (h0 : 0 ≤ lam)
    (h1 : lam ≤ 1) :
    Balanced (parGraph par N) lam fun x : Fin N => treeWt par N lam x.val := by
  have h2 : 0 ≤ 1 - lam := by linarith
  have key : ∀ x u : Fin N, x.val < u.val → par u.val = x.val →
      treeWt par N lam x.val * rate (parGraph par N) lam u x =
        treeWt par N lam u.val * rate (parGraph par N) lam x u := by
    intro x u hxu hp
    have a1 : (parGraph par N).Adj x u := Or.inl ⟨hxu, hp⟩
    have a2 := a1.symm
    unfold rate
    rw [ite_eq_left a1, ite_eq_left a2, parGraph_degree hpar, parGraph_degree hpar]
    have e : treeWt par N lam u.val =
        treeWt par N lam x.val * ratio lam (deg par N x.val) (deg par N u.val) := by
      unfold treeWt
      rw [wt_of_pos hpar _ (by omega : 0 < u.val), hp]
    rw [e]
    unfold ratio
    have hx : (1 : ℝ) ≤ deg par N x.val := by exact_mod_cast deg_pos hpar hN _ x.isLt
    have hu : (1 : ℝ) ≤ deg par N u.val := by exact_mod_cast deg_pos hpar hN _ u.isLt
    have hNr : (Fintype.card (Fin N) : ℝ) ≠ 0 := by
      rw [Fintype.card_fin]
      exact_mod_cast (by omega : N ≠ 0)
    generalize (deg par N x.val : ℝ) = a at *
    generalize (deg par N u.val : ℝ) = b at *
    have h3 : lam * b + (1 - lam) * a ≠ 0 := by nlinarith
    have ha : a ≠ 0 := by linarith
    have hb : b ≠ 0 := by linarith
    field_simp
  intro x u
  by_cases h : (parGraph par N).Adj x u
  · rcases h with h | h
    · exact key x u h.1 h.2
    · exact (key u x h.1 h.2).symm
  · have h' : ¬(parGraph par N).Adj u x := fun h3 => h h3.symm
    unfold rate
    rw [ite_eq_right h, ite_eq_right h', mul_zero, mul_zero]

end Mixed
