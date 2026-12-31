import Mixed.Arms

/-!
Two explicit families of trees of maximum degree 4, one for mixes above one half and one for mixes
below one half, and the exponential lower bound on them.
-/

open Finset
open scoped ENNReal

namespace Mixed

/-! ### The trees -/

/-- Parent pointers of the tree for mixes above one half.  Away from the root, the degrees along both
arms are `4, 3, 2, 4, 3, 2, …`. -/
def parHi (y : ℕ) : ℕ :=
  if y < 5 then 0
  else if y % 12 = 1 ∨ y % 12 = 2 ∨ y % 12 = 7 ∨ y % 12 = 8 then y - 4
  else if y % 12 = 3 ∨ y % 12 = 4 then y - 6
  else y - 2

/-- Parent pointers of the tree for mixes below one half.  Away from the root, the degrees along both
arms are `2, 3, 4, 2, 3, 4, …`. -/
def parLo (y : ℕ) : ℕ :=
  if y < 3 then 0
  else if y % 12 = 5 ∨ y % 12 = 6 ∨ y % 12 = 9 ∨ y % 12 = 10 then y - 4
  else if y % 12 = 11 ∨ y % 12 = 0 then y - 6
  else y - 2

theorem parHi_lt (y : ℕ) (hy : 0 < y) : parHi y < y := by
  unfold parHi
  split_ifs <;> omega

theorem parLo_lt (y : ℕ) (hy : 0 < y) : parLo y < y := by
  unfold parLo
  split_ifs <;> omega

variable {N : ℕ}

/-! ### Degrees -/

theorem deg_le_four {par : ℕ → ℕ} (h0 : ∀ y, par y = 0 → y ≤ 4)
    (h1 : ∀ x y, 0 < x → x < y → par y = x → y = x + 2 ∨ y = x + 4 ∨ y = x + 6) (x : ℕ) :
    deg par N x ≤ 4 := by
  unfold deg
  by_cases hx : x = 0
  · subst hx
    rw [ite_eq_left rfl, add_zero]
    refine (card_le_card (t := {1, 2, 3, 4}) fun y hy => ?_).trans card_le_four
    rw [mem_filter] at hy
    have := h0 y hy.2.2
    simp only [mem_insert, mem_singleton]
    omega
  · rw [ite_eq_right hx]
    refine Nat.succ_le_succ ((card_le_card (t := {x + 2, x + 4, x + 6}) fun y hy => ?_).trans
      card_le_three)
    rw [mem_filter] at hy
    have := h1 x y (by omega) hy.2.1 hy.2.2
    simpa only [mem_insert, mem_singleton] using this

theorem deg_parHi_le (x : ℕ) : deg parHi N x ≤ 4 := by
  refine deg_le_four (fun y h => ?_) (fun x y hx hxy h => ?_) x
  · unfold parHi at h
    split_ifs at h <;> omega
  · unfold parHi at h
    split_ifs at h <;> omega

theorem deg_parLo_le (x : ℕ) : deg parLo N x ≤ 4 := by
  refine deg_le_four (fun y h => ?_) (fun x y hx hxy h => ?_) x
  · unfold parLo at h
    split_ifs at h <;> omega
  · unfold parLo at h
    split_ifs at h <;> omega

theorem deg_of_children {par : ℕ → ℕ} {x : ℕ} (hx : 0 < x) {S : Finset ℕ}
    (hS : ({y ∈ range N | x < y ∧ par y = x} : Finset ℕ) = S) : deg par N x = #S + 1 := by
  unfold deg
  rw [hS, ite_eq_right (by omega)]

theorem deg_hi_zero (hN : 5 ≤ N) : deg parHi N 0 = 4 := by
  have h : ({y ∈ range N | 0 < y ∧ parHi y = 0} : Finset ℕ) = {1, 2, 3, 4} := by
    ext y
    simp only [mem_filter, mem_range, mem_insert, mem_singleton]
    unfold parHi
    split_ifs <;> omega
  unfold deg
  rw [h]
  rfl

theorem deg_hi_one {x : ℕ} (hx : x % 12 = 3 ∨ x % 12 = 4) (hN : x + 4 < N) :
    deg parHi N x = 3 := by
  rw [deg_of_children (S := {x + 2, x + 4}) (by omega)]
  · rw [card_pair (by omega)]
  · ext y
    simp only [mem_filter, mem_range, mem_insert, mem_singleton]
    unfold parHi
    split_ifs <;> omega

theorem deg_hi_two {x : ℕ} (hx : x % 12 = 7 ∨ x % 12 = 8) (hN : x + 2 < N) :
    deg parHi N x = 2 := by
  rw [deg_of_children (S := {x + 2}) (by omega)]
  · rw [card_singleton]
  · ext y
    simp only [mem_filter, mem_range, mem_singleton]
    unfold parHi
    split_ifs <;> omega

theorem deg_hi_three {x : ℕ} (hx : x % 12 = 9 ∨ x % 12 = 10) (hN : x + 6 < N) :
    deg parHi N x = 4 := by
  rw [deg_of_children (S := {x + 2, x + 4, x + 6}) (by omega)]
  · rw [card_eq_three.2 ⟨x + 2, x + 4, x + 6, by omega, by omega, by omega, rfl⟩]
  · ext y
    simp only [mem_filter, mem_range, mem_insert, mem_singleton]
    unfold parHi
    split_ifs <;> omega

theorem deg_lo_zero (hN : 3 ≤ N) : deg parLo N 0 = 2 := by
  have h : ({y ∈ range N | 0 < y ∧ parLo y = 0} : Finset ℕ) = {1, 2} := by
    ext y
    simp only [mem_filter, mem_range, mem_insert, mem_singleton]
    unfold parLo
    split_ifs <;> omega
  unfold deg
  rw [h]
  rfl

theorem deg_lo_one {x : ℕ} (hx : x % 12 = 1 ∨ x % 12 = 2) (hN : x + 4 < N) :
    deg parLo N x = 3 := by
  rw [deg_of_children (S := {x + 2, x + 4}) (by omega)]
  · rw [card_pair (by omega)]
  · ext y
    simp only [mem_filter, mem_range, mem_insert, mem_singleton]
    unfold parLo
    split_ifs <;> omega

theorem deg_lo_two {x : ℕ} (hx : x % 12 = 5 ∨ x % 12 = 6) (hN : x + 6 < N) :
    deg parLo N x = 4 := by
  rw [deg_of_children (S := {x + 2, x + 4, x + 6}) (by omega)]
  · rw [card_eq_three.2 ⟨x + 2, x + 4, x + 6, by omega, by omega, by omega, rfl⟩]
  · ext y
    simp only [mem_filter, mem_range, mem_insert, mem_singleton]
    unfold parLo
    split_ifs <;> omega

theorem deg_lo_three {x : ℕ} (hx : 0 < x) (hx2 : x % 12 = 11 ∨ x % 12 = 0) (hN : x + 2 < N) :
    deg parLo N x = 2 := by
  rw [deg_of_children (S := {x + 2}) hx]
  · rw [card_singleton]
  · ext y
    simp only [mem_filter, mem_range, mem_singleton]
    unfold parLo
    split_ifs <;> omega

/-! ### The arms -/

/-- The vertices along the two arms (`b = 0, 1`) of the first tree. -/
def armHi (b i : ℕ) : ℕ :=
  if i = 0 then 0 else if i % 3 = 1 then 12 * (i / 3) + 3 + b
  else if i % 3 = 2 then 12 * (i / 3) + 7 + b else 12 * (i / 3) - 3 + b

/-- The vertices along the two arms (`b = 0, 1`) of the second tree. -/
def armLo (b i : ℕ) : ℕ :=
  if i = 0 then 0 else if i % 3 = 1 then 12 * (i / 3) + 1 + b
  else if i % 3 = 2 then 12 * (i / 3) + 5 + b else 12 * (i / 3) - 1 + b

/-- One side of the first tree: the odd numbers from 3 on, or the even numbers from 4 on. -/
def sideHi (N b : ℕ) : Finset (Fin N) := {x | 3 ≤ x.val ∧ x.val % 2 = (1 + b) % 2}

/-- One side of the second tree: the odd numbers, or the even numbers from 2 on. -/
def sideLo (N b : ℕ) : Finset (Fin N) := {x | 1 ≤ x.val ∧ x.val % 2 = (1 + b) % 2}

theorem armHi_one (b j : ℕ) : armHi b (3 * j + 1) = 12 * j + 3 + b := by
  unfold armHi
  split_ifs <;> first | contradiction | omega

theorem armHi_two (b j : ℕ) : armHi b (3 * j + 2) = 12 * j + 7 + b := by
  unfold armHi
  split_ifs <;> first | contradiction | omega

theorem armHi_three (b j : ℕ) : armHi b (3 * j + 3) = 12 * j + 9 + b := by
  unfold armHi
  split_ifs <;> first | contradiction | omega

theorem armLo_one (b j : ℕ) : armLo b (3 * j + 1) = 12 * j + 1 + b := by
  unfold armLo
  split_ifs <;> first | contradiction | omega

theorem armLo_two (b j : ℕ) : armLo b (3 * j + 2) = 12 * j + 5 + b := by
  unfold armLo
  split_ifs <;> first | contradiction | omega

theorem armLo_three (b j : ℕ) : armLo b (3 * j + 3) = 12 * j + 11 + b := by
  unfold armLo
  split_ifs <;> first | contradiction | omega

theorem mod_three (i : ℕ) :
    i = 0 ∨ ∃ j, i = 3 * j + 1 ∨ i = 3 * j + 2 ∨ i = 3 * j + 3 := by
  rcases Nat.eq_zero_or_pos i with h | h
  · exact Or.inl h
  · exact Or.inr ⟨(i - 1) / 3, by omega⟩

theorem parHi_arm (b i : ℕ) (hb : b ≤ 1) : parHi (armHi b (i + 1)) = armHi b i := by
  rcases mod_three i with rfl | ⟨j, rfl | rfl | rfl⟩
  · have e : armHi b (0 + 1) = 3 + b := by
      have := armHi_one b 0
      simpa using this
    rw [e]
    unfold parHi
    rw [ite_eq_left (by omega)]
    rfl
  · rw [show 3 * j + 1 + 1 = 3 * j + 2 by ring, armHi_one, armHi_two]
    unfold parHi
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    omega
  · rw [show 3 * j + 2 + 1 = 3 * j + 3 by ring, armHi_two, armHi_three]
    unfold parHi
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    omega
  · rw [show 3 * j + 3 + 1 = 3 * (j + 1) + 1 by ring, armHi_one, armHi_three]
    unfold parHi
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    omega

theorem parLo_arm (b i : ℕ) (hb : b ≤ 1) : parLo (armLo b (i + 1)) = armLo b i := by
  rcases mod_three i with rfl | ⟨j, rfl | rfl | rfl⟩
  · have e : armLo b (0 + 1) = 1 + b := by
      have := armLo_one b 0
      simpa using this
    rw [e]
    unfold parLo
    rw [ite_eq_left (by omega)]
    rfl
  · rw [show 3 * j + 1 + 1 = 3 * j + 2 by ring, armLo_one, armLo_two]
    unfold parLo
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    omega
  · rw [show 3 * j + 2 + 1 = 3 * j + 3 by ring, armLo_two, armLo_three]
    unfold parLo
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    omega
  · rw [show 3 * j + 3 + 1 = 3 * (j + 1) + 1 by ring, armLo_one, armLo_three]
    unfold parLo
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    omega

theorem armHi_bound (b i : ℕ) (hb : b ≤ 1) : 0 < armHi b (i + 1) ∧ armHi b i ≤ 4 * i := by
  constructor
  · rcases mod_three (i + 1) with h | ⟨j, h | h | h⟩
    · omega
    · rw [h, armHi_one]
      omega
    · rw [h, armHi_two]
      omega
    · rw [h, armHi_three]
      omega
  · rcases mod_three i with rfl | ⟨j, rfl | rfl | rfl⟩
    · exact le_rfl
    · rw [armHi_one]
      omega
    · rw [armHi_two]
      omega
    · rw [armHi_three]
      omega

theorem armLo_bound (b i : ℕ) (hb : b ≤ 1) : 0 < armLo b (i + 1) ∧ armLo b i ≤ 4 * i := by
  constructor
  · rcases mod_three (i + 1) with h | ⟨j, h | h | h⟩
    · omega
    · rw [h, armLo_one]
      omega
    · rw [h, armLo_two]
      omega
    · rw [h, armLo_three]
      omega
  · rcases mod_three i with rfl | ⟨j, rfl | rfl | rfl⟩
    · exact le_rfl
    · rw [armLo_one]
      omega
    · rw [armLo_two]
      omega
    · rw [armLo_three]
      omega

theorem closed_hi {b : ℕ} (hb : b ≤ 1) {x u : ℕ} (hx : 3 ≤ x ∧ x % 2 = (1 + b) % 2)
    (hu : ¬(3 ≤ u ∧ u % 2 = (1 + b) % 2)) (h : (u < x ∧ parHi x = u) ∨ (x < u ∧ parHi u = x)) :
    x = 3 + b ∧ u = 0 := by
  unfold parHi at h
  rcases h with ⟨_, h⟩ | ⟨_, h⟩
  · split_ifs at h <;> omega
  · split_ifs at h <;> omega

theorem closed_lo {b : ℕ} (hb : b ≤ 1) {x u : ℕ} (hx : 1 ≤ x ∧ x % 2 = (1 + b) % 2)
    (hu : ¬(1 ≤ u ∧ u % 2 = (1 + b) % 2)) (h : (u < x ∧ parLo x = u) ∨ (x < u ∧ parLo u = x)) :
    x = 1 + b ∧ u = 0 := by
  unfold parLo at h
  rcases h with ⟨_, h⟩ | ⟨_, h⟩
  · split_ifs at h <;> omega
  · split_ifs at h <;> omega

theorem arm_hi {b k : ℕ} (hb : b ≤ 1) (hk : 1 ≤ k) (hN : 12 * k + 5 ≤ N) :
    Arm parHi N k 4 3 2 (sideHi N b) (armHi b) where
  zero := rfl
  lt i hi := by
    have := (armHi_bound b i hb).2
    omega
  par_succ i _ := ⟨(armHi_bound b i hb).1, parHi_arm b i hb⟩
  deg0 j hj := by
    rcases Nat.eq_zero_or_pos j with rfl | h
    · exact deg_hi_zero (by omega)
    · obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
      rw [show 3 * (m + 1) = 3 * m + 3 by ring, armHi_three]
      exact deg_hi_three (by omega) (by omega)
  deg1 j hj := by
    rw [armHi_one]
    exact deg_hi_one (by omega) (by omega)
  deg2 j hj := by
    rw [armHi_two]
    exact deg_hi_two (by omega) (by omega)
  mem x hx := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [show 3 * (m + 1) = 3 * m + 3 by ring, armHi_three] at hx
    exact mem_filter.2 ⟨mem_univ _, by omega, by omega⟩
  closed x hx u hu h := by
    have e : armHi b 1 = 3 + b := by simpa using armHi_one b 0
    rw [e]
    exact closed_hi hb (mem_filter.1 hx).2 (fun h2 => hu (mem_filter.2 ⟨mem_univ _, h2⟩)) h

theorem arm_lo {b k : ℕ} (hb : b ≤ 1) (hk : 1 ≤ k) (hN : 12 * k + 5 ≤ N) :
    Arm parLo N k 2 3 4 (sideLo N b) (armLo b) where
  zero := rfl
  lt i hi := by
    have := (armLo_bound b i hb).2
    omega
  par_succ i _ := ⟨(armLo_bound b i hb).1, parLo_arm b i hb⟩
  deg0 j hj := by
    rcases Nat.eq_zero_or_pos j with rfl | h
    · exact deg_lo_zero (by omega)
    · obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
      rw [show 3 * (m + 1) = 3 * m + 3 by ring, armLo_three]
      exact deg_lo_three (by omega) (by omega) (by omega)
  deg1 j hj := by
    rw [armLo_one]
    exact deg_lo_one (by omega) (by omega)
  deg2 j hj := by
    rw [armLo_two]
    exact deg_lo_two (by omega) (by omega)
  mem x hx := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [show 3 * (m + 1) = 3 * m + 3 by ring, armLo_three] at hx
    exact mem_filter.2 ⟨mem_univ _, by omega, by omega⟩
  closed x hx u hu h := by
    have e : armLo b 1 = 1 + b := by simpa using armLo_one b 0
    rw [e]
    exact closed_lo hb (mem_filter.1 hx).2 (fun h2 => hu (mem_filter.2 ⟨mem_univ _, h2⟩)) h

theorem side_disjoint_hi : Disjoint (sideHi N 0) (sideHi N 1) := by
  rw [disjoint_left]
  intro x h1 h2
  simp only [sideHi, mem_filter, mem_univ, true_and] at h1 h2
  omega

theorem side_disjoint_lo : Disjoint (sideLo N 0) (sideLo N 1) := by
  rw [disjoint_left]
  intro x h1 h2
  simp only [sideLo, mem_filter, mem_univ, true_and] at h1 h2
  omega

/-! ### The growth factor -/

/-- The growth factor `1 + Λ(1 - Λ)(2Λ - 1) / ((4 - Λ)(3 - Λ)(1 + Λ))` with `Λ = max λ (1 - λ)`. -/
noncomputable def growth (lam : ℝ) : ℝ :=
  1 + max lam (1 - lam) * (1 - max lam (1 - lam)) * (2 * max lam (1 - lam) - 1) /
    ((4 - max lam (1 - lam)) * (3 - max lam (1 - lam)) * (1 + max lam (1 - lam)))

theorem one_lt_growth {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (h2 : lam ≠ 1 / 2) :
    1 < growth lam := by
  unfold growth
  have h3 : 1 / 2 < max lam (1 - lam) := by
    rcases lt_or_gt_of_ne h2 with h | h
    · exact lt_max_of_lt_right (by linarith)
    · exact lt_max_of_lt_left h
  have h4 : max lam (1 - lam) < 1 := max_lt h1 (by linarith)
  generalize max lam (1 - lam) = m at *
  have h5 : 0 < m * (1 - m) * (2 * m - 1) / ((4 - m) * (3 - m) * (1 + m)) :=
    div_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith))
      (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith))
  linarith

theorem period_hi {lam : ℝ} (h0 : 1 / 2 ≤ lam) (h1 : lam ≤ 1) :
    period lam 4 3 2 = growth lam := by
  unfold period ratio growth
  rw [max_eq_left (by linarith)]
  push_cast
  have a1 : lam * 3 + (1 - lam) * 4 ≠ 0 := by nlinarith
  have a2 : lam * 2 + (1 - lam) * 3 ≠ 0 := by nlinarith
  have a3 : lam * 4 + (1 - lam) * 2 ≠ 0 := by nlinarith
  have a4 : 4 - lam ≠ 0 := by linarith
  have a5 : 3 - lam ≠ 0 := by linarith
  have a6 : 1 + lam ≠ 0 := by linarith
  rw [show lam * 3 + (1 - lam) * 4 = 4 - lam by ring,
    show lam * 2 + (1 - lam) * 3 = 3 - lam by ring,
    show lam * 4 + (1 - lam) * 2 = 2 * (1 + lam) by ring]
  field_simp
  ring

theorem period_lo {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1 / 2) :
    period lam 2 3 4 = growth lam := by
  unfold period ratio growth
  rw [max_eq_right (by linarith)]
  push_cast
  have a4 : 2 + lam ≠ 0 := by linarith
  have a5 : 3 + lam ≠ 0 := by linarith
  have a6 : 2 - lam ≠ 0 := by linarith
  rw [show lam * 3 + (1 - lam) * 2 = 2 + lam by ring,
    show lam * 4 + (1 - lam) * 3 = 3 + lam by ring,
    show lam * 2 + (1 - lam) * 4 = 2 * (2 - lam) by ring,
    show 4 - (1 - lam) = 3 + lam by ring, show 3 - (1 - lam) = 2 + lam by ring,
    show 1 + (1 - lam) = 2 - lam by ring]
  field_simp
  ring

/-! ### The theorem -/

/-- **Exponential absorption time (Theorem 1).**  For every mix `λ` strictly between 0 and 1 other
than 1/2, and every `N ≥ 17`, there is a tree on `N` vertices with all degrees at most 4 on which the
expected absorption time at equal fitness is at least `(N/2) γ^k` from some starting set, and at least
`γ^k / N` on average from one mutant at a uniformly random vertex, where `γ = growth λ > 1` and
`k = ⌊(N - 5)/12⌋`. -/
theorem exponential_absorption {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (h2 : lam ≠ 1 / 2) {N : ℕ}
    (hN : 17 ≤ N) :
    ∃ (G : SimpleGraph (Fin N)) (_ : DecidableRel G.Adj), G.IsTree ∧ (∀ v, G.degree v ≤ 4) ∧
      (∃ X₀, ENNReal.ofReal (N / 2 * growth lam ^ ((N - 5) / 12)) ≤ absorptionTime G lam 1 X₀) ∧
      ENNReal.ofReal (growth lam ^ ((N - 5) / 12) / N) ≤
        (∑ u, absorptionTime G lam 1 {u}) / N := by
  have hk : 1 ≤ (N - 5) / 12 := by omega
  have hk2 : 12 * ((N - 5) / 12) + 5 ≤ N := by omega
  rcases lt_or_gt_of_ne h2 with h | h
  · have h3 := arms_slow (arm_lo (b := 0) (by omega) hk hk2) (arm_lo (b := 1) (by omega) hk hk2)
      side_disjoint_lo parLo_lt (by omega) hk h0.le h1.le (by omega) (by omega) (by omega)
    rw [period_lo h0.le h.le] at h3
    refine ⟨parGraph parLo N, inferInstance, parGraph_isTree parLo_lt (by omega), fun v => ?_,
      ⟨_, h3.1⟩, h3.2⟩
    rw [parGraph_degree parLo_lt]
    exact deg_parLo_le _
  · have h3 := arms_slow (arm_hi (b := 0) (by omega) hk hk2) (arm_hi (b := 1) (by omega) hk hk2)
      side_disjoint_hi parHi_lt (by omega) hk h0.le h1.le (by omega) (by omega) (by omega)
    rw [period_hi h.le h1.le] at h3
    refine ⟨parGraph parHi N, inferInstance, parGraph_isTree parHi_lt (by omega), fun v => ?_,
      ⟨_, h3.1⟩, h3.2⟩
    rw [parGraph_degree parHi_lt]
    exact deg_parHi_le _

end Mixed
