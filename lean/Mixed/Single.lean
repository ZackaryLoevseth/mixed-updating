import Mixed.Slope
import Mixed.Cater

/-!
The two families of trees again, now with the roles exchanged: the weights fall away from the root.
On them, for a fitness slightly above 1, one more mutant can lower the fixation probability.
-/

open Finset Filter
open scoped ENNReal Topology

namespace Mixed

variable {par : ℕ → ℕ} {N k : ℕ} {lam g : ℝ}

/-! ### Weights up to a constant factor -/

theorem ratio_bounds (h0 : 0 ≤ lam) (h1 : lam ≤ 1) {d e : ℕ} (hd : 0 < d) (hd4 : d ≤ 4)
    (he : 0 < e) (he4 : e ≤ 4) : ratio lam d e ≤ 4 ∧ 1 ≤ 4 * ratio lam d e := by
  have a1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have a2 : (d : ℝ) ≤ 4 := by exact_mod_cast hd4
  have a3 : (1 : ℝ) ≤ e := by exact_mod_cast he
  have a4 : (e : ℝ) ≤ 4 := by exact_mod_cast he4
  have hδ : 0 ≤ 1 - lam := by linarith
  have b1 : 0 < lam * e + (1 - lam) * d := by nlinarith
  unfold ratio
  constructor
  · rw [div_le_iff₀ b1]
    nlinarith
  · rw [← mul_div_assoc, le_div_iff₀ b1]
    nlinarith

theorem ratio_mul (h0 : 0 ≤ lam) (h1 : lam ≤ 1) {d e : ℕ} (hd : 0 < d) (he : 0 < e) :
    ratio lam d e * ratio lam e d = 1 := by
  have a1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have a3 : (1 : ℝ) ≤ e := by exact_mod_cast he
  have hδ : 0 ≤ 1 - lam := by linarith
  have b1 : lam * e + (1 - lam) * d ≠ 0 := by nlinarith
  have b2 : lam * d + (1 - lam) * e ≠ 0 := by nlinarith
  unfold ratio
  rw [div_mul_div_comm, mul_comm (lam * (d : ℝ) + (1 - lam) * e), div_self (mul_ne_zero b1 b2)]

theorem period_mul (h0 : 0 ≤ lam) (h1 : lam ≤ 1) : period lam 4 3 2 * period lam 2 3 4 = 1 := by
  unfold period
  calc _ = (ratio lam 4 3 * ratio lam 3 4) * (ratio lam 3 2 * ratio lam 2 3) *
        (ratio lam 2 4 * ratio lam 4 2) := by ring
    _ = 1 := by
        rw [ratio_mul h0 h1 (by norm_num) (by norm_num), ratio_mul h0 h1 (by norm_num) (by norm_num),
          ratio_mul h0 h1 (by norm_num) (by norm_num), one_mul, one_mul]

/-- The weight at `y` is `g ^ m` up to a factor of at most `4 ^ n`. -/
def Near (par : ℕ → ℕ) (N : ℕ) (lam g : ℝ) (n m y : ℕ) : Prop :=
  g ^ m ≤ 4 ^ n * treeWt par N lam y ∧ treeWt par N lam y ≤ 4 ^ n * g ^ m

theorem Near.step (hpar : ∀ y, 0 < y → par y < y) (hN : 2 ≤ N) (hdeg : ∀ x, deg par N x ≤ 4)
    (h0 : 0 ≤ lam) (h1 : lam ≤ 1) {n m y z : ℕ} (hy0 : 0 < y) (hyN : y < N) (hz : par y = z)
    (h : Near par N lam g n m z) : Near par N lam g (n + 1) m y := by
  have hp := hpar y hy0
  have e : treeWt par N lam y =
      treeWt par N lam z * ratio lam (deg par N z) (deg par N y) := by
    unfold treeWt
    rw [wt_of_pos hpar _ hy0, hz]
  rw [hz] at hp
  have hzN := hp.trans hyN
  obtain ⟨a1, a2⟩ := ratio_bounds h0 h1 (deg_pos hpar hN z hzN) (hdeg z) (deg_pos hpar hN y hyN)
    (hdeg y)
  have a3 := treeWt_pos hpar hN h0 h1 z hzN
  have a4 : (0 : ℝ) < 4 ^ n := by positivity
  unfold Near at h ⊢
  rw [e, pow_succ]
  constructor
  · calc g ^ m ≤ 4 ^ n * treeWt par N lam z * 1 := by rw [mul_one]; exact h.1
      _ ≤ 4 ^ n * treeWt par N lam z * (4 * ratio lam (deg par N z) (deg par N y)) :=
          mul_le_mul_of_nonneg_left a2 (by positivity)
      _ = _ := by ring
  · calc treeWt par N lam z * ratio lam (deg par N z) (deg par N y) ≤ treeWt par N lam z * 4 :=
          mul_le_mul_of_nonneg_left a1 a3.le
      _ ≤ 4 ^ n * g ^ m * 4 := mul_le_mul_of_nonneg_right h.2 (by norm_num)
      _ = _ := by ring

theorem Near.mono {n n' m y : ℕ} (hn : n ≤ n') (hg : 0 ≤ g) (hW : 0 ≤ treeWt par N lam y)
    (h : Near par N lam g n m y) : Near par N lam g n' m y := by
  have h2 : (4 : ℝ) ^ n ≤ 4 ^ n' := pow_le_pow_right₀ (by norm_num) hn
  have h3 : 0 ≤ g ^ m := pow_nonneg hg m
  exact ⟨h.1.trans (mul_le_mul_of_nonneg_right h2 hW), h.2.trans (mul_le_mul_of_nonneg_right h2 h3)⟩

theorem near_of_eq {m y : ℕ} (h : treeWt par N lam y = g ^ m) : Near par N lam g 0 m y := by
  unfold Near
  rw [h, pow_zero, one_mul]
  exact ⟨le_rfl, le_rfl⟩

/-! ### The levels of the two trees -/

theorem near_hi (hk : 1 ≤ k) (hN : 12 * k + 5 ≤ N) (hN' : N ≤ 12 * k + 16) (h0 : 0 ≤ lam)
    (h1 : lam ≤ 1) (hg : 0 ≤ period lam 4 3 2) (y : ℕ) (hy : y < N) :
    Near parHi N lam (period lam 4 3 2) 5 (min ((y + 3) / 12) k) y := by
  have hW : ∀ y < N, 0 ≤ treeWt parHi N lam y := fun y hy =>
    (treeWt_pos parHi_lt (by omega) h0 h1 y hy).le
  have st : ∀ {n m y : ℕ} (z : ℕ), 0 < y → y < N → parHi y = z →
      Near parHi N lam (period lam 4 3 2) n m z →
      Near parHi N lam (period lam 4 3 2) (n + 1) m y := fun z a b c d =>
    d.step parHi_lt (by omega) deg_parHi_le h0 h1 a b c
  have s0 : Near parHi N lam (period lam 4 3 2) 0 0 0 := near_of_eq (wt_zero _)
  have sp : ∀ m b, b ≤ 1 → m + 1 ≤ k →
      Near parHi N lam (period lam 4 3 2) 0 (m + 1) (12 * m + 9 + b) := fun m b hb hm => by
    have h2 := (arm_hi (N := N) hb hk hN).wt_eq (lam := lam) parHi_lt (m + 1) hm
    rw [show 3 * (m + 1) = 3 * m + 3 by ring, armHi_three] at h2
    exact near_of_eq h2
  have s1 : ∀ m b, b ≤ 1 → m ≤ k → 12 * m + 3 + b < N →
      Near parHi N lam (period lam 4 3 2) 1 m (12 * m + 3 + b) := fun m b hb hm hlt => by
    rcases m with _ | m
    · exact st 0 (by omega) hlt (by unfold parHi; split_ifs <;> omega) s0
    · exact st (12 * m + 9 + b) (by omega) hlt (by unfold parHi; split_ifs <;> omega)
        (sp m b hb hm)
  have s2 : ∀ m b, b ≤ 1 → m ≤ k → 12 * m + 5 + b < N →
      Near parHi N lam (period lam 4 3 2) 2 m (12 * m + 5 + b) := fun m b hb hm hlt =>
    st (12 * m + 3 + b) (by omega) hlt (by unfold parHi; split_ifs <;> omega)
      (s1 m b hb hm (by omega))
  have s3 : ∀ m b, b ≤ 1 → m ≤ k → 12 * m + 7 + b < N →
      Near parHi N lam (period lam 4 3 2) 2 m (12 * m + 7 + b) := fun m b hb hm hlt =>
    st (12 * m + 3 + b) (by omega) hlt (by unfold parHi; split_ifs <;> omega)
      (s1 m b hb hm (by omega))
  have s4 : ∀ m b, b ≤ 1 → m ≤ k → 12 * m + 9 + b < N →
      Near parHi N lam (period lam 4 3 2) 3 (min (m + 1) k) (12 * m + 9 + b) :=
    fun m b hb hm hlt => by
      rcases Nat.lt_or_ge k (m + 1) with h2 | h2
      · rw [min_eq_right h2.le, show k = m by omega]
        exact st (12 * m + 7 + b) (by omega) hlt (by unfold parHi; split_ifs <;> omega)
          (s3 m b hb hm (by omega))
      · rw [min_eq_left h2]
        exact (sp m b hb h2).mono (by omega) hg (hW _ hlt)
  have s5 : ∀ m b, b ≤ 1 → m ≤ k → 12 * m + 11 + b < N →
      Near parHi N lam (period lam 4 3 2) 4 (min (m + 1) k) (12 * m + 11 + b) :=
    fun m b hb hm hlt =>
      st (12 * m + 9 + b) (by omega) hlt (by unfold parHi; split_ifs <;> omega)
        (s4 m b hb hm (by omega))
  have s6 : ∀ m b, b ≤ 1 → m ≤ k → 12 * m + 13 + b < N →
      Near parHi N lam (period lam 4 3 2) 4 (min (m + 1) k) (12 * m + 13 + b) :=
    fun m b hb hm hlt =>
      st (12 * m + 9 + b) (by omega) hlt (by unfold parHi; split_ifs <;> omega)
        (s4 m b hb hm (by omega))
  have s7 : ∀ m b, b ≤ 1 → m ≤ k → 12 * m + 15 + b < N →
      Near parHi N lam (period lam 4 3 2) 4 (min (m + 1) k) (12 * m + 15 + b) :=
    fun m b hb hm hlt =>
      st (12 * m + 9 + b) (by omega) hlt (by unfold parHi; split_ifs <;> omega)
        (s4 m b hb hm (by omega))
  rcases Nat.eq_zero_or_pos y with rfl | hy0
  · exact s0.mono (by omega) hg (hW _ hy)
  rcases Nat.lt_or_ge y 3 with h3 | h3
  · have e : (y + 3) / 12 = 0 := by omega
    rw [e, Nat.zero_min]
    exact (st 0 hy0 hy (by unfold parHi; split_ifs <;> omega) s0).mono (by omega) hg (hW _ hy)
  obtain ⟨m, b, hb, hyc⟩ : ∃ m b, b ≤ 1 ∧ (y = 12 * m + 3 + b ∨ y = 12 * m + 5 + b ∨
      y = 12 * m + 7 + b ∨ y = 12 * m + 9 + b ∨ y = 12 * m + 11 + b ∨ y = 12 * m + 13 + b) :=
    ⟨(y - 3) / 12, (y - 3) % 2, by omega, by omega⟩
  have hmk : m ≤ k ∨ (m = k + 1 ∧ b = 0 ∧ y = 12 * k + 15) := by omega
  rcases hmk with hm | ⟨rfl, rfl, rfl⟩
  · rcases hyc with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show (12 * m + 3 + b + 3) / 12 = m by omega, min_eq_left hm]
      exact (s1 m b hb hm hy).mono (by omega) hg (hW _ hy)
    · rw [show (12 * m + 5 + b + 3) / 12 = m by omega, min_eq_left hm]
      exact (s2 m b hb hm hy).mono (by omega) hg (hW _ hy)
    · rw [show (12 * m + 7 + b + 3) / 12 = m by omega, min_eq_left hm]
      exact (s3 m b hb hm hy).mono (by omega) hg (hW _ hy)
    · rw [show (12 * m + 9 + b + 3) / 12 = m + 1 by omega]
      exact (s4 m b hb hm hy).mono (by omega) hg (hW _ hy)
    · rw [show (12 * m + 11 + b + 3) / 12 = m + 1 by omega]
      exact (s5 m b hb hm hy).mono (by omega) hg (hW _ hy)
    · rw [show (12 * m + 13 + b + 3) / 12 = m + 1 by omega]
      exact (s6 m b hb hm hy).mono (by omega) hg (hW _ hy)
  · rw [show (12 * k + 15 + 3) / 12 = k + 1 by omega]
    exact (s7 k 0 (by omega) le_rfl hy).mono (by omega) hg (hW _ hy)

theorem near_lo (hk : 1 ≤ k) (hN : 12 * k + 5 ≤ N) (hN' : N ≤ 12 * k + 16) (h0 : 0 ≤ lam)
    (h1 : lam ≤ 1) (hg : 0 ≤ period lam 2 3 4) (y : ℕ) (hy : y < N) :
    Near parLo N lam (period lam 2 3 4) 5 (min ((y + 1) / 12) k) y := by
  have hW : ∀ y < N, 0 ≤ treeWt parLo N lam y := fun y hy =>
    (treeWt_pos parLo_lt (by omega) h0 h1 y hy).le
  have st : ∀ {n m y : ℕ} (z : ℕ), 0 < y → y < N → parLo y = z →
      Near parLo N lam (period lam 2 3 4) n m z →
      Near parLo N lam (period lam 2 3 4) (n + 1) m y := fun z a b c d =>
    d.step parLo_lt (by omega) deg_parLo_le h0 h1 a b c
  have s0 : Near parLo N lam (period lam 2 3 4) 0 0 0 := near_of_eq (wt_zero _)
  have sp : ∀ m b, b ≤ 1 → m + 1 ≤ k →
      Near parLo N lam (period lam 2 3 4) 0 (m + 1) (12 * m + 11 + b) := fun m b hb hm => by
    have h2 := (arm_lo (N := N) hb hk hN).wt_eq (lam := lam) parLo_lt (m + 1) hm
    rw [show 3 * (m + 1) = 3 * m + 3 by ring, armLo_three] at h2
    exact near_of_eq h2
  have s1 : ∀ m b, b ≤ 1 → m ≤ k → 12 * m + 1 + b < N →
      Near parLo N lam (period lam 2 3 4) 1 m (12 * m + 1 + b) := fun m b hb hm hlt => by
    rcases m with _ | m
    · exact st 0 (by omega) hlt (by unfold parLo; split_ifs <;> omega) s0
    · exact st (12 * m + 11 + b) (by omega) hlt (by unfold parLo; split_ifs <;> omega)
        (sp m b hb hm)
  have s2 : ∀ m b, b ≤ 1 → m ≤ k → 12 * m + 3 + b < N →
      Near parLo N lam (period lam 2 3 4) 2 m (12 * m + 3 + b) := fun m b hb hm hlt =>
    st (12 * m + 1 + b) (by omega) hlt (by unfold parLo; split_ifs <;> omega)
      (s1 m b hb hm (by omega))
  have s3 : ∀ m b, b ≤ 1 → m ≤ k → 12 * m + 5 + b < N →
      Near parLo N lam (period lam 2 3 4) 2 m (12 * m + 5 + b) := fun m b hb hm hlt =>
    st (12 * m + 1 + b) (by omega) hlt (by unfold parLo; split_ifs <;> omega)
      (s1 m b hb hm (by omega))
  have s4 : ∀ m b, b ≤ 1 → m ≤ k → 12 * m + 7 + b < N →
      Near parLo N lam (period lam 2 3 4) 3 m (12 * m + 7 + b) := fun m b hb hm hlt =>
    st (12 * m + 5 + b) (by omega) hlt (by unfold parLo; split_ifs <;> omega)
      (s3 m b hb hm (by omega))
  have s5 : ∀ m b, b ≤ 1 → m ≤ k → 12 * m + 9 + b < N →
      Near parLo N lam (period lam 2 3 4) 3 m (12 * m + 9 + b) := fun m b hb hm hlt =>
    st (12 * m + 5 + b) (by omega) hlt (by unfold parLo; split_ifs <;> omega)
      (s3 m b hb hm (by omega))
  have s6 : ∀ m b, b ≤ 1 → m ≤ k → 12 * m + 11 + b < N →
      Near parLo N lam (period lam 2 3 4) 3 (min (m + 1) k) (12 * m + 11 + b) :=
    fun m b hb hm hlt => by
      rcases Nat.lt_or_ge k (m + 1) with h2 | h2
      · rw [min_eq_right h2.le, show k = m by omega]
        exact st (12 * m + 5 + b) (by omega) hlt (by unfold parLo; split_ifs <;> omega)
          (s3 m b hb hm (by omega))
      · rw [min_eq_left h2]
        exact (sp m b hb h2).mono (by omega) hg (hW _ hlt)
  have s7 : ∀ m b, b ≤ 1 → m ≤ k → 12 * m + 13 + b < N →
      Near parLo N lam (period lam 2 3 4) 4 (min (m + 1) k) (12 * m + 13 + b) :=
    fun m b hb hm hlt =>
      st (12 * m + 11 + b) (by omega) hlt (by unfold parLo; split_ifs <;> omega)
        (s6 m b hb hm (by omega))
  have s8 : ∀ m b, b ≤ 1 → m ≤ k → 12 * m + 15 + b < N →
      Near parLo N lam (period lam 2 3 4) 5 (min (m + 1) k) (12 * m + 15 + b) :=
    fun m b hb hm hlt =>
      st (12 * m + 13 + b) (by omega) hlt (by unfold parLo; split_ifs <;> omega)
        (s7 m b hb hm (by omega))
  rcases Nat.eq_zero_or_pos y with rfl | hy0
  · exact s0.mono (by omega) hg (hW _ hy)
  obtain ⟨m, b, hb, hyc⟩ : ∃ m b, b ≤ 1 ∧ (y = 12 * m + 1 + b ∨ y = 12 * m + 3 + b ∨
      y = 12 * m + 5 + b ∨ y = 12 * m + 7 + b ∨ y = 12 * m + 9 + b ∨ y = 12 * m + 11 + b) :=
    ⟨(y - 1) / 12, (y - 1) % 2, by omega, by omega⟩
  have hmk : m ≤ k ∨ (y = 12 * k + 13 + b) ∨ (y = 12 * k + 15 ∧ b = 0) := by omega
  rcases hmk with hm | rfl | ⟨rfl, rfl⟩
  · rcases hyc with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show (12 * m + 1 + b + 1) / 12 = m by omega, min_eq_left hm]
      exact (s1 m b hb hm hy).mono (by omega) hg (hW _ hy)
    · rw [show (12 * m + 3 + b + 1) / 12 = m by omega, min_eq_left hm]
      exact (s2 m b hb hm hy).mono (by omega) hg (hW _ hy)
    · rw [show (12 * m + 5 + b + 1) / 12 = m by omega, min_eq_left hm]
      exact (s3 m b hb hm hy).mono (by omega) hg (hW _ hy)
    · rw [show (12 * m + 7 + b + 1) / 12 = m by omega, min_eq_left hm]
      exact (s4 m b hb hm hy).mono (by omega) hg (hW _ hy)
    · rw [show (12 * m + 9 + b + 1) / 12 = m by omega, min_eq_left hm]
      exact (s5 m b hb hm hy).mono (by omega) hg (hW _ hy)
    · rw [show (12 * m + 11 + b + 1) / 12 = m + 1 by omega]
      exact (s6 m b hb hm hy).mono (by omega) hg (hW _ hy)
  · rw [show (12 * k + 13 + b + 1) / 12 = k + 1 by omega]
    exact (s7 k b hb le_rfl hy).mono (by omega) hg (hW _ hy)
  · rw [show (12 * k + 15 + 1) / 12 = k + 1 by omega]
    exact s8 k 0 (by omega) le_rfl hy

theorem slope_hi (hk : 1 ≤ k) (hN : 12 * k + 5 ≤ N) (hN' : N ≤ 12 * k + 16) (h0 : 0 ≤ lam)
    (h1 : lam ≤ 1) (hg : 0 ≤ period lam 4 3 2) :
    Slope parHi (fun y => min ((y + 3) / 12) k) N k lam (period lam 4 3 2) (4 ^ 5) where
  par_lt := parHi_lt
  mono := fun a b hab => min_le_min_right k (Nat.div_le_div_right (by omega))
  last := min_eq_right (by omega)
  last' := min_eq_right (by unfold parHi; split_ifs <;> omega)
  lower := fun y hy => (near_hi hk hN hN' h0 h1 hg y hy).1
  upper := fun y hy => (near_hi hk hN hN' h0 h1 hg y hy).2

theorem slope_lo (hk : 1 ≤ k) (hN : 12 * k + 5 ≤ N) (hN' : N ≤ 12 * k + 16) (h0 : 0 ≤ lam)
    (h1 : lam ≤ 1) (hg : 0 ≤ period lam 2 3 4) :
    Slope parLo (fun y => min ((y + 1) / 12) k) N k lam (period lam 2 3 4) (4 ^ 5) where
  par_lt := parLo_lt
  mono := fun a b hab => min_le_min_right k (Nat.div_le_div_right (by omega))
  last := min_eq_right (by omega)
  last' := min_eq_right (by unfold parLo; split_ifs <;> omega)
  lower := fun y hy => (near_lo hk hN hN' h0 h1 hg y hy).1
  upper := fun y hy => (near_lo hk hN hN' h0 h1 hg y hy).2

/-- The first vertex of the first tree is a leaf at the root. -/
theorem leaf_hi (hN : 17 ≤ N) (v : Fin N) :
    (parGraph parHi N).Adj ⟨1, by omega⟩ v ↔ v = ⟨0, by omega⟩ := by
  rw [parGraph_adj, Fin.ext_iff]
  dsimp only
  constructor
  · rintro (⟨a, b⟩ | ⟨a, _⟩)
    · unfold parHi at b
      split_ifs at b <;> omega
    · omega
  · intro h
    refine Or.inr ⟨by omega, ?_⟩
    rw [h]
    rfl

/-- The third vertex of the second tree is a leaf next to the first one. -/
theorem leaf_lo (hN : 17 ≤ N) (v : Fin N) :
    (parGraph parLo N).Adj ⟨3, by omega⟩ v ↔ v = ⟨1, by omega⟩ := by
  rw [parGraph_adj, Fin.ext_iff]
  dsimp only
  have h3 : parLo 3 = 1 := rfl
  constructor
  · rintro (⟨a, b⟩ | ⟨a, b⟩)
    · unfold parLo at b
      split_ifs at b <;> omega
    · omega
  · intro h
    exact Or.inr ⟨by omega, by omega⟩

/-! ### Exponentially small against a power of `N` -/

theorem eventually_small (hg0 : 0 < g) (hg1 : g < 1) {A C q : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hq : 0 < q) : ∃ k₀, ∀ k ≥ k₀, ∀ N : ℕ, 1 ≤ N → N ≤ 28 * k →
      2 * (A * g ^ k) * (1 + C * (N : ℝ) ^ 5) ^ 2 * (N : ℝ) ^ 6 ≤ q := by
  have h1 := (tendsto_pow_const_mul_const_pow_of_abs_lt_one 16
    (show |g| < 1 by rwa [abs_of_pos hg0])).const_mul (2 * A * (1 + C) ^ 2 * 28 ^ 16)
  rw [mul_zero] at h1
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (h1.eventually (ge_mem_nhds hq))
  refine ⟨k₀, fun k hk N hN1 hN => (le_trans ?_ (hk₀ k hk))⟩
  have a1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have a2 : (N : ℝ) ≤ 28 * k := by exact_mod_cast hN
  have a3 : 1 + C * (N : ℝ) ^ 5 ≤ (1 + C) * (N : ℝ) ^ 5 := by
    have := one_le_pow₀ a1 (n := 5)
    linarith
  have a4 : 0 < g ^ k := pow_pos hg0 k
  calc 2 * (A * g ^ k) * (1 + C * (N : ℝ) ^ 5) ^ 2 * (N : ℝ) ^ 6 ≤
        2 * (A * g ^ k) * ((1 + C) * (N : ℝ) ^ 5) ^ 2 * (N : ℝ) ^ 6 := by
        have := pow_le_pow_left₀ (by positivity) a3 2
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this (by positivity))
          (by positivity)
    _ = 2 * A * (1 + C) ^ 2 * g ^ k * (N : ℝ) ^ 16 := by ring
    _ ≤ 2 * A * (1 + C) ^ 2 * g ^ k * (28 * k) ^ 16 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) a2 16) (by positivity)
    _ = 2 * A * (1 + C) ^ 2 * 28 ^ 16 * ((k : ℝ) ^ 16 * g ^ k) := by ring

/-! ### The theorem -/

/-- **One more mutant can lower the chance of taking over.**  For every mix `λ` strictly between 0
and 1 other than 1/2, however little fitter the mutants are allowed to be, and for every large enough
`N`, there are a tree on `N` vertices with all degrees at most 4, a set `S` of mutants, a vertex `v`
outside `S` and a fitness `1 < r < 1 + ε` such that the mutants take over with a smaller probability
from `S` and `v` than from `S` alone. -/
theorem one_more_mutant_can_hurt {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (h2 : lam ≠ 1 / 2) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ (G : SimpleGraph (Fin N)) (_ : DecidableRel G.Adj),
      G.IsTree ∧ (∀ v, G.degree v ≤ 4) ∧
        ∃ (S : Finset (Fin N)) (v : Fin N) (r : ℝ), v ∉ S ∧ 1 < r ∧ r < 1 + ε ∧
          fixationProb G lam r (insert v S) < fixationProb G lam r S := by
  have hgr := one_lt_growth h0 h1 h2
  have hδ : 0 < 1 - lam := by linarith
  set g := (growth lam)⁻¹ with hgdef
  have hg0 : 0 < g := inv_pos.2 (by linarith)
  have hg1 : g < 1 := inv_lt_one_of_one_lt₀ hgr
  set e := min (ε / 2) (1 / 4) with hedef
  have he0 : 0 < e := lt_min (by linarith) (by norm_num)
  have he1 : e ≤ 1 / 4 := min_le_right _ _
  have he2 : e < ε := (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨k₀, hk₀⟩ := eventually_small (A := 4 ^ 5) (C := slopeConst g (4 ^ 5))
    (q := e * (lam * (1 - lam) / (12 * (4 ^ 5) ^ 2)) ^ 2) hg0 hg1 (by positivity)
    (slopeConst_nonneg hg0 hg1) (by positivity)
  refine ⟨12 * k₀ + 17, fun N hN => ?_⟩
  set k := (N - 5) / 12 with hkdef
  have hk : 1 ≤ k := by omega
  have hkN : 12 * k + 5 ≤ N := by omega
  have hkN' : N ≤ 12 * k + 16 := by omega
  have hsmall := hk₀ k (by omega) N (by omega) (by omega)
  have key : ∀ (G : SimpleGraph (Fin N)) [DecidableRel G.Adj], G.Connected →
      (∃ (Z : Finset (Fin N)) (v : Fin N) (s : ℝ), v ∉ Z ∧ 0 < s ∧ s ≤ e ∧
        fp G lam (1 + s) (insert v Z) < fp G lam (1 + s) Z) →
      ∃ (S : Finset (Fin N)) (v : Fin N) (r : ℝ), v ∉ S ∧ 1 < r ∧ r < 1 + ε ∧
        fixationProb G lam r (insert v S) < fixationProb G lam r S := by
    intro G _ hc ⟨Z, v, s, a1, a2, a3, a4⟩
    have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 (by omega)
    have hr : 0 < 1 + s := by linarith
    have hd := degree_pos_of_connected hc
    refine ⟨Z, v, 1 + s, a1, by linarith, by linarith, ?_⟩
    rw [fixationProb_eq hd h0.le h1.le hr, fixationProb_eq hd h0.le h1.le hr]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (fp_nonneg h0.le h1.le hr _)).2 a4
  rcases lt_or_gt_of_ne h2 with h | h
  · have hp : period lam 4 3 2 = g := by
      have h3 := period_mul h0.le h1.le
      rw [period_lo h0.le h.le] at h3
      exact eq_inv_of_mul_eq_one_left h3
    have hs := slope_hi (N := N) hk hkN hkN' h0.le h1.le (by rw [hp]; exact hg0.le)
    rw [hp] at hs
    refine ⟨parGraph parHi N, inferInstance, parGraph_isTree parHi_lt (by omega), fun v => ?_,
      key _ (parGraph_connected parHi_lt (by omega)) ?_⟩
    · rw [parGraph_degree parHi_lt]
      exact deg_parHi_le _
    · refine hs.exists_lower (by omega) h0 h1 hg0 hg1 (by norm_num) (by omega)
        (leaf_hi (by omega)) ?_ (by simp) (by dsimp only; omega) he0 he1 hsmall
      rw [parGraph_degree parHi_lt, deg_hi_zero (by omega)]
      norm_num
  · have hp : period lam 2 3 4 = g := by
      have h3 := period_mul h0.le h1.le
      rw [period_hi h.le h1.le] at h3
      exact eq_inv_of_mul_eq_one_right h3
    have hs := slope_lo (N := N) hk hkN hkN' h0.le h1.le (by rw [hp]; exact hg0.le)
    rw [hp] at hs
    refine ⟨parGraph parLo N, inferInstance, parGraph_isTree parLo_lt (by omega), fun v => ?_,
      key _ (parGraph_connected parLo_lt (by omega)) ?_⟩
    · rw [parGraph_degree parLo_lt]
      exact deg_parLo_le _
    · refine hs.exists_lower (by omega) h0 h1 hg0 hg1 (by norm_num) (by omega)
        (leaf_lo (by omega)) ?_ (by simp) (by dsimp only; omega) he0 he1 hsmall
      rw [parGraph_degree parLo_lt, deg_lo_one (x := 1) (by omega) (by omega)]
      norm_num

end Mixed
