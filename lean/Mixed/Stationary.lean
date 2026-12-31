import Mixed.Upper

/-!
Stationary weights exist for every mix, and none of them is much smaller than another.  This gives an
exponential upper bound for the absorption time.
-/

open Finset
open scoped ENNReal

namespace Mixed

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {lam : ℝ}

/-! ### Existence -/

/-- In equals out at every vertex. -/
def FlowBalance (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ) (w : V → ℝ) : Prop :=
  ∀ y, ∑ x, w x * rate G lam y x = w y * ∑ u, rate G lam u y

theorem FlowBalance.stationary {w : V → ℝ} (h : FlowBalance G lam w) : Stationary G lam w := by
  intro f
  have h1 : ∑ x, ∑ u, w x * rate G lam u x * f u = ∑ x, w x * (∑ u, rate G lam u x) * f x := by
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [← h y, sum_mul]
  have h2 : ∀ x, w x * line G lam f x = w x * f x +
      (∑ u, w x * rate G lam u x * f u - w x * (∑ u, rate G lam u x) * f x) := by
    intro x
    rw [line_apply, mul_add, mul_sum]
    congr 1
    rw [mul_sum, sum_mul, ← sum_sub_distrib]
    exact sum_congr rfl fun u _ => by ring
  simp_rw [h2, sum_add_distrib, sum_sub_distrib]
  rw [h1]
  ring

theorem exists_flowBalance_ne [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ) :
    ∃ w : V → ℝ, w ≠ 0 ∧ FlowBalance G lam w := by
  let M : Matrix V V ℝ := Matrix.of fun y x =>
    rate G lam y x - if x = y then ∑ u, rate G lam u y else 0
  have h1 : M.det = 0 := by
    rw [← Matrix.exists_vecMul_eq_zero_iff]
    refine ⟨fun _ => 1, fun h => one_ne_zero (congrFun h (Classical.arbitrary V)), ?_⟩
    funext x
    simp only [Matrix.vecMul, dotProduct, one_mul, M, Matrix.of_apply, sum_sub_distrib,
      Pi.zero_apply, sum_ite_eq, mem_univ, ite_true, sub_self]
  obtain ⟨w, hw, h2⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h1
  refine ⟨w, hw, fun y => ?_⟩
  have h3 := congrFun h2 y
  simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, sub_mul, sum_sub_distrib, ite_mul,
    zero_mul, sum_ite_eq', mem_univ, ite_true, Pi.zero_apply] at h3
  have h4 : ∑ x, w x * rate G lam y x = ∑ x, rate G lam y x * w x :=
    sum_congr rfl fun x _ => mul_comm _ _
  rw [h4]
  linarith

theorem rate_pos [Nonempty V] (h0 : 0 ≤ lam) (h1 : lam ≤ 1) {u v : V} (h : G.Adj u v) :
    0 < rate G lam u v := by
  have hu : (0 : ℝ) < G.degree u := by
    exact_mod_cast (G.degree_pos_iff_exists_adj u).2 ⟨v, h⟩
  have hv : (0 : ℝ) < G.degree v := by
    exact_mod_cast (G.degree_pos_iff_exists_adj v).2 ⟨u, h.symm⟩
  have hN := card_real_pos (V := V)
  unfold rate
  rw [ite_eq_left h]
  refine div_pos ?_ hN
  rcases h0.eq_or_lt with h2 | h2
  · rw [← h2]
    simpa using hv
  · have : 0 ≤ (1 - lam) / G.degree v := div_nonneg (by linarith) hv.le
    have : 0 < lam / G.degree u := div_pos h2 hu
    linarith

/-- **Positive stationary weights of total weight one exist.** -/
theorem exists_stationary [Nonempty V] (hc : G.Connected) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    ∃ w : V → ℝ, (∀ v, 0 < w v) ∧ ∑ v, w v = 1 ∧ FlowBalance G lam w := by
  obtain ⟨z, hz, hbz⟩ := exists_flowBalance_ne G lam
  have hr : ∀ u v, 0 ≤ rate G lam u v := rate_nonneg h0 h1
  -- the absolute values are balanced as well
  have h2 : ∀ y ∈ (univ : Finset V), |z y| * ∑ u, rate G lam u y ≤ ∑ x, |z x| * rate G lam y x := by
    intro y _
    have h3 : 0 ≤ ∑ u, rate G lam u y := sum_nonneg fun u _ => hr u y
    calc |z y| * ∑ u, rate G lam u y = |z y * ∑ u, rate G lam u y| := by
          rw [abs_mul, abs_of_nonneg h3]
      _ = |∑ x, z x * rate G lam y x| := by rw [hbz y]
      _ ≤ ∑ x, |z x * rate G lam y x| := abs_sum_le_sum_abs _ _
      _ = ∑ x, |z x| * rate G lam y x :=
          sum_congr rfl fun x _ => by rw [abs_mul, abs_of_nonneg (hr y x)]
  have h3 : ∑ y, |z y| * ∑ u, rate G lam u y = ∑ y, ∑ x, |z x| * rate G lam y x := by
    rw [sum_comm]
    exact sum_congr rfl fun x _ => mul_sum _ _ _
  have hba : FlowBalance G lam fun v => |z v| := fun y =>
    ((sum_eq_sum_iff_of_le h2).1 h3 y (mem_univ y)).symm
  -- a zero would spread to the whole graph
  have hpos : ∀ v, 0 < |z v| := by
    by_contra h
    push Not at h
    obtain ⟨v, hv⟩ := h
    have hv0 : z v = 0 := abs_nonpos_iff.1 hv
    have h4 : ∀ u, z u = 0 := by
      intro u
      obtain ⟨p⟩ := hc.preconnected v u
      induction p with
      | nil => exact hv0
      | @cons a b c hab p ih =>
        refine ih ?_ ?_
        · rw [abs_nonpos_iff]
          have h5 := hba a
          dsimp only at h5
          rw [hv0, abs_zero, zero_mul] at h5
          have h6 := (sum_eq_zero_iff_of_nonneg fun x _ =>
            mul_nonneg (abs_nonneg _) (hr a x)).1 h5 b (mem_univ b)
          rcases mul_eq_zero.1 h6 with h7 | h7
          · exact abs_eq_zero.1 h7
          · exact absurd h7 (rate_pos h0 h1 hab).ne'
        · have h5 := hba a
          dsimp only at h5
          rw [hv0, abs_zero, zero_mul] at h5
          have h6 := (sum_eq_zero_iff_of_nonneg fun x _ =>
            mul_nonneg (abs_nonneg _) (hr a x)).1 h5 b (mem_univ b)
          rcases mul_eq_zero.1 h6 with h7 | h7
          · exact abs_eq_zero.1 h7
          · exact absurd h7 (rate_pos h0 h1 hab).ne'
    exact hz (funext h4)
  have hS : 0 < ∑ v, |z v| := sum_pos (fun v _ => hpos v) univ_nonempty
  refine ⟨fun v => |z v| / ∑ v, |z v|, fun v => div_pos (hpos v) hS, ?_, fun y => ?_⟩
  · rw [← sum_div, div_self hS.ne']
  · have h5 := hba y
    dsimp only at h5 ⊢
    rw [div_mul_eq_mul_div, ← h5, sum_div]
    exact sum_congr rfl fun x _ => by rw [div_mul_eq_mul_div]

/-! ### Neighbours have comparable weights -/

theorem weight_le_neighbour [Nonempty V] {w : V → ℝ} (hw : ∀ v, 0 < w v)
    (hb : FlowBalance G lam w) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) {x y : V} (h : G.Adj x y) :
    w x ≤ w y * ((G.degree x : ℝ) * (G.degree y : ℝ) ^ 2) := by
  have hx : (1 : ℝ) ≤ G.degree x := by
    exact_mod_cast (G.degree_pos_iff_exists_adj x).2 ⟨y, h⟩
  have hy : (1 : ℝ) ≤ G.degree y := by
    exact_mod_cast (G.degree_pos_iff_exists_adj y).2 ⟨x, h.symm⟩
  have hN := card_real_pos (V := V)
  have h2 : w x * rate G lam y x ≤ w y * ∑ u, rate G lam u y := by
    rw [← hb y]
    exact single_le_sum (f := fun x => w x * rate G lam y x)
      (fun z _ => mul_nonneg (hw z).le (rate_nonneg h0 h1 y z)) (mem_univ x)
  have h3 : ∑ u, rate G lam u y ≤ (lam * G.degree y + (1 - lam)) / Fintype.card V := by
    have h4 : ∀ u, rate G lam u y ≤
        if G.Adj y u then (lam + (1 - lam) / G.degree y) / Fintype.card V else 0 := by
      intro u
      unfold rate
      by_cases h5 : G.Adj u y
      · rw [ite_eq_left h5, ite_eq_left h5.symm]
        have h6 : (1 : ℝ) ≤ G.degree u := by
          exact_mod_cast (G.degree_pos_iff_exists_adj u).2 ⟨y, h5⟩
        have h7 : lam / G.degree u ≤ lam := div_le_self h0 h6
        exact div_le_div_of_nonneg_right (by linarith) hN.le
      · rw [ite_eq_right h5, ite_eq_right fun h6 => h5 h6.symm]
    refine (sum_le_sum fun u _ => h4 u).trans (le_of_eq ?_)
    rw [← sum_filter, ← SimpleGraph.neighborFinset_eq_filter, sum_const,
      SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
    have : (G.degree y : ℝ) ≠ 0 := by linarith
    field_simp
  have h4 : rate G lam y x = (lam / G.degree y + (1 - lam) / G.degree x) / Fintype.card V := by
    unfold rate
    exact ite_eq_left h.symm
  have h5 : w x * (lam / G.degree y + (1 - lam) / G.degree x) ≤
      w y * (lam * G.degree y + (1 - lam)) := by
    have h6 := h2.trans (mul_le_mul_of_nonneg_left h3 (hw y).le)
    rw [h4, mul_div_assoc', mul_div_assoc', div_le_div_iff_of_pos_right hN] at h6
    exact h6
  have hwx := hw x
  have hwy := hw y
  generalize (G.degree x : ℝ) = a at *
  generalize (G.degree y : ℝ) = b at *
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have h7 : 0 ≤ 1 - lam := by linarith
  have h8 : 0 < lam * b + (1 - lam) := by nlinarith
  -- multiply by `a b²`
  have h9 : lam * b + (1 - lam) ≤ (lam / b + (1 - lam) / a) * (a * b ^ 2) := by
    have e : (lam / b + (1 - lam) / a) * (a * b ^ 2) = lam * (a * b) + (1 - lam) * b ^ 2 := by
      field_simp
    rw [e]
    have h10 : b ≤ a * b := by nlinarith
    have h11 : 1 ≤ b ^ 2 := by nlinarith
    exact add_le_add (mul_le_mul_of_nonneg_left h10 h0) (le_mul_of_one_le_right h7 h11)
  have h10 : w x * (lam * b + (1 - lam)) ≤ w y * (a * b ^ 2) * (lam * b + (1 - lam)) := by
    calc w x * (lam * b + (1 - lam)) ≤ w x * ((lam / b + (1 - lam) / a) * (a * b ^ 2)) :=
          mul_le_mul_of_nonneg_left h9 hwx.le
      _ = w x * (lam / b + (1 - lam) / a) * (a * b ^ 2) := by ring
      _ ≤ w y * (lam * b + (1 - lam)) * (a * b ^ 2) :=
          mul_le_mul_of_nonneg_right h5 (by positivity)
      _ = _ := by ring
  exact le_of_mul_le_mul_right h10 h8

/-! ### Shortest paths meet every neighbourhood at most three times -/

theorem exists_geodesic (hc : G.Connected) (x : V) (m : ℕ) (y : V) (hy : G.dist x y = m) :
    ∃ p : ℕ → V, p 0 = x ∧ p m = y ∧ (∀ i < m, G.Adj (p i) (p (i + 1))) ∧
      ∀ i ≤ m, G.dist x (p i) = i := by
  induction m generalizing y with
  | zero =>
    have h : x = y := hc.dist_eq_zero_iff.1 hy
    exact ⟨fun _ => x, rfl, h, fun i hi => absurd hi (Nat.not_lt_zero i), fun i hi => by
      rw [Nat.le_zero.1 hi, SimpleGraph.dist_self]⟩
  | succ m ih =>
    obtain ⟨z, hz, hzy⟩ : ∃ z, G.dist x z = m ∧ G.Adj z y := by
      obtain ⟨q, hq⟩ := hc.exists_walk_length_eq_dist y x
      rw [SimpleGraph.dist_comm, hy] at hq
      cases q with
      | nil => simp at hq
      | @cons _ z _ hyz q =>
        rw [SimpleGraph.Walk.length_cons] at hq
        refine ⟨z, le_antisymm ?_ ?_, hyz.symm⟩
        · rw [SimpleGraph.dist_comm]
          exact (SimpleGraph.dist_le q).trans (by omega)
        · have h1 := hc.dist_triangle (u := x) (v := z) (w := y)
          have h2 : G.dist z y = 1 := SimpleGraph.dist_eq_one_iff_adj.2 hyz.symm
          omega
    obtain ⟨p, h1, h2, h3, h4⟩ := ih z hz
    refine ⟨fun i => if i ≤ m then p i else y, ?_, ?_, fun i hi => ?_, fun i hi => ?_⟩
    · dsimp only
      rw [ite_eq_left (Nat.zero_le m), h1]
    · dsimp only
      rw [ite_eq_right (by omega)]
    · dsimp only
      rcases Nat.lt_or_ge i m with h5 | h5
      · rw [ite_eq_left h5.le, ite_eq_left (by omega)]
        exact h3 i h5
      · have h6 : i = m := by omega
        rw [h6, ite_eq_left le_rfl, ite_eq_right (by omega), h2]
        exact hzy
    · dsimp only
      rcases Nat.lt_or_ge i (m + 1) with h5 | h5
      · rw [ite_eq_left (by omega)]
        exact h4 i (by omega)
      · have h6 : i = m + 1 := by omega
        rw [h6, ite_eq_right (by omega), hy]

theorem sum_degree_geodesic (hc : G.Connected) (x : V) (m : ℕ) (p : ℕ → V)
    (hp : ∀ i ≤ m, G.dist x (p i) = i) :
    ∑ i ∈ range (m + 1), G.degree (p i) ≤ 3 * Fintype.card V := by
  have h1 : ∀ z : V, #{i ∈ range (m + 1) | G.Adj (p i) z} ≤ 3 := by
    intro z
    have h2 : ({i ∈ range (m + 1) | G.Adj (p i) z} : Finset ℕ) ⊆
        Icc (G.dist x z - 1) (G.dist x z + 1) := by
      intro i hi
      rw [mem_filter, mem_range] at hi
      have h3 := hp i (by omega)
      have h4 := hc.dist_triangle (u := x) (v := p i) (w := z)
      have h5 := hc.dist_triangle (u := x) (v := z) (w := p i)
      have h6 : G.dist (p i) z = 1 := SimpleGraph.dist_eq_one_iff_adj.2 hi.2
      have h7 : G.dist z (p i) = 1 := SimpleGraph.dist_eq_one_iff_adj.2 hi.2.symm
      rw [mem_Icc]
      omega
    refine (card_le_card h2).trans ?_
    rw [Nat.card_Icc]
    omega
  calc ∑ i ∈ range (m + 1), G.degree (p i)
      = ∑ i ∈ range (m + 1), ∑ z : V, if G.Adj (p i) z then 1 else 0 := by
        refine sum_congr rfl fun i _ => ?_
        rw [← card_filter, ← SimpleGraph.neighborFinset_eq_filter,
          SimpleGraph.card_neighborFinset_eq_degree]
    _ = ∑ z : V, #{i ∈ range (m + 1) | G.Adj (p i) z} := by
        rw [sum_comm]
        exact sum_congr rfl fun z _ => by rw [card_filter]
    _ ≤ ∑ _z : V, 3 := sum_le_sum fun z _ => h1 z
    _ = 3 * Fintype.card V := by rw [sum_const, card_univ, smul_eq_mul, mul_comm]

/-! ### All weights are comparable -/

theorem le_exp_div_e (d : ℝ) : d ≤ Real.exp (d * Real.exp (-1)) := by
  have h := Real.add_one_le_exp (d * Real.exp (-1) - 1)
  rw [sub_add_cancel, Real.exp_sub] at h
  have h1 : 0 < Real.exp (-1) := Real.exp_pos _
  have h2 : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
  rw [le_div_iff₀ (Real.exp_pos 1)] at h
  calc d = d * Real.exp (-1) * Real.exp 1 := by
        rw [mul_assoc, mul_comm (Real.exp (-1)), h2, mul_one]
    _ ≤ _ := h

/-- **The weights of any two vertices differ by at most a factor `e^{9N/e}`.** -/
theorem weight_le [Nonempty V] (hc : G.Connected) {w : V → ℝ} (hw : ∀ v, 0 < w v)
    (hb : FlowBalance G lam w) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (x y : V) :
    w x ≤ w y * Real.exp (9 * Fintype.card V * Real.exp (-1)) := by
  obtain ⟨p, hp0, hpm, hadj, hdist⟩ := exists_geodesic hc x (G.dist x y) y rfl
  generalize G.dist x y = m at *
  have hdeg : ∀ i ≤ m, 1 ≤ m → (1 : ℝ) ≤ G.degree (p i) := by
    intro i hi hm
    have : 0 < G.degree (p i) := by
      rw [G.degree_pos_iff_exists_adj]
      rcases Nat.lt_or_ge i m with h | h
      · exact ⟨_, hadj i h⟩
      · have h2 : i = (m - 1) + 1 := by omega
        rw [h2]
        exact ⟨_, (hadj (m - 1) (by omega)).symm⟩
    exact_mod_cast this
  have key : ∀ i ≤ m, w x ≤ w (p i) * (∏ j ∈ range i, (G.degree (p j) : ℝ) ^ 3) *
      (if i = 0 then 1 else (G.degree (p i) : ℝ) ^ 2) := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [range_zero, prod_empty, ite_eq_left rfl, mul_one, mul_one, hp0]
    | succ i ih =>
      intro hi
      have h2 := ih (by omega)
      have h3 := weight_le_neighbour hw hb h0 h1 (hadj i (by omega))
      have h4 := hdeg i (by omega) (by omega)
      have h5 : 0 ≤ ∏ j ∈ range i, (G.degree (p j) : ℝ) ^ 3 :=
        prod_nonneg fun j _ => by positivity
      have h6 : (if i = 0 then (1 : ℝ) else (G.degree (p i) : ℝ) ^ 2) ≤ (G.degree (p i) : ℝ) ^ 2 := by
        split_ifs
        · nlinarith
        · exact le_rfl
      rw [ite_eq_right (Nat.succ_ne_zero i), prod_range_succ]
      calc w x ≤ w (p i) * (∏ j ∈ range i, (G.degree (p j) : ℝ) ^ 3) *
            (if i = 0 then 1 else (G.degree (p i) : ℝ) ^ 2) := h2
        _ ≤ w (p i) * (∏ j ∈ range i, (G.degree (p j) : ℝ) ^ 3) * (G.degree (p i) : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left h6 (mul_nonneg (hw _).le h5)
        _ ≤ w (p (i + 1)) * ((G.degree (p i) : ℝ) * (G.degree (p (i + 1)) : ℝ) ^ 2) *
            (∏ j ∈ range i, (G.degree (p j) : ℝ) ^ 3) * (G.degree (p i) : ℝ) ^ 2 := by
            gcongr
        _ = _ := by ring
  have h2 := key m le_rfl
  rw [hpm] at h2
  refine h2.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (hw y).le
  have h3 : (∏ j ∈ range m, (G.degree (p j) : ℝ) ^ 3) *
      (if m = 0 then 1 else (G.degree y : ℝ) ^ 2) ≤
      ∏ j ∈ range (m + 1), Real.exp (3 * (G.degree (p j) * Real.exp (-1))) := by
    rw [prod_range_succ]
    have h4 : ∀ j, (G.degree (p j) : ℝ) ^ 3 ≤ Real.exp (3 * (G.degree (p j) * Real.exp (-1))) := by
      intro j
      have h5 := le_exp_div_e (G.degree (p j) : ℝ)
      have h6 := pow_le_pow_left₀ (Nat.cast_nonneg _) h5 3
      rwa [← Real.exp_natCast_mul] at h6
    refine mul_le_mul (prod_le_prod₀ (fun j _ => by positivity) fun j _ => h4 j) ?_ ?_
      (prod_nonneg fun j _ => (Real.exp_pos _).le)
    · split_ifs with h5
      · exact Real.one_le_exp (by positivity)
      · refine le_trans ?_ (h4 m)
        have h6 := hdeg m le_rfl (by omega)
        rw [hpm] at h6 ⊢
        exact pow_le_pow_right₀ h6 (by norm_num)
    · split_ifs <;> positivity
  refine h3.trans ?_
  rw [← Real.exp_sum, ← mul_sum, ← sum_mul]
  refine Real.exp_le_exp.2 ?_
  have h4 : (∑ i ∈ range (m + 1), (G.degree (p i) : ℝ)) ≤ 3 * Fintype.card V := by
    exact_mod_cast sum_degree_geodesic hc x m p hdist
  have h5 := mul_le_mul_of_nonneg_right h4 (Real.exp_pos (-1)).le
  linarith

/-- **For every mix the absorption time is at most `(N⁴/8) e^{18N/e}`.** -/
theorem absorptionTime_le_exp [Nontrivial V] (hc : G.Connected) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (X : Finset V) :
    absorptionTime G lam 1 X ≤ ENNReal.ofReal ((Fintype.card V : ℝ) ^ 4 / 8 *
      Real.exp (18 * Fintype.card V * Real.exp (-1))) := by
  obtain ⟨w, hw, hsum, hb⟩ := exists_stationary hc h0 h1
  have hN := card_real_pos (V := V)
  set E := Real.exp (9 * Fintype.card V * Real.exp (-1)) with hE
  have hEpos : 0 < E := Real.exp_pos _
  have hp : ∀ v, 1 / (Fintype.card V * E) ≤ w v := by
    intro v
    have h2 : (1 : ℝ) ≤ Fintype.card V * (w v * E) := by
      rw [← hsum]
      refine (sum_le_sum fun x _ => weight_le hc hw hb h0 h1 x v).trans (le_of_eq ?_)
      rw [sum_const, card_univ, nsmul_eq_mul]
    rw [div_le_iff₀ (by positivity)]
    linarith
  refine (absorptionTime_le_of_stationary hc h0 h1 hb.stationary hsum
    (p := 1 / (Fintype.card V * E)) (by positivity) hp X).trans (ENNReal.ofReal_le_ofReal ?_)
  have h2 : Real.exp (18 * Fintype.card V * Real.exp (-1)) = E ^ 2 := by
    rw [hE, ← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  rw [h2]
  generalize (Fintype.card V : ℝ) = N at *
  have e : N * (N - 1) / (8 * (1 / (N * E)) ^ 2) = N ^ 3 * (N - 1) / 8 * E ^ 2 := by
    field_simp
  rw [e]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have : 0 < N ^ 3 := by positivity
  nlinarith

end Mixed
