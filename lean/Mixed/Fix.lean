import Mixed.Peak

/-!
The fixation probability as a real number, and its first-order expansion in the fitness at `r = 1`.
-/

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Topology

namespace Mixed

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {lam r : ℝ}

/-! ### The probability of taking over by time `t`, and in the end -/

theorem taken_nonneg (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (hr : 0 < r) (t : ℕ) (X : Finset V) :
    0 ≤ taken G lam r t X :=
  op_pow_nonneg h0 h1 hr (fun Y => by split_ifs <;> norm_num) t X

theorem taken_le_one [Nonempty V] (hd : ∀ u, 0 < G.degree u) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (hr : 0 < r) (t : ℕ) (X : Finset V) : taken G lam r t X ≤ 1 := by
  have h := op_pow_mono (G := G) h0 h1 hr (f := fun Y : Finset V => if Y = univ then 1 else 0)
    (g := fun _ => 1) (fun Y => by split_ifs <;> norm_num) t X
  rwa [op_pow_const hd hr] at h

theorem taken_succ (t : ℕ) (X : Finset V) :
    taken G lam r (t + 1) X = op G lam r (taken G lam r t) X := by
  unfold taken
  rw [op_pow_succ]

theorem taken_univ [Nonempty V] (hd : ∀ u, 0 < G.degree u) (hr : 0 < r) (t : ℕ) :
    taken G lam r t univ = 1 := by
  unfold taken
  rw [op_pow_univ hd hr, ite_eq_left rfl]

theorem taken_empty [Nonempty V] (hd : ∀ u, 0 < G.degree u) (hr : 0 < r) (t : ℕ) :
    taken G lam r t ∅ = 0 := by
  unfold taken
  rw [op_pow_empty hd hr, ite_eq_right univ_nonempty.ne_empty.symm]

theorem taken_mono [Nonempty V] (hd : ∀ u, 0 < G.degree u) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (hr : 0 < r) (X : Finset V) : Monotone fun t => taken G lam r t X := by
  refine monotone_nat_of_le_succ fun t => ?_
  have h2 : taken G lam r (t + 1) X = (op G lam r ^ t) (taken G lam r 1) X := by
    unfold taken
    rw [pow_add, pow_one]
    rfl
  rw [h2]
  refine op_pow_mono h0 h1 hr (fun Y => ?_) t X
  split_ifs with h
  · rw [h, taken_univ hd hr]
  · exact taken_nonneg h0 h1 hr 1 Y

/-- The probability that the mutants take over, as a real number. -/
noncomputable def fp (G : SimpleGraph V) [DecidableRel G.Adj] (lam r : ℝ) (X : Finset V) : ℝ :=
  ⨆ t, taken G lam r t X

theorem taken_bdd [Nonempty V] (hd : ∀ u, 0 < G.degree u) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (hr : 0 < r) (X : Finset V) : BddAbove (Set.range fun t => taken G lam r t X) :=
  ⟨1, by rintro _ ⟨t, rfl⟩; exact taken_le_one hd h0 h1 hr t X⟩

theorem tendsto_taken [Nonempty V] (hd : ∀ u, 0 < G.degree u) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (hr : 0 < r) (X : Finset V) :
    Tendsto (fun t => taken G lam r t X) atTop (𝓝 (fp G lam r X)) :=
  tendsto_atTop_ciSup (taken_mono hd h0 h1 hr X) (taken_bdd hd h0 h1 hr X)

theorem fp_nonneg (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (hr : 0 < r) (X : Finset V) : 0 ≤ fp G lam r X :=
  Real.iSup_nonneg fun t => taken_nonneg h0 h1 hr t X

theorem fp_le_one [Nonempty V] (hd : ∀ u, 0 < G.degree u) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (hr : 0 < r) (X : Finset V) : fp G lam r X ≤ 1 :=
  ciSup_le fun t => taken_le_one hd h0 h1 hr t X

theorem fp_univ [Nonempty V] (hd : ∀ u, 0 < G.degree u) (hr : 0 < r) : fp G lam r univ = 1 := by
  unfold fp
  simp_rw [taken_univ hd hr]
  exact ciSup_const

theorem fp_empty [Nonempty V] (hd : ∀ u, 0 < G.degree u) (hr : 0 < r) : fp G lam r ∅ = 0 := by
  unfold fp
  simp_rw [taken_empty hd hr]
  exact ciSup_const

/-- The fixation probability does not change on average in one step. -/
theorem op_fp [Nonempty V] (hd : ∀ u, 0 < G.degree u) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (hr : 0 < r)
    (X : Finset V) : op G lam r (fp G lam r) X = fp G lam r X := by
  have h2 : Tendsto (fun t => taken G lam r (t + 1) X) atTop (𝓝 (op G lam r (fp G lam r) X)) := by
    simp_rw [taken_succ, op_apply]
    exact tendsto_finsetSum _ fun u _ => tendsto_finsetSum _ fun v _ =>
      (tendsto_taken hd h0 h1 hr _).const_mul _
  exact tendsto_nhds_unique h2 ((tendsto_add_atTop_iff_nat 1).2 (tendsto_taken hd h0 h1 hr X))

/-- The real number is the probability defined from the process. -/
theorem fixationProb_eq [Nonempty V] (hd : ∀ u, 0 < G.degree u) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (hr : 0 < r) (X : Finset V) : fixationProb G lam r X = ENNReal.ofReal (fp G lam r X) := by
  classical
  unfold fixationProb
  rw [measure_reach (step_isProbabilityMeasure hd h0 h1 hr)
    (step_absorbing hd h0 h1 hr univ (by simp))]
  have h2 : ∀ t, chain (step G lam r) (Measure.dirac X) {ω | ω t ∈ ({univ} : Set (Finset V))} =
      ENNReal.ofReal (taken G lam r t X) := by
    intro t
    rw [chain_at hd h0 h1 hr]
    unfold taken
    simp only [Set.mem_singleton_iff]
  simp_rw [h2]
  have h3 : Monotone fun t => ENNReal.ofReal (taken G lam r t X) := fun s t hst =>
    ENNReal.ofReal_le_ofReal (taken_mono hd h0 h1 hr X hst)
  exact tendsto_nhds_unique (tendsto_atTop_iSup h3)
    ((ENNReal.continuous_ofReal.tendsto _).comp (tendsto_taken hd h0 h1 hr X))

/-! ### Solving equations for the neutral process -/

/-- The neutral process is absorbed in mean time at most `T`, from every start. -/
def Fast (G : SimpleGraph V) [DecidableRel G.Adj] (lam T : ℝ) : Prop :=
  ∀ (X : Finset V) (n : ℕ), ∑ t ∈ range n, alive G lam 1 t X ≤ T

theorem Fast.nonneg {T : ℝ} (hT : Fast G lam T) : 0 ≤ T := by simpa using hT ∅ 0

theorem Fast.tendsto {T : ℝ} (hT : Fast G lam T) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (X : Finset V) :
    Tendsto (fun t => alive G lam 1 t X) atTop (𝓝 0) :=
  (summable_of_sum_range_le (fun t => alive_nonneg h0 h1 one_pos t X) (hT X)).tendsto_atTop_zero

theorem abs_op_pow_le (h0 : 0 ≤ lam) (h1 : lam ≤ 1) {h : Finset V → ℝ} {q : ℝ} (he : h ∅ = 0)
    (hu : h univ = 0) (hq : ∀ X, |h X| ≤ q) (t : ℕ) (X : Finset V) :
    |(op G lam 1 ^ t) h X| ≤ q * alive G lam 1 t X := by
  have h2 : ∀ Y, h Y ≤ (q • undecided) Y ∧ (-(q • undecided)) Y ≤ h Y := by
    intro Y
    rw [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    unfold undecided
    by_cases h3 : Y = ∅ ∨ Y = univ
    · rw [ite_eq_left h3, mul_zero, neg_zero]
      rcases h3 with rfl | rfl
      · rw [he]
        exact ⟨le_rfl, le_rfl⟩
      · rw [hu]
        exact ⟨le_rfl, le_rfl⟩
    · rw [ite_eq_right h3, mul_one]
      exact ⟨(abs_le.1 (hq Y)).2, (abs_le.1 (hq Y)).1⟩
  have h3 := op_pow_mono (G := G) h0 h1 one_pos (fun Y => (h2 Y).1) t X
  have h4 := op_pow_mono (G := G) h0 h1 one_pos (fun Y => (h2 Y).2) t X
  rw [map_smul, Pi.smul_apply, smul_eq_mul] at h3
  rw [map_neg, map_smul, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at h4
  exact abs_le.2 ⟨h4, h3⟩

/-- **A function that is almost unchanged on average and vanishes at the two ends is small.** -/
theorem Fast.bound [Nonempty V] {T : ℝ} (hT : Fast G lam T) (hd : ∀ u, 0 < G.degree u)
    (h0 : 0 ≤ lam) (h1 : lam ≤ 1) {h : Finset V → ℝ} {q : ℝ} (he : h ∅ = 0) (hu : h univ = 0)
    (hq : ∀ X, |h X - op G lam 1 h X| ≤ q) (X : Finset V) : |h X| ≤ q * T := by
  have hq0 : 0 ≤ q := (abs_nonneg _).trans (hq ∅)
  set M := ∑ Y, |h Y| with hM
  have hM1 : ∀ Y, |h Y| ≤ M := fun Y =>
    single_le_sum (f := fun Y => |h Y|) (fun Z _ => abs_nonneg _) (mem_univ Y)
  have h2 : ∀ n, |h X| ≤ q * T + M * alive G lam 1 n X := by
    intro n
    have h3 : h X = ∑ t ∈ range n, (op G lam 1 ^ t) (h - op G lam 1 h) X + (op G lam 1 ^ n) h X := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [sum_range_succ, map_sub, Pi.sub_apply]
        have h4 : (op G lam 1 ^ n) (op G lam 1 h) X = (op G lam 1 ^ (n + 1)) h X := by
          rw [pow_succ]
          rfl
        rw [h4]
        linarith
    have h4 : ∀ t, |(op G lam 1 ^ t) (h - op G lam 1 h) X| ≤ q * alive G lam 1 t X := fun t =>
      abs_op_pow_le h0 h1
        (show h ∅ - op G lam 1 h ∅ = 0 by rw [op_fixed hd one_pos replace_empty, sub_self])
        (show h univ - op G lam 1 h univ = 0 by rw [op_fixed hd one_pos replace_univ, sub_self])
        hq t X
    calc |h X| ≤ |∑ t ∈ range n, (op G lam 1 ^ t) (h - op G lam 1 h) X| +
          |(op G lam 1 ^ n) h X| := by
          conv_lhs => rw [h3]
          exact abs_add_le _ _
      _ ≤ ∑ t ∈ range n, q * alive G lam 1 t X + M * alive G lam 1 n X :=
          add_le_add ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t _ => h4 t))
            (abs_op_pow_le h0 h1 he hu hM1 n X)
      _ ≤ q * T + M * alive G lam 1 n X := by
          rw [← mul_sum]
          exact add_le_add (mul_le_mul_of_nonneg_left (hT X n) hq0) le_rfl
  have h3 : Tendsto (fun n => q * T + M * alive G lam 1 n X) atTop (𝓝 (q * T + M * 0)) :=
    ((hT.tendsto h0 h1 X).const_mul M).const_add _
  rw [mul_zero, add_zero] at h3
  exact ge_of_tendsto' h3 h2

/-! ### The step depends smoothly on the fitness -/

theorem frac_bounds {n m x s : ℝ} (hn : 0 < n) (hm0 : 0 ≤ m) (hm1 : m ≤ n) (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) (hs : 0 ≤ s) :
    |x - m / n| ≤ 1 ∧ |(1 + s * x) / (n + s * m) - 1 / n| ≤ s / n ∧
      |(1 + s * x) / (n + s * m) - 1 / n - s * ((x - m / n) / n)| ≤ s ^ 2 / n := by
  have h1 : 0 ≤ m / n := by positivity
  have h2 : m / n ≤ 1 := (div_le_one hn).2 hm1
  have h3 : |x - m / n| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  have hsm : 0 ≤ s * m := mul_nonneg hs hm0
  have h4 : 0 < n + s * m := by linarith
  have e1 : (1 + s * x) / (n + s * m) - 1 / n = s * (x - m / n) / (n + s * m) := by
    field_simp
    ring
  have e2 : (1 + s * x) / (n + s * m) - 1 / n - s * ((x - m / n) / n) =
      -(s ^ 2 * (x - m / n) * (m / (n + s * m)) / n) := by
    rw [e1]
    field_simp
    ring
  refine ⟨h3, ?_, ?_⟩
  · rw [e1, abs_div, abs_mul, abs_of_nonneg hs, abs_of_pos h4]
    refine (div_le_div_of_nonneg_left (mul_nonneg hs (abs_nonneg _)) hn (by linarith)).trans ?_
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hs h3) hn.le
  · rw [e2, abs_neg, abs_div, abs_of_pos hn, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg s)]
    have h5 : 0 ≤ m / (n + s * m) := div_nonneg hm0 h4.le
    have h6 : m / (n + s * m) ≤ 1 := (div_le_one h4).2 (by linarith)
    rw [abs_of_nonneg h5]
    refine div_le_div_of_nonneg_right ?_ hn.le
    calc s ^ 2 * |x - m / n| * (m / (n + s * m)) ≤ s ^ 2 * 1 * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left h3 (sq_nonneg s)) h6 h5 (by positivity)
      _ = s ^ 2 := by ring

/-- The derivative at `r = 1` of the probability that `v` takes the type of `u`. -/
noncomputable def dcoef (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ) (X : Finset V)
    (u v : V) : ℝ :=
  if G.Adj u v then
    (lam / G.degree u * (ind X u - (∑ w, ind X w) / Fintype.card V) +
      (1 - lam) / G.degree v * (ind X u - (∑ w ∈ G.neighborFinset v, ind X w) / G.degree v)) /
      Fintype.card V
  else 0

theorem fit_eq (s : ℝ) (X : Finset V) (u : V) : fit (1 + s) X u = 1 + s * ind X u := by
  unfold fit ind
  split_ifs <;> ring

theorem coef_expand [Nonempty V] (h0 : 0 ≤ lam) (h1 : lam ≤ 1) {s : ℝ} (hs : 0 ≤ s)
    (X : Finset V) (u v : V) :
    |dcoef G lam X u v| ≤ rate G lam u v ∧
      |coef G lam (1 + s) X u v - rate G lam u v| ≤ s * rate G lam u v ∧
      |coef G lam (1 + s) X u v - rate G lam u v - s * dcoef G lam X u v| ≤
        s ^ 2 * rate G lam u v := by
  have hN := card_real_pos (V := V)
  by_cases h : G.Adj u v
  · have hu : (0 : ℝ) < G.degree u := by exact_mod_cast (G.degree_pos_iff_exists_adj u).2 ⟨v, h⟩
    have hv : (0 : ℝ) < G.degree v := by
      exact_mod_cast (G.degree_pos_iff_exists_adj v).2 ⟨u, h.symm⟩
    have hS : ∑ w, fit (1 + s) X w = Fintype.card V + s * ∑ w, ind X w := by
      simp_rw [fit_eq, sum_add_distrib, ← mul_sum]
      simp
    have hS2 : ∑ w ∈ G.neighborFinset v, fit (1 + s) X w =
        G.degree v + s * ∑ w ∈ G.neighborFinset v, ind X w := by
      simp_rw [fit_eq, sum_add_distrib, ← mul_sum]
      simp
    have hm0 : 0 ≤ ∑ w, ind X w := sum_nonneg fun w _ => ind_nonneg X w
    have hm1 : ∑ w, ind X w ≤ Fintype.card V := by
      refine (sum_le_sum fun w _ => ind_le_one X w).trans (le_of_eq ?_)
      simp
    have hk0 : 0 ≤ ∑ w ∈ G.neighborFinset v, ind X w := sum_nonneg fun w _ => ind_nonneg X w
    have hk1 : ∑ w ∈ G.neighborFinset v, ind X w ≤ G.degree v := by
      refine (sum_le_sum fun w _ => ind_le_one X w).trans (le_of_eq ?_)
      simp
    obtain ⟨a1, a2, a3⟩ := frac_bounds hN hm0 hm1 (ind_nonneg X u) (ind_le_one X u) hs
    obtain ⟨b1, b2, b3⟩ := frac_bounds hv hk0 hk1 (ind_nonneg X u) (ind_le_one X u) hs
    unfold coef rate dcoef
    rw [ite_eq_left h, ite_eq_left h, ite_eq_left h, fit_eq, hS, hS2]
    generalize ∑ w, ind X w = m at *
    generalize ∑ w ∈ G.neighborFinset v, ind X w = k at *
    generalize ind X u = x at *
    generalize (Fintype.card V : ℝ) = n at *
    generalize (G.degree u : ℝ) = d at *
    generalize (G.degree v : ℝ) = e at *
    have hl : 0 ≤ lam / d := by positivity
    have hl' : 0 ≤ (1 - lam) / n := div_nonneg (by linarith) hN.le
    have hl2 : 0 ≤ (1 - lam) / e := div_nonneg (by linarith) hv.le
    refine ⟨?_, ?_, ?_⟩
    · rw [abs_div, abs_of_pos hN]
      refine div_le_div_of_nonneg_right ?_ hN.le
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hl, abs_of_nonneg hl2]
      exact add_le_add (mul_le_of_le_one_right hl a1) (mul_le_of_le_one_right hl2 b1)
    · have e1 : lam * ((1 + s * x) / (n + s * m) * d⁻¹) +
          (1 - lam) * (n⁻¹ * ((1 + s * x) / (e + s * k))) - (lam / d + (1 - lam) / e) / n =
          lam / d * ((1 + s * x) / (n + s * m) - 1 / n) +
            (1 - lam) / n * ((1 + s * x) / (e + s * k) - 1 / e) := by ring
      rw [e1]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hl, abs_of_nonneg hl']
      calc lam / d * |(1 + s * x) / (n + s * m) - 1 / n| +
            (1 - lam) / n * |(1 + s * x) / (e + s * k) - 1 / e| ≤
            lam / d * (s / n) + (1 - lam) / n * (s / e) :=
            add_le_add (mul_le_mul_of_nonneg_left a2 hl) (mul_le_mul_of_nonneg_left b2 hl')
        _ = s * ((lam / d + (1 - lam) / e) / n) := by ring
    · have e1 : lam * ((1 + s * x) / (n + s * m) * d⁻¹) +
          (1 - lam) * (n⁻¹ * ((1 + s * x) / (e + s * k))) - (lam / d + (1 - lam) / e) / n -
          s * ((lam / d * (x - m / n) + (1 - lam) / e * (x - k / e)) / n) =
          lam / d * ((1 + s * x) / (n + s * m) - 1 / n - s * ((x - m / n) / n)) +
            (1 - lam) / n * ((1 + s * x) / (e + s * k) - 1 / e - s * ((x - k / e) / e)) := by ring
      rw [e1]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hl, abs_of_nonneg hl']
      calc lam / d * |(1 + s * x) / (n + s * m) - 1 / n - s * ((x - m / n) / n)| +
            (1 - lam) / n * |(1 + s * x) / (e + s * k) - 1 / e - s * ((x - k / e) / e)| ≤
            lam / d * (s ^ 2 / n) + (1 - lam) / n * (s ^ 2 / e) :=
            add_le_add (mul_le_mul_of_nonneg_left a3 hl) (mul_le_mul_of_nonneg_left b3 hl')
        _ = s ^ 2 * ((lam / d + (1 - lam) / e) / n) := by ring
  · unfold coef rate dcoef
    simp [h]

/-- The derivative of the step at `r = 1`. -/
noncomputable def dop (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ) (f : Finset V → ℝ)
    (X : Finset V) : ℝ := ∑ u, ∑ v, dcoef G lam X u v * f (replace X u v)

theorem sum_abs_le [Nonempty V] (hd : ∀ u, 0 < G.degree u) {F : V → V → ℝ} {c B : ℝ}
    (hc : 0 ≤ c) (hF : ∀ u v, |F u v| ≤ c * rate G lam u v) {f : V → V → ℝ}
    (hf : ∀ u v, |f u v| ≤ B) : |∑ u, ∑ v, F u v * f u v| ≤ c * B := by
  have hB : 0 ≤ B := by
    obtain ⟨a⟩ := ‹Nonempty V›
    exact (abs_nonneg _).trans (hf a a)
  calc |∑ u, ∑ v, F u v * f u v| ≤ ∑ u, ∑ v, |F u v * f u v| :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u _ => abs_sum_le_sum_abs _ _)
    _ ≤ ∑ u, ∑ v, c * rate G lam u v * B := by
        refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
        rw [abs_mul]
        exact mul_le_mul (hF u v) (hf u v) (abs_nonneg _) ((abs_nonneg _).trans (hF u v))
    _ = c * B := by
        simp_rw [← sum_mul, ← mul_sum]
        rw [sum_rate hd, mul_one]

theorem dop_le [Nonempty V] (hd : ∀ u, 0 < G.degree u) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    {f : Finset V → ℝ} {B : ℝ} (hf : ∀ X, |f X| ≤ B) (X : Finset V) : |dop G lam f X| ≤ B := by
  have h := sum_abs_le (lam := lam) hd zero_le_one (F := dcoef G lam X)
    (fun u v => by rw [one_mul]; exact (coef_expand h0 h1 le_rfl X u v).1)
    (f := fun u v => f (replace X u v)) fun u v => hf _
  rwa [one_mul] at h

theorem op_sub_le [Nonempty V] (hd : ∀ u, 0 < G.degree u) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) {s : ℝ}
    (hs : 0 ≤ s) {f : Finset V → ℝ} {B : ℝ} (hf : ∀ X, |f X| ≤ B) (X : Finset V) :
    |op G lam (1 + s) f X - op G lam 1 f X| ≤ s * B := by
  rw [op_apply, op_neutral, ← sum_sub_distrib]
  simp_rw [← sum_sub_distrib, ← sub_mul]
  exact sum_abs_le hd hs (fun u v => (coef_expand h0 h1 hs X u v).2.1) fun u v => hf _

theorem op_sub_dop_le [Nonempty V] (hd : ∀ u, 0 < G.degree u) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    {s : ℝ} (hs : 0 ≤ s) {f : Finset V → ℝ} {B : ℝ} (hf : ∀ X, |f X| ≤ B) (X : Finset V) :
    |op G lam (1 + s) f X - op G lam 1 f X - s * dop G lam f X| ≤ s ^ 2 * B := by
  rw [op_apply, op_neutral, dop, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
  simp_rw [mul_sum, ← sum_sub_distrib, ← mul_assoc, ← sub_mul]
  exact sum_abs_le hd (sq_nonneg s) (fun u v => (coef_expand h0 h1 hs X u v).2.2) fun u v => hf _

theorem dop_sub (f g : Finset V → ℝ) (X : Finset V) :
    dop G lam (f - g) X = dop G lam f X - dop G lam g X := by
  unfold dop
  simp_rw [Pi.sub_apply, mul_sub, sum_sub_distrib]

theorem sum_dcoef [Nonempty V] (hd : ∀ u, 0 < G.degree u) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (X : Finset V) : ∑ u, ∑ v, dcoef G lam X u v = 0 := by
  have h2 : ∀ s : ℝ, 0 < s → |∑ u, ∑ v, dcoef G lam X u v| ≤ s := by
    intro s hs
    have h3 := op_sub_dop_le (G := G) (f := fun _ => 1) (B := 1) hd h0 h1 hs.le (fun _ => by simp) X
    rw [op_const hd (by linarith), op_const hd one_pos, sub_self, zero_sub, abs_neg, abs_mul,
      abs_of_pos hs, mul_one] at h3
    have h4 : dop G lam (fun _ => 1) X = ∑ u, ∑ v, dcoef G lam X u v := by
      unfold dop
      simp_rw [mul_one]
    rw [h4] at h3
    have h5 : s * |∑ u, ∑ v, dcoef G lam X u v| ≤ s * s := by linarith [sq s]
    exact le_of_mul_le_mul_left h5 hs
  have h3 : |∑ u, ∑ v, dcoef G lam X u v| ≤ 0 :=
    le_of_forall_pos_le_add fun s hs => by simpa using h2 s hs
  exact abs_nonpos_iff.1 h3

end Mixed
