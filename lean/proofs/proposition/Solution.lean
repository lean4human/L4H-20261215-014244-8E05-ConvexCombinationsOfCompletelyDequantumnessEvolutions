import Target

open scoped BigOperators ComplexOrder MatrixOrder Kronecker

private abbrev QMat := Matrix (Fin 2) (Fin 2) ℂ
private abbrev QChannel := QMat →ₗ[ℂ] QMat

private def qReset (σ : QMat) : QChannel := (Matrix.traceLinearMap (Fin 2) ℂ ℂ).smulRight σ

private theorem qReset_apply (σ X : QMat) : qReset σ X = X.trace • σ := rfl

private def qLift (n : ℕ) (C : QChannel) (X : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ) :
    Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ :=
  fun i j => ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin n, ∑ d : Fin n,
    C (Matrix.single a b 1) i.1 j.1 * Matrix.single c d (1 : ℂ) i.2 j.2 * X (a, c) (b, d)

private theorem qLift_apply {n : ℕ} (C : QChannel) (X : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ)
    (i j : Fin 2 × Fin n) : qLift n C X i j =
      ∑ a : Fin 2, ∑ b : Fin 2, C (Matrix.single a b 1) i.1 j.1 * X (a, i.2) (b, j.2) := by
  classical
  simp [qLift, Matrix.single_apply, ite_and, mul_ite, ite_mul]

private theorem qLift_id {n : ℕ} (X : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ) :
    qLift n LinearMap.id X = X := by
  classical
  ext i j
  rw [qLift_apply]
  simp [Matrix.single_apply, ite_and, ite_mul]

private theorem qTrace_basis (a b : Fin 2) :
    Matrix.trace (Matrix.single a b (1 : ℂ)) = if a = b then 1 else 0 := by
  fin_cases a <;> fin_cases b <;> norm_num [Matrix.trace, Matrix.single_apply, Fin.sum_univ_two]

private theorem qLift_reset {n : ℕ} (σ : QMat) (X : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ) :
    qLift n (qReset σ) X =
      σ ⊗ₖ (∑ a : Fin 2, X.submatrix (fun b => (a, b)) (fun b => (a, b))) := by
  classical
  ext i j
  rw [qLift_apply]
  change (∑ a : Fin 2, ∑ b : Fin 2,
    qReset σ (Matrix.single a b 1) i.1 j.1 * X (a, i.2) (b, j.2)) =
    σ i.1 j.1 * (∑ a : Fin 2, X (a, i.2) (a, j.2))
  simp [qReset_apply, Matrix.smul_apply, smul_eq_mul, qTrace_basis, ite_mul]
  ring

private noncomputable def qPlus : QMat :=
  (1 / 2 : ℝ) • Matrix.vecMulVec (fun _ : Fin 2 => (1 : ℂ)) (star (fun _ : Fin 2 => (1 : ℂ)))

private theorem qPlus_pos : qPlus.PosSemidef := by
  exact (Matrix.posSemidef_vecMulVec_self_star (fun _ : Fin 2 => (1 : ℂ))).smul
    (by norm_num : (0 : ℝ) ≤ 1 / 2)

private def qLevel (t : ℝ) : ℝ := min t 1

private noncomputable def qState (t : ℝ) : QMat := ((1 - qLevel t) / 2) • (1 : QMat) + qLevel t • qPlus

private theorem qState_pos (t : ℝ) (ht : 0 ≤ t) : (qState t).PosSemidef := by
  have identity : (1 : QMat).PosSemidef := Matrix.nonneg_iff_posSemidef.mp zero_le_one
  have a : 0 ≤ (1 - qLevel t) / 2 := by
    have upper : qLevel t ≤ 1 := min_le_right _ _
    linarith
  have b : 0 ≤ qLevel t := le_min ht zero_le_one
  exact (identity.smul a).add (qPlus_pos.smul b)

private theorem qState_trace (t : ℝ) : (qState t).trace = 1 := by
  simp [qState, qPlus, Matrix.trace, Matrix.add_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, Complex.real_smul]
  ring

private def qCPTP (C : QChannel) : Prop :=
  (∀ n X, Matrix.PosSemidef X → (qLift n C X).PosSemidef) ∧
  (∀ X : QMat, (C X).trace = X.trace)

private theorem qCPTP_id : qCPTP LinearMap.id := by
  refine ⟨?_, fun _ => rfl⟩
  intro n X h
  rw [qLift_id]
  exact h

private theorem qCPTP_reset (σ : QMat) (positive : σ.PosSemidef) (trace : σ.trace = 1) :
    qCPTP (qReset σ) := by
  constructor
  · intro n X h
    rw [qLift_reset]
    apply positive.kronecker
    exact Matrix.posSemidef_sum _ fun a _ => h.submatrix (fun b => (a, b))
  · intro X
    simp [qReset_apply, Matrix.trace_smul, trace]

private noncomputable def qMeasure (n : ℕ) (weights : Fin n → ℝ) (states : Fin n → QMat) : ℝ :=
  -(∑ i : Fin n, ∑ j : Fin n, (weights i * weights j) *
    (Matrix.trace ((states i * states j - states j * states i) ^ 2)).re)

private def qEnsemble (n : ℕ) (weights : Fin n → ℝ) (states : Fin n → QMat) : Prop :=
  (∀ i, 0 ≤ weights i) ∧ (∑ i, weights i) = 1 ∧
    ∀ i, Matrix.PosSemidef (states i) ∧ (states i).trace = 1

private def qDecreases (E : ℝ → QChannel) : Prop :=
  (∀ t : ℝ, 0 ≤ t → qCPTP (E t)) ∧
  ∀ n weights states, qEnsemble n weights states → ∀ t : ℝ, 0 ≤ t →
    ∃ d : ℝ, HasDerivWithinAt (fun u => qMeasure n weights (fun i => E u (states i)))
      d (Set.Ici (0 : ℝ)) t ∧ d ≤ 0

private noncomputable def qReplacement (t : ℝ) : QChannel := qReset (qState t)

private theorem qDecreases_id : qDecreases (fun _ => LinearMap.id) := by
  refine ⟨fun _ _ => qCPTP_id, ?_⟩
  intro n weights states _ t _
  exact ⟨0, (hasDerivAt_const t (qMeasure n weights states)).hasDerivWithinAt, le_rfl⟩

private theorem qDecreases_reset : qDecreases qReplacement := by
  refine ⟨fun t ht => qCPTP_reset _ (qState_pos t ht) (qState_trace t), ?_⟩
  intro n weights states valid t _
  have statesEq (u : ℝ) (i : Fin n) : qReplacement u (states i) = qState u := by
    rw [qReplacement, qReset_apply, (valid.2.2 i).2, one_smul]
  have zeroQ : (fun u => qMeasure n weights (fun i => qReplacement u (states i))) = fun _ => 0 := by
    funext u
    simp [statesEq, qMeasure]
  rw [zeroQ]
  exact ⟨0, (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt, le_rfl⟩

private def qInput (i : Fin 2) : QMat := Matrix.single i i 1

private theorem qInput_trace (i : Fin 2) : (qInput i).trace = 1 := by
  simp [qInput]

private theorem qInput_pos (i : Fin 2) : (qInput i).PosSemidef := by
  have h : qInput i = Matrix.diagonal (fun j => if j = i then (1 : ℂ) else 0) := by
    ext a b
    by_cases ab : a = b
    · subst b
      simp [qInput, Matrix.single_apply, eq_comm]
    · have no : ¬ (i = a ∧ i = b) := fun h => ab (h.1.symm.trans h.2)
      simp [qInput, Matrix.diagonal_apply_ne _ ab, no]
  rw [h, Matrix.posSemidef_diagonal_iff]
  intro a
  split_ifs <;> simp

private noncomputable def qBlend (t : ℝ) : QChannel :=
  Complex.ofReal (1 / 2 : ℝ) • LinearMap.id + Complex.ofReal (1 - 1 / 2 : ℝ) • qReplacement t

private theorem qBlend_input (t : ℝ) (i : Fin 2) (a b : Fin 2) :
    qBlend t (qInput i) a b =
      (qInput i a b + qState t a b) / 2 := by
  simp [qBlend, qReplacement, qReset_apply, qInput_trace, LinearMap.add_apply,
    LinearMap.smul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private noncomputable def qSkew (t : ℝ) : QMat :=
  !![0, (Complex.ofReal (qLevel t) / 4); -(Complex.ofReal (qLevel t) / 4), 0]

private theorem qBlend_comm (t : ℝ) :
    qBlend t (qInput 0) * qBlend t (qInput 1) - qBlend t (qInput 1) * qBlend t (qInput 0) =
      qSkew t := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, qBlend_input] <;>
    norm_num [qState, qPlus,
      qInput, Matrix.single_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.add_apply,
      Matrix.vecMulVec_apply, Complex.real_smul, qSkew] <;> ring

private theorem qSkew_trace (t : ℝ) : (Matrix.trace ((qSkew t) ^ 2)).re = -(qLevel t ^ 2) / 8 := by
  rw [pow_two]
  simp [Matrix.trace, Fin.sum_univ_two, qSkew, Complex.mul_re, Complex.div_ofNat_re,
    Complex.div_ofNat_im]
  ring

private theorem qBlend_measure (t : ℝ) :
    qMeasure 2 (fun _ => 1 / 2) (fun i => qBlend t (qInput i)) = qLevel t ^ 2 / 16 := by
  have reverse :
      qBlend t (qInput 1) * qBlend t (qInput 0) - qBlend t (qInput 0) * qBlend t (qInput 1) =
        -qSkew t := by rw [← qBlend_comm t, neg_sub]
  simp only [qMeasure, Fin.sum_univ_two, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0),
    Matrix.trace_zero, Complex.zero_re, mul_zero, zero_add, add_zero,
    qBlend_comm, reverse, neg_pow_two, qSkew_trace]
  ring

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro convex
  change ∀ (Λ Φ : ℝ → QChannel) (α : ℝ), 0 ≤ α → α ≤ 1 →
    qDecreases Λ → qDecreases Φ →
      qDecreases (fun t => Complex.ofReal α • Λ t + Complex.ofReal (1 - α) • Φ t) at convex
  have decreases : qDecreases qBlend :=
    convex (fun _ => LinearMap.id) qReplacement (1 / 2) (by norm_num) (by norm_num)
      qDecreases_id qDecreases_reset
  have ensemble : qEnsemble 2 (fun _ => 1 / 2) qInput := by
    refine ⟨fun _ => by norm_num, by norm_num [Fin.sum_univ_two], ?_⟩
    exact fun i => ⟨qInput_pos i, qInput_trace i⟩
  let t : ℝ := 1 / 2
  obtain ⟨d, hd, nonpos⟩ := decreases.2 2 (fun _ => 1 / 2) qInput ensemble t (by norm_num [t])
  have equalNear : (fun u => qMeasure 2 (fun _ => 1 / 2) (fun i => qBlend u (qInput i)))
      =ᶠ[nhds t] (fun u => u ^ 2 / 16) := by
    filter_upwards [gt_mem_nhds (by norm_num [t] : t < 1)] with u hu
    rw [qBlend_measure, qLevel, min_eq_left hu.le]
  have derivative : HasDerivAt (fun u : ℝ => u ^ 2 / 16) (1 / 16) t := by
    convert (((hasDerivAt_id t).pow 2).div_const 16) using 1 <;> norm_num [t]
  have actual := (derivative.congr_of_eventuallyEq equalNear).hasDerivWithinAt
    (s := Set.Ici (0 : ℝ))
  have unique := uniqueDiffOn_Ici (0 : ℝ) t (by norm_num [t] : t ∈ Set.Ici (0 : ℝ))
  have equals : d = 1 / 16 := (hd.derivWithin unique).symm.trans (actual.derivWithin unique)
  linarith
