module

public import DividingEdgeCounterexample

@[expose] public section

/-!
# Definition Tests, Concrete Instantiations, and Hypothesis Witnesses (`DividingEdgeCounterexample`)

Named `theorem`-only sanity suite covering:
1. Affirmative and negative tests for every trusted project-local definition in `Challenge.lean`
   (`DividingEdgeCounterexample/Defs.lean`).
2. Concrete instantiations `inst_C1`–`inst_C5` of all five compared theorems (`C1`–`C5`).
3. Canonical hypothesis-satisfiability witnesses `hyp_*` for the outer-binder-carrying compared
   theorems (`C1`, `C2`, `C4`; `C3` and `C5` carry no outer binders).
-/

namespace DividingEdgeCounterexample.Sanity

open DividingEdgeCounterexample

/-! ### 1. Affirmative and Negative Tests for Trusted Definitions -/

theorem test_isLooplessGraph_pos :
    IsLooplessGraph ({((0 : Fin 2), (1 : Fin 2))} : Finset (Fin 2 × Fin 2)) := by
  intro v; fin_cases v <;> decide

theorem test_isLooplessGraph_neg :
    ¬ IsLooplessGraph ({((0 : Fin 2), (0 : Fin 2))} : Finset (Fin 2 × Fin 2)) := by
  intro h; exact h (0, 0) (by decide) rfl

theorem test_isStronglyConnected_pos :
    IsStronglyConnected ({((0 : Fin 2), (1 : Fin 2)), ((1 : Fin 2), (0 : Fin 2))} :
      Finset (Fin 2 × Fin 2)) := by
  intro u v
  fin_cases u <;> fin_cases v
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single (by decide)
  · exact Relation.ReflTransGen.single (by decide)
  · exact Relation.ReflTransGen.refl

theorem test_isStronglyConnected_neg :
    ¬ IsStronglyConnected ({((0 : Fin 2), (1 : Fin 2))} : Finset (Fin 2 × Fin 2)) := by
  intro h
  have h10 := h 1 0
  have hreach : ∀ v : Fin 2, Relation.ReflTransGen
      (fun a b : Fin 2 => (a, b) ∈ ({((0 : Fin 2), (1 : Fin 2))} : Finset (Fin 2 × Fin 2))) 1 v →
      v = 1 := by
    intro v hv
    induction hv with
    | refl => rfl
    | tail _ hstep ih =>
      subst ih
      simp at hstep
  have := hreach 0 h10
  exact (by decide : (0 : Fin 2) ≠ 1) this

theorem test_compartmentMatrix_pos :
    compartmentMatrix (n := 2) (R := ℤ) (fun i j => if i = 0 ∧ j = 1 then 3 else 0)
      (fun j => if j = 1 then 5 else 0) 0 0 = -3 := by
  decide

theorem test_compartmentMatrix_neg :
    compartmentMatrix (n := 2) (R := ℤ) (fun i j => if i = 0 ∧ j = 1 then 3 else 0)
      (fun j => if j = 1 then 5 else 0) 0 1 ≠ 3 := by
  decide

theorem test_charPolyMatrix_pos :
    (charPolyMatrix (0 : Matrix (Fin 2) (Fin 2) ℚ)) 0 0 = Polynomial.X := by
  simp [charPolyMatrix]

theorem test_charPolyMatrix_neg :
    (charPolyMatrix (0 : Matrix (Fin 2) (Fin 2) ℚ)) 0 1 ≠ Polynomial.X := by
  simp [charPolyMatrix, Polynomial.X_ne_zero.symm]

theorem test_denomPoly_pos :
    (denomPoly (0 : Matrix (Fin 2) (Fin 2) ℚ)).coeff 2 = 1 := by
  simp [denomPoly, charPolyMatrix]

theorem test_denomPoly_neg :
    (denomPoly (0 : Matrix (Fin 2) (Fin 2) ℚ)).coeff 0 ≠ 1 := by
  simp [denomPoly, charPolyMatrix]

theorem test_numerPoly_pos :
    (numerPoly (0 : Matrix (Fin 2) (Fin 2) ℚ) 0 0).coeff 1 = 1 := by
  simp [numerPoly, charPolyMatrix]

theorem test_numerPoly_neg :
    (numerPoly (0 : Matrix (Fin 2) (Fin 2) ℚ) 0 1).coeff 1 ≠ 1 := by
  simp [numerPoly, charPolyMatrix]

theorem test_attachment_pos :
    (Attachment.mk 0 1 false).src1 = 0 ∧ (Attachment.mk 0 1 false).src2 = 1 := by
  decide

theorem test_attachment_neg :
    Attachment.mk 0 1 false ≠ Attachment.mk 0 1 true := by
  decide

theorem test_isValidAttachment_pos :
    IsValidAttachment ⟨0, 1, false⟩ := by
  refine ⟨by decide, by decide, by decide⟩

theorem test_isValidAttachment_neg_forb_BO :
    ¬ IsValidAttachment ⟨1, 2, false⟩ := by
  intro h; exact h.2.1 rfl

theorem test_isValidAttachment_neg_forb_ST :
    ¬ IsValidAttachment ⟨3, 5, true⟩ := by
  intro h; exact h.2.2 rfl

theorem test_retVertex_pos :
    retVertex false = 0 ∧ retVertex true = 4 := by
  decide

theorem test_retVertex_neg :
    retVertex false ≠ 4 := by
  decide

theorem test_retVertex_neg_true :
    retVertex true ≠ 0 := by
  decide

theorem test_baseSurvivingEdge_pos :
    baseSurvivingEdge 0 = (0, 1) ∧ baseSurvivingEdge 11 = (0, 3) := by
  decide

theorem test_baseSurvivingEdge_neg :
    ∀ e : Fin 12, baseSurvivingEdge e ≠ (0, 5) := by
  intro e; fin_cases e <;> decide

theorem test_liftBase_pos :
    (liftBase 2 4).val = 4 := by
  decide

theorem test_liftBase_neg :
    liftBase 2 4 ≠ extraVertex 2 0 := by
  decide

theorem test_extraVertex_pos :
    (extraVertex 2 1).val = 7 := by
  decide

theorem test_extraVertex_neg :
    extraVertex 2 0 ≠ extraVertex 2 1 := by
  decide

theorem test_deletedEdges_pos :
    (liftBase 0 0, liftBase 0 1) ∈ deletedEdges Fin.elim0 := by
  decide

theorem test_deletedEdges_neg :
    (liftBase 0 0, liftBase 0 5) ∉ deletedEdges Fin.elim0 := by
  decide

theorem test_parentEdges_pos :
    (liftBase 0 0, liftBase 0 5) ∈ parentEdges Fin.elim0 := by
  decide

theorem test_parentEdges_neg :
    (liftBase 0 0, liftBase 0 2) ∉ parentEdges Fin.elim0 := by
  decide

theorem test_parentParam_card_pos :
    Fintype.card (ParentParam 0) = 14 := by
  decide

theorem test_parentParam_card_neg :
    Fintype.card (ParentParam 1) ≠ 14 := by
  decide

theorem test_deletedParam_card_pos :
    Fintype.card (DeletedParam 0) = 13 := by
  decide

theorem test_deletedParam_card_neg :
    Fintype.card (DeletedParam 1) ≠ 13 := by
  decide

theorem test_coeffSlot_card_pos :
    Fintype.card (CoeffSlot 0) = 14 := by
  decide

theorem test_coeffSlot_card_neg :
    Fintype.card (CoeffSlot 1) ≠ 14 := by
  decide

theorem test_sumTripleEquiv_pos :
    sumTripleEquiv 2 (Sum.inl 0) = (0, 0) := by
  rfl

theorem test_sumTripleEquiv_neg :
    sumTripleEquiv 2 (Sum.inr (Sum.inl 0)) ≠ (0, 0) := by
  decide

theorem test_slotEquivParam_pos :
    slotEquivParam 0 (Sum.inl 0) = Sum.inl 0 := by
  rfl

theorem test_slotEquivParam_neg :
    slotEquivParam 0 (Sum.inl 1) ≠ Sum.inl 0 := by
  decide

theorem test_parentEdgeRate_pos :
    parentEdgeRate Fin.elim0 (basePoint 1) (liftBase 0 0) (liftBase 0 5) = 1 := by
  simp [parentEdgeRate, basePoint, liftBase, baseSurvivingEdge, Fin.sum_univ_succ]

theorem test_parentEdgeRate_neg :
    parentEdgeRate Fin.elim0 (basePoint 0) (liftBase 0 0) (liftBase 0 5) ≠ 1 := by
  simp [parentEdgeRate, basePoint, liftBase, baseSurvivingEdge, Fin.sum_univ_succ]

theorem test_parentLeakRate_pos :
    parentLeakRate (basePoint 1) (liftBase 0 5) = 13 := by
  decide

theorem test_parentLeakRate_neg :
    parentLeakRate (basePoint 1) (liftBase 0 0) ≠ 13 := by
  decide

theorem test_parentMatrix_pos :
    parentMatrix Fin.elim0 (basePoint 1) (liftBase 0 5) (liftBase 0 0) = 1 := by
  simp [parentMatrix, compartmentMatrix, parentEdgeRate, basePoint, liftBase, baseSurvivingEdge,
    Fin.sum_univ_succ]

theorem test_parentMatrix_neg :
    parentMatrix Fin.elim0 (basePoint 0) (liftBase 0 5) (liftBase 0 0) ≠ 1 := by
  simp [parentMatrix, compartmentMatrix, parentEdgeRate, basePoint, liftBase, baseSurvivingEdge,
    Fin.sum_univ_succ]

theorem test_extendDeletedRates_pos :
    extendDeletedRates baseDeletedPoint (Sum.inl 0) = 1 ∧
      extendDeletedRates baseDeletedPoint (Sum.inl 13) = 0 := by
  decide

theorem test_extendDeletedRates_neg :
    extendDeletedRates baseDeletedPoint (Sum.inl 13) ≠ 1 := by
  decide

theorem test_deletedMatrix_pos :
    deletedMatrix Fin.elim0 baseDeletedPoint (liftBase 0 1) (liftBase 0 0) = 1 := by
  simp [deletedMatrix, parentMatrix, compartmentMatrix, parentEdgeRate, extendDeletedRates,
    baseDeletedPoint, liftBase, baseSurvivingEdge, Fin.sum_univ_succ]

theorem test_deletedMatrix_neg :
    deletedMatrix Fin.elim0 baseDeletedPoint (liftBase 0 5) (liftBase 0 0) ≠ 1 := by
  simp [deletedMatrix, parentMatrix, compartmentMatrix, parentEdgeRate, extendDeletedRates,
    baseDeletedPoint, liftBase, baseSurvivingEdge, Fin.sum_univ_succ]

theorem test_coeffMapAt_pos :
    coeffMapAt (0 : Matrix (Fin (6 + 0)) (Fin (6 + 0)) ℚ) (Sum.inl 0) = 0 := by
  simp [coeffMapAt, denomPoly, charPolyMatrix]

theorem test_coeffMapAt_neg :
    coeffMapAt (0 : Matrix (Fin (6 + 0)) (Fin (6 + 0)) ℚ) (Sum.inl 0) ≠ 1 := by
  simp [coeffMapAt, denomPoly, charPolyMatrix]

theorem test_parentCoeffMap_pos :
    IsNonconstant (parentCoeffMap Fin.elim0 (Sum.inl 0)) :=
  (counterexample_family_all_n_ge_6 Fin.elim0 (fun w => Fin.elim0 w)).2.1 (Sum.inl 0)

theorem test_parentCoeffMap_neg :
    parentCoeffMap Fin.elim0 (Sum.inl 0) ≠ 0 := by
  intro h0
  exact test_parentCoeffMap_pos 0 (by simpa using h0)

theorem test_deletedCoeffMap_pos :
    MvPolynomial.eval (fun _ => (0 : ℚ)) (deletedCoeffMap Fin.elim0 (Sum.inl 5)) = 0 ∧
      MvPolynomial.eval (Pi.single (Sum.inl 12) (1 : ℚ)) (deletedCoeffMap Fin.elim0 (Sum.inl 5)) = 1 := by
  have hmap : ∀ r : DeletedParam 0 → ℚ,
      MvPolynomial.eval r (deletedCoeffMap Fin.elim0 (Sum.inl 5)) =
        coeffMapAt (deletedMatrix Fin.elim0 r) (Sum.inl 5) := by
    intro r
    simp only [deletedCoeffMap, coeffMapAt, denomPoly]
    change (MvPolynomial.eval r) ((charPolyMatrix (deletedMatrix Fin.elim0 MvPolynomial.X)).det.coeff 5) =
      (charPolyMatrix (deletedMatrix Fin.elim0 r)).det.coeff 5
    have h1 : (MvPolynomial.eval r) ((charPolyMatrix (deletedMatrix Fin.elim0 MvPolynomial.X)).det.coeff 5) =
        ((charPolyMatrix (deletedMatrix Fin.elim0 MvPolynomial.X)).det.map (MvPolynomial.eval r)).coeff 5 := by
      rw [Polynomial.coeff_map]
    rw [h1]
    have h2 : (charPolyMatrix (deletedMatrix Fin.elim0 MvPolynomial.X)).det.map (MvPolynomial.eval r) =
        (charPolyMatrix (deletedMatrix Fin.elim0 r)).det := by
      change (Polynomial.mapRingHom (MvPolynomial.eval r)) (charPolyMatrix (deletedMatrix Fin.elim0 MvPolynomial.X)).det = _
      rw [RingHom.map_det]
      congr 1
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, charPolyMatrix, Matrix.sub_apply,
        Matrix.diagonal_apply, Polynomial.coe_mapRingHom, Polynomial.map_sub, Polynomial.map_C]
      have hmat : MvPolynomial.eval r (deletedMatrix Fin.elim0 MvPolynomial.X i j) =
          deletedMatrix Fin.elim0 r i j := by
        have h := congrFun (congrFun (map_deletedMatrix (MvPolynomial.eval r) Fin.elim0 MvPolynomial.X) i) j
        have hcomp : (MvPolynomial.eval r ∘ MvPolynomial.X) = r := funext (fun x => MvPolynomial.eval_X x)
        rw [hcomp] at h
        exact h
      split_ifs <;> simp [hmat]
    rw [h2]
  constructor
  · rw [hmap]
    have h0 : deletedMatrix Fin.elim0 (fun _ => (0 : ℚ)) = 0 := by
      ext i j; simp [deletedMatrix, parentMatrix, compartmentMatrix, parentEdgeRate, parentLeakRate, extendDeletedRates]
    rw [h0]; simp [coeffMapAt, denomPoly, charPolyMatrix]
  · rw [hmap]
    let r1 : DeletedParam 0 → ℚ := Pi.single (Sum.inl 12) (1 : ℚ)
    have hedge0 : ∀ u w : Fin 6, parentEdgeRate Fin.elim0 (extendDeletedRates r1) u w = 0 := by
      intro u w
      unfold parentEdgeRate
      have hbase : ∀ e : Fin 12, extendDeletedRates r1 (Sum.inl e.castSucc.castSucc) = 0 := by
        intro e
        have hlt : e.castSucc.castSucc.val < 13 := by
          simp only [Fin.val_castSucc]; omega
        rw [extendDeletedRates, dif_pos hlt]
        have hne : (Sum.inl ⟨e.castSucc.castSucc.val, hlt⟩ : DeletedParam 0) ≠ Sum.inl 12 := by
          intro h
          have hv := congrArg Fin.val (Sum.inl.inj h)
          simp only [Fin.val_castSucc] at hv
          omega
        exact Pi.single_eq_of_ne (M := fun _ => ℚ) hne (1 : ℚ)
      simp_rw [hbase]
      simp [extendDeletedRates]
    have hleak1 : ∀ u : Fin 6, parentLeakRate (extendDeletedRates r1) u = if u = 5 then 1 else 0 := by
      intro u
      have hm : extendDeletedRates r1 (Sum.inl 12) = 1 := by simp [extendDeletedRates, r1]
      have h5 : liftBase 0 5 = 5 := rfl
      simp [parentLeakRate, h5, hm]
    let A1 := deletedMatrix Fin.elim0 r1
    have hdiag : charPolyMatrix A1 =
        Matrix.diagonal (fun i : Fin 6 => if i = 5 then Polynomial.X + 1 else Polynomial.X) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [A1, charPolyMatrix, deletedMatrix, parentMatrix, compartmentMatrix,
          Matrix.sub_apply, Matrix.diagonal_apply, ↓reduceIte, Matrix.map_apply,
          hedge0, Finset.sum_const_zero, sub_zero, hleak1]
        split_ifs <;> simp [sub_neg_eq_add]
      · simp only [A1, charPolyMatrix, deletedMatrix, parentMatrix, compartmentMatrix,
          Matrix.sub_apply, Matrix.diagonal_apply, hij, ↓reduceIte, Matrix.map_apply,
          hedge0, map_zero, sub_zero]
    have hdet1 : (charPolyMatrix A1).det = Polynomial.X ^ 5 * (Polynomial.X + 1) := by
      rw [hdiag, Matrix.det_diagonal, Fin.prod_univ_six]
      simp only [Fin.isValue, show (0 : Fin 6) ≠ 5 by decide, show (1 : Fin 6) ≠ 5 by decide,
        show (2 : Fin 6) ≠ 5 by decide, show (3 : Fin 6) ≠ 5 by decide,
        show (4 : Fin 6) ≠ 5 by decide, ↓reduceIte]
      ring
    change (charPolyMatrix A1).det.coeff 5 = 1
    rw [hdet1, mul_add, mul_one, Polynomial.coeff_add, ← pow_succ, Polynomial.coeff_X_pow,
      Polynomial.coeff_X_pow]
    norm_num

theorem test_deletedCoeffMap_neg :
    deletedCoeffMap Fin.elim0 (Sum.inl 5) ≠ 0 := by
  intro h0
  have h1 := test_deletedCoeffMap_pos.2
  rw [h0, map_zero] at h1
  norm_num at h1

theorem test_parentJacobian_pos :
    genRank (parentJacobian Fin.elim0) = 14 :=
  (counterexample_family_all_n_ge_6 Fin.elim0 (fun w => Fin.elim0 w)).2.2.1

theorem test_parentJacobian_neg :
    parentJacobian Fin.elim0 ≠ 0 := by
  intro h0
  have hd := (counterexample_family_all_n_ge_6 Fin.elim0 (fun w => Fin.elim0 w)).1
  apply hd
  rw [parentJacobianDet, h0]
  simp

theorem test_parentJacobianDet_pos :
    parentJacobianDet Fin.elim0 ≠ 0 :=
  (counterexample_family_all_n_ge_6 Fin.elim0 (fun w => Fin.elim0 w)).1

theorem test_parentJacobianDet_neg :
    MvPolynomial.eval (basePoint 0) (parentJacobianDet Fin.elim0) = 0 :=
  base_n6_exact_certificates.2.1

theorem test_deletedJacobian_pos :
    genRank (deletedJacobian Fin.elim0) = 13 :=
  (counterexample_family_all_n_ge_6 Fin.elim0 (fun w => Fin.elim0 w)).2.2.2.2.2.1

theorem test_deletedJacobian_neg :
    deletedJacobian Fin.elim0 ≠ 0 := by
  intro h0
  have hr := test_deletedJacobian_pos
  have hzero : genRank (deletedJacobian Fin.elim0) = 0 := by
    rw [h0]; simp [genRank]
  omega

theorem test_isNonconstant_pos :
    IsNonconstant (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℚ) := by
  intro c hc
  have h1 := congrArg (MvPolynomial.eval (fun _ : Fin 1 => (0 : ℚ))) hc
  have h2 := congrArg (MvPolynomial.eval (fun _ : Fin 1 => (1 : ℚ))) hc
  simp at h1 h2
  linarith

theorem test_isNonconstant_neg :
    ¬ IsNonconstant (MvPolynomial.C (7 : ℚ) : MvPolynomial (Fin 1) ℚ) := by
  intro h; exact h 7 rfl

theorem test_genRank_pos :
    genRank (1 : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℚ)) = 2 := by
  let K := FractionRing (MvPolynomial (Fin 2) ℚ)
  change ((1 : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℚ)).map (algebraMap _ K)).rank = 2
  have h1 : (1 : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℚ)).map (algebraMap _ K) = 1 := by
    ext i j; simp [Matrix.one_apply]
  rw [h1]
  have hfr := LinearMap.finrank_range_add_finrank_ker (1 : Matrix (Fin 2) (Fin 2) K).mulVecLin
  have hker : LinearMap.ker (1 : Matrix (Fin 2) (Fin 2) K).mulVecLin = ⊥ := by
    rw [LinearMap.ker_eq_bot']; intro v hv; simpa using hv
  rw [hker, finrank_bot, add_zero, Module.finrank_pi, Fintype.card_fin] at hfr
  exact hfr

theorem test_genRank_neg :
    genRank (0 : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℚ)) ≠ 2 := by
  simp [genRank]

theorem test_basePoint_pos :
    basePoint 1 (Sum.inl 13) = 1 ∧ basePoint 0 (Sum.inl 13) = 0 := by
  decide

theorem test_basePoint_neg :
    basePoint 1 (Sum.inl 0) ≠ 0 := by
  decide

theorem test_basePolyPoint_pos :
    basePolyPoint (Sum.inl 13) = Polynomial.X := by
  simp [basePolyPoint]

theorem test_basePolyPoint_neg :
    basePolyPoint (Sum.inl 0) ≠ Polynomial.X := by
  intro h
  have := congrArg (fun p : Polynomial ℚ => p.coeff 0) h
  simp [basePolyPoint] at this

theorem test_baseDeletedPoint_pos :
    baseDeletedPoint (Sum.inl 12) = 13 := by
  decide

theorem test_baseDeletedPoint_neg :
    baseDeletedPoint (Sum.inl 0) ≠ 0 := by
  decide

theorem test_baseDeletedMinorDet_pos :
    MvPolynomial.eval baseDeletedPoint baseDeletedMinorDet = 68174022364970876928 :=
  base_n6_exact_certificates.2.2.2

theorem test_baseDeletedMinorDet_neg :
    baseDeletedMinorDet ≠ 0 := by
  intro h0
  have h := test_baseDeletedMinorDet_pos
  rw [h0, map_zero] at h
  norm_num at h

theorem test_posOrthant_pos :
    (fun _ : Fin 2 => (1 : ℝ)) ∈ PosOrthant (Fin 2) := by
  intro i; norm_num

theorem test_posOrthant_neg :
    (fun _ : Fin 2 => (0 : ℝ)) ∉ PosOrthant (Fin 2) := by
  intro h; have := h 0; linarith

theorem test_evalPolyMap_pos :
    evalPolyMap (fun i : Fin 1 => (MvPolynomial.X i : MvPolynomial (Fin 1) ℚ)) (fun _ => (3 : ℝ)) 0 = 3 := by
  simp [evalPolyMap]

theorem test_evalPolyMap_neg :
    evalPolyMap (fun i : Fin 1 => (MvPolynomial.X i : MvPolynomial (Fin 1) ℚ)) (fun _ => (3 : ℝ)) 0 ≠ 0 := by
  simp [evalPolyMap]

theorem test_isLocallyInjectiveAt_pos :
    IsLocallyInjectiveAt (fun x : Fin 1 → ℝ => x) (fun _ => 0) :=
  ⟨Set.univ, isOpen_univ, Set.mem_univ _, Set.injOn_id _⟩

theorem test_isLocallyInjectiveAt_neg :
    ¬ IsLocallyInjectiveAt (fun _ : Fin 1 → ℝ => (fun _ : Fin 1 => (0 : ℝ))) (fun _ => 0) := by
  rintro ⟨U, hU_open, h0_U, hU_inj⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU_open (fun _ => 0) h0_U
  let y : Fin 1 → ℝ := fun _ => ε / 2
  have hy_U : y ∈ U := hball (by
    rw [Metric.mem_ball, dist_pi_lt_iff hε]
    intro i; simp only [y, Real.dist_eq, sub_zero, abs_of_pos (by linarith : 0 < ε / 2)]; linarith)
  have heq := hU_inj hy_U h0_U rfl
  have h0 := congrFun heq 0
  simp only [y] at h0
  linarith

theorem test_finOptionEquiv_pos :
    finOptionEquiv 3 none = Fin.last 3 ∧ finOptionEquiv 3 (some 0) = 0 := by
  decide

theorem test_finOptionEquiv_neg :
    finOptionEquiv 3 none ≠ 0 := by
  decide

theorem test_specializeZero_pos :
    specializeZero (MvPolynomial.X (none : Option (Fin 2)) : MvPolynomial (Option (Fin 2)) ℂ) = 0 := by
  simp [specializeZero]

theorem test_specializeZero_neg :
    specializeZero (MvPolynomial.X (some 0 : Option (Fin 2)) : MvPolynomial (Option (Fin 2)) ℂ) ≠ 0 := by
  simp [specializeZero, MvPolynomial.X_ne_zero]

theorem test_polyJacobian_pos :
    polyJacobian (fun i : Fin 2 => (MvPolynomial.X ((finOptionEquiv 1).symm i) :
      MvPolynomial (Option (Fin 1)) ℂ)) 0 (some 0) = 1 := by
  have h0 : (finOptionEquiv 1).symm 0 = some 0 := rfl
  simp [polyJacobian, h0, MvPolynomial.pderiv_X]

theorem test_polyJacobian_neg :
    polyJacobian (fun i : Fin 2 => (MvPolynomial.X ((finOptionEquiv 1).symm i) :
      MvPolynomial (Option (Fin 1)) ℂ)) 0 none ≠ 1 := by
  have h0 : (finOptionEquiv 1).symm 0 = some 0 := rfl
  simp [polyJacobian, h0, MvPolynomial.pderiv_X]

theorem test_polyJacobianDet_pos :
    polyJacobianDet (fun i : Fin 2 => (MvPolynomial.X ((finOptionEquiv 1).symm i) :
      MvPolynomial (Option (Fin 1)) ℂ)) = 1 := by
  rw [polyJacobianDet]
  have h1 : ((polyJacobian (fun i : Fin 2 => (MvPolynomial.X ((finOptionEquiv 1).symm i) :
      MvPolynomial (Option (Fin 1)) ℂ))).submatrix id (finOptionEquiv 1).symm) = 1 := by
    ext i j
    simp only [Matrix.submatrix_apply, id_eq, polyJacobian, MvPolynomial.pderiv_X, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp [Pi.single_eq_same]
    · have hne : (finOptionEquiv 1).symm i ≠ (finOptionEquiv 1).symm j :=
        fun h => hij ((finOptionEquiv 1).symm.injective h)
      simp [hij]
  rw [h1, Matrix.det_one]

theorem test_polyJacobianDet_neg :
    polyJacobianDet (fun _ : Fin 2 => (0 : MvPolynomial (Option (Fin 1)) ℂ)) ≠ 1 := by
  have h0 : polyJacobianDet (fun _ : Fin 2 => (0 : MvPolynomial (Option (Fin 1)) ℂ)) = 0 := by
    rw [polyJacobianDet]
    apply Matrix.det_eq_zero_of_row_eq_zero 0
    intro j; simp [polyJacobian]
  rw [h0]; exact zero_ne_one

theorem test_deletedPolyJacobian_pos :
    deletedPolyJacobian (fun i : Fin 2 => (MvPolynomial.X ((finOptionEquiv 1).symm i) :
      MvPolynomial (Option (Fin 1)) ℂ)) 0 0 = 1 := by
  have h0 : (finOptionEquiv 1).symm 0 = some 0 := rfl
  simp [deletedPolyJacobian, h0, specializeZero, MvPolynomial.pderiv_X]

theorem test_deletedPolyJacobian_neg :
    deletedPolyJacobian (fun i : Fin 2 => (MvPolynomial.X ((finOptionEquiv 1).symm i) :
      MvPolynomial (Option (Fin 1)) ℂ)) 1 0 ≠ 1 := by
  have h1 : (finOptionEquiv 1).symm 1 = none := rfl
  simp [deletedPolyJacobian, h1, specializeZero]

theorem test_ratFuncField_pos :
    (1 : RatFuncField (Fin 1) ℂ) ≠ 0 :=
  one_ne_zero

theorem test_ratFuncField_neg :
    ¬ ((0 : RatFuncField (Fin 1) ℂ) = 1) :=
  zero_ne_one

theorem test_generatedSubfield_pos :
    algebraMap (MvPolynomial (Fin 1) ℂ) (RatFuncField (Fin 1) ℂ) (MvPolynomial.X 0) ∈
      generatedSubfield (fun i : Fin 1 => (MvPolynomial.X i : MvPolynomial (Fin 1) ℂ)) :=
  IntermediateField.subset_adjoin ℂ _ ⟨0, rfl⟩

theorem test_generatedSubfield_neg :
    algebraMap (MvPolynomial (Fin 1) ℂ) (RatFuncField (Fin 1) ℂ) (MvPolynomial.X 0) ∉
      generatedSubfield (fun _ : Fin 1 => (0 : MvPolynomial (Fin 1) ℂ)) := by
  intro hmem
  have hbot : generatedSubfield (fun _ : Fin 1 => (0 : MvPolynomial (Fin 1) ℂ)) = ⊥ := by
    rw [eq_bot_iff, generatedSubfield, IntermediateField.adjoin_le_iff]
    rintro _ ⟨_, rfl⟩
    simp
  rw [hbot, IntermediateField.mem_bot] at hmem
  obtain ⟨c, hc⟩ := hmem
  have hpoly : MvPolynomial.C c = (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℂ) :=
    IsFractionRing.injective (MvPolynomial (Fin 1) ℂ) (RatFuncField (Fin 1) ℂ) hc
  have h0 := congrArg (MvPolynomial.eval (fun _ : Fin 1 => (0 : ℂ))) hpoly
  have h1 := congrArg (MvPolynomial.eval (fun _ : Fin 1 => (1 : ℂ))) hpoly
  simp at h0 h1
  exact zero_ne_one (h0.symm.trans h1)

theorem test_realPolyMap_pos :
    realPolyMap (fun i : Fin 1 => (MvPolynomial.X i : MvPolynomial (Fin 1) ℝ)) (fun _ => 2) 0 = 2 := by
  simp [realPolyMap]

theorem test_realPolyMap_neg :
    realPolyMap (fun i : Fin 1 => (MvPolynomial.X i : MvPolynomial (Fin 1) ℝ)) (fun _ => 2) 0 ≠ 0 := by
  simp [realPolyMap]

theorem test_realPolyJacobian_pos :
    realPolyJacobian (fun i : Fin 1 => (MvPolynomial.X i : MvPolynomial (Fin 1) ℝ)) 0 0 = 1 := by
  simp [realPolyJacobian, MvPolynomial.pderiv_X]

theorem test_realPolyJacobian_neg :
    realPolyJacobian (fun _ : Fin 1 => (MvPolynomial.C (5 : ℝ) : MvPolynomial (Fin 1) ℝ)) 0 0 ≠ 1 := by
  simp [realPolyJacobian]

/-! ### 2. Concrete Instantiation Checks (`inst_C1`–`inst_C5`) -/

theorem inst_C1_n6 :
    IsStronglyConnected (parentEdges Fin.elim0) ∧
    IsStronglyConnected (deletedEdges Fin.elim0) ∧
    Fintype.card (ParentParam 0) = 14 ∧
    Fintype.card (DeletedParam 0) = 13 := by
  have h := strong_connectivity_and_polynomial_degrees Fin.elim0 (fun w => Fin.elim0 w)
  exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.1⟩

theorem inst_C2_n6 :
    MvPolynomial.X (Sum.inl (13 : Fin 14)) ∣ parentJacobianDet Fin.elim0 :=
  t_divides_parent_jacobian_det Fin.elim0 (fun w => Fin.elim0 w)

theorem inst_C3_n6 :
    MvPolynomial.eval (basePoint 1) (parentJacobianDet Fin.elim0) =
      3294539184163110864814080 :=
  base_n6_exact_certificates.1

theorem inst_C4_n7 :
    let atts : Fin 1 → Attachment := fun _ => ⟨0, 1, false⟩
    parentJacobianDet atts ≠ 0 ∧
    genRank (parentJacobian atts) = 17 ∧
    genRank (deletedJacobian atts) = 16 := by
  have hvalid : ∀ _ : Fin 1, IsValidAttachment ⟨0, 1, false⟩ := fun _ => ⟨by decide, by decide, by decide⟩
  have h := counterexample_family_all_n_ge_6 (k := 1) (fun _ => ⟨0, 1, false⟩) hvalid
  exact ⟨h.1, h.2.2.1, h.2.2.2.2.2.1⟩

theorem inst_C5_zero_map :
    ∃ (Z : Set (Fin 1 → ℝ)),
      IsClosed Z ∧ MeasureTheory.volume Z = 0 ∧
      ∀ x ∈ Zᶜ, Set.Infinite {y : Fin 1 → ℝ |
        realPolyMap (fun _ : Fin 1 => (0 : MvPolynomial (Fin 1) ℝ)) y =
        realPolyMap (fun _ : Fin 1 => (0 : MvPolynomial (Fin 1) ℝ)) x} := by
  have hrank : genRank (realPolyJacobian (fun _ : Fin 1 => (0 : MvPolynomial (Fin 1) ℝ))) < 1 := by
    have h0 : realPolyJacobian (fun _ : Fin 1 => (0 : MvPolynomial (Fin 1) ℝ)) = 0 := by
      ext i j; simp [realPolyJacobian]
    rw [h0]; simp [genRank]
  obtain ⟨Z, hcl, hvol, _, _, hinf⟩ := dividing_edge_field_degree_bound.2.2 _ hrank
  exact ⟨Z, hcl, hvol, fun x hx => (hinf x hx).1⟩

/-! ### 3. Canonical Hypothesis-Satisfiability Witnesses (`hyp_*`) -/

theorem hyp_strong_connectivity_and_polynomial_degrees :
    ∃ (k : ℕ) (atts : Fin k → Attachment), ∀ w : Fin k, IsValidAttachment (atts w) :=
  ⟨1, fun _ => ⟨0, 1, false⟩, fun _ => show IsValidAttachment ⟨0, 1, false⟩ from ⟨by decide, by decide, by decide⟩⟩

theorem hyp_t_divides_parent_jacobian_det :
    ∃ (k : ℕ) (atts : Fin k → Attachment), ∀ w : Fin k, IsValidAttachment (atts w) :=
  ⟨1, fun _ => ⟨0, 1, false⟩, fun _ => show IsValidAttachment ⟨0, 1, false⟩ from ⟨by decide, by decide, by decide⟩⟩

theorem hyp_counterexample_family_all_n_ge_6 :
    ∃ (k : ℕ) (atts : Fin k → Attachment), ∀ w : Fin k, IsValidAttachment (atts w) :=
  ⟨1, fun _ => ⟨0, 1, false⟩, fun _ => show IsValidAttachment ⟨0, 1, false⟩ from ⟨by decide, by decide, by decide⟩⟩

theorem strong_connectivity_and_polynomial_degrees_nonvacuous :
    ∃ (k : ℕ) (atts : Fin k → Attachment) (_ : ∀ w : Fin k, IsValidAttachment (atts w)), True :=
  ⟨1, fun _ => ⟨0, 1, false⟩, fun _ => show IsValidAttachment ⟨0, 1, false⟩ from ⟨by decide, by decide, by decide⟩, trivial⟩

theorem t_divides_parent_jacobian_det_nonvacuous :
    ∃ (k : ℕ) (atts : Fin k → Attachment) (_ : ∀ w : Fin k, IsValidAttachment (atts w)), True :=
  ⟨1, fun _ => ⟨0, 1, false⟩, fun _ => show IsValidAttachment ⟨0, 1, false⟩ from ⟨by decide, by decide, by decide⟩, trivial⟩

theorem counterexample_family_all_n_ge_6_nonvacuous :
    ∃ (k : ℕ) (atts : Fin k → Attachment) (_ : ∀ w : Fin k, IsValidAttachment (atts w)), True :=
  ⟨1, fun _ => ⟨0, 1, false⟩, fun _ => show IsValidAttachment ⟨0, 1, false⟩ from ⟨by decide, by decide, by decide⟩, trivial⟩

theorem hyp_dividing_edge_field_degree_bound :
    ∃ (q r : ℕ) (F : Fin (q + 1) → MvPolynomial (Option (Fin q)) ℂ),
      polyJacobianDet F ≠ 0 ∧
      (MvPolynomial.X (none : Option (Fin q))) ^ r ∣ polyJacobianDet F ∧
      genRank (deletedPolyJacobian F) = q := by
  let F : Fin 2 → MvPolynomial (Option (Fin 1)) ℂ := fun i =>
    if i = 0 then MvPolynomial.X (some 0) else (MvPolynomial.X none) ^ 2
  have h0 : (finOptionEquiv 1).symm 0 = some 0 := rfl
  have h1 : (finOptionEquiv 1).symm 1 = none := rfl
  have hdet : polyJacobianDet F = 2 * MvPolynomial.X (none : Option (Fin 1)) := by
    rw [polyJacobianDet, Matrix.det_fin_two]
    simp only [Matrix.submatrix_apply, id_eq, polyJacobian, h0, h1, F, ↓reduceIte,
      show (1 : Fin 2) ≠ 0 by decide, MvPolynomial.pderiv_X,
      show ((MvPolynomial.X (none : Option (Fin 1)) : MvPolynomial (Option (Fin 1)) ℂ) ^ 2) =
        MvPolynomial.X none * MvPolynomial.X none from sq _,
      MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_eq_same,
      Pi.single_eq_of_ne (Option.some_ne_none (0 : Fin 1)),
      Pi.single_eq_of_ne (Option.some_ne_none (0 : Fin 1)).symm]
    ring
  refine ⟨1, 1, F, ?_, ?_, ?_⟩
  · rw [hdet]
    have h2 : (2 : MvPolynomial (Option (Fin 1)) ℂ) ≠ 0 := by
      intro hc
      have h := congrArg (MvPolynomial.eval (fun _ => (0 : ℂ))) hc
      rw [map_ofNat, map_zero] at h
      norm_num at h
    exact mul_ne_zero h2 (MvPolynomial.X_ne_zero _)
  · rw [hdet, pow_one]
    exact ⟨2, by ring⟩
  · let K := FractionRing (MvPolynomial (Fin 1) ℂ)
    change ((deletedPolyJacobian F).map (algebraMap _ K)).rank = 1
    let M : Matrix (Fin 2) (Fin 1) K := Matrix.of (fun (i : Fin 2) (_ : Fin 1) => if i = 0 then (1 : K) else 0)
    have hM : (deletedPolyJacobian F).map (algebraMap _ K) = M := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [M, F, deletedPolyJacobian, specializeZero, MvPolynomial.pderiv_X]
    rw [hM]
    have hker : LinearMap.ker M.mulVecLin = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro v hv
      have hv0 := congrFun hv 0
      ext j; fin_cases j; simpa [M, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using hv0
    have hfr := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    rw [hker, finrank_bot, add_zero, Module.finrank_pi, Fintype.card_fin] at hfr
    rw [Matrix.rank]
    exact hfr

end DividingEdgeCounterexample.Sanity
