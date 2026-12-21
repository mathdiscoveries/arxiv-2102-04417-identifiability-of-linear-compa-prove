module

public import DividingEdgeCounterexample.Defs
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.Algebra.Polynomial

@[expose] public section

/-!
# Real Algebraic Vanishing Loci, Local Injectivity, and Rank-Deficient Unidentifiability

Shared real-analytic and measure-theoretic infrastructure used by both `C4`
(`counterexample_family_all_n_ge_6`) and `C5` (`dividing_edge_field_degree_bound` Part 3):

1. Every nonzero real multivariate polynomial vanishes on a closed set of Lebesgue measure zero,
   whose complement is dense in `ℝ^σ` and intersects every nonempty open set (in particular the
   strictly positive orthant `PosOrthant σ`) densely.
2. Strict Fréchet differentiability of real multivariate polynomials (`HasStrictFDerivAt`).
3. Local injectivity from a nonvanishing square Jacobian minor (`C4`).
4. Positive-dimensional (infinite) local fibers and failure of local injectivity outside a
   zero-measure algebraic set for every rank-deficient real polynomial map (`C5` Part 3).
-/

open scoped BigOperators Topology

namespace DividingEdgeCounterexample

/-! ### 1. Closedness, Zero Measure, and Density of Algebraic Complements -/

lemma continuous_mvPoly_eval {σ : Type*} [Fintype σ] (p : MvPolynomial σ ℝ) :
    Continuous (fun x : σ → ℝ => MvPolynomial.eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simpa [MvPolynomial.eval_C] using (continuous_const : Continuous (fun _ : σ → ℝ => a))
  | add p q hp hq =>
    have h := continuous_add.comp (hp.prodMk hq)
    simpa only [Function.comp_def, map_add] using h
  | mul_X p i hp =>
    have h := continuous_mul.comp (hp.prodMk (continuous_apply i))
    simpa only [Function.comp_def, map_mul, MvPolynomial.eval_X] using h

lemma isClosed_mvPoly_zeroSet {σ : Type*} [Fintype σ] (p : MvPolynomial σ ℝ) :
    IsClosed {x : σ → ℝ | MvPolynomial.eval x p = 0} :=
  isClosed_eq (continuous_mvPoly_eval p) continuous_const

lemma volume_mvPoly_zeroSet_fin :
    ∀ {n : ℕ} (p : MvPolynomial (Fin n) ℝ), p ≠ 0 →
      MeasureTheory.volume {x : Fin n → ℝ | MvPolynomial.eval x p = 0} = 0
  | 0, p, hp => by
    have hC_all : ∀ q : MvPolynomial (Fin 0) ℝ, q = MvPolynomial.C (MvPolynomial.eval Fin.elim0 q) := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C a => simp
      | add f g hf hg => rw [map_add, map_add, ← hf, ← hg]
      | mul_X f i _ => exact Fin.elim0 i
    have hC : p = MvPolynomial.C (MvPolynomial.eval Fin.elim0 p) := hC_all p
    have hconst : MvPolynomial.eval (Fin.elim0 : Fin 0 → ℝ) p ≠ 0 := by
      intro h0
      apply hp
      rw [hC, h0, map_zero]
    have hempty : {x : Fin 0 → ℝ | MvPolynomial.eval x p = 0} = ∅ := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      have hx : x = Fin.elim0 := funext (fun i => Fin.elim0 i)
      rw [hx]; exact hconst
    rw [hempty, MeasureTheory.measure_empty]
  | n + 1, p, hp => by
    let e := MvPolynomial.finSuccEquiv ℝ n
    let q : Polynomial (MvPolynomial (Fin n) ℝ) := e p
    have hq_ne : q ≠ 0 := fun h => hp (e.injective (by change e p = e 0; rw [map_zero]; exact h))
    have hlc_ne : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq_ne
    have hB0 : MeasureTheory.volume {y : Fin n → ℝ | MvPolynomial.eval y q.leadingCoeff = 0} = 0 :=
      volume_mvPoly_zeroSet_fin q.leadingCoeff hlc_ne
    let Z : Set (Fin (n + 1) → ℝ) := {x | MvPolynomial.eval x p = 0}
    let eqv : (Fin (n + 1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have hmp : MeasureTheory.MeasurePreserving eqv
        MeasureTheory.volume (MeasureTheory.volume.prod MeasureTheory.volume) :=
      MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    let S : Set (ℝ × (Fin n → ℝ)) := eqv.symm ⁻¹' Z
    have hZ_eq : Z = eqv ⁻¹' S := by
      ext x; simp [S]
    have hZ_meas : MeasurableSet Z := (isClosed_mvPoly_zeroSet p).measurableSet
    have hS_meas : MeasurableSet S := eqv.symm.measurable hZ_meas
    rw [show MeasureTheory.volume Z = (MeasureTheory.volume.prod MeasureTheory.volume) S by
      rw [hZ_eq, hmp.measure_preimage hS_meas.nullMeasurableSet]]
    rw [MeasureTheory.Measure.prod_apply_symm hS_meas]
    have hae : ∀ᵐ y : Fin n → ℝ ∂MeasureTheory.volume,
        MeasureTheory.volume ((fun t => (t, y)) ⁻¹' S) = 0 := by
      filter_upwards [MeasureTheory.compl_mem_ae_iff.mpr hB0] with y hy
      have hne_lc : MvPolynomial.eval y q.leadingCoeff ≠ 0 := hy
      let qy : Polynomial ℝ := q.map (MvPolynomial.eval y)
      have hqy_ne : qy ≠ 0 := by
        intro h0
        apply hne_lc
        have hcoeff := congrArg (fun f : Polynomial ℝ => f.coeff q.natDegree) h0
        rw [Polynomial.coeff_zero, Polynomial.coeff_map] at hcoeff
        exact hcoeff
      have hsub : ((fun t => (t, y)) ⁻¹' S) = {t : ℝ | Polynomial.eval t qy = 0} := by
        ext t
        simp only [Set.mem_preimage, S, Z, Set.mem_setOf_eq, qy]
        have hcons : eqv.symm (t, y) = Fin.cons t y := by
          ext i; refine Fin.cases ?_ ?_ i <;> simp [eqv]
        rw [hcons]
        have heval : MvPolynomial.eval (Fin.cons t y) p =
            Polynomial.eval t (q.map (MvPolynomial.eval y)) :=
          MvPolynomial.eval_eq_eval_mv_eval' y t p
        rw [heval]
      rw [hsub]
      have hfin : {t : ℝ | Polynomial.eval t qy = 0}.Finite := by
        have : {t : ℝ | Polynomial.eval t qy = 0} ⊆ (qy.roots.toFinset : Set ℝ) := by
          intro t ht
          simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hqy_ne,
            Polynomial.IsRoot.def]
          exact ht
        exact (Finset.finite_toSet _).subset this
      exact hfin.countable.measure_zero MeasureTheory.volume
    rw [MeasureTheory.lintegral_congr_ae hae, MeasureTheory.lintegral_zero]

lemma volume_mvPoly_zeroSet {σ : Type*} [Fintype σ] (p : MvPolynomial σ ℝ) (hp : p ≠ 0) :
    MeasureTheory.volume {x : σ → ℝ | MvPolynomial.eval x p = 0} = 0 := by
  let e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  let p' : MvPolynomial (Fin (Fintype.card σ)) ℝ := MvPolynomial.rename e p
  have hp' : p' ≠ 0 := by
    intro h0
    apply hp
    exact (MvPolynomial.renameEquiv ℝ e).injective (by simpa [p'] using h0)
  have h0 := volume_mvPoly_zeroSet_fin p' hp'
  let me : (σ → ℝ) ≃ᵐ (Fin (Fintype.card σ) → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ => ℝ) e
  have hmp : MeasureTheory.MeasurePreserving me MeasureTheory.volume MeasureTheory.volume :=
    MeasureTheory.measurePreserving_piCongrLeft (fun _ => MeasureTheory.volume) e
  have hpre : {x : σ → ℝ | MvPolynomial.eval x p = 0} =
      me ⁻¹' {y : Fin (Fintype.card σ) → ℝ | MvPolynomial.eval y p' = 0} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_setOf_eq, p', MvPolynomial.eval_rename]
    have hcomp : me x ∘ e = x := by
      funext i
      change (Equiv.piCongrLeft (fun _ => ℝ) e x) (e i) = x i
      simp
    rw [hcomp]
  rw [hpre, hmp.measure_preimage (isClosed_mvPoly_zeroSet p').measurableSet.nullMeasurableSet, h0]

lemma subset_closure_inter_compl_of_volume_zero {σ : Type*} [Fintype σ]
    {U Z : Set (σ → ℝ)} (hU : IsOpen U) (hZ : MeasureTheory.volume Z = 0) :
    U ⊆ closure (U ∩ Zᶜ) := by
  intro x hx
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hopen : IsOpen (U ∩ Metric.ball x ε) := hU.inter Metric.isOpen_ball
  have hne : (U ∩ Metric.ball x ε).Nonempty := ⟨x, hx, Metric.mem_ball_self hε⟩
  have hpos : 0 < MeasureTheory.volume (U ∩ Metric.ball x ε) := hopen.measure_pos _ hne
  by_contra hnot
  push_neg at hnot
  have hsub : U ∩ Metric.ball x ε ⊆ Z := by
    intro y hy
    by_contra hyZ
    have hge := hnot y ⟨hy.1, hyZ⟩
    have hlt : dist x y < ε := by simpa [Metric.mem_ball, dist_comm] using hy.2
    linarith
  have hle : MeasureTheory.volume (U ∩ Metric.ball x ε) ≤ MeasureTheory.volume Z :=
    MeasureTheory.measure_mono hsub
  rw [hZ] at hle
  exact not_lt_of_ge hle hpos

lemma isOpen_posOrthant (σ : Type*) [Fintype σ] : IsOpen (PosOrthant σ) := by
  have heq : PosOrthant σ = ⋂ i : σ, {x : σ → ℝ | 0 < x i} := by
    ext x; simp [PosOrthant]
  rw [heq]
  exact isOpen_iInter_of_finite (fun i => isOpen_lt continuous_const (continuous_apply i))

lemma mvPoly_zeroSet_properties {σ : Type*} [Fintype σ] (p : MvPolynomial σ ℝ) (hp : p ≠ 0) :
    let Z := {x : σ → ℝ | MvPolynomial.eval x p = 0}
    IsClosed Z ∧ MeasureTheory.volume Z = 0 ∧
    Dense Zᶜ ∧ PosOrthant σ ⊆ closure (PosOrthant σ ∩ Zᶜ) := by
  intro Z
  have hcl : IsClosed Z := isClosed_mvPoly_zeroSet p
  have hvol : MeasureTheory.volume Z = 0 := volume_mvPoly_zeroSet p hp
  have hdense : Dense Zᶜ := by
    intro x
    have hsub := subset_closure_inter_compl_of_volume_zero isOpen_univ hvol
    simpa using hsub (Set.mem_univ x)
  have hpos : PosOrthant σ ⊆ closure (PosOrthant σ ∩ Zᶜ) :=
    subset_closure_inter_compl_of_volume_zero (isOpen_posOrthant σ) hvol
  exact ⟨hcl, hvol, hdense, hpos⟩

/-! ### 2. Strict Fréchet Derivatives of Real Multivariate Polynomials -/

lemma hasStrictFDerivAt_mvPoly_eval {σ : Type*} [Fintype σ] [DecidableEq σ]
    (p : MvPolynomial σ ℝ) (x : σ → ℝ) :
    HasStrictFDerivAt (fun y : σ → ℝ => MvPolynomial.eval y p)
      (∑ i : σ, MvPolynomial.eval x (MvPolynomial.pderiv i p) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : σ => ℝ) i) x := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have hzero : (∑ i : σ, MvPolynomial.eval x (MvPolynomial.pderiv i (MvPolynomial.C a)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : σ => ℝ) i) = 0 := by
      simp [MvPolynomial.pderiv_C]
    rw [hzero]
    simpa [MvPolynomial.eval_C] using (hasStrictFDerivAt_const a x)
  | add p q hp hq =>
    have hadd : (∑ i : σ, MvPolynomial.eval x (MvPolynomial.pderiv i (p + q)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : σ => ℝ) i) =
      (∑ i : σ, MvPolynomial.eval x (MvPolynomial.pderiv i p) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : σ => ℝ) i) +
      (∑ i : σ, MvPolynomial.eval x (MvPolynomial.pderiv i q) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : σ => ℝ) i) := by
      simp only [map_add, add_smul, Finset.sum_add_distrib]
    have hfn : (fun y : σ → ℝ => MvPolynomial.eval y (p + q)) =
        (fun y => MvPolynomial.eval y p) + (fun y => MvPolynomial.eval y q) :=
      funext fun y => map_add (MvPolynomial.eval y) p q
    rw [hadd, hfn]
    exact hp.add hq
  | mul_X p j hp =>
    have hX : HasStrictFDerivAt (fun y : σ → ℝ => y j)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : σ => ℝ) j) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : σ => ℝ) j).hasStrictFDerivAt
    have hmul := hp.mul hX
    have heq : (MvPolynomial.eval x p • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : σ => ℝ) j +
        x j • ∑ i : σ, MvPolynomial.eval x (MvPolynomial.pderiv i p) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : σ => ℝ) i) =
      ∑ i : σ, MvPolynomial.eval x (MvPolynomial.pderiv i (p * MvPolynomial.X j)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : σ => ℝ) i := by
      simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, map_add, map_mul,
        MvPolynomial.eval_X, add_smul, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]
      have h1 : (∑ i : σ, (MvPolynomial.eval x p *
          MvPolynomial.eval x (Pi.single (M := fun _ => MvPolynomial σ ℝ) i 1 j)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : σ => ℝ) i) =
          MvPolynomial.eval x p • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : σ => ℝ) j := by
        rw [Finset.sum_eq_single j]
        · simp [Pi.single_eq_same]
        · intro i _ hij; simp [Pi.single_eq_of_ne (Ne.symm hij)]
        · intro h; exact (h (Finset.mem_univ j)).elim
      rw [h1, add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro i _; rw [mul_comm]
    have hfn : (fun y : σ → ℝ => MvPolynomial.eval y (p * MvPolynomial.X j)) =
        (fun y => MvPolynomial.eval y p) * (fun y => y j) :=
      funext fun y => by simp [map_mul, MvPolynomial.eval_X]
    rw [← heq, hfn]
    exact hmul

/-- Convert a real matrix `M : Matrix σ σ ℝ` into a continuous linear map `(σ → ℝ) →L[ℝ] (σ → ℝ)`. -/
noncomputable def matrixToCLM {σ : Type*} [Fintype σ] [DecidableEq σ] (M : Matrix σ σ ℝ) :
    (σ → ℝ) →L[ℝ] (σ → ℝ) :=
  M.mulVecLin.toContinuousLinearMap

lemma matrixToCLM_apply {σ : Type*} [Fintype σ] [DecidableEq σ]
    (M : Matrix σ σ ℝ) (v : σ → ℝ) (i : σ) :
    matrixToCLM M v i = ∑ j : σ, M i j * v j := by
  simp [matrixToCLM, Matrix.mulVec, dotProduct]

lemma hasStrictFDerivAt_squarePolyMap {σ : Type*} [Fintype σ] [DecidableEq σ]
    (F : σ → MvPolynomial σ ℝ) (x : σ → ℝ) :
    HasStrictFDerivAt (fun y : σ → ℝ => fun i => MvPolynomial.eval y (F i))
      (matrixToCLM (Matrix.of fun i j => MvPolynomial.eval x (MvPolynomial.pderiv j (F i)))) x := by
  have hpi : HasStrictFDerivAt (fun y : σ → ℝ => fun i => MvPolynomial.eval y (F i))
      (ContinuousLinearMap.pi fun i =>
        ∑ j : σ, MvPolynomial.eval x (MvPolynomial.pderiv j (F i)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : σ => ℝ) j) x :=
    hasStrictFDerivAt_pi.mpr (fun i => hasStrictFDerivAt_mvPoly_eval (F i) x)
  have hclm : ContinuousLinearMap.pi
      (fun i => ∑ j : σ, MvPolynomial.eval x (MvPolynomial.pderiv j (F i)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : σ => ℝ) j) =
      matrixToCLM (Matrix.of fun i j => MvPolynomial.eval x (MvPolynomial.pderiv j (F i))) := by
    ext v i
    simp [matrixToCLM_apply, ContinuousLinearMap.sum_apply]
  rw [← hclm]
  exact hpi

/-- An invertible real square matrix induces a continuous linear equivalence `(σ → ℝ) ≃L[ℝ] (σ → ℝ)`. -/
noncomputable def matrixToCLE {σ : Type*} [Fintype σ] [DecidableEq σ]
    (M : Matrix σ σ ℝ) (hdet : M.det ≠ 0) :
    (σ → ℝ) ≃L[ℝ] (σ → ℝ) :=
  let hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  let e : (σ → ℝ) ≃ₗ[ℝ] (σ → ℝ) :=
    LinearEquiv.ofLinear M.mulVecLin M⁻¹.mulVecLin
      (LinearMap.ext fun v => by simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hunit])
      (LinearMap.ext fun v => by simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hunit])
  e.toContinuousLinearEquiv

lemma matrixToCLE_toCLM {σ : Type*} [Fintype σ] [DecidableEq σ]
    (M : Matrix σ σ ℝ) (hdet : M.det ≠ 0) :
    (matrixToCLE M hdet : (σ → ℝ) →L[ℝ] (σ → ℝ)) = matrixToCLM M := by
  ext v i; rfl

/-! ### 3. Local Injectivity from a Nonzero Square Jacobian Minor (`C4`) -/

lemma isLocallyInjectiveAt_of_square_minor_ne_zero {σ τ : Type*} [Fintype σ] [DecidableEq σ]
    (F : τ → MvPolynomial σ ℚ) (rowIdx : σ → τ) (x : σ → ℝ)
    (hdet : (Matrix.of fun i j : σ =>
      MvPolynomial.aeval x (MvPolynomial.pderiv j (F (rowIdx i)))).det ≠ 0) :
    IsLocallyInjectiveAt (evalPolyMap F) x := by
  let G : σ → MvPolynomial σ ℝ := fun i => MvPolynomial.map (algebraMap ℚ ℝ) (F (rowIdx i))
  have hG_eval : ∀ y i, MvPolynomial.eval y (G i) = evalPolyMap F y (rowIdx i) := by
    intro y i
    simp [G, evalPolyMap, MvPolynomial.aeval_def, MvPolynomial.eval_map]
  have hG_pderiv : ∀ i j, MvPolynomial.eval x (MvPolynomial.pderiv j (G i)) =
      MvPolynomial.aeval x (MvPolynomial.pderiv j (F (rowIdx i))) := by
    intro i j
    simp [G, MvPolynomial.pderiv_map, MvPolynomial.aeval_def, MvPolynomial.eval_map]
  let M : Matrix σ σ ℝ := Matrix.of fun i j => MvPolynomial.eval x (MvPolynomial.pderiv j (G i))
  have hM_det : M.det ≠ 0 := by
    have : M = Matrix.of fun i j => MvPolynomial.aeval x (MvPolynomial.pderiv j (F (rowIdx i))) := by
      ext i j; exact hG_pderiv i j
    rw [this]; exact hdet
  let e := matrixToCLE M hM_det
  have hΦ : HasStrictFDerivAt (fun y : σ → ℝ => fun i => MvPolynomial.eval y (G i))
      (e : (σ → ℝ) →L[ℝ] (σ → ℝ)) x := by
    rw [matrixToCLE_toCLM]; exact hasStrictFDerivAt_squarePolyMap G x
  let h := hΦ.toOpenPartialHomeomorph _
  refine ⟨h.source, h.open_source, hΦ.mem_toOpenPartialHomeomorph_source, ?_⟩
  intro y hy z hz hyz
  apply h.injOn hy hz
  change (fun i => MvPolynomial.eval y (G i)) = (fun i => MvPolynomial.eval z (G i))
  funext i
  rw [hG_eval y i, hG_eval z i]
  exact congrFun hyz (rowIdx i)

/-! ### 4. Rank-Deficient Real Polynomial Maps Have Infinite Local Fibers (`C5` Part 3) -/

/-- If a matrix `M : Matrix (Fin m) (Fin q) K` over a field has rank `r`, then there exist
injective row/column indexings `rowIdx : Fin r ↪ Fin m`, `colIdx : Fin r ↪ Fin q` whose `r × r`
submatrix is nonsingular (`det ≠ 0`), and every `(r + 1) × (r + 1)` submatrix has `det = 0`. -/
lemma exists_max_nonsingular_minor {m q : ℕ} {K : Type*} [Field K]
    (M : Matrix (Fin m) (Fin q) K) :
    let r := M.rank
    ∃ (rowIdx : Fin r ↪ Fin m) (colIdx : Fin r ↪ Fin q),
      (M.submatrix rowIdx colIdx).det ≠ 0 ∧
      ∀ (i : Fin m) (j : Fin q),
        (M.submatrix (Fin.snoc (fun a => rowIdx a) i)
          (Fin.snoc (fun b => colIdx b) j)).det = 0 := by
  intro r
  -- Pick a basis of `LinearMap.range M.mulVecLin` from columns of `M`
  have hr_eq : Module.finrank K (LinearMap.range M.mulVecLin) = r := rfl
  let cols : Fin q → (Fin m → K) := fun j i => M i j
  have hspan_col : Submodule.span K (Set.range cols) = LinearMap.range M.mulVecLin := by
    rw [Matrix.range_mulVecLin]
    rfl
  obtain ⟨Scol, hScol_sub, hScol_span, hScol_ind⟩ :=
    exists_linearIndependent K (Set.range cols)
  haveI : Finite Scol := ((Set.finite_range cols).subset hScol_sub).to_subtype
  haveI : Fintype Scol := Fintype.ofFinite Scol
  have hcard_col : Fintype.card Scol = r := by
    have hfin := finrank_span_eq_card hScol_ind
    rw [Subtype.range_coe, hScol_span, hspan_col, hr_eq] at hfin
    exact hfin.symm
  -- Map each element of `Scol` back to a column index in `Fin q`
  have hcol_choose : ∀ s : Scol, ∃ j : Fin q, cols j = s.1 := fun s => hScol_sub s.2
  let eColS : Fin r ≃ Scol := (Fintype.equivFinOfCardEq hcard_col).symm
  let colFun : Fin r → Fin q := fun b => (hcol_choose (eColS b)).choose
  have hcolFun_spec : ∀ b, cols (colFun b) = (eColS b).1 := fun b => (hcol_choose (eColS b)).choose_spec
  have hcolFun_inj : Function.Injective colFun := by
    intro a b hab
    apply eColS.injective
    apply Subtype.ext
    rw [← hcolFun_spec a, ← hcolFun_spec b, hab]
  let colIdx : Fin r ↪ Fin q := ⟨colFun, hcolFun_inj⟩
  -- The `m × r` matrix `Mc` of selected columns has full column rank `r`, so its transpose has rank `r`
  let Mc : Matrix (Fin m) (Fin r) K := M.submatrix id colIdx
  have hMc_ind : LinearIndependent K (fun b : Fin r => fun i : Fin m => Mc i b) := by
    have heq : (fun b : Fin r => fun i : Fin m => Mc i b) = fun b => (eColS b).1 := by
      funext b; exact hcolFun_spec b
    rw [heq]
    exact hScol_ind.comp eColS eColS.injective
  have hMc_rank : Mc.rank = r := by
    have hker : LinearMap.ker Mc.mulVecLin = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro v hv
      have hlin : ∑ b : Fin r, v b • (fun i => Mc i b) = 0 := by
        ext i
        have := congrFun hv i
        simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm] using this
      have := Fintype.linearIndependent_iff.mp hMc_ind v hlin
      exact funext this
    have hfr := LinearMap.finrank_range_add_finrank_ker Mc.mulVecLin
    rw [hker, finrank_bot, add_zero, Module.finrank_pi, Fintype.card_fin] at hfr
    exact hfr
  -- Now apply the same column selection to `Mc.transpose : Matrix (Fin r) (Fin m) K` to select `r` rows!
  have hMcT_rank : Mc.transpose.rank = r := by rw [Matrix.rank_transpose, hMc_rank]
  let rows : Fin m → (Fin r → K) := fun i b => Mc i b
  have hspan_row : Submodule.span K (Set.range rows) = LinearMap.range Mc.transpose.mulVecLin := by
    rw [Matrix.range_mulVecLin]; rfl
  obtain ⟨Srow, hSrow_sub, hSrow_span, hSrow_ind⟩ :=
    exists_linearIndependent K (Set.range rows)
  haveI : Finite Srow := ((Set.finite_range rows).subset hSrow_sub).to_subtype
  haveI : Fintype Srow := Fintype.ofFinite Srow
  have hcard_row : Fintype.card Srow = r := by
    have hfin := finrank_span_eq_card hSrow_ind
    rw [Subtype.range_coe, hSrow_span, hspan_row] at hfin
    change Mc.transpose.rank = Fintype.card Srow at hfin
    rw [hMcT_rank] at hfin
    exact hfin.symm
  have hrow_choose : ∀ s : Srow, ∃ i : Fin m, rows i = s.1 := fun s => hSrow_sub s.2
  let eRowS : Fin r ≃ Srow := (Fintype.equivFinOfCardEq hcard_row).symm
  let rowFun : Fin r → Fin m := fun a => (hrow_choose (eRowS a)).choose
  have hrowFun_spec : ∀ a, rows (rowFun a) = (eRowS a).1 := fun a => (hrow_choose (eRowS a)).choose_spec
  have hrowFun_inj : Function.Injective rowFun := by
    intro a b hab
    apply eRowS.injective
    apply Subtype.ext
    rw [← hrowFun_spec a, ← hrowFun_spec b, hab]
  let rowIdx : Fin r ↪ Fin m := ⟨rowFun, hrowFun_inj⟩
  have hdet_ne : (M.submatrix rowIdx colIdx).det ≠ 0 := by
    intro hdet0
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hrows_ind : LinearIndependent K (fun a : Fin r => (M.submatrix rowIdx colIdx) a) := by
      have heq : (fun a : Fin r => (M.submatrix rowIdx colIdx) a) = fun a => (eRowS a).1 := by
        funext a; exact hrowFun_spec a
      rw [heq]
      exact hSrow_ind.comp eRowS eRowS.injective
    have hsurj : LinearMap.range (M.submatrix rowIdx colIdx).transpose.mulVecLin = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      have : LinearMap.range (M.submatrix rowIdx colIdx).transpose.mulVecLin =
          Submodule.span K (Set.range (fun a : Fin r => (M.submatrix rowIdx colIdx) a)) := by
        rw [Matrix.range_mulVecLin]; rfl
      rw [this, finrank_span_eq_card hrows_ind, Module.finrank_pi, Fintype.card_fin]
    have hrank_sq : (M.submatrix rowIdx colIdx).rank = r := by
      rw [← Matrix.rank_transpose]
      change Module.finrank K (LinearMap.range (M.submatrix rowIdx colIdx).transpose.mulVecLin) = r
      rw [hsurj, finrank_top, Module.finrank_pi, Fintype.card_fin]
    have hker := LinearMap.finrank_range_add_finrank_ker (M.submatrix rowIdx colIdx).mulVecLin
    change (M.submatrix rowIdx colIdx).rank + _ = _ at hker
    rw [hrank_sq, Module.finrank_pi, Fintype.card_fin] at hker
    have hker_bot : LinearMap.ker (M.submatrix rowIdx colIdx).mulVecLin = ⊥ :=
      Submodule.finrank_eq_zero.mp (by omega)
    have hv_mem : v ∈ LinearMap.ker (M.submatrix rowIdx colIdx).mulVecLin := hv0
    rw [hker_bot, Submodule.mem_bot] at hv_mem
    exact hv_ne hv_mem
  refine ⟨rowIdx, colIdx, hdet_ne, ?_⟩
  intro i j
  let B := M.submatrix (Fin.snoc (α := fun _ => Fin m) (fun a => rowIdx a) i)
    (Fin.snoc (α := fun _ => Fin q) (fun b => colIdx b) j)
  -- Every column of `B` is in the range of `M.submatrix (Fin.snoc ...) id`, which has finrank ≤ r < r + 1
  have hB_rank_le : B.rank ≤ r := by
    let P : (Fin m → K) →ₗ[K] (Fin (r + 1) → K) :=
      { toFun := fun v k => v (Fin.snoc (α := fun _ => Fin m) (fun a => rowIdx a) i k)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hsub : LinearMap.range B.mulVecLin ≤ Submodule.map P (LinearMap.range M.mulVecLin) := by
      rintro _ ⟨v, rfl⟩
      let w : Fin q → K := fun c =>
        ∑ k : Fin (r + 1), if Fin.snoc (α := fun _ => Fin q) (fun b => colIdx b) j k = c then v k else 0
      refine ⟨M.mulVec w, ⟨w, rfl⟩, ?_⟩
      ext a
      simp only [P, B, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVecLin_apply, Matrix.mulVec,
        dotProduct, Matrix.submatrix_apply, w, Finset.mul_sum, mul_ite, mul_zero]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
    calc B.rank = Module.finrank K (LinearMap.range B.mulVecLin) := rfl
      _ ≤ Module.finrank K (Submodule.map P (LinearMap.range M.mulVecLin)) :=
          Submodule.finrank_mono hsub
      _ ≤ Module.finrank K (LinearMap.range M.mulVecLin) := Submodule.finrank_map_le P _
      _ = r := rfl
  by_contra hBdet
  have hker_bot : LinearMap.ker B.mulVecLin = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro v hv
    have hv' : B.mulVec v = 0 := hv
    have hunit : IsUnit B.det := isUnit_iff_ne_zero.mpr hBdet
    calc v = (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) K).mulVec v := (Matrix.one_mulVec v).symm
      _ = (B⁻¹ * B).mulVec v := by rw [Matrix.nonsing_inv_mul B hunit]
      _ = B⁻¹.mulVec (B.mulVec v) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hv', Matrix.mulVec_zero]
  have hfr := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
  rw [hker_bot, finrank_bot, add_zero, Module.finrank_pi, Fintype.card_fin] at hfr
  change B.rank = r + 1 at hfr
  omega

/-- **C5 Part 3:** Every rank-deficient real polynomial map `G : Fin m → ℝ[Fin q]`
(`genRank J_G < q`) has infinite fibers and fails local injectivity outside a closed,
zero-measure algebraic set `Z` whose complement is dense in `ℝ^q` and in `PosOrthant (Fin q)`. -/
theorem realPolyMap_rank_deficient_unidentifiable {q m : ℕ}
    (G : Fin m → MvPolynomial (Fin q) ℝ)
    (hrank : genRank (realPolyJacobian G) < q) :
    ∃ (Z : Set (Fin q → ℝ)),
      IsClosed Z ∧ MeasureTheory.volume Z = 0 ∧
      Dense Zᶜ ∧
      PosOrthant (Fin q) ⊆ closure (PosOrthant (Fin q) ∩ Zᶜ) ∧
      ∀ x ∈ Zᶜ, Set.Infinite {y : Fin q → ℝ | realPolyMap G y = realPolyMap G x} ∧
        ¬ IsLocallyInjectiveAt (realPolyMap G) x := by
  let K := FractionRing (MvPolynomial (Fin q) ℝ)
  let ι : MvPolynomial (Fin q) ℝ →+* K := algebraMap _ _
  let J := realPolyJacobian G
  let M : Matrix (Fin m) (Fin q) K := J.map ι
  let r := M.rank
  have hr_lt : r < q := hrank
  obtain ⟨rowIdx, colIdx, hdetK_ne, hminor0K⟩ := exists_max_nonsingular_minor M
  let Δ : MvPolynomial (Fin q) ℝ := (J.submatrix rowIdx colIdx).det
  have hΔ_ne : Δ ≠ 0 := by
    intro h0
    apply hdetK_ne
    have hmap : M.submatrix rowIdx colIdx = ι.mapMatrix (J.submatrix rowIdx colIdx) := rfl
    rw [hmap, ← RingHom.map_det]
    change ι Δ = 0
    rw [h0, map_zero]
  have hminor0 : ∀ (i : Fin m) (j : Fin q),
      (J.submatrix (Fin.snoc (α := fun _ => Fin m) (fun a => rowIdx a) i)
        (Fin.snoc (α := fun _ => Fin q) (fun b => colIdx b) j)).det = 0 := by
    intro i j
    apply IsFractionRing.injective (MvPolynomial (Fin q) ℝ) K
    rw [map_zero]
    have h0 := hminor0K i j
    have hmap : M.submatrix (Fin.snoc (α := fun _ => Fin m) (fun a => rowIdx a) i)
          (Fin.snoc (α := fun _ => Fin q) (fun b => colIdx b) j) =
        ι.mapMatrix (J.submatrix (Fin.snoc (α := fun _ => Fin m) (fun a => rowIdx a) i)
          (Fin.snoc (α := fun _ => Fin q) (fun b => colIdx b) j)) := rfl
    rw [hmap, ← RingHom.map_det] at h0
    exact h0
  -- Exact Cramer relation at every point `y` with `Δ(y) ≠ 0`:
  -- if `∀ a, ∑ j, (∂_j G_{rowIdx a})(y) * v j = 0`, then `∀ i, ∑ j, (∂_j G_i)(y) * v j = 0`!
  have hcramer : ∀ (y : Fin q → ℝ), MvPolynomial.eval y Δ ≠ 0 →
      ∀ (v : Fin q → ℝ),
        (∀ a : Fin r, ∑ j : Fin q, MvPolynomial.eval y (J (rowIdx a) j) * v j = 0) →
        ∀ i : Fin m, ∑ j : Fin q, MvPolynomial.eval y (J i j) * v j = 0 := by
    intro y hyΔ v hv i
    -- For each `j`, expand `det (J.submatrix (snoc rowIdx i) (snoc colIdx j)) = 0` along the last column!
    let ev := MvPolynomial.eval y
    -- Let `coeff_a` be the cofactor of row `a` in the last column (independent of `j`!)
    let B (j : Fin q) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
      (J.submatrix (Fin.snoc (fun a => rowIdx a) i) (Fin.snoc (fun b => colIdx b) j)).map ev
    have hB_det : ∀ j, (B j).det = 0 := by
      intro j
      change (ev.mapMatrix _).det = 0
      rw [← RingHom.map_det, hminor0 i j, map_zero]
    have hB_sub_indep : ∀ (a : Fin (r + 1)) (j1 j2 : Fin q),
        (B j1).submatrix a.succAbove (Fin.last r).succAbove =
        (B j2).submatrix a.succAbove (Fin.last r).succAbove := by
      intro a j1 j2
      ext u w
      simp [B, Matrix.submatrix_apply, Fin.succAbove_last, Fin.snoc_castSucc]
    have hB_last_sub : ∀ j, (B j).submatrix (Fin.last r).succAbove (Fin.last r).succAbove =
        (J.submatrix rowIdx colIdx).map ev := by
      intro j
      ext u w
      simp [B, Matrix.submatrix_apply, Fin.succAbove_last, Fin.snoc_castSucc]
    let j0 : Fin q := ⟨0, by omega⟩
    let cof (a : Fin (r + 1)) : ℝ :=
      (-1 : ℝ) ^ (a.val + r) * ((B j0).submatrix a.succAbove (Fin.last r).succAbove).det
    have hexpand : ∀ j : Fin q,
        ∑ a : Fin (r + 1), cof a * ev (J (Fin.snoc (α := fun _ => Fin m) (fun u => rowIdx u) i a) j) = 0 := by
      intro j
      have h0 := hB_det j
      rw [Matrix.det_succ_column (B j) (Fin.last r)] at h0
      rw [← h0]
      apply Finset.sum_congr rfl
      intro a _
      dsimp only [cof]
      rw [hB_sub_indep a j0 j]
      have hentry : B j a (Fin.last r) =
          ev (J (Fin.snoc (α := fun _ => Fin m) (fun u => rowIdx u) i a) j) := by
        simp only [B, Matrix.map_apply, Matrix.submatrix_apply]
        congr 2
        exact Fin.snoc_last (α := fun _ => Fin q) j (fun b => colIdx b)
      rw [hentry, Fin.val_last]
      ring
    have hsum_v : ∑ a : Fin (r + 1),
        cof a * (∑ j : Fin q, ev (J (Fin.snoc (α := fun _ => Fin m) (fun u => rowIdx u) i a) j) * v j) = 0 := by
      have h1 : (∑ a : Fin (r + 1),
          cof a * (∑ j : Fin q, ev (J (Fin.snoc (α := fun _ => Fin m) (fun u => rowIdx u) i a) j) * v j)) =
          ∑ j : Fin q, (∑ a : Fin (r + 1),
            cof a * ev (J (Fin.snoc (α := fun _ => Fin m) (fun u => rowIdx u) i a) j)) * v j := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro a _
        apply Finset.sum_congr rfl; intro j _; ring
      rw [h1]
      exact Finset.sum_eq_zero (fun j _ => by rw [hexpand j, zero_mul])
    rw [Fin.sum_univ_castSucc] at hsum_v
    have hfirst : (∑ a : Fin r, cof a.castSucc *
        (∑ j : Fin q, ev (J (Fin.snoc (α := fun _ => Fin m) (fun u => rowIdx u) i a.castSucc) j) * v j)) = 0 := by
      apply Finset.sum_eq_zero; intro a _
      rw [Fin.snoc_castSucc, hv a, mul_zero]
    rw [hfirst, zero_add, Fin.snoc_last] at hsum_v
    have hcof_last : cof (Fin.last r) = ev Δ := by
      simp only [cof, Fin.val_last, hB_last_sub j0]
      have hsign : (-1 : ℝ) ^ (r + r) = 1 := by
        rw [← two_mul, pow_mul]; norm_num
      rw [hsign, one_mul]
      change (ev.mapMatrix (J.submatrix rowIdx colIdx)).det = ev Δ
      rw [← RingHom.map_det]
    rw [hcof_last] at hsum_v
    exact (mul_eq_zero.mp hsum_v).resolve_left hyΔ
  -- Build the zero-measure closed locus `Z = {x | eval x Δ = 0}`
  let Z : Set (Fin q → ℝ) := {x | MvPolynomial.eval x Δ = 0}
  obtain ⟨hZ_cl, hZ_vol, hZ_dense, hZ_pos⟩ := mvPoly_zeroSet_properties Δ hΔ_ne
  refine ⟨Z, hZ_cl, hZ_vol, hZ_dense, hZ_pos, ?_⟩
  intro x0 hx0
  have hx0_ne : MvPolynomial.eval x0 Δ ≠ 0 := hx0
  -- Split `Fin q` into `colIdx` (`Fin r`) and its complement (`Fin (q - r)`)
  let colRange : Finset (Fin q) := Finset.univ.image colIdx
  have hcard_range : colRange.card = r := by
    rw [Finset.card_image_of_injective _ colIdx.injective, Finset.card_univ, Fintype.card_fin]
  have hcard_compl : (Finset.univ \ colRange).card = q - r := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin, hcard_range]
  let eRem : Fin (q - r) ≃ {j : Fin q // j ∉ colRange} :=
    (Fintype.equivFinOfCardEq (by
      rw [Fintype.card_subtype]; convert hcard_compl using 2; ext j; simp)).symm
  let eCol : Fin r ⊕ Fin (q - r) ≃ Fin q :=
    Equiv.ofBijective
      (fun u => match u with | Sum.inl a => colIdx a | Sum.inr b => (eRem b).1)
      (by
        constructor
        · intro u1 u2 h
          cases u1 with
          | inl a1 =>
            cases u2 with
            | inl a2 => exact congrArg Sum.inl (colIdx.injective h)
            | inr b2 =>
              exfalso; dsimp only at h
              exact (eRem b2).2 (by rw [← h]; exact Finset.mem_image_of_mem colIdx (Finset.mem_univ a1))
          | inr b1 =>
            cases u2 with
            | inl a2 =>
              exfalso; dsimp only at h
              exact (eRem b1).2 (by rw [h]; exact Finset.mem_image_of_mem colIdx (Finset.mem_univ a2))
            | inr b2 => exact congrArg Sum.inr (eRem.injective (Subtype.ext h))
        · intro j
          by_cases hj : j ∈ colRange
          · rcases Finset.mem_image.mp hj with ⟨a, _, rfl⟩
            exact ⟨Sum.inl a, rfl⟩
          · exact ⟨Sum.inr (eRem.symm ⟨j, hj⟩), by simp⟩)
  -- Square polynomial map `Φ : Fin q → ℝ[Fin q]` replacing `colIdx a` with `G (rowIdx a)`
  -- and keeping the complementary `q - r` coordinates as identity variables!
  let Φpoly : Fin q → MvPolynomial (Fin q) ℝ := fun k =>
    match eCol.symm k with
    | Sum.inl a => G (rowIdx a)
    | Sum.inr _ => MvPolynomial.X k
  let Φ : (Fin q → ℝ) → (Fin q → ℝ) := fun y k => MvPolynomial.eval y (Φpoly k)
  let MΦ : Matrix (Fin q) (Fin q) ℝ :=
    Matrix.of fun k j => MvPolynomial.eval x0 (MvPolynomial.pderiv j (Φpoly k))
  have hMΦ_det : MΦ.det ≠ 0 := by
    let B : Matrix (Fin r ⊕ Fin (q - r)) (Fin r ⊕ Fin (q - r)) ℝ :=
      MΦ.reindex eCol.symm eCol.symm
    have hdet_eq : MΦ.det = B.det := (Matrix.det_reindex_self eCol.symm MΦ).symm
    have hB_block : B = Matrix.fromBlocks
        ((J.submatrix rowIdx colIdx).map (MvPolynomial.eval x0))
        (Matrix.of fun a b => MvPolynomial.eval x0 (J (rowIdx a) (eRem b).1))
        0 (1 : Matrix (Fin (q - r)) (Fin (q - r)) ℝ) := by
      ext u v
      cases u with
      | inl a =>
        cases v with
        | inl b =>
          simp [B, MΦ, Φpoly, Equiv.symm_apply_apply, J, realPolyJacobian]
          rfl
        | inr b =>
          simp [B, MΦ, Φpoly, Equiv.symm_apply_apply, J, realPolyJacobian]
          rfl
      | inr a =>
        cases v with
        | inl b =>
          have hne : (eRem a).1 ≠ colIdx b := fun h =>
            (eRem a).2 (h.symm ▸ Finset.mem_image_of_mem colIdx (Finset.mem_univ b))
          simp [B, MΦ, Φpoly, eCol, MvPolynomial.pderiv_X, Pi.single_eq_of_ne hne.symm]
        | inr b =>
          simp only [B, MΦ, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
            Matrix.of_apply, Φpoly, Equiv.symm_apply_apply, MvPolynomial.pderiv_X,
            Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
          by_cases hab : a = b
          · subst hab; simp [Pi.single_eq_same]
          · have hne : (eRem b).1 ≠ (eRem a).1 := fun h =>
              hab (eRem.injective (Subtype.ext h)).symm
            simp [hab, Pi.single_eq_of_ne hne]
    rw [hdet_eq, hB_block, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
    change ((MvPolynomial.eval x0).mapMatrix (J.submatrix rowIdx colIdx)).det ≠ 0
    rw [← RingHom.map_det]
    exact hx0_ne
  let eΦ := matrixToCLE MΦ hMΦ_det
  have hΦ_deriv : HasStrictFDerivAt Φ (eΦ : (Fin q → ℝ) →L[ℝ] (Fin q → ℝ)) x0 := by
    rw [matrixToCLE_toCLM]; exact hasStrictFDerivAt_squarePolyMap Φpoly x0
  let loc := hΦ_deriv.toOpenPartialHomeomorph Φ
  -- Pick a free direction `kFree = eCol (Sum.inr ⟨0, ...⟩)`
  let b0 : Fin (q - r) := ⟨0, by omega⟩
  let kFree : Fin q := eCol (Sum.inr b0)
  let dir : Fin q → ℝ := Pi.single kFree 1
  let line : ℝ → (Fin q → ℝ) := fun t => Φ x0 + t • dir
  have hline_cont : Continuous line := continuous_const.add (continuous_id.smul continuous_const)
  have hline_0 : line 0 = Φ x0 := by simp [line]
  -- Find `δ > 0` such that `line t ∈ loc.target` and `loc.symm (line t) ∈ Zᶜ` and `loc.symm` is
  -- strictly differentiable (invertible `J_Φ`) on `Ioo (-δ) δ`!
  let W : Set (Fin q → ℝ) := loc.target ∩ loc.symm ⁻¹' (loc.source ∩ Zᶜ)
  have hW_open : IsOpen W := by
    have h1 : IsOpen (loc.source ∩ Zᶜ) := loc.open_source.inter hZ_cl.isOpen_compl
    have h2 : ContinuousOn loc.symm loc.target := loc.continuousOn_symm
    exact h2.isOpen_inter_preimage loc.open_target h1
  have hΦx0_mem : Φ x0 ∈ W := by
    have hx_src : x0 ∈ loc.source := hΦ_deriv.mem_toOpenPartialHomeomorph_source
    have hloc_x0 : loc x0 = Φ x0 := rfl
    refine ⟨hloc_x0 ▸ loc.map_source hx_src, ?_, ?_⟩
    · rw [← hloc_x0, loc.left_inv hx_src]; exact hx_src
    · rw [← hloc_x0, loc.left_inv hx_src]; exact hx0
  have hpre_open : IsOpen (line ⁻¹' W) := hW_open.preimage hline_cont
  have h0_mem : (0 : ℝ) ∈ line ⁻¹' W := by simpa [hline_0] using hΦx0_mem
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hpre_open 0 h0_mem
  let γ : ℝ → (Fin q → ℝ) := fun t => loc.symm (line t)
  have hγ_mem : ∀ t ∈ Set.Ioo (-δ) δ, line t ∈ W := by
    intro t ht
    apply hδ_sub
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ht
  have hγ_src : ∀ t ∈ Set.Ioo (-δ) δ, γ t ∈ loc.source := fun t ht => (hγ_mem t ht).2.1
  have hγ_Zc : ∀ t ∈ Set.Ioo (-δ) δ, γ t ∈ Zᶜ := fun t ht => (hγ_mem t ht).2.2
  have hΦγ : ∀ t ∈ Set.Ioo (-δ) δ, Φ (γ t) = line t := fun t ht =>
    loc.right_inv (hγ_mem t ht).1
  have hγ_0 : γ 0 = x0 := by
    have hx_src : x0 ∈ loc.source := hΦ_deriv.mem_toOpenPartialHomeomorph_source
    change loc.symm (Φ x0 + (0 : ℝ) • dir) = x0
    rw [zero_smul, add_zero]
    exact loc.left_inv hx_src
  -- `γ` is differentiable at every `t ∈ Ioo (-δ) δ` via local inverse derivative
  have hγ_diff : ∀ t ∈ Set.Ioo (-δ) δ, DifferentiableAt ℝ γ t := by
    intro t ht
    let yt := γ t
    let MΦt : Matrix (Fin q) (Fin q) ℝ :=
      Matrix.of fun k j => MvPolynomial.eval yt (MvPolynomial.pderiv j (Φpoly k))
    have hMΦt_det : MΦt.det ≠ 0 := by
      let B : Matrix (Fin r ⊕ Fin (q - r)) (Fin r ⊕ Fin (q - r)) ℝ :=
        MΦt.reindex eCol.symm eCol.symm
      have hdet_eq : MΦt.det = B.det := (Matrix.det_reindex_self eCol.symm MΦt).symm
      have hB_block : B = Matrix.fromBlocks
          ((J.submatrix rowIdx colIdx).map (MvPolynomial.eval yt))
          (Matrix.of fun a b => MvPolynomial.eval yt (J (rowIdx a) (eRem b).1))
          0 (1 : Matrix (Fin (q - r)) (Fin (q - r)) ℝ) := by
        ext u v
        cases u with
        | inl a =>
          cases v with
          | inl b =>
            simp [B, MΦt, Φpoly, Equiv.symm_apply_apply, J, realPolyJacobian]; rfl
          | inr b =>
            simp [B, MΦt, Φpoly, Equiv.symm_apply_apply, J, realPolyJacobian]; rfl
        | inr a =>
          cases v with
          | inl b =>
            have hne : (eRem a).1 ≠ colIdx b := fun h =>
              (eRem a).2 (h.symm ▸ Finset.mem_image_of_mem colIdx (Finset.mem_univ b))
            simp [B, MΦt, Φpoly, eCol, MvPolynomial.pderiv_X, Pi.single_eq_of_ne hne.symm]
          | inr b =>
            simp only [B, MΦt, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
              Matrix.of_apply, Φpoly, Equiv.symm_apply_apply, MvPolynomial.pderiv_X,
              Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
            by_cases hab : a = b
            · subst hab; simp [Pi.single_eq_same]
            · have hne : (eRem b).1 ≠ (eRem a).1 := fun h =>
                hab (eRem.injective (Subtype.ext h)).symm
              simp [hab, Pi.single_eq_of_ne hne]
      rw [hdet_eq, hB_block, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
      change ((MvPolynomial.eval yt).mapMatrix (J.submatrix rowIdx colIdx)).det ≠ 0
      rw [← RingHom.map_det]
      exact hγ_Zc t ht
    let eΦt := matrixToCLE MΦt hMΦt_det
    have hΦt_deriv : HasStrictFDerivAt Φ (eΦt : (Fin q → ℝ) →L[ℝ] (Fin q → ℝ)) yt := by
      rw [matrixToCLE_toCLM]; exact hasStrictFDerivAt_squarePolyMap Φpoly yt
    have hinv_deriv : HasStrictFDerivAt loc.symm (eΦt.symm : (Fin q → ℝ) →L[ℝ] (Fin q → ℝ)) (line t) := by
      have hloc_ev : loc.symm =ᶠ[𝓝 (line t)] hΦt_deriv.localInverse Φ eΦt yt := by
        have hopen_t : IsOpen ((loc.target ∩ loc.symm ⁻¹' (hΦt_deriv.toOpenPartialHomeomorph Φ).source) ∩
            (hΦt_deriv.toOpenPartialHomeomorph Φ).target) :=
          (loc.continuousOn_symm.isOpen_inter_preimage loc.open_target
            (hΦt_deriv.toOpenPartialHomeomorph Φ).open_source).inter
            (hΦt_deriv.toOpenPartialHomeomorph Φ).open_target
        have hmem_t : line t ∈ (loc.target ∩ loc.symm ⁻¹' (hΦt_deriv.toOpenPartialHomeomorph Φ).source) ∩
            (hΦt_deriv.toOpenPartialHomeomorph Φ).target := by
          have hyt_src : yt ∈ (hΦt_deriv.toOpenPartialHomeomorph Φ).source :=
            hΦt_deriv.mem_toOpenPartialHomeomorph_source
          have hyt_map : (hΦt_deriv.toOpenPartialHomeomorph Φ) yt = line t := hΦγ t ht
          refine ⟨⟨(hγ_mem t ht).1, hyt_src⟩,
            hyt_map ▸ (hΦt_deriv.toOpenPartialHomeomorph Φ).map_source hyt_src⟩
        filter_upwards [hopen_t.mem_nhds hmem_t] with z hz
        have h1 : Φ (loc.symm z) = z := loc.right_inv hz.1.1
        have h2 : loc.symm z ∈ (hΦt_deriv.toOpenPartialHomeomorph Φ).source := hz.1.2
        have h3 := (hΦt_deriv.toOpenPartialHomeomorph Φ).left_inv h2
        change loc.symm z = (hΦt_deriv.toOpenPartialHomeomorph Φ).symm z
        simpa [h1] using h3.symm
      rw [← hΦγ t ht] at hloc_ev ⊢
      exact hΦt_deriv.to_localInverse.congr_of_eventuallyEq hloc_ev.symm
    have hline_diff : DifferentiableAt ℝ line t :=
      (differentiableAt_const (Φ x0)).add (differentiableAt_id.smul_const dir)
    exact hinv_deriv.hasFDerivAt.differentiableAt.comp t hline_diff
  -- For every `i : Fin m`, `t ↦ MvPolynomial.eval (γ t) (G i)` has derivative `0` on `Ioo (-δ) δ`!
  have hG_const : ∀ t ∈ Set.Ioo (-δ) δ, realPolyMap G (γ t) = realPolyMap G x0 := by
    intro t ht
    funext i
    have hGi_eq : ∀ s ∈ Set.Ioo (-δ) δ,
        HasDerivAt (fun u => MvPolynomial.eval (γ u) (G i))
          (∑ j : Fin q, MvPolynomial.eval (γ s) (J i j) * deriv γ s j) s := by
      intro s hs
      have hcomp := (hasStrictFDerivAt_mvPoly_eval (G i) (γ s)).hasFDerivAt.comp_hasDerivAt s
        (hγ_diff s hs).hasDerivAt
      have hval : (∑ j : Fin q, MvPolynomial.eval (γ s) (MvPolynomial.pderiv j (G i)) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℝ) j) (deriv γ s) =
          ∑ j : Fin q, MvPolynomial.eval (γ s) (J i j) * deriv γ s j := by
        simp [J, realPolyJacobian, sum_apply, smul_eq_mul]
      rw [hval] at hcomp
      exact hcomp
    have hderiv0 : ∀ s ∈ Set.Ioo (-δ) δ,
        deriv (fun u => MvPolynomial.eval (γ u) (G i)) s = 0 := by
      intro s hs
      rw [(hGi_eq s hs).deriv]
      apply hcramer (γ s) (hγ_Zc s hs) (deriv γ s)
      intro a
      have hGa_const : (fun u => MvPolynomial.eval (γ u) (G (rowIdx a))) =ᶠ[𝓝 s]
          fun _ => Φ x0 (colIdx a) := by
        filter_upwards [isOpen_Ioo.mem_nhds hs] with u hu
        have h1 := congrFun (hΦγ u hu) (colIdx a)
        have hcol_ne : colIdx a ≠ kFree := fun h =>
          (eRem b0).2 (by
            have h' : colIdx a = (eRem b0).1 := h
            rw [← h']; exact Finset.mem_image_of_mem colIdx (Finset.mem_univ a))
        have h2 : Φ (γ u) (colIdx a) = MvPolynomial.eval (γ u) (G (rowIdx a)) := by
          simp [Φ, Φpoly, show eCol.symm (colIdx a) = Sum.inl a from
            eCol.symm_apply_eq.mpr rfl]
        have h3 : line u (colIdx a) = Φ x0 (colIdx a) := by
          simp [line, dir, Pi.single_eq_of_ne hcol_ne]
        rw [← h2, h1, h3]
      have hda := (hasStrictFDerivAt_mvPoly_eval (G (rowIdx a)) (γ s)).hasFDerivAt.comp_hasDerivAt s
        (hγ_diff s hs).hasDerivAt
      have hda0 : deriv (fun u => MvPolynomial.eval (γ u) (G (rowIdx a))) s = 0 := by
        rw [hGa_const.deriv_eq, deriv_const]
      have hda_eq : deriv (fun u => MvPolynomial.eval (γ u) (G (rowIdx a))) s =
          (∑ j : Fin q, MvPolynomial.eval (γ s) (MvPolynomial.pderiv j (G (rowIdx a))) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℝ) j) (deriv γ s) :=
        hda.deriv
      rw [hda_eq] at hda0
      simpa [J, realPolyJacobian, sum_apply, smul_eq_mul] using hda0
    have hdiff_on : DifferentiableOn ℝ (fun u => MvPolynomial.eval (γ u) (G i)) (Set.Ioo (-δ) δ) :=
      fun s hs => (hGi_eq s hs).differentiableAt.differentiableWithinAt
    have h0_in : (0 : ℝ) ∈ Set.Ioo (-δ) δ := ⟨by linarith, hδ_pos⟩
    have heq := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hdiff_on hderiv0 ht h0_in
    simpa [realPolyMap, hγ_0] using heq
  -- Injectivity of `γ` on `Ioo (-δ) δ`
  have hγ_inj : Set.InjOn γ (Set.Ioo (-δ) δ) := by
    intro t1 ht1 t2 ht2 hEq
    have h1 := congrFun (hΦγ t1 ht1) kFree
    have h2 := congrFun (hΦγ t2 ht2) kFree
    rw [hEq] at h1
    have h3 : line t1 kFree = line t2 kFree := h1.symm.trans h2
    simp only [line, Pi.add_apply, Pi.smul_apply, smul_eq_mul, dir, Pi.single_eq_same, mul_one] at h3
    linarith
  constructor
  · -- Infinite fiber
    have hsub : γ '' Set.Ioo (-δ) δ ⊆ {y : Fin q → ℝ | realPolyMap G y = realPolyMap G x0} := by
      rintro _ ⟨t, ht, rfl⟩
      exact hG_const t ht
    exact ((Set.Ioo_infinite (by linarith : -δ < δ)).image hγ_inj).mono hsub
  · -- Not locally injective at `x0`
    rintro ⟨U, hU_open, hx0_U, hU_inj⟩
    have hγ_cont : ContinuousOn γ (Set.Ioo (-δ) δ) :=
      fun t ht => (hγ_diff t ht).continuousAt.continuousWithinAt
    have h0_in : (0 : ℝ) ∈ Set.Ioo (-δ) δ := ⟨by linarith, hδ_pos⟩
    have hγ_tend : Filter.Tendsto γ (𝓝 0) (𝓝 x0) := by
      have hcont0 : ContinuousAt γ 0 := (hγ_diff 0 h0_in).continuousAt
      simpa [hγ_0] using hcont0.tendsto
    have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ U ∧ t ∈ Set.Ioo (-δ) δ :=
      Filter.inter_mem (hγ_tend (hU_open.mem_nhds hx0_U)) (isOpen_Ioo.mem_nhds h0_in)
    obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.eventually_nhds_iff.mp hmem
    let t1 : ℝ := ε / 2
    have ht1_pos : 0 < t1 := by dsimp only [t1]; linarith
    have ht1_lt : t1 < ε := by dsimp only [t1]; linarith
    have ht1_mem : γ t1 ∈ U ∧ t1 ∈ Set.Ioo (-δ) δ :=
      hε_sub (by rw [Real.dist_eq, sub_zero, abs_of_pos ht1_pos]; exact ht1_lt)
    have hEq_G : realPolyMap G (γ t1) = realPolyMap G x0 := hG_const t1 ht1_mem.2
    have hγt1_eq : γ t1 = x0 := hU_inj ht1_mem.1 hx0_U hEq_G
    rw [← hγ_0] at hγt1_eq
    have ht1_0 : t1 = 0 := hγ_inj ht1_mem.2 h0_in hγt1_eq
    linarith

end DividingEdgeCounterexample
