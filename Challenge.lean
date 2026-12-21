module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Logic.Relation
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Topology.Defs.Basic

@[expose] public section

/-!
# Challenge Specification for `DividingEdgeCounterexample`

Standalone Palomar Comparator specification defining the `n ≥ 6` linear compartmental model
counterexample family to Conjecture 2.20 of Chan, Johnston, Shiu, Sobieska, and Spinner
(`arXiv:2102.04417v2`) and stating all five compared core theorems (`C1`–`C5`).
-/

open scoped BigOperators

namespace DividingEdgeCounterexample

/-! ### 1. Directed Graphs and Compartmental Matrices -/

/-- A directed graph on `Fin n` has no self-loops. -/
def IsLooplessGraph {n : ℕ} (E : Finset (Fin n × Fin n)) : Prop :=
  ∀ e ∈ E, e.1 ≠ e.2

/-- A directed graph on `Fin n` is strongly connected: every ordered pair is joined by a
directed path. -/
def IsStronglyConnected {n : ℕ} (E : Finset (Fin n × Fin n)) : Prop :=
  ∀ u v : Fin n, Relation.ReflTransGen (fun a b => (a, b) ∈ E) u v

/-- Linear compartmental matrix `A` from directed edge rates `edgeRate j i = k_{ij}` (flow `j → i`)
and leak rates `leakRate j = k_{0j}`: off-diagonal `A_{ij} = k_{ij}`, diagonal
`A_{jj} = -k_{0j} - ∑_{l ≠ j} k_{lj}`. -/
def compartmentMatrix {n : ℕ} {R : Type*} [CommRing R]
    (edgeRate : Fin n → Fin n → R) (leakRate : Fin n → R) :
    Matrix (Fin n) (Fin n) R :=
  fun i j =>
    if i = j then -leakRate j - ∑ l ∈ Finset.univ.erase j, edgeRate j l
    else edgeRate j i

/-- The characteristic pencil `s I - A` over `Polynomial R`. -/
noncomputable def charPolyMatrix {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) (Polynomial R) :=
  Matrix.diagonal (fun _ => Polynomial.X) - A.map Polynomial.C

/-- Input-output denominator polynomial `D(s) = det(s I - A)`. -/
noncomputable def denomPoly {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) : Polynomial R :=
  (charPolyMatrix A).det

/-- Input-output numerator polynomial `N_j(s) = e_O^T adj(s I - A) e_j` for output `outV`
and input `inV`. -/
noncomputable def numerPoly {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (outV inV : Fin n) : Polynomial R :=
  (charPolyMatrix A).adjugate outV inV

/-! ### 2. The `n = 6 + k` Two-Input Counterexample Family -/

/-- Attachment choice for one additional vertex `w` beyond the 6-vertex base `{U,B,O,S,V,T}`
(indexed `0,1,2,3,4,5`): two incoming base vertices `src1, src2` and a return vertex in `{U, V}`. -/
structure Attachment where
  src1 : Fin 6
  src2 : Fin 6
  retIsV : Bool
  deriving DecidableEq

/-- An attachment is valid when `{src1, src2}` is an unordered pair of distinct base vertices
other than `{B, O} = {1, 2}` and `{S, T} = {3, 5}`. -/
def IsValidAttachment (att : Attachment) : Prop :=
  att.src1 ≠ att.src2 ∧
  ({att.src1, att.src2} : Finset (Fin 6)) ≠ {1, 2} ∧
  ({att.src1, att.src2} : Finset (Fin 6)) ≠ {3, 5}

/-- Return target vertex in `{U = 0, V = 4}` selected by `retIsV`. -/
def retVertex (b : Bool) : Fin 6 :=
  if b then 4 else 0

/-- The 12 surviving directed edges of the 6-vertex base graph (`U=0, B=1, O=2, S=3, V=4, T=5`)
in exact rate order `a, b, c, d, e, f₁, g, h, i, j, k, l`. -/
def baseSurvivingEdge (e : Fin 12) : Fin 6 × Fin 6 :=
  match e.val with
  | 0 => (0, 1)
  | 1 => (1, 2)
  | 2 => (2, 0)
  | 3 => (2, 3)
  | 4 => (3, 4)
  | 5 => (4, 1)
  | 6 => (3, 5)
  | 7 => (5, 1)
  | 8 => (4, 0)
  | 9 => (2, 4)
  | 10 => (2, 1)
  | _ => (0, 3)

/-- Embed a base vertex `Fin 6` into `Fin (6 + k)`. -/
def liftBase (k : ℕ) (v : Fin 6) : Fin (6 + k) :=
  Fin.castAdd k v

/-- Embed the `w`-th additional vertex into `Fin (6 + k)`. -/
def extraVertex (k : ℕ) (w : Fin k) : Fin (6 + k) :=
  Fin.natAdd 6 w

/-- Directed edge set of the `U → T`-deleted graph on `6 + k` vertices. -/
def deletedEdges {k : ℕ} (atts : Fin k → Attachment) :
    Finset (Fin (6 + k) × Fin (6 + k)) :=
  (Finset.univ.image fun e : Fin 12 =>
    (liftBase k (baseSurvivingEdge e).1, liftBase k (baseSurvivingEdge e).2)) ∪
  (Finset.univ.image fun w : Fin k => (liftBase k (atts w).src1, extraVertex k w)) ∪
  (Finset.univ.image fun w : Fin k => (liftBase k (atts w).src2, extraVertex k w)) ∪
  (Finset.univ.image fun w : Fin k =>
    (extraVertex k w, liftBase k (retVertex (atts w).retIsV)))

/-- Directed edge set of the parent graph on `6 + k` vertices (adjoining dividing edge `U → T`). -/
def parentEdges {k : ℕ} (atts : Fin k → Attachment) :
    Finset (Fin (6 + k) × Fin (6 + k)) :=
  insert (liftBase k 0, liftBase k 5) (deletedEdges atts)

/-- Parameter index type of the parent model (`14 + 3k = 3n - 4`): `Sum.inl 0..11` are base
surviving edges `a..l`, `Sum.inl 12` is leak `m` at `T`, `Sum.inl 13` is dividing edge `t`
(`U → T`), and `Sum.inr (w, 0/1/2)` are the incoming/return rates `(α_w, β_w, ρ_w)`. -/
abbrev ParentParam (k : ℕ) := Fin 14 ⊕ (Fin k × Fin 3)

/-- Parameter index type of the deleted model (`13 + 3k = 3n - 5`), omitting `t = Sum.inl 13`. -/
abbrev DeletedParam (k : ℕ) := Fin 13 ⊕ (Fin k × Fin 3)

/-- Coefficient slot index type (`(6 + k) + (4 + k) + (4 + k) = 14 + 3k = 3n - 4`):
`Sum.inl d` for `[s^d] D(s)` (`0 ≤ d < n`), `Sum.inr (Sum.inl d)` for `[s^d] N_U(s)`
(`0 ≤ d ≤ n - 3`), and `Sum.inr (Sum.inr d)` for `[s^d] N_V(s)` (`0 ≤ d ≤ n - 3`). -/
abbrev CoeffSlot (k : ℕ) := Fin (6 + k) ⊕ (Fin (4 + k) ⊕ Fin (4 + k))

/-- Pure-term bijection between `Fin k ⊕ (Fin k ⊕ Fin k)` and `Fin k × Fin 3`. -/
def sumTripleEquiv (k : ℕ) : (Fin k ⊕ (Fin k ⊕ Fin k)) ≃ (Fin k × Fin 3) where
  toFun
    | Sum.inl w => (w, 0)
    | Sum.inr (Sum.inl w) => (w, 1)
    | Sum.inr (Sum.inr w) => (w, 2)
  invFun p :=
    match p.2 with
    | ⟨0, _⟩ => Sum.inl p.1
    | ⟨1, _⟩ => Sum.inr (Sum.inl p.1)
    | ⟨2, _⟩ => Sum.inr (Sum.inr p.1)
  left_inv
    | Sum.inl _ => rfl
    | Sum.inr (Sum.inl _) => rfl
    | Sum.inr (Sum.inr _) => rfl
  right_inv p :=
    match p with
    | (_, ⟨0, _⟩) => rfl
    | (_, ⟨1, _⟩) => rfl
    | (_, ⟨2, _⟩) => rfl

/-- Canonical square bijection `CoeffSlot k ≃ ParentParam k` sending the `14` base slots
`(D_0..D_5, N_{U,0}..N_{U,3}, N_{V,0}..N_{V,3})` in order to `Fin 14` and the `3k` extra slots
to `Fin k × Fin 3`. -/
def slotEquivParam (k : ℕ) : CoeffSlot k ≃ ParentParam k :=
  let e1 : CoeffSlot k ≃ (Fin 6 ⊕ Fin k) ⊕ ((Fin 4 ⊕ Fin k) ⊕ (Fin 4 ⊕ Fin k)) :=
    (finSumFinEquiv (m := 6) (n := k)).symm.sumCongr
      ((finSumFinEquiv (m := 4) (n := k)).symm.sumCongr
        (finSumFinEquiv (m := 4) (n := k)).symm)
  let e2 : (Fin 4 ⊕ Fin k) ⊕ (Fin 4 ⊕ Fin k) ≃ (Fin 4 ⊕ Fin 4) ⊕ (Fin k ⊕ Fin k) :=
    (((Equiv.sumAssoc (Fin 4) (Fin k) (Fin 4 ⊕ Fin k)).trans
        ((Equiv.refl (Fin 4)).sumCongr
          ((Equiv.sumAssoc (Fin k) (Fin 4) (Fin k)).symm.trans
            ((Equiv.sumComm (Fin k) (Fin 4)).sumCongr (Equiv.refl (Fin k)))))).trans
      ((Equiv.refl (Fin 4)).sumCongr (Equiv.sumAssoc (Fin 4) (Fin k) (Fin k)))).trans
      (Equiv.sumAssoc (Fin 4) (Fin 4) (Fin k ⊕ Fin k)).symm
  let e3 : (Fin 6 ⊕ Fin k) ⊕ ((Fin 4 ⊕ Fin 4) ⊕ (Fin k ⊕ Fin k)) ≃
      (Fin 6 ⊕ (Fin 4 ⊕ Fin 4)) ⊕ (Fin k ⊕ (Fin k ⊕ Fin k)) :=
    (((Equiv.sumAssoc (Fin 6) (Fin k) ((Fin 4 ⊕ Fin 4) ⊕ (Fin k ⊕ Fin k))).trans
        ((Equiv.refl (Fin 6)).sumCongr
          ((Equiv.sumAssoc (Fin k) (Fin 4 ⊕ Fin 4) (Fin k ⊕ Fin k)).symm.trans
            ((Equiv.sumComm (Fin k) (Fin 4 ⊕ Fin 4)).sumCongr (Equiv.refl (Fin k ⊕ Fin k)))))).trans
      ((Equiv.refl (Fin 6)).sumCongr
        (Equiv.sumAssoc (Fin 4 ⊕ Fin 4) (Fin k) (Fin k ⊕ Fin k)))).trans
      (Equiv.sumAssoc (Fin 6) (Fin 4 ⊕ Fin 4) (Fin k ⊕ (Fin k ⊕ Fin k))).symm
  let e4 : (Fin 6 ⊕ (Fin 4 ⊕ Fin 4)) ⊕ (Fin k ⊕ (Fin k ⊕ Fin k)) ≃ ParentParam k :=
    (((Equiv.refl (Fin 6)).sumCongr (finSumFinEquiv (m := 4) (n := 4))).trans
      (finSumFinEquiv (m := 6) (n := 8))).sumCongr (sumTripleEquiv k)
  ((e1.trans ((Equiv.refl (Fin 6 ⊕ Fin k)).sumCongr e2)).trans e3).trans e4

/-- Edge rate function of the parent model (`u → v` carries rate `k_{vu}`). -/
def parentEdgeRate {k : ℕ} {R : Type*} [CommRing R]
    (atts : Fin k → Attachment) (rates : ParentParam k → R)
    (u v : Fin (6 + k)) : R :=
  (∑ e : Fin 12,
    if u = liftBase k (baseSurvivingEdge e).1 ∧ v = liftBase k (baseSurvivingEdge e).2
    then rates (Sum.inl e.castSucc.castSucc) else 0) +
  (if u = liftBase k 0 ∧ v = liftBase k 5 then rates (Sum.inl 13) else 0) +
  (∑ w : Fin k,
    ((if u = liftBase k (atts w).src1 ∧ v = extraVertex k w then rates (Sum.inr (w, 0)) else 0) +
    (if u = liftBase k (atts w).src2 ∧ v = extraVertex k w then rates (Sum.inr (w, 1)) else 0) +
    (if u = extraVertex k w ∧ v = liftBase k (retVertex (atts w).retIsV)
      then rates (Sum.inr (w, 2)) else 0)))

/-- Leak rate function of the parent (and deleted) model: sole leak `m` at `T = 5`. -/
def parentLeakRate {k : ℕ} {R : Type*} [CommRing R]
    (rates : ParentParam k → R) (v : Fin (6 + k)) : R :=
  if v = liftBase k 5 then rates (Sum.inl 12) else 0

/-- Compartmental matrix `A` of the parent model for rates in any commutative ring `R`. -/
def parentMatrix {k : ℕ} {R : Type*} [CommRing R]
    (atts : Fin k → Attachment) (rates : ParentParam k → R) :
    Matrix (Fin (6 + k)) (Fin (6 + k)) R :=
  compartmentMatrix (parentEdgeRate atts rates) (parentLeakRate rates)

/-- Embed deleted-model rates into parent-model rates by setting `t = 0`. -/
def extendDeletedRates {k : ℕ} {R : Type*} [Zero R]
    (rates : DeletedParam k → R) : ParentParam k → R
  | Sum.inl j => if h : j.val < 13 then rates (Sum.inl ⟨j.val, h⟩) else 0
  | Sum.inr x => rates (Sum.inr x)

/-- Compartmental matrix of the `U → T`-deleted model (`t = 0`). -/
def deletedMatrix {k : ℕ} {R : Type*} [CommRing R]
    (atts : Fin k → Attachment) (rates : DeletedParam k → R) :
    Matrix (Fin (6 + k)) (Fin (6 + k)) R :=
  parentMatrix atts (extendDeletedRates rates)

/-- Extract the `3n - 4` coefficient slots of `(D, N_U, N_V)` from a compartmental matrix `A`. -/
noncomputable def coeffMapAt {k : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (6 + k)) (Fin (6 + k)) R) : CoeffSlot k → R
  | Sum.inl d => (denomPoly A).coeff d.val
  | Sum.inr (Sum.inl d) => (numerPoly A (liftBase k 2) (liftBase k 0)).coeff d.val
  | Sum.inr (Sum.inr d) => (numerPoly A (liftBase k 2) (liftBase k 4)).coeff d.val

/-- Symbolic parent coefficient map over `ℚ[rates]`. -/
noncomputable def parentCoeffMap {k : ℕ} (atts : Fin k → Attachment) :
    CoeffSlot k → MvPolynomial (ParentParam k) ℚ :=
  coeffMapAt (parentMatrix atts MvPolynomial.X)

/-- Symbolic deleted coefficient map over `ℚ[surviving rates]`. -/
noncomputable def deletedCoeffMap {k : ℕ} (atts : Fin k → Attachment) :
    CoeffSlot k → MvPolynomial (DeletedParam k) ℚ :=
  coeffMapAt (deletedMatrix atts MvPolynomial.X)

/-- Parent coefficient-map Jacobian matrix (`(3n - 4) × (3n - 4)`). -/
noncomputable def parentJacobian {k : ℕ} (atts : Fin k → Attachment) :
    Matrix (CoeffSlot k) (ParentParam k) (MvPolynomial (ParentParam k) ℚ) :=
  fun s p => MvPolynomial.pderiv p (parentCoeffMap atts s)

/-- Singular-locus determinant `det J_F` of the square parent coefficient Jacobian. -/
noncomputable def parentJacobianDet {k : ℕ} (atts : Fin k → Attachment) :
    MvPolynomial (ParentParam k) ℚ :=
  ((parentJacobian atts).submatrix (slotEquivParam k).symm id).det

/-- Deleted coefficient-map Jacobian matrix (`(3n - 4) × (3n - 5)`). -/
noncomputable def deletedJacobian {k : ℕ} (atts : Fin k → Attachment) :
    Matrix (CoeffSlot k) (DeletedParam k) (MvPolynomial (DeletedParam k) ℚ) :=
  fun s p => MvPolynomial.pderiv p (deletedCoeffMap atts s)

/-- Whether a multivariate polynomial over `ℚ` is nonconstant. -/
def IsNonconstant {σ : Type*} (p : MvPolynomial σ ℚ) : Prop :=
  ∀ c : ℚ, p ≠ MvPolynomial.C c

/-- Generic rank of a polynomial matrix over the rational function field `K(rates)`. -/
noncomputable def genRank {ι κ σ K : Type*} [Fintype ι] [Fintype κ] [Field K]
    (M : Matrix ι κ (MvPolynomial σ K)) : ℕ :=
  (M.map (algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)))).rank

/-! ### 3. Base `n = 6` Specialization and Real Generic Local Injectivity -/

/-- Rational specialization `(a,b,c,d,e,f₁,g,h,i,j,k,l,m,t) = (1,2,...,13,t)` at `k = 0`. -/
def basePoint (t : ℚ) : ParentParam 0 → ℚ
  | Sum.inl j => if j.val < 13 then ((j.val + 1 : ℕ) : ℚ) else t
  | Sum.inr x => Fin.elim0 x.1

/-- Univariate polynomial specialization `(1,2,...,13, X)` at `k = 0`. -/
noncomputable def basePolyPoint : ParentParam 0 → Polynomial ℚ
  | Sum.inl j => if j.val < 13 then Polynomial.C ((j.val + 1 : ℕ) : ℚ) else Polynomial.X
  | Sum.inr x => Fin.elim0 x.1

/-- Rational specialization `(1,2,...,13)` of the 13 deleted base parameters at `k = 0`. -/
def baseDeletedPoint : DeletedParam 0 → ℚ
  | Sum.inl j => ((j.val + 1 : ℕ) : ℚ)
  | Sum.inr x => Fin.elim0 x.1

/-- The `13 × 13` minor of the deleted Jacobian at `k = 0` obtained by removing the
constant-term row of `D` (`slot 0`) and the last column `t`. -/
noncomputable def baseDeletedMinorDet : MvPolynomial (DeletedParam 0) ℚ :=
  ((deletedJacobian Fin.elim0).submatrix
    (fun i : Fin 13 => (slotEquivParam 0).symm (Sum.inl i.succ))
    (fun j : Fin 13 => Sum.inl j)).det

/-- Strictly positive real orthant `ℝ_{>0}^σ`. -/
def PosOrthant (σ : Type*) : Set (σ → ℝ) :=
  {x | ∀ i, 0 < x i}

/-- Real evaluation of a rational polynomial map `F : τ → ℚ[σ]`. -/
noncomputable def evalPolyMap {σ τ : Type*}
    (F : τ → MvPolynomial σ ℚ) (x : σ → ℝ) : τ → ℝ :=
  fun i => MvPolynomial.aeval x (F i)

/-- Local injectivity of `f : (σ → ℝ) → (τ → ℝ)` at `x`: there exists an open neighborhood `U`
of `x` on which `f` is injective. -/
def IsLocallyInjectiveAt {σ τ : Type*}
    (f : (σ → ℝ) → (τ → ℝ)) (x : σ → ℝ) : Prop :=
  ∃ U : Set (σ → ℝ), IsOpen U ∧ x ∈ U ∧ Set.InjOn f U

/-! ### 4. Field-Degree Bound and Rank-Deficient Unidentifiability (`C5`) -/

/-- Pure-term bijection `Option (Fin q) ≃ Fin (q + 1)` placing `none` (`t`) at `Fin.last q`
and `some j` (`x_j`) at `j.castSucc`. -/
def finOptionEquiv (q : ℕ) : Option (Fin q) ≃ Fin (q + 1) where
  toFun := Option.elim' (Fin.last q) Fin.castSucc
  invFun := Fin.lastCases none some
  left_inv
    | none => Fin.lastCases_last
    | some j => Fin.lastCases_castSucc j
  right_inv := Fin.lastCases
    (congrArg (Option.elim' (Fin.last q) Fin.castSucc)
      (@Fin.lastCases_last q (fun _ => Option (Fin q)) none some))
    (fun j => congrArg (Option.elim' (Fin.last q) Fin.castSucc)
      (@Fin.lastCases_castSucc q (fun _ => Option (Fin q)) none some j))

/-- Specialize the dividing-edge variable `t = none` to `0` in `K[x, t] → K[x]`. -/
noncomputable def specializeZero {q : ℕ} {K : Type*} [CommRing K]
    (f : MvPolynomial (Option (Fin q)) K) : MvPolynomial (Fin q) K :=
  MvPolynomial.eval₂ MvPolynomial.C (Option.elim' 0 MvPolynomial.X) f

/-- Jacobian matrix of a square polynomial map `F : Fin (q + 1) → K[x, t]`. -/
noncomputable def polyJacobian {q : ℕ} {K : Type*} [CommRing K]
    (F : Fin (q + 1) → MvPolynomial (Option (Fin q)) K) :
    Matrix (Fin (q + 1)) (Option (Fin q)) (MvPolynomial (Option (Fin q)) K) :=
  fun i v => MvPolynomial.pderiv v (F i)

/-- Determinant `det J_F` of a square polynomial map `F : Fin (q + 1) → K[x, t]`. -/
noncomputable def polyJacobianDet {q : ℕ} {K : Type*} [CommRing K]
    (F : Fin (q + 1) → MvPolynomial (Option (Fin q)) K) :
    MvPolynomial (Option (Fin q)) K :=
  ((polyJacobian F).submatrix id (finOptionEquiv q).symm).det

/-- Jacobian matrix of the specialized map `G(x) = F(x, 0)`. -/
noncomputable def deletedPolyJacobian {q : ℕ} {K : Type*} [CommRing K]
    (F : Fin (q + 1) → MvPolynomial (Option (Fin q)) K) :
    Matrix (Fin (q + 1)) (Fin q) (MvPolynomial (Fin q) K) :=
  fun i j => MvPolynomial.pderiv j (specializeZero (F i))

/-- Rational function field `K(σ) = FractionRing (MvPolynomial σ K)`. -/
abbrev RatFuncField (σ K : Type*) [Field K] :=
  FractionRing (MvPolynomial σ K)

/-- Subfield `K(F) ⊆ K(σ)` generated over `K` by the coordinate functions `F i`. -/
noncomputable def generatedSubfield {ι σ K : Type*} [Field K]
    (F : ι → MvPolynomial σ K) : IntermediateField K (RatFuncField σ K) :=
  IntermediateField.adjoin K
    (Set.range fun i => algebraMap (MvPolynomial σ K) (RatFuncField σ K) (F i))

/-- Real evaluation of a real polynomial map `G : Fin m → ℝ[Fin q]`. -/
noncomputable def realPolyMap {q m : ℕ}
    (G : Fin m → MvPolynomial (Fin q) ℝ) (x : Fin q → ℝ) : Fin m → ℝ :=
  fun i => MvPolynomial.eval x (G i)

/-- Jacobian matrix of a real polynomial map `G : Fin m → ℝ[Fin q]`. -/
noncomputable def realPolyJacobian {q m : ℕ}
    (G : Fin m → MvPolynomial (Fin q) ℝ) :
    Matrix (Fin m) (Fin q) (MvPolynomial (Fin q) ℝ) :=
  fun i j => MvPolynomial.pderiv j (G i)

/-! ### 5. Compared Core Theorems (`C1`–`C5`) -/

/-- **C1:** Strong connectivity before and after deleting `U → T`, exact parameter and slot counts
`3n - 4` and `3n - 5`, monicity of `D(s)` of degree `n`, and numerator degree bounds `≤ n - 3`. -/
theorem strong_connectivity_and_polynomial_degrees {k : ℕ}
    (atts : Fin k → Attachment) (hvalid : ∀ w : Fin k, IsValidAttachment (atts w)) :
    let n := 6 + k
    let A := parentMatrix atts (MvPolynomial.X : ParentParam k → MvPolynomial (ParentParam k) ℚ)
    IsLooplessGraph (parentEdges atts) ∧
    IsLooplessGraph (deletedEdges atts) ∧
    IsStronglyConnected (parentEdges atts) ∧
    IsStronglyConnected (deletedEdges atts) ∧
    Fintype.card (ParentParam k) = 3 * n - 4 ∧
    Fintype.card (CoeffSlot k) = 3 * n - 4 ∧
    Fintype.card (DeletedParam k) = 3 * n - 5 ∧
    (denomPoly A).Monic ∧
    (denomPoly A).natDegree = n ∧
    (∀ d : ℕ, n - 2 ≤ d → (numerPoly A (liftBase k 2) (liftBase k 0)).coeff d = 0) ∧
    (∀ d : ℕ, n - 2 ≤ d → (numerPoly A (liftBase k 2) (liftBase k 4)).coeff d = 0) := by
  sorry

/-- **C2:** For every `n = 6 + k ≥ 6` and every valid attachment sequence, the dividing-edge
rate `t` (`U → T`) divides the parent Jacobian determinant `det J_F` in `ℚ[rates]`. -/
theorem t_divides_parent_jacobian_det {k : ℕ}
    (atts : Fin k → Attachment) (hvalid : ∀ w : Fin k, IsValidAttachment (atts w)) :
    MvPolynomial.X (Sum.inl (13 : Fin 14)) ∣ parentJacobianDet atts := by
  sorry

/-- **C3:** Exact base `n = 6` integer certificates at `(a,b,c,d,e,f₁,g,h,i,j,k,l,m) = (1,...,13)`:
`det J(1)`, `det J(0) = 0`, `[t] det J(t)`, and the `13 × 13` deleted minor. -/
theorem base_n6_exact_certificates :
    MvPolynomial.eval (basePoint 1) (parentJacobianDet Fin.elim0) =
      3294539184163110864814080 ∧
    MvPolynomial.eval (basePoint 0) (parentJacobianDet Fin.elim0) = 0 ∧
    (MvPolynomial.aeval basePolyPoint (parentJacobianDet Fin.elim0)).coeff 1 =
      1049771711452209337073664 ∧
    MvPolynomial.eval baseDeletedPoint baseDeletedMinorDet =
      68174022364970876928 := by
  sorry

/-- **C4:** Full counterexample theorem for every `n = 6 + k ≥ 6` and every valid attachment
sequence: full parent rank `3n - 4` with every slot nonconstant, exact `t`-multiplicity `1`
in `det J_F`, full deleted rank `3n - 5` (including on nonconstant deleted slots), and generic
local injectivity outside zero-measure algebraic sets on both `ℝ^m` and the strictly positive
orthants `ℝ_{>0}^m`. -/
theorem counterexample_family_all_n_ge_6 {k : ℕ}
    (atts : Fin k → Attachment) (hvalid : ∀ w : Fin k, IsValidAttachment (atts w)) :
    let n := 6 + k
    let tVar : MvPolynomial (ParentParam k) ℚ := MvPolynomial.X (Sum.inl (13 : Fin 14))
    parentJacobianDet atts ≠ 0 ∧
    (∀ s : CoeffSlot k, IsNonconstant (parentCoeffMap atts s)) ∧
    genRank (parentJacobian atts) = 3 * n - 4 ∧
    tVar ∣ parentJacobianDet atts ∧
    ¬ (tVar ^ 2 ∣ parentJacobianDet atts) ∧
    genRank (deletedJacobian atts) = 3 * n - 5 ∧
    (∀ S : Finset (CoeffSlot k),
      (∀ s : CoeffSlot k, IsNonconstant (deletedCoeffMap atts s) → s ∈ S) →
      genRank ((deletedJacobian atts).submatrix (fun i : S => i.1) id) = 3 * n - 5) ∧
    (∃ (Z_par : Set (ParentParam k → ℝ)),
      IsClosed Z_par ∧ MeasureTheory.volume Z_par = 0 ∧
      Dense Z_parᶜ ∧
      PosOrthant (ParentParam k) ⊆ closure (PosOrthant (ParentParam k) ∩ Z_parᶜ) ∧
      ∀ x ∈ Z_parᶜ, IsLocallyInjectiveAt (evalPolyMap (parentCoeffMap atts)) x) ∧
    (∃ (Z_del : Set (DeletedParam k → ℝ)),
      IsClosed Z_del ∧ MeasureTheory.volume Z_del = 0 ∧
      Dense Z_delᶜ ∧
      PosOrthant (DeletedParam k) ⊆ closure (PosOrthant (DeletedParam k) ∩ Z_delᶜ) ∧
      ∀ x ∈ Z_delᶜ, IsLocallyInjectiveAt (evalPolyMap (deletedCoeffMap atts)) x) := by
  sorry

/-- **C5:** Field-degree sufficient condition `[ℂ(x, t) : ℂ(F)] ≥ (r + 1) [ℂ(x) : ℂ(G)]`,
rational-inverse corollary (`r ≥ 1` and `ℂ(F) = ℂ(x, t)` implies `rank J_G < p - 1`), and
unidentifiability (infinite generic fibers on a dense open full-measure set, including on the
positive orthant) for every rank-deficient real polynomial map. -/
theorem dividing_edge_field_degree_bound :
    (∀ {q : ℕ} (F : Fin (q + 1) → MvPolynomial (Option (Fin q)) ℂ) (r : ℕ),
      polyJacobianDet F ≠ 0 →
      (MvPolynomial.X none) ^ r ∣ polyJacobianDet F →
      genRank (deletedPolyJacobian F) = q →
      let KF := generatedSubfield F
      let KG := generatedSubfield (fun i => specializeZero (F i))
      Module.Finite KF (RatFuncField (Option (Fin q)) ℂ) ∧
      Module.Finite KG (RatFuncField (Fin q) ℂ) ∧
      (r + 1) * Module.finrank KG (RatFuncField (Fin q) ℂ) ≤
        Module.finrank KF (RatFuncField (Option (Fin q)) ℂ)) ∧
    (∀ {q : ℕ} (F : Fin (q + 1) → MvPolynomial (Option (Fin q)) ℂ),
      polyJacobianDet F ≠ 0 →
      MvPolynomial.X none ∣ polyJacobianDet F →
      generatedSubfield F = ⊤ →
      genRank (deletedPolyJacobian F) < q) ∧
    (∀ {q m : ℕ} (G : Fin m → MvPolynomial (Fin q) ℝ),
      genRank (realPolyJacobian G) < q →
      ∃ (Z : Set (Fin q → ℝ)),
        IsClosed Z ∧ MeasureTheory.volume Z = 0 ∧
        Dense Zᶜ ∧
        PosOrthant (Fin q) ⊆ closure (PosOrthant (Fin q) ∩ Zᶜ) ∧
        ∀ x ∈ Zᶜ, Set.Infinite {y : Fin q → ℝ | realPolyMap G y = realPolyMap G x} ∧
          ¬ IsLocallyInjectiveAt (realPolyMap G) x) := by
  sorry

end DividingEdgeCounterexample
