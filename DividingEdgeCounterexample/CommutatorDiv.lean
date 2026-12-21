module

public import DividingEdgeCounterexample.Defs
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Strong Connectivity, Polynomial Degrees (`C1`), and Dividing-Edge Divisibility (`C2`)

Proves:
- **C1 (`strong_connectivity_and_polynomial_degrees`):** looplessness and strong connectivity of
  `parentEdges atts` and `deletedEdges atts`, exact cardinalities `3n - 4` and `3n - 5`, monicity
  and degree `n` of `D(s)`, and numerator degree bounds `deg N_U, deg N_V ≤ n - 3`.
- **C2 (`t_divides_parent_jacobian_det`):** `X (Sum.inl 13) ∣ parentJacobianDet atts` for every
  `k : ℕ` and every valid attachment sequence, via the `(n - 1)(n - 2)`-dimensional commutator
  subspace `X ↦ X A₀ - A₀ X`, dual-number stationarity, directed spanning in-tree observability
  (injectivity of the commutator map), and the three redundant perturbation equations at `t = 0`.
-/

open scoped BigOperators Matrix

namespace DividingEdgeCounterexample

/-! ### 1. Basic Graph Membership, Matrix Homomorphisms, and Strong Connectivity (`C1`) -/

lemma liftBase_ne_extraVertex {k : ℕ} (v : Fin 6) (w : Fin k) :
    liftBase k v ≠ extraVertex k w := by
  intro h
  have hv := congrArg Fin.val h
  simp only [liftBase, extraVertex, Fin.val_castAdd, Fin.val_natAdd] at hv
  omega

lemma liftBase_injective (k : ℕ) : Function.Injective (liftBase k) := by
  intro a b h
  exact Fin.ext (by simpa [liftBase] using congrArg Fin.val h)

lemma extraVertex_injective (k : ℕ) : Function.Injective (extraVertex k) := by
  intro a b h
  have := congrArg Fin.val h
  simp only [extraVertex, Fin.val_natAdd] at this
  exact Fin.ext (by omega)

lemma retVertex_ne_1 (b : Bool) : retVertex b ≠ 1 := by
  cases b <;> decide

lemma retVertex_ne_2 (b : Bool) : retVertex b ≠ 2 := by
  cases b <;> decide

lemma retVertex_ne_5 (b : Bool) : retVertex b ≠ 5 := by
  cases b <;> decide

lemma baseSurvivingEdge_ne (e : Fin 12) : (baseSurvivingEdge e).1 ≠ (baseSurvivingEdge e).2 := by
  fin_cases e <;> decide

lemma baseSurvivingEdge_injective : Function.Injective baseSurvivingEdge := by
  intro a b h
  fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; revert h; decide)

lemma baseSurvivingEdge_ne_0_5 (e : Fin 12) : baseSurvivingEdge e ≠ (0, 5) := by
  fin_cases e <;> decide

lemma map_parentEdgeRate {k : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (atts : Fin k → Attachment) (rates : ParentParam k → R)
    (u v : Fin (6 + k)) :
    f (parentEdgeRate atts rates u v) = parentEdgeRate atts (f ∘ rates) u v := by
  unfold parentEdgeRate
  rw [map_add, map_add, map_sum, map_sum]
  congr 1
  · congr 1
    · apply Finset.sum_congr rfl; intro e _
      split_ifs <;> simp
    · split_ifs <;> simp
  · apply Finset.sum_congr rfl; intro w _
    rw [map_add, map_add]
    congr 1
    · congr 1 <;> (split_ifs <;> simp)
    · split_ifs <;> simp

lemma map_parentLeakRate {k : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (rates : ParentParam k → R) (v : Fin (6 + k)) :
    f (parentLeakRate rates v) = parentLeakRate (f ∘ rates) v := by
  unfold parentLeakRate
  split_ifs <;> simp

lemma map_parentMatrix {k : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (atts : Fin k → Attachment) (rates : ParentParam k → R) :
    (parentMatrix atts rates).map f = parentMatrix atts (f ∘ rates) := by
  ext i j
  simp only [Matrix.map_apply, parentMatrix, compartmentMatrix]
  split_ifs
  · rw [map_sub, map_neg, map_sum, map_parentLeakRate]
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    exact map_parentEdgeRate f atts rates j l
  · exact map_parentEdgeRate f atts rates j i

lemma map_extendDeletedRates {k : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (rates : DeletedParam k → R) :
    f ∘ extendDeletedRates rates = extendDeletedRates (f ∘ rates) := by
  funext p
  cases p with
  | inl j =>
    simp only [Function.comp_apply, extendDeletedRates]
    split_ifs <;> simp
  | inr x => rfl

lemma map_deletedMatrix {k : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (atts : Fin k → Attachment) (rates : DeletedParam k → R) :
    (deletedMatrix atts rates).map f = deletedMatrix atts (f ∘ rates) := by
  rw [deletedMatrix, map_parentMatrix, map_extendDeletedRates, deletedMatrix]

lemma deletedEdges_subset_parentEdges {k : ℕ} (atts : Fin k → Attachment) :
    deletedEdges atts ⊆ parentEdges atts :=
  Finset.subset_insert _ _

lemma mem_deletedEdges_base {k : ℕ} (atts : Fin k → Attachment) (e : Fin 12) :
    (liftBase k (baseSurvivingEdge e).1, liftBase k (baseSurvivingEdge e).2) ∈ deletedEdges atts := by
  simp only [deletedEdges, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  exact Or.inl (Or.inl (Or.inl ⟨e, rfl⟩))

lemma mem_deletedEdges_src1 {k : ℕ} (atts : Fin k → Attachment) (w : Fin k) :
    (liftBase k (atts w).src1, extraVertex k w) ∈ deletedEdges atts := by
  simp only [deletedEdges, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  exact Or.inl (Or.inl (Or.inr ⟨w, rfl⟩))

lemma mem_deletedEdges_src2 {k : ℕ} (atts : Fin k → Attachment) (w : Fin k) :
    (liftBase k (atts w).src2, extraVertex k w) ∈ deletedEdges atts := by
  simp only [deletedEdges, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  exact Or.inl (Or.inr ⟨w, rfl⟩)

lemma mem_deletedEdges_ret {k : ℕ} (atts : Fin k → Attachment) (w : Fin k) :
    (extraVertex k w, liftBase k (retVertex (atts w).retIsV)) ∈ deletedEdges atts := by
  simp only [deletedEdges, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  exact Or.inr ⟨w, rfl⟩

lemma isLoopless_deletedEdges {k : ℕ} (atts : Fin k → Attachment) :
    IsLooplessGraph (deletedEdges atts) := by
  intro e he
  simp only [deletedEdges, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at he
  rcases he with ((⟨idx, rfl⟩ | ⟨w, rfl⟩) | ⟨w, rfl⟩) | ⟨w, rfl⟩
  · exact fun h => baseSurvivingEdge_ne idx (liftBase_injective k h)
  · exact liftBase_ne_extraVertex _ _
  · exact liftBase_ne_extraVertex _ _
  · exact (liftBase_ne_extraVertex _ _).symm

lemma isLoopless_parentEdges {k : ℕ} (atts : Fin k → Attachment) :
    IsLooplessGraph (parentEdges atts) := by
  intro e he
  rw [parentEdges, Finset.mem_insert] at he
  rcases he with rfl | h
  · intro h05
    exact (by decide : (0 : Fin 6) ≠ 5) (liftBase_injective k h05)
  · exact isLoopless_deletedEdges atts e h

lemma reach_O_deleted {k : ℕ} (atts : Fin k → Attachment) (u : Fin (6 + k)) :
    Relation.ReflTransGen (fun a b => (a, b) ∈ deletedEdges atts) u (liftBase k 2) := by
  have hbase : ∀ v : Fin 6,
      Relation.ReflTransGen (fun a b => (a, b) ∈ deletedEdges atts) (liftBase k v) (liftBase k 2) := by
    intro v
    fin_cases v
    · exact Relation.ReflTransGen.head (mem_deletedEdges_base atts 0)
        (Relation.ReflTransGen.single (mem_deletedEdges_base atts 1))
    · exact Relation.ReflTransGen.single (mem_deletedEdges_base atts 1)
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.head (mem_deletedEdges_base atts 4)
        (Relation.ReflTransGen.head (mem_deletedEdges_base atts 5)
          (Relation.ReflTransGen.single (mem_deletedEdges_base atts 1)))
    · exact Relation.ReflTransGen.head (mem_deletedEdges_base atts 5)
        (Relation.ReflTransGen.single (mem_deletedEdges_base atts 1))
    · exact Relation.ReflTransGen.head (mem_deletedEdges_base atts 7)
        (Relation.ReflTransGen.single (mem_deletedEdges_base atts 1))
  by_cases hu : u.val < 6
  · have : u = liftBase k ⟨u.val, hu⟩ := Fin.ext rfl
    rw [this]; exact hbase ⟨u.val, hu⟩
  · have : u = extraVertex k ⟨u.val - 6, by omega⟩ := Fin.ext (by simp [extraVertex]; omega)
    rw [this]
    exact Relation.ReflTransGen.head (mem_deletedEdges_ret atts _) (hbase _)

lemma O_reach_deleted {k : ℕ} (atts : Fin k → Attachment) (v : Fin (6 + k)) :
    Relation.ReflTransGen (fun a b => (a, b) ∈ deletedEdges atts) (liftBase k 2) v := by
  have hbase : ∀ u : Fin 6,
      Relation.ReflTransGen (fun a b => (a, b) ∈ deletedEdges atts) (liftBase k 2) (liftBase k u) := by
    intro u
    fin_cases u
    · exact Relation.ReflTransGen.single (mem_deletedEdges_base atts 2)
    · exact Relation.ReflTransGen.single (mem_deletedEdges_base atts 10)
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single (mem_deletedEdges_base atts 3)
    · exact Relation.ReflTransGen.single (mem_deletedEdges_base atts 9)
    · exact Relation.ReflTransGen.head (mem_deletedEdges_base atts 3)
        (Relation.ReflTransGen.single (mem_deletedEdges_base atts 6))
  by_cases hv : v.val < 6
  · have : v = liftBase k ⟨v.val, hv⟩ := Fin.ext rfl
    rw [this]; exact hbase ⟨v.val, hv⟩
  · have : v = extraVertex k ⟨v.val - 6, by omega⟩ := Fin.ext (by simp [extraVertex]; omega)
    rw [this]
    exact Relation.ReflTransGen.tail (hbase _) (mem_deletedEdges_src1 atts _)

lemma isStronglyConnected_deletedEdges {k : ℕ} (atts : Fin k → Attachment) :
    IsStronglyConnected (deletedEdges atts) :=
  fun u v => (reach_O_deleted atts u).trans (O_reach_deleted atts v)

lemma isStronglyConnected_parentEdges {k : ℕ} (atts : Fin k → Attachment) :
    IsStronglyConnected (parentEdges atts) :=
  fun u v => Relation.ReflTransGen.mono (fun _ _ h => deletedEdges_subset_parentEdges atts h)
    u v (isStronglyConnected_deletedEdges atts u v)

/-! ### 2. Denominator Monicity/Degree and Numerator Degree Bounds (`C1`) -/

lemma charPolyMatrix_eq_charmatrix {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) :
    charPolyMatrix A = Matrix.charmatrix A := by
  ext i j
  simp [charPolyMatrix, Matrix.charmatrix, Matrix.scalar_apply, Matrix.diagonal_apply]

lemma denomPoly_monic {n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R) :
    (denomPoly A).Monic := by
  rw [denomPoly, charPolyMatrix_eq_charmatrix]
  exact Matrix.charpoly_monic A

lemma denomPoly_natDegree {n : ℕ} {R : Type*} [CommRing R] [Nontrivial R]
    (A : Matrix (Fin n) (Fin n) R) :
    (denomPoly A).natDegree = n := by
  rw [denomPoly, charPolyMatrix_eq_charmatrix]
  change A.charpoly.natDegree = n
  rw [Matrix.charpoly_natDegree_eq_dim A, Fintype.card_fin]

/-- General numerator degree bound: if row `O` of `A` has no nonzero off-diagonal entries outside
column `B`, then `deg(N_{inV}) ≤ n - 3` for any `inV ∉ {O, B}`. -/
lemma numerPoly_coeff_eq_zero_of_row_only {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (O B inV : Fin n)
    (hOB : O ≠ B) (hOin : O ≠ inV) (hBin : B ≠ inV)
    (hrow : ∀ j : Fin n, j ≠ O → j ≠ B → A O j = 0)
    (d : ℕ) (hd : n - 2 ≤ d) :
    (numerPoly A O inV).coeff d = 0 := by
  rw [numerPoly, Matrix.adjugate_apply, Matrix.det_apply, Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro σ _
  rw [Units.smul_def, zsmul_eq_mul, Polynomial.coeff_intCast_mul]
  let M : Matrix (Fin n) (Fin n) (Polynomial R) :=
    (charPolyMatrix A).updateRow inV (Pi.single O 1)
  have hprod : (∏ j : Fin n, M (σ j) j).coeff d = 0 := by
    by_cases hp0 : (∏ j : Fin n, M (σ j) j) = 0
    · rw [hp0, Polynomial.coeff_zero]
    · have hne : ∀ j : Fin n, M (σ j) j ≠ 0 := fun j hj =>
        hp0 (Finset.prod_eq_zero (Finset.mem_univ j) hj)
      have hσO : σ O = inV := by
        have h1 := hne (σ.symm inV)
        simp only [Equiv.apply_symm_apply, M, Matrix.updateRow_self, Pi.single_apply] at h1
        have heq : σ.symm inV = O := by
          by_contra h
          exact h1 (if_neg h)
        have h2 := congrArg σ heq
        simpa using h2.symm
      have hσB : σ B = O := by
        have h1 := hne (σ.symm O)
        have hjneO : σ.symm O ≠ O := by
          intro h
          have : O = inV := by simpa [hσO] using congrArg σ h
          exact hOin this
        simp only [Equiv.apply_symm_apply, M, Matrix.updateRow_ne hOin, charPolyMatrix,
          Matrix.sub_apply, Matrix.diagonal_apply, Matrix.map_apply,
          if_neg (Ne.symm hjneO), zero_sub, neg_ne_zero] at h1
        have hA : A O (σ.symm O) ≠ 0 := fun h => h1 (by simp [h])
        have heq : σ.symm O = B := by
          by_contra h
          exact hA (hrow (σ.symm O) hjneO h)
        have h2 := congrArg σ heq
        simpa using h2.symm
      have hσin : σ inV ≠ inV := by
        intro h
        exact hOin (σ.injective (hσO.trans h.symm))
      have hdeg_le_one : ∀ j : Fin n, (M (σ j) j).natDegree ≤ 1 := by
        intro j
        by_cases hrow_in : σ j = inV
        · simp only [M, hrow_in, Matrix.updateRow_self, Pi.single_apply]
          split_ifs <;> simp
        · simp only [M, Matrix.updateRow_ne hrow_in, charPolyMatrix, Matrix.sub_apply,
            Matrix.diagonal_apply, Matrix.map_apply]
          split_ifs
          · exact le_trans (Polynomial.natDegree_sub_le _ _)
              (max_le Polynomial.natDegree_X_le (by simp))
          · simp
      have hdeg_zero : ∀ j ∈ ({O, B, inV} : Finset (Fin n)), (M (σ j) j).natDegree = 0 := by
        intro j hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl | rfl
        · simp [M, hσO, Matrix.updateRow_self]
        · simp [M, hσB, Matrix.updateRow_ne hOin, charPolyMatrix, hOB]
        · simp [M, charPolyMatrix, hσin]
      have hcard3 : ({O, B, inV} : Finset (Fin n)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hBin]
        · simp [hOB, hOin]
      have hn3 : 3 ≤ n := by
        have := Finset.card_le_univ ({O, B, inV} : Finset (Fin n))
        rw [hcard3, Fintype.card_fin] at this
        exact this
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      calc (∏ j : Fin n, M (σ j) j).natDegree
          ≤ ∑ j : Fin n, (M (σ j) j).natDegree := Polynomial.natDegree_prod_le _ _
        _ ≤ ∑ j : Fin n, if j ∈ ({O, B, inV} : Finset (Fin n)) then 0 else 1 := by
            apply Finset.sum_le_sum
            intro j _
            split_ifs with h
            · rw [hdeg_zero j h]
            · exact hdeg_le_one j
        _ = (Finset.univ \ ({O, B, inV} : Finset (Fin n))).card := by
            rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul,
              mul_one]
            congr 1
            ext j; simp
        _ = n - 3 := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
              Finset.card_univ, Fintype.card_fin, hcard3]
        _ < d := by omega
  rw [hprod, mul_zero]

lemma parentMatrix_row_O_only_B {k : ℕ} {R : Type*} [CommRing R]
    (atts : Fin k → Attachment) (rates : ParentParam k → R)
    (j : Fin (6 + k)) (hjO : j ≠ liftBase k 2) (hjB : j ≠ liftBase k 1) :
    parentMatrix atts rates (liftBase k 2) j = 0 := by
  simp only [parentMatrix, compartmentMatrix, if_neg (Ne.symm hjO), parentEdgeRate]
  have h1 : (∑ e : Fin 12,
      if j = liftBase k (baseSurvivingEdge e).1 ∧ liftBase k 2 = liftBase k (baseSurvivingEdge e).2
      then rates (Sum.inl e.castSucc.castSucc) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro e _
    split_ifs with h
    · exfalso
      have h2 := liftBase_injective k h.2
      have he1 : e = 1 := by
        fin_cases e <;> simp [baseSurvivingEdge] at h2 ⊢
      subst he1
      exact hjB h.1
    · rfl
  have h2 : (if j = liftBase k 0 ∧ liftBase k 2 = liftBase k 5
      then rates (Sum.inl 13) else 0) = 0 := by
    split_ifs with h
    · exfalso; exact (by decide : (2 : Fin 6) ≠ 5) (liftBase_injective k h.2)
    · rfl
  have h3 : (∑ w : Fin k,
      ((if j = liftBase k (atts w).src1 ∧ liftBase k 2 = extraVertex k w
        then rates (Sum.inr (w, 0)) else 0) +
       (if j = liftBase k (atts w).src2 ∧ liftBase k 2 = extraVertex k w
        then rates (Sum.inr (w, 1)) else 0) +
       (if j = extraVertex k w ∧ liftBase k 2 = liftBase k (retVertex (atts w).retIsV)
        then rates (Sum.inr (w, 2)) else 0))) = 0 := by
    apply Finset.sum_eq_zero
    intro w _
    have ha : liftBase k 2 ≠ extraVertex k w := liftBase_ne_extraVertex 2 w
    have hb : liftBase k 2 ≠ liftBase k (retVertex (atts w).retIsV) :=
      fun h => retVertex_ne_2 (atts w).retIsV (liftBase_injective k h).symm
    simp [ha, hb]
  rw [h1, h2, h3, add_zero, add_zero]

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
  have _ := hvalid
  dsimp only
  refine ⟨isLoopless_parentEdges atts, isLoopless_deletedEdges atts,
    isStronglyConnected_parentEdges atts, isStronglyConnected_deletedEdges atts,
    ?_, ?_, ?_, denomPoly_monic _, denomPoly_natDegree _, ?_, ?_⟩
  · simp [ParentParam]; omega
  · simp [CoeffSlot]; omega
  · simp [DeletedParam]; omega
  · intro d hd
    exact numerPoly_coeff_eq_zero_of_row_only _ (liftBase k 2) (liftBase k 1) (liftBase k 0)
      (fun h => (by decide : (2 : Fin 6) ≠ 1) (liftBase_injective k h))
      (fun h => (by decide : (2 : Fin 6) ≠ 0) (liftBase_injective k h))
      (fun h => (by decide : (1 : Fin 6) ≠ 0) (liftBase_injective k h))
      (parentMatrix_row_O_only_B atts _) d hd
  · intro d hd
    exact numerPoly_coeff_eq_zero_of_row_only _ (liftBase k 2) (liftBase k 1) (liftBase k 4)
      (fun h => (by decide : (2 : Fin 6) ≠ 1) (liftBase_injective k h))
      (fun h => (by decide : (2 : Fin 6) ≠ 4) (liftBase_injective k h))
      (fun h => (by decide : (1 : Fin 6) ≠ 4) (liftBase_injective k h))
      (parentMatrix_row_O_only_B atts _) d hd

/-! ### 3. Reduction of `t ∣ det J_F` to Vanishing at `t = 0` and Directional Dual Numbers -/

/-- Bijection `ParentParam k ≃ Option (DeletedParam k)` isolating `t = Sum.inl 13` as `none`. -/
def parentParamEquivOption (k : ℕ) : ParentParam k ≃ Option (DeletedParam k) where
  toFun
    | Sum.inl j => if h : j.val < 13 then some (Sum.inl ⟨j.val, h⟩) else none
    | Sum.inr x => some (Sum.inr x)
  invFun
    | none => Sum.inl 13
    | some (Sum.inl j) => Sum.inl j.castSucc
    | some (Sum.inr x) => Sum.inr x
  left_inv p := by
    cases p with
    | inl j =>
      by_cases h : j.val < 13
      · simp [h]
      · have hj : j = 13 := Fin.ext (by omega)
        simp [hj]
    | inr x => rfl
  right_inv o := by
    cases o with
    | none => simp
    | some d =>
      cases d with
      | inl j => simp [j.isLt]
      | inr x => rfl

/-- Specialize the dividing edge `t = Sum.inl 13` to `0` in `ℚ[ParentParam k] →+* ℚ[DeletedParam k]`. -/
noncomputable def evalZeroT (k : ℕ) :
    MvPolynomial (ParentParam k) ℚ →+* MvPolynomial (DeletedParam k) ℚ :=
  MvPolynomial.eval₂Hom MvPolynomial.C (extendDeletedRates MvPolynomial.X)

lemma X_t_dvd_iff_evalZeroT_eq_zero {k : ℕ} (p : MvPolynomial (ParentParam k) ℚ) :
    MvPolynomial.X (Sum.inl (13 : Fin 14)) ∣ p ↔ evalZeroT k p = 0 := by
  let e := (MvPolynomial.renameEquiv ℚ (parentParamEquivOption k)).trans
    (MvPolynomial.optionEquivLeft ℚ (DeletedParam k))
  have he_t : e (MvPolynomial.X (Sum.inl (13 : Fin 14))) = Polynomial.X := by
    simp [e, parentParamEquivOption]
  have he_eval0 : ∀ q : MvPolynomial (ParentParam k) ℚ, (e q).eval 0 = evalZeroT k q := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c => simp [e, evalZeroT]
    | add a b ha hb => simp [ha, hb]
    | mul_X a x ha =>
      simp only [map_mul, Polynomial.eval_mul, ha]
      congr 1
      cases x with
      | inr y => simp [e, parentParamEquivOption, evalZeroT, extendDeletedRates]
      | inl j =>
        by_cases hj : j.val < 13
        · simp [e, parentParamEquivOption, evalZeroT, extendDeletedRates, hj]
        · simp [e, parentParamEquivOption, evalZeroT, extendDeletedRates, hj]
  constructor
  · rintro ⟨q, rfl⟩
    simp [evalZeroT, extendDeletedRates]
  · intro h0
    have hX : Polynomial.X ∣ e p := by
      rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero, he_eval0, h0]
    rcases hX with ⟨q, hq⟩
    refine ⟨e.symm q, ?_⟩
    apply e.injective
    rw [map_mul, he_t, e.apply_symm_apply, hq]

/-- Directional dual-number evaluation at `t = 0` along velocity `v : ParentParam k → K`. -/
noncomputable def dualDirHom {k : ℕ}
    (v : ParentParam k → RatFuncField (DeletedParam k) ℚ) :
    MvPolynomial (ParentParam k) ℚ →+* DualNumber (RatFuncField (DeletedParam k) ℚ) :=
  let φ := (algebraMap (MvPolynomial (DeletedParam k) ℚ) (RatFuncField (DeletedParam k) ℚ)).comp
    (evalZeroT k)
  MvPolynomial.eval₂Hom
    ((TrivSqZeroExt.inlHom _ _).comp (algebraMap ℚ (RatFuncField (DeletedParam k) ℚ)))
    (fun p => TrivSqZeroExt.inl (φ (MvPolynomial.X p)) + TrivSqZeroExt.inr (v p))

lemma dualDirHom_fst_snd {k : ℕ}
    (v : ParentParam k → RatFuncField (DeletedParam k) ℚ)
    (f : MvPolynomial (ParentParam k) ℚ) :
    let φ := (algebraMap (MvPolynomial (DeletedParam k) ℚ) (RatFuncField (DeletedParam k) ℚ)).comp
      (evalZeroT k)
    (dualDirHom v f).fst = φ f ∧
    (dualDirHom v f).snd = ∑ p : ParentParam k, φ (MvPolynomial.pderiv p f) * v p := by
  intro φ
  induction f using MvPolynomial.induction_on with
  | C c =>
    have hC : φ (MvPolynomial.C c) = algebraMap ℚ (RatFuncField (DeletedParam k) ℚ) c := by
      simp [φ, evalZeroT]
    simp [dualDirHom, hC]
  | add f g hf hg =>
    simp only [map_add, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, hf.1, hf.2, hg.1, hg.2,
      add_mul, Finset.sum_add_distrib, and_self]
  | mul_X f q hf =>
    simp only [map_mul, TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, hf.1, hf.2]
    have hq : dualDirHom v (MvPolynomial.X q) =
        TrivSqZeroExt.inl (φ (MvPolynomial.X q)) + TrivSqZeroExt.inr (v q) := by
      simp [dualDirHom, φ]
    rw [hq]
    constructor
    · simp
    · simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero,
        TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
        smul_eq_mul, op_smul_eq_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, map_add,
        map_mul, add_mul, Finset.sum_add_distrib]
      have hsingle : (∑ p : ParentParam k,
          φ f * φ (Pi.single (M := fun _ => MvPolynomial (ParentParam k) ℚ) p 1 q) * v p) =
          φ f * v q := by
        rw [Finset.sum_eq_single q]
        · simp [Pi.single_eq_same]
        · intro p _ hpq; simp [Pi.single_eq_of_ne (Ne.symm hpq)]
        · intro h; exact (h (Finset.mem_univ q)).elim
      have hterm1 : (∑ p : ParentParam k, φ (MvPolynomial.pderiv p f) * φ (MvPolynomial.X q) * v p) =
          (∑ p : ParentParam k, φ (MvPolynomial.pderiv p f) * v p) * φ (MvPolynomial.X q) := by
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro p _; ring
      rw [hterm1, hsingle, add_comm]

/-- Commutator perturbation `C = X A₀ - A₀ X` leaves every coordinate of `coeffMapAt` stationary
to first order in `DualNumber K` when row `O` and columns `U, V` of `X` vanish. -/
lemma commutator_dual_stationary {k : ℕ} {K : Type*} [CommRing K]
    (A₀ X : Matrix (Fin (6 + k)) (Fin (6 + k)) K)
    (hXO : ∀ j, X (liftBase k 2) j = 0)
    (hXU : ∀ i, X i (liftBase k 0) = 0)
    (hXV : ∀ i, X i (liftBase k 4) = 0) :
    let C := X * A₀ - A₀ * X
    let Aε : Matrix (Fin (6 + k)) (Fin (6 + k)) (DualNumber K) :=
      fun i j => TrivSqZeroExt.inl (A₀ i j) + TrivSqZeroExt.inr (C i j)
    ∀ s : CoeffSlot k, (coeffMapAt Aε s).snd = 0 := by
  intro C Aε s
  let inrK : K → DualNumber K := TrivSqZeroExt.inr
  let U : Matrix (Fin (6 + k)) (Fin (6 + k)) (DualNumber K) := 1 + X.map inrK
  let V : Matrix (Fin (6 + k)) (Fin (6 + k)) (DualNumber K) := 1 - X.map inrK
  have hXX : X.map inrK * X.map inrK = 0 := by
    apply Matrix.ext; intro i j
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.zero_apply, inrK,
      TrivSqZeroExt.inr_mul_inr, Finset.sum_const_zero]
  have hUV : U * V = 1 := by
    simp only [U, V, Matrix.mul_sub, Matrix.add_mul, one_mul, mul_one, hXX, add_zero, sub_zero,
      add_sub_cancel_right]
  have hVU : V * U = 1 := by
    simp only [U, V, Matrix.mul_add, Matrix.sub_mul, one_mul, mul_one, hXX, sub_zero,
      sub_add_cancel]
  have hAε_conj : Aε = U * A₀.map (TrivSqZeroExt.inlHom K K) * V := by
    have hmul : (U * A₀.map (TrivSqZeroExt.inlHom K K) * V) =
        A₀.map (TrivSqZeroExt.inlHom K K) +
          X.map inrK * A₀.map (TrivSqZeroExt.inlHom K K) -
          A₀.map (TrivSqZeroExt.inlHom K K) * X.map inrK := by
      have hXAX : X.map inrK * A₀.map (TrivSqZeroExt.inlHom K K) * X.map inrK = 0 := by
        apply Matrix.ext; intro a b
        simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.zero_apply, inrK,
          TrivSqZeroExt.inlHom_apply, Finset.sum_mul]
        apply Finset.sum_eq_zero; intro p _
        apply Finset.sum_eq_zero; intro q _
        rw [TrivSqZeroExt.inr_mul_inl, TrivSqZeroExt.inr_mul_inr]
      simp [U, V, mul_sub, add_mul, sub_mul, Matrix.mul_assoc, hXAX]
    rw [hmul]
    apply Matrix.ext; intro i j
    apply TrivSqZeroExt.ext
    · simp [Aε, C, inrK, Matrix.mul_apply, TrivSqZeroExt.fst_sum]
    · simp only [Aε, C, inrK, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply,
        TrivSqZeroExt.inlHom_apply, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_sub,
        TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, TrivSqZeroExt.snd_sum,
        TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
        smul_eq_mul, op_smul_eq_mul, zero_mul, mul_zero, add_zero, zero_add]
  let UP : Matrix (Fin (6 + k)) (Fin (6 + k)) (Polynomial (DualNumber K)) :=
    Polynomial.C.mapMatrix U
  let VP : Matrix (Fin (6 + k)) (Fin (6 + k)) (Polynomial (DualNumber K)) :=
    Polynomial.C.mapMatrix V
  have hUPVP : UP * VP = 1 := by
    simp only [UP, VP, ← map_mul, hUV, map_one]
  have hVPUP : VP * UP = 1 := by
    simp only [UP, VP, ← map_mul, hVU, map_one]
  have hchar_conj : charPolyMatrix Aε =
      UP * charPolyMatrix (A₀.map (TrivSqZeroExt.inlHom K K)) * VP := by
    have hdiag : UP * Matrix.diagonal (fun _ : Fin (6 + k) => (Polynomial.X : Polynomial (DualNumber K))) * VP =
        Matrix.diagonal (fun _ : Fin (6 + k) => (Polynomial.X : Polynomial (DualNumber K))) := by
      have hcomm : UP * Matrix.diagonal (fun _ : Fin (6 + k) => (Polynomial.X : Polynomial (DualNumber K))) =
          (Polynomial.X : Polynomial (DualNumber K)) • UP := by
        apply Matrix.ext; intro i j
        simp only [Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul]
        exact mul_comm (UP i j) Polynomial.X
      rw [hcomm, Matrix.smul_mul, hUPVP]
      apply Matrix.ext; intro i j
      simp only [Matrix.smul_apply, Matrix.diagonal_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs <;> simp
    have hmapA : Aε.map Polynomial.C =
        UP * (A₀.map (TrivSqZeroExt.inlHom K K)).map Polynomial.C * VP := by
      change Polynomial.C.mapMatrix Aε =
        UP * Polynomial.C.mapMatrix (A₀.map (TrivSqZeroExt.inlHom K K)) * VP
      rw [hAε_conj, map_mul, map_mul]
    have h1 : UP * charPolyMatrix (A₀.map (TrivSqZeroExt.inlHom K K)) =
        UP * Matrix.diagonal (fun _ : Fin (6 + k) => (Polynomial.X : Polynomial (DualNumber K))) -
          UP * (A₀.map (TrivSqZeroExt.inlHom K K)).map Polynomial.C :=
      Matrix.mul_sub UP _ _
    have h2 : (UP * Matrix.diagonal (fun _ : Fin (6 + k) => (Polynomial.X : Polynomial (DualNumber K))) -
          UP * (A₀.map (TrivSqZeroExt.inlHom K K)).map Polynomial.C) * VP =
        UP * Matrix.diagonal (fun _ : Fin (6 + k) => (Polynomial.X : Polynomial (DualNumber K))) * VP -
          UP * (A₀.map (TrivSqZeroExt.inlHom K K)).map Polynomial.C * VP :=
      Matrix.sub_mul _ _ VP
    rw [h1, h2, hdiag, ← hmapA]
    rfl
  have hdet_inv : UP.det * VP.det = 1 := by
    rw [← Matrix.det_mul, hUPVP, Matrix.det_one]
  have hchar_inl : charPolyMatrix (A₀.map (TrivSqZeroExt.inlHom K K)) =
      (Polynomial.mapRingHom (TrivSqZeroExt.inlHom K K)).mapMatrix (charPolyMatrix A₀) := by
    apply Matrix.ext; intro i j
    simp only [charPolyMatrix, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply,
      Matrix.diagonal_apply, Polynomial.coe_mapRingHom, Polynomial.map_sub, Polynomial.map_C]
    split_ifs <;> simp
  have hD_eq : denomPoly Aε = (denomPoly A₀).map (TrivSqZeroExt.inlHom K K) := by
    rw [denomPoly, hchar_conj, Matrix.det_mul, Matrix.det_mul, mul_right_comm, hdet_inv, one_mul,
      hchar_inl, ← RingHom.map_det]
    rfl
  have hN_eq : ∀ inV : Fin (6 + k), (∀ i, X i inV = 0) →
      numerPoly Aε (liftBase k 2) inV =
        (numerPoly A₀ (liftBase k 2) inV).map (TrivSqZeroExt.inlHom K K) := by
    intro inV hXinV
    have hmul_smul_mat : ∀ (c : Polynomial (DualNumber K))
        (M N : Matrix (Fin (6 + k)) (Fin (6 + k)) (Polynomial (DualNumber K))),
        M * (c • N) = c • (M * N) := by
      intro c M N
      apply Matrix.ext; intro i j
      simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro l _; ring
    have hUP_adj : UP.adjugate = UP.det • VP := by
      calc UP.adjugate = (VP * UP) * UP.adjugate := by rw [hVPUP, one_mul]
        _ = VP * (UP * UP.adjugate) := Matrix.mul_assoc _ _ _
        _ = VP * (UP.det • 1) := by rw [Matrix.mul_adjugate]
        _ = UP.det • VP := by rw [hmul_smul_mat, mul_one]
    have hVP_adj : VP.adjugate = VP.det • UP := by
      calc VP.adjugate = (UP * VP) * VP.adjugate := by rw [hUPVP, one_mul]
        _ = UP * (VP * VP.adjugate) := Matrix.mul_assoc _ _ _
        _ = UP * (VP.det • 1) := by rw [Matrix.mul_adjugate]
        _ = VP.det • UP := by rw [hmul_smul_mat, mul_one]
    have hadj : (charPolyMatrix Aε).adjugate =
        UP * (charPolyMatrix (A₀.map (TrivSqZeroExt.inlHom K K))).adjugate * VP := by
      rw [hchar_conj, Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib, hUP_adj, hVP_adj]
      rw [Matrix.smul_mul, hmul_smul_mat, hmul_smul_mat, smul_smul, mul_comm VP.det UP.det,
        hdet_inv, one_smul, Matrix.mul_assoc]
    have hrowO : ∀ j, UP (liftBase k 2) j = if liftBase k 2 = j then 1 else 0 := by
      intro j; simp [UP, U, inrK, Matrix.one_apply, hXO j]
    have hcolIn : ∀ i, VP i inV = if i = inV then 1 else 0 := by
      intro i; simp [VP, V, inrK, Matrix.one_apply, hXinV i]
    rw [numerPoly, hadj]
    simp only [Matrix.mul_apply, hrowO, hcolIn, ite_mul, one_mul, zero_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    rw [hchar_inl, ← RingHom.map_adjugate]
    rfl
  cases s with
  | inl d =>
    simp only [coeffMapAt, hD_eq, Polynomial.coeff_map, TrivSqZeroExt.inlHom_apply,
      TrivSqZeroExt.snd_inl]
  | inr s' =>
    cases s' with
    | inl d =>
      simp only [coeffMapAt, hN_eq (liftBase k 0) hXU, Polynomial.coeff_map,
        TrivSqZeroExt.inlHom_apply, TrivSqZeroExt.snd_inl]
    | inr d =>
      simp only [coeffMapAt, hN_eq (liftBase k 4) hXV, Polynomial.coeff_map,
        TrivSqZeroExt.inlHom_apply, TrivSqZeroExt.snd_inl]

/-! ### 4. Directed Spanning In-Tree Observability (Injectivity of `X ↦ X A₀ - A₀ X`) -/

/-- Observability matrix `Obs(A)` whose `r`-th row is `e_O^T A^r`. -/
def obsMatrix {k : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (6 + k)) (Fin (6 + k)) R) : Matrix (Fin (6 + k)) (Fin (6 + k)) R :=
  fun r j => (A ^ r.val) (liftBase k 2) j

/-- Rational specialization retaining a directed spanning in-tree toward `O` with distinct rates. -/
def treeSpecRates (k : ℕ) : DeletedParam k → ℚ
  | Sum.inl 0 => 2
  | Sum.inl 1 => 1
  | Sum.inl 4 => 5
  | Sum.inl 5 => 3
  | Sum.inl 7 => 4
  | Sum.inl _ => 0
  | Sum.inr (w, 2) => (6 + w.val : ℚ)
  | Sum.inr _ => 0

/-- Distinct nonnegative decay rates `λ_z` on the directed spanning in-tree toward `O = 2`. -/
def treeLambda (k : ℕ) (z : Fin (6 + k)) : ℚ :=
  if z.val = 2 then 0
  else if z.val = 1 then 1
  else if z.val = 0 then 2
  else if z.val = 4 then 3
  else if z.val = 5 then 4
  else if z.val = 3 then 5
  else (z.val : ℚ)

lemma treeLambda_injective (k : ℕ) : Function.Injective (treeLambda k) := by
  have hval_nat : ∀ z : Fin (6 + k), ∃ m : ℕ, treeLambda k z = (m : ℚ) ∧
      (z.val < 6 → m < 6) ∧ (6 ≤ z.val → m = z.val) := by
    intro z
    by_cases hz : z.val < 6
    · have : z.val = 0 ∨ z.val = 1 ∨ z.val = 2 ∨ z.val = 3 ∨ z.val = 4 ∨ z.val = 5 := by omega
      rcases this with h | h | h | h | h | h
      · exact ⟨2, by simp [treeLambda, h], fun _ => by omega, fun _ => by omega⟩
      · exact ⟨1, by simp [treeLambda, h], fun _ => by omega, fun _ => by omega⟩
      · exact ⟨0, by simp [treeLambda, h], fun _ => by omega, fun _ => by omega⟩
      · exact ⟨5, by simp [treeLambda, h], fun _ => by omega, fun _ => by omega⟩
      · exact ⟨3, by simp [treeLambda, h], fun _ => by omega, fun _ => by omega⟩
      · exact ⟨4, by simp [treeLambda, h], fun _ => by omega, fun _ => by omega⟩
    · refine ⟨z.val, ?_, fun h => (hz h).elim, fun _ => rfl⟩
      have h0 : z.val ≠ 0 := by omega
      have h1 : z.val ≠ 1 := by omega
      have h2 : z.val ≠ 2 := by omega
      have h3 : z.val ≠ 3 := by omega
      have h4 : z.val ≠ 4 := by omega
      have h5 : z.val ≠ 5 := by omega
      simp [treeLambda, h0, h1, h2, h3, h4, h5]
  intro x y h
  rcases hval_nat x with ⟨mx, hmx, hmx_lt, hmx_ge⟩
  rcases hval_nat y with ⟨my, hmy, hmy_lt, hmy_ge⟩
  have hmeq : mx = my := Nat.cast_injective (hmx.symm.trans (h.trans hmy))
  by_cases hx : x.val < 6
  · by_cases hy : y.val < 6
    · have hx' : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 ∨ x.val = 3 ∨ x.val = 4 ∨ x.val = 5 := by omega
      have hy' : y.val = 0 ∨ y.val = 1 ∨ y.val = 2 ∨ y.val = 3 ∨ y.val = 4 ∨ y.val = 5 := by omega
      rcases hx' with hx0 | hx0 | hx0 | hx0 | hx0 | hx0 <;>
        rcases hy' with hy0 | hy0 | hy0 | hy0 | hy0 | hy0 <;>
        simp [treeLambda, hx0, hy0] at h <;>
        first | exact Fin.ext (by omega) | norm_num at h
    · exfalso; have := hmx_lt hx; have := hmy_ge (by omega); omega
  · by_cases hy : y.val < 6
    · exfalso; have := hmy_lt hy; have := hmx_ge (by omega); omega
    · exact Fin.ext (by have := hmx_ge (by omega); have := hmy_ge (by omega); omega)

/-- Explicit matrix whose column `z` is an eigenvector of `A_tree` with eigenvalue `-treeLambda k z`
and nonzero `O`-entry. -/
def treeEigMat {k : ℕ} (atts : Fin k → Attachment) : Matrix (Fin (6 + k)) (Fin (6 + k)) ℚ :=
  fun i z =>
    if z.val = 2 then
      if i.val = 2 then 1 else 0
    else if z.val = 1 then
      if i.val = 1 then 1 else if i.val = 2 then -1 else 0
    else if z.val = 0 then
      if i.val = 0 then 1 else if i.val = 1 then -2 else if i.val = 2 then 1 else 0
    else if z.val = 4 then
      if i.val = 4 then 1 else if i.val = 1 then -(3 : ℚ) / 2 else if i.val = 2 then (1 : ℚ) / 2
      else 0
    else if z.val = 5 then
      if i.val = 5 then 1 else if i.val = 1 then -(4 : ℚ) / 3 else if i.val = 2 then (1 : ℚ) / 3
      else 0
    else if z.val = 3 then
      if i.val = 3 then 1 else if i.val = 4 then -(5 : ℚ) / 2 else if i.val = 1 then (15 : ℚ) / 8
      else if i.val = 2 then -(3 : ℚ) / 8 else 0
    else if hz : 6 ≤ z.val then
      let w : Fin k := ⟨z.val - 6, by omega⟩
      let lv : ℚ := if (atts w).retIsV then 3 else 2
      let vIdx : ℕ := if (atts w).retIsV then 4 else 0
      let lz : ℚ := (z.val : ℚ)
      if i = z then 1
      else if i.val = vIdx then lz / (lv - lz)
      else if i.val = 1 then (lz * lv) / ((lv - lz) * (1 - lz))
      else if i.val = 2 then -lv / ((lv - lz) * (1 - lz))
      else 0
    else 0

lemma treeEigMat_O_ne_zero {k : ℕ} (atts : Fin k → Attachment) (z : Fin (6 + k)) :
    treeEigMat atts (liftBase k 2) z ≠ 0 := by
  simp only [treeEigMat, liftBase, Fin.val_castAdd, Fin.val_two]
  by_cases hz2 : z.val = 2
  · simp [hz2]
  by_cases hz1 : z.val = 1
  · simp [hz1]
  by_cases hz0 : z.val = 0
  · simp [hz0]
  by_cases hz4 : z.val = 4
  · simp [hz4]
  by_cases hz5 : z.val = 5
  · simp [hz5]
  by_cases hz3 : z.val = 3
  · simp [hz3]
  have hz6 : 6 ≤ z.val := by omega
  have hne : Fin.castAdd k (2 : Fin 6) ≠ z := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  have hge6 : (6 : ℚ) ≤ (z.val : ℚ) := by exact_mod_cast hz6
  simp only [hz2, hz1, hz0, hz4, hz5, hz3, hz6, ↓reduceIte, ↓reduceDIte, hne]
  cases hret : (atts ⟨z.val - 6, by omega⟩).retIsV <;> simp only [hret, Bool.false_eq_true, ↓reduceIte]
  · simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
    apply div_ne_zero (by norm_num)
    apply mul_ne_zero <;> linarith
  · simp only [show (2 : ℕ) ≠ 4 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
    apply div_ne_zero (by norm_num)
    apply mul_ne_zero <;> linarith

lemma treeSpec_edgeRate {k : ℕ} (atts : Fin k → Attachment) (u v : Fin (6 + k)) :
    parentEdgeRate atts (extendDeletedRates (treeSpecRates k)) u v =
      if u.val = 0 ∧ v.val = 1 then 2
      else if u.val = 1 ∧ v.val = 2 then 1
      else if u.val = 3 ∧ v.val = 4 then 5
      else if u.val = 4 ∧ v.val = 1 then 3
      else if u.val = 5 ∧ v.val = 1 then 4
      else if hu : 6 ≤ u.val then
        let w : Fin k := ⟨u.val - 6, by omega⟩
        if v.val = (if (atts w).retIsV then 4 else 0) then (u.val : ℚ) else 0
      else 0 := by
  unfold parentEdgeRate
  have ht0 : (if u = liftBase k 0 ∧ v = liftBase k 5
      then extendDeletedRates (treeSpecRates k) (Sum.inl 13) else 0) = 0 := by
    simp [extendDeletedRates]
  have hbase : (∑ e : Fin 12,
      if u = liftBase k (baseSurvivingEdge e).1 ∧ v = liftBase k (baseSurvivingEdge e).2
      then extendDeletedRates (treeSpecRates k) (Sum.inl e.castSucc.castSucc) else 0) =
      (if u.val = 0 ∧ v.val = 1 then 2
       else if u.val = 1 ∧ v.val = 2 then 1
       else if u.val = 3 ∧ v.val = 4 then 5
       else if u.val = 4 ∧ v.val = 1 then 3
       else if u.val = 5 ∧ v.val = 1 then 4
       else 0) := by
    have hval : ∀ e : Fin 12,
        extendDeletedRates (treeSpecRates k) (Sum.inl e.castSucc.castSucc) =
          match e.val with
          | 0 => 2 | 1 => 1 | 4 => 5 | 5 => 3 | 7 => 4 | _ => 0 := by
      intro e; fin_cases e <;> rfl
    have hsum12 : ∀ f : Fin 12 → ℚ, ∑ e : Fin 12, f e =
        f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 + (f 10 + f 11)))))))))) := by
      intro f
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
      rfl
    rw [hsum12]
    have hlb : ∀ (x : Fin (6 + k)) (a : Fin 6), x = liftBase k a ↔ x.val = a.val := fun x a => by
      simp [Fin.ext_iff, liftBase]
    have hb : baseSurvivingEdge 0 = (0, 1) ∧ baseSurvivingEdge 1 = (1, 2) ∧
        baseSurvivingEdge 2 = (2, 0) ∧ baseSurvivingEdge 3 = (2, 3) ∧
        baseSurvivingEdge 4 = (3, 4) ∧ baseSurvivingEdge 5 = (4, 1) ∧
        baseSurvivingEdge 6 = (3, 5) ∧ baseSurvivingEdge 7 = (5, 1) ∧
        baseSurvivingEdge 8 = (4, 0) ∧ baseSurvivingEdge 9 = (2, 4) ∧
        baseSurvivingEdge 10 = (2, 1) ∧ baseSurvivingEdge 11 = (0, 3) :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hv : extendDeletedRates (treeSpecRates k) (Sum.inl (0 : Fin 12).castSucc.castSucc) = 2 ∧
        extendDeletedRates (treeSpecRates k) (Sum.inl (1 : Fin 12).castSucc.castSucc) = 1 ∧
        extendDeletedRates (treeSpecRates k) (Sum.inl (2 : Fin 12).castSucc.castSucc) = 0 ∧
        extendDeletedRates (treeSpecRates k) (Sum.inl (3 : Fin 12).castSucc.castSucc) = 0 ∧
        extendDeletedRates (treeSpecRates k) (Sum.inl (4 : Fin 12).castSucc.castSucc) = 5 ∧
        extendDeletedRates (treeSpecRates k) (Sum.inl (5 : Fin 12).castSucc.castSucc) = 3 ∧
        extendDeletedRates (treeSpecRates k) (Sum.inl (6 : Fin 12).castSucc.castSucc) = 0 ∧
        extendDeletedRates (treeSpecRates k) (Sum.inl (7 : Fin 12).castSucc.castSucc) = 4 ∧
        extendDeletedRates (treeSpecRates k) (Sum.inl (8 : Fin 12).castSucc.castSucc) = 0 ∧
        extendDeletedRates (treeSpecRates k) (Sum.inl (9 : Fin 12).castSucc.castSucc) = 0 ∧
        extendDeletedRates (treeSpecRates k) (Sum.inl (10 : Fin 12).castSucc.castSucc) = 0 ∧
        extendDeletedRates (treeSpecRates k) (Sum.inl (11 : Fin 12).castSucc.castSucc) = 0 :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hvals : (0 : Fin 6).val = 0 ∧ (1 : Fin 6).val = 1 ∧ (2 : Fin 6).val = 2 ∧
        (3 : Fin 6).val = 3 ∧ (4 : Fin 6).val = 4 ∧ (5 : Fin 6).val = 5 :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1,
      hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.1,
      hb.2.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.2,
      hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1,
      hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2.1,
      hv.2.2.2.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2.2.2]
    dsimp only
    simp only [hlb, hvals.1, hvals.2.1, hvals.2.2.1, hvals.2.2.2.1, hvals.2.2.2.2.1,
      hvals.2.2.2.2.2, ite_self, add_zero, zero_add]
    by_cases h0 : u.val = 0 ∧ v.val = 1
    · have h1 : ¬(u.val = 1 ∧ v.val = 2) := by omega
      have h3 : ¬(u.val = 3 ∧ v.val = 4) := by omega
      have h4 : ¬(u.val = 4 ∧ v.val = 1) := by omega
      have h5 : ¬(u.val = 5 ∧ v.val = 1) := by omega
      simp [h0, h1, h3, h4, h5]
    · by_cases h1 : u.val = 1 ∧ v.val = 2
      · have h3 : ¬(u.val = 3 ∧ v.val = 4) := by omega
        have h4 : ¬(u.val = 4 ∧ v.val = 1) := by omega
        have h5 : ¬(u.val = 5 ∧ v.val = 1) := by omega
        simp [h0, h1, h3, h4, h5]
      · by_cases h3 : u.val = 3 ∧ v.val = 4
        · have h4 : ¬(u.val = 4 ∧ v.val = 1) := by omega
          have h5 : ¬(u.val = 5 ∧ v.val = 1) := by omega
          simp [h0, h1, h3, h4, h5]
        · by_cases h4 : u.val = 4 ∧ v.val = 1
          · have h5 : ¬(u.val = 5 ∧ v.val = 1) := by omega
            simp [h0, h1, h3, h4, h5]
          · by_cases h5 : u.val = 5 ∧ v.val = 1
            · simp [h0, h1, h3, h4, h5]
            · simp [h0, h1, h3, h4, h5]
  have hextra : (∑ w : Fin k,
      ((if u = liftBase k (atts w).src1 ∧ v = extraVertex k w
        then extendDeletedRates (treeSpecRates k) (Sum.inr (w, 0)) else 0) +
       (if u = liftBase k (atts w).src2 ∧ v = extraVertex k w
        then extendDeletedRates (treeSpecRates k) (Sum.inr (w, 1)) else 0) +
       (if u = extraVertex k w ∧ v = liftBase k (retVertex (atts w).retIsV)
        then extendDeletedRates (treeSpecRates k) (Sum.inr (w, 2)) else 0))) =
      (if hu : 6 ≤ u.val then
        let w : Fin k := ⟨u.val - 6, by omega⟩
        if v.val = (if (atts w).retIsV then 4 else 0) then (u.val : ℚ) else 0
      else 0) := by
    simp only [extendDeletedRates, treeSpecRates, ite_self, zero_add]
    by_cases hu : 6 ≤ u.val
    · simp only [hu, ↓reduceDIte]
      let w₀ : Fin k := ⟨u.val - 6, by omega⟩
      rw [Finset.sum_eq_single w₀]
      · have huw : u = extraVertex k w₀ := Fin.ext (by simp [extraVertex, w₀]; omega)
        have hval : (6 + w₀.val : ℚ) = (u.val : ℚ) := by
          have : 6 + w₀.val = u.val := by simp [w₀]; omega
          exact_mod_cast this
        have hv_iff : v = liftBase k (retVertex (atts w₀).retIsV) ↔
            v.val = (if (atts w₀).retIsV then 4 else 0) := by
          rw [Fin.ext_iff, liftBase, Fin.val_castAdd, retVertex]
          cases (atts w₀).retIsV <;> rfl
        have hcond : (u = extraVertex k w₀ ∧ v = liftBase k (retVertex (atts w₀).retIsV)) ↔
            (v.val = (if (atts w₀).retIsV then 4 else 0)) := by
          simp [huw, hv_iff]
        rw [if_congr hcond rfl rfl]
        split_ifs <;> first | rfl | exact hval
      · intro w _ hne
        have : u ≠ extraVertex k w := by
          intro h; apply hne; apply Fin.ext
          have := congrArg Fin.val h; simp [extraVertex, w₀] at this ⊢; omega
        simp [this]
      · intro h; exact (h (Finset.mem_univ w₀)).elim
    · simp only [hu, ↓reduceDIte]
      apply Finset.sum_eq_zero; intro w _
      have : u ≠ extraVertex k w := by
        intro h; have := congrArg Fin.val h; simp [extraVertex] at this; omega
      simp [this]
  rw [ht0, add_zero, hbase, hextra]
  by_cases hu : 6 ≤ u.val
  · have h0 : ¬(u.val = 0 ∧ v.val = 1) := by omega
    have h1 : ¬(u.val = 1 ∧ v.val = 2) := by omega
    have h3 : ¬(u.val = 3 ∧ v.val = 4) := by omega
    have h4 : ¬(u.val = 4 ∧ v.val = 1) := by omega
    have h5 : ¬(u.val = 5 ∧ v.val = 1) := by omega
    simp only [h0, h1, h3, h4, h5, ↓reduceIte, hu, ↓reduceDIte, zero_add]
  · simp only [hu, ↓reduceDIte, add_zero]

lemma deletedMatrix_treeSpec {k : ℕ} (atts : Fin k → Attachment) (i j : Fin (6 + k)) :
    deletedMatrix atts (treeSpecRates k) i j =
      if j.val = 2 then 0
      else if j.val = 1 then (if i.val = 1 then -1 else if i.val = 2 then 1 else 0)
      else if j.val = 0 then (if i.val = 0 then -2 else if i.val = 1 then 2 else 0)
      else if j.val = 4 then (if i.val = 4 then -3 else if i.val = 1 then 3 else 0)
      else if j.val = 5 then (if i.val = 5 then -4 else if i.val = 1 then 4 else 0)
      else if j.val = 3 then (if i.val = 3 then -5 else if i.val = 4 then 5 else 0)
      else if hj : 6 ≤ j.val then
        let w : Fin k := ⟨j.val - 6, by omega⟩
        let vIdx : ℕ := if (atts w).retIsV then 4 else 0
        if i = j then -(j.val : ℚ)
        else if i.val = vIdx then (j.val : ℚ)
        else 0
      else 0 := by
  have hleak : parentLeakRate (extendDeletedRates (treeSpecRates k)) j = 0 := by
    simp [parentLeakRate, extendDeletedRates, treeSpecRates]
  simp only [deletedMatrix, parentMatrix, compartmentMatrix, hleak, neg_zero, zero_sub]
  have hsum_single : ∀ (target : Fin (6 + k)) (val : ℚ), target ≠ j →
      (∀ l : Fin (6 + k), parentEdgeRate atts (extendDeletedRates (treeSpecRates k)) j l =
        if l = target then val else 0) →
      -(∑ l ∈ Finset.univ.erase j, parentEdgeRate atts (extendDeletedRates (treeSpecRates k)) j l) =
        -val := by
    intro target val htj hfn
    rw [Finset.sum_congr rfl (fun l _ => hfn l)]
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_erase.mpr ⟨htj, Finset.mem_univ target⟩)]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl]
    by_cases hj2 : i.val = 2
    · rw [if_pos hj2]
      have hz : ∑ l ∈ Finset.univ.erase i,
          parentEdgeRate atts (extendDeletedRates (treeSpecRates k)) i l = 0 := by
        apply Finset.sum_eq_zero; intro l _
        rw [treeSpec_edgeRate]; simp [hj2]
      rw [hz, neg_zero]
    · by_cases hj1 : i.val = 1
      · simp only [hj2, hj1, ↓reduceIte]
        apply hsum_single (liftBase k 2) 1 (fun h => by have := congrArg Fin.val h; simp [liftBase] at this; omega)
        intro l; rw [treeSpec_edgeRate]; simp only [hj1, show (1 : ℕ) ≠ 0 by decide,
          show (1 : ℕ) ≠ 3 by decide, show (1 : ℕ) ≠ 4 by decide, show (1 : ℕ) ≠ 5 by decide,
          show ¬(6 ≤ (1 : ℕ)) by decide, true_and, false_and, ↓reduceIte, ↓reduceDIte]
        have : l = liftBase k 2 ↔ l.val = 2 := by simp [Fin.ext_iff, liftBase]
        simp [this]
      · by_cases hj0 : i.val = 0
        · simp only [hj2, hj1, hj0, ↓reduceIte]
          apply hsum_single (liftBase k 1) 2 (fun h => by have := congrArg Fin.val h; simp [liftBase] at this; omega)
          intro l; rw [treeSpec_edgeRate]; simp only [hj0, show (0 : ℕ) ≠ 1 by decide,
            show (0 : ℕ) ≠ 3 by decide, show (0 : ℕ) ≠ 4 by decide, show (0 : ℕ) ≠ 5 by decide,
            show ¬(6 ≤ (0 : ℕ)) by decide, true_and, false_and, ↓reduceIte, ↓reduceDIte]
          have : l = liftBase k 1 ↔ l.val = 1 := by simp [Fin.ext_iff, liftBase]
          simp [this]
        · by_cases hj4 : i.val = 4
          · simp only [hj2, hj1, hj0, hj4, ↓reduceIte]
            apply hsum_single (liftBase k 1) 3 (fun h => by have := congrArg Fin.val h; simp [liftBase] at this; omega)
            intro l; rw [treeSpec_edgeRate]; simp only [hj4, show (4 : ℕ) ≠ 0 by decide,
              show (4 : ℕ) ≠ 1 by decide, show (4 : ℕ) ≠ 3 by decide, show (4 : ℕ) ≠ 5 by decide,
              show ¬(6 ≤ (4 : ℕ)) by decide, true_and, false_and, ↓reduceIte, ↓reduceDIte]
            have : l = liftBase k 1 ↔ l.val = 1 := by simp [Fin.ext_iff, liftBase]
            simp [this]
          · by_cases hj5 : i.val = 5
            · simp only [hj2, hj1, hj0, hj4, hj5, ↓reduceIte]
              apply hsum_single (liftBase k 1) 4 (fun h => by have := congrArg Fin.val h; simp [liftBase] at this; omega)
              intro l; rw [treeSpec_edgeRate]; simp only [hj5, show (5 : ℕ) ≠ 0 by decide,
                show (5 : ℕ) ≠ 1 by decide, show (5 : ℕ) ≠ 3 by decide, show (5 : ℕ) ≠ 4 by decide,
                show ¬(6 ≤ (5 : ℕ)) by decide, true_and, false_and, ↓reduceIte, ↓reduceDIte]
              have : l = liftBase k 1 ↔ l.val = 1 := by simp [Fin.ext_iff, liftBase]
              simp [this]
            · by_cases hj3 : i.val = 3
              · simp only [hj2, hj1, hj0, hj4, hj5, hj3, ↓reduceIte]
                apply hsum_single (liftBase k 4) 5 (fun h => by have := congrArg Fin.val h; simp [liftBase] at this; omega)
                intro l; rw [treeSpec_edgeRate]; simp only [hj3, show (3 : ℕ) ≠ 0 by decide,
                  show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 4 by decide, show (3 : ℕ) ≠ 5 by decide,
                  show ¬(6 ≤ (3 : ℕ)) by decide, true_and, false_and, ↓reduceIte, ↓reduceDIte]
                have : l = liftBase k 4 ↔ l.val = 4 := by simp [Fin.ext_iff, liftBase]
                simp [this]
              · have hi6 : 6 ≤ i.val := by omega
                simp only [hj2, hj1, hj0, hj4, hj5, hj3, hi6, ↓reduceIte, ↓reduceDIte]
                let w : Fin k := ⟨i.val - 6, by omega⟩
                let tgt : Fin (6 + k) := liftBase k (retVertex (atts w).retIsV)
                apply hsum_single tgt (i.val : ℚ) (fun h => by
                  have := congrArg Fin.val h
                  cases hret : (atts w).retIsV <;> simp [tgt, liftBase, retVertex, hret] at this <;> omega)
                intro l
                rw [treeSpec_edgeRate]
                simp only [hj0, hj1, hj3, hj4, hj5, false_and, ↓reduceIte, hi6, ↓reduceDIte]
                have hiff : l = tgt ↔ l.val = (if (atts w).retIsV then 4 else 0) := by
                  rw [Fin.ext_iff]; simp only [tgt, liftBase, Fin.val_castAdd, retVertex]
                  cases (atts w).retIsV <;> rfl
                rw [if_congr hiff.symm rfl rfl]
  · rw [if_neg hij, treeSpec_edgeRate]
    have hval_ne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    by_cases hj6 : 6 ≤ j.val
    · have hj0 : j.val ≠ 0 := by omega
      have hj1 : j.val ≠ 1 := by omega
      have hj2 : j.val ≠ 2 := by omega
      have hj3 : j.val ≠ 3 := by omega
      have hj4 : j.val ≠ 4 := by omega
      have hj5 : j.val ≠ 5 := by omega
      simp [hj0, hj1, hj2, hj3, hj4, hj5, hj6, hij]
    · have hj_cases : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 ∨ j.val = 4 ∨ j.val = 5 := by omega
      rcases hj_cases with hj | hj | hj | hj | hj | hj <;>
        simp only [hj, ↓reduceIte, show ¬(6 ≤ (0 : ℕ)) by decide, show ¬(6 ≤ (1 : ℕ)) by decide,
          show ¬(6 ≤ (2 : ℕ)) by decide, show ¬(6 ≤ (3 : ℕ)) by decide,
          show ¬(6 ≤ (4 : ℕ)) by decide, show ¬(6 ≤ (5 : ℕ)) by decide, ↓reduceDIte,
          show (0 : ℕ) ≠ 1 by decide, show (0 : ℕ) ≠ 2 by decide, show (0 : ℕ) ≠ 3 by decide,
          show (0 : ℕ) ≠ 4 by decide, show (0 : ℕ) ≠ 5 by decide, show (1 : ℕ) ≠ 0 by decide,
          show (1 : ℕ) ≠ 2 by decide, show (1 : ℕ) ≠ 3 by decide, show (1 : ℕ) ≠ 4 by decide,
          show (1 : ℕ) ≠ 5 by decide, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
          show (2 : ℕ) ≠ 3 by decide, show (2 : ℕ) ≠ 4 by decide, show (2 : ℕ) ≠ 5 by decide,
          show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide,
          show (3 : ℕ) ≠ 4 by decide, show (3 : ℕ) ≠ 5 by decide, show (4 : ℕ) ≠ 0 by decide,
          show (4 : ℕ) ≠ 1 by decide, show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide,
          show (4 : ℕ) ≠ 5 by decide, show (5 : ℕ) ≠ 0 by decide, show (5 : ℕ) ≠ 1 by decide,
          show (5 : ℕ) ≠ 2 by decide, show (5 : ℕ) ≠ 3 by decide, show (5 : ℕ) ≠ 4 by decide,
          true_and, false_and] <;>
        (try rw [hj] at hval_ne) <;>
        simp [hval_ne]

lemma treeEigMat_mul_eq {k : ℕ} (atts : Fin k → Attachment) :
    deletedMatrix atts (treeSpecRates k) * treeEigMat atts =
      treeEigMat atts * Matrix.diagonal (fun z => -treeLambda k z) := by
  ext i z
  rw [Matrix.mul_apply, Matrix.mul_diagonal]
  let S : Finset (Fin (6 + k)) :=
    {liftBase k 0, liftBase k 1, liftBase k 2, liftBase k 3, liftBase k 4, liftBase k 5, z}
  have hsupp : ∀ l : Fin (6 + k), l ∉ S → treeEigMat atts l z = 0 := by
    intro l hl
    have hl0 : l.val ≠ 0 := fun h => hl (by simp [S, Fin.ext_iff, liftBase, h])
    have hl1 : l.val ≠ 1 := fun h => hl (by simp [S, Fin.ext_iff, liftBase, h])
    have hl2 : l.val ≠ 2 := fun h => hl (by simp [S, Fin.ext_iff, liftBase, h])
    have hl3 : l.val ≠ 3 := fun h => hl (by simp [S, Fin.ext_iff, liftBase, h])
    have hl4 : l.val ≠ 4 := fun h => hl (by simp [S, Fin.ext_iff, liftBase, h])
    have hl5 : l.val ≠ 5 := fun h => hl (by simp [S, Fin.ext_iff, liftBase, h])
    have hlz : l ≠ z := fun h => hl (by simp [S, h])
    unfold treeEigMat
    by_cases hz2 : z.val = 2
    · simp [hz2, hl2]
    by_cases hz1 : z.val = 1
    · simp [hz2, hz1, hl1, hl2]
    by_cases hz0 : z.val = 0
    · simp [hz2, hz1, hz0, hl0, hl1, hl2]
    by_cases hz4 : z.val = 4
    · simp [hz2, hz1, hz0, hz4, hl4, hl1, hl2]
    by_cases hz5 : z.val = 5
    · simp [hz2, hz1, hz0, hz4, hz5, hl5, hl1, hl2]
    by_cases hz3 : z.val = 3
    · simp [hz2, hz1, hz0, hz4, hz5, hz3, hl3, hl4, hl1, hl2]
    have hz6 : 6 ≤ z.val := by omega
    simp only [hz2, hz1, hz0, hz4, hz5, hz3, hz6, ↓reduceIte, ↓reduceDIte, hlz, hl1, hl2]
    cases hret : (atts ⟨z.val - 6, by omega⟩).retIsV <;> simp [hret, hl0, hl4]
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun l _ hl => by rw [hsupp l hl, mul_zero])]
  have hne : ∀ a b : Fin 6, a ≠ b → liftBase k a ≠ liftBase k b :=
    fun a b h hab => h (liftBase_injective k hab)
  by_cases hz6 : z.val < 6
  · have hS6 : S = {liftBase k 0, liftBase k 1, liftBase k 2, liftBase k 3, liftBase k 4,
        liftBase k 5} := by
      have hzS : z ∈ ({liftBase k 0, liftBase k 1, liftBase k 2, liftBase k 3, liftBase k 4,
          liftBase k 5} : Finset (Fin (6 + k))) := by
        have hcases : z.val = 0 ∨ z.val = 1 ∨ z.val = 2 ∨ z.val = 3 ∨ z.val = 4 ∨ z.val = 5 := by omega
        rcases hcases with h | h | h | h | h | h <;>
          simp [Fin.ext_iff, liftBase, h]
      ext x
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hzS ⊢
      constructor
      · intro hx; rcases hx with h | h | h | h | h | h | rfl <;> tauto
      · intro hx; rcases hx with h | h | h | h | h | h <;> tauto
    rw [hS6]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      hne 0 1 (by decide), hne 0 2 (by decide), hne 0 3 (by decide), hne 0 4 (by decide),
      hne 0 5 (by decide), hne 1 2 (by decide), hne 1 3 (by decide), hne 1 4 (by decide),
      hne 1 5 (by decide), hne 2 3 (by decide), hne 2 4 (by decide), hne 2 5 (by decide),
      hne 3 4 (by decide), hne 3 5 (by decide), hne 4 5 (by decide), or_self, not_false_eq_true]
    have hA0 : deletedMatrix atts (treeSpecRates k) i (liftBase k 0) =
        if i.val = 0 then -2 else if i.val = 1 then 2 else 0 := by
      rw [deletedMatrix_treeSpec]; simp [liftBase]
    have hA1 : deletedMatrix atts (treeSpecRates k) i (liftBase k 1) =
        if i.val = 1 then -1 else if i.val = 2 then 1 else 0 := by
      rw [deletedMatrix_treeSpec]; simp [liftBase]
    have hA2 : deletedMatrix atts (treeSpecRates k) i (liftBase k 2) = 0 := by
      rw [deletedMatrix_treeSpec]; simp [liftBase]
    have hA3 : deletedMatrix atts (treeSpecRates k) i (liftBase k 3) =
        if i.val = 3 then -5 else if i.val = 4 then 5 else 0 := by
      rw [deletedMatrix_treeSpec]; simp [liftBase]
    have hA4 : deletedMatrix atts (treeSpecRates k) i (liftBase k 4) =
        if i.val = 4 then -3 else if i.val = 1 then 3 else 0 := by
      rw [deletedMatrix_treeSpec]; simp [liftBase]
    have hA5 : deletedMatrix atts (treeSpecRates k) i (liftBase k 5) =
        if i.val = 5 then -4 else if i.val = 1 then 4 else 0 := by
      rw [deletedMatrix_treeSpec]; simp [liftBase]
    have hvals : (0 : Fin 6).val = 0 ∧ (1 : Fin 6).val = 1 ∧ (2 : Fin 6).val = 2 ∧
        (3 : Fin 6).val = 3 ∧ (4 : Fin 6).val = 4 ∧ (5 : Fin 6).val = 5 :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hz_cases : z.val = 0 ∨ z.val = 1 ∨ z.val = 2 ∨ z.val = 3 ∨ z.val = 4 ∨ z.val = 5 := by omega
    rcases hz_cases with hz | hz | hz | hz | hz | hz
    · rw [hA0, hA1, hA2, hA3, hA4, hA5]
      simp only [treeEigMat, treeLambda, liftBase, Fin.val_castAdd, hz,
        hvals.1, hvals.2.1, hvals.2.2.1, hvals.2.2.2.1, hvals.2.2.2.2.1, hvals.2.2.2.2.2,
        show (0 : ℕ) ≠ 2 by decide, show (0 : ℕ) ≠ 1 by decide, show (1 : ℕ) ≠ 0 by decide,
        show (1 : ℕ) ≠ 2 by decide, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
        show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide,
        show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide, show (4 : ℕ) ≠ 2 by decide,
        show (5 : ℕ) ≠ 0 by decide, show (5 : ℕ) ≠ 1 by decide, show (5 : ℕ) ≠ 2 by decide,
        ↓reduceIte, mul_zero, add_zero, zero_add]
      by_cases hi0 : i.val = 0 <;> by_cases hi1 : i.val = 1 <;> by_cases hi2 : i.val = 2 <;>
        (try omega) <;> simp [hi0, hi1, hi2] <;> norm_num
    · rw [hA0, hA1, hA2, hA3, hA4, hA5]
      simp only [treeEigMat, treeLambda, liftBase, Fin.val_castAdd, hz,
        hvals.1, hvals.2.1, hvals.2.2.1, hvals.2.2.2.1, hvals.2.2.2.2.1, hvals.2.2.2.2.2,
        show (0 : ℕ) ≠ 1 by decide, show (0 : ℕ) ≠ 2 by decide, show (1 : ℕ) ≠ 2 by decide,
        show (2 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide,
        show (4 : ℕ) ≠ 1 by decide, show (4 : ℕ) ≠ 2 by decide, show (5 : ℕ) ≠ 1 by decide,
        show (5 : ℕ) ≠ 2 by decide, ↓reduceIte, mul_zero, add_zero, zero_add]
      by_cases hi1 : i.val = 1 <;> by_cases hi2 : i.val = 2 <;>
        (try omega) <;> simp [hi1, hi2] <;> norm_num
    · rw [hA0, hA1, hA2, hA3, hA4, hA5]
      simp only [treeEigMat, treeLambda, liftBase, Fin.val_castAdd, hz,
        hvals.1, hvals.2.1, hvals.2.2.1, hvals.2.2.2.1, hvals.2.2.2.2.1, hvals.2.2.2.2.2,
        show (0 : ℕ) ≠ 2 by decide, show (1 : ℕ) ≠ 2 by decide, show (3 : ℕ) ≠ 2 by decide,
        show (4 : ℕ) ≠ 2 by decide, show (5 : ℕ) ≠ 2 by decide, ↓reduceIte, mul_zero, add_zero,
        zero_add]
      simp
    · rw [hA0, hA1, hA2, hA3, hA4, hA5]
      simp only [treeEigMat, treeLambda, liftBase, Fin.val_castAdd, hz,
        hvals.1, hvals.2.1, hvals.2.2.1, hvals.2.2.2.1, hvals.2.2.2.2.1, hvals.2.2.2.2.2,
        show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide,
        show (3 : ℕ) ≠ 4 by decide, show (3 : ℕ) ≠ 5 by decide, show (0 : ℕ) ≠ 3 by decide,
        show (0 : ℕ) ≠ 4 by decide, show (0 : ℕ) ≠ 1 by decide, show (0 : ℕ) ≠ 2 by decide,
        show (1 : ℕ) ≠ 3 by decide, show (1 : ℕ) ≠ 4 by decide, show (1 : ℕ) ≠ 2 by decide,
        show (2 : ℕ) ≠ 3 by decide, show (2 : ℕ) ≠ 4 by decide, show (2 : ℕ) ≠ 1 by decide,
        show (4 : ℕ) ≠ 3 by decide, show (4 : ℕ) ≠ 1 by decide, show (4 : ℕ) ≠ 2 by decide,
        show (5 : ℕ) ≠ 3 by decide, show (5 : ℕ) ≠ 4 by decide, show (5 : ℕ) ≠ 1 by decide,
        show (5 : ℕ) ≠ 2 by decide, ↓reduceIte, mul_zero, add_zero, zero_add]
      by_cases hi3 : i.val = 3 <;> by_cases hi4 : i.val = 4 <;> by_cases hi1 : i.val = 1 <;>
        by_cases hi2 : i.val = 2 <;> (try omega) <;> simp [hi3, hi4, hi1, hi2] <;> norm_num
    · rw [hA0, hA1, hA2, hA3, hA4, hA5]
      simp only [treeEigMat, treeLambda, liftBase, Fin.val_castAdd, hz,
        hvals.1, hvals.2.1, hvals.2.2.1, hvals.2.2.2.1, hvals.2.2.2.2.1, hvals.2.2.2.2.2,
        show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide, show (4 : ℕ) ≠ 2 by decide,
        show (0 : ℕ) ≠ 4 by decide, show (0 : ℕ) ≠ 1 by decide, show (0 : ℕ) ≠ 2 by decide,
        show (1 : ℕ) ≠ 4 by decide, show (1 : ℕ) ≠ 2 by decide, show (2 : ℕ) ≠ 4 by decide,
        show (2 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 4 by decide, show (3 : ℕ) ≠ 1 by decide,
        show (3 : ℕ) ≠ 2 by decide, show (5 : ℕ) ≠ 4 by decide, show (5 : ℕ) ≠ 1 by decide,
        show (5 : ℕ) ≠ 2 by decide, ↓reduceIte, mul_zero, add_zero, zero_add]
      by_cases hi4 : i.val = 4 <;> by_cases hi1 : i.val = 1 <;> by_cases hi2 : i.val = 2 <;>
        (try omega) <;> simp [hi4, hi1, hi2] <;> norm_num
    · rw [hA0, hA1, hA2, hA3, hA4, hA5]
      simp only [treeEigMat, treeLambda, liftBase, Fin.val_castAdd, hz,
        hvals.1, hvals.2.1, hvals.2.2.1, hvals.2.2.2.1, hvals.2.2.2.2.1, hvals.2.2.2.2.2,
        show (5 : ℕ) ≠ 0 by decide, show (5 : ℕ) ≠ 1 by decide, show (5 : ℕ) ≠ 2 by decide,
        show (5 : ℕ) ≠ 4 by decide, show (0 : ℕ) ≠ 5 by decide, show (0 : ℕ) ≠ 1 by decide,
        show (0 : ℕ) ≠ 2 by decide, show (1 : ℕ) ≠ 5 by decide, show (1 : ℕ) ≠ 2 by decide,
        show (2 : ℕ) ≠ 5 by decide, show (2 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 5 by decide,
        show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 5 by decide,
        show (4 : ℕ) ≠ 1 by decide, show (4 : ℕ) ≠ 2 by decide, ↓reduceIte, mul_zero, add_zero,
        zero_add]
      by_cases hi5 : i.val = 5 <;> by_cases hi1 : i.val = 1 <;> by_cases hi2 : i.val = 2 <;>
        (try omega) <;> simp [hi5, hi1, hi2] <;> norm_num
  · have hnez : ∀ a : Fin 6, liftBase k a ≠ z := by
      intro a h; have := congrArg Fin.val h; simp [liftBase] at this; omega
    simp only [S, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      hne 0 1 (by decide), hne 0 2 (by decide), hne 0 3 (by decide), hne 0 4 (by decide),
      hne 0 5 (by decide), hne 1 2 (by decide), hne 1 3 (by decide), hne 1 4 (by decide),
      hne 1 5 (by decide), hne 2 3 (by decide), hne 2 4 (by decide), hne 2 5 (by decide),
      hne 3 4 (by decide), hne 3 5 (by decide), hne 4 5 (by decide),
      hnez 0, hnez 1, hnez 2, hnez 3, hnez 4, hnez 5, or_self, not_false_eq_true]
    have hz_ge6 : 6 ≤ z.val := by omega
    have hz0 : z.val ≠ 0 := by omega
    have hz1 : z.val ≠ 1 := by omega
    have hz2 : z.val ≠ 2 := by omega
    have hz3 : z.val ≠ 3 := by omega
    have hz4 : z.val ≠ 4 := by omega
    have hz5 : z.val ≠ 5 := by omega
    have hz_q6 : (6 : ℚ) ≤ (z.val : ℚ) := by exact_mod_cast hz_ge6
    have hA0 : deletedMatrix atts (treeSpecRates k) i (liftBase k 0) =
        if i.val = 0 then -2 else if i.val = 1 then 2 else 0 := by
      rw [deletedMatrix_treeSpec]; simp [liftBase]
    have hA1 : deletedMatrix atts (treeSpecRates k) i (liftBase k 1) =
        if i.val = 1 then -1 else if i.val = 2 then 1 else 0 := by
      rw [deletedMatrix_treeSpec]; simp [liftBase]
    have hA2 : deletedMatrix atts (treeSpecRates k) i (liftBase k 2) = 0 := by
      rw [deletedMatrix_treeSpec]; simp [liftBase]
    have hA3 : deletedMatrix atts (treeSpecRates k) i (liftBase k 3) =
        if i.val = 3 then -5 else if i.val = 4 then 5 else 0 := by
      rw [deletedMatrix_treeSpec]; simp [liftBase]
    have hA4 : deletedMatrix atts (treeSpecRates k) i (liftBase k 4) =
        if i.val = 4 then -3 else if i.val = 1 then 3 else 0 := by
      rw [deletedMatrix_treeSpec]; simp [liftBase]
    have hA5 : deletedMatrix atts (treeSpecRates k) i (liftBase k 5) =
        if i.val = 5 then -4 else if i.val = 1 then 4 else 0 := by
      rw [deletedMatrix_treeSpec]; simp [liftBase]
    have hAz : deletedMatrix atts (treeSpecRates k) i z =
        if i = z then -(z.val : ℚ)
        else if i.val = (if (atts ⟨z.val - 6, by omega⟩).retIsV then 4 else 0) then (z.val : ℚ)
        else 0 := by
      rw [deletedMatrix_treeSpec]; simp [hz0, hz1, hz2, hz3, hz4, hz5, hz_ge6]
    have hvals : (0 : Fin 6).val = 0 ∧ (1 : Fin 6).val = 1 ∧ (2 : Fin 6).val = 2 ∧
        (3 : Fin 6).val = 3 ∧ (4 : Fin 6).val = 4 ∧ (5 : Fin 6).val = 5 :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [hA0, hA1, hA2, hA3, hA4, hA5, hAz]
    simp only [treeEigMat, treeLambda, liftBase, Fin.val_castAdd,
      hvals.1, hvals.2.1, hvals.2.2.1, hvals.2.2.2.1, hvals.2.2.2.2.1, hvals.2.2.2.2.2,
      hz0, hz1, hz2, hz3, hz4, hz5, hz_ge6, ↓reduceIte, ↓reduceDIte,
      show Fin.castAdd k (0 : Fin 6) ≠ z from hnez 0,
      show Fin.castAdd k (1 : Fin 6) ≠ z from hnez 1,
      show Fin.castAdd k (2 : Fin 6) ≠ z from hnez 2,
      show Fin.castAdd k (3 : Fin 6) ≠ z from hnez 3,
      show Fin.castAdd k (4 : Fin 6) ≠ z from hnez 4,
      show Fin.castAdd k (5 : Fin 6) ≠ z from hnez 5]
    cases hret : (atts ⟨z.val - 6, by omega⟩).retIsV
    · simp only [hret, Bool.false_eq_true, ↓reduceIte,
        show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
        show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide,
        show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide, show (4 : ℕ) ≠ 2 by decide,
        show (5 : ℕ) ≠ 0 by decide, show (5 : ℕ) ≠ 1 by decide, show (5 : ℕ) ≠ 2 by decide,
        mul_zero, add_zero, zero_add]
      have hd1 : (2 : ℚ) - (z.val : ℚ) ≠ 0 := by linarith
      have hd2 : (1 : ℚ) - (z.val : ℚ) ≠ 0 := by linarith
      by_cases hiz : i = z
      · subst hiz; simp [hz0, hz1, hz2]
      · by_cases hi0 : i.val = 0
        · simp [hiz, hi0]; field_simp [hd1, hd2]; try ring
        · by_cases hi1 : i.val = 1
          · simp [hiz, hi1]; field_simp [hd1, hd2]; try ring
          · by_cases hi2 : i.val = 2
            · simp [hiz, hi2]; field_simp [hd1, hd2]; try ring
            · simp [hiz, hi0, hi1, hi2]
    · simp only [hret, ↓reduceIte,
        show (0 : ℕ) ≠ 4 by decide, show (0 : ℕ) ≠ 1 by decide, show (0 : ℕ) ≠ 2 by decide,
        show (1 : ℕ) ≠ 4 by decide, show (2 : ℕ) ≠ 4 by decide, show (2 : ℕ) ≠ 1 by decide,
        show (3 : ℕ) ≠ 4 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide,
        show (5 : ℕ) ≠ 4 by decide, show (5 : ℕ) ≠ 1 by decide, show (5 : ℕ) ≠ 2 by decide,
        mul_zero, add_zero, zero_add]
      have hd1 : (3 : ℚ) - (z.val : ℚ) ≠ 0 := by linarith
      have hd2 : (1 : ℚ) - (z.val : ℚ) ≠ 0 := by linarith
      by_cases hiz : i = z
      · subst hiz; simp [hz4, hz1, hz2]
      · by_cases hi4 : i.val = 4
        · simp [hiz, hi4]; field_simp [hd1, hd2]; try ring
        · by_cases hi1 : i.val = 1
          · simp [hiz, hi1]; field_simp [hd1, hd2]; try ring
          · by_cases hi2 : i.val = 2
            · simp [hiz, hi2]; field_simp [hd1, hd2]; try ring
            · simp [hiz, hi4, hi1, hi2]

lemma map_obsMatrix {k : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (A : Matrix (Fin (6 + k)) (Fin (6 + k)) R) :
    f.mapMatrix (obsMatrix A) = obsMatrix (A.map f) := by
  ext r j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, obsMatrix]
  have hpow : f.mapMatrix (A ^ r.val) = (f.mapMatrix A) ^ r.val := map_pow f.mapMatrix A r.val
  exact congrFun (congrFun hpow (liftBase k 2)) j

lemma obsMatrix_det_ne_zero {k : ℕ} (atts : Fin k → Attachment) :
    (obsMatrix (deletedMatrix atts (fun p =>
      algebraMap (MvPolynomial (DeletedParam k) ℚ) (RatFuncField (DeletedParam k) ℚ)
        (MvPolynomial.X p)))).det ≠ 0 := by
  let ι := algebraMap (MvPolynomial (DeletedParam k) ℚ) (RatFuncField (DeletedParam k) ℚ)
  have hmap : obsMatrix (deletedMatrix atts (fun p => ι (MvPolynomial.X p))) =
      ι.mapMatrix (obsMatrix (deletedMatrix atts MvPolynomial.X)) := by
    rw [map_obsMatrix, map_deletedMatrix]; rfl
  rw [hmap, ← RingHom.map_det]
  intro h0
  have hpoly0 : (obsMatrix (deletedMatrix atts MvPolynomial.X)).det = 0 :=
    IsFractionRing.injective (MvPolynomial (DeletedParam k) ℚ) (RatFuncField (DeletedParam k) ℚ)
      (by rw [h0, map_zero])
  have heval0 : (obsMatrix (deletedMatrix atts (treeSpecRates k))).det = 0 := by
    have hspec : obsMatrix (deletedMatrix atts (treeSpecRates k)) =
        (MvPolynomial.eval (treeSpecRates k)).mapMatrix
          (obsMatrix (deletedMatrix atts MvPolynomial.X)) := by
      rw [map_obsMatrix, map_deletedMatrix]
      congr 2; funext p; exact (MvPolynomial.eval_X (f := treeSpecRates k) p).symm
    rw [hspec, ← RingHom.map_det, hpoly0, map_zero]
  let A_tree := deletedMatrix atts (treeSpecRates k)
  have hpow : ∀ r : ℕ, A_tree ^ r * treeEigMat atts =
      treeEigMat atts * Matrix.diagonal (fun z => (-treeLambda k z) ^ r) := by
    intro r
    induction r with
    | zero => simp only [pow_zero, one_mul, Matrix.diagonal_one, mul_one]
    | succ r ih =>
      rw [pow_succ', Matrix.mul_assoc, ih, ← Matrix.mul_assoc, treeEigMat_mul_eq, Matrix.mul_assoc,
        Matrix.diagonal_mul_diagonal]
      congr 2; ext z; ring
  have hprod : obsMatrix A_tree * treeEigMat atts =
      (Matrix.vandermonde (fun z => -treeLambda k z))ᵀ *
        Matrix.diagonal (fun z => treeEigMat atts (liftBase k 2) z) := by
    ext r z
    rw [Matrix.mul_apply, Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.vandermonde_apply]
    have hr := congrFun (congrFun (hpow r.val) (liftBase k 2)) z
    rw [Matrix.mul_apply, Matrix.mul_diagonal] at hr
    simpa [obsMatrix, mul_comm] using hr
  have hdet_ne : (obsMatrix A_tree * treeEigMat atts).det ≠ 0 := by
    rw [hprod, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal]
    apply mul_ne_zero
    · rw [Matrix.det_vandermonde_ne_zero_iff]
      intro a b hab
      exact treeLambda_injective k (neg_inj.mp hab)
    · exact Finset.prod_ne_zero_iff.mpr (fun z _ => treeEigMat_O_ne_zero atts z)
  rw [Matrix.det_mul, heval0, zero_mul] at hdet_ne
  exact hdet_ne rfl

lemma commutator_eq_zero_imp_zero {k : ℕ} (atts : Fin k → Attachment)
    (X : Matrix (Fin (6 + k)) (Fin (6 + k)) (RatFuncField (DeletedParam k) ℚ))
    (hXO : ∀ j, X (liftBase k 2) j = 0)
    (hcomm : X * deletedMatrix atts (fun p =>
        algebraMap (MvPolynomial (DeletedParam k) ℚ) (RatFuncField (DeletedParam k) ℚ)
          (MvPolynomial.X p)) =
      deletedMatrix atts (fun p =>
        algebraMap (MvPolynomial (DeletedParam k) ℚ) (RatFuncField (DeletedParam k) ℚ)
          (MvPolynomial.X p)) * X) :
    X = 0 := by
  let A₀ := deletedMatrix atts (fun p =>
    algebraMap (MvPolynomial (DeletedParam k) ℚ) (RatFuncField (DeletedParam k) ℚ)
      (MvPolynomial.X p))
  have hpow : ∀ r : ℕ, X * A₀ ^ r = A₀ ^ r * X := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc]
  have hobsX : obsMatrix A₀ * X = 0 := by
    ext r j
    change (A₀ ^ r.val * X) (liftBase k 2) j = 0
    rw [← hpow r.val, Matrix.mul_apply]
    exact Finset.sum_eq_zero (fun l _ => by rw [hXO l, zero_mul])
  have hunit : IsUnit (obsMatrix A₀).det := isUnit_iff_ne_zero.mpr (obsMatrix_det_ne_zero atts)
  calc X = 1 * X := (one_mul X).symm
    _ = ((obsMatrix A₀)⁻¹ * obsMatrix A₀) * X := by rw [Matrix.nonsing_inv_mul _ hunit]
    _ = (obsMatrix A₀)⁻¹ * (obsMatrix A₀ * X) := Matrix.mul_assoc _ _ _
    _ = 0 := by rw [hobsX, Matrix.mul_zero]

/-! ### 5. Redundancy of the Third Equation (`∑ i, C i O = 0`) at `t = 0` -/

/-- Rational specialization for Bullet 1 (`ρ_w = 1`, `b = 1`, `v → B` rate `1`, all others `0`). -/
def bullet1SpecRates {k : ℕ} (atts : Fin k → Attachment) (w : Fin k) : DeletedParam k → ℚ
  | Sum.inl 1 => 1
  | Sum.inl 0 => if (atts w).retIsV then 0 else 1
  | Sum.inl 5 => if (atts w).retIsV then 1 else 0
  | Sum.inl _ => 0
  | Sum.inr (w', 2) => if w' = w then 1 else 0
  | Sum.inr _ => 0

/-- Canonical row-to-column bijection turning the specialized Bullet 1 minor into the identity. -/
def bullet1Equiv {k : ℕ} (atts : Fin k → Attachment) (w : Fin k) :
    {i : Fin (6 + k) // i ≠ extraVertex k w ∧ i ≠ liftBase k (retVertex (atts w).retIsV)} ≃
    {j : Fin (6 + k) // j ≠ extraVertex k w ∧ j ≠ liftBase k 2} :=
  let v := liftBase k (retVertex (atts w).retIsV)
  have hv1 : v ≠ liftBase k 1 := fun h => retVertex_ne_1 (atts w).retIsV (liftBase_injective k h)
  have hv2 : v ≠ liftBase k 2 := fun h => retVertex_ne_2 (atts w).retIsV (liftBase_injective k h)
  have h12 : liftBase k 1 ≠ liftBase k 2 := fun h =>
    (by decide : (1 : Fin 6) ≠ 2) (liftBase_injective k h)
  { toFun := fun i =>
      if _hB : i.1 = liftBase k 1 then ⟨v, liftBase_ne_extraVertex _ _, hv2⟩
      else if hO : i.1 = liftBase k 2 then ⟨liftBase k 1, liftBase_ne_extraVertex _ _, h12⟩
      else ⟨i.1, i.2.1, hO⟩
    invFun := fun j =>
      if _hv : j.1 = v then ⟨liftBase k 1, liftBase_ne_extraVertex _ _, hv1.symm⟩
      else if _hB : j.1 = liftBase k 1 then ⟨liftBase k 2, liftBase_ne_extraVertex _ _, hv2.symm⟩
      else ⟨j.1, j.2.1, _hv⟩
    left_inv := fun i => by
      apply Subtype.ext
      by_cases hB : i.1 = liftBase k 1
      · simp [hB]
      · by_cases hO : i.1 = liftBase k 2
        · simp [hB, hO, hv1.symm, h12.symm]
        · simp [hB, hO, i.2.2, v]
    right_inv := fun j => by
      apply Subtype.ext
      by_cases hv : j.1 = v
      · simp [hv]
      · by_cases hB : j.1 = liftBase k 1
        · simp [hv, hB, hv1.symm, h12.symm]
        · simp [hv, hB, j.2.2] }

lemma bullet1_submatrix_det_ne_zero {k : ℕ} (atts : Fin k → Attachment) (w : Fin k) :
    let K := RatFuncField (DeletedParam k) ℚ
    let A₀ := deletedMatrix atts (fun p =>
      algebraMap (MvPolynomial (DeletedParam k) ℚ) K (MvPolynomial.X p))
    let ρ : K := algebraMap (MvPolynomial (DeletedParam k) ℚ) K (MvPolynomial.X (Sum.inr (w, 2)))
    ((ρ • (1 : Matrix (Fin (6 + k)) (Fin (6 + k)) K) + A₀).submatrix
      (fun i => i.1) (fun j => (bullet1Equiv atts w j).1)).det ≠ 0 := by
  intro K A₀ ρ
  let v := liftBase k (retVertex (atts w).retIsV)
  let ew := bullet1Equiv atts w
  let ι := algebraMap (MvPolynomial (DeletedParam k) ℚ) K
  let Mpoly : Matrix {i : Fin (6 + k) // i ≠ extraVertex k w ∧ i ≠ v}
      {i : Fin (6 + k) // i ≠ extraVertex k w ∧ i ≠ v} (MvPolynomial (DeletedParam k) ℚ) :=
    ((MvPolynomial.X (Sum.inr (w, 2)) : MvPolynomial (DeletedParam k) ℚ) •
        (1 : Matrix (Fin (6 + k)) (Fin (6 + k)) (MvPolynomial (DeletedParam k) ℚ)) +
      deletedMatrix atts MvPolynomial.X).submatrix (fun i => i.1) (fun j => (ew j).1)
  have hmap : ((ρ • (1 : Matrix (Fin (6 + k)) (Fin (6 + k)) K) + A₀).submatrix
      (fun i => i.1) (fun j => (ew j).1)) = ι.mapMatrix Mpoly := by
    ext i j
    change ρ * (if i.1 = (ew j).1 then 1 else 0) + A₀ i.1 (ew j).1 =
      ι (MvPolynomial.X (Sum.inr (w, 2)) * (if i.1 = (ew j).1 then 1 else 0) +
        deletedMatrix atts MvPolynomial.X i.1 (ew j).1)
    rw [map_add, map_mul]
    congr 1
    · split_ifs <;> simp [ρ, ι]
    · exact (congrFun (congrFun (map_deletedMatrix ι atts MvPolynomial.X) i.1) (ew j).1).symm
  rw [hmap, ← RingHom.map_det]
  intro h0
  have hpoly0 : Mpoly.det = 0 :=
    IsFractionRing.injective (MvPolynomial (DeletedParam k) ℚ) K (by rw [h0, map_zero])
  have heval0 : ((MvPolynomial.eval (bullet1SpecRates atts w)).mapMatrix Mpoly).det = 0 := by
    rw [← RingHom.map_det, hpoly0, map_zero]
  have hspec_eq_one : (MvPolynomial.eval (bullet1SpecRates atts w)).mapMatrix Mpoly = 1 := by
    have hv1 : v ≠ liftBase k 1 := fun h => retVertex_ne_1 (atts w).retIsV (liftBase_injective k h)
    have hv2 : v ≠ liftBase k 2 := fun h => retVertex_ne_2 (atts w).retIsV (liftBase_injective k h)
    have h12 : liftBase k 1 ≠ liftBase k 2 := fun h =>
      (by decide : (1 : Fin 6) ≠ 2) (liftBase_injective k h)
    have hedge : ∀ a b : Fin (6 + k),
        parentEdgeRate atts (extendDeletedRates (bullet1SpecRates atts w)) a b =
          if a = liftBase k 1 ∧ b = liftBase k 2 then 1
          else if a = v ∧ b = liftBase k 1 then 1
          else if a = extraVertex k w ∧ b = v then 1
          else 0 := by
      intro a b
      unfold parentEdgeRate
      have ht0 : (if a = liftBase k 0 ∧ b = liftBase k 5
          then extendDeletedRates (bullet1SpecRates atts w) (Sum.inl 13) else 0) = 0 := by
        simp [extendDeletedRates]
      have hbase : (∑ e : Fin 12,
          if a = liftBase k (baseSurvivingEdge e).1 ∧ b = liftBase k (baseSurvivingEdge e).2
          then extendDeletedRates (bullet1SpecRates atts w) (Sum.inl e.castSucc.castSucc) else 0) =
          (if a = liftBase k 1 ∧ b = liftBase k 2 then 1
           else if a = v ∧ b = liftBase k 1 then 1 else 0) := by
        have hzero : ∀ e : Fin 12, e ≠ 0 → e ≠ 1 → e ≠ 5 →
            (if a = liftBase k (baseSurvivingEdge e).1 ∧ b = liftBase k (baseSurvivingEdge e).2
             then extendDeletedRates (bullet1SpecRates atts w) (Sum.inl e.castSucc.castSucc) else 0) = 0 := by
          intro e h0 h1 h5
          fin_cases e <;>
            first
            | exact (h0 rfl).elim
            | exact (h1 rfl).elim
            | exact (h5 rfl).elim
            | simp [extendDeletedRates, bullet1SpecRates]
        have hsub : (∑ e : Fin 12,
            if a = liftBase k (baseSurvivingEdge e).1 ∧ b = liftBase k (baseSurvivingEdge e).2
            then extendDeletedRates (bullet1SpecRates atts w) (Sum.inl e.castSucc.castSucc) else 0) =
            ∑ e ∈ ({0, 1, 5} : Finset (Fin 12)),
            if a = liftBase k (baseSurvivingEdge e).1 ∧ b = liftBase k (baseSurvivingEdge e).2
            then extendDeletedRates (bullet1SpecRates atts w) (Sum.inl e.castSucc.castSucc) else 0 := by
          symm
          apply Finset.sum_subset (Finset.subset_univ _)
          intro e _ he
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he
          exact hzero e he.1 he.2.1 he.2.2
        rw [hsub]
        have h015 : (∑ e ∈ ({0, 1, 5} : Finset (Fin 12)),
            if a = liftBase k (baseSurvivingEdge e).1 ∧ b = liftBase k (baseSurvivingEdge e).2
            then extendDeletedRates (bullet1SpecRates atts w) (Sum.inl e.castSucc.castSucc) else 0) =
            (if a = liftBase k 0 ∧ b = liftBase k 1 then (if (atts w).retIsV then 0 else 1) else 0) +
            (if a = liftBase k 1 ∧ b = liftBase k 2 then 1 else 0) +
            (if a = liftBase k 4 ∧ b = liftBase k 1 then (if (atts w).retIsV then 1 else 0) else 0) := by
          rw [Finset.sum_insert (by decide : (0 : Fin 12) ∉ ({1, 5} : Finset (Fin 12))),
            Finset.sum_insert (by decide : (1 : Fin 12) ∉ ({5} : Finset (Fin 12))),
            Finset.sum_singleton]
          have h0e : extendDeletedRates (bullet1SpecRates atts w) (Sum.inl (0 : Fin 12).castSucc.castSucc) =
              if (atts w).retIsV then 0 else 1 := rfl
          have h1e : extendDeletedRates (bullet1SpecRates atts w) (Sum.inl (1 : Fin 12).castSucc.castSucc) = 1 := rfl
          have h5e : extendDeletedRates (bullet1SpecRates atts w) (Sum.inl (5 : Fin 12).castSucc.castSucc) =
              if (atts w).retIsV then 1 else 0 := rfl
          have hb0 : baseSurvivingEdge 0 = (0, 1) := rfl
          have hb1 : baseSurvivingEdge 1 = (1, 2) := rfl
          have hb5 : baseSurvivingEdge 5 = (4, 1) := rfl
          rw [h0e, h1e, h5e, hb0, hb1, hb5]
          ring
        rw [h015]
        cases hret : (atts w).retIsV
        · simp only [v, retVertex, hret, Bool.false_eq_true, ↓reduceIte, ite_self, add_zero]
          split_ifs with h1 h2
          · exfalso; exact (by decide : (0 : Fin 6) ≠ 1) (liftBase_injective k (h1.1.symm.trans h2.1))
          · ring
          · ring
          · ring
        · simp only [v, retVertex, hret, ↓reduceIte, ite_self, zero_add]
          split_ifs with h1 h2
          · exfalso; exact (by decide : (1 : Fin 6) ≠ 4) (liftBase_injective k (h1.1.symm.trans h2.1))
          · ring
          · ring
          · ring
      have hextra : (∑ w' : Fin k,
          ((if a = liftBase k (atts w').src1 ∧ b = extraVertex k w'
            then extendDeletedRates (bullet1SpecRates atts w) (Sum.inr (w', 0)) else 0) +
           (if a = liftBase k (atts w').src2 ∧ b = extraVertex k w'
            then extendDeletedRates (bullet1SpecRates atts w) (Sum.inr (w', 1)) else 0) +
           (if a = extraVertex k w' ∧ b = liftBase k (retVertex (atts w').retIsV)
            then extendDeletedRates (bullet1SpecRates atts w) (Sum.inr (w', 2)) else 0))) =
          (if a = extraVertex k w ∧ b = v then 1 else 0) := by
        simp only [extendDeletedRates, bullet1SpecRates, ite_self, zero_add]
        rw [Finset.sum_eq_single w]
        · simp [v]
        · intro w' _ hne; simp [hne]
        · intro h; exact (h (Finset.mem_univ w)).elim
      rw [ht0, add_zero, hbase, hextra]
      have hne1 : liftBase k 1 ≠ extraVertex k w := liftBase_ne_extraVertex 1 w
      have hnev : v ≠ extraVertex k w := liftBase_ne_extraVertex _ w
      by_cases h1 : a = liftBase k 1 ∧ b = liftBase k 2
      · have h3 : ¬ (a = extraVertex k w ∧ b = v) := fun h => hne1 (h1.1.symm.trans h.1)
        simp only [eq_true h1, eq_false h3, ↓reduceIte, add_zero]
      · by_cases h2 : a = v ∧ b = liftBase k 1
        · have h3 : ¬ (a = extraVertex k w ∧ b = v) := fun h => hnev (h2.1.symm.trans h.1)
          simp only [eq_false h1, eq_true h2, eq_false h3, ↓reduceIte, add_zero]
        · by_cases h3 : a = extraVertex k w ∧ b = v
          · simp only [eq_false h1, eq_false h2, eq_true h3, ↓reduceIte, zero_add]
          · simp only [eq_false h1, eq_false h2, eq_false h3, ↓reduceIte, add_zero]
    have hleak : ∀ j, parentLeakRate (extendDeletedRates (bullet1SpecRates atts w)) j = 0 := by
      intro j; simp [parentLeakRate, extendDeletedRates, bullet1SpecRates]
    have hmat_entry : ∀ a b : Fin (6 + k), a ≠ extraVertex k w → b ≠ extraVertex k w →
        (if a = b then (1 : ℚ) else 0) + deletedMatrix atts (bullet1SpecRates atts w) a b =
          if a = liftBase k 1 then (if b = v then 1 else 0)
          else if a = liftBase k 2 then (if b = liftBase k 1 ∨ b = liftBase k 2 then 1 else 0)
          else if a = v then 0
          else (if a = b then 1 else 0) := by
      intro a b ha hb
      simp only [deletedMatrix, parentMatrix, compartmentMatrix, hleak, neg_zero, zero_sub]
      by_cases hab : a = b
      · subst hab
        rw [if_pos rfl, if_pos rfl]
        by_cases ha1 : a = liftBase k 1
        · subst ha1
          have hsum : ∑ l ∈ Finset.univ.erase (liftBase k 1),
              parentEdgeRate atts (extendDeletedRates (bullet1SpecRates atts w)) (liftBase k 1) l = 1 := by
            rw [Finset.sum_eq_single (liftBase k 2)]
            · rw [hedge]; simp
            · intro l _ hl2; rw [hedge]; simp [hl2, hv1.symm, liftBase_ne_extraVertex 1 w]
            · intro h; exact (h (Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_univ _⟩)).elim
          rw [hsum]; simp [hv1.symm]
        · by_cases ha2 : a = liftBase k 2
          · subst ha2
            have hsum : ∑ l ∈ Finset.univ.erase (liftBase k 2),
                parentEdgeRate atts (extendDeletedRates (bullet1SpecRates atts w)) (liftBase k 2) l = 0 := by
              apply Finset.sum_eq_zero; intro l _
              rw [hedge]; simp [h12.symm, hv2.symm, liftBase_ne_extraVertex 2 w]
            rw [hsum]; simp [ha1]
          · by_cases hav : a = v
            · subst hav
              have hsum : ∑ l ∈ Finset.univ.erase v,
                  parentEdgeRate atts (extendDeletedRates (bullet1SpecRates atts w)) v l = 1 := by
                rw [Finset.sum_eq_single (liftBase k 1)]
                · rw [hedge]; simp [hv1]
                · intro l _ hl1; rw [hedge]; simp [hv1, hl1, ha]
                · intro h; exact (h (Finset.mem_erase.mpr ⟨hv1.symm, Finset.mem_univ _⟩)).elim
              rw [hsum]; simp [ha1, ha2]
            · have hsum : ∑ l ∈ Finset.univ.erase a,
                  parentEdgeRate atts (extendDeletedRates (bullet1SpecRates atts w)) a l = 0 := by
                apply Finset.sum_eq_zero; intro l _
                rw [hedge]; simp [ha1, hav, ha]
              rw [hsum]; simp [ha1, ha2, hav]
      · rw [if_neg hab, if_neg hab, zero_add, hedge]
        have hba : b ≠ a := Ne.symm hab
        by_cases ha1 : a = liftBase k 1
        · subst ha1
          simp only [↓reduceIte, hb, false_and, h12, and_false]
          by_cases hbv : b = v
          · simp [hbv, hv1]
          · simp [hbv]
        · by_cases ha2 : a = liftBase k 2
          · subst ha2
            simp only [ha1, ↓reduceIte, hb, false_and, hba, or_false]
            by_cases hb1 : b = liftBase k 1
            · simp [hb1]
            · simp [hb1, h12.symm, hv2.symm]
          · by_cases hav : a = v
            · subst hav
              simp [ha1, ha2, hb, hv2.symm, hv1.symm]
            · simp [ha1, ha2, hav, hb]
    ext i j
    simp only [Mpoly, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, map_add, map_mul,
      apply_ite, map_one, map_zero, MvPolynomial.eval_X, bullet1SpecRates, ↓reduceIte, one_mul]
    have hA_eval : MvPolynomial.eval (bullet1SpecRates atts w)
        (deletedMatrix atts MvPolynomial.X i.1 (ew j).1) =
        deletedMatrix atts (bullet1SpecRates atts w) i.1 (ew j).1 := by
      have h := congrFun (congrFun (map_deletedMatrix (MvPolynomial.eval (bullet1SpecRates atts w))
        atts MvPolynomial.X) i.1) (ew j).1
      have hcomp : (⇑(MvPolynomial.eval (bullet1SpecRates atts w)) ∘ MvPolynomial.X) =
          bullet1SpecRates atts w := funext (fun _ => MvPolynomial.eval_X _)
      rw [hcomp] at h
      exact h
    rw [hA_eval, hmat_entry i.1 (ew j).1 i.2.1 (ew j).2.1]
    have hnot2 : (ew j).1 ≠ liftBase k 2 := (ew j).2.2
    have hnotv : i.1 ≠ v := i.2.2
    simp only [hnotv, ↓reduceIte, hnot2, or_false]
    by_cases hi1 : i.1 = liftBase k 1
    · have hewi : (ew i).1 = v := by simp [ew, bullet1Equiv, hi1, v]
      simp only [hi1, ↓reduceIte]
      by_cases hij : i = j
      · subst hij; simp [hewi]
      · rw [if_neg hij]
        have hne : (ew j).1 ≠ v := fun h => hij (ew.injective (Subtype.ext (hewi.trans h.symm)))
        simp [hne]
    · by_cases hi2 : i.1 = liftBase k 2
      · have hewi : (ew i).1 = liftBase k 1 := by simp [ew, bullet1Equiv, hi1, hi2, h12.symm]
        simp only [hi1, hi2, ↓reduceIte]
        by_cases hij : i = j
        · subst hij; simp [hewi, h12.symm]
        · rw [if_neg hij]
          have hne : (ew j).1 ≠ liftBase k 1 := fun h => hij (ew.injective (Subtype.ext (hewi.trans h.symm)))
          simp [hne, h12.symm]
      · have hewi : (ew i).1 = i.1 := by simp [ew, bullet1Equiv, hi1, hi2]
        simp only [hi1, hi2, ↓reduceIte]
        by_cases hij : i = j
        · subst hij; simp [hewi]
        · rw [if_neg hij]
          have hne : i.1 ≠ (ew j).1 := fun h => hij (ew.injective (Subtype.ext (hewi.trans h)))
          simp [hne]
  rw [hspec_eq_one, Matrix.det_one] at heval0
  exact one_ne_zero heval0

lemma deletedMatrix_col_sum {k : ℕ} {R : Type*} [CommRing R]
    (atts : Fin k → Attachment) (rates : DeletedParam k → R) (j : Fin (6 + k)) :
    ∑ i : Fin (6 + k), deletedMatrix atts rates i j =
      if j = liftBase k 5 then -rates (Sum.inl 12) else 0 := by
  simp only [deletedMatrix, parentMatrix, compartmentMatrix]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), if_pos rfl]
  have hoff : ∑ i ∈ Finset.univ.erase j,
      (if i = j then -parentLeakRate (extendDeletedRates rates) j -
          ∑ l ∈ Finset.univ.erase j, parentEdgeRate atts (extendDeletedRates rates) j l
       else parentEdgeRate atts (extendDeletedRates rates) j i) =
      ∑ i ∈ Finset.univ.erase j, parentEdgeRate atts (extendDeletedRates rates) j i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [if_neg (Finset.ne_of_mem_erase hi)]
  rw [hoff]
  have h12 : extendDeletedRates rates (Sum.inl 12) = rates (Sum.inl 12) := rfl
  simp only [parentLeakRate, h12]
  split_ifs <;> ring

lemma parentEdgeRate_base_to_base {k : ℕ} {R : Type*} [CommRing R]
    (atts : Fin k → Attachment) (rates : DeletedParam k → R) (u v : Fin 6) :
    parentEdgeRate atts (extendDeletedRates rates) (liftBase k u) (liftBase k v) =
      ∑ e : Fin 12,
        if u = (baseSurvivingEdge e).1 ∧ v = (baseSurvivingEdge e).2
        then rates (Sum.inl ⟨e.val, by omega⟩) else 0 := by
  unfold parentEdgeRate
  have ht0 : (if liftBase k u = liftBase k 0 ∧ liftBase k v = liftBase k 5
      then extendDeletedRates rates (Sum.inl 13) else 0) = 0 := by
    simp [extendDeletedRates]
  have hextra : (∑ w : Fin k,
      ((if liftBase k u = liftBase k (atts w).src1 ∧ liftBase k v = extraVertex k w
        then extendDeletedRates rates (Sum.inr (w, 0)) else 0) +
       (if liftBase k u = liftBase k (atts w).src2 ∧ liftBase k v = extraVertex k w
        then extendDeletedRates rates (Sum.inr (w, 1)) else 0) +
       (if liftBase k u = extraVertex k w ∧ liftBase k v = liftBase k (retVertex (atts w).retIsV)
        then extendDeletedRates rates (Sum.inr (w, 2)) else 0))) = 0 := by
    apply Finset.sum_eq_zero; intro w _
    simp [liftBase_ne_extraVertex]
  rw [ht0, hextra, add_zero, add_zero]
  apply Finset.sum_congr rfl
  intro e _
  have h13 : e.val < 13 := by omega
  simp [extendDeletedRates, h13, (liftBase_injective k).eq_iff]

set_option maxHeartbeats 600000 in
/-- Key algebraic deduction (`proof.md` §2 Bullets 1–3): if `X` has `X_{O·} = X_{·U} = X_{·V} = 0`
and `C = X A₀ - A₀ X` satisfies all missing-edge equations except `(O, U), (O, V)` and all
column-sum equations `j ≠ T, O`, then `∑ i, C i O = 0` automatically! -/
lemma col_sum_O_follows {k : ℕ} (atts : Fin k → Attachment)
    (X : Matrix (Fin (6 + k)) (Fin (6 + k)) (RatFuncField (DeletedParam k) ℚ))
    (hXO : ∀ j, X (liftBase k 2) j = 0)
    (hXU : ∀ i, X i (liftBase k 0) = 0)
    (hXV : ∀ i, X i (liftBase k 4) = 0)
    (hmiss : ∀ i j : Fin (6 + k), i ≠ j → (j, i) ∉ parentEdges atts →
      (i, j) ≠ (liftBase k 2, liftBase k 0) → (i, j) ≠ (liftBase k 2, liftBase k 4) →
      (X * deletedMatrix atts (fun p =>
          algebraMap (MvPolynomial (DeletedParam k) ℚ) (RatFuncField (DeletedParam k) ℚ)
            (MvPolynomial.X p)) -
        deletedMatrix atts (fun p =>
          algebraMap (MvPolynomial (DeletedParam k) ℚ) (RatFuncField (DeletedParam k) ℚ)
            (MvPolynomial.X p)) * X) i j = 0)
    (hcsum : ∀ j : Fin (6 + k), j ≠ liftBase k 5 → j ≠ liftBase k 2 →
      ∑ i : Fin (6 + k), (X * deletedMatrix atts (fun p =>
          algebraMap (MvPolynomial (DeletedParam k) ℚ) (RatFuncField (DeletedParam k) ℚ)
            (MvPolynomial.X p)) -
        deletedMatrix atts (fun p =>
          algebraMap (MvPolynomial (DeletedParam k) ℚ) (RatFuncField (DeletedParam k) ℚ)
            (MvPolynomial.X p)) * X) i j = 0) :
    ∑ i : Fin (6 + k), (X * deletedMatrix atts (fun p =>
        algebraMap (MvPolynomial (DeletedParam k) ℚ) (RatFuncField (DeletedParam k) ℚ)
          (MvPolynomial.X p)) -
      deletedMatrix atts (fun p =>
        algebraMap (MvPolynomial (DeletedParam k) ℚ) (RatFuncField (DeletedParam k) ℚ)
          (MvPolynomial.X p)) * X) i (liftBase k 2) = 0 := by
  let K := RatFuncField (DeletedParam k) ℚ
  let ι : MvPolynomial (DeletedParam k) ℚ →+* K := algebraMap _ _
  let rates : DeletedParam k → K := fun p => ι (MvPolynomial.X p)
  let A₀ : Matrix (Fin (6 + k)) (Fin (6 + k)) K := deletedMatrix atts rates
  let C : Matrix (Fin (6 + k)) (Fin (6 + k)) K := X * A₀ - A₀ * X
  let σ : Fin (6 + k) → K := fun j => ∑ i : Fin (6 + k), X i j
  have hrate_ne : ∀ p : DeletedParam k, rates p ≠ 0 := by
    intro p h
    have hx0 : (MvPolynomial.X p : MvPolynomial (DeletedParam k) ℚ) = 0 :=
      IsFractionRing.injective (MvPolynomial (DeletedParam k) ℚ) K (by
        change ι (MvPolynomial.X p) = ι 0
        rw [map_zero]; exact h)
    exact MvPolynomial.X_ne_zero p hx0
  have hσU : σ (liftBase k 0) = 0 := Finset.sum_eq_zero (fun i _ => hXU i)
  have hσV : σ (liftBase k 4) = 0 := Finset.sum_eq_zero (fun i _ => hXV i)
  have hcol_id : ∀ j : Fin (6 + k),
      ∑ i : Fin (6 + k), C i j =
        (∑ r : Fin (6 + k), σ r * A₀ r j) + rates (Sum.inl 12) * X (liftBase k 5) j := by
    intro j
    have h1 : ∑ i : Fin (6 + k), (X * A₀) i j = ∑ r : Fin (6 + k), σ r * A₀ r j := by
      simp only [Matrix.mul_apply]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r _; rw [← Finset.sum_mul]
    have h2 : ∑ i : Fin (6 + k), (A₀ * X) i j = -rates (Sum.inl 12) * X (liftBase k 5) j := by
      simp only [Matrix.mul_apply]
      rw [Finset.sum_comm]
      have h3 : ∀ r : Fin (6 + k), (∑ i : Fin (6 + k), A₀ i r * X r j) =
          (if r = liftBase k 5 then -rates (Sum.inl 12) else 0) * X r j := by
        intro r
        rw [← Finset.sum_mul, deletedMatrix_col_sum]
      simp_rw [h3, ite_mul, zero_mul]
      rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
    simp only [C, Matrix.sub_apply, Finset.sum_sub_distrib, h1, h2]
    ring
  -- Bullet 1: `∀ w : Fin k, ∀ i, X i (extraVertex k w) = 0`!
  have hXw : ∀ w : Fin k, ∀ i : Fin (6 + k), X i (extraVertex k w) = 0 := by
    intro w
    let v : Fin (6 + k) := liftBase k (retVertex (atts w).retIsV)
    let ρ : K := rates (Sum.inr (w, 2))
    have hAw : ∀ r : Fin (6 + k), A₀ r (extraVertex k w) =
        if r = extraVertex k w then -ρ else if r = v then ρ else 0 := by
      intro r
      have hedge_w : ∀ l : Fin (6 + k),
          parentEdgeRate atts (extendDeletedRates rates) (extraVertex k w) l =
            if l = v then ρ else 0 := by
        intro l
        unfold parentEdgeRate
        have hb : (∑ e : Fin 12,
            if extraVertex k w = liftBase k (baseSurvivingEdge e).1 ∧
              l = liftBase k (baseSurvivingEdge e).2
            then extendDeletedRates rates (Sum.inl e.castSucc.castSucc) else 0) = 0 :=
          Finset.sum_eq_zero (fun e _ => by simp [(liftBase_ne_extraVertex _ _).symm])
        have ht : (if extraVertex k w = liftBase k 0 ∧ l = liftBase k 5
            then extendDeletedRates rates (Sum.inl 13) else 0) = 0 := by
          simp [(liftBase_ne_extraVertex _ _).symm]
        have he : (∑ w' : Fin k,
            ((if extraVertex k w = liftBase k (atts w').src1 ∧ l = extraVertex k w'
              then extendDeletedRates rates (Sum.inr (w', 0)) else 0) +
             (if extraVertex k w = liftBase k (atts w').src2 ∧ l = extraVertex k w'
              then extendDeletedRates rates (Sum.inr (w', 1)) else 0) +
             (if extraVertex k w = extraVertex k w' ∧
                l = liftBase k (retVertex (atts w').retIsV)
              then extendDeletedRates rates (Sum.inr (w', 2)) else 0))) =
            if l = v then ρ else 0 := by
          rw [Finset.sum_eq_single w]
          · simp [extendDeletedRates, (liftBase_ne_extraVertex _ _).symm, v, ρ]
          · intro w' _ hne
            have hww : extraVertex k w ≠ extraVertex k w' := fun h =>
              hne (extraVertex_injective k h).symm
            simp [(liftBase_ne_extraVertex _ _).symm, hww]
          · intro h; exact (h (Finset.mem_univ w)).elim
        rw [hb, ht, he, zero_add, zero_add]
      have hleak_w : parentLeakRate (extendDeletedRates rates) (extraVertex k w) = 0 := by
        simp [parentLeakRate, (liftBase_ne_extraVertex 5 w).symm]
      simp only [A₀, deletedMatrix, parentMatrix, compartmentMatrix, hleak_w, neg_zero, zero_sub]
      by_cases hrw : r = extraVertex k w
      · subst hrw
        rw [if_pos rfl, if_pos rfl]
        have hsum : ∑ l ∈ Finset.univ.erase (extraVertex k w),
            parentEdgeRate atts (extendDeletedRates rates) (extraVertex k w) l = ρ := by
          simp_rw [hedge_w]
          rw [Finset.sum_ite_eq', if_pos (Finset.mem_erase.mpr ⟨liftBase_ne_extraVertex _ _, Finset.mem_univ _⟩)]
        rw [hsum]
      · rw [if_neg hrw, if_neg hrw, hedge_w r]
    have hXv : ∀ r, X r v = 0 := by
      cases hret : (atts w).retIsV
      · simpa [v, retVertex, hret] using hXU
      · simpa [v, retVertex, hret] using hXV
    have hCiw : ∀ i : Fin (6 + k), i ≠ extraVertex k w → i ≠ v → C i (extraVertex k w) = 0 := by
      intro i hiw hiv
      apply hmiss i (extraVertex k w) hiw
      · intro hmem
        simp only [parentEdges, deletedEdges, Finset.mem_insert, Finset.mem_union,
          Finset.mem_image, Finset.mem_univ, true_and] at hmem
        rcases hmem with h05 | ((⟨e, he⟩ | ⟨w', hw'⟩) | ⟨w', hw'⟩) | ⟨w', hw'⟩
        · exact (liftBase_ne_extraVertex 0 w).symm (congrArg Prod.fst h05)
        · exact liftBase_ne_extraVertex _ w (congrArg Prod.fst he)
        · exact liftBase_ne_extraVertex _ w (congrArg Prod.fst hw')
        · exact liftBase_ne_extraVertex _ w (congrArg Prod.fst hw')
        · have heq : w' = w := extraVertex_injective k (congrArg Prod.fst hw')
          subst heq
          exact hiv (congrArg Prod.snd hw').symm
      · intro h; exact (liftBase_ne_extraVertex 0 w).symm (congrArg Prod.snd h)
      · intro h; exact (liftBase_ne_extraVertex 4 w).symm (congrArg Prod.snd h)
    let ew := bullet1Equiv atts w
    let Rw := {i : Fin (6 + k) // i ≠ extraVertex k w ∧ i ≠ v}
    let Cw := {j : Fin (6 + k) // j ≠ extraVertex k w ∧ j ≠ liftBase k 2}
    let Mw : Matrix Rw Rw K :=
      (ρ • (1 : Matrix (Fin (6 + k)) (Fin (6 + k)) K) + A₀).submatrix
        (fun i : Rw => i.1) (fun j : Rw => (ew j).1)
    let y : Rw → K := fun j => X (ew j).1 (extraVertex k w)
    have hMwy : Mw.mulVec y = 0 := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Mw, y, Matrix.submatrix_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Pi.zero_apply]
      have h0 := hCiw i.1 i.2.1 i.2.2
      simp only [C, Matrix.sub_apply, Matrix.mul_apply] at h0
      have hXA : (∑ r : Fin (6 + k), X i.1 r * A₀ r (extraVertex k w)) =
          -ρ * X i.1 (extraVertex k w) := by
        simp_rw [hAw]
        rw [Finset.sum_eq_single (extraVertex k w)]
        · simp only [↓reduceIte]; ring
        · intro r _ hrw
          simp only [hrw, ↓reduceIte]
          by_cases hrv : r = v
          · subst hrv; simp [hXv i.1]
          · simp [hrv]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hXA] at h0
      have hfull : ∑ r : Fin (6 + k),
          ((if i.1 = r then ρ else 0) + A₀ i.1 r) * X r (extraVertex k w) = 0 := by
        simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte]
        have : -(ρ * X i.1 (extraVertex k w) + ∑ r, A₀ i.1 r * X r (extraVertex k w)) = 0 := by
          rw [← h0]; ring
        exact neg_eq_zero.mp this
      have hCw : ∑ j : Cw, ((if i.1 = j.1 then ρ else 0) + A₀ i.1 j.1) * X j.1 (extraVertex k w) =
          ∑ r : Fin (6 + k), ((if i.1 = r then ρ else 0) + A₀ i.1 r) * X r (extraVertex k w) := by
        rw [← Finset.sum_subtype (Finset.univ.filter fun r : Fin (6 + k) =>
            r ≠ extraVertex k w ∧ r ≠ liftBase k 2) (by intro r; simp)
            (fun r => ((if i.1 = r then ρ else 0) + A₀ i.1 r) * X r (extraVertex k w))]
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro r _ hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_not] at hr
        rcases hr with rfl | rfl
        · simp [i.2.1, hAw i.1, i.2.2]
        · rw [hXO, mul_zero]
      have hcomp : ∑ j : Rw,
          ((if i.1 = (ew j).1 then ρ else 0) + A₀ i.1 (ew j).1) * X (ew j).1 (extraVertex k w) =
          ∑ j : Cw, ((if i.1 = j.1 then ρ else 0) + A₀ i.1 j.1) * X j.1 (extraVertex k w) :=
        Equiv.sum_comp ew (fun j : Cw =>
          ((if i.1 = j.1 then ρ else 0) + A₀ i.1 j.1) * X j.1 (extraVertex k w))
      calc ∑ x : Rw, ((ρ * if i.1 = (ew x).1 then 1 else 0) + A₀ i.1 (ew x).1) *
            X (ew x).1 (extraVertex k w)
          = ∑ x : Rw, ((if i.1 = (ew x).1 then ρ else 0) + A₀ i.1 (ew x).1) *
              X (ew x).1 (extraVertex k w) := by
            apply Finset.sum_congr rfl; intro x _; split_ifs <;> simp
        _ = ∑ j : Cw, ((if i.1 = j.1 then ρ else 0) + A₀ i.1 j.1) * X j.1 (extraVertex k w) := hcomp
        _ = ∑ r : Fin (6 + k), ((if i.1 = r then ρ else 0) + A₀ i.1 r) * X r (extraVertex k w) := hCw
        _ = 0 := hfull
    have hy0 : y = 0 := by
      have hunit : IsUnit Mw.det := isUnit_iff_ne_zero.mpr (bullet1_submatrix_det_ne_zero atts w)
      calc y = (1 : Matrix Rw Rw K).mulVec y := (Matrix.one_mulVec y).symm
        _ = (Mw⁻¹ * Mw).mulVec y := by rw [Matrix.nonsing_inv_mul _ hunit]
        _ = Mw⁻¹.mulVec (Mw.mulVec y) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hMwy, Matrix.mulVec_zero]
    have hX_ne_w : ∀ r : Fin (6 + k), r ≠ extraVertex k w → X r (extraVertex k w) = 0 := by
      intro r hrw
      by_cases hrO : r = liftBase k 2
      · rw [hrO]; exact hXO _
      · let rc : Cw := ⟨r, hrw, hrO⟩
        have h1 := congrFun hy0 (ew.symm rc)
        simpa [y, rc] using h1
    have hX_ww : X (extraVertex k w) (extraVertex k w) = 0 := by
      have hsum_w := hcsum (extraVertex k w) (liftBase_ne_extraVertex 5 w).symm
        (liftBase_ne_extraVertex 2 w).symm
      rw [hcol_id (extraVertex k w)] at hsum_w
      have hXw5 : X (liftBase k 5) (extraVertex k w) = 0 :=
        hX_ne_w (liftBase k 5) (liftBase_ne_extraVertex 5 w)
      have hσ_w : σ (extraVertex k w) = X (extraVertex k w) (extraVertex k w) := by
        simp only [σ]
        rw [Finset.sum_eq_single (extraVertex k w)]
        · intro r _ hrw; exact hX_ne_w r hrw
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hσ_v : σ v = 0 := by
        cases hret : (atts w).retIsV <;> simp [v, retVertex, hret, hσU, hσV]
      have hsum_A : ∑ r : Fin (6 + k), σ r * A₀ r (extraVertex k w) =
          -ρ * X (extraVertex k w) (extraVertex k w) := by
        simp_rw [hAw]
        rw [Finset.sum_eq_single (extraVertex k w)]
        · simp [hσ_w, mul_comm]
        · intro r _ hrw
          simp only [hrw, ↓reduceIte]
          by_cases hrv : r = v
          · subst hrv; simp [hσ_v]
          · simp [hrv]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hsum_A, hXw5, mul_zero, add_zero] at hsum_w
      have hneg : -ρ ≠ 0 := neg_ne_zero.mpr (hrate_ne (Sum.inr (w, 2)))
      exact (mul_eq_zero.mp hsum_w).resolve_left hneg
    intro i
    by_cases hiw : i = extraVertex k w
    · rw [hiw]; exact hX_ww
    · exact hX_ne_w i hiw
  have hσw : ∀ w : Fin k, σ (extraVertex k w) = 0 := fun w =>
    Finset.sum_eq_zero (fun i _ => hXw w i)
  have hA_base : ∀ u v : Fin 6, u ≠ v →
      A₀ (liftBase k v) (liftBase k u) =
        ∑ e : Fin 12,
          if u = (baseSurvivingEdge e).1 ∧ v = (baseSurvivingEdge e).2
          then rates (Sum.inl ⟨e.val, by omega⟩) else 0 := by
    intro u v huv
    have hne : liftBase k v ≠ liftBase k u := fun h => huv (liftBase_injective k h).symm
    simp only [A₀, deletedMatrix, parentMatrix, compartmentMatrix, if_neg hne]
    exact parentEdgeRate_base_to_base atts rates u v
  have hσ_sum : ∀ u : Fin 6,
      ∑ r : Fin (6 + k), σ r * A₀ r (liftBase k u) =
        σ (liftBase k 1) * A₀ (liftBase k 1) (liftBase k u) +
        σ (liftBase k 2) * A₀ (liftBase k 2) (liftBase k u) +
        σ (liftBase k 3) * A₀ (liftBase k 3) (liftBase k u) +
        σ (liftBase k 5) * A₀ (liftBase k 5) (liftBase k u) := by
    intro u
    let S6 : Finset (Fin (6 + k)) := {liftBase k 1, liftBase k 2, liftBase k 3, liftBase k 5}
    rw [← Finset.sum_subset (Finset.subset_univ S6)]
    · have hne : ∀ a b : Fin 6, a ≠ b → liftBase k a ≠ liftBase k b :=
        fun a b h hab => h (liftBase_injective k hab)
      simp only [S6, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        hne 1 2 (by decide), hne 1 3 (by decide), hne 1 5 (by decide),
        hne 2 3 (by decide), hne 2 5 (by decide), hne 3 5 (by decide), or_self, not_false_eq_true]
      ring
    · intro r _ hr
      by_cases hr6 : r.val < 6
      · have hr_eq : r = liftBase k ⟨r.val, hr6⟩ := Fin.ext rfl
        rw [hr_eq] at hr ⊢
        have hv : r.val = 0 ∨ r.val = 4 := by
          simp only [S6, Finset.mem_insert, Finset.mem_singleton, not_or] at hr
          have h1 : r.val ≠ 1 := fun h => hr.1 (Fin.ext (by simp [liftBase, h]))
          have h2 : r.val ≠ 2 := fun h => hr.2.1 (Fin.ext (by simp [liftBase, h]))
          have h3 : r.val ≠ 3 := fun h => hr.2.2.1 (Fin.ext (by simp [liftBase, h]))
          have h5 : r.val ≠ 5 := fun h => hr.2.2.2 (Fin.ext (by simp [liftBase, h]))
          omega
        rcases hv with h0 | h4
        · have : (⟨r.val, hr6⟩ : Fin 6) = 0 := Fin.ext h0; rw [this, hσU, zero_mul]
        · have : (⟨r.val, hr6⟩ : Fin 6) = 4 := Fin.ext h4; rw [this, hσV, zero_mul]
      · have hr_eq : r = extraVertex k ⟨r.val - 6, by omega⟩ := Fin.ext (by simp [extraVertex]; omega)
        rw [hr_eq, hσw, zero_mul]
  have hA_B_V : A₀ (liftBase k 1) (liftBase k 4) = rates (Sum.inl 5) := by
    rw [hA_base 4 1 (by decide), Finset.sum_eq_single (5 : Fin 12)]
    · simp [baseSurvivingEdge]
    · intro e _ hne; fin_cases e <;> first | (exfalso; exact hne rfl) | simp [baseSurvivingEdge]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hA_O_V : A₀ (liftBase k 2) (liftBase k 4) = 0 := by
    rw [hA_base 4 2 (by decide)]; apply Finset.sum_eq_zero; intro e _; fin_cases e <;> simp [baseSurvivingEdge]
  have hA_S_V : A₀ (liftBase k 3) (liftBase k 4) = 0 := by
    rw [hA_base 4 3 (by decide)]; apply Finset.sum_eq_zero; intro e _; fin_cases e <;> simp [baseSurvivingEdge]
  have hA_T_V : A₀ (liftBase k 5) (liftBase k 4) = 0 := by
    rw [hA_base 4 5 (by decide)]; apply Finset.sum_eq_zero; intro e _; fin_cases e <;> simp [baseSurvivingEdge]
  have hA_B_U : A₀ (liftBase k 1) (liftBase k 0) = rates (Sum.inl 0) := by
    rw [hA_base 0 1 (by decide), Finset.sum_eq_single (0 : Fin 12)]
    · simp [baseSurvivingEdge]
    · intro e _ hne; fin_cases e <;> first | (exfalso; exact hne rfl) | simp [baseSurvivingEdge]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hA_O_U : A₀ (liftBase k 2) (liftBase k 0) = 0 := by
    rw [hA_base 0 2 (by decide)]; apply Finset.sum_eq_zero; intro e _; fin_cases e <;> simp [baseSurvivingEdge]
  have hA_S_U : A₀ (liftBase k 3) (liftBase k 0) = rates (Sum.inl 11) := by
    rw [hA_base 0 3 (by decide), Finset.sum_eq_single (11 : Fin 12)]
    · simp [baseSurvivingEdge]
    · intro e _ hne; fin_cases e <;> first | (exfalso; exact hne rfl) | simp [baseSurvivingEdge]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hA_T_U : A₀ (liftBase k 5) (liftBase k 0) = 0 := by
    rw [hA_base 0 5 (by decide)]; apply Finset.sum_eq_zero; intro e _; fin_cases e <;> simp [baseSurvivingEdge]
  have hA_O_B : A₀ (liftBase k 2) (liftBase k 1) = rates (Sum.inl 1) := by
    rw [hA_base 1 2 (by decide), Finset.sum_eq_single (1 : Fin 12)]
    · simp [baseSurvivingEdge]
    · intro e _ hne; fin_cases e <;> first | (exfalso; exact hne rfl) | simp [baseSurvivingEdge]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hA_S_B : A₀ (liftBase k 3) (liftBase k 1) = 0 := by
    rw [hA_base 1 3 (by decide)]; apply Finset.sum_eq_zero; intro e _; fin_cases e <;> simp [baseSurvivingEdge]
  have hA_T_B : A₀ (liftBase k 5) (liftBase k 1) = 0 := by
    rw [hA_base 1 5 (by decide)]; apply Finset.sum_eq_zero; intro e _; fin_cases e <;> simp [baseSurvivingEdge]
  have hA_T_O : A₀ (liftBase k 5) (liftBase k 2) = 0 := by
    rw [hA_base 2 5 (by decide)]; apply Finset.sum_eq_zero; intro e _; fin_cases e <;> simp [baseSurvivingEdge]
  -- Bullet 2: `σ B = 0`, `σ S = 0`, `X S B = 0`, `X T B = 0`!
  have hσB : σ (liftBase k 1) = 0 := by
    have hV := hcsum (liftBase k 4)
      (fun h => (by decide : (4 : Fin 6) ≠ 5) (liftBase_injective k h))
      (fun h => (by decide : (4 : Fin 6) ≠ 2) (liftBase_injective k h))
    rw [hcol_id, hσ_sum, hA_B_V, hA_O_V, hA_S_V, hA_T_V, hXV] at hV
    simp only [mul_zero, add_zero] at hV
    exact (mul_eq_zero.mp hV).resolve_right (hrate_ne (Sum.inl 5))
  have hσS : σ (liftBase k 3) = 0 := by
    have hU := hcsum (liftBase k 0)
      (fun h => (by decide : (0 : Fin 6) ≠ 5) (liftBase_injective k h))
      (fun h => (by decide : (0 : Fin 6) ≠ 2) (liftBase_injective k h))
    rw [hcol_id, hσ_sum, hA_B_U, hA_O_U, hA_S_U, hA_T_U, hσB, hXU] at hU
    simp only [zero_mul, mul_zero, add_zero, zero_add] at hU
    exact (mul_eq_zero.mp hU).resolve_right (hrate_ne (Sum.inl 11))
  have hX_not_edge_V : ∀ r : Fin (6 + k), r = liftBase k 3 ∨ r = liftBase k 5 →
      X r (liftBase k 1) = 0 := by
    intro r hr
    have hCV : C r (liftBase k 4) = 0 := by
      apply hmiss r (liftBase k 4)
      · rcases hr with rfl | rfl
        · exact fun h => (by decide : (3 : Fin 6) ≠ 4) (liftBase_injective k h)
        · exact fun h => (by decide : (5 : Fin 6) ≠ 4) (liftBase_injective k h)
      · intro hmem
        simp only [parentEdges, deletedEdges, Finset.mem_insert, Finset.mem_union,
          Finset.mem_image, Finset.mem_univ, true_and] at hmem
        rcases hr with rfl | rfl
        · rcases hmem with h05 | ((⟨e, he⟩ | ⟨w, hw⟩) | ⟨w, hw⟩) | ⟨w, hw⟩
          · exact (by decide : (4 : Fin 6) ≠ 0) (liftBase_injective k (congrArg Prod.fst h05))
          · have h1 := liftBase_injective k (congrArg Prod.fst he)
            have h2 := liftBase_injective k (congrArg Prod.snd he)
            fin_cases e <;> simp [baseSurvivingEdge] at h1 h2
          · exact liftBase_ne_extraVertex 3 w (congrArg Prod.snd hw).symm
          · exact liftBase_ne_extraVertex 3 w (congrArg Prod.snd hw).symm
          · exact liftBase_ne_extraVertex 4 w (congrArg Prod.fst hw).symm
        · rcases hmem with h05 | ((⟨e, he⟩ | ⟨w, hw⟩) | ⟨w, hw⟩) | ⟨w, hw⟩
          · exact (by decide : (4 : Fin 6) ≠ 0) (liftBase_injective k (congrArg Prod.fst h05))
          · have h1 := liftBase_injective k (congrArg Prod.fst he)
            have h2 := liftBase_injective k (congrArg Prod.snd he)
            fin_cases e <;> simp [baseSurvivingEdge] at h1 h2
          · exact liftBase_ne_extraVertex 5 w (congrArg Prod.snd hw).symm
          · exact liftBase_ne_extraVertex 5 w (congrArg Prod.snd hw).symm
          · exact liftBase_ne_extraVertex 4 w (congrArg Prod.fst hw).symm
      · intro h; exact (by decide : (4 : Fin 6) ≠ 0) (liftBase_injective k (congrArg Prod.snd h))
      · intro h
        rcases hr with rfl | rfl
        · exact (by decide : (3 : Fin 6) ≠ 2) (liftBase_injective k (congrArg Prod.fst h))
        · exact (by decide : (5 : Fin 6) ≠ 2) (liftBase_injective k (congrArg Prod.fst h))
    simp only [C, Matrix.sub_apply, Matrix.mul_apply] at hCV
    have hAX : (∑ l : Fin (6 + k), A₀ r l * X l (liftBase k 4)) = 0 :=
      Finset.sum_eq_zero (fun l _ => by rw [hXV l, mul_zero])
    have hXA : (∑ l : Fin (6 + k), X r l * A₀ l (liftBase k 4)) =
        X r (liftBase k 1) * rates (Sum.inl 5) := by
      rw [Finset.sum_eq_single (liftBase k 1)]
      · rw [hA_B_V]
      · intro l _ hl1
        by_cases hl6 : l.val < 6
        · have hl_eq : l = liftBase k ⟨l.val, hl6⟩ := Fin.ext rfl
          rw [hl_eq] at hl1 ⊢
          have hval : l.val = 0 ∨ l.val = 2 ∨ l.val = 3 ∨ l.val = 4 ∨ l.val = 5 := by
            have : l.val ≠ 1 := fun h => hl1 (Fin.ext (by simp [liftBase, h]))
            omega
          rcases hval with h | h | h | h | h
          · have : (⟨l.val, hl6⟩ : Fin 6) = 0 := Fin.ext h; rw [this, hXU, zero_mul]
          · have : (⟨l.val, hl6⟩ : Fin 6) = 2 := Fin.ext h; rw [this, hA_O_V, mul_zero]
          · have : (⟨l.val, hl6⟩ : Fin 6) = 3 := Fin.ext h; rw [this, hA_S_V, mul_zero]
          · have : (⟨l.val, hl6⟩ : Fin 6) = 4 := Fin.ext h; rw [this, hXV, zero_mul]
          · have : (⟨l.val, hl6⟩ : Fin 6) = 5 := Fin.ext h; rw [this, hA_T_V, mul_zero]
        · have hl_eq : l = extraVertex k ⟨l.val - 6, by omega⟩ := Fin.ext (by simp [extraVertex]; omega)
          rw [hl_eq, hXw, zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hXA, hAX, sub_zero] at hCV
    exact (mul_eq_zero.mp hCV).resolve_right (hrate_ne (Sum.inl 5))
  have hXSB : X (liftBase k 3) (liftBase k 1) = 0 := hX_not_edge_V _ (Or.inl rfl)
  have hXTB : X (liftBase k 5) (liftBase k 1) = 0 := hX_not_edge_V _ (Or.inr rfl)
  -- Bullet 3: `σ O = 0`, `X T O = 0`, hence `∑ i, C i O = 0`!
  have hσO : σ (liftBase k 2) = 0 := by
    have hB := hcsum (liftBase k 1)
      (fun h => (by decide : (1 : Fin 6) ≠ 5) (liftBase_injective k h))
      (fun h => (by decide : (1 : Fin 6) ≠ 2) (liftBase_injective k h))
    rw [hcol_id, hσ_sum, hA_O_B, hA_S_B, hA_T_B, hσB, hXTB] at hB
    simp only [zero_mul, mul_zero, add_zero, zero_add] at hB
    exact (mul_eq_zero.mp hB).resolve_right (hrate_ne (Sum.inl 1))
  have hXTO : X (liftBase k 5) (liftBase k 2) = 0 := by
    have hCTB : C (liftBase k 5) (liftBase k 1) = 0 := by
      apply hmiss (liftBase k 5) (liftBase k 1)
      · exact fun h => (by decide : (5 : Fin 6) ≠ 1) (liftBase_injective k h)
      · intro hmem
        simp only [parentEdges, deletedEdges, Finset.mem_insert, Finset.mem_union,
          Finset.mem_image, Finset.mem_univ, true_and] at hmem
        rcases hmem with h05 | ((⟨e, he⟩ | ⟨w, hw⟩) | ⟨w, hw⟩) | ⟨w, hw⟩
        · exact (by decide : (1 : Fin 6) ≠ 0) (liftBase_injective k (congrArg Prod.fst h05))
        · have h1 := liftBase_injective k (congrArg Prod.fst he)
          have h2 := liftBase_injective k (congrArg Prod.snd he)
          fin_cases e <;> simp [baseSurvivingEdge] at h1 h2
        · exact liftBase_ne_extraVertex 5 w (congrArg Prod.snd hw).symm
        · exact liftBase_ne_extraVertex 5 w (congrArg Prod.snd hw).symm
        · exact liftBase_ne_extraVertex 1 w (congrArg Prod.fst hw).symm
      · intro h; exact (by decide : (1 : Fin 6) ≠ 0) (liftBase_injective k (congrArg Prod.snd h))
      · intro h; exact (by decide : (1 : Fin 6) ≠ 4) (liftBase_injective k (congrArg Prod.snd h))
    simp only [C, Matrix.sub_apply, Matrix.mul_apply] at hCTB
    have hXA : (∑ l : Fin (6 + k), X (liftBase k 5) l * A₀ l (liftBase k 1)) =
        X (liftBase k 5) (liftBase k 2) * rates (Sum.inl 1) := by
      rw [Finset.sum_eq_single (liftBase k 2)]
      · rw [hA_O_B]
      · intro l _ hl2
        by_cases hl6 : l.val < 6
        · have hl_eq : l = liftBase k ⟨l.val, hl6⟩ := Fin.ext rfl
          rw [hl_eq] at hl2 ⊢
          have hval : l.val = 0 ∨ l.val = 1 ∨ l.val = 3 ∨ l.val = 4 ∨ l.val = 5 := by
            have : l.val ≠ 2 := fun h => hl2 (Fin.ext (by simp [liftBase, h]))
            omega
          rcases hval with h | h | h | h | h
          · have : (⟨l.val, hl6⟩ : Fin 6) = 0 := Fin.ext h; rw [this, hXU, zero_mul]
          · have : (⟨l.val, hl6⟩ : Fin 6) = 1 := Fin.ext h; rw [this, hXTB, zero_mul]
          · have : (⟨l.val, hl6⟩ : Fin 6) = 3 := Fin.ext h; rw [this, hA_S_B, mul_zero]
          · have : (⟨l.val, hl6⟩ : Fin 6) = 4 := Fin.ext h; rw [this, hXV, zero_mul]
          · have : (⟨l.val, hl6⟩ : Fin 6) = 5 := Fin.ext h; rw [this, hA_T_B, mul_zero]
        · have hl_eq : l = extraVertex k ⟨l.val - 6, by omega⟩ := Fin.ext (by simp [extraVertex]; omega)
          rw [hl_eq, hXw, zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hAX : (∑ l : Fin (6 + k), A₀ (liftBase k 5) l * X l (liftBase k 1)) = 0 := by
      apply Finset.sum_eq_zero
      intro l _
      by_cases hl6 : l.val < 6
      · have hl_eq : l = liftBase k ⟨l.val, hl6⟩ := Fin.ext rfl
        rw [hl_eq]
        have hval : l.val = 0 ∨ l.val = 1 ∨ l.val = 2 ∨ l.val = 3 ∨ l.val = 4 ∨ l.val = 5 := by omega
        rcases hval with h | h | h | h | h | h
        · have : (⟨l.val, hl6⟩ : Fin 6) = 0 := Fin.ext h; rw [this, hA_T_U, zero_mul]
        · have : (⟨l.val, hl6⟩ : Fin 6) = 1 := Fin.ext h; rw [this, hA_T_B, zero_mul]
        · have : (⟨l.val, hl6⟩ : Fin 6) = 2 := Fin.ext h; rw [this, hXO, mul_zero]
        · have : (⟨l.val, hl6⟩ : Fin 6) = 3 := Fin.ext h; rw [this, hXSB, mul_zero]
        · have : (⟨l.val, hl6⟩ : Fin 6) = 4 := Fin.ext h; rw [this, hA_T_V, zero_mul]
        · have : (⟨l.val, hl6⟩ : Fin 6) = 5 := Fin.ext h; rw [this, hXTB, mul_zero]
      · have hl_eq : l = extraVertex k ⟨l.val - 6, by omega⟩ := Fin.ext (by simp [extraVertex]; omega)
        rw [hl_eq]
        let w0 : Fin k := ⟨l.val - 6, by omega⟩
        have hATw : A₀ (liftBase k 5) (extraVertex k w0) = 0 := by
          have hne : liftBase k 5 ≠ extraVertex k w0 := liftBase_ne_extraVertex 5 w0
          simp only [A₀, deletedMatrix, parentMatrix, compartmentMatrix, if_neg hne]
          unfold parentEdgeRate
          have hb : (∑ e : Fin 12,
              if extraVertex k w0 = liftBase k (baseSurvivingEdge e).1 ∧
                liftBase k 5 = liftBase k (baseSurvivingEdge e).2
              then extendDeletedRates rates (Sum.inl e.castSucc.castSucc) else 0) = 0 :=
            Finset.sum_eq_zero (fun e _ => by simp [(liftBase_ne_extraVertex _ w0).symm])
          have ht : (if extraVertex k w0 = liftBase k 0 ∧ liftBase k 5 = liftBase k 5
              then extendDeletedRates rates (Sum.inl 13) else 0) = 0 := by
            simp [(liftBase_ne_extraVertex 0 w0).symm]
          have he : (∑ w' : Fin k,
              ((if extraVertex k w0 = liftBase k (atts w').src1 ∧ liftBase k 5 = extraVertex k w'
                then extendDeletedRates rates (Sum.inr (w', 0)) else 0) +
               (if extraVertex k w0 = liftBase k (atts w').src2 ∧ liftBase k 5 = extraVertex k w'
                then extendDeletedRates rates (Sum.inr (w', 1)) else 0) +
               (if extraVertex k w0 = extraVertex k w' ∧
                  liftBase k 5 = liftBase k (retVertex (atts w').retIsV)
                then extendDeletedRates rates (Sum.inr (w', 2)) else 0))) = 0 := by
            apply Finset.sum_eq_zero
            intro w' _
            have h5ret : liftBase k 5 ≠ liftBase k (retVertex (atts w').retIsV) :=
              fun h => retVertex_ne_5 (atts w').retIsV (liftBase_injective k h).symm
            simp [(liftBase_ne_extraVertex _ w0).symm, h5ret]
          rw [hb, ht, he, add_zero, add_zero]
        rw [hATw, zero_mul]
    rw [hXA, hAX, sub_zero] at hCTB
    exact (mul_eq_zero.mp hCTB).resolve_right (hrate_ne (Sum.inl 1))
  change ∑ i : Fin (6 + k), C i (liftBase k 2) = 0
  rw [hcol_id, hσ_sum, hσB, hσO, hσS, hA_T_O, hXTO]
  simp

/-! ### 6. Reconstructing a Perturbation Vector `v` from an Allowed `C` and Dimension Count (`C2`) -/

lemma card_parentEdges {k : ℕ} (atts : Fin k → Attachment)
    (hvalid : ∀ w : Fin k, IsValidAttachment (atts w)) :
    (parentEdges atts).card = 13 + 3 * k := by
  let E0 := Finset.univ.image (fun e : Fin 12 =>
    (liftBase k (baseSurvivingEdge e).1, liftBase k (baseSurvivingEdge e).2))
  let E1 := Finset.univ.image (fun w : Fin k => (liftBase k (atts w).src1, extraVertex k w))
  let E2 := Finset.univ.image (fun w : Fin k => (liftBase k (atts w).src2, extraVertex k w))
  let E3 := Finset.univ.image (fun w : Fin k =>
    (extraVertex k w, liftBase k (retVertex (atts w).retIsV)))
  have hE0 : E0.card = 12 := by
    rw [Finset.card_image_of_injective _ (fun a b h => baseSurvivingEdge_injective (Prod.ext
      (liftBase_injective k (congrArg Prod.fst h)) (liftBase_injective k (congrArg Prod.snd h)))),
      Finset.card_univ, Fintype.card_fin]
  have hE1 : E1.card = k := by
    rw [Finset.card_image_of_injective _ (fun a b h => extraVertex_injective k (congrArg Prod.snd h)),
      Finset.card_univ, Fintype.card_fin]
  have hE2 : E2.card = k := by
    rw [Finset.card_image_of_injective _ (fun a b h => extraVertex_injective k (congrArg Prod.snd h)),
      Finset.card_univ, Fintype.card_fin]
  have hE3 : E3.card = k := by
    rw [Finset.card_image_of_injective _ (fun a b h => extraVertex_injective k (congrArg Prod.fst h)),
      Finset.card_univ, Fintype.card_fin]
  have hd01 : Disjoint E0 E1 := Finset.disjoint_left.mpr fun x h0 h1 => by
    rcases Finset.mem_image.mp h0 with ⟨e, _, rfl⟩
    rcases Finset.mem_image.mp h1 with ⟨w, _, hw⟩
    exact liftBase_ne_extraVertex _ w (congrArg Prod.snd hw).symm
  have hd01_2 : Disjoint (E0 ∪ E1) E2 := Finset.disjoint_left.mpr fun x h01 h2 => by
    rcases Finset.mem_image.mp h2 with ⟨w, _, rfl⟩
    rcases Finset.mem_union.mp h01 with h0 | h1
    · rcases Finset.mem_image.mp h0 with ⟨e, _, he⟩
      exact liftBase_ne_extraVertex _ w (congrArg Prod.snd he)
    · rcases Finset.mem_image.mp h1 with ⟨w', _, hw'⟩
      have hww : w' = w := extraVertex_injective k (congrArg Prod.snd hw')
      subst hww
      exact (hvalid w').1 (liftBase_injective k (congrArg Prod.fst hw'))
  have hd012_3 : Disjoint (E0 ∪ E1 ∪ E2) E3 := Finset.disjoint_left.mpr fun x h012 h3 => by
    rcases Finset.mem_image.mp h3 with ⟨w, _, rfl⟩
    rcases Finset.mem_union.mp h012 with h01 | h2
    · rcases Finset.mem_union.mp h01 with h0 | h1
      · rcases Finset.mem_image.mp h0 with ⟨e, _, he⟩
        exact liftBase_ne_extraVertex _ w (congrArg Prod.fst he)
      · rcases Finset.mem_image.mp h1 with ⟨w', _, hw'⟩
        exact liftBase_ne_extraVertex _ w (congrArg Prod.fst hw')
    · rcases Finset.mem_image.mp h2 with ⟨w', _, hw'⟩
      exact liftBase_ne_extraVertex _ w (congrArg Prod.fst hw')
  have hnot05 : (liftBase k 0, liftBase k 5) ∉ deletedEdges atts := by
    intro hmem
    simp only [deletedEdges, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hmem
    rcases hmem with ((⟨e, he⟩ | ⟨w, hw⟩) | ⟨w, hw⟩) | ⟨w, hw⟩
    · exact baseSurvivingEdge_ne_0_5 e (Prod.ext (liftBase_injective k (congrArg Prod.fst he))
        (liftBase_injective k (congrArg Prod.snd he)))
    · exact liftBase_ne_extraVertex 5 w (congrArg Prod.snd hw).symm
    · exact liftBase_ne_extraVertex 5 w (congrArg Prod.snd hw).symm
    · exact liftBase_ne_extraVertex 0 w (congrArg Prod.fst hw).symm
  rw [parentEdges, Finset.card_insert_of_notMem hnot05]
  change (E0 ∪ E1 ∪ E2 ∪ E3).card + 1 = 13 + 3 * k
  rw [Finset.card_union_of_disjoint hd012_3, Finset.card_union_of_disjoint hd01_2,
    Finset.card_union_of_disjoint hd01, hE0, hE1, hE2, hE3]
  omega

/-- Reconstruct a parameter variation vector `v : ParentParam k → K` from any matrix `C`
satisfying the allowed-perturbation equations. -/
def recoverParentRates {k : ℕ} {K : Type*} [CommRing K]
    (atts : Fin k → Attachment) (C : Matrix (Fin (6 + k)) (Fin (6 + k)) K) :
    ParentParam k → K
  | Sum.inl j =>
      if hj : j.val < 12 then
        C (liftBase k (baseSurvivingEdge ⟨j.val, hj⟩).2)
          (liftBase k (baseSurvivingEdge ⟨j.val, hj⟩).1)
      else if j.val = 12 then
        -(∑ i : Fin (6 + k), C i (liftBase k 5))
      else
        C (liftBase k 5) (liftBase k 0)
  | Sum.inr (w, 0) => C (extraVertex k w) (liftBase k (atts w).src1)
  | Sum.inr (w, 1) => C (extraVertex k w) (liftBase k (atts w).src2)
  | Sum.inr (w, 2) => C (liftBase k (retVertex (atts w).retIsV)) (extraVertex k w)

lemma parentMatrix_recoverParentRates {k : ℕ} {K : Type*} [CommRing K]
    (atts : Fin k → Attachment) (hvalid : ∀ w : Fin k, IsValidAttachment (atts w))
    (C : Matrix (Fin (6 + k)) (Fin (6 + k)) K)
    (hmiss : ∀ i j : Fin (6 + k), i ≠ j → (j, i) ∉ parentEdges atts → C i j = 0)
    (hcsum : ∀ j : Fin (6 + k), j ≠ liftBase k 5 → ∑ i : Fin (6 + k), C i j = 0) :
    parentMatrix atts (recoverParentRates atts C) = C := by
  let r := recoverParentRates atts C
  have hedge : ∀ u v : Fin (6 + k), u ≠ v → parentEdgeRate atts r u v = C v u := by
    intro u v huv
    by_cases hmem : (u, v) ∈ parentEdges atts
    · simp only [parentEdges, deletedEdges, Finset.mem_insert, Finset.mem_union,
        Finset.mem_image, Finset.mem_univ, true_and] at hmem
      unfold parentEdgeRate
      rcases hmem with h05 | ((⟨e0, he0⟩ | ⟨w0, hw0⟩) | ⟨w0, hw0⟩) | ⟨w0, hw0⟩
      · rcases Prod.mk.inj h05 with ⟨rfl, rfl⟩
        have hb : (∑ e : Fin 12,
            if liftBase k 0 = liftBase k (baseSurvivingEdge e).1 ∧
              liftBase k 5 = liftBase k (baseSurvivingEdge e).2
            then r (Sum.inl e.castSucc.castSucc) else 0) = 0 := by
          apply Finset.sum_eq_zero; intro e _
          split_ifs with h
          · exfalso; exact baseSurvivingEdge_ne_0_5 e
              (Prod.ext (liftBase_injective k h.1).symm (liftBase_injective k h.2).symm)
          · rfl
        have he : (∑ w : Fin k,
            ((if liftBase k 0 = liftBase k (atts w).src1 ∧ liftBase k 5 = extraVertex k w
              then r (Sum.inr (w, 0)) else 0) +
             (if liftBase k 0 = liftBase k (atts w).src2 ∧ liftBase k 5 = extraVertex k w
              then r (Sum.inr (w, 1)) else 0) +
             (if liftBase k 0 = extraVertex k w ∧
                liftBase k 5 = liftBase k (retVertex (atts w).retIsV)
              then r (Sum.inr (w, 2)) else 0))) = 0 :=
          Finset.sum_eq_zero (fun w _ => by
            simp [liftBase_ne_extraVertex 0 w, liftBase_ne_extraVertex 5 w])
        rw [hb, he, zero_add, add_zero, if_pos ⟨rfl, rfl⟩]
        simp [r, recoverParentRates]
      · rcases Prod.mk.inj he0 with ⟨rfl, rfl⟩
        have hb : (∑ e : Fin 12,
            if liftBase k (baseSurvivingEdge e0).1 = liftBase k (baseSurvivingEdge e).1 ∧
              liftBase k (baseSurvivingEdge e0).2 = liftBase k (baseSurvivingEdge e).2
            then r (Sum.inl e.castSucc.castSucc) else 0) =
            C (liftBase k (baseSurvivingEdge e0).2) (liftBase k (baseSurvivingEdge e0).1) := by
          rw [Finset.sum_eq_single e0]
          · simp [r, recoverParentRates, e0.isLt]
          · intro e _ hne
            split_ifs with h
            · exfalso; exact hne (baseSurvivingEdge_injective
                (Prod.ext (liftBase_injective k h.1).symm (liftBase_injective k h.2).symm))
            · rfl
          · intro h; exact (h (Finset.mem_univ e0)).elim
        have ht : (if liftBase k (baseSurvivingEdge e0).1 = liftBase k 0 ∧
            liftBase k (baseSurvivingEdge e0).2 = liftBase k 5
            then r (Sum.inl 13) else 0) = 0 := by
          split_ifs with h
          · exfalso; exact baseSurvivingEdge_ne_0_5 e0
              (Prod.ext (liftBase_injective k h.1) (liftBase_injective k h.2))
          · rfl
        have he : (∑ w : Fin k,
            ((if liftBase k (baseSurvivingEdge e0).1 = liftBase k (atts w).src1 ∧
                liftBase k (baseSurvivingEdge e0).2 = extraVertex k w
              then r (Sum.inr (w, 0)) else 0) +
             (if liftBase k (baseSurvivingEdge e0).1 = liftBase k (atts w).src2 ∧
                liftBase k (baseSurvivingEdge e0).2 = extraVertex k w
              then r (Sum.inr (w, 1)) else 0) +
             (if liftBase k (baseSurvivingEdge e0).1 = extraVertex k w ∧
                liftBase k (baseSurvivingEdge e0).2 = liftBase k (retVertex (atts w).retIsV)
              then r (Sum.inr (w, 2)) else 0))) = 0 :=
          Finset.sum_eq_zero (fun w _ => by simp [liftBase_ne_extraVertex])
        rw [hb, ht, he, add_zero, add_zero]
      · rcases Prod.mk.inj hw0 with ⟨rfl, rfl⟩
        have hb : (∑ e : Fin 12,
            if liftBase k (atts w0).src1 = liftBase k (baseSurvivingEdge e).1 ∧
              extraVertex k w0 = liftBase k (baseSurvivingEdge e).2
            then r (Sum.inl e.castSucc.castSucc) else 0) = 0 :=
          Finset.sum_eq_zero (fun e _ => by simp [(liftBase_ne_extraVertex _ w0).symm])
        have ht : (if liftBase k (atts w0).src1 = liftBase k 0 ∧
            extraVertex k w0 = liftBase k 5 then r (Sum.inl 13) else 0) = 0 := by
          simp [(liftBase_ne_extraVertex 5 w0).symm]
        have he : (∑ w : Fin k,
            ((if liftBase k (atts w0).src1 = liftBase k (atts w).src1 ∧
                extraVertex k w0 = extraVertex k w then r (Sum.inr (w, 0)) else 0) +
             (if liftBase k (atts w0).src1 = liftBase k (atts w).src2 ∧
                extraVertex k w0 = extraVertex k w then r (Sum.inr (w, 1)) else 0) +
             (if liftBase k (atts w0).src1 = extraVertex k w ∧
                extraVertex k w0 = liftBase k (retVertex (atts w).retIsV)
              then r (Sum.inr (w, 2)) else 0))) = C (extraVertex k w0) (liftBase k (atts w0).src1) := by
          rw [Finset.sum_eq_single w0]
          · have h12 : liftBase k (atts w0).src1 ≠ liftBase k (atts w0).src2 := fun h =>
              (hvalid w0).1 (liftBase_injective k h)
            simp [r, recoverParentRates, h12, liftBase_ne_extraVertex]
          · intro w _ hne
            have hww : extraVertex k w0 ≠ extraVertex k w := fun h =>
              hne (extraVertex_injective k h).symm
            simp [hww, liftBase_ne_extraVertex]
          · intro h; exact (h (Finset.mem_univ w0)).elim
        rw [hb, ht, he, zero_add, zero_add]
      · rcases Prod.mk.inj hw0 with ⟨rfl, rfl⟩
        have hb : (∑ e : Fin 12,
            if liftBase k (atts w0).src2 = liftBase k (baseSurvivingEdge e).1 ∧
              extraVertex k w0 = liftBase k (baseSurvivingEdge e).2
            then r (Sum.inl e.castSucc.castSucc) else 0) = 0 :=
          Finset.sum_eq_zero (fun e _ => by simp [(liftBase_ne_extraVertex _ w0).symm])
        have ht : (if liftBase k (atts w0).src2 = liftBase k 0 ∧
            extraVertex k w0 = liftBase k 5 then r (Sum.inl 13) else 0) = 0 := by
          simp [(liftBase_ne_extraVertex 5 w0).symm]
        have he : (∑ w : Fin k,
            ((if liftBase k (atts w0).src2 = liftBase k (atts w).src1 ∧
                extraVertex k w0 = extraVertex k w then r (Sum.inr (w, 0)) else 0) +
             (if liftBase k (atts w0).src2 = liftBase k (atts w).src2 ∧
                extraVertex k w0 = extraVertex k w then r (Sum.inr (w, 1)) else 0) +
             (if liftBase k (atts w0).src2 = extraVertex k w ∧
                extraVertex k w0 = liftBase k (retVertex (atts w).retIsV)
              then r (Sum.inr (w, 2)) else 0))) = C (extraVertex k w0) (liftBase k (atts w0).src2) := by
          rw [Finset.sum_eq_single w0]
          · have h21 : liftBase k (atts w0).src2 ≠ liftBase k (atts w0).src1 := fun h =>
              (hvalid w0).1 (liftBase_injective k h).symm
            simp [r, recoverParentRates, h21, liftBase_ne_extraVertex]
          · intro w _ hne
            have hww : extraVertex k w0 ≠ extraVertex k w := fun h =>
              hne (extraVertex_injective k h).symm
            simp [hww, liftBase_ne_extraVertex]
          · intro h; exact (h (Finset.mem_univ w0)).elim
        rw [hb, ht, he, zero_add, zero_add]
      · rcases Prod.mk.inj hw0 with ⟨rfl, rfl⟩
        have hb : (∑ e : Fin 12,
            if extraVertex k w0 = liftBase k (baseSurvivingEdge e).1 ∧
              liftBase k (retVertex (atts w0).retIsV) = liftBase k (baseSurvivingEdge e).2
            then r (Sum.inl e.castSucc.castSucc) else 0) = 0 :=
          Finset.sum_eq_zero (fun e _ => by simp [(liftBase_ne_extraVertex _ w0).symm])
        have ht : (if extraVertex k w0 = liftBase k 0 ∧
            liftBase k (retVertex (atts w0).retIsV) = liftBase k 5
            then r (Sum.inl 13) else 0) = 0 := by
          simp [(liftBase_ne_extraVertex 0 w0).symm]
        have he : (∑ w : Fin k,
            ((if extraVertex k w0 = liftBase k (atts w).src1 ∧
                liftBase k (retVertex (atts w0).retIsV) = extraVertex k w
              then r (Sum.inr (w, 0)) else 0) +
             (if extraVertex k w0 = liftBase k (atts w).src2 ∧
                liftBase k (retVertex (atts w0).retIsV) = extraVertex k w
              then r (Sum.inr (w, 1)) else 0) +
             (if extraVertex k w0 = extraVertex k w ∧
                liftBase k (retVertex (atts w0).retIsV) = liftBase k (retVertex (atts w).retIsV)
              then r (Sum.inr (w, 2)) else 0))) =
            C (liftBase k (retVertex (atts w0).retIsV)) (extraVertex k w0) := by
          rw [Finset.sum_eq_single w0]
          · simp [r, recoverParentRates, (liftBase_ne_extraVertex _ w0).symm]
          · intro w _ hne
            have hww : extraVertex k w0 ≠ extraVertex k w := fun h =>
              hne (extraVertex_injective k h).symm
            simp [hww, (liftBase_ne_extraVertex _ w0).symm]
          · intro h; exact (h (Finset.mem_univ w0)).elim
        rw [hb, ht, he, zero_add, zero_add]
    · rw [hmiss v u (Ne.symm huv) hmem]
      unfold parentEdgeRate
      have hb : (∑ e : Fin 12,
          if u = liftBase k (baseSurvivingEdge e).1 ∧ v = liftBase k (baseSurvivingEdge e).2
          then r (Sum.inl e.castSucc.castSucc) else 0) = 0 := by
        apply Finset.sum_eq_zero; intro e _
        split_ifs with h
        · exfalso; exact hmem (deletedEdges_subset_parentEdges atts (by
            rw [h.1, h.2]; exact mem_deletedEdges_base atts e))
        · rfl
      have ht : (if u = liftBase k 0 ∧ v = liftBase k 5 then r (Sum.inl 13) else 0) = 0 := by
        split_ifs with h
        · exfalso; exact hmem (by rw [h.1, h.2, parentEdges]; exact Finset.mem_insert_self _ _)
        · rfl
      have he : (∑ w : Fin k,
          ((if u = liftBase k (atts w).src1 ∧ v = extraVertex k w then r (Sum.inr (w, 0)) else 0) +
           (if u = liftBase k (atts w).src2 ∧ v = extraVertex k w then r (Sum.inr (w, 1)) else 0) +
           (if u = extraVertex k w ∧ v = liftBase k (retVertex (atts w).retIsV)
            then r (Sum.inr (w, 2)) else 0))) = 0 := by
        apply Finset.sum_eq_zero; intro w _
        have h1 : ¬(u = liftBase k (atts w).src1 ∧ v = extraVertex k w) := fun h =>
          hmem (deletedEdges_subset_parentEdges atts (by rw [h.1, h.2]; exact mem_deletedEdges_src1 atts w))
        have h2 : ¬(u = liftBase k (atts w).src2 ∧ v = extraVertex k w) := fun h =>
          hmem (deletedEdges_subset_parentEdges atts (by rw [h.1, h.2]; exact mem_deletedEdges_src2 atts w))
        have h3 : ¬(u = extraVertex k w ∧ v = liftBase k (retVertex (atts w).retIsV)) := fun h =>
          hmem (deletedEdges_subset_parentEdges atts (by rw [h.1, h.2]; exact mem_deletedEdges_ret atts w))
        simp [h1, h2, h3]
      rw [hb, ht, he, add_zero, add_zero]
  ext i j
  simp only [parentMatrix, compartmentMatrix]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl]
    have hsum : ∑ l ∈ Finset.univ.erase i, parentEdgeRate atts r i l =
        ∑ l ∈ Finset.univ.erase i, C l i :=
      Finset.sum_congr rfl (fun l hl => hedge i l (Finset.ne_of_mem_erase hl).symm)
    rw [hsum]
    by_cases hi5 : i = liftBase k 5
    · subst hi5
      have hleak5 : parentLeakRate r (liftBase k 5) = -(∑ x : Fin (6 + k), C x (liftBase k 5)) := by
        simp [parentLeakRate, r, recoverParentRates]
      rw [hleak5, ← Finset.add_sum_erase _ _ (Finset.mem_univ (liftBase k 5))]
      ring
    · have hleak0 : parentLeakRate r i = 0 := by simp [parentLeakRate, hi5]
      rw [hleak0, neg_zero, zero_sub]
      have h0 := hcsum i hi5
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h0
      exact (eq_neg_of_add_eq_zero_left h0).symm
  · rw [if_neg hij, hedge j i (Ne.symm hij)]

/-- **C2:** For every `n = 6 + k ≥ 6` and every valid attachment sequence, the dividing-edge
rate `t` (`U → T`) divides the parent Jacobian determinant `det J_F` in `ℚ[rates]`. -/
theorem t_divides_parent_jacobian_det {k : ℕ}
    (atts : Fin k → Attachment) (hvalid : ∀ w : Fin k, IsValidAttachment (atts w)) :
    MvPolynomial.X (Sum.inl (13 : Fin 14)) ∣ parentJacobianDet atts := by
  rw [X_t_dvd_iff_evalZeroT_eq_zero]
  let K := RatFuncField (DeletedParam k) ℚ
  let ι : MvPolynomial (DeletedParam k) ℚ →+* K := algebraMap _ _
  let φ : MvPolynomial (ParentParam k) ℚ →+* K := ι.comp (evalZeroT k)
  apply IsFractionRing.injective (MvPolynomial (DeletedParam k) ℚ) K
  rw [map_zero]
  change φ (parentJacobianDet atts) = 0
  rw [parentJacobianDet, RingHom.map_det φ, ← Matrix.exists_mulVec_eq_zero_iff]
  let SXIdx := {p : Fin (6 + k) × Fin (6 + k) //
    p.1 ≠ liftBase k 2 ∧ p.2 ≠ liftBase k 0 ∧ p.2 ≠ liftBase k 4}
  let MissIdx := {p : Fin (6 + k) × Fin (6 + k) //
    p.1 ≠ p.2 ∧ (p.2, p.1) ∉ parentEdges atts ∧
    p ≠ (liftBase k 2, liftBase k 0) ∧ p ≠ (liftBase k 2, liftBase k 4)}
  let ColIdx := {j : Fin (6 + k) // j ≠ liftBase k 5 ∧ j ≠ liftBase k 2}
  let RedIdx := MissIdx ⊕ ColIdx
  let A₀ : Matrix (Fin (6 + k)) (Fin (6 + k)) K :=
    deletedMatrix atts (fun p => ι (MvPolynomial.X p))
  let toMat : (SXIdx → K) →ₗ[K] Matrix (Fin (6 + k)) (Fin (6 + k)) K :=
    { toFun := fun x i j =>
        if h : i ≠ liftBase k 2 ∧ j ≠ liftBase k 0 ∧ j ≠ liftBase k 4 then x ⟨(i, j), h⟩ else 0
      map_add' := fun x y => by
        ext i j
        change (if h : i ≠ liftBase k 2 ∧ j ≠ liftBase k 0 ∧ j ≠ liftBase k 4
            then x ⟨(i, j), h⟩ + y ⟨(i, j), h⟩ else 0) =
          (if h : i ≠ liftBase k 2 ∧ j ≠ liftBase k 0 ∧ j ≠ liftBase k 4
            then x ⟨(i, j), h⟩ else 0) +
          (if h : i ≠ liftBase k 2 ∧ j ≠ liftBase k 0 ∧ j ≠ liftBase k 4
            then y ⟨(i, j), h⟩ else 0)
        split_ifs <;> simp
      map_smul' := fun c x => by
        ext i j
        change (if h : i ≠ liftBase k 2 ∧ j ≠ liftBase k 0 ∧ j ≠ liftBase k 4
            then c * x ⟨(i, j), h⟩ else 0) =
          c * (if h : i ≠ liftBase k 2 ∧ j ≠ liftBase k 0 ∧ j ≠ liftBase k 4
            then x ⟨(i, j), h⟩ else 0)
        split_ifs <;> simp }
  let commMap : (SXIdx → K) →ₗ[K] Matrix (Fin (6 + k)) (Fin (6 + k)) K :=
    { toFun := fun x => toMat x * A₀ - A₀ * toMat x
      map_add' := fun x y => by simp [map_add, add_mul, mul_add]; abel
      map_smul' := fun c x => by
        simp only [map_smul, RingHom.id_apply]
        ext i j
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, mul_sub]
        congr 1 <;> (rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro l _; ring) }
  let redMap : (SXIdx → K) →ₗ[K] (RedIdx → K) :=
    { toFun := fun x r => match r with
        | Sum.inl p => commMap x p.1.1 p.1.2
        | Sum.inr j => ∑ i : Fin (6 + k), commMap x i j.1
      map_add' := fun x y => by
        funext r; cases r with
        | inl p => simp [map_add]
        | inr j => simp [map_add, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        funext r; cases r with
        | inl p => simp [map_smul]
        | inr j =>
          simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, map_smul, Matrix.smul_apply]
          rw [← Finset.mul_sum] }
  have hcard_SX : Fintype.card SXIdx = (5 + k) * (4 + k) := by
    let e : SXIdx ≃ {i : Fin (6 + k) // i ≠ liftBase k 2} ×
        {j : Fin (6 + k) // j ≠ liftBase k 0 ∧ j ≠ liftBase k 4} :=
      { toFun := fun p => (⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩)
        invFun := fun q => ⟨(q.1.1, q.2.1), q.1.2, q.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr e, Fintype.card_prod]
    have hc1 : Fintype.card {i : Fin (6 + k) // i ≠ liftBase k 2} = 5 + k := by
      have hset : (Finset.univ.filter fun i : Fin (6 + k) => i ≠ liftBase k 2) =
          Finset.univ \ {liftBase k 2} := by ext i; simp
      rw [Fintype.card_subtype, hset, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin, Finset.card_singleton]
      omega
    have hc2 : Fintype.card {j : Fin (6 + k) // j ≠ liftBase k 0 ∧ j ≠ liftBase k 4} = 4 + k := by
      have hset : (Finset.univ.filter fun j : Fin (6 + k) => j ≠ liftBase k 0 ∧ j ≠ liftBase k 4) =
          Finset.univ \ {liftBase k 0, liftBase k 4} := by ext j; simp
      rw [Fintype.card_subtype, hset, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin,
        Finset.card_pair (fun h => (by decide : (0 : Fin 6) ≠ 4) (liftBase_injective k h))]
      omega
    rw [hc1, hc2]
  have hcard_Red : Fintype.card RedIdx = (5 + k) * (4 + k) - 1 := by
    rw [Fintype.card_sum]
    have hcol : Fintype.card ColIdx = 4 + k := by
      have hset : (Finset.univ.filter fun j : Fin (6 + k) => j ≠ liftBase k 5 ∧ j ≠ liftBase k 2) =
          Finset.univ \ {liftBase k 5, liftBase k 2} := by ext j; simp
      rw [Fintype.card_subtype, hset, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin,
        Finset.card_pair (fun h => (by decide : (5 : Fin 6) ≠ 2) (liftBase_injective k h))]
      omega
    have hmiss_card : Fintype.card MissIdx = (6 + k) * (5 + k) - (13 + 3 * k) - 2 := by
      let offDiag : Finset (Fin (6 + k) × Fin (6 + k)) := Finset.univ.filter (fun p => p.1 ≠ p.2)
      let revEdges : Finset (Fin (6 + k) × Fin (6 + k)) :=
        (parentEdges atts).image (fun p => (p.2, p.1))
      let twoPairs : Finset (Fin (6 + k) × Fin (6 + k)) :=
        {(liftBase k 2, liftBase k 0), (liftBase k 2, liftBase k 4)}
      have hset : (Finset.univ.filter fun p : Fin (6 + k) × Fin (6 + k) =>
          p.1 ≠ p.2 ∧ (p.2, p.1) ∉ parentEdges atts ∧
          p ≠ (liftBase k 2, liftBase k 0) ∧ p ≠ (liftBase k 2, liftBase k 4)) =
          (offDiag \ revEdges) \ twoPairs := by
        ext ⟨a, b⟩
        simp [offDiag, revEdges, twoPairs, and_assoc]
      have hrev_sub : revEdges ⊆ offDiag := by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨e, he, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (isLoopless_parentEdges atts e he).symm⟩
      have hnotOU : (liftBase k 0, liftBase k 2) ∉ parentEdges atts := by
        intro hmem
        simp only [parentEdges, deletedEdges, Finset.mem_insert, Finset.mem_union,
          Finset.mem_image, Finset.mem_univ, true_and] at hmem
        rcases hmem with h05 | ((⟨e, he⟩ | ⟨w, hw⟩) | ⟨w, hw⟩) | ⟨w, hw⟩
        · exact (by decide : (2 : Fin 6) ≠ 5) (liftBase_injective k (congrArg Prod.snd h05))
        · have h1 := liftBase_injective k (congrArg Prod.fst he)
          have h2 := liftBase_injective k (congrArg Prod.snd he)
          fin_cases e <;> simp [baseSurvivingEdge] at h1 h2
        · exact liftBase_ne_extraVertex 2 w (congrArg Prod.snd hw).symm
        · exact liftBase_ne_extraVertex 2 w (congrArg Prod.snd hw).symm
        · exact liftBase_ne_extraVertex 0 w (congrArg Prod.fst hw).symm
      have hnotOV : (liftBase k 4, liftBase k 2) ∉ parentEdges atts := by
        intro hmem
        simp only [parentEdges, deletedEdges, Finset.mem_insert, Finset.mem_union,
          Finset.mem_image, Finset.mem_univ, true_and] at hmem
        rcases hmem with h05 | ((⟨e, he⟩ | ⟨w, hw⟩) | ⟨w, hw⟩) | ⟨w, hw⟩
        · exact (by decide : (4 : Fin 6) ≠ 0) (liftBase_injective k (congrArg Prod.fst h05))
        · have h1 := liftBase_injective k (congrArg Prod.fst he)
          have h2 := liftBase_injective k (congrArg Prod.snd he)
          fin_cases e <;> simp [baseSurvivingEdge] at h1 h2
        · exact liftBase_ne_extraVertex 2 w (congrArg Prod.snd hw).symm
        · exact liftBase_ne_extraVertex 2 w (congrArg Prod.snd hw).symm
        · exact liftBase_ne_extraVertex 4 w (congrArg Prod.fst hw).symm
      have htwo_sub : twoPairs ⊆ offDiag \ revEdges := by
        intro p hp
        simp only [twoPairs, Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl
        · exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun h => (by decide : (2 : Fin 6) ≠ 0) (liftBase_injective k h)⟩,
            by simp [revEdges, hnotOU]⟩
        · exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun h => (by decide : (2 : Fin 6) ≠ 4) (liftBase_injective k h)⟩,
            by simp [revEdges, hnotOV]⟩
      have hoff_card : offDiag.card = (6 + k) * (5 + k) := by
        have hdiag : (Finset.univ.filter fun p : Fin (6 + k) × Fin (6 + k) => p.1 = p.2).card =
            6 + k := by
          have : (Finset.univ.filter fun p : Fin (6 + k) × Fin (6 + k) => p.1 = p.2) =
              Finset.univ.image (fun i : Fin (6 + k) => (i, i)) := by
            ext ⟨a, b⟩; simp [eq_comm]
          rw [this, Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h),
            Finset.card_univ, Fintype.card_fin]
        have htot := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin (6 + k) × Fin (6 + k)))) (p := fun p => p.1 = p.2)
        rw [hdiag, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at htot
        have : offDiag.card = (6 + k) * (6 + k) - (6 + k) := by
          change (Finset.univ.filter fun p : Fin (6 + k) × Fin (6 + k) => ¬p.1 = p.2).card = _
          omega
        rw [this]
        have : (6 + k) * (6 + k) = (6 + k) * (5 + k) + (6 + k) := by ring
        omega
      have hrev_card : revEdges.card = 13 + 3 * k := by
        rw [Finset.card_image_of_injective _ (fun a b h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)),
          card_parentEdges atts hvalid]
      have htwo_card : twoPairs.card = 2 :=
        Finset.card_pair (fun h => (by decide : (0 : Fin 6) ≠ 4) (liftBase_injective k (congrArg Prod.snd h)))
      rw [Fintype.card_subtype, hset, Finset.card_sdiff, Finset.inter_eq_left.mpr htwo_sub,
        Finset.card_sdiff, Finset.inter_eq_left.mpr hrev_sub, hoff_card, hrev_card, htwo_card]
    rw [hmiss_card, hcol]
    have hM : 1 ≤ (5 + k) * (4 + k) := by nlinarith
    have hge : 13 + 3 * k + 2 ≤ (6 + k) * (5 + k) := by nlinarith
    have h1 : (6 + k) * (5 + k) = (5 + k) * (4 + k) + 2 * k + 10 := by ring
    omega
  have hlt : Module.finrank K (RedIdx → K) < Module.finrank K (SXIdx → K) := by
    rw [Module.finrank_pi, Module.finrank_pi, hcard_Red, hcard_SX]
    have : 1 ≤ (5 + k) * (4 + k) := by nlinarith
    omega
  have hker_pos : 0 < Module.finrank K (LinearMap.ker redMap) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker redMap
    have h2 : Module.finrank K (LinearMap.range redMap) ≤ Module.finrank K (RedIdx → K) :=
      Submodule.finrank_le _
    omega
  have hker_ne : LinearMap.ker redMap ≠ ⊥ := by
    intro hbot; rw [hbot, finrank_bot] at hker_pos; omega
  obtain ⟨x, hx_mem, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hx_ker : redMap x = 0 := LinearMap.mem_ker.mp hx_mem
  let X := toMat x
  let C := commMap x
  have hXO : ∀ j, X (liftBase k 2) j = 0 := fun j => by
    change (if h : liftBase k 2 ≠ liftBase k 2 ∧ j ≠ liftBase k 0 ∧ j ≠ liftBase k 4
      then x ⟨(liftBase k 2, j), h⟩ else 0) = 0
    simp
  have hXU : ∀ i, X i (liftBase k 0) = 0 := fun i => by
    change (if h : i ≠ liftBase k 2 ∧ liftBase k 0 ≠ liftBase k 0 ∧ liftBase k 0 ≠ liftBase k 4
      then x ⟨(i, liftBase k 0), h⟩ else 0) = 0
    simp
  have hXV : ∀ i, X i (liftBase k 4) = 0 := fun i => by
    change (if h : i ≠ liftBase k 2 ∧ liftBase k 4 ≠ liftBase k 0 ∧ liftBase k 4 ≠ liftBase k 4
      then x ⟨(i, liftBase k 4), h⟩ else 0) = 0
    simp
  have hX_ne : X ≠ 0 := by
    intro h0
    apply hx_ne
    funext p
    have hp := congrFun (congrFun h0 p.1.1) p.1.2
    change (if h : p.1.1 ≠ liftBase k 2 ∧ p.1.2 ≠ liftBase k 0 ∧ p.1.2 ≠ liftBase k 4
      then x ⟨(p.1.1, p.1.2), h⟩ else 0) = 0 at hp
    simpa [p.2] using hp
  have hC_ne : C ≠ 0 := by
    intro h0
    have hcomm : X * A₀ = A₀ * X := sub_eq_zero.mp h0
    exact hX_ne (commutator_eq_zero_imp_zero atts X hXO hcomm)
  have hmiss_red : ∀ i j : Fin (6 + k), i ≠ j → (j, i) ∉ parentEdges atts →
      (i, j) ≠ (liftBase k 2, liftBase k 0) → (i, j) ≠ (liftBase k 2, liftBase k 4) →
      C i j = 0 := by
    intro i j hij hnot hOU hOV
    have := congrFun hx_ker (Sum.inl ⟨(i, j), hij, hnot, hOU, hOV⟩)
    simpa [redMap, C] using this
  have hcsum_red : ∀ j : Fin (6 + k), j ≠ liftBase k 5 → j ≠ liftBase k 2 →
      ∑ i : Fin (6 + k), C i j = 0 := by
    intro j hj5 hj2
    have := congrFun hx_ker (Sum.inr ⟨j, hj5, hj2⟩)
    simpa [redMap, C] using this
  have hCOU : C (liftBase k 2) (liftBase k 0) = 0 := by
    change (X * A₀ - A₀ * X) (liftBase k 2) (liftBase k 0) = 0
    simp only [Matrix.sub_apply, Matrix.mul_apply]
    rw [Finset.sum_eq_zero (fun l _ => by rw [hXO l, zero_mul]),
      Finset.sum_eq_zero (fun l _ => by rw [hXU l, mul_zero]), sub_self]
  have hCOV : C (liftBase k 2) (liftBase k 4) = 0 := by
    change (X * A₀ - A₀ * X) (liftBase k 2) (liftBase k 4) = 0
    simp only [Matrix.sub_apply, Matrix.mul_apply]
    rw [Finset.sum_eq_zero (fun l _ => by rw [hXO l, zero_mul]),
      Finset.sum_eq_zero (fun l _ => by rw [hXV l, mul_zero]), sub_self]
  have hmiss_all : ∀ i j : Fin (6 + k), i ≠ j → (j, i) ∉ parentEdges atts → C i j = 0 := by
    intro i j hij hnot
    by_cases hOU : (i, j) = (liftBase k 2, liftBase k 0)
    · rcases Prod.mk.inj hOU with ⟨rfl, rfl⟩; exact hCOU
    · by_cases hOV : (i, j) = (liftBase k 2, liftBase k 4)
      · rcases Prod.mk.inj hOV with ⟨rfl, rfl⟩; exact hCOV
      · exact hmiss_red i j hij hnot hOU hOV
  have hcsum_O : ∑ i : Fin (6 + k), C i (liftBase k 2) = 0 :=
    col_sum_O_follows atts X hXO hXU hXV hmiss_red hcsum_red
  have hcsum_all : ∀ j : Fin (6 + k), j ≠ liftBase k 5 → ∑ i : Fin (6 + k), C i j = 0 := by
    intro j hj5
    by_cases hj2 : j = liftBase k 2
    · rw [hj2]; exact hcsum_O
    · exact hcsum_red j hj5 hj2
  let v : ParentParam k → K := recoverParentRates atts C
  have hC_eq : parentMatrix atts v = C := parentMatrix_recoverParentRates atts hvalid C hmiss_all hcsum_all
  have hv_ne : v ≠ 0 := by
    intro h0
    apply hC_ne
    rw [← hC_eq, h0]
    ext i j; simp [parentMatrix, compartmentMatrix, parentEdgeRate, parentLeakRate]
  refine ⟨v, hv_ne, ?_⟩
  ext p
  simp only [Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply,
    Matrix.submatrix_apply, id_eq, parentJacobian, Pi.zero_apply]
  let s : CoeffSlot k := (slotEquivParam k).symm p
  have hdir := (dualDirHom_fst_snd v (parentCoeffMap atts s)).2
  rw [← hdir]
  let Aε : Matrix (Fin (6 + k)) (Fin (6 + k)) (DualNumber K) :=
    fun i j => TrivSqZeroExt.inl (A₀ i j) + TrivSqZeroExt.inr (C i j)
  have hmat_eq : (parentMatrix atts MvPolynomial.X).map (dualDirHom v) = Aε := by
    rw [map_parentMatrix]
    have hrates : ∀ q : ParentParam k,
        (dualDirHom v ∘ MvPolynomial.X) q =
          TrivSqZeroExt.inl (extendDeletedRates (fun r => ι (MvPolynomial.X r)) q) +
            TrivSqZeroExt.inr (v q) := by
      intro q
      apply TrivSqZeroExt.ext
      · cases q with
        | inr y => simp [dualDirHom, evalZeroT, extendDeletedRates, ι, K]
        | inl j =>
          by_cases hj : j.val < 13 <;> simp [dualDirHom, evalZeroT, extendDeletedRates, hj, ι, K]
      · cases q with
        | inr y => simp [dualDirHom, evalZeroT, extendDeletedRates, ι, K]
        | inl j =>
          by_cases hj : j.val < 13 <;> simp [dualDirHom, evalZeroT, extendDeletedRates, hj, ι, K]
    apply Matrix.ext; intro i j
    have hcomp : (dualDirHom v ∘ MvPolynomial.X) = fun q =>
        TrivSqZeroExt.inl (extendDeletedRates (fun r => ι (MvPolynomial.X r)) q) +
          TrivSqZeroExt.inr (v q) := funext hrates
    rw [hcomp]
    have hlin : ∀ (r1 r2 : ParentParam k → K),
        parentMatrix atts (fun q => TrivSqZeroExt.inl (r1 q) + TrivSqZeroExt.inr (r2 q)) i j =
          TrivSqZeroExt.inl (parentMatrix atts r1 i j) +
            TrivSqZeroExt.inr (parentMatrix atts r2 i j) := by
      intro r1 r2
      have hite_fst : ∀ (P : Prop) [Decidable P] (a b : K),
          (if P then TrivSqZeroExt.inl a + TrivSqZeroExt.inr b else (0 : DualNumber K)).fst =
            if P then a else 0 := fun P _ a b => by split_ifs <;> simp
      have hite_snd : ∀ (P : Prop) [Decidable P] (a b : K),
          (if P then TrivSqZeroExt.inl a + TrivSqZeroExt.inr b else (0 : DualNumber K)).snd =
            if P then b else 0 := fun P _ a b => by split_ifs <;> simp
      have hedge_lin : ∀ u w : Fin (6 + k),
          parentEdgeRate atts (fun q => TrivSqZeroExt.inl (r1 q) + TrivSqZeroExt.inr (r2 q)) u w =
            TrivSqZeroExt.inl (parentEdgeRate atts r1 u w) +
              TrivSqZeroExt.inr (parentEdgeRate atts r2 u w) := by
        intro u w
        unfold parentEdgeRate
        apply TrivSqZeroExt.ext
        · simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_sum, hite_fst,
            TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
        · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_sum, hite_snd,
            TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]
      have hleak_lin : ∀ w : Fin (6 + k),
          parentLeakRate (fun q => TrivSqZeroExt.inl (r1 q) + TrivSqZeroExt.inr (r2 q)) w =
            TrivSqZeroExt.inl (parentLeakRate r1 w) + TrivSqZeroExt.inr (parentLeakRate r2 w) := by
        intro w; unfold parentLeakRate; split_ifs <;> simp
      simp only [parentMatrix, compartmentMatrix]
      split_ifs
      · rw [hleak_lin]; simp_rw [hedge_lin]
        apply TrivSqZeroExt.ext
        · simp only [TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_neg, TrivSqZeroExt.fst_add,
            TrivSqZeroExt.fst_sum, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
        · simp only [TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_neg, TrivSqZeroExt.snd_add,
            TrivSqZeroExt.snd_sum, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]
      · exact hedge_lin j i
    rw [hlin, ← deletedMatrix, hC_eq]
  have hcoeff_comm : dualDirHom v (parentCoeffMap atts s) = coeffMapAt Aε s := by
    rw [parentCoeffMap]
    have hchar : (Polynomial.mapRingHom (dualDirHom v)).mapMatrix
        (charPolyMatrix (parentMatrix atts MvPolynomial.X)) = charPolyMatrix Aε := by
      apply Matrix.ext; intro a b
      have hab : dualDirHom v (parentMatrix atts MvPolynomial.X a b) = Aε a b :=
        congrFun (congrFun hmat_eq a) b
      simp only [charPolyMatrix, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply,
        Matrix.diagonal_apply, Polynomial.coe_mapRingHom, Polynomial.map_sub, Polynomial.map_C]
      split_ifs <;> simp [hab]
    cases s with
    | inl d =>
      simp only [coeffMapAt, denomPoly, ← Polynomial.coeff_map]
      rw [← hchar, ← RingHom.map_det]
      rfl
    | inr s' =>
      cases s' with
      | inl d =>
        simp only [coeffMapAt, numerPoly, ← Polynomial.coeff_map]
        rw [← hchar, ← RingHom.map_adjugate]
        rfl
      | inr d =>
        simp only [coeffMapAt, numerPoly, ← Polynomial.coeff_map]
        rw [← hchar, ← RingHom.map_adjugate]
        rfl
  rw [hcoeff_comm]
  exact commutator_dual_stationary A₀ X hXO hXU hXV s

end DividingEdgeCounterexample
