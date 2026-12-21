module

public import DividingEdgeCounterexample.Defs
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact Base `n = 6` Certificates (`C3`)

Proves `DividingEdgeCounterexample.base_n6_exact_certificates` (`C3`) by:
1. Establishing exact closed-form expressions for `D(s)`, `N_U(s)`, and `N_V(s)` of the `n = 6`
   base compartmental matrix over any commutative ring `R` via sparse Laplace expansion.
2. Evaluating the `14 × 14` Jacobian matrices `J(0)` and `J(1)` at `(1, 2, ..., 13, t)` via
   computable integer dual-number arithmetic (`DualInt`) mapped homomorphically to `DualNumber ℚ`.
3. Proving exact `t`-affineness `J(t) = J(0) + t (J(1) - J(0))` directly in `DualNumber (Polynomial ℚ)`.
4. Certifying `det J(1)`, `det J(0) = 0`, `det J_del`, and `[t¹] det J(t)` via pure-integer
   triangular factorizations `L * M = U`, exact integer left/right kernels of `J(0)`, and the
   rank-1 Jacobi linear-coefficient lemma (`det_coeff_one_of_zero_row_col`).
-/

open scoped BigOperators

namespace DividingEdgeCounterexample

/-! ### 1. Exact Closed Forms for the `n = 6` Base Model over Any `CommRing` -/

/-- Closed-form denominator `D(s)` of the `n = 6` base model over any commutative ring `R`. -/
noncomputable def closedBaseD {R : Type*} [CommRing R] (r : Fin 14 → R) : Polynomial R :=
  let a := Polynomial.C (r 0)
  let b := Polynomial.C (r 1)
  let c := Polynomial.C (r 2)
  let d := Polynomial.C (r 3)
  let e := Polynomial.C (r 4)
  let f1 := Polynomial.C (r 5)
  let g := Polynomial.C (r 6)
  let h := Polynomial.C (r 7)
  let i := Polynomial.C (r 8)
  let j := Polynomial.C (r 9)
  let k := Polynomial.C (r 10)
  let l := Polynomial.C (r 11)
  let m := Polynomial.C (r 12)
  let t := Polynomial.C (r 13)
  let d0 := Polynomial.X + a + l + t
  let d1 := Polynomial.X + b
  let d2 := Polynomial.X + c + d + j + k
  let d3 := Polynomial.X + e + g
  let d4 := Polynomial.X + f1 + i
  let d5 := Polynomial.X + h + m
  let det3A := d4 * (-k * d0 - a * c) + j * (-f1 * d0 - a * i)
  let det3B := -l * (c * f1 - i * k) + d * (-f1 * d0 - a * i)
  let m55_4 := d3 * det3A + e * det3B
  let m55 := d1 * d2 * (d0 * d3 * d4 - i * e * l) + b * m55_4
  let det3C := -c * (d3 * d4) - i * (d * e + j * d3)
  let det3D := d4 * (-d * d0 - c * l) - j * i * l
  let m15_4 := t * det3C + g * det3D
  d5 * m55 + h * b * m15_4

/-- Closed-form numerator `N_U(s)` of the `n = 6` base model over any commutative ring `R`. -/
noncomputable def closedBaseNU {R : Type*} [CommRing R] (r : Fin 14 → R) : Polynomial R :=
  let a := Polynomial.C (r 0)
  let b := Polynomial.C (r 1)
  let e := Polynomial.C (r 4)
  let f1 := Polynomial.C (r 5)
  let g := Polynomial.C (r 6)
  let h := Polynomial.C (r 7)
  let i := Polynomial.C (r 8)
  let l := Polynomial.C (r 11)
  let m := Polynomial.C (r 12)
  let t := Polynomial.C (r 13)
  let d3 := Polynomial.X + e + g
  let d4 := Polynomial.X + f1 + i
  let d5 := Polynomial.X + h + m
  b * (a * d3 * d4 * d5 + f1 * e * l * d5 + h * (t * d3 + g * l) * d4)

/-- Closed-form numerator `N_V(s)` of the `n = 6` base model over any commutative ring `R`. -/
noncomputable def closedBaseNV {R : Type*} [CommRing R] (r : Fin 14 → R) : Polynomial R :=
  let a := Polynomial.C (r 0)
  let b := Polynomial.C (r 1)
  let e := Polynomial.C (r 4)
  let f1 := Polynomial.C (r 5)
  let g := Polynomial.C (r 6)
  let h := Polynomial.C (r 7)
  let i := Polynomial.C (r 8)
  let l := Polynomial.C (r 11)
  let m := Polynomial.C (r 12)
  let t := Polynomial.C (r 13)
  let d0 := Polynomial.X + a + l + t
  let d3 := Polynomial.X + e + g
  let d5 := Polynomial.X + h + m
  b * (f1 * d0 * d3 * d5 + i * (a * d3 * d5 + h * (t * d3 + g * l)))

/-- Generic `6 × 6` sparse matrix having the exact sparsity pattern of `s I - A_6`. -/
def baseSparseMat {S : Type*} [CommRing S]
    (d0 d1 d2 d3 d4 d5 a b c d e f1 g h i j k l t : S) : Matrix (Fin 6) (Fin 6) S :=
  !![d0,  0, -c,  0, -i,  0;
     -a, d1, -k,  0, -f1, -h;
      0, -b, d2,  0,  0,  0;
     -l,  0, -d, d3,  0,  0;
      0,  0, -j, -e, d4,  0;
     -t,  0,  0, -g,  0, d5]

lemma baseSparseMat_det {S : Type*} [CommRing S]
    (d0 d1 d2 d3 d4 d5 a b c d e f1 g h i j k l t : S) :
    (baseSparseMat d0 d1 d2 d3 d4 d5 a b c d e f1 g h i j k l t).det =
      d5 * (d1 * d2 * (d0 * d3 * d4 - i * e * l) +
          b * (d3 * (d4 * (-k * d0 - a * c) + j * (-f1 * d0 - a * i)) +
               e * (-l * (c * f1 - i * k) + d * (-f1 * d0 - a * i)))) +
      h * b * (t * (-c * (d3 * d4) - i * (d * e + j * d3)) +
               g * (d4 * (-d * d0 - c * l) - j * i * l)) := by
  let M := baseSparseMat d0 d1 d2 d3 d4 d5 a b c d e f1 g h i j k l t
  have h15 : (M.submatrix (1 : Fin 6).succAbove (5 : Fin 6).succAbove).det =
      -b * (t * (-c * (d3 * d4) - i * (d * e + j * d3)) +
            g * (d4 * (-d * d0 - c * l) - j * i * l)) := by
    let M1 : Matrix (Fin 5) (Fin 5) S :=
      !![d0,  0, -c,  0, -i;
          0, -b, d2,  0,  0;
         -l,  0, -d, d3,  0;
          0,  0, -j, -e, d4;
         -t,  0,  0, -g,  0]
    have hM1 : M.submatrix (1 : Fin 6).succAbove (5 : Fin 6).succAbove = M1 := by
      ext x y; fin_cases x <;> fin_cases y <;> rfl
    rw [hM1, Matrix.det_succ_column M1 1, Fin.sum_univ_five]
    have hM1_val : M1 0 1 = 0 ∧ M1 1 1 = -b ∧ M1 2 1 = 0 ∧ M1 3 1 = 0 ∧ M1 4 1 = 0 :=
      ⟨rfl, rfl, rfl, rfl, rfl⟩
    rw [hM1_val.1, hM1_val.2.1, hM1_val.2.2.1, hM1_val.2.2.2.1, hM1_val.2.2.2.2]
    let M2 : Matrix (Fin 4) (Fin 4) S :=
      !![d0, -c,  0, -i;
         -l, -d, d3,  0;
          0, -j, -e, d4;
         -t,  0, -g,  0]
    have hM2 : M1.submatrix (1 : Fin 5).succAbove (1 : Fin 5).succAbove = M2 := by
      ext x y; fin_cases x <;> fin_cases y <;> rfl
    rw [hM2, Matrix.det_succ_row M2 3, Fin.sum_univ_four]
    have hM2_val : M2 3 0 = -t ∧ M2 3 1 = 0 ∧ M2 3 2 = -g ∧ M2 3 3 = 0 :=
      ⟨rfl, rfl, rfl, rfl⟩
    rw [hM2_val.1, hM2_val.2.1, hM2_val.2.2.1, hM2_val.2.2.2]
    have hC : (M2.submatrix (3 : Fin 4).succAbove (0 : Fin 4).succAbove).det =
        -c * (d3 * d4) - i * (d * e + j * d3) := by
      let M3 : Matrix (Fin 3) (Fin 3) S := !![-c, 0, -i; -d, d3, 0; -j, -e, d4]
      have : M2.submatrix (3 : Fin 4).succAbove (0 : Fin 4).succAbove = M3 := by
        ext x y; fin_cases x <;> fin_cases y <;> rfl
      rw [this, Matrix.det_fin_three]; simp [M3]; ring
    have hD : (M2.submatrix (3 : Fin 4).succAbove (2 : Fin 4).succAbove).det =
        d4 * (-d * d0 - c * l) - j * i * l := by
      let M3 : Matrix (Fin 3) (Fin 3) S := !![d0, -c, -i; -l, -d, 0; 0, -j, d4]
      have : M2.submatrix (3 : Fin 4).succAbove (2 : Fin 4).succAbove = M3 := by
        ext x y; fin_cases x <;> fin_cases y <;> rfl
      rw [this, Matrix.det_fin_three]; simp [M3]; ring
    rw [hC, hD]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
      Fin.isValue]
    ring
  have h55 : (M.submatrix (5 : Fin 6).succAbove (5 : Fin 6).succAbove).det =
      d1 * d2 * (d0 * d3 * d4 - i * e * l) +
        b * (d3 * (d4 * (-k * d0 - a * c) + j * (-f1 * d0 - a * i)) +
             e * (-l * (c * f1 - i * k) + d * (-f1 * d0 - a * i))) := by
    let M1 : Matrix (Fin 5) (Fin 5) S :=
      !![d0,  0, -c,  0, -i;
         -a, d1, -k,  0, -f1;
          0, -b, d2,  0,  0;
         -l,  0, -d, d3,  0;
          0,  0, -j, -e, d4]
    have hM1 : M.submatrix (5 : Fin 6).succAbove (5 : Fin 6).succAbove = M1 := by
      ext x y; fin_cases x <;> fin_cases y <;> rfl
    rw [hM1, Matrix.det_succ_column M1 1, Fin.sum_univ_five]
    have hM1_val : M1 0 1 = 0 ∧ M1 1 1 = d1 ∧ M1 2 1 = -b ∧ M1 3 1 = 0 ∧ M1 4 1 = 0 :=
      ⟨rfl, rfl, rfl, rfl, rfl⟩
    rw [hM1_val.1, hM1_val.2.1, hM1_val.2.2.1, hM1_val.2.2.2.1, hM1_val.2.2.2.2]
    have hA : (M1.submatrix (1 : Fin 5).succAbove (1 : Fin 5).succAbove).det =
        d2 * (d0 * d3 * d4 - i * e * l) := by
      let M2 : Matrix (Fin 4) (Fin 4) S :=
        !![d0, -c,  0, -i;
            0, d2,  0,  0;
           -l, -d, d3,  0;
            0, -j, -e, d4]
      have : M1.submatrix (1 : Fin 5).succAbove (1 : Fin 5).succAbove = M2 := by
        ext x y; fin_cases x <;> fin_cases y <;> rfl
      rw [this, Matrix.det_succ_row M2 1, Fin.sum_univ_four]
      have hM2_val : M2 1 0 = 0 ∧ M2 1 1 = d2 ∧ M2 1 2 = 0 ∧ M2 1 3 = 0 :=
        ⟨rfl, rfl, rfl, rfl⟩
      rw [hM2_val.1, hM2_val.2.1, hM2_val.2.2.1, hM2_val.2.2.2]
      let M3 : Matrix (Fin 3) (Fin 3) S := !![d0, 0, -i; -l, d3, 0; 0, -e, d4]
      have h3 : M2.submatrix (1 : Fin 4).succAbove (1 : Fin 4).succAbove = M3 := by
        ext x y; fin_cases x <;> fin_cases y <;> rfl
      rw [h3, Matrix.det_fin_three M3]; simp [M3]; ring
    have hB : (M1.submatrix (2 : Fin 5).succAbove (1 : Fin 5).succAbove).det =
        d3 * (d4 * (-k * d0 - a * c) + j * (-f1 * d0 - a * i)) +
        e * (-l * (c * f1 - i * k) + d * (-f1 * d0 - a * i)) := by
      let M2 : Matrix (Fin 4) (Fin 4) S :=
        !![d0, -c,  0, -i;
           -a, -k,  0, -f1;
           -l, -d, d3,  0;
            0, -j, -e, d4]
      have : M1.submatrix (2 : Fin 5).succAbove (1 : Fin 5).succAbove = M2 := by
        ext x y; fin_cases x <;> fin_cases y <;> rfl
      rw [this, Matrix.det_succ_column M2 2, Fin.sum_univ_four]
      have hM2_val : M2 0 2 = 0 ∧ M2 1 2 = 0 ∧ M2 2 2 = d3 ∧ M2 3 2 = -e :=
        ⟨rfl, rfl, rfl, rfl⟩
      rw [hM2_val.1, hM2_val.2.1, hM2_val.2.2.1, hM2_val.2.2.2]
      have h3a : (M2.submatrix (2 : Fin 4).succAbove (2 : Fin 4).succAbove).det =
          d4 * (-k * d0 - a * c) + j * (-f1 * d0 - a * i) := by
        let M3 : Matrix (Fin 3) (Fin 3) S := !![d0, -c, -i; -a, -k, -f1; 0, -j, d4]
        have : M2.submatrix (2 : Fin 4).succAbove (2 : Fin 4).succAbove = M3 := by
          ext x y; fin_cases x <;> fin_cases y <;> rfl
        rw [this, Matrix.det_fin_three]; simp [M3]; ring
      have h3b : (M2.submatrix (3 : Fin 4).succAbove (2 : Fin 4).succAbove).det =
          -l * (c * f1 - i * k) + d * (-f1 * d0 - a * i) := by
        let M3 : Matrix (Fin 3) (Fin 3) S := !![d0, -c, -i; -a, -k, -f1; -l, -d, 0]
        have : M2.submatrix (3 : Fin 4).succAbove (2 : Fin 4).succAbove = M3 := by
          ext x y; fin_cases x <;> fin_cases y <;> rfl
        rw [this, Matrix.det_fin_three]; simp [M3]; ring
      rw [h3a, h3b]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
        Fin.isValue]
      ring
    rw [hA, hB]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue]
    ring
  change M.det = _
  rw [Matrix.det_succ_column M 5, Fin.sum_univ_six]
  have hM_val : M 0 5 = 0 ∧ M 1 5 = -h ∧ M 2 5 = 0 ∧ M 3 5 = 0 ∧ M 4 5 = 0 ∧ M 5 5 = d5 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [hM_val.1, hM_val.2.1, hM_val.2.2.1, hM_val.2.2.2.1, hM_val.2.2.2.2.1, hM_val.2.2.2.2.2,
    h15, h55]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (5 : Fin 6).val = 5 from rfl, Fin.isValue]
  ring

lemma baseSparseMat_adj_2_0 {S : Type*} [CommRing S]
    (d0 d1 d2 d3 d4 d5 a b c d e f1 g h i j k l t : S) :
    (baseSparseMat d0 d1 d2 d3 d4 d5 a b c d e f1 g h i j k l t).adjugate 2 0 =
      b * (a * d3 * d4 * d5 + f1 * e * l * d5 + h * (t * d3 + g * l) * d4) := by
  let M := baseSparseMat d0 d1 d2 d3 d4 d5 a b c d e f1 g h i j k l t
  change M.adjugate 2 0 = _
  rw [Matrix.adjugate_apply, Matrix.det_succ_row _ 0, Finset.sum_eq_single (2 : Fin 6)]
  · simp only [Matrix.updateRow_self, Pi.single_eq_same, mul_one, Fin.val_zero, Fin.val_two,
      zero_add, even_two, Even.neg_one_pow, one_mul]
    let M1 : Matrix (Fin 5) (Fin 5) S :=
      !![-a, d1,  0, -f1, -h;
          0, -b,  0,   0,  0;
         -l,  0, d3,   0,  0;
          0,  0, -e,  d4,  0;
         -t,  0, -g,   0, d5]
    have hM1 : (M.updateRow 0 (Pi.single 2 1)).submatrix (0 : Fin 6).succAbove (2 : Fin 6).succAbove =
        M1 := by
      ext x y; fin_cases x <;> fin_cases y <;> rfl
    rw [hM1, Matrix.det_succ_row M1 1, Fin.sum_univ_five]
    have hM1_val : M1 1 0 = 0 ∧ M1 1 1 = -b ∧ M1 1 2 = 0 ∧ M1 1 3 = 0 ∧ M1 1 4 = 0 :=
      ⟨rfl, rfl, rfl, rfl, rfl⟩
    rw [hM1_val.1, hM1_val.2.1, hM1_val.2.2.1, hM1_val.2.2.2.1, hM1_val.2.2.2.2]
    let M2 : Matrix (Fin 4) (Fin 4) S :=
      !![-a,  0, -f1, -h;
         -l, d3,   0,  0;
          0, -e,  d4,  0;
         -t, -g,   0, d5]
    have hM2 : M1.submatrix (1 : Fin 5).succAbove (1 : Fin 5).succAbove = M2 := by
      ext x y; fin_cases x <;> fin_cases y <;> rfl
    rw [hM2, Matrix.det_succ_column M2 3, Fin.sum_univ_four]
    have hM2_val : M2 0 3 = -h ∧ M2 1 3 = 0 ∧ M2 2 3 = 0 ∧ M2 3 3 = d5 :=
      ⟨rfl, rfl, rfl, rfl⟩
    rw [hM2_val.1, hM2_val.2.1, hM2_val.2.2.1, hM2_val.2.2.2]
    have h3a : (M2.submatrix (0 : Fin 4).succAbove (3 : Fin 4).succAbove).det =
        (t * d3 + g * l) * (-d4) := by
      let M3 : Matrix (Fin 3) (Fin 3) S := !![-l, d3, 0; 0, -e, d4; -t, -g, 0]
      have : M2.submatrix (0 : Fin 4).succAbove (3 : Fin 4).succAbove = M3 := by
        ext x y; fin_cases x <;> fin_cases y <;> rfl
      rw [this, Matrix.det_fin_three]; simp [M3]; ring
    have h3b : (M2.submatrix (3 : Fin 4).succAbove (3 : Fin 4).succAbove).det =
        -a * d3 * d4 - f1 * e * l := by
      let M3 : Matrix (Fin 3) (Fin 3) S := !![-a, 0, -f1; -l, d3, 0; 0, -e, d4]
      have : M2.submatrix (3 : Fin 4).succAbove (3 : Fin 4).succAbove = M3 := by
        ext x y; fin_cases x <;> fin_cases y <;> rfl
      rw [this, Matrix.det_fin_three]; simp [M3]; ring
    rw [h3a, h3b]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
      Fin.isValue]
    ring
  · intro j _ hj; simp [Matrix.updateRow_self, Pi.single_eq_of_ne hj]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma baseSparseMat_adj_2_4 {S : Type*} [CommRing S]
    (d0 d1 d2 d3 d4 d5 a b c d e f1 g h i j k l t : S) :
    (baseSparseMat d0 d1 d2 d3 d4 d5 a b c d e f1 g h i j k l t).adjugate 2 4 =
      b * (f1 * d0 * d3 * d5 + i * (a * d3 * d5 + h * (t * d3 + g * l))) := by
  let M := baseSparseMat d0 d1 d2 d3 d4 d5 a b c d e f1 g h i j k l t
  change M.adjugate 2 4 = _
  rw [Matrix.adjugate_apply, Matrix.det_succ_row _ 4, Finset.sum_eq_single (2 : Fin 6)]
  · simp only [Matrix.updateRow_self, Pi.single_eq_same, mul_one, show (4 : Fin 6).val = 4 from rfl,
      Fin.val_two, show (-1 : S) ^ (4 + 2) = 1 by norm_num, one_mul]
    let M1 : Matrix (Fin 5) (Fin 5) S :=
      !![d0,  0,  0, -i,  0;
         -a, d1,  0, -f1, -h;
          0, -b,  0,  0,  0;
         -l,  0, d3,  0,  0;
         -t,  0, -g,  0, d5]
    have hM1 : (M.updateRow 4 (Pi.single 2 1)).submatrix (4 : Fin 6).succAbove (2 : Fin 6).succAbove =
        M1 := by
      ext x y; fin_cases x <;> fin_cases y <;> rfl
    rw [hM1, Matrix.det_succ_row M1 2, Fin.sum_univ_five]
    have hM1_val : M1 2 0 = 0 ∧ M1 2 1 = -b ∧ M1 2 2 = 0 ∧ M1 2 3 = 0 ∧ M1 2 4 = 0 :=
      ⟨rfl, rfl, rfl, rfl, rfl⟩
    rw [hM1_val.1, hM1_val.2.1, hM1_val.2.2.1, hM1_val.2.2.2.1, hM1_val.2.2.2.2]
    let M2 : Matrix (Fin 4) (Fin 4) S :=
      !![d0,  0, -i,  0;
         -a,  0, -f1, -h;
         -l, d3,  0,  0;
         -t, -g,  0, d5]
    have hM2 : M1.submatrix (2 : Fin 5).succAbove (1 : Fin 5).succAbove = M2 := by
      ext x y; fin_cases x <;> fin_cases y <;> rfl
    rw [hM2, Matrix.det_succ_column M2 2, Fin.sum_univ_four]
    have hM2_val : M2 0 2 = -i ∧ M2 1 2 = -f1 ∧ M2 2 2 = 0 ∧ M2 3 2 = 0 :=
      ⟨rfl, rfl, rfl, rfl⟩
    rw [hM2_val.1, hM2_val.2.1, hM2_val.2.2.1, hM2_val.2.2.2]
    have h3a : (M2.submatrix (0 : Fin 4).succAbove (2 : Fin 4).succAbove).det =
        -(a * d3 * d5 + h * (t * d3 + g * l)) := by
      let M3 : Matrix (Fin 3) (Fin 3) S := !![-a, 0, -h; -l, d3, 0; -t, -g, d5]
      have : M2.submatrix (0 : Fin 4).succAbove (2 : Fin 4).succAbove = M3 := by
        ext x y; fin_cases x <;> fin_cases y <;> rfl
      rw [this, Matrix.det_fin_three]; simp [M3]; ring
    have h3b : (M2.submatrix (1 : Fin 4).succAbove (2 : Fin 4).succAbove).det = d0 * d3 * d5 := by
      let M3 : Matrix (Fin 3) (Fin 3) S := !![d0, 0, 0; -l, d3, 0; -t, -g, d5]
      have : M2.submatrix (1 : Fin 4).succAbove (2 : Fin 4).succAbove = M3 := by
        ext x y; fin_cases x <;> fin_cases y <;> rfl
      rw [this, Matrix.det_fin_three]; simp [M3]
    rw [h3a, h3b]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue]
    ring
  · intro j _ hj; simp [Matrix.updateRow_self, Pi.single_eq_of_ne hj]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma parentEdgeRate_base_table {R : Type*} [CommRing R] (rates : ParentParam 0 → R)
    (u v : Fin 6) :
    parentEdgeRate Fin.elim0 rates u v =
      match u.val, v.val with
      | 0, 1 => rates (Sum.inl 0)
      | 1, 2 => rates (Sum.inl 1)
      | 2, 0 => rates (Sum.inl 2)
      | 2, 3 => rates (Sum.inl 3)
      | 3, 4 => rates (Sum.inl 4)
      | 4, 1 => rates (Sum.inl 5)
      | 3, 5 => rates (Sum.inl 6)
      | 5, 1 => rates (Sum.inl 7)
      | 4, 0 => rates (Sum.inl 8)
      | 2, 4 => rates (Sum.inl 9)
      | 2, 1 => rates (Sum.inl 10)
      | 0, 3 => rates (Sum.inl 11)
      | 0, 5 => rates (Sum.inl 13)
      | _, _ => 0 := by
  unfold parentEdgeRate
  have hex : (∑ w : Fin 0,
      ((if u = liftBase 0 ((Fin.elim0 w : Attachment)).src1 ∧ v = extraVertex 0 w
        then rates (Sum.inr (w, 0)) else 0) +
       (if u = liftBase 0 ((Fin.elim0 w : Attachment)).src2 ∧ v = extraVertex 0 w
        then rates (Sum.inr (w, 1)) else 0) +
       (if u = extraVertex 0 w ∧ v = liftBase 0 (retVertex ((Fin.elim0 w : Attachment)).retIsV)
        then rates (Sum.inr (w, 2)) else 0))) = 0 :=
    Finset.sum_eq_zero (fun w _ => Fin.elim0 w)
  rw [hex, add_zero]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  fin_cases u <;> fin_cases v <;>
    simp [baseSurvivingEdge, liftBase]

lemma charPolyMatrix_base_eq {R : Type*} [CommRing R] (rates : ParentParam 0 → R) :
    charPolyMatrix (parentMatrix Fin.elim0 rates) =
      let a := Polynomial.C (rates (Sum.inl 0))
      let b := Polynomial.C (rates (Sum.inl 1))
      let c := Polynomial.C (rates (Sum.inl 2))
      let d := Polynomial.C (rates (Sum.inl 3))
      let e := Polynomial.C (rates (Sum.inl 4))
      let f1 := Polynomial.C (rates (Sum.inl 5))
      let g := Polynomial.C (rates (Sum.inl 6))
      let h := Polynomial.C (rates (Sum.inl 7))
      let i := Polynomial.C (rates (Sum.inl 8))
      let j := Polynomial.C (rates (Sum.inl 9))
      let k := Polynomial.C (rates (Sum.inl 10))
      let l := Polynomial.C (rates (Sum.inl 11))
      let m := Polynomial.C (rates (Sum.inl 12))
      let t := Polynomial.C (rates (Sum.inl 13))
      baseSparseMat (Polynomial.X + a + l + t) (Polynomial.X + b)
        (Polynomial.X + c + d + j + k) (Polynomial.X + e + g)
        (Polynomial.X + f1 + i) (Polynomial.X + h + m)
        a b c d e f1 g h i j k l t := by
  have hA : ∀ x y : Fin 6, parentMatrix Fin.elim0 rates x y =
      match x.val, y.val with
      | 0, 0 => -rates (Sum.inl 0) - rates (Sum.inl 11) - rates (Sum.inl 13)
      | 0, 2 => rates (Sum.inl 2)
      | 0, 4 => rates (Sum.inl 8)
      | 1, 0 => rates (Sum.inl 0)
      | 1, 1 => -rates (Sum.inl 1)
      | 1, 2 => rates (Sum.inl 10)
      | 1, 4 => rates (Sum.inl 5)
      | 1, 5 => rates (Sum.inl 7)
      | 2, 1 => rates (Sum.inl 1)
      | 2, 2 => -rates (Sum.inl 2) - rates (Sum.inl 3) - rates (Sum.inl 9) - rates (Sum.inl 10)
      | 3, 0 => rates (Sum.inl 11)
      | 3, 2 => rates (Sum.inl 3)
      | 3, 3 => -rates (Sum.inl 4) - rates (Sum.inl 6)
      | 4, 2 => rates (Sum.inl 9)
      | 4, 3 => rates (Sum.inl 4)
      | 4, 4 => -rates (Sum.inl 5) - rates (Sum.inl 8)
      | 5, 0 => rates (Sum.inl 13)
      | 5, 3 => rates (Sum.inl 6)
      | 5, 5 => -rates (Sum.inl 7) - rates (Sum.inl 12)
      | _, _ => 0 := by
    intro x y
    simp only [parentMatrix, compartmentMatrix]
    by_cases hxy : x = y
    · subst hxy
      rw [if_pos rfl, Finset.sum_erase_eq_sub (Finset.mem_univ x), Fin.sum_univ_six]
      fin_cases x <;>
        (simp [parentLeakRate, liftBase, parentEdgeRate_base_table] <;> ring)
    · rw [if_neg hxy, parentEdgeRate_base_table]
      fin_cases x <;> fin_cases y <;> first | rfl | (exfalso; exact hxy rfl)
  ext x y
  simp only [charPolyMatrix, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.map_apply, hA x y,
    baseSparseMat, Matrix.of_apply, Matrix.cons_val']
  fin_cases x <;> fin_cases y <;> simp <;> ring

lemma denomPoly_base_eq {R : Type*} [CommRing R] (rates : ParentParam 0 → R) :
    denomPoly (parentMatrix Fin.elim0 rates) =
      closedBaseD (fun j : Fin 14 => rates (Sum.inl j)) := by
  rw [denomPoly, charPolyMatrix_base_eq, baseSparseMat_det]
  rfl

lemma numerPoly_U_base_eq {R : Type*} [CommRing R] (rates : ParentParam 0 → R) :
    numerPoly (parentMatrix Fin.elim0 rates) (liftBase 0 2) (liftBase 0 0) =
      closedBaseNU (fun j : Fin 14 => rates (Sum.inl j)) := by
  rw [numerPoly, charPolyMatrix_base_eq]
  exact baseSparseMat_adj_2_0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

lemma numerPoly_V_base_eq {R : Type*} [CommRing R] (rates : ParentParam 0 → R) :
    numerPoly (parentMatrix Fin.elim0 rates) (liftBase 0 2) (liftBase 0 4) =
      closedBaseNV (fun j : Fin 14 => rates (Sum.inl j)) := by
  rw [numerPoly, charPolyMatrix_base_eq]
  exact baseSparseMat_adj_2_4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-! ### 2. Dual-Number Evaluation and Computable Integer Arithmetic -/

/-- Ring homomorphism `ℚ[σ] →+* DualNumber R` sending `X q ↦ inl (x q) + (if q = p then eps else 0)`,
recovering both `aeval x f` (first component) and `aeval x (pderiv p f)` (second component). -/
noncomputable def dualEvalHom {σ R : Type*} [DecidableEq σ] [CommRing R] [Algebra ℚ R]
    (x : σ → R) (p : σ) : MvPolynomial σ ℚ →+* DualNumber R :=
  MvPolynomial.eval₂Hom
    ((TrivSqZeroExt.inlHom R R).comp (algebraMap ℚ R))
    (fun q => TrivSqZeroExt.inl (x q) + if q = p then DualNumber.eps else 0)

lemma dualEvalHom_fst_snd {σ R : Type*} [DecidableEq σ] [CommRing R] [Algebra ℚ R]
    (x : σ → R) (p : σ) (f : MvPolynomial σ ℚ) :
    (dualEvalHom x p f).fst = MvPolynomial.aeval x f ∧
    (dualEvalHom x p f).snd = MvPolynomial.aeval x (MvPolynomial.pderiv p f) := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [dualEvalHom, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, TrivSqZeroExt.inlHom_apply]
    simp
  | add f g hf hg =>
    simp only [map_add, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, hf.1, hf.2, hg.1, hg.2,
      and_self]
  | mul_X f q hf =>
    have hq : dualEvalHom x p (MvPolynomial.X q) =
        TrivSqZeroExt.inl (x q) + if q = p then DualNumber.eps else 0 := by
      simp [dualEvalHom]
    rw [map_mul, hq, TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, hf.1, hf.2]
    rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, map_add, map_mul, map_mul,
      MvPolynomial.aeval_X]
    by_cases hqp : q = p
    · subst hqp
      simp [DualNumber.fst_eps, DualNumber.snd_eps, smul_eq_mul, op_smul_eq_mul, mul_comm, add_comm]
    · simp [hqp, Pi.single_eq_of_ne (Ne.symm hqp), smul_eq_mul, op_smul_eq_mul, mul_comm]

/-- Computable dual integers `a + b ε` (`ε² = 0`). -/
structure DualInt where
  re : ℤ
  du : ℤ
  deriving DecidableEq

def DualInt.zero : DualInt := ⟨0, 0⟩
def DualInt.add (x y : DualInt) : DualInt := ⟨x.re + y.re, x.du + y.du⟩
def DualInt.neg (x : DualInt) : DualInt := ⟨-x.re, -x.du⟩
def DualInt.sub (x y : DualInt) : DualInt := ⟨x.re - y.re, x.du - y.du⟩
def DualInt.mul (x y : DualInt) : DualInt := ⟨x.re * y.re, x.re * y.du + x.du * y.re⟩

instance : Zero DualInt := ⟨DualInt.zero⟩
instance : Add DualInt := ⟨DualInt.add⟩
instance : Neg DualInt := ⟨DualInt.neg⟩
instance : Sub DualInt := ⟨DualInt.sub⟩
instance : Mul DualInt := ⟨DualInt.mul⟩

/-- Map `DualInt` into `DualNumber ℚ`. -/
def DualInt.toDualQ (x : DualInt) : DualNumber ℚ :=
  TrivSqZeroExt.inl (x.re : ℚ) + TrivSqZeroExt.inr (x.du : ℚ)

lemma DualInt.toDualQ_zero : (0 : DualInt).toDualQ = 0 := by
  change (DualInt.zero).toDualQ = 0
  ext <;> simp [DualInt.toDualQ, DualInt.zero]

lemma DualInt.toDualQ_add (x y : DualInt) : (x + y).toDualQ = x.toDualQ + y.toDualQ := by
  change (DualInt.add x y).toDualQ = _
  ext <;> simp [DualInt.toDualQ, DualInt.add]

lemma DualInt.toDualQ_neg (x : DualInt) : (-x).toDualQ = -x.toDualQ := by
  change (DualInt.neg x).toDualQ = _
  ext <;> simp [DualInt.toDualQ, DualInt.neg]

lemma DualInt.toDualQ_sub (x y : DualInt) : (x - y).toDualQ = x.toDualQ - y.toDualQ := by
  change (DualInt.sub x y).toDualQ = _
  ext <;> simp [DualInt.toDualQ, DualInt.sub]

lemma DualInt.toDualQ_mul (x y : DualInt) : (x * y).toDualQ = x.toDualQ * y.toDualQ := by
  change (DualInt.mul x y).toDualQ = _
  ext <;> simp [DualInt.toDualQ, DualInt.mul, smul_eq_mul, op_smul_eq_mul] <;> ring

/-- Computable degree `≤ 6` polynomials over `DualInt` represented by 7 coefficients. -/
abbrev Poly7 := Fin 7 → DualInt

def Poly7.const (c : DualInt) : Poly7 := fun i => if i = 0 then c else 0
def Poly7.add (p q : Poly7) : Poly7 := fun i => p i + q i
def Poly7.sub (p q : Poly7) : Poly7 := fun i => p i - q i
def Poly7.scale (c : DualInt) (p : Poly7) : Poly7 := fun i => c * p i
def Poly7.mulLin (c : DualInt) (p : Poly7) : Poly7 :=
  fun i => c * p i + if h : i.val = 0 then 0 else p ⟨i.val - 1, by omega⟩

noncomputable def Poly7.toPoly (p : Poly7) : Polynomial (DualNumber ℚ) :=
  ∑ i : Fin 7, Polynomial.C (p i).toDualQ * Polynomial.X ^ i.val

lemma Poly7.coeff_toPoly (p : Poly7) (i : Fin 7) :
    p.toPoly.coeff i.val = (p i).toDualQ := by
  rw [Poly7.toPoly, Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single i]
  · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  · intro j _ hji
    have hne : i.val ≠ j.val := fun h => hji (Fin.ext h.symm)
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

lemma Poly7.toPoly_const (c : DualInt) :
    (Poly7.const c).toPoly = Polynomial.C c.toDualQ := by
  rw [Poly7.toPoly, Finset.sum_eq_single 0]
  · simp [Poly7.const]
  · intro j _ hj0
    simp [Poly7.const, hj0, DualInt.toDualQ_zero]
  · intro h; exact (h (Finset.mem_univ 0)).elim

lemma Poly7.toPoly_add (p q : Poly7) :
    (Poly7.add p q).toPoly = p.toPoly + q.toPoly := by
  simp only [Poly7.toPoly, Poly7.add, DualInt.toDualQ_add, map_add, add_mul, Finset.sum_add_distrib]

lemma Poly7.toPoly_sub (p q : Poly7) :
    (Poly7.sub p q).toPoly = p.toPoly - q.toPoly := by
  simp only [Poly7.toPoly, Poly7.sub, DualInt.toDualQ_sub, map_sub, sub_mul, Finset.sum_sub_distrib]

lemma Poly7.toPoly_scale (c : DualInt) (p : Poly7) :
    (Poly7.scale c p).toPoly = Polynomial.C c.toDualQ * p.toPoly := by
  simp only [Poly7.toPoly, Poly7.scale, DualInt.toDualQ_mul, map_mul, Finset.mul_sum, mul_assoc]

lemma Poly7.toPoly_mulLin (c : DualInt) (p : Poly7) (h6 : p 6 = 0) :
    (Poly7.mulLin c p).toPoly = (Polynomial.X + Polynomial.C c.toDualQ) * p.toPoly := by
  apply Polynomial.ext
  intro d
  by_cases hd : d < 7
  · let i : Fin 7 := ⟨d, hd⟩
    change (Poly7.mulLin c p).toPoly.coeff i.val = _
    rw [Poly7.coeff_toPoly, Poly7.mulLin, DualInt.toDualQ_add, DualInt.toDualQ_mul]
    rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul]
    cases d with
    | zero =>
      simp only [i, ↓reduceDIte, DualInt.toDualQ_zero, add_zero,
        Polynomial.coeff_X_mul_zero, zero_add]
      have h0 : p.toPoly.coeff 0 = (p ⟨0, hd⟩).toDualQ := Poly7.coeff_toPoly p ⟨0, hd⟩
      rw [h0]
    | succ d' =>
      simp only [i, Nat.succ_ne_zero, ↓reduceDIte, Nat.succ_sub_one, Polynomial.coeff_X_mul]
      have h1 : p.toPoly.coeff d' = (p ⟨d', by omega⟩).toDualQ := Poly7.coeff_toPoly p ⟨d', by omega⟩
      have h2 : p.toPoly.coeff (d' + 1) = (p ⟨d' + 1, hd⟩).toDualQ := Poly7.coeff_toPoly p ⟨d' + 1, hd⟩
      rw [h1, h2, add_comm]
  · have hzero_ge : ∀ (q : Poly7) (m : ℕ), 7 ≤ m → q.toPoly.coeff m = 0 := by
      intro q m hm
      rw [Poly7.toPoly, Polynomial.finsetSum_coeff]
      apply Finset.sum_eq_zero; intro j _
      have hne : m ≠ j.val := by omega
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
    rw [hzero_ge _ d (by omega), add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      hzero_ge p d (by omega), mul_zero, add_zero]
    cases d with
    | zero => omega
    | succ d' =>
      rw [Polynomial.coeff_X_mul]
      by_cases hd6 : d' = 6
      · subst hd6
        rw [show (6 : ℕ) = (6 : Fin 7).val from rfl, Poly7.coeff_toPoly, h6, DualInt.toDualQ_zero]
      · rw [hzero_ge p d' (by omega)]

/-- Degree bound predicate on `Poly7`: coefficients at indices `≥ deg + 1` vanish. -/
def Poly7.DegLe (p : Poly7) (n : ℕ) : Prop :=
  ∀ i : Fin 7, n < i.val → p i = 0

lemma Poly7.degLe_const (c : DualInt) : (Poly7.const c).DegLe 0 := by
  intro i hi
  unfold Poly7.const
  rw [if_neg (fun h => by subst h; simp at hi)]

lemma Poly7.degLe_mono {p : Poly7} {m n : ℕ} (hp : p.DegLe m) (hmn : m ≤ n) : p.DegLe n :=
  fun i hi => hp i (by omega)

lemma Poly7.degLe_add {p q : Poly7} {n : ℕ} (hp : p.DegLe n) (hq : q.DegLe n) :
    (Poly7.add p q).DegLe n := by
  intro i hi
  change DualInt.add (p i) (q i) = DualInt.zero
  rw [hp i hi, hq i hi]
  rfl

lemma Poly7.degLe_sub {p q : Poly7} {n : ℕ} (hp : p.DegLe n) (hq : q.DegLe n) :
    (Poly7.sub p q).DegLe n := by
  intro i hi
  change DualInt.sub (p i) (q i) = DualInt.zero
  rw [hp i hi, hq i hi]
  rfl

lemma Poly7.degLe_scale (c : DualInt) {p : Poly7} {n : ℕ} (hp : p.DegLe n) :
    (Poly7.scale c p).DegLe n := by
  intro i hi
  change DualInt.mul c (p i) = DualInt.zero
  rw [hp i hi]
  change DualInt.mul c ⟨0, 0⟩ = ⟨0, 0⟩
  simp [DualInt.mul]

lemma Poly7.degLe_mulLin (c : DualInt) {p : Poly7} {n : ℕ} (hp : p.DegLe n) :
    (Poly7.mulLin c p).DegLe (n + 1) := by
  intro i hi
  have hi0 : i.val ≠ 0 := by omega
  change DualInt.add (DualInt.mul c (p i)) (if h : i.val = 0 then 0 else p ⟨i.val - 1, by omega⟩) =
    DualInt.zero
  rw [dif_neg hi0, hp i (by omega), hp ⟨i.val - 1, by omega⟩ (by simp; omega)]
  change DualInt.add (DualInt.mul c ⟨0, 0⟩) ⟨0, 0⟩ = ⟨0, 0⟩
  simp [DualInt.add, DualInt.mul]

/-- Computable `DualInt` version of `closedBaseD`. -/
def closedBaseDComp (r : Fin 14 → DualInt) : Poly7 :=
  let a := r 0; let b := r 1; let c := r 2; let d := r 3; let e := r 4
  let f1 := r 5; let g := r 6; let h := r 7; let i := r 8; let j := r 9
  let k := r 10; let l := r 11; let m := r 12; let t := r 13
  let c0 := a + l + t
  let c1 := b
  let c2 := c + d + j + k
  let c3 := e + g
  let c4 := f1 + i
  let c5 := h + m
  let p_d0 := Poly7.mulLin c0 (Poly7.const ⟨1, 0⟩)
  let p_d3 := Poly7.mulLin c3 (Poly7.const ⟨1, 0⟩)
  let det3A := Poly7.add
    (Poly7.mulLin c4 (Poly7.sub (Poly7.scale (-k) p_d0) (Poly7.const (a * c))))
    (Poly7.scale j (Poly7.sub (Poly7.scale (-f1) p_d0) (Poly7.const (a * i))))
  let det3B := Poly7.add
    (Poly7.const ((-l) * (c * f1 - i * k)))
    (Poly7.scale d (Poly7.sub (Poly7.scale (-f1) p_d0) (Poly7.const (a * i))))
  let m55_4 := Poly7.add (Poly7.mulLin c3 det3A) (Poly7.scale e det3B)
  let prod034 := Poly7.mulLin c4 (Poly7.mulLin c3 p_d0)
  let m55 := Poly7.add
    (Poly7.mulLin c1 (Poly7.mulLin c2 (Poly7.sub prod034 (Poly7.const (i * e * l)))))
    (Poly7.scale b m55_4)
  let det3C := Poly7.sub
    (Poly7.scale (-c) (Poly7.mulLin c4 p_d3))
    (Poly7.scale i (Poly7.add (Poly7.const (d * e)) (Poly7.scale j p_d3)))
  let det3D := Poly7.sub
    (Poly7.mulLin c4 (Poly7.sub (Poly7.scale (-d) p_d0) (Poly7.const (c * l))))
    (Poly7.const (j * i * l))
  let m15_4 := Poly7.add (Poly7.scale t det3C) (Poly7.scale g det3D)
  Poly7.add (Poly7.mulLin c5 m55) (Poly7.scale (h * b) m15_4)

/-- Computable `DualInt` version of `closedBaseNU`. -/
def closedBaseNUComp (r : Fin 14 → DualInt) : Poly7 :=
  let a := r 0; let b := r 1; let e := r 4; let f1 := r 5; let g := r 6
  let h := r 7; let i := r 8; let l := r 11; let m := r 12; let t := r 13
  let c3 := e + g; let c4 := f1 + i; let c5 := h + m
  let p_d3 := Poly7.mulLin c3 (Poly7.const ⟨1, 0⟩)
  let p_d5 := Poly7.mulLin c5 (Poly7.const ⟨1, 0⟩)
  let term1 := Poly7.scale a (Poly7.mulLin c5 (Poly7.mulLin c4 p_d3))
  let term2 := Poly7.scale (f1 * e * l) p_d5
  let term3 := Poly7.scale h (Poly7.mulLin c4 (Poly7.add (Poly7.scale t p_d3) (Poly7.const (g * l))))
  Poly7.scale b (Poly7.add (Poly7.add term1 term2) term3)

/-- Computable `DualInt` version of `closedBaseNV`. -/
def closedBaseNVComp (r : Fin 14 → DualInt) : Poly7 :=
  let a := r 0; let b := r 1; let e := r 4; let f1 := r 5; let g := r 6
  let h := r 7; let i := r 8; let l := r 11; let m := r 12; let t := r 13
  let c0 := a + l + t; let c3 := e + g; let c5 := h + m
  let p_d0 := Poly7.mulLin c0 (Poly7.const ⟨1, 0⟩)
  let p_d3 := Poly7.mulLin c3 (Poly7.const ⟨1, 0⟩)
  let term1 := Poly7.scale f1 (Poly7.mulLin c5 (Poly7.mulLin c3 p_d0))
  let term2 := Poly7.scale i
    (Poly7.add
      (Poly7.scale a (Poly7.mulLin c5 p_d3))
      (Poly7.scale h (Poly7.add (Poly7.scale t p_d3) (Poly7.const (g * l)))))
  Poly7.scale b (Poly7.add term1 term2)

lemma closedBaseDComp_toPoly (r : Fin 14 → DualInt) :
    (closedBaseDComp r).toPoly = closedBaseD (fun j => (r j).toDualQ) := by
  have h1 : (⟨1, 0⟩ : DualInt).toDualQ = 1 := by ext <;> simp [DualInt.toDualQ]
  let c0 := r 0 + r 11 + r 13; let c1 := r 1; let c2 := r 2 + r 3 + r 9 + r 10
  let c3 := r 4 + r 6; let c4 := r 5 + r 8; let c5 := r 7 + r 12
  let p_d0 := Poly7.mulLin c0 (Poly7.const ⟨1, 0⟩)
  let p_d3 := Poly7.mulLin c3 (Poly7.const ⟨1, 0⟩)
  have hd0 : p_d0.DegLe 1 := Poly7.degLe_mulLin _ (Poly7.degLe_const _)
  have hd3 : p_d3.DegLe 1 := Poly7.degLe_mulLin _ (Poly7.degLe_const _)
  let s1 := Poly7.sub (Poly7.scale (-r 10) p_d0) (Poly7.const (r 0 * r 2))
  have hs1 : s1.DegLe 1 := Poly7.degLe_sub (Poly7.degLe_scale _ hd0) (Poly7.degLe_mono (Poly7.degLe_const _) (by omega))
  let det3A := Poly7.add (Poly7.mulLin c4 s1)
    (Poly7.scale (r 9) (Poly7.sub (Poly7.scale (-r 5) p_d0) (Poly7.const (r 0 * r 8))))
  have h3A : det3A.DegLe 2 := Poly7.degLe_add (Poly7.degLe_mulLin _ hs1)
    (Poly7.degLe_mono (Poly7.degLe_scale _ (Poly7.degLe_sub (Poly7.degLe_scale _ hd0)
      (Poly7.degLe_mono (Poly7.degLe_const _) (by omega)))) (by omega))
  let det3B := Poly7.add (Poly7.const ((-r 11) * (r 2 * r 5 - r 8 * r 10)))
    (Poly7.scale (r 3) (Poly7.sub (Poly7.scale (-r 5) p_d0) (Poly7.const (r 0 * r 8))))
  have h3B : det3B.DegLe 1 := Poly7.degLe_add (Poly7.degLe_mono (Poly7.degLe_const _) (by omega))
    (Poly7.degLe_scale _ (Poly7.degLe_sub (Poly7.degLe_scale _ hd0)
      (Poly7.degLe_mono (Poly7.degLe_const _) (by omega))))
  let m55_4 := Poly7.add (Poly7.mulLin c3 det3A) (Poly7.scale (r 4) det3B)
  have hm55_4 : m55_4.DegLe 3 := Poly7.degLe_add (Poly7.degLe_mulLin _ h3A)
    (Poly7.degLe_mono (Poly7.degLe_scale _ h3B) (by omega))
  let prod03 := Poly7.mulLin c3 p_d0
  have hp03 : prod03.DegLe 2 := Poly7.degLe_mulLin _ hd0
  let prod034 := Poly7.mulLin c4 prod03
  have hp034 : prod034.DegLe 3 := Poly7.degLe_mulLin _ hp03
  let s034 := Poly7.sub prod034 (Poly7.const (r 8 * r 4 * r 11))
  have hs034 : s034.DegLe 3 := Poly7.degLe_sub hp034 (Poly7.degLe_mono (Poly7.degLe_const _) (by omega))
  let p2_034 := Poly7.mulLin c2 s034
  have hp2 : p2_034.DegLe 4 := Poly7.degLe_mulLin _ hs034
  let m55 := Poly7.add (Poly7.mulLin c1 p2_034) (Poly7.scale (r 1) m55_4)
  have hm55 : m55.DegLe 5 := Poly7.degLe_add (Poly7.degLe_mulLin _ hp2)
    (Poly7.degLe_mono (Poly7.degLe_scale _ hm55_4) (by omega))
  let sD := Poly7.sub (Poly7.scale (-r 3) p_d0) (Poly7.const (r 2 * r 11))
  have hsD : sD.DegLe 1 := Poly7.degLe_sub (Poly7.degLe_scale _ hd0) (Poly7.degLe_mono (Poly7.degLe_const _) (by omega))
  change (Poly7.add (Poly7.mulLin c5 m55) (Poly7.scale (r 7 * r 1)
    (Poly7.add (Poly7.scale (r 13) (Poly7.sub (Poly7.scale (-r 2) (Poly7.mulLin c4 p_d3))
      (Poly7.scale (r 8) (Poly7.add (Poly7.const (r 3 * r 4)) (Poly7.scale (r 9) p_d3)))))
    (Poly7.scale (r 6) (Poly7.sub (Poly7.mulLin c4 sD) (Poly7.const (r 9 * r 8 * r 11))))))).toPoly = _
  simp only [m55, p2_034, s034, prod034, prod03, m55_4, det3A, det3B, s1, sD, p_d0, p_d3,
    Poly7.toPoly_add, Poly7.toPoly_sub, Poly7.toPoly_scale, Poly7.toPoly_const,
    Poly7.toPoly_mulLin c5 m55 (hm55 6 (by decide)),
    Poly7.toPoly_mulLin c1 p2_034 (hp2 6 (by decide)),
    Poly7.toPoly_mulLin c2 s034 (hs034 6 (by decide)),
    Poly7.toPoly_mulLin c4 prod03 (hp03 6 (by decide)),
    Poly7.toPoly_mulLin c3 p_d0 (hd0 6 (by decide)),
    Poly7.toPoly_mulLin c3 det3A (h3A 6 (by decide)),
    Poly7.toPoly_mulLin c4 s1 (hs1 6 (by decide)),
    Poly7.toPoly_mulLin c4 p_d3 (hd3 6 (by decide)),
    Poly7.toPoly_mulLin c4 sD (hsD 6 (by decide)),
    Poly7.toPoly_mulLin c0 _ (Poly7.degLe_const _ 6 (by decide)),
    Poly7.toPoly_mulLin c3 _ (Poly7.degLe_const _ 6 (by decide))]
  simp only [c0, c1, c2, c3, c4, c5, DualInt.toDualQ_add, DualInt.toDualQ_sub, DualInt.toDualQ_mul,
    DualInt.toDualQ_neg, h1, map_add, map_sub, map_mul, map_neg, map_one, closedBaseD]
  ring

lemma closedBaseNUComp_toPoly (r : Fin 14 → DualInt) :
    (closedBaseNUComp r).toPoly = closedBaseNU (fun j => (r j).toDualQ) := by
  have h1 : (⟨1, 0⟩ : DualInt).toDualQ = 1 := by ext <;> simp [DualInt.toDualQ]
  let c3 := r 4 + r 6; let c4 := r 5 + r 8; let c5 := r 7 + r 12
  let p_d3 := Poly7.mulLin c3 (Poly7.const ⟨1, 0⟩)
  let p_d5 := Poly7.mulLin c5 (Poly7.const ⟨1, 0⟩)
  have hd3 : p_d3.DegLe 1 := Poly7.degLe_mulLin _ (Poly7.degLe_const _)
  have h43 : (Poly7.mulLin c4 p_d3).DegLe 2 := Poly7.degLe_mulLin _ hd3
  let s3 := Poly7.add (Poly7.scale (r 13) p_d3) (Poly7.const (r 6 * r 11))
  have hs3 : s3.DegLe 1 := Poly7.degLe_add (Poly7.degLe_scale _ hd3)
    (Poly7.degLe_mono (Poly7.degLe_const _) (by omega))
  change (Poly7.scale (r 1) (Poly7.add (Poly7.add
    (Poly7.scale (r 0) (Poly7.mulLin c5 (Poly7.mulLin c4 p_d3)))
    (Poly7.scale (r 5 * r 4 * r 11) p_d5))
    (Poly7.scale (r 7) (Poly7.mulLin c4 s3)))).toPoly = _
  rw [Poly7.toPoly_scale, Poly7.toPoly_add, Poly7.toPoly_add, Poly7.toPoly_scale,
    Poly7.toPoly_mulLin c5 _ (h43 6 (by decide)), Poly7.toPoly_mulLin c4 p_d3 (hd3 6 (by decide)),
    Poly7.toPoly_scale, Poly7.toPoly_scale, Poly7.toPoly_mulLin c4 s3 (hs3 6 (by decide))]
  simp only [s3, p_d3, p_d5, Poly7.toPoly_add, Poly7.toPoly_scale,
    Poly7.toPoly_mulLin c3 _ (Poly7.degLe_const _ 6 (by decide)),
    Poly7.toPoly_mulLin c5 _ (Poly7.degLe_const _ 6 (by decide)),
    Poly7.toPoly_const]
  simp only [c3, c4, c5, DualInt.toDualQ_add, DualInt.toDualQ_mul, h1, map_add, map_mul, map_one,
    closedBaseNU]
  ring

lemma closedBaseNVComp_toPoly (r : Fin 14 → DualInt) :
    (closedBaseNVComp r).toPoly = closedBaseNV (fun j => (r j).toDualQ) := by
  have h1 : (⟨1, 0⟩ : DualInt).toDualQ = 1 := by ext <;> simp [DualInt.toDualQ]
  let c0 := r 0 + r 11 + r 13; let c3 := r 4 + r 6; let c5 := r 7 + r 12
  let p_d0 := Poly7.mulLin c0 (Poly7.const ⟨1, 0⟩)
  let p_d3 := Poly7.mulLin c3 (Poly7.const ⟨1, 0⟩)
  have hd0 : p_d0.DegLe 1 := Poly7.degLe_mulLin _ (Poly7.degLe_const _)
  have hd3 : p_d3.DegLe 1 := Poly7.degLe_mulLin _ (Poly7.degLe_const _)
  have h30 : (Poly7.mulLin c3 p_d0).DegLe 2 := Poly7.degLe_mulLin _ hd0
  change (Poly7.scale (r 1) (Poly7.add
    (Poly7.scale (r 5) (Poly7.mulLin c5 (Poly7.mulLin c3 p_d0)))
    (Poly7.scale (r 8) (Poly7.add (Poly7.scale (r 0) (Poly7.mulLin c5 p_d3))
      (Poly7.scale (r 7) (Poly7.add (Poly7.scale (r 13) p_d3) (Poly7.const (r 6 * r 11)))))))).toPoly = _
  rw [Poly7.toPoly_scale, Poly7.toPoly_add, Poly7.toPoly_scale,
    Poly7.toPoly_mulLin c5 _ (h30 6 (by decide)), Poly7.toPoly_mulLin c3 p_d0 (hd0 6 (by decide)),
    Poly7.toPoly_scale, Poly7.toPoly_add, Poly7.toPoly_scale,
    Poly7.toPoly_mulLin c5 p_d3 (hd3 6 (by decide)), Poly7.toPoly_scale, Poly7.toPoly_add,
    Poly7.toPoly_scale, Poly7.toPoly_const]
  simp only [p_d0, p_d3, Poly7.toPoly_mulLin c0 _ (Poly7.degLe_const _ 6 (by decide)),
    Poly7.toPoly_mulLin c3 _ (Poly7.degLe_const _ 6 (by decide)), Poly7.toPoly_const]
  simp only [c0, c3, c5, DualInt.toDualQ_add, DualInt.toDualQ_mul, h1, map_add, map_mul, map_one,
    closedBaseNV]
  ring

/-- Computable `DualInt` rates for `basePoint t` with unit perturbation in coordinate `p`. -/
def baseDualRates (t : ℤ) (p : Fin 14) (q : Fin 14) : DualInt :=
  ⟨if q.val < 13 then (q.val + 1 : ℤ) else t, if q = p then 1 else 0⟩

/-- Computable `(i, j)` entry of the `14 × 14` Jacobian `J(t)` at `(1, 2, ..., 13, t)`. -/
def baseJComp (t : ℤ) (i j : Fin 14) : ℤ :=
  let r := baseDualRates t j
  if h1 : i.val < 6 then
    (closedBaseDComp r ⟨i.val, by omega⟩).du
  else if h2 : i.val < 10 then
    (closedBaseNUComp r ⟨i.val - 6, by omega⟩).du
  else
    (closedBaseNVComp r ⟨i.val - 10, by omega⟩).du

lemma slotEquivParam_zero_symm (i : Fin 14) :
    (slotEquivParam 0).symm (Sum.inl i) =
      if h1 : i.val < 6 then Sum.inl ⟨i.val, h1⟩
      else if h2 : i.val < 10 then Sum.inr (Sum.inl ⟨i.val - 6, by omega⟩)
      else Sum.inr (Sum.inr ⟨i.val - 10, by omega⟩) := by
  fin_cases i <;> rfl

lemma eval_parentJacobian_basePoint (t : ℤ) (i j : Fin 14) :
    MvPolynomial.eval (basePoint (t : ℚ))
      (parentJacobian Fin.elim0 ((slotEquivParam 0).symm (Sum.inl i)) (Sum.inl j)) =
    (baseJComp t i j : ℚ) := by
  have h1 := (dualEvalHom_fst_snd (basePoint (t : ℚ)) (Sum.inl j)
    (parentCoeffMap Fin.elim0 ((slotEquivParam 0).symm (Sum.inl i)))).2
  have hae : MvPolynomial.eval (basePoint (t : ℚ))
      (MvPolynomial.pderiv (Sum.inl j) (parentCoeffMap Fin.elim0 ((slotEquivParam 0).symm (Sum.inl i)))) =
      MvPolynomial.aeval (basePoint (t : ℚ))
        (MvPolynomial.pderiv (Sum.inl j) (parentCoeffMap Fin.elim0 ((slotEquivParam 0).symm (Sum.inl i)))) := by
    simp [MvPolynomial.aeval_def, MvPolynomial.eval_eq']
  rw [parentJacobian, hae, ← h1]
  have hmap_rates :
      (fun q : Fin 14 => dualEvalHom (basePoint (t : ℚ)) (Sum.inl j)
        (MvPolynomial.X (Sum.inl q))) =
      (fun q : Fin 14 => (baseDualRates t j q).toDualQ) := by
    funext q
    ext
    · simp only [dualEvalHom, MvPolynomial.eval₂Hom_X', basePoint, baseDualRates, DualInt.toDualQ,
        TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr]
      split_ifs <;> simp [DualNumber.fst_eps]
    · simp only [dualEvalHom, MvPolynomial.eval₂Hom_X', basePoint, baseDualRates, DualInt.toDualQ,
        TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr]
      by_cases hqj : q = j
      · subst hqj; simp [DualNumber.snd_eps]
      · simp [hqj]
  have hD_map :
      (denomPoly (parentMatrix Fin.elim0 MvPolynomial.X)).map
        (dualEvalHom (basePoint (t : ℚ)) (Sum.inl j)) =
      (closedBaseDComp (baseDualRates t j)).toPoly := by
    rw [denomPoly_base_eq, closedBaseDComp_toPoly, ← hmap_rates]
    simp only [closedBaseD, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_neg, Polynomial.map_C, Polynomial.map_X]
  have hNU_map :
      (numerPoly (parentMatrix Fin.elim0 MvPolynomial.X) (liftBase 0 2) (liftBase 0 0)).map
        (dualEvalHom (basePoint (t : ℚ)) (Sum.inl j)) =
      (closedBaseNUComp (baseDualRates t j)).toPoly := by
    rw [numerPoly_U_base_eq, closedBaseNUComp_toPoly, ← hmap_rates]
    simp only [closedBaseNU, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_X]
  have hNV_map :
      (numerPoly (parentMatrix Fin.elim0 MvPolynomial.X) (liftBase 0 2) (liftBase 0 4)).map
        (dualEvalHom (basePoint (t : ℚ)) (Sum.inl j)) =
      (closedBaseNVComp (baseDualRates t j)).toPoly := by
    rw [numerPoly_V_base_eq, closedBaseNVComp_toPoly, ← hmap_rates]
    simp only [closedBaseNV, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_X]
  rw [slotEquivParam_zero_symm i, baseJComp]
  split_ifs with hlt6 hlt10
  · simp only [parentCoeffMap, coeffMapAt]
    have hc := Poly7.coeff_toPoly (closedBaseDComp (baseDualRates t j)) ⟨i.val, by omega⟩
    rw [← Polynomial.coeff_map, hD_map]
    change ((closedBaseDComp (baseDualRates t j)).toPoly.coeff (⟨i.val, by omega⟩ : Fin 7).val).snd = _
    rw [hc, DualInt.toDualQ]; simp
  · simp only [parentCoeffMap, coeffMapAt]
    have hc := Poly7.coeff_toPoly (closedBaseNUComp (baseDualRates t j)) ⟨i.val - 6, by omega⟩
    rw [← Polynomial.coeff_map, hNU_map]
    change ((closedBaseNUComp (baseDualRates t j)).toPoly.coeff (⟨i.val - 6, by omega⟩ : Fin 7).val).snd = _
    rw [hc, DualInt.toDualQ]; simp
  · simp only [parentCoeffMap, coeffMapAt]
    have hc := Poly7.coeff_toPoly (closedBaseNVComp (baseDualRates t j)) ⟨i.val - 10, by omega⟩
    rw [← Polynomial.coeff_map, hNV_map]
    change ((closedBaseNVComp (baseDualRates t j)).toPoly.coeff (⟨i.val - 10, by omega⟩ : Fin 7).val).snd = _
    rw [hc, DualInt.toDualQ]; simp

/-! ### 3. Exact `t`-Affineness of `parentJacobian Fin.elim0` in `DualNumber (Polynomial ℚ)` -/

/-- Degree bound on `DualNumber (Polynomial ℚ)`: both real and dual parts have `natDegree ≤ k`. -/
def dualDegLe (k : ℕ) (x : DualNumber (Polynomial ℚ)) : Prop :=
  x.fst.natDegree ≤ k ∧ x.snd.natDegree ≤ k

/-- Coefficient-wise `dualDegLe k` for a polynomial over `DualNumber (Polynomial ℚ)`. -/
def polyDualDegLe (k : ℕ) (p : Polynomial (DualNumber (Polynomial ℚ))) : Prop :=
  ∀ d, dualDegLe k (p.coeff d)

lemma dualDegLe_zero_const (c : DualNumber (Polynomial ℚ)) (h : dualDegLe 0 c) :
    polyDualDegLe 0 (Polynomial.C c) := by
  intro d; rw [Polynomial.coeff_C]; split_ifs
  · exact h
  · exact ⟨by simp, by simp⟩

lemma dualDegLe_one_const (c : DualNumber (Polynomial ℚ)) (h : dualDegLe 1 c) :
    polyDualDegLe 1 (Polynomial.C c) := by
  intro d; rw [Polynomial.coeff_C]; split_ifs
  · exact h
  · exact ⟨by simp, by simp⟩

lemma polyDualDegLe_X : polyDualDegLe 0 (Polynomial.X : Polynomial (DualNumber (Polynomial ℚ))) := by
  intro d; rw [Polynomial.coeff_X]; split_ifs <;> exact ⟨by simp, by simp⟩

lemma polyDualDegLe_mono {p : Polynomial (DualNumber (Polynomial ℚ))} (h : polyDualDegLe 0 p) :
    polyDualDegLe 1 p :=
  fun d => ⟨le_trans (h d).1 (Nat.zero_le 1), le_trans (h d).2 (Nat.zero_le 1)⟩

lemma polyDualDegLe_add {k : ℕ} {p q : Polynomial (DualNumber (Polynomial ℚ))}
    (hp : polyDualDegLe k p) (hq : polyDualDegLe k q) : polyDualDegLe k (p + q) := by
  intro d; rw [Polynomial.coeff_add]
  exact ⟨le_trans (Polynomial.natDegree_add_le _ _) (max_le (hp d).1 (hq d).1),
    le_trans (Polynomial.natDegree_add_le _ _) (max_le (hp d).2 (hq d).2)⟩

lemma polyDualDegLe_neg {k : ℕ} {p : Polynomial (DualNumber (Polynomial ℚ))}
    (hp : polyDualDegLe k p) : polyDualDegLe k (-p) := by
  intro d; rw [Polynomial.coeff_neg]
  exact ⟨by simpa using (hp d).1, by simpa using (hp d).2⟩

lemma polyDualDegLe_sub {k : ℕ} {p q : Polynomial (DualNumber (Polynomial ℚ))}
    (hp : polyDualDegLe k p) (hq : polyDualDegLe k q) : polyDualDegLe k (p - q) := by
  intro d; rw [Polynomial.coeff_sub]
  exact ⟨le_trans (Polynomial.natDegree_sub_le _ _) (max_le (hp d).1 (hq d).1),
    le_trans (Polynomial.natDegree_sub_le _ _) (max_le (hp d).2 (hq d).2)⟩

lemma dualDegLe_mul {a b : ℕ} {x y : DualNumber (Polynomial ℚ)}
    (hx : dualDegLe a x) (hy : dualDegLe b y) : dualDegLe (a + b) (x * y) := by
  constructor
  · rw [TrivSqZeroExt.fst_mul]
    exact le_trans Polynomial.natDegree_mul_le (Nat.add_le_add hx.1 hy.1)
  · rw [TrivSqZeroExt.snd_mul, smul_eq_mul, op_smul_eq_mul]
    exact le_trans (Polynomial.natDegree_add_le _ _)
      (max_le (le_trans Polynomial.natDegree_mul_le (Nat.add_le_add hx.1 hy.2))
        (le_trans Polynomial.natDegree_mul_le (Nat.add_le_add hx.2 hy.1)))

lemma polyDualDegLe_mul {a b : ℕ} {p q : Polynomial (DualNumber (Polynomial ℚ))}
    (hp : polyDualDegLe a p) (hq : polyDualDegLe b q) : polyDualDegLe (a + b) (p * q) := by
  intro d; rw [Polynomial.coeff_mul]
  constructor
  · rw [TrivSqZeroExt.fst_sum]
    apply le_trans (Polynomial.natDegree_sum_le _ _)
    rw [Finset.fold_max_le]
    exact ⟨Nat.zero_le _, fun x _ => (dualDegLe_mul (hp x.1) (hq x.2)).1⟩
  · rw [TrivSqZeroExt.snd_sum]
    apply le_trans (Polynomial.natDegree_sum_le _ _)
    rw [Finset.fold_max_le]
    exact ⟨Nat.zero_le _, fun x _ => (dualDegLe_mul (hp x.1) (hq x.2)).2⟩

lemma aeval_basePolyPoint_pderiv_natDegree_le_one (i j : Fin 14) :
    (MvPolynomial.aeval basePolyPoint
      (parentJacobian Fin.elim0 ((slotEquivParam 0).symm (Sum.inl i)) (Sum.inl j))).natDegree ≤ 1 := by
  have h1 := (dualEvalHom_fst_snd basePolyPoint (Sum.inl j)
    (parentCoeffMap Fin.elim0 ((slotEquivParam 0).symm (Sum.inl i)))).2
  rw [parentJacobian, ← h1]
  let r : Fin 14 → DualNumber (Polynomial ℚ) :=
    fun q => dualEvalHom basePolyPoint (Sum.inl j) (MvPolynomial.X (Sum.inl q))
  have hC0 : ∀ q : Fin 14, q ≠ 13 → polyDualDegLe 0 (Polynomial.C (r q)) := by
    intro q hq
    apply dualDegLe_zero_const
    have hlt : q.val < 13 := by omega
    constructor
    · simp only [r, dualEvalHom, MvPolynomial.eval₂Hom_X', basePolyPoint, hlt, ↓reduceIte,
        TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl]
      split_ifs <;> simp [DualNumber.fst_eps]
    · simp only [r, dualEvalHom, MvPolynomial.eval₂Hom_X', TrivSqZeroExt.snd_add,
        TrivSqZeroExt.snd_inl, zero_add]
      split_ifs <;> simp [DualNumber.snd_eps]
  have hC1 : polyDualDegLe 1 (Polynomial.C (r 13)) := by
    apply dualDegLe_one_const
    constructor
    · simp only [r, dualEvalHom, MvPolynomial.eval₂Hom_X', basePolyPoint,
        show ¬((13 : Fin 14).val < 13) by decide, ↓reduceIte,
        TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl]
      split_ifs <;> simp [DualNumber.fst_eps]
    · simp only [r, dualEvalHom, MvPolynomial.eval₂Hom_X', TrivSqZeroExt.snd_add,
        TrivSqZeroExt.snd_inl, zero_add]
      split_ifs <;> simp [DualNumber.snd_eps]
  have h00 : ∀ {p q}, polyDualDegLe 0 p → polyDualDegLe 0 q → polyDualDegLe 0 (p * q) :=
    fun hp hq => polyDualDegLe_mul hp hq
  have h01 : ∀ {p q}, polyDualDegLe 0 p → polyDualDegLe 1 q → polyDualDegLe 1 (p * q) :=
    fun hp hq => by simpa using polyDualDegLe_mul hp hq
  have h10 : ∀ {p q}, polyDualDegLe 1 p → polyDualDegLe 0 q → polyDualDegLe 1 (p * q) :=
    fun hp hq => by simpa using polyDualDegLe_mul hp hq
  have hd0 : polyDualDegLe 1 (Polynomial.X + Polynomial.C (r 0) + Polynomial.C (r 11) +
      Polynomial.C (r 13)) :=
    polyDualDegLe_add (polyDualDegLe_mono (polyDualDegLe_add
      (polyDualDegLe_add polyDualDegLe_X (hC0 0 (by decide))) (hC0 11 (by decide)))) hC1
  have hd1 : polyDualDegLe 0 (Polynomial.X + Polynomial.C (r 1)) :=
    polyDualDegLe_add polyDualDegLe_X (hC0 1 (by decide))
  have hd2 : polyDualDegLe 0 (Polynomial.X + Polynomial.C (r 2) + Polynomial.C (r 3) +
      Polynomial.C (r 9) + Polynomial.C (r 10)) :=
    polyDualDegLe_add (polyDualDegLe_add (polyDualDegLe_add (polyDualDegLe_add polyDualDegLe_X
      (hC0 2 (by decide))) (hC0 3 (by decide))) (hC0 9 (by decide))) (hC0 10 (by decide))
  have hd3 : polyDualDegLe 0 (Polynomial.X + Polynomial.C (r 4) + Polynomial.C (r 6)) :=
    polyDualDegLe_add (polyDualDegLe_add polyDualDegLe_X (hC0 4 (by decide))) (hC0 6 (by decide))
  have hd4 : polyDualDegLe 0 (Polynomial.X + Polynomial.C (r 5) + Polynomial.C (r 8)) :=
    polyDualDegLe_add (polyDualDegLe_add polyDualDegLe_X (hC0 5 (by decide))) (hC0 8 (by decide))
  have hd5 : polyDualDegLe 0 (Polynomial.X + Polynomial.C (r 7) + Polynomial.C (r 12)) :=
    polyDualDegLe_add (polyDualDegLe_add polyDualDegLe_X (hC0 7 (by decide))) (hC0 12 (by decide))
  rw [slotEquivParam_zero_symm i]
  split_ifs with hlt6 hlt10
  · simp only [parentCoeffMap, coeffMapAt]
    rw [← Polynomial.coeff_map, denomPoly_base_eq]
    have hmap : (closedBaseD (fun q => MvPolynomial.X (Sum.inl q))).map
        (dualEvalHom basePolyPoint (Sum.inl j)) = closedBaseD r := by
      simp only [closedBaseD, r, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
        Polynomial.map_neg, Polynomial.map_C, Polynomial.map_X]
    rw [hmap]
    have hdegD : polyDualDegLe 1 (closedBaseD r) := by
      unfold closedBaseD; dsimp only
      apply polyDualDegLe_add
      · apply h01 hd5
        apply polyDualDegLe_add
        · apply h01 (h00 hd1 hd2)
          apply polyDualDegLe_sub
          · exact h10 (h10 hd0 hd3) hd4
          · exact polyDualDegLe_mono (h00 (h00 (hC0 8 (by decide)) (hC0 4 (by decide))) (hC0 11 (by decide)))
        · apply h01 (hC0 1 (by decide))
          apply polyDualDegLe_add
          · apply h01 hd3
            apply polyDualDegLe_add
            · apply h01 hd4
              apply polyDualDegLe_sub
              · exact h01 (polyDualDegLe_neg (hC0 10 (by decide))) hd0
              · exact polyDualDegLe_mono (h00 (hC0 0 (by decide)) (hC0 2 (by decide)))
            · apply h01 (hC0 9 (by decide))
              apply polyDualDegLe_sub
              · exact h01 (polyDualDegLe_neg (hC0 5 (by decide))) hd0
              · exact polyDualDegLe_mono (h00 (hC0 0 (by decide)) (hC0 8 (by decide)))
          · apply h01 (hC0 4 (by decide))
            apply polyDualDegLe_add
            · exact polyDualDegLe_mono (h00 (polyDualDegLe_neg (hC0 11 (by decide)))
                (polyDualDegLe_sub (h00 (hC0 2 (by decide)) (hC0 5 (by decide)))
                  (h00 (hC0 8 (by decide)) (hC0 10 (by decide)))))
            · apply h01 (hC0 3 (by decide))
              apply polyDualDegLe_sub
              · exact h01 (polyDualDegLe_neg (hC0 5 (by decide))) hd0
              · exact polyDualDegLe_mono (h00 (hC0 0 (by decide)) (hC0 8 (by decide)))
      · apply h01 (h00 (hC0 7 (by decide)) (hC0 1 (by decide)))
        apply polyDualDegLe_add
        · apply h10 hC1
          apply polyDualDegLe_sub
          · exact h00 (polyDualDegLe_neg (hC0 2 (by decide))) (h00 hd3 hd4)
          · exact h00 (hC0 8 (by decide))
              (polyDualDegLe_add (h00 (hC0 3 (by decide)) (hC0 4 (by decide)))
                (h00 (hC0 9 (by decide)) hd3))
        · apply h01 (hC0 6 (by decide))
          apply polyDualDegLe_sub
          · apply h01 hd4
            apply polyDualDegLe_sub
            · exact h01 (polyDualDegLe_neg (hC0 3 (by decide))) hd0
            · exact polyDualDegLe_mono (h00 (hC0 2 (by decide)) (hC0 11 (by decide)))
          · exact polyDualDegLe_mono (h00 (h00 (hC0 9 (by decide)) (hC0 8 (by decide))) (hC0 11 (by decide)))
    exact (hdegD i.val).2
  · simp only [parentCoeffMap, coeffMapAt]
    rw [← Polynomial.coeff_map, numerPoly_U_base_eq]
    have hmap : (closedBaseNU (fun q => MvPolynomial.X (Sum.inl q))).map
        (dualEvalHom basePolyPoint (Sum.inl j)) = closedBaseNU r := by
      simp only [closedBaseNU, r, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_X]
    rw [hmap]
    have hdegNU : polyDualDegLe 1 (closedBaseNU r) := by
      unfold closedBaseNU; dsimp only
      apply h01 (hC0 1 (by decide))
      apply polyDualDegLe_add
      · apply polyDualDegLe_add
        · exact polyDualDegLe_mono (h00 (h00 (h00 (hC0 0 (by decide)) hd3) hd4) hd5)
        · exact polyDualDegLe_mono (h00 (h00 (h00 (hC0 5 (by decide)) (hC0 4 (by decide)))
            (hC0 11 (by decide))) hd5)
      · apply h10 _ hd4
        apply h01 (hC0 7 (by decide))
        apply polyDualDegLe_add
        · exact h10 hC1 hd3
        · exact polyDualDegLe_mono (h00 (hC0 6 (by decide)) (hC0 11 (by decide)))
    exact (hdegNU (i.val - 6)).2
  · simp only [parentCoeffMap, coeffMapAt]
    rw [← Polynomial.coeff_map, numerPoly_V_base_eq]
    have hmap : (closedBaseNV (fun q => MvPolynomial.X (Sum.inl q))).map
        (dualEvalHom basePolyPoint (Sum.inl j)) = closedBaseNV r := by
      simp only [closedBaseNV, r, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_X]
    rw [hmap]
    have hdegNV : polyDualDegLe 1 (closedBaseNV r) := by
      unfold closedBaseNV; dsimp only
      apply h01 (hC0 1 (by decide))
      apply polyDualDegLe_add
      · exact h10 (h10 (h01 (hC0 5 (by decide)) hd0) hd3) hd5
      · apply h01 (hC0 8 (by decide))
        apply polyDualDegLe_add
        · exact polyDualDegLe_mono (h00 (h00 (hC0 0 (by decide)) hd3) hd5)
        · apply h01 (hC0 7 (by decide))
          apply polyDualDegLe_add
          · exact h10 hC1 hd3
          · exact polyDualDegLe_mono (h00 (hC0 6 (by decide)) (hC0 11 (by decide)))
    exact (hdegNV (i.val - 10)).2

lemma poly_eq_linear_of_natDegree_le_one (p : Polynomial ℚ) (hp : p.natDegree ≤ 1) :
    p = Polynomial.C (p.eval 0) + Polynomial.X * Polynomial.C (p.eval 1 - p.eval 0) := by
  have h0 : p.eval 0 = p.coeff 0 := (Polynomial.coeff_zero_eq_eval_zero p).symm
  have h1 : p.eval 1 = p.coeff 0 + p.coeff 1 := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp)]
    simp [Finset.sum_range_succ]
  ext d
  rcases d with _ | _ | d
  · simp [h0]
  · simp [h0, h1]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    simp

lemma eval_aeval_basePolyPoint (t : ℚ) (f : MvPolynomial (ParentParam 0) ℚ) :
    (MvPolynomial.aeval basePolyPoint f).eval t = MvPolynomial.eval (basePoint t) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f q hf =>
    simp only [map_mul, Polynomial.eval_mul, hf]
    congr 1
    cases q with
    | inr y => exact Fin.elim0 y.1
    | inl j =>
      simp only [MvPolynomial.aeval_X, MvPolynomial.eval_X, basePolyPoint, basePoint]
      split_ifs <;> simp

/-! ### 4. Rank-1 Linear-Coefficient Determinant Lemma -/

lemma det_coeff_one_of_zero_row_col {m : ℕ}
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) (Polynomial ℚ))
    (hrow : ∀ j : Fin (m + 1), (M 0 j).coeff 0 = 0)
    (hcol : ∀ i : Fin (m + 1), (M i (Fin.last m)).coeff 0 = 0) :
    M.det.coeff 1 =
      (-1 : ℚ) ^ m * (M 0 (Fin.last m)).coeff 1 *
        (Matrix.of fun i j : Fin m => (M i.succ j.castSucc).coeff 0).det := by
  have hcoeff_mul_1 : ∀ p q : Polynomial ℚ,
      (p * q).coeff 1 = p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 := by
    intro p q
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
    simp
  have hcoeff0 : ∀ (N : Matrix (Fin m) (Fin m) (Polynomial ℚ)),
      N.det.coeff 0 = (N.map (Polynomial.evalRingHom 0)).det := by
    intro N
    rw [Polynomial.coeff_zero_eq_eval_zero]
    change (Polynomial.evalRingHom 0) N.det = ((Polynomial.evalRingHom 0).mapMatrix N).det
    rw [RingHom.map_det]
  rw [Matrix.det_succ_row_zero M, Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single (Fin.last m)]
  · simp only [Fin.val_last, Fin.succAbove_last]
    have hsign : ((-1 : Polynomial ℚ) ^ m) = Polynomial.C ((-1 : ℚ) ^ m) := by simp
    rw [hsign, mul_assoc, Polynomial.coeff_C_mul, hcoeff_mul_1, hrow (Fin.last m), zero_mul,
      zero_add, ← mul_assoc, hcoeff0]
    congr 2
    ext i j
    simp [Polynomial.coeff_zero_eq_eval_zero]
  · intro j _ hj
    have hsign : ((-1 : Polynomial ℚ) ^ (j : ℕ)) = Polynomial.C ((-1 : ℚ) ^ (j : ℕ)) := by simp
    rw [hsign, mul_assoc, Polynomial.coeff_C_mul, hcoeff_mul_1, hrow j, zero_mul, zero_add]
    have hsub0 : ((M.submatrix Fin.succ j.succAbove).det).coeff 0 = 0 := by
      rw [hcoeff0]
      cases m with
      | zero =>
        exfalso; exact hj (Fin.eq_zero j)
      | succ m' =>
        apply Matrix.det_eq_zero_of_column_eq_zero (Fin.last m')
        intro i
        have hlt : j.val < m' + 1 := lt_of_le_of_ne (Fin.le_last j) (fun h => hj (Fin.ext h))
        have hlast : j.succAbove (Fin.last m') = Fin.last (m' + 1) := by
          rw [Fin.succAbove_of_le_castSucc]
          · rfl
          · exact Fin.le_iff_val_le_val.mpr (by simp; omega)
        simp only [Matrix.map_apply, Matrix.submatrix_apply, Polynomial.coe_evalRingHom,
          ← Polynomial.coeff_zero_eq_eval_zero, hlast]
        exact hcol i.succ
    rw [hsub0, mul_zero, mul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-! ### 5. Exact Integer Matrices, Triangular Factorizations, and Kernels -/

def matOfRows {n : ℕ} (rows : List (List ℤ)) (i j : Fin n) : ℤ :=
  (rows.getD i.val []).getD j.val 0

def j0Rows : List (List ℤ) := [
  [10920, 218400, 32760, 35490, 0, 16016, 62400, 0, 37856, 19656, 0, 35490, 33600, 57720],
  [123368, 198268, 60144, 58436, 71148, 105448, 142628, 66400, 80248, 54936, 37800, 103754, 68472, 131414],
  [27234, 32920, 15597, 15521, 23569, 24304, 29061, 18908, 22184, 15123, 12951, 25407, 18964, 27654],
  [2215, 2345, 1491, 1493, 2179, 2075, 2287, 1765, 2035, 1481, 1371, 2176, 1765, 2221],
  [78, 78, 63, 63, 79, 76, 79, 70, 76, 63, 61, 78, 70, 78],
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [7560, 21420, 0, 0, 3654, 4368, 3510, 3600, 1848, 0, 0, 2940, 1080, 2880],
  [1494, 1779, 0, 0, 216, 186, 264, 222, 66, 0, 0, 172, 54, 432],
  [96, 48, 0, 0, 2, 2, 2, 2, 2, 0, 0, 0, 2, 16],
  [2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [7560, 27972, 0, 0, 3654, 6552, 5382, 3600, 1848, 0, 0, 4032, 2088, 4752],
  [990, 4383, 0, 0, 426, 1362, 426, 318, 66, 0, 0, 396, 318, 540],
  [30, 285, 0, 0, 12, 92, 12, 12, 2, 0, 0, 12, 12, 12],
  [0, 6, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0]
]

def j1Rows : List (List ℤ) := [
  [10920, 247260, 37440, 39390, 4446, 17680, 67470, 0, 43160, 22464, 0, 35490, 38040, 57720],
  [123368, 211055, 64986, 63538, 81606, 113382, 153070, 72200, 88722, 59670, 41580, 103754, 74670, 131414],
  [27234, 34399, 16424, 16364, 24998, 25560, 30490, 19926, 23460, 15954, 13698, 25407, 19988, 27654],
  [2215, 2410, 1541, 1543, 2245, 2138, 2353, 1822, 2098, 1531, 1419, 2176, 1822, 2221],
  [78, 79, 64, 64, 80, 77, 80, 71, 77, 64, 62, 78, 71, 78],
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [7560, 22860, 0, 0, 3894, 4560, 3750, 3960, 2040, 0, 0, 2940, 1080, 2880],
  [1494, 1995, 0, 0, 232, 202, 280, 276, 82, 0, 0, 172, 54, 432],
  [96, 56, 0, 0, 2, 2, 2, 4, 2, 0, 0, 0, 2, 16],
  [2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [7560, 30348, 0, 0, 4050, 7056, 5778, 3960, 2040, 0, 0, 4032, 2232, 4752],
  [990, 4653, 0, 0, 438, 1428, 438, 348, 82, 0, 0, 396, 330, 540],
  [30, 291, 0, 0, 12, 94, 12, 12, 2, 0, 0, 12, 12, 12],
  [0, 6, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0]
]

def l1Rows : List (List ℤ) := [
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-2203, 195, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [752068019, -3179120880, 14099625540, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-26155568131, 203816717520, -1993108405860, 13282831748160, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [189838924, -5939877333, 102753488019, -1402959499422, 13331853131766, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [12565795, -426026679, 7379045739, -99323593551, 884439433683, 2475393085737, 0, 0, 0, 0, 0, 0, 0, 0],
  [-13087908237, 148718732487, -2926381963791, 32641613937933, -125568968118009, -3376040010505695, 312449526662, 0, 0, 0, 0, 0, 0, 0],
  [12352304313795, 99436384590465, -1652401499350173, 10376400757041345, 380068829618880363, -20099839599386257815, -174396230511880, 929401667320152, 0, 0, 0, 0, 0, 0],
  [431049718832373, -6290216194034565, 111495523599655065, -1629524292352936785, 19617010312352849955, -182956716962995403025, 12609041761556903, -253574112723532770, 2922675287873088735, 0, 0, 0, 0, 0],
  [-221554123344, 2838886742952, -50477277451536, 757050948611568, -9815155099924824, 114400311949310400, -5657544063535, 119375913332247, -1643099538713607, 11682337213101087, 0, 0, 0, 0],
  [3219127047576, -25883504474256, 400220940556008, -9871677894067704, 269355197303292672, -7038164415241519560, -402540999104791, 1939956770863059, 4706195385522501, -873146517987579381, 210590554892940, 0, 0, 0],
  [121672945595520, -261173395197000, 3433026410923824, -204729867750545280, 8588101637136446568, -278116625168979216048, -18555550995550225, 166955238877863813, 1025691866421679899, -121942143307522222659, 2064220862219276, 19979071192395744, 0, 0],
  [2253315088080, -15283665404280, 233929711903680, -6244464606466320, 198748821447160920, -6030406039294915200, -416844192688577, 4232765510317461, 8373826308314259, -2227156042137900939, 44375477905828, -317762444577552, 10222523958017592, 0],
  [-1021565885508, 39897106058628, -643648519940868, 10572075926590932, -215395817670057492, 5510540711943289620, 384923538421211, -5278670835196863, 56812757067767259, -444658742516610999, -49123239548614, 3017992000491078, -57113243514350478, 510461622140473926]
]

def u1Rows : List (List ℤ) := [
  [10920, 247260, 37440, 39390, 4446, 17680, 67470, 0, 43160, 22464, 0, 35490, 38040, 57720],
  [0, -503558055, -69808050, -74386260, 6118632, -16839550, -118787760, 14079000, -77780690, -37852542, 8108100, -57952440, -69241470, -101531430],
  [0, 0, 53131326992640, 58355249131530, 96370795128114, 13227907762160, -5988421145070, 51416610974040, 81178508153080, 52141738934376, 60948824456520, 55073572305570, 73047026626680, 15539419415520],
  [0, 0, 0, -199977796976490, -3487387261042386, 101560045081040, -81863422263090, -797791645074840, -1936789702560440, 112148751266136, 21438421650360, -1516924787087970, -1412894885667000, -341579819337120],
  [0, 0, 0, 0, 1650262057158, -16714384446500, 1929806940594, 8976223232496, -25063858494220, -5531184198306, -3687456132204, -11846105761113, 7896915146124, -4169083406670],
  [0, 0, 0, 0, 0, -1249798106648, 145147171104, 578744598822, -1946856055768, -398343082176, -265562054784, -943067551608, 461962379310, -336473804160],
  [0, 0, 0, 0, 0, 0, -2788205001960456, 845289448673046, 51480914247360, 454399115458860, 1255278900905016, -608579033294778, -366529629961146, -1911417709843980],
  [0, 0, 0, 0, 0, 0, 0, -389690038383078498, 1245572889079858560, -40727232762138000, -311490355601141808, 544450360188360912, 519284568421561782, 575552555217259776],
  [0, 0, 0, 0, 0, 0, 0, 0, -4205641396716391320, -9124264470054383208, -13278555525818136060, -9789305746998995100, 21907081943890924230, -16915609259651150100],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 4380283541773152, 6719156074590336, 4267266959887776, -11466986578260372, 3598173852700752],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 59937213577187232, 87216153875690112, 438671839817004876, 653376108643646544],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1104032587465899936, 14594131373871757284, 60381922656703933584],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 235597671757141812, 1117687621932129456],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 22986135559801440]
]

def ldRows : List (List ℤ) := [
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-13617, 61684, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [4527035, -74932830, 669178076, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-11214927, 223446090, -3311664888, 33763718282, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-2277, 39840, -430638, -525008, 190720170, 0, 0, 0, 0, 0, 0, 0, 0],
  [-6328971, 102824820, -1497598074, 16131826116, -6495402690, 6065350, 0, 0, 0, 0, 0, 0, 0],
  [3452023887, -63588097650, 531680688798, 5669213722494, -365731337127618, 1933917766, 24851734460, 0, 0, 0, 0, 0, 0],
  [-142067085099, 2453914400280, -28076543463906, 74604518176552, 7432821524588166, 307819712538, -5111456474040, 51495793259260, 0, 0, 0, 0, 0],
  [-330056679, 5708462808, -64946817162, 191905984424, 15561661855230, 771420831, -13189280697, -116447219455, 11816402290983, 0, 0, 0, 0],
  [4844767629, -101890549488, 265590674622, 39183529717696, -1566754871990490, -139916008611, 1104123083427, -6804774123875, -163386549182493, 64496123590, 0, 0, 0],
  [4493845356, -72343543272, 1088689289688, -15504912118696, 211638141875160, 3001578741, 392313229113, 11380093494770, -758682211389102, -34656584110, 80986761505, 0, 0],
  [-5217696, 83996352, -1264051008, 23007986496, -561081090240, -53715381, 847997217, -1238848842, -305738409042, -155340, -393436435, 6091146072, 0],
  [137487168, -2213318016, 33307956864, -606264317568, 14784581185920, 1221988593, -16956720261, 204130703049, -2581456588893, -161695970, 10846062890, -193693723314, 1493594949210]
]

def udRows : List (List ℤ) := [
  [123368, 198268, 60144, 58436, 71148, 105448, 142628, 66400, 80248, 54936, 37800, 103754, 68472],
  [0, -669178076, 143104500, 161674352, 485007880, 63282520, -149566752, 262152272, 275660840, 184783620, 284146884, 154387170, 237392152],
  [0, 0, 101291154846, 100592230298, 14136643514, 44743794060, -1530764838, 64864478500, 62752988620, 106540737226, 118109983866, 22011070956, 70048256540],
  [0, 0, 0, -4450137300, -80302777660, -57619904104, -12439641244, -1380730660, -116242858984, -14389457964, -10779675256, -59111497620, -12105078364],
  [0, 0, 0, 0, -12130700, -14588024, -2598284, -4004540, -24442904, -2719164, -1812776, -11331720, -6491444],
  [0, 0, 0, 0, 0, -29822081352, -50294938032, 25275106980, -43701389592, -801702972, 16788170952, -33340101060, 2634986988],
  [0, 0, 0, 0, 0, 0, -44139251365080, 8899863913752, 18692856608160, 6845810994624, 15981974550024, -14056782011230, 3442959779616],
  [0, 0, 0, 0, 0, 0, 0, 141796827491796, -661477144253520, -142504611898068, -98734374373208, -210190373221080, 67872045625308],
  [0, 0, 0, 0, 0, 0, 0, 0, -1547906966160, -337408015140, -320000063800, -4310651064, -92384858664],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 20408663899260, 51112965652840, 20021059052904, 73910012571864],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -8622355661920, -31897154536884, -15811836589584],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -19695757572, -12973168656],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 174729659328]
]

def vRightList : List ℤ :=
  [50202, -100404, -169983, 3502320, -1119517, 301212, -1091363,
   555328, 13284, -5054676, 1510461, 2214828, -890656, 278964]

def wLeftList : List ℤ :=
  [156588, -11881116, 191366604, -3088284732, 62289983340, -1594933319772, -122540929,
   1657286709, -17419460409, 123145138701, 14377770, -942811506, 17677174554, -153054049122]

def vRight (i : Fin 14) : ℤ := vRightList.getD i.val 0
def wLeft (i : Fin 14) : ℤ := wLeftList.getD i.val 0

def j0Mat : Matrix (Fin 14) (Fin 14) ℤ := matOfRows j0Rows
def j1Mat : Matrix (Fin 14) (Fin 14) ℤ := matOfRows j1Rows
def l1Mat : Matrix (Fin 14) (Fin 14) ℤ := matOfRows l1Rows
def u1Mat : Matrix (Fin 14) (Fin 14) ℤ := matOfRows u1Rows
def ldMat : Matrix (Fin 13) (Fin 13) ℤ := matOfRows ldRows
def udMat : Matrix (Fin 13) (Fin 13) ℤ := matOfRows udRows

/-- Helper converting a `Bool` `List.all` check over `List.finRange n` into a universal lemma. -/
lemma forall_fin2_of_all {n : ℕ} (P : Fin n → Fin n → Bool)
    (h : (List.finRange n).all (fun i => (List.finRange n).all (fun j => P i j)) = true) :
    ∀ i j : Fin n, P i j = true := by
  intro i j
  rw [List.all_eq_true] at h
  have hi := h i (List.mem_finRange i)
  rw [List.all_eq_true] at hi
  exact hi j (List.mem_finRange j)

lemma baseJComp_zero_eq (i j : Fin 14) : baseJComp 0 i j = j0Mat i j := by
  have h := forall_fin2_of_all (fun i j : Fin 14 => decide (baseJComp 0 i j = j0Mat i j)) (by decide) i j
  exact of_decide_eq_true h

lemma baseJComp_one_eq (i j : Fin 14) : baseJComp 1 i j = j1Mat i j := by
  have h := forall_fin2_of_all (fun i j : Fin 14 => decide (baseJComp 1 i j = j1Mat i j)) (by decide) i j
  exact of_decide_eq_true h

lemma l1_trans_upperTri : l1Mat.transpose.IsUpperTriangular := by
  intro i j hij
  have h := forall_fin2_of_all (fun a b : Fin 14 => decide (a < b → l1Mat a b = 0)) (by decide) j i
  exact of_decide_eq_true h hij

lemma u1_upperTri : u1Mat.IsUpperTriangular := by
  intro i j hij
  have h := forall_fin2_of_all (fun a b : Fin 14 => decide (b < a → u1Mat a b = 0)) (by decide) i j
  exact of_decide_eq_true h hij

lemma l1_mul_j1_eq_u1 (i j : Fin 14) :
    (∑ k : Fin 14, l1Mat i k * j1Mat k j) = u1Mat i j := by
  have h := forall_fin2_of_all
    (fun a b : Fin 14 => decide (((List.finRange 14).map (fun k => l1Mat a k * j1Mat k b)).sum = u1Mat a b))
    (by decide) i j
  have heq := of_decide_eq_true h
  simpa [Fin.sum_univ_def] using heq

lemma ld_trans_upperTri : ldMat.transpose.IsUpperTriangular := by
  intro i j hij
  have h := forall_fin2_of_all (fun a b : Fin 13 => decide (a < b → ldMat a b = 0)) (by decide) j i
  exact of_decide_eq_true h hij

lemma ud_upperTri : udMat.IsUpperTriangular := by
  intro i j hij
  have h := forall_fin2_of_all (fun a b : Fin 13 => decide (b < a → udMat a b = 0)) (by decide) i j
  exact of_decide_eq_true h hij

lemma ld_mul_jd_eq_ud (i j : Fin 13) :
    (∑ k : Fin 13, ldMat i k * j0Mat k.succ j.castSucc) = udMat i j := by
  have h := forall_fin2_of_all
    (fun a b : Fin 13 => decide (((List.finRange 13).map (fun k => ldMat a k * j0Mat k.succ b.castSucc)).sum = udMat a b))
    (by decide) i j
  have heq := of_decide_eq_true h
  simpa [Fin.sum_univ_def] using heq

lemma j0_mul_vRight : ∀ i : Fin 14, (∑ j : Fin 14, j0Mat i j * vRight j) = 0 := by decide
lemma wLeft_mul_j0 : ∀ j : Fin 14, (∑ i : Fin 14, wLeft i * j0Mat i j) = 0 := by decide

lemma bilin_cert_eq :
    (∑ i : Fin 14, ∑ j : Fin 14, wLeft i * (j1Mat i j - j0Mat i j) * vRight j) =
      -672639838281216 := by decide

lemma det_j1Mat : j1Mat.det = 3294539184163110864814080 := by
  have hmul : l1Mat * j1Mat = u1Mat := by
    ext i j; exact l1_mul_j1_eq_u1 i j
  have hdet : l1Mat.det * j1Mat.det = u1Mat.det := by
    rw [← Matrix.det_mul, hmul]
  rw [← Matrix.det_transpose l1Mat, Matrix.det_of_isUpperTriangular l1_trans_upperTri,
    Matrix.det_of_isUpperTriangular u1_upperTri] at hdet
  have hL : (∏ i : Fin 14, l1Mat.transpose i i) =
      1 * 195 * 14099625540 * 13282831748160 * 13331853131766 * 2475393085737 *
        312449526662 * 929401667320152 * 2922675287873088735 * 11682337213101087 *
        210590554892940 * 19979071192395744 * 10222523958017592 * 510461622140473926 := by
    decide
  have hU : (∏ i : Fin 14, u1Mat i i) =
      (1 * 195 * 14099625540 * 13282831748160 * 13331853131766 * 2475393085737 *
        312449526662 * 929401667320152 * 2922675287873088735 * 11682337213101087 *
        210590554892940 * 19979071192395744 * 10222523958017592 * 510461622140473926) *
      3294539184163110864814080 := by
    decide
  rw [hL, hU] at hdet
  exact mul_left_cancel₀ (by decide) hdet

lemma det_jdMat :
    (Matrix.of fun i j : Fin 13 => j0Mat i.succ j.castSucc).det = 68174022364970876928 := by
  let jdMat : Matrix (Fin 13) (Fin 13) ℤ := Matrix.of fun i j => j0Mat i.succ j.castSucc
  have hmul : ldMat * jdMat = udMat := by
    ext i j; exact ld_mul_jd_eq_ud i j
  have hdet : ldMat.det * jdMat.det = udMat.det := by
    rw [← Matrix.det_mul, hmul]
  rw [← Matrix.det_transpose ldMat, Matrix.det_of_isUpperTriangular ld_trans_upperTri,
    Matrix.det_of_isUpperTriangular ud_upperTri] at hdet
  have hL : (∏ i : Fin 13, ldMat.transpose i i) =
      1 * 61684 * 669178076 * 33763718282 * 190720170 * 6065350 * 24851734460 *
        51495793259260 * 11816402290983 * 64496123590 * 80986761505 * 6091146072 *
        1493594949210 := by
    decide
  have hU : (∏ i : Fin 13, udMat i i) =
      (1 * 61684 * 669178076 * 33763718282 * 190720170 * 6065350 * 24851734460 *
        51495793259260 * 11816402290983 * 64496123590 * 80986761505 * 6091146072 *
        1493594949210) * 68174022364970876928 := by
    decide
  rw [hL, hU] at hdet
  exact mul_left_cancel₀ (by decide) hdet

lemma det_j0Mat : j0Mat.det = 0 := by
  have hQ : (j0Mat.map (Int.castRingHom ℚ)).det = 0 := by
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨fun j => (vRight j : ℚ), ?_, ?_⟩
    · intro h0
      have h13 := congrFun h0 13
      have hv13 : vRight 13 = 278964 := by decide
      rw [hv13] at h13
      norm_num at h13
    · ext i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom, Pi.zero_apply]
      have h := j0_mul_vRight i
      exact_mod_cast h
  have hmap : ((Int.castRingHom ℚ) j0Mat.det) = 0 := by
    rw [RingHom.map_det]
    exact hQ
  exact Int.cast_injective (α := ℚ) (by simpa using hmap)

/-- Bridge between deleted Jacobian at `k = 0` and `parentJacobian` at `basePoint 0`. -/
lemma eval_deletedJacobian_base (i : Fin 13) (j : Fin 13) :
    MvPolynomial.eval baseDeletedPoint
      (deletedJacobian Fin.elim0 ((slotEquivParam 0).symm (Sum.inl i.succ)) (Sum.inl j)) =
    (j0Mat i.succ j.castSucc : ℚ) := by
  rw [← baseJComp_zero_eq i.succ j.castSucc, ← eval_parentJacobian_basePoint 0 i.succ j.castSucc]
  have h1 := (dualEvalHom_fst_snd baseDeletedPoint (Sum.inl j)
    (deletedCoeffMap Fin.elim0 ((slotEquivParam 0).symm (Sum.inl i.succ)))).2
  have h2 := (dualEvalHom_fst_snd (basePoint (0 : ℚ)) (Sum.inl j.castSucc)
    (parentCoeffMap Fin.elim0 ((slotEquivParam 0).symm (Sum.inl i.succ)))).2
  have hae1 : MvPolynomial.eval baseDeletedPoint
      (deletedJacobian Fin.elim0 ((slotEquivParam 0).symm (Sum.inl i.succ)) (Sum.inl j)) =
      MvPolynomial.aeval baseDeletedPoint
        (MvPolynomial.pderiv (Sum.inl j)
          (deletedCoeffMap Fin.elim0 ((slotEquivParam 0).symm (Sum.inl i.succ)))) := by
    simp [deletedJacobian, MvPolynomial.aeval_def, MvPolynomial.eval_eq']
  have hae2 : MvPolynomial.eval (basePoint ((0 : ℤ) : ℚ))
      (parentJacobian Fin.elim0 ((slotEquivParam 0).symm (Sum.inl i.succ)) (Sum.inl j.castSucc)) =
      MvPolynomial.aeval (basePoint (0 : ℚ))
        (MvPolynomial.pderiv (Sum.inl j.castSucc)
          (parentCoeffMap Fin.elim0 ((slotEquivParam 0).symm (Sum.inl i.succ)))) := by
    simp [parentJacobian, MvPolynomial.aeval_def, MvPolynomial.eval_eq']
  rw [hae1, hae2, ← h1, ← h2]
  congr 1
  have hmat :
      (deletedMatrix Fin.elim0 MvPolynomial.X).map (dualEvalHom baseDeletedPoint (Sum.inl j)) =
      (parentMatrix Fin.elim0 MvPolynomial.X).map (dualEvalHom (basePoint (0 : ℚ)) (Sum.inl j.castSucc)) := by
    have hrates :
        (fun p : ParentParam 0 => dualEvalHom baseDeletedPoint (Sum.inl j)
          (extendDeletedRates MvPolynomial.X p)) =
        (fun p : ParentParam 0 => dualEvalHom (basePoint (0 : ℚ)) (Sum.inl j.castSucc)
          (MvPolynomial.X p)) := by
      funext p
      cases p with
      | inr y => exact Fin.elim0 y.1
      | inl q =>
        by_cases hq : q.val < 13
        · have hne : (⟨q.val, hq⟩ : Fin 13) = j ↔ q = j.castSucc := by
            simp [Fin.ext_iff]
          simp [extendDeletedRates, hq, dualEvalHom, baseDeletedPoint, basePoint, hne]
        · have hq13 : q = 13 := by ext; omega
          have h13ne : (13 : Fin 14) ≠ j.castSucc := by
            intro h; have := congrArg Fin.val h; simp at this; omega
          subst hq13
          simp [extendDeletedRates, h13ne, dualEvalHom, basePoint]
    have hmap_del : ∀ {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (r : ParentParam 0 → R),
        (parentMatrix Fin.elim0 r).map f = parentMatrix Fin.elim0 (f ∘ r) := by
      intro R S _ _ f r
      ext a b
      simp only [Matrix.map_apply, parentMatrix, compartmentMatrix]
      have hedge : ∀ u v : Fin 6, f (parentEdgeRate Fin.elim0 r u v) =
          parentEdgeRate Fin.elim0 (f ∘ r) u v := by
        intro u v
        rw [parentEdgeRate_base_table, parentEdgeRate_base_table]
        fin_cases u <;> fin_cases v <;> simp
      have hleak : ∀ v : Fin 6, f (parentLeakRate r v) = parentLeakRate (f ∘ r) v := by
        intro v; unfold parentLeakRate; split_ifs <;> simp
      split_ifs
      · rw [map_sub, map_neg, map_sum, hleak]; congr 1
        apply Finset.sum_congr rfl; intro l _; exact hedge b l
      · exact hedge b a
    rw [deletedMatrix,
      hmap_del (dualEvalHom baseDeletedPoint (Sum.inl j)) (extendDeletedRates MvPolynomial.X),
      hmap_del (dualEvalHom (basePoint (0 : ℚ)) (Sum.inl j.castSucc)) MvPolynomial.X]
    exact congrArg (parentMatrix Fin.elim0) hrates
  have hcoeff_comm : ∀ (f : MvPolynomial (DeletedParam 0) ℚ →+* DualNumber ℚ)
      (g : MvPolynomial (ParentParam 0) ℚ →+* DualNumber ℚ)
      (A : Matrix (Fin 6) (Fin 6) (MvPolynomial (DeletedParam 0) ℚ))
      (B : Matrix (Fin 6) (Fin 6) (MvPolynomial (ParentParam 0) ℚ)),
      A.map f = B.map g → ∀ s : CoeffSlot 0, f (coeffMapAt A s) = g (coeffMapAt B s) := by
    intro f g A B hAB s
    have hchar : (charPolyMatrix A).map (Polynomial.mapRingHom f) =
        (charPolyMatrix B).map (Polynomial.mapRingHom g) := by
      apply Matrix.ext; intro a b
      have hab : f (A a b) = g (B a b) := congrFun (congrFun hAB a) b
      simp only [charPolyMatrix, Matrix.map_apply, Matrix.sub_apply, Matrix.diagonal_apply,
        Polynomial.coe_mapRingHom, Polynomial.map_sub, Polynomial.map_C, hab]
      split_ifs <;> simp
    cases s with
    | inl d =>
      simp only [coeffMapAt, denomPoly, ← Polynomial.coeff_map]
      have hd := congrArg Matrix.det hchar
      change ((Polynomial.mapRingHom f).mapMatrix _).det = ((Polynomial.mapRingHom g).mapMatrix _).det at hd
      rw [← RingHom.map_det, ← RingHom.map_det] at hd
      exact congrArg (fun p => p.coeff d.val) hd
    | inr s' =>
      cases s' with
      | inl d =>
        simp only [coeffMapAt, numerPoly, ← Polynomial.coeff_map]
        have ha := congrArg (fun M => M.adjugate (liftBase 0 2) (liftBase 0 0)) hchar
        change ((Polynomial.mapRingHom f).mapMatrix _).adjugate _ _ =
          ((Polynomial.mapRingHom g).mapMatrix _).adjugate _ _ at ha
        rw [← RingHom.map_adjugate, ← RingHom.map_adjugate] at ha
        exact congrArg (fun p => p.coeff d.val) ha
      | inr d =>
        simp only [coeffMapAt, numerPoly, ← Polynomial.coeff_map]
        have ha := congrArg (fun M => M.adjugate (liftBase 0 2) (liftBase 0 4)) hchar
        change ((Polynomial.mapRingHom f).mapMatrix _).adjugate _ _ =
          ((Polynomial.mapRingHom g).mapMatrix _).adjugate _ _ at ha
        rw [← RingHom.map_adjugate, ← RingHom.map_adjugate] at ha
        exact congrArg (fun p => p.coeff d.val) ha
  exact hcoeff_comm _ _ _ _ hmat _

/-! ### 6. Main Theorem `C3`: `base_n6_exact_certificates` -/

lemma map_parentJacobianDet_base {R : Type*} [CommRing R]
    (φ : MvPolynomial (ParentParam 0) ℚ →+* R) :
    φ (parentJacobianDet Fin.elim0) =
      (Matrix.of fun i j : Fin 14 =>
        φ (parentJacobian Fin.elim0 ((slotEquivParam 0).symm (Sum.inl i)) (Sum.inl j))).det := by
  let e14 : ParentParam 0 ≃ Fin 14 :=
    { toFun := fun p => match p with | Sum.inl j => j | Sum.inr y => Fin.elim0 y.1
      invFun := Sum.inl
      left_inv := fun p => match p with | Sum.inl _ => rfl | Sum.inr y => Fin.elim0 y.1
      right_inv := fun _ => rfl }
  rw [parentJacobianDet, RingHom.map_det, ← Matrix.det_reindex_self e14]
  congr 1

-- Transport evaluations through determinants with the entries still
-- variable. Specialize only the resulting scalar equalities.

lemma base_det_cast {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (B : Matrix (Fin n) (Fin n) ℤ)
    (h : ∀ i j, A i j = (B i j : ℚ)) :
    A.det = (B.det : ℚ) := by
  have hm : A = (Int.castRingHom ℚ).mapMatrix B := by
    ext i j
    simpa only [RingHom.mapMatrix_apply, Matrix.map_apply, Int.coe_castRingHom] using h i j
  rw [hm, ← RingHom.map_det, Int.coe_castRingHom]

lemma base_eval_integer (t : ℤ) (B : Matrix (Fin 14) (Fin 14) ℤ)
    (hb : ∀ i j, baseJComp t i j = B i j) :
    MvPolynomial.eval (basePoint (t : ℚ)) (parentJacobianDet Fin.elim0) = (B.det : ℚ) := by
  refine (map_parentJacobianDet_base (MvPolynomial.eval (basePoint (t : ℚ)))).trans
    (base_det_cast _ B ?_)
  intro i j
  exact (eval_parentJacobian_basePoint t i j).trans (congrArg (fun z : ℤ => (z : ℚ)) (hb i j))

lemma base_interpolate (p : MvPolynomial (ParentParam 0) ℚ) (a b : ℤ)
    (h : (MvPolynomial.aeval basePolyPoint p).natDegree ≤ 1)
    (h₀ : MvPolynomial.eval (basePoint ((0 : ℤ) : ℚ)) p = (a : ℚ))
    (h₁ : MvPolynomial.eval (basePoint ((1 : ℤ) : ℚ)) p = (b : ℚ)) :
    MvPolynomial.aeval basePolyPoint p =
      Polynomial.C (a : ℚ) + Polynomial.X * Polynomial.C ((b - a : ℤ) : ℚ) := by
  rw [poly_eq_linear_of_natDegree_le_one _ h,
    eval_aeval_basePolyPoint 0, eval_aeval_basePolyPoint 1]
  simp only [Int.cast_zero] at h₀
  simp only [Int.cast_one] at h₁
  rw [h₀, h₁, Int.cast_sub]

lemma base_map_poly (φ : MvPolynomial (ParentParam 0) ℚ →ₐ[ℚ] Polynomial ℚ) :
    φ (parentJacobianDet Fin.elim0) =
      (Matrix.of fun i j : Fin 14 =>
        φ (parentJacobian Fin.elim0 ((slotEquivParam 0).symm (Sum.inl i)) (Sum.inl j))).det := by
  exact map_parentJacobianDet_base φ.toRingHom

lemma base_deleted_eval (A : Matrix (Fin 13) (Fin 13) (MvPolynomial (DeletedParam 0) ℚ))
    (h : ∀ i j, MvPolynomial.eval baseDeletedPoint (A i j) = (j0Mat i.succ j.castSucc : ℚ)) :
    MvPolynomial.eval baseDeletedPoint A.det = 68174022364970876928 := by
  refine (RingHom.map_det (MvPolynomial.eval baseDeletedPoint) A).trans
    ((base_det_cast _ (Matrix.of fun i j : Fin 13 => j0Mat i.succ j.castSucc) h).trans ?_)
  rw [det_jdMat]
  norm_num
-- Work with variable matrices so conversion never needs to expand the
-- determinant of the closed integer tables during kernel replay.

-- Keep the ambient index type fixed when specializing the determinant.
-- Only individual indices need transport to express the complementary minor.
lemma base_slope_identity {n m : ℕ} (hn : n = m + 1) (j0Mat j1Mat : Matrix (Fin n) (Fin n) ℤ)
    (wLeft vRight : Fin n → ℤ)
    (u v : ℤ) (hodd : Odd m)
    (hw0 : (wLeft (Fin.cast hn.symm (0 : Fin (m + 1))) : ℚ) ≠ 0) (hvLast : (vRight (Fin.cast hn.symm (Fin.last m)) : ℚ) ≠ 0)
    (wLeft_mul_j0 : ∀ j, (∑ i, wLeft i * j0Mat i j) = 0)
    (j0_mul_vRight : ∀ i, (∑ j, j0Mat i j * vRight j) = 0)
    (bilin_cert_eq : (∑ i, ∑ j, wLeft i * (j1Mat i j - j0Mat i j) * vRight j) =
      u)
    (det_jdMat : (Matrix.of fun i j : Fin m => j0Mat (Fin.cast hn.symm i.succ) (Fin.cast hn.symm j.castSucc)).det =
      v) :
    (Matrix.of fun i j : Fin n =>
      Polynomial.C (j0Mat i j : ℚ) +
        Polynomial.X * Polynomial.C ((j1Mat i j - j0Mat i j : ℤ) : ℚ)).det.coeff 1 =
      (-1 : ℚ) * ((u : ℚ) / ((wLeft (Fin.cast hn.symm (0 : Fin (m + 1))) : ℚ) * (vRight (Fin.cast hn.symm (Fin.last m)) : ℚ))) * (v : ℚ) := by
  subst n
  simp only [Fin.cast_refl, id_eq] at *
  let Jt : Matrix (Fin (m + 1)) (Fin (m + 1)) (Polynomial ℚ) :=
    Matrix.of fun i j =>
      Polynomial.C (j0Mat i j : ℚ) + Polynomial.X * Polynomial.C ((j1Mat i j - j0Mat i j : ℤ) : ℚ)
  change Jt.det.coeff 1 = _
  let Lk : Matrix (Fin (m + 1)) (Fin (m + 1)) (Polynomial ℚ) :=
    Matrix.of fun i j =>
      if i = 0 then Polynomial.C ((wLeft j : ℚ) / (wLeft 0 : ℚ))
      else if i = j then 1 else 0
  let Rk : Matrix (Fin (m + 1)) (Fin (m + 1)) (Polynomial ℚ) :=
    Matrix.of fun i j =>
      if j = Fin.last m then Polynomial.C ((vRight i : ℚ) / (vRight (Fin.last m) : ℚ))
      else if i = j then 1 else 0
  have hLk_tri : Lk.IsUpperTriangular := by
    intro i j hij
    have hi0 : i ≠ 0 := by intro h; subst h; exact (Fin.not_lt_zero j) hij
    have hij' : i ≠ j := ne_of_gt hij
    simp [Lk, hi0, hij']
  have hRk_tri : Rk.IsUpperTriangular := by
    intro i j hij
    have hjLast : j ≠ Fin.last m := by
      intro h; subst h; exact not_lt_of_ge (Fin.le_last i) hij
    have hij' : i ≠ j := ne_of_gt hij
    simp [Rk, hjLast, hij']
  have hLk_det : Lk.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hLk_tri]
    apply Finset.prod_eq_one
    intro i _
    by_cases hi : i = 0
    · subst hi
      simp [Lk, hw0]
    · simp [Lk, hi]
  have hRk_det : Rk.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hRk_tri]
    apply Finset.prod_eq_one
    intro i _
    by_cases hi : i = Fin.last m
    · subst hi
      simp [Rk, hvLast]
    · simp [Rk, hi]
  let N : Matrix (Fin (m + 1)) (Fin (m + 1)) (Polynomial ℚ) := Lk * Jt * Rk
  have hN_det : Jt.det = N.det := by
    simp [N, Matrix.det_mul, hLk_det, hRk_det]
  rw [hN_det]
  have hN_row0 : ∀ j : Fin (m + 1), (N 0 j).coeff 0 = 0 := by
    intro j
    simp only [N, Matrix.mul_apply, Polynomial.finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro k _
    have hLkJt : ((Lk * Jt) 0 k).coeff 0 = 0 := by
      simp only [Matrix.mul_apply, Lk, Jt, Matrix.of_apply, ↓reduceIte,
        Polynomial.finsetSum_coeff]
      have hsum : (∑ x : Fin (m + 1), (Polynomial.C ((wLeft x : ℚ) / (wLeft 0 : ℚ)) *
          (Polynomial.C (j0Mat x k : ℚ) +
            Polynomial.X * Polynomial.C ((j1Mat x k - j0Mat x k : ℤ) : ℚ))).coeff 0) =
          (∑ x : Fin (m + 1), (wLeft x : ℚ) * (j0Mat x k : ℚ)) / (wLeft 0 : ℚ) := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro x _
        simp only [mul_add, Polynomial.coeff_add, Polynomial.coeff_C_mul,
          Polynomial.coeff_C_zero, Polynomial.coeff_X_mul_zero, mul_zero, add_zero]
        ring
      rw [hsum]
      have hw : (∑ x : Fin (m + 1), (wLeft x : ℚ) * (j0Mat x k : ℚ)) = 0 := by
        exact_mod_cast wLeft_mul_j0 k
      rw [hw, zero_div]
    change ((Lk * Jt) 0 k * Rk k j).coeff 0 = 0
    rw [Polynomial.mul_coeff_zero, hLkJt, zero_mul]
  have hN_colLast : ∀ i : Fin (m + 1), (N i (Fin.last m)).coeff 0 = 0 := by
    intro i
    have hassoc : N = Lk * (Jt * Rk) := Matrix.mul_assoc Lk Jt Rk
    rw [hassoc]
    simp only [Matrix.mul_apply, Polynomial.finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro k _
    have hJtRk : ((Jt * Rk) k (Fin.last m)).coeff 0 = 0 := by
      simp only [Matrix.mul_apply, Rk, Jt, Matrix.of_apply, ↓reduceIte,
        Polynomial.finsetSum_coeff]
      have hsum : (∑ x : Fin (m + 1), ((Polynomial.C (j0Mat k x : ℚ) +
          Polynomial.X * Polynomial.C ((j1Mat k x - j0Mat k x : ℤ) : ℚ)) *
          Polynomial.C ((vRight x : ℚ) / (vRight (Fin.last m) : ℚ))).coeff 0) =
          (∑ x : Fin (m + 1), (j0Mat k x : ℚ) * (vRight x : ℚ)) / (vRight (Fin.last m) : ℚ) := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro x _
        simp only [add_mul, Polynomial.coeff_add, Polynomial.coeff_mul_C,
          Polynomial.coeff_C_zero, Polynomial.coeff_X_zero, zero_mul, add_zero]
        ring
      rw [hsum]
      have hv : (∑ x : Fin (m + 1), (j0Mat k x : ℚ) * (vRight x : ℚ)) = 0 := by
        exact_mod_cast j0_mul_vRight k
      rw [hv, zero_div]
    change (Lk i k * (Jt * Rk) k (Fin.last m)).coeff 0 = 0
    rw [Polynomial.mul_coeff_zero, hJtRk, mul_zero]
  rw [det_coeff_one_of_zero_row_col N hN_row0 hN_colLast]
  have hN_sub :
      (Matrix.of fun i j : Fin m => (N i.succ j.castSucc).coeff 0) =
        (Int.castRingHom ℚ).mapMatrix (Matrix.of fun i j : Fin m => j0Mat i.succ j.castSucc) := by
    ext i j
    have hi0 : i.succ ≠ 0 := Fin.succ_ne_zero i
    have hjLast : j.castSucc ≠ Fin.last m := by
      exact Fin.castSucc_ne_last j
    have hLk_i : ∀ k : Fin (m + 1), Lk i.succ k = if i.succ = k then 1 else 0 := by
      intro k; simp [Lk, hi0]
    have hRk_j : ∀ k : Fin (m + 1), Rk k j.castSucc = if k = j.castSucc then 1 else 0 := by
      intro k; simp [Rk, hjLast]
    have hNij : N i.succ j.castSucc = Jt i.succ j.castSucc := by
      simp only [N, Matrix.mul_apply, hLk_i, hRk_j, ite_mul, one_mul, zero_mul,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]
    simp [hNij, Jt]
  have hN_corner :
      (N 0 (Fin.last m)).coeff 1 =
        (u : ℚ) / ((wLeft 0 : ℚ) * (vRight (Fin.last m) : ℚ)) := by
    have hcorner : N 0 (Fin.last m) =
        ∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
          Polynomial.C ((wLeft a : ℚ) / (wLeft 0 : ℚ)) * Jt a b *
            Polynomial.C ((vRight b : ℚ) / (vRight (Fin.last m) : ℚ)) := by
      simp only [N, Matrix.mul_apply, Lk, Rk, Matrix.of_apply, ↓reduceIte, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hcorner, Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.finsetSum_coeff]
    have hterm : ∀ a b : Fin (m + 1),
        (Polynomial.C ((wLeft a : ℚ) / (wLeft 0 : ℚ)) * Jt a b *
          Polynomial.C ((vRight b : ℚ) / (vRight (Fin.last m) : ℚ))).coeff 1 =
        ((wLeft a : ℚ) * ((j1Mat a b - j0Mat a b : ℤ) : ℚ) * (vRight b : ℚ)) /
          ((wLeft 0 : ℚ) * (vRight (Fin.last m) : ℚ)) := by
      intro a b
      simp only [Jt, Matrix.of_apply, Polynomial.coeff_mul_C, mul_add, Polynomial.coeff_add,
        Polynomial.coeff_C_mul, Polynomial.coeff_C_succ, Polynomial.coeff_X_one]
      ring
    simp_rw [hterm, ← Finset.sum_div]
    have hb : (∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
        (wLeft a : ℚ) * ((j1Mat a b - j0Mat a b : ℤ) : ℚ) * (vRight b : ℚ)) =
        (u : ℚ) := by
      exact_mod_cast bilin_cert_eq
    rw [hb]
  rw [hN_sub, ← RingHom.map_det, det_jdMat, hN_corner, Int.coe_castRingHom, hodd.neg_one_pow]

lemma base_parent_at_one :
    MvPolynomial.eval (basePoint 1) (parentJacobianDet Fin.elim0) =
      3294539184163110864814080 := by
  have h := base_eval_integer 1 j1Mat baseJComp_one_eq
  rw [Int.cast_one, det_j1Mat] at h
  exact h.trans (by norm_num)

lemma base_parent_at_zero :
    MvPolynomial.eval (basePoint 0) (parentJacobianDet Fin.elim0) = 0 := by
  have h := base_eval_integer 0 j0Mat baseJComp_zero_eq
  rw [Int.cast_zero, det_j0Mat, Int.cast_zero] at h
  exact h

lemma base_affine_slope :
    (Matrix.of fun i j : Fin 14 =>
      Polynomial.C (j0Mat i j : ℚ) +
        Polynomial.X * Polynomial.C ((j1Mat i j - j0Mat i j : ℤ) : ℚ)).det.coeff 1 =
      1049771711452209337073664 := by
  have hw : wLeft (Fin.cast (show 13 + 1 = 14 from rfl) 0) = 156588 := by decide
  have hv : vRight (Fin.cast (show 13 + 1 = 14 from rfl) (Fin.last 13)) = 278964 := by decide
  have h := base_slope_identity (n := 14) (m := 13) rfl j0Mat j1Mat wLeft vRight
    (-672639838281216) 68174022364970876928 ⟨6, rfl⟩
    (by rw [hw]; norm_num) (by rw [hv]; norm_num)
    wLeft_mul_j0 j0_mul_vRight bilin_cert_eq (by
      refine Eq.trans (congrArg Matrix.det ?_) det_jdMat
      apply Matrix.ext
      intro i j
      rfl)
  refine h.trans ?_
  rw [hw, hv, ← mul_div_assoc,
    div_mul_eq_mul_div, div_eq_iff (by norm_num)]
  exact_mod_cast (show (-1 : ℤ) * (-672639838281216) * 68174022364970876928 =
    1049771711452209337073664 * (156588 * 278964) by decide)

lemma base_parent_slope :
    (MvPolynomial.aeval basePolyPoint (parentJacobianDet Fin.elim0)).coeff 1 =
      1049771711452209337073664 := by
  -- Transport the coefficient with the two matrices still abstract.
  have transfer {n : ℕ} (p : Polynomial ℚ) (A B : Fin n → Fin n → Polynomial ℚ)
      (hp : p = (Matrix.of A).det)
      (hb : (Matrix.of B).det.coeff 1 = 1049771711452209337073664)
      (he : ∀ i j, A i j = B i j) : p.coeff 1 = 1049771711452209337073664 := by
    have hab : A = B := funext fun i => funext (he i)
    rw [hp, hab, hb]
  refine transfer _ _ _ (base_map_poly (MvPolynomial.aeval basePolyPoint))
    base_affine_slope ?_
  intro i j
  exact base_interpolate _ (j0Mat i j) (j1Mat i j) (aeval_basePolyPoint_pderiv_natDegree_le_one i j)
    ((eval_parentJacobian_basePoint 0 i j).trans (congrArg (fun z : ℤ => (z : ℚ)) (baseJComp_zero_eq i j)))
    ((eval_parentJacobian_basePoint 1 i j).trans (congrArg (fun z : ℤ => (z : ℚ)) (baseJComp_one_eq i j)))

lemma base_minor_at_zero :
    MvPolynomial.eval baseDeletedPoint baseDeletedMinorDet =
      68174022364970876928 := by
  exact base_deleted_eval ((deletedJacobian Fin.elim0).submatrix
    (fun i : Fin 13 => (slotEquivParam 0).symm (Sum.inl i.succ))
    (fun j : Fin 13 => Sum.inl j)) eval_deletedJacobian_base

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
  exact ⟨base_parent_at_one, base_parent_at_zero, base_parent_slope, base_minor_at_zero⟩

end DividingEdgeCounterexample
