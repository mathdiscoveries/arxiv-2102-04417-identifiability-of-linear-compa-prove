module

public import DividingEdgeCounterexample.BaseCert
public import DividingEdgeCounterexample.CommutatorDiv
public import DividingEdgeCounterexample.RealGeneric
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Polynomial.Eval.SMul
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section

/-!
# Inductive Rank, Exact `t`-Multiplicity `1`, and Generic Local Injectivity (`C4`)

Proves `counterexample_family_all_n_ge_6` for every `n = 6 + k ≥ 6` and every valid attachment
sequence `atts : Fin k → Attachment`:

1. A single concrete `6 × 6` integer matrix `baseDeletedM1 = -I_6 - A_base(1..13)` (`det = -604752`)
   whose exact integer adjugate `baseDeletedM1Adj` simultaneously certifies `adj_{O,v}(-1) ≠ 0`
   for both `v ∈ {U, V}` and `det(adj_{{p,q},{U,V}}(-1)) ≠ 0` for all 13 valid pairs `{p, q}`.
2. Universal block upper-triangular determinant and adjugate formulas over any `CommRing`.
3. Synthetic-division row transformation `L_d(ρ)` (`det = (-1)^d`) reducing the specialized
   Jacobian `J_{k+1}|_{α=β=0}` to block upper-triangular form `[[J_k, *], [0, Q]]`.
4. Rank-1 dual-number perturbation computing `D_k(-ρ) * det Q` explicitly and proving
   `det Q|_{t=0} ≠ 0`.
5. Induction from `k = 0` (`BaseCert.base_n6_exact_certificates`) to all `k : ℕ`, giving full
   parent rank `3n - 4`, nonconstancy of all slots, exact `t`-multiplicity `1` (combined with `C2`),
   full deleted rank `3n - 5` (including on any superset of nonconstant deleted slots), and
   generic real local injectivity on `ℝ^m` and `PosOrthant` via `RealGeneric`.
-/

open scoped BigOperators

namespace DividingEdgeCounterexample

/-! ### 1. Single-Point `6 × 6` Integer Adjugate Certificate at `s = -1` -/

/-- Exact integer matrix `-I_6 - A_base(1..13)` at `t = 0`. -/
def baseDeletedM1 : Matrix (Fin 6) (Fin 6) ℤ :=
  baseSparseMat 12 1 27 11 14 20 1 2 3 4 5 6 7 8 9 10 11 12 0

/-- Exact integer adjugate of `baseDeletedM1`. -/
def baseDeletedM1Adj : Matrix (Fin 6) (Fin 6) ℤ :=
  !![-22072,   65280,  32640,  22884,  13788,  26112;
     531576,  706320, 655536, 472716, 644436, 282528;
      39376,   52320,  26160,  35016,  47736,  20928;
      -9760,   90240,  45120, -17280,  32400,  36096;
      24640,   69600,  34800,  18840,   2472,  27840;
      -3416,   31584,  15792,  -6048,  11340, -17604]

lemma baseDeletedM1_det : baseDeletedM1.det = -604752 := by
  unfold baseDeletedM1
  rw [baseSparseMat_det]
  norm_num

lemma baseDeletedM1_mul_adj :
    baseDeletedM1 * baseDeletedM1Adj = (-604752 : ℤ) • (1 : Matrix (Fin 6) (Fin 6) ℤ) := by
  have hcheck : (List.finRange 6).all (fun i => (List.finRange 6).all (fun j =>
      decide ((baseDeletedM1 * baseDeletedM1Adj) i j =
        ((-604752 : ℤ) • (1 : Matrix (Fin 6) (Fin 6) ℤ)) i j))) = true := by
    decide
  ext i j
  have hi := List.all_eq_true.mp hcheck i (List.mem_finRange i)
  have hj := List.all_eq_true.mp hi j (List.mem_finRange j)
  exact of_decide_eq_true hj

lemma baseDeletedM1_adjugate_eq : baseDeletedM1.adjugate = baseDeletedM1Adj := by
  have h1 : baseDeletedM1.det • baseDeletedM1.adjugate = baseDeletedM1.det • baseDeletedM1Adj := by
    calc baseDeletedM1.det • baseDeletedM1.adjugate
        = baseDeletedM1.adjugate * (baseDeletedM1.det • (1 : Matrix (Fin 6) (Fin 6) ℤ)) := by
            rw [Matrix.mul_smul, mul_one]
      _ = baseDeletedM1.adjugate * (baseDeletedM1 * baseDeletedM1Adj) := by
            rw [baseDeletedM1_det, ← baseDeletedM1_mul_adj]
      _ = (baseDeletedM1.adjugate * baseDeletedM1) * baseDeletedM1Adj := (Matrix.mul_assoc _ _ _).symm
      _ = (baseDeletedM1.det • (1 : Matrix (Fin 6) (Fin 6) ℤ)) * baseDeletedM1Adj := by
            rw [Matrix.adjugate_mul]
      _ = baseDeletedM1.det • baseDeletedM1Adj := by rw [Matrix.smul_mul, one_mul]
  ext i j
  have hij := congrFun (congrFun h1 i) j
  simp only [Matrix.smul_apply, smul_eq_mul, baseDeletedM1_det] at hij
  exact mul_left_cancel₀ (by decide : (-604752 : ℤ) ≠ 0) hij

lemma baseDeletedM1Adj_O_ret_ne_zero (b : Bool) :
    baseDeletedM1Adj 2 (retVertex b) ≠ 0 := by
  cases b <;> decide

lemma baseDeletedM1Adj_valid_minor_ne_zero (att : Attachment) (hvalid : IsValidAttachment att) :
    baseDeletedM1Adj att.src1 0 * baseDeletedM1Adj att.src2 4 -
      baseDeletedM1Adj att.src2 0 * baseDeletedM1Adj att.src1 4 ≠ 0 := by
  rcases hvalid with ⟨hne, h12, h35⟩
  have hfin : ∀ p q : Fin 6, p ≠ q →
      ({p, q} : Finset (Fin 6)) ≠ {1, 2} → ({p, q} : Finset (Fin 6)) ≠ {3, 5} →
      baseDeletedM1Adj p 0 * baseDeletedM1Adj q 4 -
        baseDeletedM1Adj q 0 * baseDeletedM1Adj p 4 ≠ 0 := by
    intro p q hpq hp12 hp35
    fin_cases p <;> fin_cases q <;>
      first
      | (exfalso; exact hpq rfl)
      | (exfalso; exact hp12 (by decide))
      | (exfalso; exact hp35 (by decide))
      | decide
  exact hfin att.src1 att.src2 hne h12 h35

lemma baseDeletedM1_eq_charPoly_eval :
    baseDeletedM1.map (Int.castRingHom ℚ) =
      (charPolyMatrix (deletedMatrix Fin.elim0 baseDeletedPoint)).map (Polynomial.evalRingHom (-1)) := by
  have hA : (deletedMatrix Fin.elim0 baseDeletedPoint) =
      parentMatrix Fin.elim0 (basePoint 0) := by
    unfold deletedMatrix
    congr 1; funext p
    cases p with
    | inr x => exact Fin.elim0 x.1
    | inl j =>
      by_cases hj : j.val < 13
      · simp [extendDeletedRates, baseDeletedPoint, basePoint, hj]
      · simp [extendDeletedRates, basePoint, hj]
  rw [hA]
  ext i j
  simp only [Matrix.map_apply, RingHom.coe_coe, charPolyMatrix, Matrix.sub_apply,
    Matrix.diagonal_apply, Polynomial.coe_evalRingHom, Polynomial.eval_sub, Polynomial.eval_C]
  have h1 := congrFun (congrFun (charPolyMatrix_base_eq (basePoint 0)) i) j
  have h2 := congrArg (Polynomial.eval (-1)) h1
  simp only [charPolyMatrix, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.map_apply,
    Polynomial.eval_sub, Polynomial.eval_C] at h2
  rw [h2]
  fin_cases i <;> fin_cases j <;>
    simp [baseDeletedM1, baseSparseMat, basePoint] <;> norm_num

/-! ### 2. Universal Block Upper-Triangular Determinant and Adjugate over Any `CommRing` -/

lemma det_blockUpper_last {m : ℕ} {S : Type*} [CommRing S]
    (B : Matrix (Fin (m + 1)) (Fin (m + 1)) S)
    (hbot : ∀ j : Fin m, B (Fin.last m) j.castSucc = 0) :
    B.det = B (Fin.last m) (Fin.last m) *
      (B.submatrix Fin.castSucc Fin.castSucc).det := by
  rw [Matrix.det_succ_row B (Fin.last m), Finset.sum_eq_single (Fin.last m)]
  · simp only [Fin.val_last, show (-1 : S) ^ (m + m) = 1 by
      rw [← two_mul, pow_mul]; norm_num, one_mul]
    congr 2
    ext i j
    simp [Matrix.submatrix_apply, Fin.succAbove_last]
  · intro j _ hj
    obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr hj
    rw [hbot j', mul_zero, zero_mul]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma adjugate_blockUpper_last_castSucc_castSucc {m : ℕ} {S : Type*} [CommRing S]
    (B : Matrix (Fin (m + 1)) (Fin (m + 1)) S)
    (hbot : ∀ j : Fin m, B (Fin.last m) j.castSucc = 0)
    (i j : Fin m) :
    B.adjugate i.castSucc j.castSucc =
      B (Fin.last m) (Fin.last m) *
        (B.submatrix Fin.castSucc Fin.castSucc).adjugate i j := by
  rw [Matrix.adjugate_apply, Matrix.adjugate_apply]
  let U := B.updateRow j.castSucc (Pi.single i.castSucc 1)
  have hU_bot : ∀ l : Fin m, U (Fin.last m) l.castSucc = 0 := by
    intro l
    simp only [U, Matrix.updateRow_apply, (Fin.castSucc_ne_last j).symm, ↓reduceIte]
    exact hbot l
  have hU_ll : U (Fin.last m) (Fin.last m) = B (Fin.last m) (Fin.last m) := by
    simp [U, Matrix.updateRow_apply, (Fin.castSucc_ne_last j).symm]
  have hU_sub : U.submatrix Fin.castSucc Fin.castSucc =
      (B.submatrix Fin.castSucc Fin.castSucc).updateRow j (Pi.single i 1) := by
    ext a b
    simp only [U, Matrix.submatrix_apply, Matrix.updateRow_apply, Fin.castSucc_inj]
    split_ifs
    · by_cases hbi : b = i
      · subst hbi; simp [Pi.single_eq_same]
      · simp [Pi.single_eq_of_ne hbi,
          Pi.single_eq_of_ne (fun h => hbi (Fin.castSucc_injective m h))]
    · rfl
  change U.det = _
  rw [det_blockUpper_last U hU_bot, hU_ll, hU_sub]

lemma adjugate_blockUpper_last_last_castSucc {m : ℕ} {S : Type*} [CommRing S]
    (B : Matrix (Fin (m + 1)) (Fin (m + 1)) S)
    (hbot : ∀ j : Fin m, B (Fin.last m) j.castSucc = 0)
    (j : Fin m) :
    B.adjugate (Fin.last m) j.castSucc = 0 := by
  rw [Matrix.adjugate_apply]
  let U := B.updateRow j.castSucc (Pi.single (M := fun _ : Fin (m + 1) => S) (Fin.last m) (1 : S))
  have hU_bot : ∀ l : Fin m, U (Fin.last m) l.castSucc = 0 := by
    intro l
    simp only [U, Matrix.updateRow_apply, (Fin.castSucc_ne_last j).symm, ↓reduceIte]
    exact hbot l
  have hrow0 : ∀ l : Fin m, (U.submatrix Fin.castSucc Fin.castSucc) j l = 0 := by
    intro l
    simp only [U, Matrix.submatrix_apply, Matrix.updateRow_self]
    exact Pi.single_eq_of_ne (M := fun _ : Fin (m + 1) => S) (Fin.castSucc_ne_last l) (1 : S)
  change U.det = 0
  rw [det_blockUpper_last U hU_bot, Matrix.det_eq_zero_of_row_eq_zero j hrow0, mul_zero]

lemma adjugate_blockUpper_last_castSucc_last {m : ℕ} {S : Type*} [CommRing S]
    (B : Matrix (Fin (m + 1)) (Fin (m + 1)) S)
    (hbot : ∀ j : Fin m, B (Fin.last m) j.castSucc = 0)
    (i : Fin m) :
    B.adjugate i.castSucc (Fin.last m) =
      - ∑ l : Fin m,
        (B.submatrix Fin.castSucc Fin.castSucc).adjugate i l * B l.castSucc (Fin.last m) := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ m' =>
  let M := B.submatrix Fin.castSucc Fin.castSucc
  rw [Matrix.adjugate_apply]
  let U := B.updateRow (Fin.last (m' + 1))
    (Pi.single (M := fun _ : Fin (m' + 2) => S) i.castSucc (1 : S))
  change U.det = _
  rw [Matrix.det_succ_column U (Fin.last (m' + 1)), Fin.sum_univ_castSucc]
  have hlast0 : U (Fin.last (m' + 1)) (Fin.last (m' + 1)) = 0 := by
    simp [U, Matrix.updateRow_self, Pi.single_eq_of_ne (Fin.castSucc_ne_last i).symm]
  rw [hlast0, mul_zero, zero_mul, add_zero]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro l _
  have hUl : U l.castSucc (Fin.last (m' + 1)) = B l.castSucc (Fin.last (m' + 1)) := by
    simp [U, Matrix.updateRow_apply, Fin.castSucc_ne_last l]
  let subU : Matrix (Fin (m' + 1)) (Fin (m' + 1)) S :=
    U.submatrix l.castSucc.succAbove (Fin.last (m' + 1)).succAbove
  have hsubU_det : (-1 : S) ^ (l.castSucc.val + (Fin.last (m' + 1)).val) * subU.det =
      -(M.adjugate i l) := by
    let r0 : Fin (m' + 1) := Fin.last m'
    have hr0_above : l.castSucc.succAbove r0 = Fin.last (m' + 1) := by
      apply Fin.ext
      simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_last, r0]
      split_ifs with h
      · omega
      · simp
    have hsubU_r0 : ∀ b : Fin (m' + 1),
        subU r0 b = Pi.single (M := fun _ : Fin (m' + 1) => S) i (1 : S) b := by
      intro b
      simp only [subU, Matrix.submatrix_apply, hr0_above, Fin.succAbove_last, U,
        Matrix.updateRow_self]
      by_cases hbi : b = i
      · subst hbi; simp [Pi.single_eq_same]
      · simp [Pi.single_eq_of_ne hbi,
          Pi.single_eq_of_ne (fun h => hbi (Fin.castSucc_injective (m' + 1) h))]
    rw [Matrix.det_succ_row subU r0, Finset.sum_eq_single i]
    · rw [Matrix.adjugate_apply,
        Matrix.det_succ_row (M.updateRow l (Pi.single (M := fun _ : Fin (m' + 1) => S) i (1 : S))) l,
        Finset.sum_eq_single i]
      · simp only [hsubU_r0 i, Matrix.updateRow_self, Pi.single_eq_same, mul_one]
        have hsub_eq : subU.submatrix r0.succAbove i.succAbove =
            (M.updateRow l (Pi.single (M := fun _ : Fin (m' + 1) => S) i (1 : S))).submatrix
              l.succAbove i.succAbove := by
          ext a b
          simp only [subU, Matrix.submatrix_apply, Fin.succAbove_last, U, M, r0]
          have hl_above : l.castSucc.succAbove a.castSucc = (l.succAbove a).castSucc := by
            apply Fin.ext
            simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
            split_ifs <;> simp
          rw [hl_above]
          simp [Matrix.updateRow_apply, Fin.castSucc_ne_last, (Fin.succAbove_ne l a).symm]
        rw [hsub_eq]
        have hsign : (-1 : S) ^ (l.castSucc.val + (Fin.last (m' + 1)).val) *
            (-1 : S) ^ (r0.val + i.val) = -((-1 : S) ^ (l.val + i.val)) := by
          have hexp : l.castSucc.val + (Fin.last (m' + 1)).val + (r0.val + i.val) =
              (l.val + i.val) + (2 * m' + 1) := by
            simp only [Fin.val_castSucc, Fin.val_last, r0]; omega
          rw [← pow_add, hexp, pow_add, pow_add, pow_add, pow_mul]
          norm_num
        calc (-1 : S) ^ (l.castSucc.val + (Fin.last (m' + 1)).val) *
              ((-1 : S) ^ (r0.val + i.val) *
                ((M.updateRow l (Pi.single (M := fun _ : Fin (m' + 1) => S) i (1 : S))).submatrix
                  l.succAbove i.succAbove).det)
            = ((-1 : S) ^ (l.castSucc.val + (Fin.last (m' + 1)).val) * (-1 : S) ^ (r0.val + i.val)) *
                ((M.updateRow l (Pi.single (M := fun _ : Fin (m' + 1) => S) i (1 : S))).submatrix
                  l.succAbove i.succAbove).det := by ring
          _ = -((-1 : S) ^ (l.val + i.val) *
                ((M.updateRow l (Pi.single (M := fun _ : Fin (m' + 1) => S) i (1 : S))).submatrix
                  l.succAbove i.succAbove).det) := by
              rw [hsign]; ring
      · intro b _ hbi; simp [Matrix.updateRow_self, Pi.single_eq_of_ne hbi]
      · intro h; exact (h (Finset.mem_univ i)).elim
    · intro b _ hbi; simp [hsubU_r0 b, Pi.single_eq_of_ne hbi]
    · intro h; exact (h (Finset.mem_univ i)).elim
  rw [hUl]
  calc (-1 : S) ^ (l.castSucc.val + (Fin.last (m' + 1)).val) * B l.castSucc (Fin.last (m' + 1)) * subU.det
      = ((-1 : S) ^ (l.castSucc.val + (Fin.last (m' + 1)).val) * subU.det) * B l.castSucc (Fin.last (m' + 1)) := by ring
    _ = -(M.adjugate i l * B l.castSucc (Fin.last (m' + 1))) := by rw [hsubU_det]; ring

lemma adjugate_blockUpper_last_last_last {m : ℕ} {S : Type*} [CommRing S]
    (B : Matrix (Fin (m + 1)) (Fin (m + 1)) S) :
    B.adjugate (Fin.last m) (Fin.last m) = (B.submatrix Fin.castSucc Fin.castSucc).det := by
  rw [Matrix.adjugate_apply]
  let U := B.updateRow (Fin.last m) (Pi.single (Fin.last m) 1)
  have hU_bot : ∀ j : Fin m, U (Fin.last m) j.castSucc = 0 := by
    intro j; simp [U, Matrix.updateRow_self, Pi.single_eq_of_ne (Fin.castSucc_ne_last j)]
  have hU_ll : U (Fin.last m) (Fin.last m) = 1 := by
    simp [U, Matrix.updateRow_self, Pi.single_eq_same]
  have hU_sub : U.submatrix Fin.castSucc Fin.castSucc = B.submatrix Fin.castSucc Fin.castSucc := by
    ext i j; simp [U, Matrix.updateRow_apply, Fin.castSucc_ne_last]
  change U.det = _
  rw [det_blockUpper_last U hU_bot, hU_ll, one_mul, hU_sub]

/-- Block-diagonal reduction at `s = -1`, all extra rates `0`:
`(-I - A_k).adjugate (liftBase k a) (liftBase k b) = (-1)^k * baseDeletedM1Adj a b`. -/
def baseOnlyRates (k : ℕ) : DeletedParam k → ℚ
  | Sum.inl j => ((j.val + 1 : ℕ) : ℚ)
  | Sum.inr _ => 0

lemma charPolyMatrix_baseOnly_eval_neg_one :
    ∀ {k : ℕ} (atts : Fin k → Attachment),
      let Mk := (charPolyMatrix (deletedMatrix atts (baseOnlyRates k))).map (Polynomial.evalRingHom (-1))
      Mk.det = (-1 : ℚ) ^ k * (-604752 : ℚ) ∧
      ∀ a b : Fin 6, Mk.adjugate (liftBase k a) (liftBase k b) =
        (-1 : ℚ) ^ k * (baseDeletedM1Adj a b : ℚ)
  | 0, atts => by
    have hatts : atts = Fin.elim0 := funext (fun w => Fin.elim0 w)
    subst hatts
    have hrates : baseOnlyRates 0 = baseDeletedPoint := by
      funext p; cases p with
      | inl j => rfl
      | inr x => exact Fin.elim0 x.1
    rw [hrates, ← baseDeletedM1_eq_charPoly_eval]
    constructor
    · change ((Int.castRingHom ℚ).mapMatrix baseDeletedM1).det = _
      rw [← RingHom.map_det, baseDeletedM1_det]; norm_num
    · intro a b
      change ((Int.castRingHom ℚ).mapMatrix baseDeletedM1).adjugate a b = _
      rw [← RingHom.map_adjugate, baseDeletedM1_adjugate_eq]
      simp
  | k + 1, atts => by
    let atts' : Fin k → Attachment := fun w => atts w.castSucc
    obtain ⟨ih_det, ih_adj⟩ := charPolyMatrix_baseOnly_eval_neg_one atts'
    let Mk1 := (charPolyMatrix (deletedMatrix atts (baseOnlyRates (k + 1)))).map
      (Polynomial.evalRingHom (-1))
    let Mk := (charPolyMatrix (deletedMatrix atts' (baseOnlyRates k))).map
      (Polynomial.evalRingHom (-1))
    have hA_eq : ∀ u v : Fin (6 + k + 1),
        deletedMatrix atts (baseOnlyRates (k + 1)) u v =
          if hu : u.val < 6 + k then
            if hv : v.val < 6 + k then
              deletedMatrix atts' (baseOnlyRates k) ⟨u.val, hu⟩ ⟨v.val, hv⟩
            else 0
          else 0 := by
      intro u v
      have hedge_zero : ∀ a b : Fin (6 + k + 1),
          parentEdgeRate atts (extendDeletedRates (baseOnlyRates (k + 1))) a b =
            if ha : a.val < 6 + k then
              if hb : b.val < 6 + k then
                parentEdgeRate atts' (extendDeletedRates (baseOnlyRates k)) ⟨a.val, ha⟩ ⟨b.val, hb⟩
              else 0
            else 0 := by
        intro a b
        unfold parentEdgeRate
        have ht1 : extendDeletedRates (baseOnlyRates (k + 1)) (Sum.inl 13) = 0 := rfl
        have ht0 : extendDeletedRates (baseOnlyRates k) (Sum.inl 13) = 0 := rfl
        have he1 : ∀ w : Fin (k + 1),
            extendDeletedRates (baseOnlyRates (k + 1)) (Sum.inr (w, 0)) = 0 ∧
            extendDeletedRates (baseOnlyRates (k + 1)) (Sum.inr (w, 1)) = 0 ∧
            extendDeletedRates (baseOnlyRates (k + 1)) (Sum.inr (w, 2)) = 0 :=
          fun _ => ⟨rfl, rfl, rfl⟩
        have he0 : ∀ w : Fin k,
            extendDeletedRates (baseOnlyRates k) (Sum.inr (w, 0)) = 0 ∧
            extendDeletedRates (baseOnlyRates k) (Sum.inr (w, 1)) = 0 ∧
            extendDeletedRates (baseOnlyRates k) (Sum.inr (w, 2)) = 0 :=
          fun _ => ⟨rfl, rfl, rfl⟩
        simp only [ht1, ht0, ite_self, add_zero]
        have hsum1 : (∑ w : Fin (k + 1),
            ((if a = liftBase (k + 1) (atts w).src1 ∧ b = extraVertex (k + 1) w
              then extendDeletedRates (baseOnlyRates (k + 1)) (Sum.inr (w, 0)) else 0) +
             (if a = liftBase (k + 1) (atts w).src2 ∧ b = extraVertex (k + 1) w
              then extendDeletedRates (baseOnlyRates (k + 1)) (Sum.inr (w, 1)) else 0) +
             (if a = extraVertex (k + 1) w ∧ b = liftBase (k + 1) (retVertex (atts w).retIsV)
              then extendDeletedRates (baseOnlyRates (k + 1)) (Sum.inr (w, 2)) else 0))) = 0 := by
          apply Finset.sum_eq_zero; intro w _; simp [(he1 w).1, (he1 w).2.1, (he1 w).2.2]
        have hsum0 : ∀ (a' b' : Fin (6 + k)), (∑ w : Fin k,
            ((if a' = liftBase k (atts' w).src1 ∧ b' = extraVertex k w
              then extendDeletedRates (baseOnlyRates k) (Sum.inr (w, 0)) else 0) +
             (if a' = liftBase k (atts' w).src2 ∧ b' = extraVertex k w
              then extendDeletedRates (baseOnlyRates k) (Sum.inr (w, 1)) else 0) +
             (if a' = extraVertex k w ∧ b' = liftBase k (retVertex (atts' w).retIsV)
              then extendDeletedRates (baseOnlyRates k) (Sum.inr (w, 2)) else 0))) = 0 := by
          intro a' b'; apply Finset.sum_eq_zero; intro w _; simp [(he0 w).1, (he0 w).2.1, (he0 w).2.2]
        rw [hsum1, add_zero]
        split_ifs with ha hb
        · rw [hsum0, add_zero]
          apply Finset.sum_congr rfl; intro e _
          have ha_iff : a = liftBase (k + 1) (baseSurvivingEdge e).1 ↔
              (⟨a.val, ha⟩ : Fin (6 + k)) = liftBase k (baseSurvivingEdge e).1 := by
            simp [Fin.ext_iff, liftBase]
          have hb_iff : b = liftBase (k + 1) (baseSurvivingEdge e).2 ↔
              (⟨b.val, hb⟩ : Fin (6 + k)) = liftBase k (baseSurvivingEdge e).2 := by
            simp [Fin.ext_iff, liftBase]
          have hv_eq : extendDeletedRates (baseOnlyRates (k + 1)) (Sum.inl e.castSucc.castSucc) =
              extendDeletedRates (baseOnlyRates k) (Sum.inl e.castSucc.castSucc) := by
            simp [extendDeletedRates, baseOnlyRates, show e.val < 13 by omega]
          simp [ha_iff, hb_iff, hv_eq]
        · apply Finset.sum_eq_zero; intro e _
          have : b ≠ liftBase (k + 1) (baseSurvivingEdge e).2 := by
            intro h; have := congrArg Fin.val h; simp [liftBase] at this; omega
          simp [this]
        · apply Finset.sum_eq_zero; intro e _
          have : a ≠ liftBase (k + 1) (baseSurvivingEdge e).1 := by
            intro h; have := congrArg Fin.val h; simp [liftBase] at this; omega
          simp [this]
      simp only [deletedMatrix, parentMatrix, compartmentMatrix]
      by_cases hu : u.val < 6 + k
      · by_cases hv : v.val < 6 + k
        · simp only [hu, hv, ↓reduceDIte]
          have huv_iff : u = v ↔ (⟨u.val, hu⟩ : Fin (6 + k)) = ⟨v.val, hv⟩ := by
            simp [Fin.ext_iff]
          by_cases huv : u = v
          · rw [if_pos huv, if_pos (huv_iff.mp huv)]
            have hleak : parentLeakRate (extendDeletedRates (baseOnlyRates (k + 1))) v =
                parentLeakRate (extendDeletedRates (baseOnlyRates k)) ⟨v.val, hv⟩ := by
              simp [parentLeakRate, extendDeletedRates, baseOnlyRates, Fin.ext_iff, liftBase]
            rw [hleak]
            congr 1
            have hsum_eq : ∑ l ∈ (Finset.univ : Finset (Fin (6 + k + 1))).erase v,
                parentEdgeRate atts (extendDeletedRates (baseOnlyRates (k + 1))) v l =
                ∑ l ∈ Finset.univ.erase (⟨v.val, hv⟩ : Fin (6 + k)),
                  parentEdgeRate atts' (extendDeletedRates (baseOnlyRates k)) ⟨v.val, hv⟩ l := by
              have hlast_mem : Fin.last (6 + k) ∈ (Finset.univ : Finset (Fin (6 + k + 1))).erase v :=
                Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; simp at this; omega,
                  Finset.mem_univ _⟩
              rw [← Finset.add_sum_erase _ _ hlast_mem]
              have hlast0 : parentEdgeRate atts (extendDeletedRates (baseOnlyRates (k + 1))) v
                  (Fin.last (6 + k)) = 0 := by rw [hedge_zero]; simp [hv, Fin.val_last]
              rw [hlast0, zero_add]
              symm
              refine Finset.sum_nbij Fin.castSucc ?_ ?_ ?_ ?_
              · intro l hl
                simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hl ⊢
                exact ⟨Fin.castSucc_ne_last l, fun h => hl (Fin.ext (by
                  have := congrArg Fin.val h; simpa using this))⟩
              · intro _ _ _ _ h; exact Fin.castSucc_injective _ h
              · intro l hl
                simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true] at hl
                obtain ⟨l', rfl⟩ := Fin.exists_castSucc_eq.mpr hl.1
                exact ⟨l', Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨fun h => hl.2 (Fin.ext (by
                  have := congrArg Fin.val h; simpa using this)),
                  Finset.mem_univ _⟩), rfl⟩
              · intro l _
                rw [hedge_zero]
                simp only [hv, Fin.val_castSucc, l.isLt, ↓reduceDIte, Fin.eta]
            exact hsum_eq
          · rw [if_neg huv, if_neg (fun h => huv (huv_iff.mpr h)), hedge_zero]
            simp [hu, hv]
        · simp only [hu, hv, ↓reduceDIte]
          have huv : u ≠ v := fun h => hv (h ▸ hu)
          rw [if_neg huv, hedge_zero]; simp [hv]
      · simp only [hu, ↓reduceDIte]
        by_cases huv : u = v
        · subst huv
          rw [if_pos rfl]
          have hleak : parentLeakRate (extendDeletedRates (baseOnlyRates (k + 1))) u = 0 := by
            have : u ≠ liftBase (k + 1) 5 := fun h => by
              have := congrArg Fin.val h; simp [liftBase] at this; omega
            simp [parentLeakRate, this]
          have hsum0 : ∑ l ∈ Finset.univ.erase u,
              parentEdgeRate atts (extendDeletedRates (baseOnlyRates (k + 1))) u l = 0 := by
            apply Finset.sum_eq_zero; intro l _; rw [hedge_zero]; simp [hu]
          rw [hleak, neg_zero, zero_sub, neg_eq_zero]
          exact hsum0
        · rw [if_neg huv, hedge_zero]; simp [hu]
    have hbot : ∀ j : Fin (6 + k), Mk1 (Fin.last (6 + k)) j.castSucc = 0 := by
      intro j
      simp only [Mk1, Matrix.map_apply, charPolyMatrix, Matrix.sub_apply, Matrix.diagonal_apply,
        (Fin.castSucc_ne_last j).symm, ↓reduceIte, Polynomial.coe_evalRingHom,
        Polynomial.eval_sub, Polynomial.eval_zero, Polynomial.eval_C, hA_eq,
        show ¬((Fin.last (6 + k)).val < 6 + k) by simp, ↓reduceDIte, sub_zero]
    have hll : Mk1 (Fin.last (6 + k)) (Fin.last (6 + k)) = -1 := by
      simp only [Mk1, Matrix.map_apply, charPolyMatrix, Matrix.sub_apply, Matrix.diagonal_apply,
        ↓reduceIte, Polynomial.coe_evalRingHom, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, hA_eq, show ¬((Fin.last (6 + k)).val < 6 + k) by simp, ↓reduceDIte,
        sub_zero]
    have hsub : Mk1.submatrix Fin.castSucc Fin.castSucc = Mk := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [Mk1, Mk, Matrix.submatrix_apply, Matrix.map_apply, charPolyMatrix,
          Matrix.sub_apply, Matrix.diagonal_apply, Polynomial.coe_evalRingHom,
          Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, hA_eq, i.isLt]
      · simp [Mk1, Mk, Matrix.submatrix_apply, Matrix.map_apply, charPolyMatrix,
          Matrix.sub_apply, Matrix.diagonal_apply, Fin.castSucc_inj, hij,
          Polynomial.coe_evalRingHom, Polynomial.eval_sub, Polynomial.eval_zero,
          Polynomial.eval_C, hA_eq, i.isLt, j.isLt]
    constructor
    · change Mk1.det = _
      rw [det_blockUpper_last Mk1 hbot]
      change Mk1 (Fin.last (6 + k)) (Fin.last (6 + k)) *
        (Mk1.submatrix Fin.castSucc Fin.castSucc).det = _
      rw [hll, hsub, ih_det]
      ring
    · intro a b
      change Mk1.adjugate (liftBase (k + 1) a) (liftBase (k + 1) b) = _
      have hla : liftBase (k + 1) a = (liftBase k a).castSucc := Fin.ext rfl
      have hlb : liftBase (k + 1) b = (liftBase k b).castSucc := Fin.ext rfl
      rw [hla, hlb, adjugate_blockUpper_last_castSucc_castSucc Mk1 hbot]
      change Mk1 (Fin.last (6 + k)) (Fin.last (6 + k)) *
        (Mk1.submatrix Fin.castSucc Fin.castSucc).adjugate (liftBase k a) (liftBase k b) = _
      rw [hll, hsub, ih_adj]
      ring

/-! ### 3. Synthetic-Division Row Transformation `L_d(ρ)` (`det = (-1)^d`) -/

/-- Synthetic-division matrix `L_d(ρ)` on `Fin (d + 1)` polynomial coefficients:
row `Fin.castSucc i` computes the `i`-th coefficient of `q` when `p = (s + ρ) q + p(-ρ)`,
and row `Fin.last d` computes `p(-ρ)`. -/
def synthDivMat (d : ℕ) {R : Type*} [CommRing R] (ρ : R) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) R :=
  fun i j =>
    Fin.lastCases
      ((-ρ) ^ j.val)
      (fun i' => if i'.val + 1 ≤ j.val then (-ρ) ^ (j.val - (i'.val + 1)) else 0)
      i

lemma synthDivMat_det (d : ℕ) {R : Type*} [CommRing R] (ρ : R) :
    (synthDivMat d ρ).det = (-1 : R) ^ d := by
  rw [Matrix.det_succ_column (synthDivMat d ρ) 0, Finset.sum_eq_single (Fin.last d)]
  · simp only [synthDivMat, Fin.lastCases_last, Fin.val_zero, pow_zero, mul_one,
      Fin.val_last, add_zero]
    have htri : ((synthDivMat d ρ).submatrix (Fin.last d).succAbove (0 : Fin (d + 1)).succAbove).BlockTriangular id := by
      intro i j hij
      have hij' : j.val < i.val := hij
      simp only [Matrix.submatrix_apply, Fin.succAbove_last, Fin.succAbove_zero, synthDivMat,
        Fin.lastCases_castSucc, Fin.val_succ]
      have : ¬(i.val + 1 ≤ j.val + 1) := by omega
      simp [this]
    rw [Matrix.det_of_upperTriangular htri]
    have hdiag : ∀ i : Fin d, synthDivMat d ρ i.castSucc i.succ = 1 := by
      intro i
      simp [synthDivMat, Fin.lastCases_castSucc]
    simp [Matrix.submatrix_apply, Fin.succAbove_last, Fin.succAbove_zero, hdiag]
  · intro i _ hi
    obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr hi
    simp [synthDivMat, Fin.lastCases_castSucc]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma poly_eval_eq_sum_fin {R : Type*} [CommRing R] {m : ℕ} (p : Polynomial R) (x : R)
    (hdeg : ∀ n : ℕ, m ≤ n → p.coeff n = 0) :
    p.eval x = ∑ j : Fin m, x ^ j.val * p.coeff j.val := by
  by_cases hm : m = 0
  · subst hm
    have hp0 : p = 0 := Polynomial.ext fun n => by rw [hdeg n (Nat.zero_le n), Polynomial.coeff_zero]
    simp [hp0]
  rw [Polynomial.eval_eq_sum_range' (n := m)]
  · rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl; intro j _; ring
  · by_cases hp : p = 0
    · rw [hp, Polynomial.natDegree_zero]; omega
    · by_contra hle
      push_neg at hle
      exact Polynomial.leadingCoeff_ne_zero.mpr hp (hdeg p.natDegree hle)

lemma synthDivMat_mulVec_last (d : ℕ) {R : Type*} [CommRing R] (ρ : R) (p : Polynomial R)
    (hdeg : ∀ n : ℕ, d + 1 ≤ n → p.coeff n = 0) :
    (synthDivMat d ρ).mulVec (fun j : Fin (d + 1) => p.coeff j.val) (Fin.last d) =
      p.eval (-ρ) := by
  simp only [Matrix.mulVec, dotProduct, synthDivMat, Fin.lastCases_last]
  exact (poly_eval_eq_sum_fin p (-ρ) hdeg).symm

lemma synthDivMat_mulVec_castSucc_mul (d : ℕ) {R : Type*} [CommRing R] (ρ : R) (q : Polynomial R)
    (hdeg : ∀ n : ℕ, d ≤ n → q.coeff n = 0) (i : Fin d) :
    (synthDivMat d ρ).mulVec
        (fun j : Fin (d + 1) => ((Polynomial.X + Polynomial.C ρ) * q).coeff j.val) i.castSucc =
      q.coeff i.val := by
  simp only [Matrix.mulVec, dotProduct, synthDivMat, Fin.lastCases_castSucc]
  have hcoeff : ∀ j : Fin (d + 1),
      ((Polynomial.X + Polynomial.C ρ) * q).coeff j.val =
        (if 1 ≤ j.val then q.coeff (j.val - 1) else 0) + ρ * q.coeff j.val := by
    intro j
    rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul]
    cases hj : j.val with
    | zero => simp [Polynomial.coeff_X_mul_zero]
    | succ m => simp [Polynomial.coeff_X_mul]
  let f : ℕ → R := fun m => (-ρ) ^ (m - i.val) * q.coeff m
  have hstep : ∀ j : Fin (d + 1),
      (if i.val + 1 ≤ j.val then (-ρ) ^ (j.val - (i.val + 1)) else 0) *
        ((Polynomial.X + Polynomial.C ρ) * q).coeff j.val =
      if i.val + 1 ≤ j.val then f (j.val - 1) - f j.val else 0 := by
    intro j
    split_ifs with hij
    · rw [hcoeff j, if_pos (by omega : 1 ≤ j.val)]
      have h1 : j.val - (i.val + 1) = (j.val - 1) - i.val := by omega
      have h2 : j.val - i.val = (j.val - (i.val + 1)) + 1 := by omega
      simp only [f, h1, h2, pow_succ]
      ring
    · rw [zero_mul]
  simp_rw [hstep]
  have hsum_ico : (∑ j : Fin (d + 1), if i.val + 1 ≤ j.val then f (j.val - 1) - f j.val else 0) =
      ∑ m ∈ Finset.Ico (i.val + 1) (d + 1), (f (m - 1) - f m) := by
    rw [Fin.sum_univ_eq_sum_range (fun m => if i.val + 1 ≤ m then f (m - 1) - f m else 0)]
    rw [← Finset.sum_filter]
    congr 1
    ext m; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [hsum_ico]
  have htele : ∀ n : ℕ, i.val ≤ n →
      ∑ m ∈ Finset.Ico (i.val + 1) (n + 1), (f (m - 1) - f m) = f i.val - f n := by
    intro n hn
    induction n with
    | zero =>
      have hi0 : i.val = 0 := by omega
      simp [hi0]
    | succ n ih =>
      by_cases hle : i.val ≤ n
      · rw [Finset.sum_Ico_succ_top (by omega : i.val + 1 ≤ n + 1), ih hle]
        have hsub1 : n + 1 - 1 = n := Nat.add_sub_cancel n 1
        rw [hsub1]; ring
      · have heq : i.val = n + 1 := by omega
        simp [heq]
  rw [htele d (by omega)]
  have hfd : f d = 0 := by simp [f, hdeg d le_rfl]
  have hfi : f i.val = q.coeff i.val := by simp [f]
  rw [hfd, hfi, sub_zero]

lemma synthDivMat_mulVec_last_mul (d : ℕ) {R : Type*} [CommRing R] (ρ : R) (q : Polynomial R)
    (hdeg : ∀ n : ℕ, d ≤ n → q.coeff n = 0) :
    (synthDivMat d ρ).mulVec
        (fun j : Fin (d + 1) => ((Polynomial.X + Polynomial.C ρ) * q).coeff j.val) (Fin.last d) =
      0 := by
  have hdeg_p : ∀ n : ℕ, d + 1 ≤ n → ((Polynomial.X + Polynomial.C ρ) * q).coeff n = 0 := by
    intro n hn
    rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul]
    cases n with
    | zero => omega
    | succ m =>
      rw [Polynomial.coeff_X_mul, hdeg m (by omega), hdeg (m + 1) (by omega), mul_zero, add_zero]
  rw [synthDivMat_mulVec_last d ρ _ hdeg_p, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C, neg_add_cancel, zero_mul]

/-! ### 4. Rank-1 Dual-Number Perturbation Formula for the `3 × 3` Quotient `Q` -/

/-- Exact rank-1 dual-number adjugate identity over any commutative ring `S`:
if `Bε = B.map inl + E.map inr` where `E = u ⊗ w`, then
`B.det * (Bε.adjugate i j).snd - Bε.det.snd * B.adjugate i j = -(B.adjugate * E * B.adjugate) i j`. -/
lemma dual_adjugate_snd_identity {m : ℕ} {S : Type*} [CommRing S]
    (B E : Matrix (Fin m) (Fin m) S) (i j : Fin m) :
    let Bε : Matrix (Fin m) (Fin m) (DualNumber S) :=
      B.map (TrivSqZeroExt.inlHom S S) + E.map TrivSqZeroExt.inr
    B.det * (Bε.adjugate i j).snd - Bε.det.snd * B.adjugate i j =
      -((B.adjugate * E * B.adjugate) i j) := by
  intro Bε
  have hfst : Bε.map (TrivSqZeroExt.fstHom S S S).toRingHom = B := by
    ext a b; simp [Bε]
  have hdet_fst : Bε.det.fst = B.det := by
    change (TrivSqZeroExt.fstHom S S S).toRingHom Bε.det = B.det
    rw [RingHom.map_det, show (TrivSqZeroExt.fstHom S S S).toRingHom.mapMatrix Bε = B from hfst]
  have hadj_fst : Bε.adjugate.map (TrivSqZeroExt.fstHom S S S).toRingHom = B.adjugate := by
    change (TrivSqZeroExt.fstHom S S S).toRingHom.mapMatrix Bε.adjugate = B.adjugate
    rw [RingHom.map_adjugate, show (TrivSqZeroExt.fstHom S S S).toRingHom.mapMatrix Bε = B from hfst]
  have hmul : Bε * Bε.adjugate = Bε.det • (1 : Matrix (Fin m) (Fin m) (DualNumber S)) :=
    Matrix.mul_adjugate Bε
  let dAdj : Matrix (Fin m) (Fin m) S := fun a b => (Bε.adjugate a b).snd
  have hsnd : B * dAdj + E * B.adjugate = Bε.det.snd • (1 : Matrix (Fin m) (Fin m) S) := by
    ext a b
    have hfst_ent : ∀ x y, (Bε.adjugate x y).fst = B.adjugate x y := fun x y =>
      congrFun (congrFun hadj_fst x) y
    have hab := congrArg TrivSqZeroExt.snd (congrFun (congrFun hmul a) b)
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      TrivSqZeroExt.snd_sum, TrivSqZeroExt.snd_mul, hfst_ent, op_smul_eq_mul] at hab
    have hBε_fst : ∀ x y, (Bε x y).fst = B x y := fun x y => by simp [Bε]
    have hBε_snd : ∀ x y, (Bε x y).snd = E x y := fun x y => by simp [Bε]
    simp only [hBε_fst, hBε_snd] at hab
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    dsimp only [dAdj]
    rw [← Finset.sum_add_distrib, hab]
    split_ifs <;> simp
  have hleft : B.adjugate * (B * dAdj + E * B.adjugate) =
      B.adjugate * (Bε.det.snd • (1 : Matrix (Fin m) (Fin m) S)) := congrArg (B.adjugate * ·) hsnd
  rw [Matrix.mul_add, ← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, one_mul,
    Matrix.mul_smul, mul_one, ← Matrix.mul_assoc] at hleft
  have hij := congrFun (congrFun hleft i) j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, dAdj] at hij
  have hij' : B.det * (Bε.adjugate i j).snd + (B.adjugate * E * B.adjugate) i j =
      Bε.det.snd * B.adjugate i j := hij
  calc B.det * (Bε.adjugate i j).snd - Bε.det.snd * B.adjugate i j
      = B.det * (Bε.adjugate i j).snd -
          (B.det * (Bε.adjugate i j).snd + (B.adjugate * E * B.adjugate) i j) := by rw [← hij']
    _ = -((B.adjugate * E * B.adjugate) i j) := by ring

/-- Algebraic `3 × 3` determinant identity for the quotient matrix `Q`. -/
lemma det_quotient_3x3 {R : Type*} [CommRing R]
    (D NU NV aD aU aV bD bU bV : R) :
    D ^ 2 * (!![aD, bD, D; aU, bU, NU; aV, bV, NV] : Matrix (Fin 3) (Fin 3) R).det =
      D * ((D * aU - aD * NU) * (D * bV - bD * NV) -
           (D * bU - bD * NU) * (D * aV - aD * NV)) := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Matrix.cons_val, Fin.isValue]
  ring

/-! ### 5. Inductive Step `k → k + 1` at `α_last = β_last = 0` -/

/-- Split `ParentParam (k + 1)` into old parameters `ParentParam k` and the 3 new parameters
`(α_last, β_last, ρ_last)`. -/
def parentParamSplit (k : ℕ) : ParentParam (k + 1) ≃ ParentParam k ⊕ Fin 3 where
  toFun
    | Sum.inl j => Sum.inl (Sum.inl j)
    | Sum.inr (w, c) => Fin.lastCases (Sum.inr c) (fun w' => Sum.inl (Sum.inr (w', c))) w
  invFun
    | Sum.inl (Sum.inl j) => Sum.inl j
    | Sum.inl (Sum.inr (w', c)) => Sum.inr (w'.castSucc, c)
    | Sum.inr c => Sum.inr (Fin.last k, c)
  left_inv
    | Sum.inl _ => rfl
    | Sum.inr (w, c) => by
      refine Fin.lastCases ?_ ?_ w
      · simp [Fin.lastCases_last]
      · intro w'; simp [Fin.lastCases_castSucc]
  right_inv
    | Sum.inl (Sum.inl _) => rfl
    | Sum.inl (Sum.inr (w', c)) => by simp [Fin.lastCases_castSucc]
    | Sum.inr c => by simp [Fin.lastCases_last]

/-- Split `DeletedParam (k + 1)` into old deleted parameters `DeletedParam k` and the 3 new
parameters `(α_last, β_last, ρ_last)`. -/
def deletedParamSplit (k : ℕ) : DeletedParam (k + 1) ≃ DeletedParam k ⊕ Fin 3 where
  toFun
    | Sum.inl j => Sum.inl (Sum.inl j)
    | Sum.inr (w, c) => Fin.lastCases (Sum.inr c) (fun w' => Sum.inl (Sum.inr (w', c))) w
  invFun
    | Sum.inl (Sum.inl j) => Sum.inl j
    | Sum.inl (Sum.inr (w', c)) => Sum.inr (w'.castSucc, c)
    | Sum.inr c => Sum.inr (Fin.last k, c)
  left_inv
    | Sum.inl _ => rfl
    | Sum.inr (w, c) => by
      refine Fin.lastCases ?_ ?_ w
      · simp [Fin.lastCases_last]
      · intro w'; simp [Fin.lastCases_castSucc]
  right_inv
    | Sum.inl (Sum.inl _) => rfl
    | Sum.inl (Sum.inr (w', c)) => by simp [Fin.lastCases_castSucc]
    | Sum.inr c => by simp [Fin.lastCases_last]

/-- Split `CoeffSlot (k + 1)` into `CoeffSlot k` (old slots) and `Fin 3` (the 3 highest slots
for `D`, `N_U`, `N_V`, where `rowTransform` places `eval(-ρ)`). -/
def coeffSlotSplit (k : ℕ) : CoeffSlot (k + 1) ≃ CoeffSlot k ⊕ Fin 3 where
  toFun
    | Sum.inl d => Fin.lastCases (Sum.inr 0) (fun d' => Sum.inl (Sum.inl d')) d
    | Sum.inr (Sum.inl d) => Fin.lastCases (Sum.inr 1) (fun d' => Sum.inl (Sum.inr (Sum.inl d'))) d
    | Sum.inr (Sum.inr d) => Fin.lastCases (Sum.inr 2) (fun d' => Sum.inl (Sum.inr (Sum.inr d'))) d
  invFun
    | Sum.inl (Sum.inl d') => Sum.inl d'.castSucc
    | Sum.inl (Sum.inr (Sum.inl d')) => Sum.inr (Sum.inl d'.castSucc)
    | Sum.inl (Sum.inr (Sum.inr d')) => Sum.inr (Sum.inr d'.castSucc)
    | Sum.inr ⟨0, _⟩ => Sum.inl (Fin.last (6 + k))
    | Sum.inr ⟨1, _⟩ => Sum.inr (Sum.inl (Fin.last (4 + k)))
    | Sum.inr ⟨2, _⟩ => Sum.inr (Sum.inr (Fin.last (4 + k)))
  left_inv
    | Sum.inl d => by
      refine Fin.lastCases ?_ ?_ d
      · simp [Fin.lastCases_last]
      · intro d'; simp [Fin.lastCases_castSucc]
    | Sum.inr (Sum.inl d) => by
      refine Fin.lastCases ?_ ?_ d
      · simp [Fin.lastCases_last]
      · intro d'; simp [Fin.lastCases_castSucc]
    | Sum.inr (Sum.inr d) => by
      refine Fin.lastCases ?_ ?_ d
      · simp [Fin.lastCases_last]
      · intro d'; simp [Fin.lastCases_castSucc]
  right_inv
    | Sum.inl (Sum.inl d') => by simp [Fin.lastCases_castSucc]
    | Sum.inl (Sum.inr (Sum.inl d')) => by simp [Fin.lastCases_castSucc]
    | Sum.inl (Sum.inr (Sum.inr d')) => by simp [Fin.lastCases_castSucc]
    | Sum.inr ⟨0, _⟩ => by simp [Fin.lastCases_last]
    | Sum.inr ⟨1, _⟩ => by simp [Fin.lastCases_last]
    | Sum.inr ⟨2, _⟩ => by simp [Fin.lastCases_last]

/-- Block-diagonal synthetic-division row transformation on `CoeffSlot (k + 1)`, with rows
indexed by `CoeffSlot k ⊕ Fin 3` and columns by `CoeffSlot (k + 1)`. -/
def rowTransform (k : ℕ) {R : Type*} [CommRing R] (ρ : R) :
    Matrix (CoeffSlot k ⊕ Fin 3) (CoeffSlot (k + 1)) R :=
  fun r c =>
    match r, c with
    | Sum.inl (Sum.inl i), Sum.inl j => synthDivMat (6 + k) ρ i.castSucc j
    | Sum.inl (Sum.inr (Sum.inl i)), Sum.inr (Sum.inl j) => synthDivMat (4 + k) ρ i.castSucc j
    | Sum.inl (Sum.inr (Sum.inr i)), Sum.inr (Sum.inr j) => synthDivMat (4 + k) ρ i.castSucc j
    | Sum.inr ⟨0, _⟩, Sum.inl j => synthDivMat (6 + k) ρ (Fin.last (6 + k)) j
    | Sum.inr ⟨1, _⟩, Sum.inr (Sum.inl j) => synthDivMat (4 + k) ρ (Fin.last (4 + k)) j
    | Sum.inr ⟨2, _⟩, Sum.inr (Sum.inr j) => synthDivMat (4 + k) ρ (Fin.last (4 + k)) j
    | _, _ => 0

lemma rowTransform_det_isUnit (k : ℕ) {R : Type*} [CommRing R] (ρ : R) :
    IsUnit ((rowTransform k ρ).submatrix (coeffSlotSplit k) id).det := by
  have hblock : (rowTransform k ρ).submatrix (coeffSlotSplit k) id =
      Matrix.fromBlocks (synthDivMat (6 + k) ρ) 0 0
        (Matrix.fromBlocks (synthDivMat (4 + k) ρ) 0 0 (synthDivMat (4 + k) ρ)) := by
    ext r c
    rcases r with d | (d | d) <;> rcases c with j | (j | j)
    · refine Fin.lastCases ?_ ?_ d
      · simp only [Matrix.submatrix_apply, coeffSlotSplit, Equiv.coe_fn_mk, Fin.lastCases_last,
          Matrix.fromBlocks_apply₁₁]; rfl
      · intro d'; simp [rowTransform, coeffSlotSplit, Fin.lastCases_castSucc]
    · refine Fin.lastCases ?_ ?_ d <;> simp [rowTransform, coeffSlotSplit]
    · refine Fin.lastCases ?_ ?_ d <;> simp [rowTransform, coeffSlotSplit]
    · refine Fin.lastCases ?_ ?_ d <;> simp [rowTransform, coeffSlotSplit]
    · refine Fin.lastCases ?_ ?_ d
      · simp only [Matrix.submatrix_apply, coeffSlotSplit, Equiv.coe_fn_mk, Fin.lastCases_last,
          Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₁₁]; rfl
      · intro d'; simp [rowTransform, coeffSlotSplit, Fin.lastCases_castSucc]
    · refine Fin.lastCases ?_ ?_ d <;> simp [rowTransform, coeffSlotSplit]
    · refine Fin.lastCases ?_ ?_ d <;> simp [rowTransform, coeffSlotSplit]
    · refine Fin.lastCases ?_ ?_ d <;> simp [rowTransform, coeffSlotSplit]
    · refine Fin.lastCases ?_ ?_ d
      · simp only [Matrix.submatrix_apply, coeffSlotSplit, Equiv.coe_fn_mk, Fin.lastCases_last,
          Matrix.fromBlocks_apply₂₂]; rfl
      · intro d'; simp [rowTransform, coeffSlotSplit, Fin.lastCases_castSucc]
  rw [hblock, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₂₁,
    synthDivMat_det, synthDivMat_det]
  exact ((isUnit_one.neg.pow _).mul ((isUnit_one.neg.pow _).mul (isUnit_one.neg.pow _)))

/-- Specialization `α_last = β_last = 0` on parent parameters, keeping `ρ_last = Sum.inr ()`. -/
noncomputable def specAB (k : ℕ) :
    MvPolynomial (ParentParam (k + 1)) ℚ →+* MvPolynomial (ParentParam k ⊕ Unit) ℚ :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun p =>
    match parentParamSplit k p with
    | Sum.inl oldP => MvPolynomial.X (Sum.inl oldP)
    | Sum.inr ⟨2, _⟩ => MvPolynomial.X (Sum.inr ())
    | Sum.inr _ => 0)

/-- Specialization `α_last = β_last = 0` on deleted parameters, keeping `ρ_last = Sum.inr ()`. -/
noncomputable def specABDel (k : ℕ) :
    MvPolynomial (DeletedParam (k + 1)) ℚ →+* MvPolynomial (DeletedParam k ⊕ Unit) ℚ :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun p =>
    match deletedParamSplit k p with
    | Sum.inl oldP => MvPolynomial.X (Sum.inl oldP)
    | Sum.inr ⟨2, _⟩ => MvPolynomial.X (Sum.inr ())
    | Sum.inr _ => 0)

/-- Lift a single-variable directional evaluation `φ(f) + ε ∂_p f` to `DualNumber R` for any
ring homomorphism `φ : MvPolynomial σ ℚ →+* R`. -/
noncomputable def pderivDualHom {σ : Type*} [DecidableEq σ] {R : Type*} [CommRing R]
    (φ : MvPolynomial σ ℚ →+* R) (p : σ) :
    MvPolynomial σ ℚ →+* DualNumber R :=
  MvPolynomial.eval₂Hom ((TrivSqZeroExt.inlHom R R).comp (φ.comp MvPolynomial.C))
    (fun q => TrivSqZeroExt.inl (φ (MvPolynomial.X q)) +
      if q = p then TrivSqZeroExt.inr 1 else 0)

lemma pderivDualHom_fst_snd {σ : Type*} [DecidableEq σ] {R : Type*} [CommRing R]
    (φ : MvPolynomial σ ℚ →+* R) (p : σ) (f : MvPolynomial σ ℚ) :
    (pderivDualHom φ p f).fst = φ f ∧
    (pderivDualHom φ p f).snd = φ (MvPolynomial.pderiv p f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp [pderivDualHom, MvPolynomial.pderiv_C]
  | add f g hf hg =>
    simp [map_add, hf.1, hf.2, hg.1, hg.2]
  | mul_X f q hf =>
    simp only [map_mul, pderivDualHom, MvPolynomial.eval₂Hom_X', TrivSqZeroExt.fst_mul,
      TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_add,
      TrivSqZeroExt.snd_inl, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, map_add,
      smul_eq_mul, op_smul_eq_mul] at hf ⊢
    constructor
    · rw [hf.1]; split_ifs <;> simp
    · rw [hf.1, hf.2]
      by_cases hqp : q = p
      · subst hqp; simp [Pi.single_eq_same, add_comm]
      · simp [hqp, Pi.single_eq_of_ne (Ne.symm hqp)]

/-- Degree-zero tail of `∂_p D_{k+1}` (vanishes at `d ≥ 6 + k + 1`) and `∂_p N_{j, k+1}`
(vanishes at `d ≥ 4 + k + 1`) over any ring homomorphism `φ`. -/
lemma parentCoeff_pderiv_high_zero {k : ℕ} {R : Type*} [CommRing R]
    (atts : Fin (k + 1) → Attachment) (hvalid : ∀ w, IsValidAttachment (atts w))
    (φ : MvPolynomial (ParentParam (k + 1)) ℚ →+* R) (p : ParentParam (k + 1)) :
    let Aε := (parentMatrix atts MvPolynomial.X).map (pderivDualHom φ p)
    (∀ d : ℕ, 6 + k + 1 ≤ d → ((denomPoly Aε).coeff d).snd = 0) ∧
    (∀ d : ℕ, 4 + k + 1 ≤ d → ((numerPoly Aε (liftBase (k + 1) 2) (liftBase (k + 1) 0)).coeff d).snd = 0) ∧
    (∀ d : ℕ, 4 + k + 1 ≤ d → ((numerPoly Aε (liftBase (k + 1) 2) (liftBase (k + 1) 4)).coeff d).snd = 0) := by
  intro Aε
  have hc1 := strong_connectivity_and_polynomial_degrees atts hvalid
  have hD_monic : (denomPoly (parentMatrix atts MvPolynomial.X)).Monic := hc1.2.2.2.2.2.2.2.1
  have hD_deg : (denomPoly (parentMatrix atts MvPolynomial.X)).natDegree = 6 + (k + 1) :=
    hc1.2.2.2.2.2.2.2.2.1
  have hNU_hi := hc1.2.2.2.2.2.2.2.2.2.1
  have hNV_hi := hc1.2.2.2.2.2.2.2.2.2.2
  have hchar : (Polynomial.mapRingHom (pderivDualHom φ p)).mapMatrix
      (charPolyMatrix (parentMatrix atts MvPolynomial.X)) = charPolyMatrix Aε := by
    apply Matrix.ext; intro a b
    simp only [charPolyMatrix, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply,
      Matrix.diagonal_apply, Polynomial.coe_mapRingHom, Polynomial.map_sub, Polynomial.map_C, Aε]
    split_ifs <;> simp
  have hD_map : (denomPoly (parentMatrix atts MvPolynomial.X)).map (pderivDualHom φ p) =
      denomPoly Aε := by
    rw [denomPoly, denomPoly, ← hchar, ← RingHom.map_det]; rfl
  have hNU_map : (numerPoly (parentMatrix atts MvPolynomial.X) (liftBase (k + 1) 2) (liftBase (k + 1) 0)).map
      (pderivDualHom φ p) = numerPoly Aε (liftBase (k + 1) 2) (liftBase (k + 1) 0) := by
    rw [numerPoly, numerPoly, ← hchar, ← RingHom.map_adjugate]; rfl
  have hNV_map : (numerPoly (parentMatrix atts MvPolynomial.X) (liftBase (k + 1) 2) (liftBase (k + 1) 4)).map
      (pderivDualHom φ p) = numerPoly Aε (liftBase (k + 1) 2) (liftBase (k + 1) 4) := by
    rw [numerPoly, numerPoly, ← hchar, ← RingHom.map_adjugate]; rfl
  refine ⟨?_, ?_, ?_⟩
  · intro d hd
    rw [← hD_map, Polynomial.coeff_map, (pderivDualHom_fst_snd φ p _).2]
    by_cases heq : d = 6 + (k + 1)
    · subst heq
      have hlc : (denomPoly (parentMatrix atts (MvPolynomial.X : ParentParam (k + 1) →
          MvPolynomial (ParentParam (k + 1)) ℚ))).coeff (6 + (k + 1)) = 1 := by
        simpa [Polynomial.leadingCoeff, hD_deg] using hD_monic.leadingCoeff
      rw [hlc, (MvPolynomial.pderiv p).map_one_eq_zero, map_zero φ]
    · have hgt : (denomPoly (parentMatrix atts (MvPolynomial.X : ParentParam (k + 1) →
          MvPolynomial (ParentParam (k + 1)) ℚ))).natDegree < d := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, (MvPolynomial.pderiv p).map_zero, map_zero φ]
  · intro d hd
    rw [← hNU_map, Polynomial.coeff_map, (pderivDualHom_fst_snd φ p _).2,
      hNU_hi d (by omega), (MvPolynomial.pderiv p).map_zero, map_zero φ]
  · intro d hd
    rw [← hNV_map, Polynomial.coeff_map, (pderivDualHom_fst_snd φ p _).2,
      hNV_hi d (by omega), (MvPolynomial.pderiv p).map_zero, map_zero φ]

/-- Helper: extract the `.snd` polynomial of `Polynomial (DualNumber R)` as `Polynomial R`. -/
noncomputable def sndPoly {R : Type*} [CommRing R] (f : Polynomial (DualNumber R)) : Polynomial R :=
  f.sum (fun n c => Polynomial.monomial n c.snd)

lemma sndPoly_coeff {R : Type*} [CommRing R] (f : Polynomial (DualNumber R)) (n : ℕ) :
    (sndPoly f).coeff n = (f.coeff n).snd := by
  unfold sndPoly Polynomial.sum
  rw [Polynomial.finset_sum_coeff]
  by_cases hn : n ∈ f.support
  · rw [Finset.sum_eq_single n]
    · simp [Polynomial.coeff_monomial]
    · intro k _ hkn; simp [Polynomial.coeff_monomial, hkn]
    · intro h; exact (h hn).elim
  · rw [Finset.sum_eq_zero]
    · simp only [Polynomial.mem_support_iff, not_not] at hn
      rw [hn]; rfl
    · intro k hk
      have hkn : k ≠ n := fun h => hn (h ▸ hk)
      simp [Polynomial.coeff_monomial, hkn]

lemma sndPoly_eval {R : Type*} [CommRing R] (f : Polynomial (DualNumber R)) (x : R) :
    (sndPoly f).eval x = (f.eval (TrivSqZeroExt.inl x)).snd := by
  unfold sndPoly
  rw [Polynomial.sum, Polynomial.eval_finset_sum, Polynomial.eval_eq_sum, Polynomial.sum,
    TrivSqZeroExt.snd_sum]
  apply Finset.sum_congr rfl; intro n _
  rw [Polynomial.eval_monomial]
  have hinl : (TrivSqZeroExt.inl x : DualNumber R) ^ n = TrivSqZeroExt.inl (x ^ n) := by
    change (TrivSqZeroExt.inlHom R R x) ^ n = TrivSqZeroExt.inlHom R R (x ^ n)
    exact (map_pow (TrivSqZeroExt.inlHom R R) x n).symm
  rw [hinl, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl,
    smul_eq_mul, op_smul_eq_mul, mul_zero, zero_add]

/-- Explicit description of `parentMatrix atts` on `k + 1` vertices when `α_last = β_last = 0`:
block upper-triangular with top-left `parentMatrix atts'`, top-right column `ρ_last • e_v`,
bottom row `0` except `-ρ_last` at `(last, last)`. -/
lemma parentMatrix_succ_zeroAB {k : ℕ} {R : Type*} [CommRing R]
    (atts : Fin (k + 1) → Attachment) (rates : ParentParam (k + 1) → R)
    (hα : rates (Sum.inr (Fin.last k, 0)) = 0)
    (hβ : rates (Sum.inr (Fin.last k, 1)) = 0) :
    let atts' : Fin k → Attachment := fun w => atts w.castSucc
    let rates' : ParentParam k → R := fun p => rates ((parentParamSplit k).symm (Sum.inl p))
    let ρ : R := rates (Sum.inr (Fin.last k, 2))
    let v : Fin (6 + k) := liftBase k (retVertex (atts (Fin.last k)).retIsV)
    (∀ i j : Fin (6 + k),
      parentMatrix atts rates i.castSucc j.castSucc = parentMatrix atts' rates' i j) ∧
    (∀ i : Fin (6 + k),
      parentMatrix atts rates i.castSucc (Fin.last (6 + k)) = if i = v then ρ else 0) ∧
    (∀ j : Fin (6 + k),
      parentMatrix atts rates (Fin.last (6 + k)) j.castSucc = 0) ∧
    parentMatrix atts rates (Fin.last (6 + k)) (Fin.last (6 + k)) = -ρ := by
  intro atts' rates' ρ v
  have hedge_old : ∀ u w : Fin (6 + k),
      parentEdgeRate atts rates u.castSucc w.castSucc = parentEdgeRate atts' rates' u w := by
    intro u w
    unfold parentEdgeRate
    have hbase : (∑ e : Fin 12,
        if u.castSucc = liftBase (k + 1) (baseSurvivingEdge e).1 ∧
          w.castSucc = liftBase (k + 1) (baseSurvivingEdge e).2
        then rates (Sum.inl e.castSucc.castSucc) else 0) =
        ∑ e : Fin 12,
          if u = liftBase k (baseSurvivingEdge e).1 ∧ w = liftBase k (baseSurvivingEdge e).2
          then rates' (Sum.inl e.castSucc.castSucc) else 0 := by
      apply Finset.sum_congr rfl; intro e _
      have hu : u.castSucc = liftBase (k + 1) (baseSurvivingEdge e).1 ↔
          u = liftBase k (baseSurvivingEdge e).1 := by simp [Fin.ext_iff, liftBase]
      have hw : w.castSucc = liftBase (k + 1) (baseSurvivingEdge e).2 ↔
          w = liftBase k (baseSurvivingEdge e).2 := by simp [Fin.ext_iff, liftBase]
      simp [hu, hw, rates', parentParamSplit]
    have ht : (if u.castSucc = liftBase (k + 1) 0 ∧ w.castSucc = liftBase (k + 1) 5
        then rates (Sum.inl 13) else 0) =
        if u = liftBase k 0 ∧ w = liftBase k 5 then rates' (Sum.inl 13) else 0 := by
      have hu : u.castSucc = liftBase (k + 1) 0 ↔ u = liftBase k 0 :=
        ⟨fun h => Fin.ext (by simpa [liftBase] using congrArg Fin.val h),
         fun h => Fin.ext (by simpa [liftBase] using congrArg Fin.val h)⟩
      have hw : w.castSucc = liftBase (k + 1) 5 ↔ w = liftBase k 5 :=
        ⟨fun h => Fin.ext (by simpa [liftBase] using congrArg Fin.val h),
         fun h => Fin.ext (by simpa [liftBase] using congrArg Fin.val h)⟩
      simp [hu, hw, rates', parentParamSplit]
    have hextra : (∑ x : Fin (k + 1),
        ((if u.castSucc = liftBase (k + 1) (atts x).src1 ∧ w.castSucc = extraVertex (k + 1) x
          then rates (Sum.inr (x, 0)) else 0) +
         (if u.castSucc = liftBase (k + 1) (atts x).src2 ∧ w.castSucc = extraVertex (k + 1) x
          then rates (Sum.inr (x, 1)) else 0) +
         (if u.castSucc = extraVertex (k + 1) x ∧
            w.castSucc = liftBase (k + 1) (retVertex (atts x).retIsV)
          then rates (Sum.inr (x, 2)) else 0))) =
        ∑ x : Fin k,
          ((if u = liftBase k (atts' x).src1 ∧ w = extraVertex k x
            then rates' (Sum.inr (x, 0)) else 0) +
           (if u = liftBase k (atts' x).src2 ∧ w = extraVertex k x
            then rates' (Sum.inr (x, 1)) else 0) +
           (if u = extraVertex k x ∧ w = liftBase k (retVertex (atts' x).retIsV)
            then rates' (Sum.inr (x, 2)) else 0)) := by
      rw [Fin.sum_univ_castSucc]
      have hlast : ((if u.castSucc = liftBase (k + 1) (atts (Fin.last k)).src1 ∧
            w.castSucc = extraVertex (k + 1) (Fin.last k)
            then rates (Sum.inr (Fin.last k, 0)) else 0) +
           (if u.castSucc = liftBase (k + 1) (atts (Fin.last k)).src2 ∧
            w.castSucc = extraVertex (k + 1) (Fin.last k)
            then rates (Sum.inr (Fin.last k, 1)) else 0) +
           (if u.castSucc = extraVertex (k + 1) (Fin.last k) ∧
            w.castSucc = liftBase (k + 1) (retVertex (atts (Fin.last k)).retIsV)
            then rates (Sum.inr (Fin.last k, 2)) else 0)) = 0 := by
        have hne : ∀ z : Fin (6 + k), z.castSucc ≠ extraVertex (k + 1) (Fin.last k) := by
          intro z h; have := congrArg Fin.val h; simp [extraVertex] at this; omega
        simp only [hne u, hne w, and_false, false_and, ↓reduceIte, add_zero]
      rw [hlast, add_zero]
      apply Finset.sum_congr rfl; intro x _
      have hu1 : u.castSucc = liftBase (k + 1) (atts x.castSucc).src1 ↔
          u = liftBase k (atts' x).src1 := by simp [Fin.ext_iff, liftBase, atts']
      have hu2 : u.castSucc = liftBase (k + 1) (atts x.castSucc).src2 ↔
          u = liftBase k (atts' x).src2 := by simp [Fin.ext_iff, liftBase, atts']
      have hw : w.castSucc = extraVertex (k + 1) x.castSucc ↔
          w = extraVertex k x := by simp [Fin.ext_iff, extraVertex]
      have hu3 : u.castSucc = extraVertex (k + 1) x.castSucc ↔
          u = extraVertex k x := by simp [Fin.ext_iff, extraVertex]
      have hw3 : w.castSucc = liftBase (k + 1) (retVertex (atts x.castSucc).retIsV) ↔
          w = liftBase k (retVertex (atts' x).retIsV) := by simp [Fin.ext_iff, liftBase, atts']
      simp [hu1, hu2, hw, hu3, hw3, rates', parentParamSplit]
    rw [hbase, ht, hextra]
  have hedge_to_last : ∀ u : Fin (6 + k),
      parentEdgeRate atts rates u.castSucc (Fin.last (6 + k)) = 0 := by
    intro u
    unfold parentEdgeRate
    have hlast_ne_base : ∀ a : Fin 6, Fin.last (6 + k) ≠ liftBase (k + 1) a := by
      intro a h; have := congrArg Fin.val h; simp [liftBase] at this; omega
    have hb : (∑ e : Fin 12,
        if u.castSucc = liftBase (k + 1) (baseSurvivingEdge e).1 ∧
          Fin.last (6 + k) = liftBase (k + 1) (baseSurvivingEdge e).2
        then rates (Sum.inl e.castSucc.castSucc) else 0) = 0 :=
      Finset.sum_eq_zero (fun e _ => by simp [hlast_ne_base])
    have ht : (if u.castSucc = liftBase (k + 1) 0 ∧ Fin.last (6 + k) = liftBase (k + 1) 5
        then rates (Sum.inl 13) else 0) = 0 := by simp [hlast_ne_base]
    have he : (∑ x : Fin (k + 1),
        ((if u.castSucc = liftBase (k + 1) (atts x).src1 ∧ Fin.last (6 + k) = extraVertex (k + 1) x
          then rates (Sum.inr (x, 0)) else 0) +
         (if u.castSucc = liftBase (k + 1) (atts x).src2 ∧ Fin.last (6 + k) = extraVertex (k + 1) x
          then rates (Sum.inr (x, 1)) else 0) +
         (if u.castSucc = extraVertex (k + 1) x ∧
            Fin.last (6 + k) = liftBase (k + 1) (retVertex (atts x).retIsV)
          then rates (Sum.inr (x, 2)) else 0))) = 0 := by
      rw [Fin.sum_univ_castSucc]
      have h1 : (∑ x : Fin k,
          ((if u.castSucc = liftBase (k + 1) (atts x.castSucc).src1 ∧
              Fin.last (6 + k) = extraVertex (k + 1) x.castSucc
            then rates (Sum.inr (x.castSucc, 0)) else 0) +
           (if u.castSucc = liftBase (k + 1) (atts x.castSucc).src2 ∧
              Fin.last (6 + k) = extraVertex (k + 1) x.castSucc
            then rates (Sum.inr (x.castSucc, 1)) else 0) +
           (if u.castSucc = extraVertex (k + 1) x.castSucc ∧
              Fin.last (6 + k) = liftBase (k + 1) (retVertex (atts x.castSucc).retIsV)
            then rates (Sum.inr (x.castSucc, 2)) else 0))) = 0 := by
        apply Finset.sum_eq_zero; intro x _
        have hne : Fin.last (6 + k) ≠ extraVertex (k + 1) x.castSucc := by
          intro h; have := congrArg Fin.val h; simp [extraVertex] at this; omega
        simp [hne, hlast_ne_base]
      rw [h1, zero_add, hα, hβ]
      simp [hlast_ne_base]
    rw [hb, ht, he, add_zero, add_zero]
  have hedge_from_last : ∀ i : Fin (6 + k),
      parentEdgeRate atts rates (Fin.last (6 + k)) i.castSucc = if i = v then ρ else 0 := by
    intro i
    unfold parentEdgeRate
    have hlast_ne_base : ∀ a : Fin 6, Fin.last (6 + k) ≠ liftBase (k + 1) a := by
      intro a h; have := congrArg Fin.val h; simp [liftBase] at this; omega
    have hb : (∑ e : Fin 12,
        if Fin.last (6 + k) = liftBase (k + 1) (baseSurvivingEdge e).1 ∧
          i.castSucc = liftBase (k + 1) (baseSurvivingEdge e).2
        then rates (Sum.inl e.castSucc.castSucc) else 0) = 0 :=
      Finset.sum_eq_zero (fun e _ => by simp [hlast_ne_base])
    have ht : (if Fin.last (6 + k) = liftBase (k + 1) 0 ∧ i.castSucc = liftBase (k + 1) 5
        then rates (Sum.inl 13) else 0) = 0 := by simp [hlast_ne_base]
    have he : (∑ x : Fin (k + 1),
        ((if Fin.last (6 + k) = liftBase (k + 1) (atts x).src1 ∧ i.castSucc = extraVertex (k + 1) x
          then rates (Sum.inr (x, 0)) else 0) +
         (if Fin.last (6 + k) = liftBase (k + 1) (atts x).src2 ∧ i.castSucc = extraVertex (k + 1) x
          then rates (Sum.inr (x, 1)) else 0) +
         (if Fin.last (6 + k) = extraVertex (k + 1) x ∧
            i.castSucc = liftBase (k + 1) (retVertex (atts x).retIsV)
          then rates (Sum.inr (x, 2)) else 0))) = if i = v then ρ else 0 := by
      rw [Fin.sum_univ_castSucc]
      have h1 : (∑ x : Fin k,
          ((if Fin.last (6 + k) = liftBase (k + 1) (atts x.castSucc).src1 ∧
              i.castSucc = extraVertex (k + 1) x.castSucc
            then rates (Sum.inr (x.castSucc, 0)) else 0) +
           (if Fin.last (6 + k) = liftBase (k + 1) (atts x.castSucc).src2 ∧
              i.castSucc = extraVertex (k + 1) x.castSucc
            then rates (Sum.inr (x.castSucc, 1)) else 0) +
           (if Fin.last (6 + k) = extraVertex (k + 1) x.castSucc ∧
              i.castSucc = liftBase (k + 1) (retVertex (atts x.castSucc).retIsV)
            then rates (Sum.inr (x.castSucc, 2)) else 0))) = 0 := by
        apply Finset.sum_eq_zero; intro x _
        have hne : Fin.last (6 + k) ≠ extraVertex (k + 1) x.castSucc := by
          intro h; have := congrArg Fin.val h; simp [extraVertex] at this; omega
        simp [hne, hlast_ne_base]
      rw [h1, zero_add]
      have heq_last : Fin.last (6 + k) = extraVertex (k + 1) (Fin.last k) :=
        Fin.ext (by simp [extraVertex])
      have hi_iff : i.castSucc = liftBase (k + 1) (retVertex (atts (Fin.last k)).retIsV) ↔ i = v := by
        simp [Fin.ext_iff, liftBase, v]
      have hcond : (Fin.last (6 + k) = extraVertex (k + 1) (Fin.last k) ∧
          i.castSucc = liftBase (k + 1) (retVertex (atts (Fin.last k)).retIsV)) ↔ i = v := by
        simp [heq_last, hi_iff]
      rw [if_neg (fun h => hlast_ne_base _ h.1), if_neg (fun h => hlast_ne_base _ h.1),
        zero_add, zero_add]
      simp only [hcond, ρ]
    rw [hb, ht, he, zero_add, zero_add]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    simp only [parentMatrix, compartmentMatrix, Fin.castSucc_inj]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, if_pos rfl]
      have hleak : parentLeakRate rates i.castSucc = parentLeakRate rates' i := by
        have h5 : i.castSucc = liftBase (k + 1) 5 ↔ i = liftBase k 5 :=
          ⟨fun h => Fin.ext (by simpa [liftBase] using congrArg Fin.val h),
           fun h => Fin.ext (by simpa [liftBase] using congrArg Fin.val h)⟩
        simp [parentLeakRate, h5, rates', parentParamSplit]
      rw [hleak]
      congr 1
      change ∑ l ∈ (Finset.univ : Finset (Fin (6 + k + 1))).erase i.castSucc,
          parentEdgeRate atts rates i.castSucc l =
        ∑ l ∈ Finset.univ.erase i, parentEdgeRate atts' rates' i l
      have hlast_mem : Fin.last (6 + k) ∈ (Finset.univ : Finset (Fin (6 + k + 1))).erase i.castSucc :=
        Finset.mem_erase.mpr ⟨(Fin.castSucc_ne_last i).symm, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ hlast_mem, hedge_to_last i, zero_add]
      symm
      refine Finset.sum_nbij Fin.castSucc ?_ ?_ ?_ ?_
      · intro l hl
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hl ⊢
        exact ⟨Fin.castSucc_ne_last l, fun h => hl (Fin.castSucc_injective _ h)⟩
      · intro _ _ _ _ h; exact Fin.castSucc_injective _ h
      · intro l hl
        simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true] at hl
        obtain ⟨l', rfl⟩ := Fin.exists_castSucc_eq.mpr hl.1
        exact ⟨l', Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨fun h => hl.2 (congrArg Fin.castSucc h), Finset.mem_univ _⟩), rfl⟩
      · intro l _; exact (hedge_old i l).symm
    · rw [if_neg hij, if_neg hij, hedge_old j i]
  · intro i
    simp only [parentMatrix, compartmentMatrix, if_neg (Fin.castSucc_ne_last i)]
    exact hedge_from_last i
  · intro j
    simp only [parentMatrix, compartmentMatrix, if_neg (Fin.castSucc_ne_last j).symm]
    exact hedge_to_last j
  · simp only [parentMatrix, compartmentMatrix, ↓reduceIte]
    have hleak : parentLeakRate rates (Fin.last (6 + k)) = 0 := by
      have : (Fin.last (6 + k) : Fin (6 + (k + 1))) ≠ liftBase (k + 1) 5 := by
        intro h; have := congrArg Fin.val h; simp [liftBase] at this; omega
      rw [parentLeakRate, if_neg this]
    rw [hleak, neg_zero, zero_sub]
    have hsum : ∑ l ∈ (Finset.univ : Finset (Fin (6 + k + 1))).erase (Fin.last (6 + k)),
        parentEdgeRate atts rates (Fin.last (6 + k)) l = ρ := by
      have hv_mem : v.castSucc ∈ (Finset.univ : Finset (Fin (6 + k + 1))).erase (Fin.last (6 + k)) :=
        Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last v, Finset.mem_univ _⟩
      rw [Finset.sum_eq_single v.castSucc]
      · rw [hedge_from_last v, if_pos rfl]
      · intro l hl hlv
        obtain ⟨l', rfl⟩ := Fin.exists_castSucc_eq.mpr (Finset.ne_of_mem_erase hl)
        rw [hedge_from_last l', if_neg (fun h => hlv (congrArg Fin.castSucc h))]
      · intro h; exact (h hv_mem).elim
    change -(∑ l ∈ (Finset.univ : Finset (Fin (6 + k + 1))).erase (Fin.last (6 + k)),
        parentEdgeRate atts rates (Fin.last (6 + k)) l) = -ρ
    rw [hsum]

/-- Explicit difference `parentMatrix` when turning on `α_last` (or `β_last`) to `inr 1` over
`DualNumber R`, keeping all other rates in `inl` (with `α_last = β_last = 0` in `inl`). -/
lemma parentMatrix_succ_rank1_dual {k : ℕ} {R : Type*} [CommRing R]
    (atts : Fin (k + 1) → Attachment) (rates : ParentParam (k + 1) → R)
    (hα : rates (Sum.inr (Fin.last k, 0)) = 0)
    (hβ : rates (Sum.inr (Fin.last k, 1)) = 0)
    (isBeta : Bool) :
    let src : Fin (6 + k) := liftBase k (if isBeta then (atts (Fin.last k)).src2 else (atts (Fin.last k)).src1)
    let pNew : ParentParam (k + 1) := Sum.inr (Fin.last k, if isBeta then 1 else 0)
    let ratesε : ParentParam (k + 1) → DualNumber R :=
      fun q => TrivSqZeroExt.inl (rates q) + if q = pNew then TrivSqZeroExt.inr 1 else 0
    let E : Matrix (Fin (6 + k + 1)) (Fin (6 + k + 1)) R :=
      fun i j =>
        if j = src.castSucc then
          if i = src.castSucc then 1
          else if i = Fin.last (6 + k) then -1
          else 0
        else 0
    charPolyMatrix (parentMatrix atts ratesε) =
      (charPolyMatrix (parentMatrix atts rates)).map
        (Polynomial.mapRingHom (TrivSqZeroExt.inlHom R R)) +
      Matrix.of (fun i j => Polynomial.C (TrivSqZeroExt.inr (E i j))) := by
  intro src pNew ratesε E
  -- Note: `charPolyMatrix A = s I - A.map C`, so adding `inr 1` to edge `src → last` changes `A` by
  -- `-E`, hence changes `s I - A` by `+E`!
  have hedge_ε : ∀ u w : Fin (6 + k + 1),
      parentEdgeRate atts ratesε u w =
        TrivSqZeroExt.inl (parentEdgeRate atts rates u w) +
          if u = src.castSucc ∧ w = Fin.last (6 + k) then TrivSqZeroExt.inr 1 else 0 := by
    intro u w
    unfold parentEdgeRate
    have hr_base : ∀ e : Fin 12, ratesε (Sum.inl e.castSucc.castSucc) =
        TrivSqZeroExt.inl (rates (Sum.inl e.castSucc.castSucc)) := by
      intro e; simp [ratesε, pNew]
    have hr_t : ratesε (Sum.inl 13) = TrivSqZeroExt.inl (rates (Sum.inl 13)) := by
      simp [ratesε, pNew]
    have hsum_inl : ∀ {ι : Type} (s : Finset ι) (f : ι → R),
        (TrivSqZeroExt.inl (∑ x ∈ s, f x) : DualNumber R) = ∑ x ∈ s, TrivSqZeroExt.inl (f x) := by
      intro ι s f
      change TrivSqZeroExt.inlHom R R (∑ x ∈ s, f x) = ∑ x ∈ s, TrivSqZeroExt.inlHom R R (f x)
      exact map_sum (TrivSqZeroExt.inlHom R R) f s
    have h1 : (∑ e : Fin 12,
        if u = liftBase (k + 1) (baseSurvivingEdge e).1 ∧ w = liftBase (k + 1) (baseSurvivingEdge e).2
        then ratesε (Sum.inl e.castSucc.castSucc) else 0) =
        TrivSqZeroExt.inl (∑ e : Fin 12,
          if u = liftBase (k + 1) (baseSurvivingEdge e).1 ∧ w = liftBase (k + 1) (baseSurvivingEdge e).2
          then rates (Sum.inl e.castSucc.castSucc) else 0) := by
      rw [hsum_inl]; apply Finset.sum_congr rfl; intro e _
      rw [hr_base]; split_ifs <;> simp
    have h2 : (if u = liftBase (k + 1) 0 ∧ w = liftBase (k + 1) 5 then ratesε (Sum.inl 13) else 0) =
        TrivSqZeroExt.inl (if u = liftBase (k + 1) 0 ∧ w = liftBase (k + 1) 5
          then rates (Sum.inl 13) else 0) := by
      rw [hr_t]; split_ifs <;> simp
    have h3 : (∑ x : Fin (k + 1),
        ((if u = liftBase (k + 1) (atts x).src1 ∧ w = extraVertex (k + 1) x
          then ratesε (Sum.inr (x, 0)) else 0) +
         (if u = liftBase (k + 1) (atts x).src2 ∧ w = extraVertex (k + 1) x
          then ratesε (Sum.inr (x, 1)) else 0) +
         (if u = extraVertex (k + 1) x ∧ w = liftBase (k + 1) (retVertex (atts x).retIsV)
          then ratesε (Sum.inr (x, 2)) else 0))) =
        TrivSqZeroExt.inl (∑ x : Fin (k + 1),
          ((if u = liftBase (k + 1) (atts x).src1 ∧ w = extraVertex (k + 1) x
            then rates (Sum.inr (x, 0)) else 0) +
           (if u = liftBase (k + 1) (atts x).src2 ∧ w = extraVertex (k + 1) x
            then rates (Sum.inr (x, 1)) else 0) +
           (if u = extraVertex (k + 1) x ∧ w = liftBase (k + 1) (retVertex (atts x).retIsV)
            then rates (Sum.inr (x, 2)) else 0))) +
        if u = src.castSucc ∧ w = Fin.last (6 + k) then TrivSqZeroExt.inr 1 else 0 := by
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, TrivSqZeroExt.inl_add]
      have hcast : (∑ x : Fin k,
          ((if u = liftBase (k + 1) (atts x.castSucc).src1 ∧ w = extraVertex (k + 1) x.castSucc
            then ratesε (Sum.inr (x.castSucc, 0)) else 0) +
           (if u = liftBase (k + 1) (atts x.castSucc).src2 ∧ w = extraVertex (k + 1) x.castSucc
            then ratesε (Sum.inr (x.castSucc, 1)) else 0) +
           (if u = extraVertex (k + 1) x.castSucc ∧
              w = liftBase (k + 1) (retVertex (atts x.castSucc).retIsV)
            then ratesε (Sum.inr (x.castSucc, 2)) else 0))) =
          TrivSqZeroExt.inl (∑ x : Fin k,
            ((if u = liftBase (k + 1) (atts x.castSucc).src1 ∧ w = extraVertex (k + 1) x.castSucc
              then rates (Sum.inr (x.castSucc, 0)) else 0) +
             (if u = liftBase (k + 1) (atts x.castSucc).src2 ∧ w = extraVertex (k + 1) x.castSucc
              then rates (Sum.inr (x.castSucc, 1)) else 0) +
             (if u = extraVertex (k + 1) x.castSucc ∧
                w = liftBase (k + 1) (retVertex (atts x.castSucc).retIsV)
              then rates (Sum.inr (x.castSucc, 2)) else 0))) := by
        rw [hsum_inl]; apply Finset.sum_congr rfl; intro x _
        have hne : ∀ c : Fin 3, (Sum.inr (x.castSucc, c) : ParentParam (k + 1)) ≠ pNew := by
          intro c h
          have hx : x.castSucc = Fin.last k := congrArg (fun p => match p with | Sum.inr y => y.1 | _ => Fin.last k) h
          exact Fin.castSucc_ne_last x hx
        simp only [ratesε, hne 0, hne 1, hne 2, ↓reduceIte, add_zero]
        split_ifs <;> simp
      rw [add_assoc (TrivSqZeroExt.inl _)]
      refine congrArg₂ (· + ·) hcast ?_
      have hne2 : (Sum.inr (Fin.last k, 2) : ParentParam (k + 1)) ≠ pNew := by
        cases isBeta <;> simp [pNew]
      have hsrc1 : liftBase (k + 1) (atts (Fin.last k)).src1 =
          (liftBase k (atts (Fin.last k)).src1).castSucc := Fin.ext rfl
      have hsrc2 : liftBase (k + 1) (atts (Fin.last k)).src2 =
          (liftBase k (atts (Fin.last k)).src2).castSucc := Fin.ext rfl
      have hextra_last : extraVertex (k + 1) (Fin.last k) = Fin.last (6 + k) :=
        Fin.ext (by simp [extraVertex])
      have hr2 : ratesε (Sum.inr (Fin.last k, 2)) =
          TrivSqZeroExt.inl (rates (Sum.inr (Fin.last k, 2))) := by
        simp [ratesε, hne2]
      cases isBeta
      · have hr0 : ratesε (Sum.inr (Fin.last k, 0)) = TrivSqZeroExt.inr 1 := by simp [ratesε, pNew, hα]
        have hr1 : ratesε (Sum.inr (Fin.last k, 1)) = 0 := by simp [ratesε, pNew, hβ]
        simp only [hr0, hr1, hr2, hα, hβ, hsrc1, hsrc2, hextra_last, src, Bool.false_eq_true, ↓reduceIte]
        apply TrivSqZeroExt.ext <;> (split_ifs <;> simp [add_comm])
      · have hr0 : ratesε (Sum.inr (Fin.last k, 0)) = 0 := by simp [ratesε, pNew, hα]
        have hr1 : ratesε (Sum.inr (Fin.last k, 1)) = TrivSqZeroExt.inr 1 := by simp [ratesε, pNew, hβ]
        simp only [hr0, hr1, hr2, hα, hβ, hsrc1, hsrc2, hextra_last, src, ↓reduceIte]
        apply TrivSqZeroExt.ext <;> (split_ifs <;> simp [add_comm])
    rw [h1, h2, h3]
    simp only [TrivSqZeroExt.inl_add]
    ring
  have hleak_ε : ∀ j : Fin (6 + k + 1),
      parentLeakRate ratesε j = TrivSqZeroExt.inl (parentLeakRate rates j) := by
    intro j
    have hne : (Sum.inl 12 : ParentParam (k + 1)) ≠ pNew := by simp [pNew]
    simp only [parentLeakRate, ratesε, hne, ↓reduceIte, add_zero]
    split_ifs <;> simp
  have hmat_ε : ∀ i j : Fin (6 + k + 1),
      parentMatrix atts ratesε i j =
        TrivSqZeroExt.inl (parentMatrix atts rates i j) - TrivSqZeroExt.inr (E i j) := by
    intro i j
    simp only [parentMatrix, compartmentMatrix, hleak_ε, E]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, if_pos rfl]
      simp_rw [hedge_ε]
      rw [Finset.sum_add_distrib]
      have hsum_inl : ∑ l ∈ (Finset.univ : Finset (Fin (6 + (k + 1)))).erase i,
            (TrivSqZeroExt.inl (parentEdgeRate atts rates i l) : DualNumber R) =
          TrivSqZeroExt.inl (∑ l ∈ (Finset.univ : Finset (Fin (6 + (k + 1)))).erase i,
            parentEdgeRate atts rates i l) := by
        change ∑ l ∈ (Finset.univ : Finset (Fin (6 + (k + 1)))).erase i, TrivSqZeroExt.inlHom R R _ =
          TrivSqZeroExt.inlHom R R _
        exact (map_sum (TrivSqZeroExt.inlHom R R) _ _).symm
      rw [hsum_inl]
      by_cases his : i = src.castSucc
      · subst his
        have hlast_mem : (Fin.last (6 + k) : Fin (6 + (k + 1))) ∈
            (Finset.univ : Finset (Fin (6 + (k + 1)))).erase src.castSucc :=
          Finset.mem_erase.mpr ⟨(Fin.castSucc_ne_last src).symm, Finset.mem_univ _⟩
        have hsum_inr : ∑ l ∈ (Finset.univ : Finset (Fin (6 + (k + 1)))).erase src.castSucc,
            (if src.castSucc = src.castSucc ∧ l = Fin.last (6 + k)
              then (TrivSqZeroExt.inr (1 : R) : DualNumber R) else 0) =
            TrivSqZeroExt.inr 1 := by
          trans (if src.castSucc = src.castSucc ∧ (Fin.last (6 + k) : Fin (6 + (k + 1))) = Fin.last (6 + k)
            then (TrivSqZeroExt.inr (1 : R) : DualNumber R) else 0)
          · exact Finset.sum_eq_single (Fin.last (6 + k))
              (fun l _ hl => by simp [hl]) (fun h => (h hlast_mem).elim)
          · simp
        rw [hsum_inr, if_pos rfl, if_pos rfl]
        apply TrivSqZeroExt.ext <;> simp
      · have hsum_inr : ∑ l ∈ (Finset.univ : Finset (Fin (6 + (k + 1)))).erase i,
            (if i = src.castSucc ∧ l = Fin.last (6 + k)
              then (TrivSqZeroExt.inr (1 : R) : DualNumber R) else 0) = 0 :=
          Finset.sum_eq_zero (fun l _ => by simp [his])
        rw [hsum_inr, if_neg his]
        apply TrivSqZeroExt.ext <;> simp
    · rw [if_neg hij, if_neg hij, hedge_ε j i]
      by_cases hjs : j = src.castSucc
      · subst hjs
        rw [if_pos rfl, if_neg hij]
        by_cases hil : i = Fin.last (6 + k)
        · subst hil; simp
        · simp [hil]
      · simp [hjs]
  -- Now compare `charPolyMatrix` entrywise!
  apply Matrix.ext; intro i j
  apply Polynomial.ext; intro d
  simp only [charPolyMatrix, Matrix.add_apply, Matrix.map_apply, Matrix.of_apply, Matrix.sub_apply,
    Matrix.diagonal_apply, Polynomial.coe_mapRingHom, Polynomial.coeff_add,
    Polynomial.coeff_sub, Polynomial.coeff_map, Polynomial.coeff_C, hmat_ε]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, Polynomial.coeff_X]
    cases d with
    | zero =>
      apply TrivSqZeroExt.ext <;> simp
    | succ m =>
      apply TrivSqZeroExt.ext <;> simp
  · simp only [hij, ↓reduceIte, Polynomial.coeff_zero, zero_sub]
    cases d with
    | zero =>
      apply TrivSqZeroExt.ext <;> simp
    | succ m =>
      apply TrivSqZeroExt.ext <;> simp

/-- Core inductive step (`C4` §4): for every valid `atts : Fin (k + 1) → Attachment`,
under `specAB k` (`α_last = β_last = 0`), multiplying the specialized Jacobian on the left by
`rowTransform k ρ` yields a block upper-triangular matrix `[[J_k, *], [0, Q]]` whose `3 × 3`
quotient determinant `Q.det` is nonzero even after setting `t = 0`. -/
lemma inductive_block_factorization {k : ℕ}
    (atts : Fin (k + 1) → Attachment) (hvalid : ∀ w, IsValidAttachment (atts w)) :
    let atts' : Fin k → Attachment := fun w => atts w.castSucc
    let R := MvPolynomial (ParentParam k ⊕ Unit) ℚ
    let ρ : R := MvPolynomial.X (Sum.inr ())
    let emb : MvPolynomial (ParentParam k) ℚ →+* R := (MvPolynomial.rename Sum.inl).toRingHom
    let P : Matrix (CoeffSlot k ⊕ Fin 3) (ParentParam k ⊕ Fin 3) R :=
      rowTransform k ρ *
        ((parentJacobian atts).map (specAB k)).submatrix id (parentParamSplit k).symm
    (∀ (s : CoeffSlot k) (p : ParentParam k),
      P (Sum.inl s) (Sum.inl p) = emb (parentJacobian atts' s p)) ∧
    (∀ (r : Fin 3) (p : ParentParam k),
      P (Sum.inr r) (Sum.inl p) = 0) ∧
    (let Q : Matrix (Fin 3) (Fin 3) R := fun r c => P (Sum.inr r) (Sum.inr c);
      (MvPolynomial.eval₂ MvPolynomial.C (fun x : ParentParam k ⊕ Unit =>
        match x with
        | Sum.inl (Sum.inl j) =>
          if h : j.val < 13 then MvPolynomial.X (Sum.inl (Sum.inl ⟨j.val, h⟩)) else 0
        | Sum.inl (Sum.inr y) => MvPolynomial.X (Sum.inl (Sum.inr y))
        | Sum.inr () => MvPolynomial.X (Sum.inr ())) Q.det : MvPolynomial (DeletedParam k ⊕ Unit) ℚ) ≠ 0) := by
  intro atts' R ρ emb P
  let ratesSpec : ParentParam (k + 1) → R := fun p => specAB k (MvPolynomial.X p)
  have hα0 : ratesSpec (Sum.inr (Fin.last k, 0)) = 0 := by
    simp [ratesSpec, specAB, parentParamSplit, Fin.lastCases_last]
  have hβ0 : ratesSpec (Sum.inr (Fin.last k, 1)) = 0 := by
    simp [ratesSpec, specAB, parentParamSplit, Fin.lastCases_last]
  have hρ_val : ratesSpec (Sum.inr (Fin.last k, 2)) = ρ := by
    simp only [ratesSpec, specAB, parentParamSplit, Equiv.coe_fn_mk, Fin.lastCases_last,
      MvPolynomial.eval₂Hom_X', ρ]
    rfl
  have hrates'_val : (fun p => ratesSpec ((parentParamSplit k).symm (Sum.inl p))) =
      fun p => emb (MvPolynomial.X p) := by
    funext p
    cases p with
    | inl j => simp [ratesSpec, specAB, parentParamSplit, emb]
    | inr x => simp [ratesSpec, specAB, parentParamSplit, Fin.lastCases_castSucc, emb]
  -- Helper: compute `P r c` via `pderivDualHom (specAB k) p`!
  have hP_entry : ∀ (p : ParentParam (k + 1)),
      let Aε := (parentMatrix atts MvPolynomial.X).map (pderivDualHom (specAB k) p)
      let dD := sndPoly (denomPoly Aε)
      let dU := sndPoly (numerPoly Aε (liftBase (k + 1) 2) (liftBase (k + 1) 0))
      let dV := sndPoly (numerPoly Aε (liftBase (k + 1) 2) (liftBase (k + 1) 4))
      (∀ d : Fin (6 + k), P (Sum.inl (Sum.inl d)) (parentParamSplit k p) =
        (synthDivMat (6 + k) ρ).mulVec (fun j : Fin (6 + k + 1) => dD.coeff j.val) d.castSucc) ∧
      (∀ d : Fin (4 + k), P (Sum.inl (Sum.inr (Sum.inl d))) (parentParamSplit k p) =
        (synthDivMat (4 + k) ρ).mulVec (fun j : Fin (4 + k + 1) => dU.coeff j.val) d.castSucc) ∧
      (∀ d : Fin (4 + k), P (Sum.inl (Sum.inr (Sum.inr d))) (parentParamSplit k p) =
        (synthDivMat (4 + k) ρ).mulVec (fun j : Fin (4 + k + 1) => dV.coeff j.val) d.castSucc) ∧
      P (Sum.inr 0) (parentParamSplit k p) = dD.eval (-ρ) ∧
      P (Sum.inr 1) (parentParamSplit k p) = dU.eval (-ρ) ∧
      P (Sum.inr 2) (parentParamSplit k p) = dV.eval (-ρ) := by
    intro p Aε dD dU dV
    have hhi := parentCoeff_pderiv_high_zero atts hvalid (specAB k) p
    have hchar : (Polynomial.mapRingHom (pderivDualHom (specAB k) p)).mapMatrix
        (charPolyMatrix (parentMatrix atts MvPolynomial.X)) = charPolyMatrix Aε := by
      apply Matrix.ext; intro a b
      simp only [charPolyMatrix, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply,
        Matrix.diagonal_apply, Polynomial.coe_mapRingHom, Polynomial.map_sub, Polynomial.map_C, Aε]
      split_ifs <;> simp
    have hslot_D : ∀ j : Fin (6 + (k + 1)),
        specAB k (parentJacobian atts (Sum.inl j) p) = dD.coeff j.val := by
      intro j
      rw [parentJacobian, ← (pderivDualHom_fst_snd (specAB k) p _).2, sndPoly_coeff]
      simp only [parentCoeffMap, coeffMapAt, denomPoly, ← Polynomial.coeff_map]
      rw [← hchar, ← RingHom.map_det]; rfl
    have hslot_U : ∀ j : Fin (4 + (k + 1)),
        specAB k (parentJacobian atts (Sum.inr (Sum.inl j)) p) = dU.coeff j.val := by
      intro j
      rw [parentJacobian, ← (pderivDualHom_fst_snd (specAB k) p _).2, sndPoly_coeff]
      simp only [parentCoeffMap, coeffMapAt, numerPoly, ← Polynomial.coeff_map]
      rw [← hchar, ← RingHom.map_adjugate]; rfl
    have hslot_V : ∀ j : Fin (4 + (k + 1)),
        specAB k (parentJacobian atts (Sum.inr (Sum.inr j)) p) = dV.coeff j.val := by
      intro j
      rw [parentJacobian, ← (pderivDualHom_fst_snd (specAB k) p _).2, sndPoly_coeff]
      simp only [parentCoeffMap, coeffMapAt, numerPoly, ← Polynomial.coeff_map]
      rw [← hchar, ← RingHom.map_adjugate]; rfl
    have hsum_split : ∀ (f : CoeffSlot (k + 1) → R),
        ∑ s : CoeffSlot (k + 1), f s =
          (∑ j : Fin (6 + k + 1), f (Sum.inl j)) +
          (∑ j : Fin (4 + k + 1), f (Sum.inr (Sum.inl j))) +
          (∑ j : Fin (4 + k + 1), f (Sum.inr (Sum.inr j))) := by
      intro f; rw [Fintype.sum_sum_type, Fintype.sum_sum_type, ← add_assoc]; rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro d
      simp only [P, Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.map_apply,
        Equiv.symm_apply_apply]
      rw [hsum_split]
      simp only [rowTransform, zero_mul, Finset.sum_const_zero, add_zero]
      simp only [Matrix.mulVec, dotProduct]
      apply Finset.sum_congr rfl; intro j _; rw [hslot_D j]
    · intro d
      simp only [P, Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.map_apply,
        Equiv.symm_apply_apply]
      rw [hsum_split]
      simp only [rowTransform, zero_mul, Finset.sum_const_zero, zero_add, add_zero]
      simp only [Matrix.mulVec, dotProduct]
      apply Finset.sum_congr rfl; intro j _; rw [hslot_U j]
    · intro d
      simp only [P, Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.map_apply,
        Equiv.symm_apply_apply]
      rw [hsum_split]
      simp only [rowTransform, zero_mul, Finset.sum_const_zero, zero_add]
      simp only [Matrix.mulVec, dotProduct]
      apply Finset.sum_congr rfl; intro j _; rw [hslot_V j]
    · rw [← synthDivMat_mulVec_last (6 + k) ρ dD (fun n hn => by rw [sndPoly_coeff]; exact hhi.1 n hn)]
      simp only [P, Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.map_apply,
        Equiv.symm_apply_apply]
      rw [hsum_split]
      have hz1 : ∀ j : Fin (4 + k + 1), rowTransform k ρ (Sum.inr 0) (Sum.inr (Sum.inl j)) = 0 := fun _ => rfl
      have hz2 : ∀ j : Fin (4 + k + 1), rowTransform k ρ (Sum.inr 0) (Sum.inr (Sum.inr j)) = 0 := fun _ => rfl
      have hnz : ∀ j : Fin (6 + k + 1), rowTransform k ρ (Sum.inr 0) (Sum.inl j) =
          synthDivMat (6 + k) ρ (Fin.last (6 + k)) j := fun _ => rfl
      simp only [hz1, hz2, hnz, zero_mul, Finset.sum_const_zero, add_zero, Matrix.mulVec, dotProduct]
      apply Finset.sum_congr rfl; intro j _; rw [hslot_D j]
    · rw [← synthDivMat_mulVec_last (4 + k) ρ dU (fun n hn => by rw [sndPoly_coeff]; exact hhi.2.1 n hn)]
      simp only [P, Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.map_apply,
        Equiv.symm_apply_apply]
      rw [hsum_split]
      have hz1 : ∀ j : Fin (6 + k + 1), rowTransform k ρ (Sum.inr 1) (Sum.inl j) = 0 := fun _ => rfl
      have hz2 : ∀ j : Fin (4 + k + 1), rowTransform k ρ (Sum.inr 1) (Sum.inr (Sum.inr j)) = 0 := fun _ => rfl
      have hnz : ∀ j : Fin (4 + k + 1), rowTransform k ρ (Sum.inr 1) (Sum.inr (Sum.inl j)) =
          synthDivMat (4 + k) ρ (Fin.last (4 + k)) j := fun _ => rfl
      simp only [hz1, hz2, hnz, zero_mul, Finset.sum_const_zero, zero_add, add_zero, Matrix.mulVec,
        dotProduct]
      apply Finset.sum_congr rfl; intro j _; rw [hslot_U j]
    · rw [← synthDivMat_mulVec_last (4 + k) ρ dV (fun n hn => by rw [sndPoly_coeff]; exact hhi.2.2 n hn)]
      simp only [P, Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.map_apply,
        Equiv.symm_apply_apply]
      rw [hsum_split]
      have hz1 : ∀ j : Fin (6 + k + 1), rowTransform k ρ (Sum.inr 2) (Sum.inl j) = 0 := fun _ => rfl
      have hz2 : ∀ j : Fin (4 + k + 1), rowTransform k ρ (Sum.inr 2) (Sum.inr (Sum.inl j)) = 0 := fun _ => rfl
      have hnz : ∀ j : Fin (4 + k + 1), rowTransform k ρ (Sum.inr 2) (Sum.inr (Sum.inr j)) =
          synthDivMat (4 + k) ρ (Fin.last (4 + k)) j := fun _ => rfl
      simp only [hz1, hz2, hnz, zero_mul, Finset.sum_const_zero, zero_add, Matrix.mulVec, dotProduct]
      apply Finset.sum_congr rfl; intro j _; rw [hslot_V j]
  -- Helper: compute `dD, dU, dV` for old parameters `p = (parentParamSplit k).symm (Sum.inl oldP)`
  have hold_polys : ∀ oldP : ParentParam k,
      let p := (parentParamSplit k).symm (Sum.inl oldP)
      let Aε := (parentMatrix atts MvPolynomial.X).map (pderivDualHom (specAB k) p)
      let A'ε := (parentMatrix atts' MvPolynomial.X).map (pderivDualHom emb oldP)
      sndPoly (denomPoly Aε) = (Polynomial.X + Polynomial.C ρ) * sndPoly (denomPoly A'ε) ∧
      sndPoly (numerPoly Aε (liftBase (k + 1) 2) (liftBase (k + 1) 0)) =
        (Polynomial.X + Polynomial.C ρ) *
          sndPoly (numerPoly A'ε (liftBase k 2) (liftBase k 0)) ∧
      sndPoly (numerPoly Aε (liftBase (k + 1) 2) (liftBase (k + 1) 4)) =
        (Polynomial.X + Polynomial.C ρ) *
          sndPoly (numerPoly A'ε (liftBase k 2) (liftBase k 4)) := by
    intro oldP p Aε A'ε
    have hAε_eq : Aε = parentMatrix atts (fun q => pderivDualHom (specAB k) p (MvPolynomial.X q)) :=
      map_parentMatrix (pderivDualHom (specAB k) p) atts MvPolynomial.X
    have hA'ε_eq : A'ε = parentMatrix atts' (fun q => pderivDualHom emb oldP (MvPolynomial.X q)) :=
      map_parentMatrix (pderivDualHom emb oldP) atts' MvPolynomial.X
    let rε := fun q => pderivDualHom (specAB k) p (MvPolynomial.X q)
    have hrα : rε (Sum.inr (Fin.last k, 0)) = 0 := by
      have hne : (Sum.inr (Fin.last k, 0) : ParentParam (k + 1)) ≠ p := by
        intro h; have := congrArg (parentParamSplit k) h
        dsimp only [p] at this; rw [Equiv.apply_symm_apply] at this
        simp [parentParamSplit, Fin.lastCases_last] at this
      simp [rε, pderivDualHom, hne, show specAB k (MvPolynomial.X (Sum.inr (Fin.last k, 0))) = 0 from hα0]
    have hrβ : rε (Sum.inr (Fin.last k, 1)) = 0 := by
      have hne : (Sum.inr (Fin.last k, 1) : ParentParam (k + 1)) ≠ p := by
        intro h; have := congrArg (parentParamSplit k) h
        dsimp only [p] at this; rw [Equiv.apply_symm_apply] at this
        simp [parentParamSplit, Fin.lastCases_last] at this
      simp [rε, pderivDualHom, hne, show specAB k (MvPolynomial.X (Sum.inr (Fin.last k, 1))) = 0 from hβ0]
    have hrρ : rε (Sum.inr (Fin.last k, 2)) = TrivSqZeroExt.inl ρ := by
      have hne : (Sum.inr (Fin.last k, 2) : ParentParam (k + 1)) ≠ p := by
        intro h; have := congrArg (parentParamSplit k) h
        dsimp only [p] at this; rw [Equiv.apply_symm_apply] at this
        simp [parentParamSplit, Fin.lastCases_last] at this
      simp [rε, pderivDualHom, hne, show specAB k (MvPolynomial.X (Sum.inr (Fin.last k, 2))) = ρ from hρ_val]
    have hr_old : (fun q => rε ((parentParamSplit k).symm (Sum.inl q))) =
        fun q => pderivDualHom emb oldP (MvPolynomial.X q) := by
      funext q
      have hiff : (parentParamSplit k).symm (Sum.inl q) = p ↔ q = oldP := by
        simp [p]
      have hspec_q : specAB k (MvPolynomial.X ((parentParamSplit k).symm (Sum.inl q))) =
          emb (MvPolynomial.X q) := congrFun hrates'_val q
      simp only [rε, pderivDualHom, MvPolynomial.eval₂Hom_X', hiff, hspec_q]
    have hblk := parentMatrix_succ_zeroAB atts rε hrα hrβ
    have hM_bot : ∀ j : Fin (6 + k), (charPolyMatrix Aε) (Fin.last (6 + k)) j.castSucc = 0 := by
      intro j
      rw [hAε_eq]
      change (charPolyMatrix (parentMatrix atts rε)) (Fin.last (6 + k)) j.castSucc = 0
      rw [charPolyMatrix, Matrix.sub_apply, Matrix.diagonal_apply_ne _ (Fin.castSucc_ne_last j).symm,
        Matrix.map_apply, hblk.2.2.1 j, map_zero, sub_zero]
    have hM_ll : (charPolyMatrix Aε) (Fin.last (6 + k)) (Fin.last (6 + k)) =
        Polynomial.X + Polynomial.C (TrivSqZeroExt.inl ρ) := by
      rw [hAε_eq]
      change (charPolyMatrix (parentMatrix atts rε)) (Fin.last (6 + k)) (Fin.last (6 + k)) = _
      rw [charPolyMatrix, Matrix.sub_apply, Matrix.diagonal_apply, if_pos rfl,
        Matrix.map_apply, hblk.2.2.2, hrρ, map_neg, sub_neg_eq_add]
    have hM_sub : (charPolyMatrix Aε).submatrix Fin.castSucc Fin.castSucc = charPolyMatrix A'ε := by
      apply Matrix.ext; intro i j
      rw [hAε_eq, hA'ε_eq]
      simp only [Matrix.submatrix_apply, charPolyMatrix, Matrix.sub_apply, Matrix.diagonal_apply,
        Matrix.map_apply, Fin.castSucc_inj]
      change _ - Polynomial.C (parentMatrix atts rε i.castSucc j.castSucc) = _
      rw [hblk.1 i j, hr_old]
    have hsnd_mul_X_add_C : ∀ f : Polynomial (DualNumber R),
        sndPoly ((Polynomial.X + Polynomial.C (TrivSqZeroExt.inl ρ)) * f) =
          (Polynomial.X + Polynomial.C ρ) * sndPoly f := by
      intro f
      apply Polynomial.ext; intro n
      rw [sndPoly_coeff, add_mul, add_mul, Polynomial.coeff_add, Polynomial.coeff_add,
        Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, TrivSqZeroExt.snd_add,
        TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl,
        smul_eq_mul, op_smul_eq_mul, zero_mul, add_zero, sndPoly_coeff]
      cases n with
      | zero => simp
      | succ m => simp [sndPoly_coeff]
    have hD_fac : denomPoly Aε = (Polynomial.X + Polynomial.C (TrivSqZeroExt.inl ρ)) * denomPoly A'ε := by
      rw [denomPoly, denomPoly, det_blockUpper_last _ hM_bot, hM_ll, hM_sub]
    have hNU_fac : numerPoly Aε (liftBase (k + 1) 2) (liftBase (k + 1) 0) =
        (Polynomial.X + Polynomial.C (TrivSqZeroExt.inl ρ)) *
          numerPoly A'ε (liftBase k 2) (liftBase k 0) := by
      rw [numerPoly, numerPoly]
      have h2 : liftBase (k + 1) 2 = (liftBase k 2).castSucc := Fin.ext rfl
      have h0 : liftBase (k + 1) 0 = (liftBase k 0).castSucc := Fin.ext rfl
      rw [h2, h0, adjugate_blockUpper_last_castSucc_castSucc _ hM_bot, hM_ll, hM_sub]
    have hNV_fac : numerPoly Aε (liftBase (k + 1) 2) (liftBase (k + 1) 4) =
        (Polynomial.X + Polynomial.C (TrivSqZeroExt.inl ρ)) *
          numerPoly A'ε (liftBase k 2) (liftBase k 4) := by
      rw [numerPoly, numerPoly]
      have h2 : liftBase (k + 1) 2 = (liftBase k 2).castSucc := Fin.ext rfl
      have h4 : liftBase (k + 1) 4 = (liftBase k 4).castSucc := Fin.ext rfl
      rw [h2, h4, adjugate_blockUpper_last_castSucc_castSucc _ hM_bot, hM_ll, hM_sub]
    exact ⟨by rw [hD_fac, hsnd_mul_X_add_C],
           by rw [hNU_fac, hsnd_mul_X_add_C],
           by rw [hNV_fac, hsnd_mul_X_add_C]⟩
  -- Degree bounds on `sndPoly` of `A'ε` (for `atts'` on `k` extra vertices)
  have hvalid' : ∀ w : Fin k, IsValidAttachment (atts' w) := fun w => hvalid w.castSucc
  have hold_hi : ∀ oldP : ParentParam k,
      let A'ε := (parentMatrix atts' MvPolynomial.X).map (pderivDualHom emb oldP)
      (∀ n, 6 + k ≤ n → (sndPoly (denomPoly A'ε)).coeff n = 0) ∧
      (∀ n, 4 + k ≤ n → (sndPoly (numerPoly A'ε (liftBase k 2) (liftBase k 0))).coeff n = 0) ∧
      (∀ n, 4 + k ≤ n → (sndPoly (numerPoly A'ε (liftBase k 2) (liftBase k 4))).coeff n = 0) := by
    intro oldP A'ε
    have hc1' := strong_connectivity_and_polynomial_degrees atts' hvalid'
    have hD_monic := hc1'.2.2.2.2.2.2.2.1
    have hD_deg : (denomPoly (parentMatrix atts' MvPolynomial.X)).natDegree = 6 + k :=
      hc1'.2.2.2.2.2.2.2.2.1
    have hchar' : (Polynomial.mapRingHom (pderivDualHom emb oldP)).mapMatrix
        (charPolyMatrix (parentMatrix atts' MvPolynomial.X)) = charPolyMatrix A'ε := by
      apply Matrix.ext; intro a b
      simp only [charPolyMatrix, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply,
        Matrix.diagonal_apply, Polynomial.coe_mapRingHom, Polynomial.map_sub, Polynomial.map_C, A'ε]
      split_ifs <;> simp
    have hDm : (denomPoly (parentMatrix atts' MvPolynomial.X)).map (pderivDualHom emb oldP) = denomPoly A'ε := by
      rw [denomPoly, denomPoly, ← hchar', ← RingHom.map_det]; rfl
    have hUm : (numerPoly (parentMatrix atts' MvPolynomial.X) (liftBase k 2) (liftBase k 0)).map
        (pderivDualHom emb oldP) = numerPoly A'ε (liftBase k 2) (liftBase k 0) := by
      rw [numerPoly, numerPoly, ← hchar', ← RingHom.map_adjugate]; rfl
    have hVm : (numerPoly (parentMatrix atts' MvPolynomial.X) (liftBase k 2) (liftBase k 4)).map
        (pderivDualHom emb oldP) = numerPoly A'ε (liftBase k 2) (liftBase k 4) := by
      rw [numerPoly, numerPoly, ← hchar', ← RingHom.map_adjugate]; rfl
    refine ⟨?_, ?_, ?_⟩
    · intro n hn
      rw [sndPoly_coeff, ← hDm, Polynomial.coeff_map, (pderivDualHom_fst_snd emb oldP _).2]
      by_cases heq : n = 6 + k
      · subst heq
        have hlc : (denomPoly (parentMatrix atts' (MvPolynomial.X : ParentParam k →
            MvPolynomial (ParentParam k) ℚ))).coeff (6 + k) = 1 := by
          simpa [Polynomial.leadingCoeff, hD_deg] using hD_monic.leadingCoeff
        rw [hlc, (MvPolynomial.pderiv oldP).map_one_eq_zero, map_zero emb]
      · have hgt : (denomPoly (parentMatrix atts' (MvPolynomial.X : ParentParam k →
            MvPolynomial (ParentParam k) ℚ))).natDegree < n := by rw [hD_deg]; omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, (MvPolynomial.pderiv oldP).map_zero, map_zero emb]
    · intro n hn
      rw [sndPoly_coeff, ← hUm, Polynomial.coeff_map, (pderivDualHom_fst_snd emb oldP _).2,
        hc1'.2.2.2.2.2.2.2.2.2.1 n (by omega), (MvPolynomial.pderiv oldP).map_zero, map_zero emb]
    · intro n hn
      rw [sndPoly_coeff, ← hVm, Polynomial.coeff_map, (pderivDualHom_fst_snd emb oldP _).2,
        hc1'.2.2.2.2.2.2.2.2.2.2 n (by omega), (MvPolynomial.pderiv oldP).map_zero, map_zero emb]
  -- Prove Parts 1 and 2 (top-left = `J_k`, bottom-left = `0`)
  have hpart1 : ∀ (s : CoeffSlot k) (oldP : ParentParam k),
      P (Sum.inl s) (Sum.inl oldP) = emb (parentJacobian atts' s oldP) := by
    intro s oldP
    let p := (parentParamSplit k).symm (Sum.inl oldP)
    have hp_split : parentParamSplit k p = Sum.inl oldP := Equiv.apply_symm_apply _ _
    have hpe := hP_entry p
    rw [hp_split] at hpe
    have hfac := hold_polys oldP
    have hhi := hold_hi oldP
    let A'ε := (parentMatrix atts' MvPolynomial.X).map (pderivDualHom emb oldP)
    have hchar' : (Polynomial.mapRingHom (pderivDualHom emb oldP)).mapMatrix
        (charPolyMatrix (parentMatrix atts' MvPolynomial.X)) = charPolyMatrix A'ε := by
      apply Matrix.ext; intro a b
      simp only [charPolyMatrix, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply,
        Matrix.diagonal_apply, Polynomial.coe_mapRingHom, Polynomial.map_sub, Polynomial.map_C, A'ε]
      split_ifs <;> simp
    rcases s with d | (d | d)
    · rw [hpe.1 d, hfac.1, synthDivMat_mulVec_castSucc_mul (6 + k) ρ _ hhi.1 d, sndPoly_coeff]
      rw [parentJacobian, ← (pderivDualHom_fst_snd emb oldP _).2]
      simp only [parentCoeffMap, coeffMapAt, denomPoly, ← Polynomial.coeff_map]
      rw [← hchar', ← RingHom.map_det]; rfl
    · rw [hpe.2.1 d, hfac.2.1, synthDivMat_mulVec_castSucc_mul (4 + k) ρ _ hhi.2.1 d, sndPoly_coeff]
      rw [parentJacobian, ← (pderivDualHom_fst_snd emb oldP _).2]
      simp only [parentCoeffMap, coeffMapAt, numerPoly, ← Polynomial.coeff_map]
      rw [← hchar', ← RingHom.map_adjugate]; rfl
    · rw [hpe.2.2.1 d, hfac.2.2, synthDivMat_mulVec_castSucc_mul (4 + k) ρ _ hhi.2.2 d, sndPoly_coeff]
      rw [parentJacobian, ← (pderivDualHom_fst_snd emb oldP _).2]
      simp only [parentCoeffMap, coeffMapAt, numerPoly, ← Polynomial.coeff_map]
      rw [← hchar', ← RingHom.map_adjugate]; rfl
  have hpart2 : ∀ (r : Fin 3) (oldP : ParentParam k), P (Sum.inr r) (Sum.inl oldP) = 0 := by
    intro r oldP
    let p := (parentParamSplit k).symm (Sum.inl oldP)
    have hp_split : parentParamSplit k p = Sum.inl oldP := Equiv.apply_symm_apply _ _
    have hpe := hP_entry p
    rw [hp_split] at hpe
    have hfac := hold_polys oldP
    fin_cases r
    · change P (Sum.inr 0) (Sum.inl oldP) = 0
      rw [hpe.2.2.2.1, hfac.1, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_C, neg_add_cancel, zero_mul]
    · change P (Sum.inr 1) (Sum.inl oldP) = 0
      rw [hpe.2.2.2.2.1, hfac.2.1, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_C, neg_add_cancel, zero_mul]
    · change P (Sum.inr 2) (Sum.inl oldP) = 0
      rw [hpe.2.2.2.2.2, hfac.2.2, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_C, neg_add_cancel, zero_mul]
  refine ⟨hpart1, hpart2, ?_⟩
  -- Part 3: Compute `Q` and show `Q.det|_{t=0} ≠ 0`!
  let Q : Matrix (Fin 3) (Fin 3) R := fun r c => P (Sum.inr r) (Sum.inr c)
  let Ak : Matrix (Fin (6 + k)) (Fin (6 + k)) R := parentMatrix atts' (fun q => emb (MvPolynomial.X q))
  let Mk : Matrix (Fin (6 + k)) (Fin (6 + k)) (Polynomial R) := charPolyMatrix Ak
  let Dk : Polynomial R := denomPoly Ak
  let NUk : Polynomial R := numerPoly Ak (liftBase k 2) (liftBase k 0)
  let NVk : Polynomial R := numerPoly Ak (liftBase k 2) (liftBase k 4)
  -- Column `2` (`ρ_last`): `Q · 2 = (Dk(-ρ), NUk(-ρ), NVk(-ρ))`
  have hQ_col2 : Q 0 2 = Dk.eval (-ρ) ∧ Q 1 2 = NUk.eval (-ρ) ∧ Q 2 2 = NVk.eval (-ρ) := by
    let pρ : ParentParam (k + 1) := Sum.inr (Fin.last k, 2)
    have hpρ : parentParamSplit k pρ = Sum.inr 2 := by simp [pρ, parentParamSplit, Fin.lastCases_last]
    have hpe := hP_entry pρ
    rw [hpρ] at hpe
    let rε := fun q => pderivDualHom (specAB k) pρ (MvPolynomial.X q)
    have hAε : (parentMatrix atts MvPolynomial.X).map (pderivDualHom (specAB k) pρ) =
        parentMatrix atts rε := map_parentMatrix _ atts MvPolynomial.X
    have hrα : rε (Sum.inr (Fin.last k, 0)) = 0 := by
      simp [rε, pderivDualHom, pρ, show specAB k (MvPolynomial.X (Sum.inr (Fin.last k, 0))) = 0 from hα0]
    have hrβ : rε (Sum.inr (Fin.last k, 1)) = 0 := by
      simp [rε, pderivDualHom, pρ, show specAB k (MvPolynomial.X (Sum.inr (Fin.last k, 1))) = 0 from hβ0]
    have hrρ : rε (Sum.inr (Fin.last k, 2)) = TrivSqZeroExt.inl ρ + TrivSqZeroExt.inr 1 := by
      dsimp only [rε, pderivDualHom]
      rw [MvPolynomial.eval₂Hom_X']
      simp only [pρ, ↓reduceIte, show specAB k (MvPolynomial.X (Sum.inr (Fin.last k, 2))) = ρ from hρ_val]
    have hr_old : (fun q => rε ((parentParamSplit k).symm (Sum.inl q))) =
        fun q => TrivSqZeroExt.inl (emb (MvPolynomial.X q)) := by
      funext q
      have hne : (parentParamSplit k).symm (Sum.inl q) ≠ pρ := by
        intro h; have := congrArg (parentParamSplit k) h
        simp [hpρ] at this
      have hspec_q := congrFun hrates'_val q
      simp [rε, pderivDualHom, hne]
      exact congrArg TrivSqZeroExt.inl hspec_q
    have hblk := parentMatrix_succ_zeroAB atts rε hrα hrβ
    have hM_bot : ∀ j : Fin (6 + k), (charPolyMatrix (parentMatrix atts rε)) (Fin.last (6 + k)) j.castSucc = 0 := by
      intro j
      rw [charPolyMatrix, Matrix.sub_apply, Matrix.diagonal_apply_ne _ (Fin.castSucc_ne_last j).symm,
        Matrix.map_apply, hblk.2.2.1 j, map_zero, sub_zero]
    have hM_ll : (charPolyMatrix (parentMatrix atts rε)) (Fin.last (6 + k)) (Fin.last (6 + k)) =
        Polynomial.X + Polynomial.C (TrivSqZeroExt.inl ρ + TrivSqZeroExt.inr 1) := by
      rw [charPolyMatrix, Matrix.sub_apply, Matrix.diagonal_apply, if_pos rfl,
        Matrix.map_apply, hblk.2.2.2, hrρ, map_neg, sub_neg_eq_add]
    have hM_sub : (charPolyMatrix (parentMatrix atts rε)).submatrix Fin.castSucc Fin.castSucc =
        Mk.map (Polynomial.mapRingHom (TrivSqZeroExt.inlHom R R)) := by
      apply Matrix.ext; intro i j
      simp only [Matrix.submatrix_apply, charPolyMatrix, Matrix.sub_apply, Matrix.diagonal_apply,
        Matrix.map_apply, Fin.castSucc_inj, Polynomial.coe_mapRingHom, Polynomial.map_sub,
        Polynomial.map_C, Mk, Ak]
      have hA_inl : parentMatrix atts' (fun q => (TrivSqZeroExt.inl (emb (MvPolynomial.X q)) : DualNumber R)) i j =
          TrivSqZeroExt.inl (parentMatrix atts' (fun q => emb (MvPolynomial.X q)) i j) := by
        have := congrFun (congrFun (map_parentMatrix (TrivSqZeroExt.inlHom R R) atts'
          (fun q => emb (MvPolynomial.X q))) i) j
        exact this.symm
      rw [hblk.1 i j, hr_old, hA_inl]
      split_ifs <;> simp
    have hsnd_rho : ∀ f : Polynomial R,
        sndPoly ((Polynomial.X + Polynomial.C (TrivSqZeroExt.inl ρ + TrivSqZeroExt.inr 1)) *
          f.map (TrivSqZeroExt.inlHom R R)) = f := by
      intro f
      apply Polynomial.ext; intro n
      rw [sndPoly_coeff, add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul,
        TrivSqZeroExt.snd_add, Polynomial.coeff_map, TrivSqZeroExt.snd_mul,
        TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero,
        TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
        TrivSqZeroExt.inlHom_apply, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl,
        smul_eq_mul, op_smul_eq_mul, mul_zero, zero_add, one_mul]
      cases n with
      | zero => simp
      | succ m => simp
    have hD_snd : sndPoly (denomPoly (parentMatrix atts rε)) = Dk := by
      rw [denomPoly, det_blockUpper_last _ hM_bot, hM_ll, hM_sub]
      change sndPoly (_ * ((Polynomial.mapRingHom (TrivSqZeroExt.inlHom R R)).mapMatrix Mk).det) = Dk
      rw [← RingHom.map_det]; exact hsnd_rho Dk
    have hU_snd : sndPoly (numerPoly (parentMatrix atts rε) (liftBase (k + 1) 2) (liftBase (k + 1) 0)) = NUk := by
      rw [numerPoly]
      have h2 : liftBase (k + 1) 2 = (liftBase k 2).castSucc := Fin.ext rfl
      have h0 : liftBase (k + 1) 0 = (liftBase k 0).castSucc := Fin.ext rfl
      rw [h2, h0, adjugate_blockUpper_last_castSucc_castSucc _ hM_bot, hM_ll, hM_sub]
      change sndPoly (_ * ((Polynomial.mapRingHom (TrivSqZeroExt.inlHom R R)).mapMatrix Mk).adjugate _ _) = NUk
      rw [← RingHom.map_adjugate]; exact hsnd_rho NUk
    have hV_snd : sndPoly (numerPoly (parentMatrix atts rε) (liftBase (k + 1) 2) (liftBase (k + 1) 4)) = NVk := by
      rw [numerPoly]
      have h2 : liftBase (k + 1) 2 = (liftBase k 2).castSucc := Fin.ext rfl
      have h4 : liftBase (k + 1) 4 = (liftBase k 4).castSucc := Fin.ext rfl
      rw [h2, h4, adjugate_blockUpper_last_castSucc_castSucc _ hM_bot, hM_ll, hM_sub]
      change sndPoly (_ * ((Polynomial.mapRingHom (TrivSqZeroExt.inlHom R R)).mapMatrix Mk).adjugate _ _) = NVk
      rw [← RingHom.map_adjugate]; exact hsnd_rho NVk
    refine ⟨?_, ?_, ?_⟩
    · change P (Sum.inr 0) (Sum.inr 2) = _; rw [hpe.2.2.2.1, hAε, hD_snd]
    · change P (Sum.inr 1) (Sum.inr 2) = _; rw [hpe.2.2.2.2.1, hAε, hU_snd]
    · change P (Sum.inr 2) (Sum.inr 2) = _; rw [hpe.2.2.2.2.2, hAε, hV_snd]
  -- Columns `0` (`α_last`) and `1` (`β_last`): exact Cramer identity for `D_k(-ρ) * Q_{j, c} - Q_{0, c} * N_{j, k}(-ρ)`!
  let vRet : Fin (6 + k) := liftBase k (retVertex (atts (Fin.last k)).retIsV)
  have hQ_ab : ∀ (isBeta : Bool) (inIdx : Fin 6) (rowI : Fin 3),
      (inIdx = 0 ∧ rowI = 1) ∨ (inIdx = 4 ∧ rowI = 2) →
      let colC : Fin 3 := if isBeta then 1 else 0
      let srcV : Fin (6 + k) := liftBase k (if isBeta then (atts (Fin.last k)).src2 else (atts (Fin.last k)).src1)
      let Njk : Polynomial R := numerPoly Ak (liftBase k 2) (liftBase k inIdx)
      Dk.eval (-ρ) * Q rowI colC - Q 0 colC * Njk.eval (-ρ) =
        ρ * (Mk.adjugate (liftBase k 2) vRet).eval (-ρ) *
          (Mk.adjugate srcV (liftBase k inIdx)).eval (-ρ) := by
    intro isBeta inIdx rowI hcase colC srcV Njk
    let pNew : ParentParam (k + 1) := Sum.inr (Fin.last k, colC)
    have hpNew : parentParamSplit k pNew = Sum.inr colC := by
      simp [pNew, parentParamSplit, Fin.lastCases_last]
    have hpe := hP_entry pNew
    rw [hpNew] at hpe
    let rε : ParentParam (k + 1) → DualNumber R :=
      fun q => TrivSqZeroExt.inl (ratesSpec q) + if q = pNew then TrivSqZeroExt.inr 1 else 0
    have hAε : (parentMatrix atts MvPolynomial.X).map (pderivDualHom (specAB k) pNew) =
        parentMatrix atts rε := by
      rw [map_parentMatrix]; congr 1
      funext q
      simp only [Function.comp_apply, rε, ratesSpec, pderivDualHom, MvPolynomial.eval₂Hom_X', DualNumber.eps]
    let B : Matrix (Fin (6 + k + 1)) (Fin (6 + k + 1)) (Polynomial R) :=
      charPolyMatrix (parentMatrix atts ratesSpec)
    let E : Matrix (Fin (6 + k + 1)) (Fin (6 + k + 1)) R :=
      fun i j =>
        if j = srcV.castSucc then
          if i = srcV.castSucc then 1 else if i = Fin.last (6 + k) then -1 else 0
        else 0
    have hchar_rank1 : charPolyMatrix (parentMatrix atts rε) =
        B.map (Polynomial.mapRingHom (TrivSqZeroExt.inlHom R R)) +
        Matrix.of (fun i j => Polynomial.C (TrivSqZeroExt.inr (E i j))) :=
      parentMatrix_succ_rank1_dual atts ratesSpec hα0 hβ0 isBeta
    let toDP : Polynomial (DualNumber R) →+* DualNumber (Polynomial R) :=
      { toFun := fun f => TrivSqZeroExt.inl (f.map (TrivSqZeroExt.fstHom R R R)) +
          TrivSqZeroExt.inr (sndPoly f)
        map_one' := by
          apply TrivSqZeroExt.ext
          · simp
          · apply Polynomial.ext; intro n
            simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
              zero_add, sndPoly_coeff, Polynomial.coeff_one, TrivSqZeroExt.snd_one]
            split_ifs <;> simp
        map_mul' := fun f g => by
          apply TrivSqZeroExt.ext
          · simp
          · apply Polynomial.ext; intro n
            simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
              zero_add, sndPoly_coeff, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add,
              TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero, smul_eq_mul, op_smul_eq_mul,
              Polynomial.coeff_add, Polynomial.coeff_mul, Polynomial.coeff_map,
              TrivSqZeroExt.fstHom_apply, TrivSqZeroExt.snd_sum]
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro x _
            rfl
        map_zero' := by
          apply TrivSqZeroExt.ext
          · simp
          · apply Polynomial.ext; intro n
            simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
              zero_add, sndPoly_coeff, Polynomial.coeff_zero, TrivSqZeroExt.snd_zero]
        map_add' := fun f g => by
          apply TrivSqZeroExt.ext
          · simp
          · apply Polynomial.ext; intro n
            simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
              zero_add, sndPoly_coeff, Polynomial.coeff_add] }
    have htoDP_char : (charPolyMatrix (parentMatrix atts rε)).map toDP =
        B.map (TrivSqZeroExt.inlHom (Polynomial R) (Polynomial R)) +
        (E.map Polynomial.C).map TrivSqZeroExt.inr := by
      apply Matrix.ext; intro a b
      rw [Matrix.map_apply, hchar_rank1]
      apply TrivSqZeroExt.ext
      · apply Polynomial.ext; intro n
        simp [toDP, Matrix.add_apply, Matrix.map_apply, Matrix.of_apply, Polynomial.coeff_add,
          Polynomial.coeff_map, Polynomial.coeff_C]
      · apply Polynomial.ext; intro n
        simp only [toDP, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
          TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
          sndPoly_coeff, Matrix.add_apply, Matrix.map_apply, Matrix.of_apply,
          Polynomial.coeff_add, Polynomial.coeff_map, Polynomial.coeff_C,
          TrivSqZeroExt.inlHom_apply, add_zero]
        split_ifs <;> simp
    -- Apply `dual_adjugate_snd_identity` to `B` and `E.map Polynomial.C` at `(liftBase (k+1) 2, liftBase (k+1) inIdx)`!
    have hid := dual_adjugate_snd_identity B (E.map Polynomial.C)
      (liftBase (k + 1) 2) (liftBase (k + 1) inIdx)
    dsimp only at hid
    rw [← htoDP_char] at hid
    have hdet_toDP : ∀ M : Matrix (Fin (6 + k + 1)) (Fin (6 + k + 1)) (Polynomial (DualNumber R)),
        (M.map toDP).det = toDP M.det := by
      intro M
      simp only [Matrix.det_apply, map_sum, Units.smul_def, map_zsmul, map_prod, Matrix.map_apply]
    have hadj_toDP : ∀ (M : Matrix (Fin (6 + k + 1)) (Fin (6 + k + 1)) (Polynomial (DualNumber R))) i j,
        (M.map toDP).adjugate i j = toDP (M.adjugate i j) := by
      intro M i j
      rw [Matrix.adjugate_apply, Matrix.adjugate_apply, ← hdet_toDP]
      congr 1; apply Matrix.ext; intro a b
      by_cases haj : a = j
      · subst haj
        by_cases hbi : b = i
        · subst hbi; simp [Matrix.map_apply, Matrix.updateRow_self, Pi.single_eq_same, map_one]
        · simp [Matrix.map_apply, Matrix.updateRow_self, Pi.single_eq_of_ne hbi, map_zero]
      · simp [Matrix.map_apply, Matrix.updateRow_apply, haj]
    rw [hdet_toDP, hadj_toDP] at hid
    -- Note `(toDP f).snd = sndPoly f`!
    have htoDP_snd : ∀ f, (toDP f).snd = sndPoly f := fun f => by simp [toDP]
    simp only [htoDP_snd] at hid
    -- Compute `B.det` and `B.adjugate` using `parentMatrix_succ_zeroAB` + `blockUpper_last`!
    have hblk := parentMatrix_succ_zeroAB atts ratesSpec hα0 hβ0
    have hB_bot : ∀ j : Fin (6 + k), B (Fin.last (6 + k)) j.castSucc = 0 := by
      intro j; simp [B, charPolyMatrix, Matrix.diagonal_apply, (Fin.castSucc_ne_last j).symm,
        hblk.2.2.1 j]
    have hB_ll : B (Fin.last (6 + k)) (Fin.last (6 + k)) = Polynomial.X + Polynomial.C ρ := by
      simp [B, charPolyMatrix, Matrix.diagonal_apply, hblk.2.2.2, hρ_val, sub_neg_eq_add]
    have hB_sub : B.submatrix Fin.castSucc Fin.castSucc = Mk := by
      apply Matrix.ext; intro i j
      simp only [B, Mk, Ak, Matrix.submatrix_apply, charPolyMatrix, Matrix.sub_apply,
        Matrix.diagonal_apply, Matrix.map_apply, Fin.castSucc_inj]
      rw [hblk.1 i j, hrates'_val]
    have hB_col : ∀ l : Fin (6 + k), B l.castSucc (Fin.last (6 + k)) =
        if l = vRet then -Polynomial.C ρ else 0 := by
      intro l
      simp only [B, charPolyMatrix, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.map_apply,
        if_neg (Fin.castSucc_ne_last l), zero_sub, hblk.2.1 l, hρ_val]
      split_ifs <;> simp [vRet]
    have hB_det : B.det = (Polynomial.X + Polynomial.C ρ) * Dk := by
      rw [det_blockUpper_last B hB_bot, hB_ll, hB_sub]; rfl
    have hB_adj_cc : ∀ a b : Fin (6 + k), B.adjugate a.castSucc b.castSucc =
        (Polynomial.X + Polynomial.C ρ) * Mk.adjugate a b := by
      intro a b
      rw [adjugate_blockUpper_last_castSucc_castSucc B hB_bot, hB_ll, hB_sub]
    have hB_adj_cl : ∀ a : Fin (6 + k), B.adjugate a.castSucc (Fin.last (6 + k)) =
        Polynomial.C ρ * Mk.adjugate a vRet := by
      intro a
      rw [adjugate_blockUpper_last_castSucc_last B hB_bot, hB_sub]
      simp_rw [hB_col]
      rw [Finset.sum_eq_single vRet]
      · simp; ring
      · intro l _ hl; simp [hl]
      · intro h; exact (h (Finset.mem_univ vRet)).elim
    -- Evaluate `-(B.adjugate * E.map C * B.adjugate) (liftBase (k+1) 2) (liftBase (k+1) inIdx)`!
    have h2 : liftBase (k + 1) 2 = (liftBase k 2).castSucc := Fin.ext rfl
    have hin : liftBase (k + 1) inIdx = (liftBase k inIdx).castSucc := Fin.ext rfl
    have hquad : -((B.adjugate * E.map Polynomial.C * B.adjugate)
        (liftBase (k + 1) 2) (liftBase (k + 1) inIdx)) =
        (Polynomial.X + Polynomial.C ρ) *
          ((Polynomial.C ρ * Mk.adjugate (liftBase k 2) vRet -
            (Polynomial.X + Polynomial.C ρ) * Mk.adjugate (liftBase k 2) srcV) *
           Mk.adjugate srcV (liftBase k inIdx)) := by
      rw [h2, hin]
      have hmid : ∀ x : Fin (6 + k + 1),
          (∑ y : Fin (6 + k + 1), B.adjugate (liftBase k 2).castSucc y *
            Polynomial.C (if x = srcV.castSucc then
              if y = srcV.castSucc then 1 else if y = Fin.last (6 + k) then -1 else 0 else 0)) =
          if x = srcV.castSucc then
            B.adjugate (liftBase k 2).castSucc srcV.castSucc -
              B.adjugate (liftBase k 2).castSucc (Fin.last (6 + k))
          else 0 := by
        intro x
        by_cases hx : x = srcV.castSucc
        · subst hx
          simp only [↓reduceIte]
          rw [Fin.sum_univ_castSucc]
          have hfirst : (∑ y : Fin (6 + k), B.adjugate (liftBase k 2).castSucc y.castSucc *
              Polynomial.C (if y.castSucc = srcV.castSucc then 1
                else if y.castSucc = Fin.last (6 + k) then -1 else 0)) =
              B.adjugate (liftBase k 2).castSucc srcV.castSucc := by
            rw [Finset.sum_eq_single srcV]
            · simp
            · intro y _ hy
              simp [Fin.castSucc_inj, hy, Fin.castSucc_ne_last]
            · intro h; exact (h (Finset.mem_univ srcV)).elim
          rw [hfirst, if_neg (Fin.castSucc_ne_last srcV).symm, if_pos rfl, map_neg, map_one]
          ring
        · simp [hx]
      have hquad_pos : (B.adjugate * E.map Polynomial.C * B.adjugate)
          (liftBase k 2).castSucc (liftBase k inIdx).castSucc =
          (Polynomial.X + Polynomial.C ρ) *
            (((Polynomial.X + Polynomial.C ρ) * Mk.adjugate (liftBase k 2) srcV -
              Polynomial.C ρ * Mk.adjugate (liftBase k 2) vRet) *
             Mk.adjugate srcV (liftBase k inIdx)) := by
        simp only [Matrix.mul_apply, Matrix.map_apply, E]
        trans (∑ x : Fin (6 + k + 1),
          (if x = srcV.castSucc then
            B.adjugate (liftBase k 2).castSucc srcV.castSucc -
              B.adjugate (liftBase k 2).castSucc (Fin.last (6 + k))
          else 0) * B.adjugate x (liftBase k inIdx).castSucc)
        · exact Finset.sum_congr rfl (fun x _ => congrArg (· * _) (hmid x))
        · rw [Finset.sum_eq_single srcV.castSucc]
          · rw [if_pos rfl, hB_adj_cc, hB_adj_cl, hB_adj_cc]; ring
          · intro x _ hx; rw [if_neg hx, zero_mul]
          · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hquad_pos]; ring
    rw [hB_det, hquad, h2, hin, hB_adj_cc] at hid
    -- Cancel `(Polynomial.X + Polynomial.C ρ) ≠ 0` in the integral domain `Polynomial R`!
    have hXρ_ne : (Polynomial.X + Polynomial.C ρ : Polynomial R) ≠ 0 := by
      intro h0
      have h1 := congrArg (fun f : Polynomial R => f.coeff 1) h0
      simp at h1
    have hcancel : Dk * sndPoly (numerPoly (parentMatrix atts rε) (liftBase (k + 1) 2) (liftBase (k + 1) inIdx)) -
        sndPoly (denomPoly (parentMatrix atts rε)) * Njk =
        (Polynomial.C ρ * Mk.adjugate (liftBase k 2) vRet -
          (Polynomial.X + Polynomial.C ρ) * Mk.adjugate (liftBase k 2) srcV) *
        Mk.adjugate srcV (liftBase k inIdx) := by
      apply mul_left_cancel₀ hXρ_ne
      calc (Polynomial.X + Polynomial.C ρ) *
            (Dk * sndPoly (numerPoly (parentMatrix atts rε) (liftBase (k + 1) 2) (liftBase (k + 1) inIdx)) -
             sndPoly (denomPoly (parentMatrix atts rε)) * Njk)
          = (Polynomial.X + Polynomial.C ρ) * Dk *
              sndPoly (numerPoly (parentMatrix atts rε) (liftBase (k + 1) 2) (liftBase (k + 1) inIdx)) -
            sndPoly (denomPoly (parentMatrix atts rε)) *
              ((Polynomial.X + Polynomial.C ρ) * Mk.adjugate (liftBase k 2) (liftBase k inIdx)) := by
              simp only [Njk, numerPoly, Mk]; ring
        _ = (Polynomial.X + Polynomial.C ρ) *
              ((Polynomial.C ρ * Mk.adjugate (liftBase k 2) vRet -
                (Polynomial.X + Polynomial.C ρ) * Mk.adjugate (liftBase k 2) srcV) *
               Mk.adjugate srcV (liftBase k inIdx)) := hid
    have hev := congrArg (Polynomial.eval (-ρ)) hcancel
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_C, neg_add_cancel, zero_mul, sub_zero] at hev
    have hQ0 : Q 0 colC = (sndPoly (denomPoly (parentMatrix atts rε))).eval (-ρ) := by
      change P (Sum.inr 0) (Sum.inr colC) = _; rw [hpe.2.2.2.1, hAε]
    have hQi : Q rowI colC =
        (sndPoly (numerPoly (parentMatrix atts rε) (liftBase (k + 1) 2) (liftBase (k + 1) inIdx))).eval (-ρ) := by
      rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · change P (Sum.inr 1) (Sum.inr colC) = _; rw [hpe.2.2.2.2.1, hAε]
      · change P (Sum.inr 2) (Sum.inr colC) = _; rw [hpe.2.2.2.2.2, hAε]
    rw [hQ0, hQi]
    exact hev
  -- Combine via `det_quotient_3x3`!
  have hQ_det_eq : (Dk.eval (-ρ)) ^ 2 * Q.det =
      Dk.eval (-ρ) * (ρ ^ 2 * ((Mk.adjugate (liftBase k 2) vRet).eval (-ρ)) ^ 2 *
        ((Mk.adjugate (liftBase k (atts (Fin.last k)).src1) (liftBase k 0)).eval (-ρ) *
         (Mk.adjugate (liftBase k (atts (Fin.last k)).src2) (liftBase k 4)).eval (-ρ) -
         (Mk.adjugate (liftBase k (atts (Fin.last k)).src2) (liftBase k 0)).eval (-ρ) *
         (Mk.adjugate (liftBase k (atts (Fin.last k)).src1) (liftBase k 4)).eval (-ρ))) := by
    have hQmat : Q = !![Q 0 0, Q 0 1, Dk.eval (-ρ);
                        Q 1 0, Q 1 1, NUk.eval (-ρ);
                        Q 2 0, Q 2 1, NVk.eval (-ρ)] := by
      ext r c; fin_cases r <;> fin_cases c <;> simp [hQ_col2.1, hQ_col2.2.1, hQ_col2.2.2]
    rw [hQmat, det_quotient_3x3]
    have h0U := hQ_ab false 0 1 (Or.inl ⟨rfl, rfl⟩)
    have h0V := hQ_ab false 4 2 (Or.inr ⟨rfl, rfl⟩)
    have h1U := hQ_ab true 0 1 (Or.inl ⟨rfl, rfl⟩)
    have h1V := hQ_ab true 4 2 (Or.inr ⟨rfl, rfl⟩)
    simp only [Bool.false_eq_true, ↓reduceIte] at h0U h0V h1U h1V
    change Dk.eval (-ρ) * Q 1 0 - Q 0 0 * NUk.eval (-ρ) = _ at h0U
    change Dk.eval (-ρ) * Q 2 0 - Q 0 0 * NVk.eval (-ρ) = _ at h0V
    change Dk.eval (-ρ) * Q 1 1 - Q 0 1 * NUk.eval (-ρ) = _ at h1U
    change Dk.eval (-ρ) * Q 2 1 - Q 0 1 * NVk.eval (-ρ) = _ at h1V
    rw [h0U, h0V, h1U, h1V]
    ring
  -- Now evaluate at `t = 0`, `baseOnlyRates k` on `DeletedParam k`, and `ρ = 1`!
  let evT0 : MvPolynomial (ParentParam k ⊕ Unit) ℚ →+* MvPolynomial (DeletedParam k ⊕ Unit) ℚ :=
    MvPolynomial.eval₂Hom MvPolynomial.C (fun x : ParentParam k ⊕ Unit =>
      match x with
      | Sum.inl (Sum.inl j) =>
          if h : j.val < 13 then MvPolynomial.X (Sum.inl (Sum.inl ⟨j.val, h⟩)) else 0
      | Sum.inl (Sum.inr y) => MvPolynomial.X (Sum.inl (Sum.inr y))
      | Sum.inr () => MvPolynomial.X (Sum.inr ()))
  dsimp only
  intro hQ0
  let pt : DeletedParam k ⊕ Unit → ℚ
    | Sum.inl dp => baseOnlyRates k dp
    | Sum.inr () => 1
  let evPt : MvPolynomial (ParentParam k ⊕ Unit) ℚ →+* ℚ := (MvPolynomial.eval pt).comp evT0
  have hev_Q0 : evPt Q.det = 0 := by
    change MvPolynomial.eval pt (MvPolynomial.eval₂ MvPolynomial.C _ Q.det) = 0
    rw [hQ0, map_zero]
  have hev_id := congrArg evPt hQ_det_eq
  rw [map_mul, hev_Q0, mul_zero] at hev_id
  -- Compute `evPt` of `ρ`, `Dk.eval (-ρ)`, and `Mk.adjugate ... eval (-ρ)`!
  have hev_ρ : evPt ρ = 1 := by
    dsimp only [evPt, evT0, ρ, R]
    rw [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', MvPolynomial.eval_X]
  have hAk_ev : Ak.map evPt = deletedMatrix atts' (baseOnlyRates k) := by
    rw [show Ak = parentMatrix atts' (fun q => emb (MvPolynomial.X q)) from rfl, map_parentMatrix]
    unfold deletedMatrix; congr 1; funext q
    cases q with
    | inl j =>
      by_cases hj : j.val < 13
      · dsimp only [Function.comp_apply, evPt, evT0, emb, R]
        rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_X, RingHom.comp_apply,
          MvPolynomial.eval₂Hom_X']
        simp [hj, MvPolynomial.eval_X, extendDeletedRates, pt]
      · dsimp only [Function.comp_apply, evPt, evT0, emb, R]
        rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_X, RingHom.comp_apply,
          MvPolynomial.eval₂Hom_X']
        simp [hj, extendDeletedRates]
    | inr y =>
      dsimp only [Function.comp_apply, evPt, evT0, emb, R]
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_X, RingHom.comp_apply,
        MvPolynomial.eval₂Hom_X']
      simp [MvPolynomial.eval_X, extendDeletedRates, pt]
  have hMk_ev : (Mk.map (Polynomial.mapRingHom evPt)).map (Polynomial.evalRingHom (-1)) =
      (charPolyMatrix (deletedMatrix atts' (baseOnlyRates k))).map (Polynomial.evalRingHom (-1)) := by
    apply Matrix.ext; intro a b
    have hab : evPt (Ak a b) = deletedMatrix atts' (baseOnlyRates k) a b := congrFun (congrFun hAk_ev a) b
    simp only [Mk, charPolyMatrix, Matrix.map_apply, Matrix.sub_apply, Matrix.diagonal_apply,
      Polynomial.coe_mapRingHom, Polynomial.map_sub, Polynomial.map_C,
      Polynomial.coe_evalRingHom, Polynomial.eval_sub, Polynomial.eval_C]
    rw [hab]
    split_ifs <;> simp
  have hev_poly : ∀ f : Polynomial R, evPt (f.eval (-ρ)) = (f.map evPt).eval (-1) := by
    intro f
    rw [Polynomial.eval_map]
    have h1 := Polynomial.hom_eval₂ f (RingHom.id R) evPt (-ρ)
    rw [RingHom.comp_id, map_neg, hev_ρ] at h1
    exact h1
  have hev_Dk : evPt (Dk.eval (-ρ)) =
      ((charPolyMatrix (deletedMatrix atts' (baseOnlyRates k))).map (Polynomial.evalRingHom (-1))).det := by
    rw [hev_poly]
    change (Polynomial.evalRingHom (-1)) (Polynomial.mapRingHom evPt Mk.det) = _
    rw [RingHom.map_det, RingHom.map_det]
    exact congrArg Matrix.det hMk_ev
  have hev_adj : ∀ a b : Fin 6, evPt ((Mk.adjugate (liftBase k a) (liftBase k b)).eval (-ρ)) =
      ((charPolyMatrix (deletedMatrix atts' (baseOnlyRates k))).map (Polynomial.evalRingHom (-1))).adjugate
        (liftBase k a) (liftBase k b) := by
    intro a b
    rw [hev_poly]
    change ((Polynomial.evalRingHom (-1)).mapMatrix
      ((Polynomial.mapRingHom evPt).mapMatrix Mk.adjugate)) (liftBase k a) (liftBase k b) = _
    rw [RingHom.map_adjugate, RingHom.map_adjugate]
    exact congrFun (congrFun (congrArg Matrix.adjugate hMk_ev) (liftBase k a)) (liftBase k b)
  have hcert := charPolyMatrix_baseOnly_eval_neg_one atts'
  simp only [map_mul, map_sub, map_pow, hev_ρ, hev_Dk, vRet, hev_adj, hcert.1, hcert.2] at hev_id
  -- Every factor on RHS is a nonzero rational number!
  have h1 : (-1 : ℚ) ^ k * (-604752 : ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero k (by norm_num)) (by norm_num)
  have h2 : (baseDeletedM1Adj 2 (retVertex (atts (Fin.last k)).retIsV) : ℚ) ≠ 0 := by
    exact_mod_cast baseDeletedM1Adj_O_ret_ne_zero (atts (Fin.last k)).retIsV
  have h3 : (baseDeletedM1Adj (atts (Fin.last k)).src1 0 : ℚ) *
      (baseDeletedM1Adj (atts (Fin.last k)).src2 4 : ℚ) -
      (baseDeletedM1Adj (atts (Fin.last k)).src2 0 : ℚ) *
      (baseDeletedM1Adj (atts (Fin.last k)).src1 4 : ℚ) ≠ 0 := by
    exact_mod_cast baseDeletedM1Adj_valid_minor_ne_zero (atts (Fin.last k)) (hvalid (Fin.last k))
  have hrhs_ne : ((-1 : ℚ) ^ k * -604752) *
      (1 ^ 2 * ((-1 : ℚ) ^ k * (baseDeletedM1Adj 2 (retVertex (atts (Fin.last k)).retIsV) : ℚ)) ^ 2 *
        (((-1 : ℚ) ^ k * (baseDeletedM1Adj (atts (Fin.last k)).src1 0 : ℚ)) *
         ((-1 : ℚ) ^ k * (baseDeletedM1Adj (atts (Fin.last k)).src2 4 : ℚ)) -
         ((-1 : ℚ) ^ k * (baseDeletedM1Adj (atts (Fin.last k)).src2 0 : ℚ)) *
         ((-1 : ℚ) ^ k * (baseDeletedM1Adj (atts (Fin.last k)).src1 4 : ℚ)))) ≠ 0 := by
    have hfactor : (((-1 : ℚ) ^ k * (baseDeletedM1Adj (atts (Fin.last k)).src1 0 : ℚ)) *
         ((-1 : ℚ) ^ k * (baseDeletedM1Adj (atts (Fin.last k)).src2 4 : ℚ)) -
         ((-1 : ℚ) ^ k * (baseDeletedM1Adj (atts (Fin.last k)).src2 0 : ℚ)) *
         ((-1 : ℚ) ^ k * (baseDeletedM1Adj (atts (Fin.last k)).src1 4 : ℚ))) =
        ((-1 : ℚ) ^ k) ^ 2 *
          ((baseDeletedM1Adj (atts (Fin.last k)).src1 0 : ℚ) *
           (baseDeletedM1Adj (atts (Fin.last k)).src2 4 : ℚ) -
           (baseDeletedM1Adj (atts (Fin.last k)).src2 0 : ℚ) *
           (baseDeletedM1Adj (atts (Fin.last k)).src1 4 : ℚ)) := by ring
    rw [hfactor]
    apply mul_ne_zero h1
    apply mul_ne_zero
    · apply mul_ne_zero (by norm_num)
      exact pow_ne_zero 2 (mul_ne_zero (pow_ne_zero k (by norm_num)) h2)
    · exact mul_ne_zero (pow_ne_zero 2 (pow_ne_zero k (by norm_num))) h3
  exact hrhs_ne hev_id.symm

/-! ### 6. Induction Over All `k : ℕ` (`det J ≠ 0`, `¬ t^2 ∣ det J`, `genRank J_del = 3n - 5`) -/

/-- Relation between `deletedJacobian` and `evalZeroT` applied to `parentJacobian`:
for every deleted parameter `p : DeletedParam k`, `deletedJacobian atts s p = evalZeroT k (parentJacobian atts s (embedDeletedParam k p))`. -/
def embedDeletedParam (k : ℕ) : DeletedParam k → ParentParam k
  | Sum.inl j => Sum.inl j.castSucc
  | Sum.inr x => Sum.inr x

lemma deletedJacobian_eq_evalZeroT_parentJacobian {k : ℕ} (atts : Fin k → Attachment)
    (s : CoeffSlot k) (p : DeletedParam k) :
    deletedJacobian atts s p = evalZeroT k (parentJacobian atts s (embedDeletedParam k p)) := by
  have h1 := (pderivDualHom_fst_snd (RingHom.id (MvPolynomial (DeletedParam k) ℚ)) p
    (deletedCoeffMap atts s)).2
  have h2 := (pderivDualHom_fst_snd (evalZeroT k) (embedDeletedParam k p)
    (parentCoeffMap atts s)).2
  change deletedJacobian atts s p = _
  simp only [deletedJacobian, parentJacobian, RingHom.id_apply] at h1 h2 ⊢
  rw [← h1, ← h2]
  have hmat : (deletedMatrix atts MvPolynomial.X).map
        (pderivDualHom (RingHom.id (MvPolynomial (DeletedParam k) ℚ)) p) =
      (parentMatrix atts MvPolynomial.X).map
        (pderivDualHom (evalZeroT k) (embedDeletedParam k p)) := by
    rw [deletedMatrix, map_parentMatrix, map_parentMatrix]
    congr 1; funext q
    cases q with
    | inl j =>
      by_cases hj : j.val < 13
      · have heq : (Sum.inl j : ParentParam k) = embedDeletedParam k (Sum.inl ⟨j.val, hj⟩) := by
          simp [embedDeletedParam, Fin.ext_iff]
        have hiff : (Sum.inl ⟨j.val, hj⟩ : DeletedParam k) = p ↔
            (Sum.inl j : ParentParam k) = embedDeletedParam k p := by
          cases p with
          | inl j' => simp [embedDeletedParam, Fin.ext_iff]
          | inr _ => simp [embedDeletedParam]
        simp [extendDeletedRates, hj, pderivDualHom, evalZeroT, hiff]
      · have hne : (Sum.inl j : ParentParam k) ≠ embedDeletedParam k p := by
          cases p with
          | inl j' => intro h; simp [embedDeletedParam, Fin.ext_iff] at h; omega
          | inr _ => simp [embedDeletedParam]
        simp [extendDeletedRates, hj, pderivDualHom, evalZeroT, hne]
    | inr x =>
      have hiff : (Sum.inr x : DeletedParam k) = p ↔
          (Sum.inr x : ParentParam k) = embedDeletedParam k p := by
        cases p with
        | inl _ => simp [embedDeletedParam]
        | inr y => simp [embedDeletedParam]
      simp [extendDeletedRates, pderivDualHom, evalZeroT, hiff]
  have hchar : (charPolyMatrix (deletedMatrix atts MvPolynomial.X)).map
        (Polynomial.mapRingHom (pderivDualHom (RingHom.id _) p)) =
      (charPolyMatrix (parentMatrix atts MvPolynomial.X)).map
        (Polynomial.mapRingHom (pderivDualHom (evalZeroT k) (embedDeletedParam k p))) := by
    apply Matrix.ext; intro a b
    have hab := congrFun (congrFun hmat a) b
    simp only [Matrix.map_apply] at hab
    simp only [charPolyMatrix, Matrix.map_apply, Matrix.sub_apply, Matrix.diagonal_apply,
      Polynomial.coe_mapRingHom, Polynomial.map_sub, Polynomial.map_C, hab]
    split_ifs <;> simp
  rcases s with d | (d | d)
  · simp only [deletedCoeffMap, parentCoeffMap, coeffMapAt, denomPoly, ← Polynomial.coeff_map]
    have hd := congrArg Matrix.det hchar
    change ((Polynomial.mapRingHom _).mapMatrix _).det = ((Polynomial.mapRingHom _).mapMatrix _).det at hd
    rw [← RingHom.map_det, ← RingHom.map_det] at hd
    exact congrArg (fun f => (f.coeff d.val).snd) hd
  · simp only [deletedCoeffMap, parentCoeffMap, coeffMapAt, numerPoly, ← Polynomial.coeff_map]
    have ha := congrArg (fun M => M.adjugate (liftBase k 2) (liftBase k 0)) hchar
    change ((Polynomial.mapRingHom _).mapMatrix _).adjugate _ _ =
      ((Polynomial.mapRingHom _).mapMatrix _).adjugate _ _ at ha
    rw [← RingHom.map_adjugate, ← RingHom.map_adjugate] at ha
    exact congrArg (fun f => (f.coeff d.val).snd) ha
  · simp only [deletedCoeffMap, parentCoeffMap, coeffMapAt, numerPoly, ← Polynomial.coeff_map]
    have ha := congrArg (fun M => M.adjugate (liftBase k 2) (liftBase k 4)) hchar
    change ((Polynomial.mapRingHom _).mapMatrix _).adjugate _ _ =
      ((Polynomial.mapRingHom _).mapMatrix _).adjugate _ _ at ha
    rw [← RingHom.map_adjugate, ← RingHom.map_adjugate] at ha
    exact congrArg (fun f => (f.coeff d.val).snd) ha

/-- Algebraic induction theorem: for every `k : ℕ` and valid `atts : Fin k → Attachment`,
`det J_F ≠ 0`, `¬ t^2 ∣ det J_F`, and `genRank (deletedJacobian atts) = 3 * (6 + k) - 5`. -/
lemma algebraic_induction_all_k :
    ∀ {k : ℕ} (atts : Fin k → Attachment) (_hvalid : ∀ w, IsValidAttachment (atts w)),
      parentJacobianDet atts ≠ 0 ∧
      ¬ ((MvPolynomial.X (Sum.inl (13 : Fin 14)) : MvPolynomial (ParentParam k) ℚ) ^ 2 ∣
          parentJacobianDet atts) ∧
      genRank (deletedJacobian atts) = 3 * (6 + k) - 5
  | 0, atts, _ => by
    have hatts : atts = Fin.elim0 := funext (fun w => Fin.elim0 w)
    subst hatts
    have hcert := base_n6_exact_certificates
    have hdet_ne : parentJacobianDet Fin.elim0 ≠ 0 := by
      intro h0
      have h1 := hcert.1
      rw [h0, map_zero] at h1
      norm_num at h1
    have hnot_t2 : ¬ ((MvPolynomial.X (Sum.inl (13 : Fin 14)) : MvPolynomial (ParentParam 0) ℚ) ^ 2 ∣
        parentJacobianDet Fin.elim0) := by
      rintro ⟨g, hg⟩
      have h1 := hcert.2.2.1
      rw [hg, map_mul, map_pow, MvPolynomial.aeval_X] at h1
      have hbp : basePolyPoint (Sum.inl (13 : Fin 14)) = Polynomial.X := by simp [basePolyPoint]
      rw [hbp, sq, mul_assoc, Polynomial.coeff_X_mul, Polynomial.coeff_X_mul_zero] at h1
      norm_num at h1
    have hdel_rank : genRank (deletedJacobian Fin.elim0) = 13 := by
      let K := FractionRing (MvPolynomial (DeletedParam 0) ℚ)
      let ι : MvPolynomial (DeletedParam 0) ℚ →+* K := algebraMap _ _
      let M := (deletedJacobian Fin.elim0).map ι
      have hle : M.rank ≤ 13 := by
        have h1 : M.rank ≤ Fintype.card (DeletedParam 0) := by
          calc M.rank = Module.finrank K (LinearMap.range M.mulVecLin) := rfl
            _ ≤ Module.finrank K (DeletedParam 0 → K) := LinearMap.finrank_range_le M.mulVecLin
            _ = Fintype.card (DeletedParam 0) := Module.finrank_pi K
        simpa [Fintype.card_sum, Fintype.card_prod] using h1
      have hminor_ne : baseDeletedMinorDet ≠ 0 := by
        intro h0
        have h4 := hcert.2.2.2
        rw [h0, map_zero] at h4
        norm_num at h4
      have hminorK_ne : ((M.submatrix
          (fun i : Fin 13 => (slotEquivParam 0).symm (Sum.inl i.succ))
          (fun j : Fin 13 => (Sum.inl j : DeletedParam 0)))).det ≠ 0 := by
        change (ι.mapMatrix ((deletedJacobian Fin.elim0).submatrix
          (fun i : Fin 13 => (slotEquivParam 0).symm (Sum.inl i.succ))
          (fun j : Fin 13 => (Sum.inl j : DeletedParam 0)))).det ≠ 0
        rw [← RingHom.map_det]
        intro h0
        exact hminor_ne (IsFractionRing.injective _ K (by rw [baseDeletedMinorDet, map_zero]; exact h0))
      have hge : 13 ≤ M.rank := by
        let subM := M.submatrix
          (fun i : Fin 13 => (slotEquivParam 0).symm (Sum.inl i.succ))
          (fun j : Fin 13 => (Sum.inl j : DeletedParam 0))
        have hker : LinearMap.ker M.mulVecLin = ⊥ := by
          rw [LinearMap.ker_eq_bot']
          intro v hv
          let v13 : Fin 13 → K := fun j => v (Sum.inl j)
          have hv13 : subM.mulVec v13 = 0 := by
            ext i
            have hi := congrFun hv ((slotEquivParam 0).symm (Sum.inl i.succ))
            simpa [subM, v13, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using hi
          have hunit : IsUnit subM.det := isUnit_iff_ne_zero.mpr hminorK_ne
          have hv13_0 : v13 = 0 := by
            calc v13 = (1 : Matrix (Fin 13) (Fin 13) K).mulVec v13 := (Matrix.one_mulVec v13).symm
              _ = (subM⁻¹ * subM).mulVec v13 := by rw [Matrix.nonsing_inv_mul _ hunit]
              _ = subM⁻¹.mulVec (subM.mulVec v13) := (Matrix.mulVec_mulVec _ _ _).symm
              _ = 0 := by rw [hv13, Matrix.mulVec_zero]
          funext p
          cases p with
          | inl j => exact congrFun hv13_0 j
          | inr x => exact Fin.elim0 x.1
        have hfr := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
        rw [hker, finrank_bot, add_zero, Module.finrank_pi, Fintype.card_sum, Fintype.card_fin,
          Fintype.card_prod, Fintype.card_fin, zero_mul, add_zero] at hfr
        exact le_of_eq hfr.symm
      exact le_antisymm hle hge
    exact ⟨hdet_ne, hnot_t2, hdel_rank⟩
  | k + 1, atts, hvalid => by
    let atts' : Fin k → Attachment := fun w => atts w.castSucc
    have hvalid' : ∀ w, IsValidAttachment (atts' w) := fun w => hvalid w.castSucc
    obtain ⟨ih_det, ih_not_t2, ih_del_rank⟩ := algebraic_induction_all_k atts' hvalid'
    have hfac := inductive_block_factorization atts hvalid
    let R := MvPolynomial (ParentParam k ⊕ Unit) ℚ
    let ρ : R := MvPolynomial.X (Sum.inr ())
    let emb : MvPolynomial (ParentParam k) ℚ →+* R := (MvPolynomial.rename Sum.inl).toRingHom
    let P : Matrix (CoeffSlot k ⊕ Fin 3) (ParentParam k ⊕ Fin 3) R :=
      rowTransform k ρ *
        ((parentJacobian atts).map (specAB k)).submatrix id (parentParamSplit k).symm
    let Q : Matrix (Fin 3) (Fin 3) R := fun r c => P (Sum.inr r) (Sum.inr c)
    -- Step A: Relate `specAB k (parentJacobianDet atts)` to `± emb (parentJacobianDet atts') * Q.det`!
    -- Build the square reindexing on `P`: rows `CoeffSlot k ⊕ Fin 3 ≃ ParentParam k ⊕ Fin 3` via `slotEquivParam k ⊕ id`
    let eRowP : ParentParam k ⊕ Fin 3 ≃ CoeffSlot k ⊕ Fin 3 :=
      (slotEquivParam k).symm.sumCongr (Equiv.refl (Fin 3))
    let Psq : Matrix (ParentParam k ⊕ Fin 3) (ParentParam k ⊕ Fin 3) R := P.submatrix eRowP id
    have hPsq_block : Psq = Matrix.fromBlocks
        (emb.mapMatrix ((parentJacobian atts').submatrix (slotEquivParam k).symm id))
        (Matrix.of fun i j => P (Sum.inl ((slotEquivParam k).symm i)) (Sum.inr j))
        0 Q := by
      apply Matrix.ext; intro i j
      cases i with
      | inl i' =>
        cases j with
        | inl j' => exact hfac.1 ((slotEquivParam k).symm i') j'
        | inr j' => rfl
      | inr i' =>
        cases j with
        | inl j' => exact hfac.2.1 i' j'
        | inr j' => rfl
    have hPsq_det : Psq.det = emb (parentJacobianDet atts') * Q.det := by
      rw [hPsq_block, Matrix.det_fromBlocks_zero₂₁, ← RingHom.map_det, parentJacobianDet]
    -- Also `Psq = Tsq * Jsq` (up to row/col permutation of `J`!)
    let Tsq : Matrix (ParentParam k ⊕ Fin 3) (CoeffSlot (k + 1)) R :=
      (rowTransform k ρ).submatrix eRowP id
    let Jsq : Matrix (CoeffSlot (k + 1)) (ParentParam k ⊕ Fin 3) R :=
      ((parentJacobian atts).map (specAB k)).submatrix id (parentParamSplit k).symm
    let eMid : ParentParam k ⊕ Fin 3 ≃ CoeffSlot (k + 1) :=
      (parentParamSplit k).symm.trans (slotEquivParam (k + 1)).symm
    have hPsq_mul' : Psq = (Tsq.submatrix id eMid) * (Jsq.submatrix eMid id) := by
      apply Matrix.ext; intro i j
      simp only [Psq, P, Tsq, Jsq, Matrix.submatrix_apply, Matrix.mul_apply, id_eq]
      exact (Equiv.sum_comp eMid _).symm
    have hJsq_det : (Jsq.submatrix eMid id).det = specAB k (parentJacobianDet atts) := by
      have hre : Jsq.submatrix eMid id =
          ((specAB k).mapMatrix ((parentJacobian atts).submatrix (slotEquivParam (k + 1)).symm id)).reindex
            (parentParamSplit k) (parentParamSplit k) := by
        apply Matrix.ext; intro i j; simp [Jsq, eMid]
      rw [hre, Matrix.det_reindex_self, ← RingHom.map_det, parentJacobianDet]
    have hT_mid_unit : IsUnit (Tsq.submatrix id eMid).det := by
      let M0 : Matrix (CoeffSlot (k + 1)) (CoeffSlot (k + 1)) R :=
        (rowTransform k ρ).submatrix (coeffSlotSplit k) id
      let σ : CoeffSlot (k + 1) ≃ CoeffSlot (k + 1) :=
        ((coeffSlotSplit k).trans eRowP.symm).trans eMid
      have h1 : (Tsq.submatrix id eMid).reindex eMid eMid = M0.submatrix σ.symm id := by
        apply Matrix.ext; intro i j
        simp only [Tsq, M0, σ, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_trans_apply,
          Equiv.symm_symm, Equiv.trans_apply, Equiv.apply_symm_apply, id_eq]
      have hdet1 : (Tsq.submatrix id eMid).det = (M0.submatrix σ.symm id).det := by
        rw [← h1, Matrix.det_reindex_self]
      rw [hdet1, Matrix.det_permute σ.symm M0]
      exact (Units.isUnit (Equiv.Perm.sign σ.symm)).map (Int.castRingHom R) |>.mul
        (rowTransform_det_isUnit k ρ)
    -- Therefore `u * specAB k (parentJacobianDet atts) = emb (parentJacobianDet atts') * Q.det`!
    have hdet_rel : (Tsq.submatrix id eMid).det * specAB k (parentJacobianDet atts) =
        emb (parentJacobianDet atts') * Q.det := by
      rw [← hJsq_det, ← Matrix.det_mul, ← hPsq_mul', hPsq_det]
    -- Show `Q.det ≠ 0` (since its `t = 0` evaluation is nonzero!)
    let evT0 : MvPolynomial (ParentParam k ⊕ Unit) ℚ →+* MvPolynomial (DeletedParam k ⊕ Unit) ℚ :=
      MvPolynomial.eval₂Hom MvPolynomial.C (fun x : ParentParam k ⊕ Unit =>
        match x with
        | Sum.inl (Sum.inl j) =>
            if h : j.val < 13 then MvPolynomial.X (Sum.inl (Sum.inl ⟨j.val, h⟩)) else 0
        | Sum.inl (Sum.inr y) => MvPolynomial.X (Sum.inl (Sum.inr y))
        | Sum.inr () => MvPolynomial.X (Sum.inr ()))
    have hQ_t0_ne : evT0 Q.det ≠ 0 := hfac.2.2
    have hQ_ne : Q.det ≠ 0 := fun h => hQ_t0_ne (by rw [h, map_zero])
    have hemb_det_ne : emb (parentJacobianDet atts') ≠ 0 := by
      intro h0
      apply ih_det
      exact MvPolynomial.rename_injective Sum.inl Sum.inl_injective (by simpa [emb] using h0)
    -- 1. `parentJacobianDet atts ≠ 0`
    have hdet_ne : parentJacobianDet atts ≠ 0 := by
      intro h0
      rw [h0, map_zero, mul_zero] at hdet_rel
      exact mul_ne_zero hemb_det_ne hQ_ne hdet_rel.symm
    -- 2. `¬ (t^2 ∣ parentJacobianDet atts)`
    have hnot_t2 : ¬ ((MvPolynomial.X (Sum.inl (13 : Fin 14)) : MvPolynomial (ParentParam (k + 1)) ℚ) ^ 2 ∣
        parentJacobianDet atts) := by
      rintro ⟨g, hg⟩
      obtain ⟨h, hh⟩ := t_divides_parent_jacobian_det atts' hvalid'
      have hnot_t_h : ¬ ((MvPolynomial.X (Sum.inl (13 : Fin 14)) : MvPolynomial (ParentParam k) ℚ) ∣ h) := by
        rintro ⟨h2, rfl⟩
        exact ih_not_t2 ⟨h2, by rw [hh]; ring⟩
      have heval_h_ne : evalZeroT k h ≠ 0 := fun h0 =>
        hnot_t_h ((X_t_dvd_iff_evalZeroT_eq_zero h).mpr h0)
      have hrel2 : (Tsq.submatrix id eMid).det *
          (MvPolynomial.X (Sum.inl (Sum.inl (13 : Fin 14))) : R) ^ 2 * specAB k g =
          (MvPolynomial.X (Sum.inl (Sum.inl (13 : Fin 14))) : R) * (emb h * Q.det) := by
        have ht_spec : specAB k (MvPolynomial.X (Sum.inl (13 : Fin 14))) =
            (MvPolynomial.X (Sum.inl (Sum.inl (13 : Fin 14))) : R) := by
          simp [specAB, parentParamSplit]
        have ht_emb : emb (MvPolynomial.X (Sum.inl (13 : Fin 14))) =
            (MvPolynomial.X (Sum.inl (Sum.inl (13 : Fin 14))) : R) := by
          simp [emb]
        rw [hg, map_mul, map_pow, ht_spec, hh, map_mul, ht_emb] at hdet_rel
        linear_combination hdet_rel
      have hX_ne : (MvPolynomial.X (Sum.inl (Sum.inl (13 : Fin 14))) : R) ≠ 0 :=
        MvPolynomial.X_ne_zero _
      have hcancel : (Tsq.submatrix id eMid).det *
          (MvPolynomial.X (Sum.inl (Sum.inl (13 : Fin 14))) : R) * specAB k g =
          emb h * Q.det := by
        apply mul_left_cancel₀ hX_ne
        linear_combination hrel2
      have hev0 := congrArg evT0 hcancel
      have hev_t0 : evT0 (MvPolynomial.X (Sum.inl (Sum.inl (13 : Fin 14)))) = 0 := by
        dsimp only [evT0]; rw [MvPolynomial.eval₂Hom_X']; simp
      rw [map_mul, map_mul, hev_t0, mul_zero, zero_mul, map_mul] at hev0
      have hev_emb_all : ∀ p : MvPolynomial (ParentParam k) ℚ,
          evT0 (emb p) = MvPolynomial.rename Sum.inl (evalZeroT k p) := by
        intro p
        induction p using MvPolynomial.induction_on with
        | C a =>
          dsimp only [evT0, emb, evalZeroT]
          rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_C,
            MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_C, MvPolynomial.rename_C]
        | add f1 f2 ih1 ih2 =>
          rw [map_add, map_add, map_add, map_add, ih1, ih2]
        | mul_X f1 q ih1 =>
          rw [map_mul, map_mul, map_mul, map_mul, ih1]
          congr 1
          cases q with
          | inl j =>
            by_cases hj : j.val < 13
            · dsimp only [evT0, emb, evalZeroT]
              rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_X,
                MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
              simp [extendDeletedRates, hj, MvPolynomial.rename_X]
            · dsimp only [evT0, emb, evalZeroT]
              rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_X,
                MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
              simp [extendDeletedRates, hj]
          | inr y =>
            dsimp only [evT0, emb, evalZeroT]
            rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_X,
              MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
            simp [extendDeletedRates, MvPolynomial.rename_X]
      have hev_emb_h : evT0 (emb h) = MvPolynomial.rename Sum.inl (evalZeroT k h) := hev_emb_all h
      rw [hev_emb_h] at hev0
      have hren_ne : (MvPolynomial.rename Sum.inl (evalZeroT k h) : MvPolynomial (DeletedParam k ⊕ Unit) ℚ) ≠ 0 := by
        intro h0
        exact heval_h_ne (MvPolynomial.rename_injective Sum.inl Sum.inl_injective (by simpa using h0))
      exact mul_ne_zero hren_ne hQ_t0_ne hev0.symm
    -- 3. `genRank (deletedJacobian atts) = 3 * (6 + (k + 1)) - 5`!
    have hdel_rank : genRank (deletedJacobian atts) = 3 * (6 + (k + 1)) - 5 := by
      let Kdel := FractionRing (MvPolynomial (DeletedParam (k + 1)) ℚ)
      let ιdel : MvPolynomial (DeletedParam (k + 1)) ℚ →+* Kdel := algebraMap _ _
      let Mdel := (deletedJacobian atts).map ιdel
      have hle : Mdel.rank ≤ 3 * (6 + (k + 1)) - 5 := by
        have h1 : Mdel.rank ≤ Fintype.card (DeletedParam (k + 1)) := by
          calc Mdel.rank = Module.finrank Kdel (LinearMap.range Mdel.mulVecLin) := rfl
            _ ≤ Module.finrank Kdel (DeletedParam (k + 1) → Kdel) :=
                LinearMap.finrank_range_le Mdel.mulVecLin
            _ = Fintype.card (DeletedParam (k + 1)) := Module.finrank_pi Kdel
        have hcard : Fintype.card (DeletedParam (k + 1)) = 3 * (6 + (k + 1)) - 5 := by
          simp [Fintype.card_sum, Fintype.card_prod]; omega
        omega
      -- Show `3 * (6 + (k + 1)) - 5 ≤ Mdel.rank` by specializing `deletedJacobian atts` via `specABDel k`
      -- and multiplying on the left by `rowTransform k ρ_del`!
      let Rdel := MvPolynomial (DeletedParam k ⊕ Unit) ℚ
      let Kspec := FractionRing Rdel
      let ιspec : Rdel →+* Kspec := algebraMap _ _
      let φspec : MvPolynomial (DeletedParam (k + 1)) ℚ →+* Kspec := ιspec.comp (specABDel k)
      -- Note `specABDel k (deletedJacobian atts s p) = evT0 (specAB k (parentJacobian atts s (embedDeletedParam (k+1) p)))`!
      have hcomm_del : ∀ s p,
          specABDel k (deletedJacobian atts s p) =
            evT0 (specAB k (parentJacobian atts s (embedDeletedParam (k + 1) p))) := by
        intro s p
        rw [deletedJacobian_eq_evalZeroT_parentJacobian]
        -- Both `specABDel k ∘ evalZeroT (k + 1)` and `evT0 ∘ specAB k` are `MvPolynomial` ring homs;
        -- check equality on generators!
        have hhom : (specABDel k).comp (evalZeroT (k + 1)) = evT0.comp (specAB k) := by
          apply MvPolynomial.ringHom_ext
          · intro a
            dsimp only [RingHom.comp_apply, specABDel, evalZeroT, evT0, specAB]
            rw [MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_C]
          · intro q
            cases q with
            | inl j =>
              by_cases hj : j.val < 13
              · dsimp only [RingHom.comp_apply, specABDel, evalZeroT, evT0, specAB]
                rw [MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
                simp only [extendDeletedRates, hj, ↓reduceDIte, parentParamSplit, Equiv.coe_fn_mk]
                rw [MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
                simp [deletedParamSplit, hj]
              · dsimp only [RingHom.comp_apply, specABDel, evalZeroT, evT0, specAB]
                rw [MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
                simp only [extendDeletedRates, hj, ↓reduceDIte, map_zero, parentParamSplit, Equiv.coe_fn_mk]
                rw [MvPolynomial.eval₂Hom_X']
                simp [hj]
            | inr y =>
              rcases y with ⟨w, c⟩
              refine Fin.lastCases ?_ ?_ w
              · fin_cases c
                · dsimp only [RingHom.comp_apply, specABDel, evalZeroT, evT0, specAB]
                  rw [MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
                  simp only [extendDeletedRates, parentParamSplit, Equiv.coe_fn_mk, Fin.lastCases_last]
                  rw [MvPolynomial.eval₂Hom_X']
                  simp [deletedParamSplit, Fin.lastCases_last]
                · dsimp only [RingHom.comp_apply, specABDel, evalZeroT, evT0, specAB]
                  rw [MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
                  simp only [extendDeletedRates, parentParamSplit, Equiv.coe_fn_mk, Fin.lastCases_last]
                  rw [MvPolynomial.eval₂Hom_X']
                  simp [deletedParamSplit, Fin.lastCases_last]
                · dsimp only [RingHom.comp_apply, specABDel, evalZeroT, evT0, specAB]
                  rw [MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
                  simp only [extendDeletedRates, parentParamSplit, Equiv.coe_fn_mk, Fin.lastCases_last]
                  rw [MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
                  simp only [deletedParamSplit, Equiv.coe_fn_mk, Fin.lastCases_last]
              · intro w'
                dsimp only [RingHom.comp_apply, specABDel, evalZeroT, evT0, specAB]
                rw [MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
                simp only [extendDeletedRates, parentParamSplit, Equiv.coe_fn_mk, Fin.lastCases_castSucc]
                rw [MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
                simp [deletedParamSplit, Fin.lastCases_castSucc]
        exact congrArg (fun f => f (parentJacobian atts s (embedDeletedParam (k + 1) p))) hhom
      -- Let `Pdel := rowTransform k ρ_del * ((deletedJacobian atts).map (specABDel k)).submatrix id (deletedParamSplit k).symm`
      let ρdel : Rdel := MvPolynomial.X (Sum.inr ())
      let Pdel : Matrix (CoeffSlot k ⊕ Fin 3) (DeletedParam k ⊕ Fin 3) Rdel :=
        rowTransform k ρdel *
          ((deletedJacobian atts).map (specABDel k)).submatrix id (deletedParamSplit k).symm
      have hPdel_eq : ∀ (r : CoeffSlot k ⊕ Fin 3) (c : DeletedParam k ⊕ Fin 3),
          Pdel r c = evT0 (P r (match c with | Sum.inl dp => Sum.inl (embedDeletedParam k dp) | Sum.inr j => Sum.inr j)) := by
        intro r c
        have hT_ev : ∀ a b, rowTransform k ρdel a b = evT0 (rowTransform k ρ a b) := by
          intro a b
          have hsynth : ∀ (d : ℕ) (i j : Fin (d + 1)),
              synthDivMat d ρdel i j = evT0 (synthDivMat d ρ i j) := by
            intro d i j
            have hρ : evT0 ρ = ρdel := by
              dsimp only [evT0, ρ, ρdel, R, Rdel]; rw [MvPolynomial.eval₂Hom_X']
            refine Fin.lastCases ?_ ?_ i
            · simp [synthDivMat, Fin.lastCases_last, hρ]
            · intro i'
              simp only [synthDivMat, Fin.lastCases_castSucc]
              split_ifs <;> simp [hρ]
          rcases a with (i | (i | i)) | a3
          · rcases b with j | (j | j) <;> simp [rowTransform, hsynth]
          · rcases b with j | (j | j) <;> simp [rowTransform, hsynth]
          · rcases b with j | (j | j) <;> simp [rowTransform, hsynth]
          · fin_cases a3
            · rcases b with j | (j | j)
              · change synthDivMat (6 + k) ρdel (Fin.last (6 + k)) j =
                  evT0 (synthDivMat (6 + k) ρ (Fin.last (6 + k)) j)
                exact hsynth _ _ _
              · change (0 : Rdel) = evT0 0; simp
              · change (0 : Rdel) = evT0 0; simp
            · rcases b with j | (j | j)
              · change (0 : Rdel) = evT0 0; simp
              · change synthDivMat (4 + k) ρdel (Fin.last (4 + k)) j =
                  evT0 (synthDivMat (4 + k) ρ (Fin.last (4 + k)) j)
                exact hsynth _ _ _
              · change (0 : Rdel) = evT0 0; simp
            · rcases b with j | (j | j)
              · change (0 : Rdel) = evT0 0; simp
              · change (0 : Rdel) = evT0 0; simp
              · change synthDivMat (4 + k) ρdel (Fin.last (4 + k)) j =
                  evT0 (synthDivMat (4 + k) ρ (Fin.last (4 + k)) j)
                exact hsynth _ _ _
        have hcol_match : (parentParamSplit k).symm (match c with
            | Sum.inl dp => Sum.inl (embedDeletedParam k dp)
            | Sum.inr j => Sum.inr j) =
            embedDeletedParam (k + 1) ((deletedParamSplit k).symm c) := by
          cases c with
          | inl dp =>
            cases dp with
            | inl j => simp [parentParamSplit, deletedParamSplit, embedDeletedParam]
            | inr y => simp [parentParamSplit, deletedParamSplit, embedDeletedParam]
          | inr j => simp [parentParamSplit, deletedParamSplit, embedDeletedParam]
        simp only [Pdel, P, Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.map_apply,
          map_sum, map_mul]
        apply Finset.sum_congr rfl; intro s _
        rw [hT_ev r s, hcomm_del s _, hcol_match]
      -- From `ih_del_rank`, `deletedJacobian atts'` has a nonsingular `(13 + 3k) × (13 + 3k)` minor!
      let K' := FractionRing (MvPolynomial (DeletedParam k) ℚ)
      let M' := (deletedJacobian atts').map (algebraMap (MvPolynomial (DeletedParam k) ℚ) K')
      have hcard_delk : Fintype.card (DeletedParam k) = 3 * (6 + k) - 5 := by
        simp [Fintype.card_sum, Fintype.card_prod]; omega
      -- Since `M'.rank = Fintype.card (DeletedParam k)`, `M'` has full column rank, hence
      -- some subset of `Fintype.card (DeletedParam k)` rows gives a nonsingular square submatrix!
      let eSlotk : Fin (Fintype.card (CoeffSlot k)) ≃ CoeffSlot k := (Fintype.equivFin (CoeffSlot k)).symm
      let eDelk : Fin (Fintype.card (DeletedParam k)) ≃ DeletedParam k :=
        (Fintype.equivFin (DeletedParam k)).symm
      let M'fin : Matrix (Fin (Fintype.card (CoeffSlot k))) (Fin (Fintype.card (DeletedParam k))) K' :=
        M'.submatrix eSlotk eDelk
      have hM'fin_rank : M'fin.rank = Fintype.card (DeletedParam k) := by
        have h1 : M'fin.rank = M'.rank := by
          -- Reindexing rows and columns by equivalences preserves rank!
          have hker_eq : Module.finrank K' (LinearMap.ker M'fin.mulVecLin) =
              Module.finrank K' (LinearMap.ker M'.mulVecLin) := by
            let eDom : (Fin (Fintype.card (DeletedParam k)) → K') ≃ₗ[K'] (DeletedParam k → K') :=
              { toFun := fun v p => v (eDelk.symm p)
                invFun := fun w i => w (eDelk i)
                left_inv := fun v => funext (fun i => by simp)
                right_inv := fun w => funext (fun p => by simp)
                map_add' := fun _ _ => rfl
                map_smul' := fun _ _ => rfl }
            have hker_map : LinearMap.ker M'fin.mulVecLin =
                Submodule.comap eDom.toLinearMap (LinearMap.ker M'.mulVecLin) := by
              ext v
              simp only [LinearMap.mem_ker, Submodule.mem_comap, LinearEquiv.coe_coe]
              constructor
              · intro hv; funext s
                have hs := congrFun hv (eSlotk.symm s)
                simp only [M'fin, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
                  Matrix.submatrix_apply, Equiv.apply_symm_apply, Pi.zero_apply] at hs ⊢
                rw [← hs]
                exact Fintype.sum_equiv eDelk _ _ (fun j => by
                  change M' s (eDelk j) * v j = M' s (eDelk j) * v (eDelk.symm (eDelk j))
                  rw [Equiv.symm_apply_apply]) |>.symm
              · intro hv; funext i
                have hi := congrFun hv (eSlotk i)
                simp only [M'fin, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
                  Matrix.submatrix_apply, Pi.zero_apply] at hi ⊢
                rw [← hi]
                exact Fintype.sum_equiv eDelk _ _ (fun j => by
                  change M' (eSlotk i) (eDelk j) * v j = M' (eSlotk i) (eDelk j) * v (eDelk.symm (eDelk j))
                  rw [Equiv.symm_apply_apply])
            rw [hker_map]
            exact (LinearEquiv.ofSubmodule' eDom _).finrank_eq
          have hfr1 := LinearMap.finrank_range_add_finrank_ker M'fin.mulVecLin
          have hfr2 := LinearMap.finrank_range_add_finrank_ker M'.mulVecLin
          rw [Module.finrank_pi, Fintype.card_fin] at hfr1
          rw [Module.finrank_pi] at hfr2
          change M'fin.rank + _ = _ at hfr1
          change M'.rank + _ = _ at hfr2
          omega
        rw [h1]; exact ih_del_rank.trans hcard_delk.symm
      obtain ⟨rIdx, cIdx, hdet_sub_ne, _⟩ := exists_max_nonsingular_minor M'fin
      -- `cIdx : Fin M'fin.rank ↪ Fin (Fintype.card (DeletedParam k))` is a bijection since `M'fin.rank = card`!
      have hcIdx_bij : Function.Bijective cIdx :=
        (Fintype.bijective_iff_injective_and_card cIdx).mpr
          ⟨cIdx.injective, by rw [Fintype.card_fin, Fintype.card_fin, hM'fin_rank]⟩
      let eColC : Fin M'fin.rank ≃ DeletedParam k := (Equiv.ofBijective cIdx hcIdx_bij).trans eDelk
      let selRow : DeletedParam k → CoeffSlot k := fun p => eSlotk (rIdx (eColC.symm p))
      have hminor'_ne : ((deletedJacobian atts').submatrix selRow id).det ≠ 0 := by
        intro h0
        apply hdet_sub_ne
        have hre : M'fin.submatrix rIdx cIdx =
            ((algebraMap _ K').mapMatrix ((deletedJacobian atts').submatrix selRow id)).reindex
              eColC.symm eColC.symm := by
          ext a b
          simp [M'fin, M', selRow, eColC]
        rw [hre, Matrix.det_reindex_self, ← RingHom.map_det, h0, map_zero]
      -- Now select rows `Sum.inl (selRow dp)` and `Sum.inr j` of `Pdel`: block upper-triangular with
      -- determinant `rename Sum.inl (det sub') * evT0 Q.det ≠ 0`!
      let PdelSub : Matrix (DeletedParam k ⊕ Fin 3) (DeletedParam k ⊕ Fin 3) Rdel :=
        Pdel.submatrix (fun x => match x with | Sum.inl dp => Sum.inl (selRow dp) | Sum.inr j => Sum.inr j) id
      have hPdelSub_block : PdelSub = Matrix.fromBlocks
          ((MvPolynomial.rename Sum.inl).toRingHom.mapMatrix ((deletedJacobian atts').submatrix selRow id))
          (Matrix.of fun dp j => Pdel (Sum.inl (selRow dp)) (Sum.inr j))
          0 (evT0.mapMatrix Q) := by
        apply Matrix.ext; intro a b
        cases a with
        | inl dp =>
          cases b with
          | inl dp2 =>
            simp only [PdelSub, Matrix.submatrix_apply, id_eq, Matrix.fromBlocks_apply₁₁,
              RingHom.mapMatrix_apply, Matrix.map_apply]
            rw [hPdel_eq]
            have h1 : P (Sum.inl (selRow dp)) (Sum.inl (embedDeletedParam k dp2)) =
                emb (parentJacobian atts' (selRow dp) (embedDeletedParam k dp2)) :=
              hfac.1 (selRow dp) (embedDeletedParam k dp2)
            rw [h1, deletedJacobian_eq_evalZeroT_parentJacobian]
            have hhom : evT0.comp emb = (MvPolynomial.rename Sum.inl).toRingHom.comp (evalZeroT k) := by
              apply MvPolynomial.ringHom_ext
              · intro q
                dsimp only [RingHom.comp_apply, evT0, emb, evalZeroT]
                simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
                rw [MvPolynomial.rename_C, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_C,
                  MvPolynomial.rename_C]
              · intro x
                cases x with
                | inl j =>
                  by_cases hj : j.val < 13
                  · dsimp only [RingHom.comp_apply, evT0, emb, evalZeroT]
                    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
                    rw [MvPolynomial.rename_X, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
                    simp [extendDeletedRates, hj, MvPolynomial.rename_X]
                  · dsimp only [RingHom.comp_apply, evT0, emb, evalZeroT]
                    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
                    rw [MvPolynomial.rename_X, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
                    simp [extendDeletedRates, hj]
                | inr y =>
                  dsimp only [RingHom.comp_apply, evT0, emb, evalZeroT]
                  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
                  rw [MvPolynomial.rename_X, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
                  simp [extendDeletedRates, MvPolynomial.rename_X]
            exact congrArg (fun f => f (parentJacobian atts' (selRow dp) (embedDeletedParam k dp2))) hhom
          | inr j => rfl
        | inr i =>
          cases b with
          | inl dp2 =>
            simp only [PdelSub, Matrix.submatrix_apply, id_eq, Matrix.fromBlocks_apply₂₁,
              Matrix.zero_apply]
            rw [hPdel_eq]
            have h2 : P (Sum.inr i) (Sum.inl (embedDeletedParam k dp2)) = 0 :=
              hfac.2.1 i (embedDeletedParam k dp2)
            rw [h2, map_zero]
          | inr j =>
            simp only [PdelSub, Matrix.submatrix_apply, id_eq, Matrix.fromBlocks_apply₂₂,
              RingHom.mapMatrix_apply, Matrix.map_apply]
            exact hPdel_eq (Sum.inr i) (Sum.inr j)
      have hPdelSub_det_ne : PdelSub.det ≠ 0 := by
        rw [hPdelSub_block, Matrix.det_fromBlocks_zero₂₁, ← RingHom.map_det, ← RingHom.map_det]
        apply mul_ne_zero
        · intro h0
          exact hminor'_ne (MvPolynomial.rename_injective Sum.inl Sum.inl_injective (by simpa using h0))
        · exact hQ_t0_ne
      -- Therefore `Pdel.map ιspec` has `ker = ⊥`, so `((deletedJacobian atts).map φspec)` has `ker = ⊥`,
      -- hence `Mdel` has `ker = ⊥`, giving `Mdel.rank = Fintype.card (DeletedParam (k + 1))`!
      have hker_Mdel : LinearMap.ker Mdel.mulVecLin = ⊥ := by
        -- Show `((deletedJacobian atts).map (specABDel k))` has full column rank over `Kspec`,
        -- which implies `Mdel` has full column rank over `Kdel` (if `Mdel * v = 0` with `v ≠ 0`,
        -- wait: simpler! `Pdel.map ιspec` has rank = `card`, and `Pdel = rowTransform * J_del_spec`,
        -- so `J_del_spec` has a nonzero `card × card` minor -> `deletedJacobian atts` has a nonzero
        -- `card × card` minor -> `Mdel.mulVecLin` is injective!)
        have hPdel_rank : (Pdel.map ιspec).rank = Fintype.card (DeletedParam (k + 1)) := by
          have hcard_eq : Fintype.card (DeletedParam k ⊕ Fin 3) = Fintype.card (DeletedParam (k + 1)) :=
            (Fintype.card_congr (deletedParamSplit k)).symm
          have hker_P : LinearMap.ker (Pdel.map ιspec).mulVecLin = ⊥ := by
            rw [LinearMap.ker_eq_bot']
            intro v hv
            have hsub_v : (PdelSub.map ιspec).mulVec v = 0 := by
              ext a
              have ha := congrFun hv (match a with | Sum.inl dp => Sum.inl (selRow dp) | Sum.inr j => Sum.inr j)
              simpa [PdelSub, Matrix.mulVec, dotProduct] using ha
            have hdetK : (PdelSub.map ιspec).det ≠ 0 := by
              change (ιspec.mapMatrix PdelSub).det ≠ 0
              rw [← RingHom.map_det]
              intro h0
              exact hPdelSub_det_ne (IsFractionRing.injective Rdel Kspec (by rw [h0, map_zero]))
            have hunit := isUnit_iff_ne_zero.mpr hdetK
            calc v = (1 : Matrix _ _ Kspec).mulVec v := (Matrix.one_mulVec v).symm
              _ = ((PdelSub.map ιspec)⁻¹ * (PdelSub.map ιspec)).mulVec v := by
                  rw [Matrix.nonsing_inv_mul _ hunit]
              _ = (PdelSub.map ιspec)⁻¹.mulVec ((PdelSub.map ιspec).mulVec v) :=
                  (Matrix.mulVec_mulVec _ _ _).symm
              _ = 0 := by rw [hsub_v, Matrix.mulVec_zero]
          have hfr := LinearMap.finrank_range_add_finrank_ker (Pdel.map ιspec).mulVecLin
          rw [hker_P, finrank_bot, add_zero, Module.finrank_pi, hcard_eq] at hfr
          exact hfr
        -- Since `Pdel.map ιspec = (rowTransform k ρdel).map ιspec * J_spec`, `J_spec` has rank ≥ `card`!
        let Jspec := ((deletedJacobian atts).map (specABDel k)).map ιspec
        have hJspec_rank : Jspec.rank = Fintype.card (DeletedParam (k + 1)) := by
          have hle_J : Jspec.rank ≤ Fintype.card (DeletedParam (k + 1)) := by
            calc Jspec.rank = Module.finrank Kspec (LinearMap.range Jspec.mulVecLin) := rfl
              _ ≤ Module.finrank Kspec (DeletedParam (k + 1) → Kspec) :=
                  LinearMap.finrank_range_le Jspec.mulVecLin
              _ = Fintype.card (DeletedParam (k + 1)) := Module.finrank_pi Kspec
          have hge_J : Fintype.card (DeletedParam (k + 1)) ≤ Jspec.rank := by
            rw [← hPdel_rank]
            let Tmap : (CoeffSlot (k + 1) → Kspec) →ₗ[Kspec] (CoeffSlot k ⊕ Fin 3 → Kspec) :=
              ((rowTransform k ρdel).map ιspec).mulVecLin
            have hsub_rng : LinearMap.range (Pdel.map ιspec).mulVecLin ≤
                Submodule.map Tmap (LinearMap.range Jspec.mulVecLin) := by
              rintro _ ⟨v, rfl⟩
              refine ⟨Jspec.mulVec (v ∘ deletedParamSplit k), ⟨v ∘ deletedParamSplit k, rfl⟩, ?_⟩
              ext r
              simp only [Tmap, Pdel, Jspec, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
                Matrix.map_apply, Matrix.mul_apply, Matrix.submatrix_apply, id_eq, map_sum,
                map_mul, Function.comp_apply]
              have hlhs : (∑ s : CoeffSlot (k + 1),
                  ιspec (rowTransform k ρdel r s) *
                    ∑ p : DeletedParam (k + 1),
                      ιspec (specABDel k (deletedJacobian atts s p)) * v (deletedParamSplit k p)) =
                  ∑ s : CoeffSlot (k + 1), ∑ p : DeletedParam (k + 1),
                    ιspec (rowTransform k ρdel r s) *
                      (ιspec (specABDel k (deletedJacobian atts s p)) * v (deletedParamSplit k p)) :=
                Finset.sum_congr rfl (fun s _ => Finset.mul_sum _ _ _)
              have hrhs : (∑ c : DeletedParam k ⊕ Fin 3,
                  (∑ s : CoeffSlot (k + 1),
                    ιspec (rowTransform k ρdel r s) *
                      ιspec (specABDel k (deletedJacobian atts s ((deletedParamSplit k).symm c)))) * v c) =
                  ∑ s : CoeffSlot (k + 1), ∑ c : DeletedParam k ⊕ Fin 3,
                    ιspec (rowTransform k ρdel r s) *
                      (ιspec (specABDel k (deletedJacobian atts s ((deletedParamSplit k).symm c))) * v c) := by
                calc _ = ∑ c : DeletedParam k ⊕ Fin 3, ∑ s : CoeffSlot (k + 1),
                          ιspec (rowTransform k ρdel r s) *
                            ιspec (specABDel k (deletedJacobian atts s ((deletedParamSplit k).symm c))) * v c :=
                        Finset.sum_congr rfl (fun c _ => Finset.sum_mul _ _ _)
                  _ = ∑ s : CoeffSlot (k + 1), ∑ c : DeletedParam k ⊕ Fin 3,
                        ιspec (rowTransform k ρdel r s) *
                          ιspec (specABDel k (deletedJacobian atts s ((deletedParamSplit k).symm c))) * v c :=
                        Finset.sum_comm
                  _ = _ := Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun c _ => mul_assoc _ _ _))
              rw [hlhs, hrhs]
              apply Finset.sum_congr rfl; intro s _
              exact Fintype.sum_equiv (deletedParamSplit k) _ _ (fun p => by
                simp only [Function.comp_apply, Equiv.symm_apply_apply])
            calc (Pdel.map ιspec).rank
                = Module.finrank Kspec (LinearMap.range (Pdel.map ιspec).mulVecLin) := rfl
              _ ≤ Module.finrank Kspec (Submodule.map Tmap (LinearMap.range Jspec.mulVecLin)) :=
                  Submodule.finrank_mono hsub_rng
              _ ≤ Module.finrank Kspec (LinearMap.range Jspec.mulVecLin) := Submodule.finrank_map_le _ _
          exact le_antisymm hle_J hge_J
        -- From `Jspec.rank = card (DeletedParam (k + 1))`, extract a nonsingular square submatrix of `Jspec`!
        let eS := (Fintype.equivFin (CoeffSlot (k + 1))).symm
        let eP := (Fintype.equivFin (DeletedParam (k + 1))).symm
        let JspecFin := Jspec.submatrix eS eP
        have hJspecFin_rank : JspecFin.rank = Fintype.card (DeletedParam (k + 1)) := by
          have hker_eq : Module.finrank Kspec (LinearMap.ker JspecFin.mulVecLin) =
              Module.finrank Kspec (LinearMap.ker Jspec.mulVecLin) := by
            let eDom : (Fin (Fintype.card (DeletedParam (k + 1))) → Kspec) ≃ₗ[Kspec]
                (DeletedParam (k + 1) → Kspec) :=
              { toFun := fun v p => v (eP.symm p)
                invFun := fun w i => w (eP i)
                left_inv := fun v => funext (fun i => by simp)
                right_inv := fun w => funext (fun p => by simp)
                map_add' := fun _ _ => rfl
                map_smul' := fun _ _ => rfl }
            have hker_map : LinearMap.ker JspecFin.mulVecLin =
                Submodule.comap eDom.toLinearMap (LinearMap.ker Jspec.mulVecLin) := by
              ext v
              simp only [LinearMap.mem_ker, Submodule.mem_comap, LinearEquiv.coe_coe]
              constructor
              · intro hv; funext s
                have hs := congrFun hv (eS.symm s)
                simp only [JspecFin, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
                  Matrix.submatrix_apply, Equiv.apply_symm_apply, Pi.zero_apply] at hs ⊢
                rw [← hs]
                exact Fintype.sum_equiv eP _ _ (fun j => by
                  change Jspec s (eP j) * v j = Jspec s (eP j) * v (eP.symm (eP j))
                  rw [Equiv.symm_apply_apply]) |>.symm
              · intro hv; funext i
                have hi := congrFun hv (eS i)
                simp only [JspecFin, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
                  Matrix.submatrix_apply, Pi.zero_apply] at hi ⊢
                rw [← hi]
                exact Fintype.sum_equiv eP _ _ (fun j => by
                  change Jspec (eS i) (eP j) * v j = Jspec (eS i) (eP j) * v (eP.symm (eP j))
                  rw [Equiv.symm_apply_apply])
            rw [hker_map]; exact (LinearEquiv.ofSubmodule' eDom _).finrank_eq
          have hfr1 := LinearMap.finrank_range_add_finrank_ker JspecFin.mulVecLin
          have hfr2 := LinearMap.finrank_range_add_finrank_ker Jspec.mulVecLin
          rw [Module.finrank_pi, Fintype.card_fin] at hfr1
          rw [Module.finrank_pi] at hfr2
          change JspecFin.rank + _ = _ at hfr1
          change Jspec.rank + _ = _ at hfr2
          omega
        obtain ⟨rI, cI, hdetI_ne, _⟩ := exists_max_nonsingular_minor JspecFin
        have hcI_bij : Function.Bijective cI :=
          (Fintype.bijective_iff_injective_and_card cI).mpr
            ⟨cI.injective, by rw [Fintype.card_fin, Fintype.card_fin, hJspecFin_rank]⟩
        let eC : Fin JspecFin.rank ≃ DeletedParam (k + 1) := (Equiv.ofBijective cI hcI_bij).trans eP
        let rowPick : DeletedParam (k + 1) → CoeffSlot (k + 1) := fun p => eS (rI (eC.symm p))
        have hminor_poly_ne : ((deletedJacobian atts).submatrix rowPick id).det ≠ 0 := by
          intro h0
          apply hdetI_ne
          have hre : JspecFin.submatrix rI cI =
              (φspec.mapMatrix ((deletedJacobian atts).submatrix rowPick id)).reindex eC.symm eC.symm := by
            ext a b; simp [JspecFin, Jspec, φspec, rowPick, eC]
          rw [hre, Matrix.det_reindex_self, ← RingHom.map_det, h0, map_zero]
        -- Since `det ((deletedJacobian atts).submatrix rowPick id) ≠ 0`, `Mdel.mulVecLin` has `ker = ⊥`!
        rw [LinearMap.ker_eq_bot']
        intro v hv
        let subMdel := Mdel.submatrix rowPick id
        have hsub_v : subMdel.mulVec v = 0 := by
          ext a
          have ha := congrFun hv (rowPick a)
          simpa [subMdel, Matrix.mulVec, dotProduct] using ha
        have hdet_Mdel : subMdel.det ≠ 0 := by
          change (ιdel.mapMatrix ((deletedJacobian atts).submatrix rowPick id)).det ≠ 0
          rw [← RingHom.map_det]
          intro h0
          exact hminor_poly_ne (IsFractionRing.injective _ Kdel (by rw [h0, map_zero]))
        have hunit := isUnit_iff_ne_zero.mpr hdet_Mdel
        calc v = (1 : Matrix _ _ Kdel).mulVec v := (Matrix.one_mulVec v).symm
          _ = (subMdel⁻¹ * subMdel).mulVec v := by rw [Matrix.nonsing_inv_mul _ hunit]
          _ = subMdel⁻¹.mulVec (subMdel.mulVec v) := (Matrix.mulVec_mulVec _ _ _).symm
          _ = 0 := by rw [hsub_v, Matrix.mulVec_zero]
      have hfr := LinearMap.finrank_range_add_finrank_ker Mdel.mulVecLin
      rw [hker_Mdel, finrank_bot, add_zero, Module.finrank_pi] at hfr
      have hcard : Fintype.card (DeletedParam (k + 1)) = 3 * (6 + (k + 1)) - 5 := by
        simp [Fintype.card_sum, Fintype.card_prod]; omega
      exact hfr.trans hcard
    exact ⟨hdet_ne, hnot_t2, hdel_rank⟩

/-! ### 7. Main Theorem `C4`: `counterexample_family_all_n_ge_6` -/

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
  intro n tVar
  obtain ⟨hdet_ne, hnot_t2, hdel_rank⟩ := algebraic_induction_all_k atts hvalid
  have ht_dvd : tVar ∣ parentJacobianDet atts := t_divides_parent_jacobian_det atts hvalid
  -- 1. Every parent slot is nonconstant (otherwise its row in `parentJacobian` is zero -> `det = 0`)
  have hnonconst : ∀ s : CoeffSlot k, IsNonconstant (parentCoeffMap atts s) := by
    intro s c hc
    apply hdet_ne
    rw [parentJacobianDet]
    apply Matrix.det_eq_zero_of_row_eq_zero (slotEquivParam k s)
    intro p
    simp [Matrix.submatrix_apply, parentJacobian, hc, MvPolynomial.pderiv_C]
  -- 2. Full parent rank `3n - 4`
  have hpar_rank : genRank (parentJacobian atts) = 3 * n - 4 := by
    let K := FractionRing (MvPolynomial (ParentParam k) ℚ)
    let ι := algebraMap (MvPolynomial (ParentParam k) ℚ) K
    let M := (parentJacobian atts).map ι
    have hker : LinearMap.ker M.mulVecLin = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro v hv
      let Msq := M.submatrix (slotEquivParam k).symm id
      have hdetK : Msq.det ≠ 0 := by
        change (ι.mapMatrix ((parentJacobian atts).submatrix (slotEquivParam k).symm id)).det ≠ 0
        rw [← RingHom.map_det]
        intro h0
        exact hdet_ne (IsFractionRing.injective _ K (by rw [parentJacobianDet, map_zero]; exact h0))
      have hv_sq : Msq.mulVec v = 0 := by
        ext p; exact congrFun hv ((slotEquivParam k).symm p)
      have hunit := isUnit_iff_ne_zero.mpr hdetK
      calc v = (1 : Matrix _ _ K).mulVec v := (Matrix.one_mulVec v).symm
        _ = (Msq⁻¹ * Msq).mulVec v := by rw [Matrix.nonsing_inv_mul _ hunit]
        _ = Msq⁻¹.mulVec (Msq.mulVec v) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hv_sq, Matrix.mulVec_zero]
    have hfr := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    rw [hker, finrank_bot, add_zero, Module.finrank_pi] at hfr
    have hcard : Fintype.card (ParentParam k) = 3 * n - 4 := by
      simp [n, Fintype.card_sum, Fintype.card_prod]; omega
    exact hfr.trans hcard
  -- 3. Restricting `deletedJacobian` to any superset `S` of nonconstant deleted slots preserves rank!
  have hdel_nonconst_rank : ∀ S : Finset (CoeffSlot k),
      (∀ s : CoeffSlot k, IsNonconstant (deletedCoeffMap atts s) → s ∈ S) →
      genRank ((deletedJacobian atts).submatrix (fun i : S => i.1) id) = 3 * n - 5 := by
    intro S hS
    let K := FractionRing (MvPolynomial (DeletedParam k) ℚ)
    let ι := algebraMap (MvPolynomial (DeletedParam k) ℚ) K
    let M := (deletedJacobian atts).map ι
    let MS := ((deletedJacobian atts).submatrix (fun i : S => i.1) id).map ι
    have hker_eq : LinearMap.ker MS.mulVecLin = LinearMap.ker M.mulVecLin := by
      ext v
      simp only [LinearMap.mem_ker]
      constructor
      · intro hv; funext s
        by_cases hs : s ∈ S
        · exact congrFun hv ⟨s, hs⟩
        · have hconst : ¬ IsNonconstant (deletedCoeffMap atts s) := fun hnc => hs (hS s hnc)
          simp only [IsNonconstant, not_forall, not_not] at hconst
          obtain ⟨c, hc⟩ := hconst
          simp [M, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, deletedJacobian, hc,
            MvPolynomial.pderiv_C]
      · intro hv; funext i
        exact congrFun hv i.1
    have hfrS := LinearMap.finrank_range_add_finrank_ker MS.mulVecLin
    have hfrM := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    rw [hker_eq] at hfrS
    change MS.rank + _ = _ at hfrS
    change M.rank + _ = _ at hfrM
    have hMr : M.rank = 3 * n - 5 := hdel_rank
    change MS.rank = 3 * n - 5
    omega
  -- 4. Real generic local injectivity for the parent map (`Z_par`)
  have hreal_par : ∃ (Z_par : Set (ParentParam k → ℝ)),
      IsClosed Z_par ∧ MeasureTheory.volume Z_par = 0 ∧
      Dense Z_parᶜ ∧
      PosOrthant (ParentParam k) ⊆ closure (PosOrthant (ParentParam k) ∩ Z_parᶜ) ∧
      ∀ x ∈ Z_parᶜ, IsLocallyInjectiveAt (evalPolyMap (parentCoeffMap atts)) x := by
    let ΔR : MvPolynomial (ParentParam k) ℝ := MvPolynomial.map (algebraMap ℚ ℝ) (parentJacobianDet atts)
    have hΔR_ne : ΔR ≠ 0 := by
      intro h0
      apply hdet_ne
      exact MvPolynomial.map_injective (algebraMap ℚ ℝ) (RingHom.injective _) (by simpa [ΔR] using h0)
    obtain ⟨hcl, hvol, hdense, hpos⟩ := mvPoly_zeroSet_properties ΔR hΔR_ne
    refine ⟨{x | MvPolynomial.eval x ΔR = 0}, hcl, hvol, hdense, hpos, ?_⟩
    intro x hx
    apply isLocallyInjectiveAt_of_square_minor_ne_zero (parentCoeffMap atts) (slotEquivParam k).symm x
    have hdet_eval : (Matrix.of fun i j : ParentParam k =>
        MvPolynomial.aeval x (MvPolynomial.pderiv j (parentCoeffMap atts ((slotEquivParam k).symm i)))).det =
        MvPolynomial.eval x ΔR := by
      have hmat : (Matrix.of fun i j : ParentParam k =>
          MvPolynomial.aeval x (MvPolynomial.pderiv j (parentCoeffMap atts ((slotEquivParam k).symm i)))) =
          (MvPolynomial.aeval x : MvPolynomial (ParentParam k) ℚ →ₐ[ℚ] ℝ).toRingHom.mapMatrix
            ((parentJacobian atts).submatrix (slotEquivParam k).symm id) := by
        ext i j; rfl
      rw [hmat, ← RingHom.map_det]
      simp [ΔR, parentJacobianDet, MvPolynomial.aeval_def, MvPolynomial.eval_map]
    rw [hdet_eval]; exact hx
  -- 5. Real generic local injectivity for the deleted map (`Z_del`)
  have hreal_del : ∃ (Z_del : Set (DeletedParam k → ℝ)),
      IsClosed Z_del ∧ MeasureTheory.volume Z_del = 0 ∧
      Dense Z_delᶜ ∧
      PosOrthant (DeletedParam k) ⊆ closure (PosOrthant (DeletedParam k) ∩ Z_delᶜ) ∧
      ∀ x ∈ Z_delᶜ, IsLocallyInjectiveAt (evalPolyMap (deletedCoeffMap atts)) x := by
    let K := FractionRing (MvPolynomial (DeletedParam k) ℚ)
    let M := (deletedJacobian atts).map (algebraMap (MvPolynomial (DeletedParam k) ℚ) K)
    let eS := (Fintype.equivFin (CoeffSlot k)).symm
    let eP := (Fintype.equivFin (DeletedParam k)).symm
    let Mfin := M.submatrix eS eP
    have hcard_del : Fintype.card (DeletedParam k) = 3 * n - 5 := by
      simp [n, Fintype.card_sum, Fintype.card_prod]; omega
    have hMfin_rank : Mfin.rank = Fintype.card (DeletedParam k) := by
      have hker_eq : Module.finrank K (LinearMap.ker Mfin.mulVecLin) =
          Module.finrank K (LinearMap.ker M.mulVecLin) := by
        let eDom := LinearEquiv.piCongrLeft' K (fun _ => K) eP
        have hker_map : LinearMap.ker Mfin.mulVecLin =
            Submodule.comap eDom.toLinearMap (LinearMap.ker M.mulVecLin) := by
          ext v
          simp only [LinearMap.mem_ker, Submodule.mem_comap, LinearEquiv.coe_coe]
          constructor
          · intro hv; funext s
            have hs := congrFun hv (eS.symm s)
            simp only [Mfin, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
              Matrix.submatrix_apply, Equiv.apply_symm_apply, Pi.zero_apply] at hs ⊢
            rw [← hs]
            rw [← Equiv.sum_comp eP]
            apply Finset.sum_congr rfl
            intro j _
            simp [eDom, LinearEquiv.piCongrLeft'_apply]
          · intro hv; funext i
            have hi := congrFun hv (eS i)
            simp only [Mfin, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
              Matrix.submatrix_apply, Pi.zero_apply] at hi ⊢
            rw [← hi]
            rw [← Equiv.sum_comp eP]
            apply Finset.sum_congr rfl
            intro j _
            simp [eDom, LinearEquiv.piCongrLeft'_apply]
        rw [hker_map]; exact (LinearEquiv.ofSubmodule' eDom _).finrank_eq
      have hfr1 := LinearMap.finrank_range_add_finrank_ker Mfin.mulVecLin
      have hfr2 := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
      rw [Module.finrank_pi, Fintype.card_fin] at hfr1
      rw [Module.finrank_pi] at hfr2
      change Mfin.rank + _ = _ at hfr1
      change M.rank + _ = _ at hfr2
      have hMr : M.rank = Fintype.card (DeletedParam k) := hdel_rank.trans hcard_del.symm
      omega
    obtain ⟨rI, cI, hdetI_ne, _⟩ := exists_max_nonsingular_minor Mfin
    have hcI_bij : Function.Bijective cI :=
      (Fintype.bijective_iff_injective_and_card cI).mpr
        ⟨cI.injective, by rw [Fintype.card_fin, Fintype.card_fin, hMfin_rank]⟩
    let eC : Fin Mfin.rank ≃ DeletedParam k := (Equiv.ofBijective cI hcI_bij).trans eP
    let rowPick : DeletedParam k → CoeffSlot k := fun p => eS (rI (eC.symm p))
    let ΔQ : MvPolynomial (DeletedParam k) ℚ := ((deletedJacobian atts).submatrix rowPick id).det
    have hΔQ_ne : ΔQ ≠ 0 := by
      intro h0
      apply hdetI_ne
      have hre : Mfin.submatrix rI cI =
          ((algebraMap _ K).mapMatrix ((deletedJacobian atts).submatrix rowPick id)).reindex
            eC.symm eC.symm := by
        ext a b; simp [Mfin, M, rowPick, eC]
      rw [hre, Matrix.det_reindex_self, ← RingHom.map_det]
      change algebraMap (MvPolynomial (DeletedParam k) ℚ) K ΔQ = 0
      rw [h0, map_zero]
    let ΔR : MvPolynomial (DeletedParam k) ℝ := MvPolynomial.map (algebraMap ℚ ℝ) ΔQ
    have hΔR_ne : ΔR ≠ 0 := by
      intro h0
      exact hΔQ_ne (MvPolynomial.map_injective (algebraMap ℚ ℝ) (RingHom.injective _) (by simpa [ΔR] using h0))
    obtain ⟨hcl, hvol, hdense, hpos⟩ := mvPoly_zeroSet_properties ΔR hΔR_ne
    refine ⟨{x | MvPolynomial.eval x ΔR = 0}, hcl, hvol, hdense, hpos, ?_⟩
    intro x hx
    apply isLocallyInjectiveAt_of_square_minor_ne_zero (deletedCoeffMap atts) rowPick x
    have hdet_eval : (Matrix.of fun i j : DeletedParam k =>
        MvPolynomial.aeval x (MvPolynomial.pderiv j (deletedCoeffMap atts (rowPick i)))).det =
        MvPolynomial.eval x ΔR := by
      have hmat : (Matrix.of fun i j : DeletedParam k =>
          MvPolynomial.aeval x (MvPolynomial.pderiv j (deletedCoeffMap atts (rowPick i)))) =
          (MvPolynomial.aeval x : MvPolynomial (DeletedParam k) ℚ →ₐ[ℚ] ℝ).toRingHom.mapMatrix
            ((deletedJacobian atts).submatrix rowPick id) := by
        ext i j; rfl
      rw [hmat, ← RingHom.map_det]
      simp [ΔR, ΔQ, MvPolynomial.aeval_def, MvPolynomial.eval_map]
    rw [hdet_eval]; exact hx
  exact ⟨hdet_ne, hnonconst, hpar_rank, ht_dvd, hnot_t2, hdel_rank, hdel_nonconst_rank,
    hreal_par, hreal_del⟩

end DividingEdgeCounterexample
