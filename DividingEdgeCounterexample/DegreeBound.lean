module

public import DividingEdgeCounterexample.Defs
public import DividingEdgeCounterexample.RealGeneric
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section

/-!
# Field-Degree Sufficient Condition and Unidentifiability (`C5`)

Proves `dividing_edge_field_degree_bound`:
1. For any square complex polynomial map `F : Fin (q + 1) → ℂ[x, t]` with `det J_F ≠ 0`,
   `t^r ∣ det J_F`, and `genRank (deletedPolyJacobian F) = q`, the extensions
   `ℂ(x, t) / ℂ(F)` and `ℂ(x) / ℂ(G)` are finite and satisfy
   `[ℂ(x, t) : ℂ(F)] ≥ (r + 1) [ℂ(x) : ℂ(G)]`.
2. Rational-inverse corollary: if `det J_F ≠ 0`, `t ∣ det J_F`, and `ℂ(F) = ℂ(x, t)`, then
   `genRank (deletedPolyJacobian F) < q`.
3. Rank-deficient real unidentifiability (delegated to `RealGeneric.realPolyMap_rank_deficient_unidentifiable`).
-/

open scoped BigOperators

namespace DividingEdgeCounterexample

/-! ### 1. Algebraic Independence from Jacobian Determinant and Box Pigeonhole Dependence -/

lemma pderiv_aeval_eq_sum {m n : ℕ} {K : Type*} [CommRing K]
    (H : Fin m → MvPolynomial (Fin n) K) (P : MvPolynomial (Fin m) K) (j : Fin n) :
    MvPolynomial.pderiv j (MvPolynomial.aeval H P) =
      ∑ i : Fin m, MvPolynomial.aeval H (MvPolynomial.pderiv i P) * MvPolynomial.pderiv j (H i) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp [MvPolynomial.pderiv_C]
  | add P Q hP hQ =>
    simp only [map_add, add_mul, Finset.sum_add_distrib, hP, hQ]
  | mul_X P i hP =>
    simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X,
      map_add, add_mul, Finset.sum_add_distrib, hP]
    have h1 : (∑ k : Fin m, MvPolynomial.aeval H (MvPolynomial.pderiv k P) * H i *
        MvPolynomial.pderiv j (H k)) =
        (∑ k : Fin m, MvPolynomial.aeval H (MvPolynomial.pderiv k P) * MvPolynomial.pderiv j (H k)) *
          H i := by
      rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro k _; ring
    have h2 : (∑ k : Fin m, MvPolynomial.aeval H P *
        MvPolynomial.aeval H (Pi.single (M := fun _ => MvPolynomial (Fin m) K) k 1 i) *
        MvPolynomial.pderiv j (H k)) =
        MvPolynomial.aeval H P * MvPolynomial.pderiv j (H i) := by
      rw [Finset.sum_eq_single i]
      · simp [Pi.single_eq_same]
      · intro k _ hki; simp [Pi.single_eq_of_ne (Ne.symm hki)]
      · intro h; exact (h (Finset.mem_univ i)).elim
    rw [h1, h2, add_comm]

lemma pderiv_eq_zero_imp_totalDegree_zero {m : ℕ} (P : MvPolynomial (Fin m) ℂ)
    (h0 : ∀ i : Fin m, MvPolynomial.pderiv i P = 0) : P.totalDegree = 0 := by
  rw [MvPolynomial.totalDegree]
  apply Nat.eq_zero_of_le_zero
  apply Finset.sup_le
  intro s hs
  change s.sum (fun _ e => e) ≤ 0
  suffices h : s.sum (fun _ e => e) = 0 by omega
  rw [Finsupp.sum, Finset.sum_eq_zero_iff]
  intro i hi
  by_contra hsi
  have hpos : 0 < s i := Nat.pos_of_ne_zero hsi
  let t : Fin m →₀ ℕ := s - Finsupp.single i 1
  have hcoeff := congrArg (fun f : MvPolynomial (Fin m) ℂ => f.coeff t) (h0 i)
  rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_pderiv] at hcoeff
  have hadd : t + Finsupp.single i 1 = s := by
    ext k
    simp only [t, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    split_ifs with hk
    · subst hk; omega
    · omega
  rw [hadd] at hcoeff
  have hne_c : P.coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
  have hne_s : ((t i : ℂ) + 1) ≠ 0 := by
    have hval : t i + 1 = s i := by
      simp only [t, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
    have hcast : ((t i : ℂ) + 1) = (s i : ℂ) := by exact_mod_cast hval
    rw [hcast]
    exact Nat.cast_ne_zero.mpr hsi
  have hmul : P.coeff s * ((t i : ℂ) + 1) = 0 := by
    simpa [mul_comm] using hcoeff
  exact mul_ne_zero hne_c hne_s hmul

lemma pderiv_totalDegree_lt {m : ℕ} (P : MvPolynomial (Fin m) ℂ) (i : Fin m)
    (hne : MvPolynomial.pderiv i P ≠ 0) :
    (MvPolynomial.pderiv i P).totalDegree < P.totalDegree := by
  have hne_supp : (MvPolynomial.pderiv i P).support.Nonempty := MvPolynomial.support_nonempty.mpr hne
  rw [MvPolynomial.totalDegree, Finset.sup_lt_iff]
  · intro s hs
    have hcoeff : P.coeff (s + Finsupp.single i 1) ≠ 0 := by
      intro h0
      have h1 := MvPolynomial.mem_support_iff.mp hs
      rw [MvPolynomial.coeff_pderiv, h0, zero_mul] at h1
      exact h1 rfl
    have hmem : s + Finsupp.single i 1 ∈ P.support := MvPolynomial.mem_support_iff.mpr hcoeff
    have hle : (s + Finsupp.single i 1).sum (fun _ e => e) ≤ P.totalDegree :=
      MvPolynomial.le_totalDegree hmem
    have hsum : (s + Finsupp.single i 1).sum (fun _ e => e) = s.sum (fun _ e => e) + 1 := by
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
    omega
  · obtain ⟨s, hs⟩ := hne_supp
    have hcoeff : P.coeff (s + Finsupp.single i 1) ≠ 0 := by
      intro h0
      have h1 := MvPolynomial.mem_support_iff.mp hs
      rw [MvPolynomial.coeff_pderiv, h0, zero_mul] at h1
      exact h1 rfl
    have hle : (s + Finsupp.single i 1).sum (fun _ e => e) ≤ P.totalDegree :=
      MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hcoeff)
    have hsum : (s + Finsupp.single i 1).sum (fun _ e => e) = s.sum (fun _ e => e) + 1 := by
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
    change 0 < P.totalDegree
    omega

/-- In characteristic `0`, `m` polynomials in `m` variables with nonzero Jacobian determinant
are algebraically independent over `ℂ`. -/
lemma algIndependent_of_jacobian_det_ne_zero {m : ℕ}
    (H : Fin m → MvPolynomial (Fin m) ℂ)
    (hdet : (Matrix.of fun i j : Fin m => MvPolynomial.pderiv j (H i)).det ≠ 0) :
    Function.Injective (MvPolynomial.aeval H : MvPolynomial (Fin m) ℂ →ₐ[ℂ] MvPolynomial (Fin m) ℂ) := by
  rw [injective_iff_map_eq_zero]
  intro P hP
  suffices h : ∀ d : ℕ, ∀ Q : MvPolynomial (Fin m) ℂ, Q.totalDegree ≤ d → MvPolynomial.aeval H Q = 0 → Q = 0 from
    h P.totalDegree P le_rfl hP
  intro d
  induction d with
  | zero =>
    intro Q hdeg hQ
    have hC : Q = MvPolynomial.C (Q.coeff 0) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hdeg)
    rw [hC, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq] at hQ
    have hc0 : Q.coeff 0 = 0 := @MvPolynomial.C_injective (Fin m) ℂ _ (Q.coeff 0) 0 (by simpa using hQ)
    rw [hC, hc0, map_zero]
  | succ d ih =>
    intro Q hdeg hQ
    let J : Matrix (Fin m) (Fin m) (MvPolynomial (Fin m) ℂ) :=
      Matrix.of fun i j => MvPolynomial.pderiv j (H i)
    let v : Fin m → MvPolynomial (Fin m) ℂ := fun i => MvPolynomial.aeval H (MvPolynomial.pderiv i Q)
    have hJv : J.transpose.mulVec v = 0 := by
      funext j
      have h0 := congrArg (MvPolynomial.pderiv j) hQ
      rw [map_zero, pderiv_aeval_eq_sum] at h0
      simpa [J, v, Matrix.mulVec, Matrix.transpose_apply, dotProduct, mul_comm] using h0
    have hv0 : ∀ i : Fin m, v i = 0 := by
      have hmul := congrArg J.transpose.adjugate.mulVec hJv
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.det_transpose, Matrix.smul_mulVec,
        Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
      intro i
      have hi := congrFun hmul i
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
      exact (mul_eq_zero.mp hi).resolve_left hdet
    have hpderiv0 : ∀ i : Fin m, MvPolynomial.pderiv i Q = 0 := by
      intro i
      by_contra hne
      have hlt := pderiv_totalDegree_lt Q i hne
      exact hne (ih (MvPolynomial.pderiv i Q) (by omega) (hv0 i))
    have hdeg0 : Q.totalDegree = 0 := pderiv_eq_zero_imp_totalDegree_zero Q hpderiv0
    have hC : Q = MvPolynomial.C (Q.coeff 0) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg0
    rw [hC, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq] at hQ
    have hc0 : Q.coeff 0 = 0 := @MvPolynomial.C_injective (Fin m) ℂ _ (Q.coeff 0) 0 (by simpa using hQ)
    rw [hC, hc0, map_zero]

/-- Box pigeonhole: any `m + 1` polynomials in `m` variables over `ℂ` satisfy a nonzero
polynomial relation over `ℂ`. -/
lemma exists_nonzero_poly_relation {m : ℕ} (H : Fin (m + 1) → MvPolynomial (Fin m) ℂ) :
    ∃ P : MvPolynomial (Fin (m + 1)) ℂ, P ≠ 0 ∧ MvPolynomial.aeval H P = 0 := by
  let M : ℕ := max 1 (Finset.univ.sup fun i : Fin (m + 1) => (H i).totalDegree)
  let k : ℕ := ((m + 1) * M + 1) ^ m + 1
  let B : ℕ := (m + 1) * M * k + 1
  have hM_ge : ∀ i : Fin (m + 1), (H i).totalDegree ≤ M := fun i =>
    le_trans (Finset.le_sup (f := fun j : Fin (m + 1) => (H j).totalDegree) (Finset.mem_univ i))
      (le_max_right _ _)
  have hk_pos : 0 < k := Nat.succ_pos _
  have hB_lt : B ^ m < k ^ (m + 1) := by
    have hB_le : B ≤ ((m + 1) * M + 1) * k := by
      dsimp only [B]
      have : 1 ≤ k := hk_pos
      nlinarith
    calc B ^ m ≤ (((m + 1) * M + 1) * k) ^ m := Nat.pow_le_pow_left hB_le m
      _ = ((m + 1) * M + 1) ^ m * k ^ m := mul_pow _ _ _
      _ < k * k ^ m := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.pow_pos hk_pos)
      _ = k ^ (m + 1) := by rw [pow_succ']
  let Dom := Fin (m + 1) → Fin k
  let Cod := Fin m → Fin B
  let monH : Dom → MvPolynomial (Fin m) ℂ := fun e => ∏ i : Fin (m + 1), (H i) ^ (e i).val
  have hmonH_deg : ∀ e : Dom, (monH e).totalDegree < B := by
    intro e
    have h1 : (monH e).totalDegree ≤ ∑ i : Fin (m + 1), ((H i) ^ (e i).val).totalDegree :=
      MvPolynomial.totalDegree_finset_prod _ _
    have h2 : ∑ i : Fin (m + 1), ((H i) ^ (e i).val).totalDegree ≤
        ∑ i : Fin (m + 1), M * k := by
      apply Finset.sum_le_sum; intro i _
      calc ((H i) ^ (e i).val).totalDegree
          ≤ (e i).val * (H i).totalDegree := MvPolynomial.totalDegree_pow _ _
        _ ≤ k * M := Nat.mul_le_mul (le_of_lt (e i).isLt) (hM_ge i)
        _ = M * k := mul_comm _ _
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2
    have h3 : (m + 1) * (M * k) = (m + 1) * M * k := by ring
    omega
  let toCod : MvPolynomial (Fin m) ℂ →ₗ[ℂ] (Cod → ℂ) :=
    { toFun := fun f t => f.coeff (Finsupp.equivFunOnFinite.symm (fun j => (t j).val))
      map_add' := fun f g => by funext t; simp [MvPolynomial.coeff_add]
      map_smul' := fun c f => by funext t; simp [MvPolynomial.coeff_smul] }
  let L : (Dom → ℂ) →ₗ[ℂ] (Cod → ℂ) :=
    { toFun := fun c => toCod (∑ e : Dom, c e • monH e)
      map_add' := fun c1 c2 => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, map_add]
      map_smul' := fun a c => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, map_smul, RingHom.id_apply] }
  have hlt_rank : Module.finrank ℂ (Cod → ℂ) < Module.finrank ℂ (Dom → ℂ) := by
    rw [Module.finrank_pi, Module.finrank_pi]
    simp only [Cod, Dom, Fintype.card_fun, Fintype.card_fin]
    exact hB_lt
  have hker_pos : 0 < Module.finrank ℂ (LinearMap.ker L) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker L
    have h2 : Module.finrank ℂ (LinearMap.range L) ≤ Module.finrank ℂ (Cod → ℂ) :=
      Submodule.finrank_le _
    omega
  have hker_ne : LinearMap.ker L ≠ ⊥ := by
    intro hbot; rw [hbot, finrank_bot] at hker_pos; omega
  obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  let P : MvPolynomial (Fin (m + 1)) ℂ :=
    ∑ e : Dom, MvPolynomial.C (c e) * ∏ i : Fin (m + 1), (MvPolynomial.X i) ^ (e i).val
  have hP_ne : P ≠ 0 := by
    have hex : ∃ e0 : Dom, c e0 ≠ 0 := by
      by_contra hall; push_neg at hall; exact hc_ne (funext hall)
    obtain ⟨e0, he0⟩ := hex
    intro hP0
    let s0 : Fin (m + 1) →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => (e0 i).val)
    have hcoeff0 := congrArg (fun f : MvPolynomial (Fin (m + 1)) ℂ => f.coeff s0) hP0
    rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_sum] at hcoeff0
    have hterm : ∀ e : Dom,
        (MvPolynomial.C (c e) * ∏ i : Fin (m + 1), (MvPolynomial.X i) ^ (e i).val).coeff s0 =
          if e = e0 then c e0 else 0 := by
      intro e
      have hprod : (∏ i : Fin (m + 1), (MvPolynomial.X i : MvPolynomial (Fin (m + 1)) ℂ) ^ (e i).val) =
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun i => (e i).val)) 1 := by
        rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
        apply Finset.prod_congr rfl; intro i _; rfl
      rw [hprod, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
      have hiff : Finsupp.equivFunOnFinite.symm (fun i => (e i).val) = s0 ↔ e = e0 := by
        constructor
        · intro h; funext i; apply Fin.ext
          have hi := congrFun (congrArg DFunLike.coe h) i
          simpa [s0] using hi
        · intro h; subst h; rfl
      by_cases he : e = e0
      · subst he; simp [hiff.mpr rfl]
      · have hne : Finsupp.equivFunOnFinite.symm (fun i => (e i).val) ≠ s0 := fun h => he (hiff.mp h)
        simp [he, hne]
    simp_rw [hterm] at hcoeff0
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ e0)] at hcoeff0
    exact he0 hcoeff0
  have hP_eval : MvPolynomial.aeval H P = 0 := by
    let Q := ∑ e : Dom, c e • monH e
    have hQ_eq : MvPolynomial.aeval H P = Q := by
      simp only [P, Q, map_sum, map_mul, MvPolynomial.aeval_C, map_prod, map_pow,
        MvPolynomial.aeval_X, monH, MvPolynomial.algebraMap_eq, MvPolynomial.smul_eq_C_mul]
    rw [hQ_eq]
    have hL0 : toCod Q = 0 := LinearMap.mem_ker.mp hc_mem
    ext s
    rw [MvPolynomial.coeff_zero]
    by_cases hs : ∀ j : Fin m, s j < B
    · let t : Cod := fun j => ⟨s j, hs j⟩
      have ht := congrFun hL0 t
      have hs_eq : Finsupp.equivFunOnFinite.symm (fun j => (t j).val) = s := by
        ext j; simp [t]
      simpa [toCod, hs_eq] using ht
    · push_neg at hs
      obtain ⟨j, hj⟩ := hs
      have hdegQ : Q.totalDegree < B := by
        have h1 : Q.totalDegree ≤ Finset.univ.sup (fun e : Dom => (c e • monH e).totalDegree) :=
          MvPolynomial.totalDegree_finset_sum _ _
        have h2 : Finset.univ.sup (fun e : Dom => (c e • monH e).totalDegree) < B := by
          rw [Finset.sup_lt_iff (Nat.succ_pos _)]
          intro e _
          exact lt_of_le_of_lt (MvPolynomial.totalDegree_smul_le _ _) (hmonH_deg e)
        exact lt_of_le_of_lt h1 h2
      by_contra hcs
      have hle : s.sum (fun _ e => e) ≤ Q.totalDegree :=
        MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hcs)
      have hj_le : s j ≤ s.sum (fun _ e => e) := by
        rw [Finsupp.sum]
        by_cases hj_supp : j ∈ s.support
        · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj_supp
        · simp only [Finsupp.mem_support_iff, not_not] at hj_supp
          omega
      omega
  exact ⟨P, hP_ne, hP_eval⟩

/-- Any `f ∈ ℂ[Fin m]` is algebraic over `generatedSubfield H` when `det J_H ≠ 0`. -/
lemma isAlgebraic_over_generatedSubfield {m : ℕ}
    (H : Fin m → MvPolynomial (Fin m) ℂ)
    (hdet : (Matrix.of fun i j : Fin m => MvPolynomial.pderiv j (H i)).det ≠ 0)
    (f : MvPolynomial (Fin m) ℂ) :
    IsAlgebraic (generatedSubfield H)
      (algebraMap (MvPolynomial (Fin m) ℂ) (RatFuncField (Fin m) ℂ) f) := by
  let ι := algebraMap (MvPolynomial (Fin m) ℂ) (RatFuncField (Fin m) ℂ)
  let KH := generatedSubfield H
  let Hext : Fin (m + 1) → MvPolynomial (Fin m) ℂ := Fin.cons f H
  obtain ⟨P, hP_ne, hP_eval⟩ := exists_nonzero_poly_relation Hext
  let e := MvPolynomial.finSuccEquiv ℂ m
  let Q : Polynomial (MvPolynomial (Fin m) ℂ) := e P
  have hQ_ne : Q ≠ 0 := fun h0 => hP_ne (e.injective (by change e P = e 0; rw [map_zero]; exact h0))
  let φH : MvPolynomial (Fin m) ℂ →+* KH :=
    (MvPolynomial.aeval (fun i : Fin m =>
      (⟨ι (H i), IntermediateField.subset_adjoin ℂ _ ⟨i, rfl⟩⟩ : KH))).toRingHom
  have hφH_val : ∀ g : MvPolynomial (Fin m) ℂ, (φH g : RatFuncField (Fin m) ℂ) = ι (MvPolynomial.aeval H g) := by
    intro g
    induction g using MvPolynomial.induction_on with
    | C a =>
      simp only [φH, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C,
        MvPolynomial.algebraMap_eq]
      rfl
    | add g1 g2 h1 h2 =>
      simp only [map_add, IntermediateField.coe_add, h1, h2]
    | mul_X g1 i h1 =>
      rw [map_mul, IntermediateField.coe_mul, h1, map_mul, MvPolynomial.aeval_X, map_mul]
      simp [φH]
  have hφH_inj : Function.Injective φH := by
    intro g1 g2 h
    have hval := congrArg Subtype.val h
    rw [hφH_val, hφH_val] at hval
    exact algIndependent_of_jacobian_det_ne_zero H hdet
      (IsFractionRing.injective (MvPolynomial (Fin m) ℂ) (RatFuncField (Fin m) ℂ) hval)
  let Q_KH : Polynomial KH := Q.map φH
  have hQ_KH_ne : Q_KH ≠ 0 := by
    intro h0
    apply hQ_ne
    apply Polynomial.ext; intro d
    have hd := congrArg (fun p => p.coeff d) h0
    rw [Polynomial.coeff_zero, Polynomial.coeff_map] at hd
    rw [Polynomial.coeff_zero]
    exact hφH_inj (by rw [hd, map_zero])
  refine ⟨Q_KH, hQ_KH_ne, ?_⟩
  have heval_eq : Polynomial.aeval (ι f) Q_KH = ι (MvPolynomial.aeval Hext P) := by
    have h1 : Polynomial.aeval (ι f) Q_KH =
        Polynomial.eval₂ (ι.comp (MvPolynomial.aeval H).toRingHom) (ι f) Q := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have hcomp : (algebraMap KH (RatFuncField (Fin m) ℂ)).comp φH =
          ι.comp (MvPolynomial.aeval H).toRingHom := RingHom.ext hφH_val
      rw [hcomp]
    rw [h1]
    -- Show `eval₂ (ι ∘ aeval H) (ι f) (e P) = ι (aeval (Fin.cons f H) P)` by induction on `P`!
    have h2 : ∀ R : MvPolynomial (Fin (m + 1)) ℂ,
        Polynomial.eval₂ (ι.comp (MvPolynomial.aeval H).toRingHom) (ι f) (e R) =
          ι (MvPolynomial.aeval Hext R) := by
      intro R
      induction R using MvPolynomial.induction_on with
      | C a =>
        simp [e, MvPolynomial.finSuccEquiv_apply, MvPolynomial.eval₂Hom_C, MvPolynomial.algebraMap_eq]
      | add R1 R2 h1 h2 =>
        rw [map_add, Polynomial.eval₂_add, h1, h2, map_add, map_add]
      | mul_X R1 i h1 =>
        rw [map_mul, Polynomial.eval₂_mul, h1, map_mul, map_mul]
        congr 1
        refine Fin.cases ?_ ?_ i
        · simp [e, Hext, MvPolynomial.finSuccEquiv_X_zero]
        · intro j
          simp [e, Hext, MvPolynomial.finSuccEquiv_X_succ]
    exact h2 P
  rw [heval_eq, hP_eval, map_zero]

/-- Finiteness of `RatFuncField (Fin m) ℂ` over `generatedSubfield H` whenever `det J_H ≠ 0`. -/
lemma finite_ratFunc_over_generatedSubfield {m : ℕ}
    (H : Fin m → MvPolynomial (Fin m) ℂ)
    (hdet : (Matrix.of fun i j : Fin m => MvPolynomial.pderiv j (H i)).det ≠ 0) :
    Module.Finite (generatedSubfield H) (RatFuncField (Fin m) ℂ) := by
  let ι := algebraMap (MvPolynomial (Fin m) ℂ) (RatFuncField (Fin m) ℂ)
  let KH := generatedSubfield H
  let S : Set (RatFuncField (Fin m) ℂ) := Set.range (fun j : Fin m => ι (MvPolynomial.X j))
  have htop : IntermediateField.adjoin KH S = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin m) ℂ) x
    have hmem_poly : ∀ g : MvPolynomial (Fin m) ℂ, ι g ∈ IntermediateField.adjoin KH S := by
      intro g
      induction g using MvPolynomial.induction_on with
      | C a =>
        have ha : ι (MvPolynomial.C a) = algebraMap KH (RatFuncField (Fin m) ℂ) (algebraMap ℂ KH a) := rfl
        rw [ha]; exact IntermediateField.algebraMap_mem _ _
      | add g1 g2 h1 h2 => rw [map_add]; exact add_mem h1 h2
      | mul_X g1 j h1 =>
        rw [map_mul]
        exact mul_mem h1 (IntermediateField.subset_adjoin KH S ⟨j, rfl⟩)
    exact div_mem (hmem_poly p) (hmem_poly q)
  have hfin_adjoin : Module.Finite KH (IntermediateField.adjoin KH S) := by
    have hfinS : S.Finite := Set.finite_range _
    have halg : ∀ y ∈ S, IsIntegral KH y := by
      rintro _ ⟨j, rfl⟩
      exact (isAlgebraic_over_generatedSubfield H hdet (MvPolynomial.X j)).isIntegral
    exact IntermediateField.finiteDimensional_adjoin (fun y hy => halg y hy)
  let eTop : (IntermediateField.adjoin KH S) ≃ₗ[KH] RatFuncField (Fin m) ℂ :=
    (IntermediateField.equivOfEq htop).toLinearEquiv.trans IntermediateField.topEquiv.toLinearEquiv
  exact Module.Finite.equiv eTop

/-! ### 2. The `t`-adic Valuation `ordT`, Zero-Evaluation `eval0`, and Derivations on `ℂ(x, t)` -/

/-- Embed `ℂ[Option (Fin q)]` into `Polynomial (ℂ(Fin q))` viewing `none` as the polynomial
indeterminate `t` over `ℂ(x)`. -/
noncomputable def toPolyT {q : ℕ} :
    MvPolynomial (Option (Fin q)) ℂ →+* Polynomial (RatFuncField (Fin q) ℂ) :=
  (Polynomial.mapRingHom (algebraMap (MvPolynomial (Fin q) ℂ) (RatFuncField (Fin q) ℂ))).comp
    (MvPolynomial.optionEquivLeft ℂ (Fin q)).toRingHom

lemma toPolyT_injective {q : ℕ} : Function.Injective (@toPolyT q) := by
  have h1 : Function.Injective (Polynomial.mapRingHom
      (algebraMap (MvPolynomial (Fin q) ℂ) (RatFuncField (Fin q) ℂ))) :=
    Polynomial.map_injective _ (IsFractionRing.injective _ _)
  exact h1.comp (MvPolynomial.optionEquivLeft ℂ (Fin q)).injective

lemma toPolyT_X_none {q : ℕ} :
    toPolyT (MvPolynomial.X (none : Option (Fin q))) = Polynomial.X := by
  simp [toPolyT, MvPolynomial.optionEquivLeft_X_none]

lemma toPolyT_X_some {q : ℕ} (j : Fin q) :
    toPolyT (MvPolynomial.X (some j : Option (Fin q))) =
      Polynomial.C (algebraMap (MvPolynomial (Fin q) ℂ) (RatFuncField (Fin q) ℂ) (MvPolynomial.X j)) := by
  simp [toPolyT, MvPolynomial.optionEquivLeft_X_some]

lemma specializeZero_add {q : ℕ} (f g : MvPolynomial (Option (Fin q)) ℂ) :
    specializeZero (f + g) = specializeZero f + specializeZero g := by
  simp [specializeZero]

lemma specializeZero_mul {q : ℕ} (f g : MvPolynomial (Option (Fin q)) ℂ) :
    specializeZero (f * g) = specializeZero f * specializeZero g := by
  simp [specializeZero]

lemma specializeZero_pow {q : ℕ} (f : MvPolynomial (Option (Fin q)) ℂ) (k : ℕ) :
    specializeZero (f ^ k) = (specializeZero f) ^ k := by
  simp [specializeZero]

lemma toPolyT_coeff_zero {q : ℕ} (f : MvPolynomial (Option (Fin q)) ℂ) :
    (toPolyT f).coeff 0 =
      algebraMap (MvPolynomial (Fin q) ℂ) (RatFuncField (Fin q) ℂ) (specializeZero f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp [toPolyT, specializeZero, MvPolynomial.algebraMap_eq]
  | add f g hf hg =>
    rw [map_add, Polynomial.coeff_add, hf, hg, specializeZero_add, map_add]
  | mul_X f v hf =>
    cases v with
    | none =>
      simp [toPolyT_X_none, specializeZero, map_mul, Polynomial.mul_coeff_zero]
    | some j =>
      simp [toPolyT_X_some, specializeZero, map_mul, Polynomial.mul_coeff_zero, hf]

/-- `t`-order on nonzero polynomials over `ℂ(x)` via `Polynomial.natTrailingDegree`. -/
noncomputable def ordPoly {q : ℕ} (p : Polynomial (RatFuncField (Fin q) ℂ)) : ℕ :=
  p.natTrailingDegree

lemma ordPoly_one {q : ℕ} :
    ordPoly (1 : Polynomial (RatFuncField (Fin q) ℂ)) = 0 :=
  Polynomial.natTrailingDegree_one

lemma ordPoly_neg_one {q : ℕ} :
    ordPoly (-1 : Polynomial (RatFuncField (Fin q) ℂ)) = 0 := by
  rw [ordPoly, Polynomial.natTrailingDegree_neg, Polynomial.natTrailingDegree_one]

lemma pow_X_dvd_iff_le_ordPoly {q : ℕ} {p : Polynomial (RatFuncField (Fin q) ℂ)}
    (hp : p ≠ 0) (k : ℕ) :
    Polynomial.X ^ k ∣ p ↔ k ≤ ordPoly p := by
  rw [Polynomial.X_pow_dvd_iff]
  constructor
  · intro h
    by_contra hgt
    push_neg at hgt
    exact (Polynomial.coeff_natTrailingDegree_ne_zero.mpr hp) (h p.natTrailingDegree hgt)
  · intro hle i hi
    exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (lt_of_lt_of_le hi hle)

lemma ordPoly_mul {q : ℕ} {p1 p2 : Polynomial (RatFuncField (Fin q) ℂ)}
    (h1 : p1 ≠ 0) (h2 : p2 ≠ 0) :
    ordPoly (p1 * p2) = ordPoly p1 + ordPoly p2 :=
  Polynomial.natTrailingDegree_mul h1 h2

lemma ordPoly_eq_zero_iff {q : ℕ} {p : Polynomial (RatFuncField (Fin q) ℂ)} (hp : p ≠ 0) :
    ordPoly p = 0 ↔ p.coeff 0 ≠ 0 := by
  constructor
  · intro h0 hc0
    have hdvd : Polynomial.X ∣ p := Polynomial.X_dvd_iff.mpr hc0
    have hle : 1 ≤ ordPoly p := (pow_X_dvd_iff_le_ordPoly hp 1).mp (by simpa using hdvd)
    omega
  · intro hne
    by_contra hpos
    have h1 : 1 ≤ ordPoly p := Nat.pos_of_ne_zero hpos
    have hdvd : Polynomial.X ∣ p := by simpa using (pow_X_dvd_iff_le_ordPoly hp 1).mpr h1
    exact hne (Polynomial.X_dvd_iff.mp hdvd)

lemma ordPoly_add_ge_min {q : ℕ} {p1 p2 : Polynomial (RatFuncField (Fin q) ℂ)}
    (h1 : p1 ≠ 0) (h2 : p2 ≠ 0) (hsum : p1 + p2 ≠ 0) :
    min (ordPoly p1) (ordPoly p2) ≤ ordPoly (p1 + p2) := by
  rw [← pow_X_dvd_iff_le_ordPoly hsum]
  have hd1 : Polynomial.X ^ min (ordPoly p1) (ordPoly p2) ∣ p1 :=
    (pow_X_dvd_iff_le_ordPoly h1 _).mpr (min_le_left _ _)
  have hd2 : Polynomial.X ^ min (ordPoly p1) (ordPoly p2) ∣ p2 :=
    (pow_X_dvd_iff_le_ordPoly h2 _).mpr (min_le_right _ _)
  exact dvd_add hd1 hd2

lemma ordPoly_add_eq_of_lt {q : ℕ} {p1 p2 : Polynomial (RatFuncField (Fin q) ℂ)}
    (h1 : p1 ≠ 0) (h2 : p2 ≠ 0) (hlt : ordPoly p1 < ordPoly p2) :
    p1 + p2 ≠ 0 ∧ ordPoly (p1 + p2) = ordPoly p1 := by
  have hd1 : Polynomial.X ^ ordPoly p1 ∣ p1 := (pow_X_dvd_iff_le_ordPoly h1 _).mpr le_rfl
  have hd2 : Polynomial.X ^ (ordPoly p1 + 1) ∣ p2 := (pow_X_dvd_iff_le_ordPoly h2 _).mpr hlt
  obtain ⟨r1, hr1⟩ := hd1
  obtain ⟨r2, hr2⟩ := hd2
  have hr1_c0 : r1.coeff 0 ≠ 0 := by
    intro h0
    have hX : Polynomial.X ∣ r1 := Polynomial.X_dvd_iff.mpr h0
    obtain ⟨r1', hr1'⟩ := hX
    have hle : ordPoly p1 + 1 ≤ ordPoly p1 :=
      (pow_X_dvd_iff_le_ordPoly h1 _).mp ⟨r1', by rw [pow_succ, mul_assoc, ← hr1', ← hr1]⟩
    omega
  have hsum_fac : p1 + p2 = Polynomial.X ^ ordPoly p1 * (r1 + Polynomial.X * r2) := by
    conv_lhs => rw [hr1, hr2]
    rw [pow_succ, mul_add, ← mul_assoc]
  have hcoeff0 : (r1 + Polynomial.X * r2).coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_add, Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero, zero_mul, add_zero]
    exact hr1_c0
  have hfac_ne : r1 + Polynomial.X * r2 ≠ 0 := fun h0 => hcoeff0 (by rw [h0, Polynomial.coeff_zero])
  have hsum_ne : p1 + p2 ≠ 0 := by
    rw [hsum_fac]; exact mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) hfac_ne
  refine ⟨hsum_ne, ?_⟩
  rw [hsum_fac, ordPoly_mul (pow_ne_zero _ Polynomial.X_ne_zero) hfac_ne,
    (ordPoly_eq_zero_iff hfac_ne).mpr hcoeff0, add_zero]
  exact Polynomial.natTrailingDegree_X_pow (ordPoly p1)

/-- Factor out `X^k` from a polynomial `p` (`k ≤ ordPoly p`), returning the quotient polynomial. -/
noncomputable def divXPow {q : ℕ} (p : Polynomial (RatFuncField (Fin q) ℂ)) (k : ℕ) :
    Polynomial (RatFuncField (Fin q) ℂ) :=
  (Polynomial.divX)^[k] p

lemma divXPow_coeff {q : ℕ} (p : Polynomial (RatFuncField (Fin q) ℂ)) (k n : ℕ) :
    (divXPow p k).coeff n = p.coeff (n + k) := by
  induction k generalizing p n with
  | zero => simp [divXPow]
  | succ k ih =>
    simp only [divXPow, Function.iterate_succ_apply]
    change (divXPow (Polynomial.divX p) k).coeff n = p.coeff (n + (k + 1))
    rw [ih, Polynomial.coeff_divX, Nat.add_assoc]

lemma X_pow_mul_divXPow {q : ℕ} {p : Polynomial (RatFuncField (Fin q) ℂ)} {k : ℕ}
    (hdvd : Polynomial.X ^ k ∣ p) :
    Polynomial.X ^ k * divXPow p k = p := by
  obtain ⟨r, rfl⟩ := hdvd
  apply Polynomial.ext; intro n
  rw [Polynomial.coeff_X_pow_mul']
  by_cases hn : k ≤ n
  · rw [if_pos hn, divXPow_coeff, Polynomial.coeff_X_pow_mul', if_pos (Nat.le_add_left k (n - k)),
      Nat.add_sub_cancel, Polynomial.coeff_X_pow_mul', if_pos hn]
  · rw [if_neg hn, Polynomial.coeff_X_pow_mul', if_neg hn]

/-- `t`-adic order on `RatFuncField (Option (Fin q)) ℂ` (returns `0` on `0`, exact `ℤ` valuation on
nonzero elements). -/
noncomputable def ordT {q : ℕ} (u : RatFuncField (Option (Fin q)) ℂ) : ℤ :=
  if hu : u = 0 then 0
  else
    let h := IsFractionRing.div_surjective (A := MvPolynomial (Option (Fin q)) ℂ) u
    (ordPoly (toPolyT h.choose) : ℤ) - (ordPoly (toPolyT h.choose_spec.choose) : ℤ)

lemma ordT_div {q : ℕ} {f g : MvPolynomial (Option (Fin q)) ℂ} (hf : f ≠ 0) (hg : g ≠ 0) :
    let ι := algebraMap (MvPolynomial (Option (Fin q)) ℂ) (RatFuncField (Option (Fin q)) ℂ)
    ordT (ι f / ι g) = (ordPoly (toPolyT f) : ℤ) - (ordPoly (toPolyT g) : ℤ) := by
  intro ι
  have hιf : ι f ≠ 0 := fun h => hf (IsFractionRing.injective _ _ (by rw [h, map_zero]))
  have hιg : ι g ≠ 0 := fun h => hg (IsFractionRing.injective _ _ (by rw [h, map_zero]))
  have hu : ι f / ι g ≠ 0 := div_ne_zero hιf hιg
  simp only [ordT, hu, ↓reduceDIte]
  let h := IsFractionRing.div_surjective (A := MvPolynomial (Option (Fin q)) ℂ) (ι f / ι g)
  let f' := h.choose
  let g' := h.choose_spec.choose
  have hg'_mem : g' ∈ nonZeroDivisors (MvPolynomial (Option (Fin q)) ℂ) := h.choose_spec.choose_spec.1
  have heq : ι f' / ι g' = ι f / ι g := h.choose_spec.choose_spec.2
  have hg'_ne : g' ≠ 0 := nonZeroDivisors.ne_zero hg'_mem
  have hιg' : ι g' ≠ 0 := fun h0 => hg'_ne (IsFractionRing.injective _ _ (by rw [h0, map_zero]))
  have hf'_ne : f' ≠ 0 := by
    intro h0; rw [h0, map_zero, zero_div] at heq; exact hu heq.symm
  have hcross : f' * g = f * g' := by
    apply IsFractionRing.injective (MvPolynomial (Option (Fin q)) ℂ) (RatFuncField (Option (Fin q)) ℂ)
    rw [map_mul, map_mul]
    have := (div_eq_div_iff hιg' hιg).mp heq
    exact this
  have hpf : toPolyT f ≠ 0 := fun h0 => hf (toPolyT_injective (by rw [h0, map_zero]))
  have hpg : toPolyT g ≠ 0 := fun h0 => hg (toPolyT_injective (by rw [h0, map_zero]))
  have hpf' : toPolyT f' ≠ 0 := fun h0 => hf'_ne (toPolyT_injective (by rw [h0, map_zero]))
  have hpg' : toPolyT g' ≠ 0 := fun h0 => hg'_ne (toPolyT_injective (by rw [h0, map_zero]))
  have hord := congrArg (fun p => ordPoly (toPolyT p)) hcross
  rw [map_mul, map_mul, ordPoly_mul hpf' hpg, ordPoly_mul hpf hpg'] at hord
  change (ordPoly (toPolyT f') : ℤ) - (ordPoly (toPolyT g') : ℤ) =
    (ordPoly (toPolyT f) : ℤ) - (ordPoly (toPolyT g) : ℤ)
  omega

lemma ordT_algebraMap {q : ℕ} {f : MvPolynomial (Option (Fin q)) ℂ} (hf : f ≠ 0) :
    ordT (algebraMap (MvPolynomial (Option (Fin q)) ℂ) (RatFuncField (Option (Fin q)) ℂ) f) =
      (ordPoly (toPolyT f) : ℤ) := by
  have h := ordT_div hf (one_ne_zero (α := MvPolynomial (Option (Fin q)) ℂ))
  simpa [map_one, div_one, ordPoly_one] using h

lemma ordT_mul {q : ℕ} {u v : RatFuncField (Option (Fin q)) ℂ} (hu : u ≠ 0) (hv : v ≠ 0) :
    ordT (u * v) = ordT u + ordT v := by
  obtain ⟨f1, g1, hg1, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Option (Fin q)) ℂ) u
  obtain ⟨f2, g2, hg2, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Option (Fin q)) ℂ) v
  have hg1_ne : g1 ≠ 0 := nonZeroDivisors.ne_zero hg1
  have hg2_ne : g2 ≠ 0 := nonZeroDivisors.ne_zero hg2
  have hf1_ne : f1 ≠ 0 := fun h0 => by rw [h0, map_zero, zero_div] at hu; exact hu rfl
  have hf2_ne : f2 ≠ 0 := fun h0 => by rw [h0, map_zero, zero_div] at hv; exact hv rfl
  rw [div_mul_div_comm, ← map_mul, ← map_mul,
    ordT_div (mul_ne_zero hf1_ne hf2_ne) (mul_ne_zero hg1_ne hg2_ne),
    ordT_div hf1_ne hg1_ne, ordT_div hf2_ne hg2_ne, map_mul, map_mul,
    ordPoly_mul (fun h => hf1_ne (toPolyT_injective (by rw [h, map_zero])))
      (fun h => hf2_ne (toPolyT_injective (by rw [h, map_zero]))),
    ordPoly_mul (fun h => hg1_ne (toPolyT_injective (by rw [h, map_zero])))
      (fun h => hg2_ne (toPolyT_injective (by rw [h, map_zero])))]
  omega

lemma ordT_inv {q : ℕ} {u : RatFuncField (Option (Fin q)) ℂ} (hu : u ≠ 0) :
    ordT u⁻¹ = -ordT u := by
  have h1 : ordT (1 : RatFuncField (Option (Fin q)) ℂ) = 0 := by
    have := ordT_algebraMap (q := q) (f := 1) one_ne_zero
    simpa [map_one, ordPoly_one] using this
  have hmul := ordT_mul hu (inv_ne_zero hu)
  rw [mul_inv_cancel₀ hu, h1] at hmul
  omega

lemma ordT_zpow {q : ℕ} {u : RatFuncField (Option (Fin q)) ℂ} (hu : u ≠ 0) (n : ℤ) :
    ordT (u ^ n) = n * ordT u := by
  cases n with
  | ofNat k =>
    induction k with
    | zero =>
      simp only [Int.ofNat_eq_natCast, Nat.cast_zero, zpow_zero, zero_mul]
      have := ordT_algebraMap (q := q) (f := 1) one_ne_zero
      simpa [map_one, ordPoly_one] using this
    | succ k ih =>
      simp only [Int.ofNat_eq_natCast, Nat.cast_succ, zpow_add_one₀ hu,
        ordT_mul (zpow_ne_zero _ hu) hu] at ih ⊢
      linarith
  | negSucc k =>
    rw [zpow_negSucc, ordT_inv (pow_ne_zero _ hu)]
    have hpow : ordT (u ^ (k + 1 : ℕ)) = ((k + 1 : ℕ) : ℤ) * ordT u := by
      induction k with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, ordT_mul (pow_ne_zero _ hu) hu, ih]
        push_cast; ring
    rw [hpow, Int.negSucc_eq]; push_cast; ring

lemma ordT_add_ge_min {q : ℕ} {u v : RatFuncField (Option (Fin q)) ℂ}
    (hu : u ≠ 0) (hv : v ≠ 0) (hsum : u + v ≠ 0) :
    min (ordT u) (ordT v) ≤ ordT (u + v) := by
  obtain ⟨f1, g1, hg1, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Option (Fin q)) ℂ) u
  obtain ⟨f2, g2, hg2, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Option (Fin q)) ℂ) v
  let ι := algebraMap (MvPolynomial (Option (Fin q)) ℂ) (RatFuncField (Option (Fin q)) ℂ)
  have hg1_ne : g1 ≠ 0 := nonZeroDivisors.ne_zero hg1
  have hg2_ne : g2 ≠ 0 := nonZeroDivisors.ne_zero hg2
  have hf1_ne : f1 ≠ 0 := fun h0 => by rw [h0, map_zero, zero_div] at hu; exact hu rfl
  have hf2_ne : f2 ≠ 0 := fun h0 => by rw [h0, map_zero, zero_div] at hv; exact hv rfl
  have hιg1 : ι g1 ≠ 0 := fun h0 => hg1_ne (IsFractionRing.injective (MvPolynomial (Option (Fin q)) ℂ)
    (RatFuncField (Option (Fin q)) ℂ) (by rw [map_zero]; exact h0))
  have hιg2 : ι g2 ≠ 0 := fun h0 => hg2_ne (IsFractionRing.injective (MvPolynomial (Option (Fin q)) ℂ)
    (RatFuncField (Option (Fin q)) ℂ) (by rw [map_zero]; exact h0))
  have hadd : ι f1 / ι g1 + ι f2 / ι g2 = ι (f1 * g2 + f2 * g1) / ι (g1 * g2) := by
    rw [div_add_div _ _ hιg1 hιg2, map_add, map_mul, map_mul, map_mul]; ring
  have hnum_ne : f1 * g2 + f2 * g1 ≠ 0 := by
    intro h0; rw [hadd, h0, map_zero, zero_div] at hsum; exact hsum rfl
  rw [hadd, ordT_div hnum_ne (mul_ne_zero hg1_ne hg2_ne),
    ordT_div hf1_ne hg1_ne, ordT_div hf2_ne hg2_ne]
  have hp1 : toPolyT (f1 * g2) ≠ 0 := fun h => mul_ne_zero hf1_ne hg2_ne (toPolyT_injective (by rw [h, map_zero]))
  have hp2 : toPolyT (f2 * g1) ≠ 0 := fun h => mul_ne_zero hf2_ne hg1_ne (toPolyT_injective (by rw [h, map_zero]))
  have hpsum : toPolyT (f1 * g2) + toPolyT (f2 * g1) ≠ 0 := by
    rw [← map_add]; exact fun h => hnum_ne (toPolyT_injective (by rw [h, map_zero]))
  have hmin := ordPoly_add_ge_min hp1 hp2 hpsum
  rw [← map_add] at hmin
  rw [map_mul, ordPoly_mul (fun h => hg1_ne (toPolyT_injective (by rw [h, map_zero])))
    (fun h => hg2_ne (toPolyT_injective (by rw [h, map_zero])))]
  rw [map_mul, ordPoly_mul (fun h => hf1_ne (toPolyT_injective (by rw [h, map_zero])))
    (fun h => hg2_ne (toPolyT_injective (by rw [h, map_zero])))] at hmin
  rw [map_mul, ordPoly_mul (fun h => hf2_ne (toPolyT_injective (by rw [h, map_zero])))
    (fun h => hg1_ne (toPolyT_injective (by rw [h, map_zero])))] at hmin
  omega

lemma ordT_add_eq_of_lt {q : ℕ} {u v : RatFuncField (Option (Fin q)) ℂ}
    (hu : u ≠ 0) (hv : v ≠ 0) (hlt : ordT u < ordT v) :
    u + v ≠ 0 ∧ ordT (u + v) = ordT u := by
  have hneg1 : ordT (-1 : RatFuncField (Option (Fin q)) ℂ) = 0 := by
    have := ordT_algebraMap (q := q) (f := -1) (neg_ne_zero.mpr one_ne_zero)
    simpa [map_neg, map_one, ordPoly_neg_one] using this
  have hsum_ne : u + v ≠ 0 := by
    intro h0
    have heq : v = -u := eq_neg_of_add_eq_zero_right h0
    have hneg : ordT (-u) = ordT u := by
      rw [show -u = (-1) * u by ring, ordT_mul (neg_ne_zero.mpr one_ne_zero) hu, hneg1, zero_add]
    rw [heq, hneg] at hlt
    omega
  refine ⟨hsum_ne, le_antisymm ?_ ?_⟩
  · by_contra hgt; push_neg at hgt
    have h1 : min (ordT (u + v)) (ordT (-v)) ≤ ordT ((u + v) + (-v)) :=
      ordT_add_ge_min hsum_ne (neg_ne_zero.mpr hv) (by simpa using hu)
    have hnegv : ordT (-v) = ordT v := by
      rw [show -v = (-1) * v by ring, ordT_mul (neg_ne_zero.mpr one_ne_zero) hv, hneg1, zero_add]
    rw [add_neg_cancel_right, hnegv] at h1
    omega
  · have := ordT_add_ge_min hu hv hsum_ne
    omega

/-- Evaluation at `t = 0` (`eval0 : ℂ(x, t) → ℂ(x)`) for elements with `ordT ≥ 0` (returns `0` on
elements with `ordT < 0` or `u = 0`). -/
noncomputable def eval0 {q : ℕ} (u : RatFuncField (Option (Fin q)) ℂ) : RatFuncField (Fin q) ℂ :=
  if hu : u = 0 then 0
  else if hge : 0 ≤ ordT u then
    let h := IsFractionRing.div_surjective (A := MvPolynomial (Option (Fin q)) ℂ) u
    let f := toPolyT h.choose
    let g := toPolyT h.choose_spec.choose
    (divXPow f (ordPoly g)).coeff 0 / (divXPow g (ordPoly g)).coeff 0
  else 0

lemma eval0_div {q : ℕ} {f g : MvPolynomial (Option (Fin q)) ℂ} (hg : g ≠ 0)
    (hle : f = 0 ∨ ordPoly (toPolyT g) ≤ ordPoly (toPolyT f)) :
    let ι := algebraMap (MvPolynomial (Option (Fin q)) ℂ) (RatFuncField (Option (Fin q)) ℂ)
    eval0 (ι f / ι g) =
      (divXPow (toPolyT f) (ordPoly (toPolyT g))).coeff 0 /
        (divXPow (toPolyT g) (ordPoly (toPolyT g))).coeff 0 := by
  intro ι
  by_cases hf : f = 0
  · subst hf
    simp [eval0, divXPow_coeff]
  · have hle' : ordPoly (toPolyT g) ≤ ordPoly (toPolyT f) := hle.resolve_left hf
    have hιf : ι f ≠ 0 := fun h => hf (IsFractionRing.injective _ _ (by rw [h, map_zero]))
    have hιg : ι g ≠ 0 := fun h => hg (IsFractionRing.injective _ _ (by rw [h, map_zero]))
    have hu : ι f / ι g ≠ 0 := div_ne_zero hιf hιg
    have hord : 0 ≤ ordT (ι f / ι g) := by rw [ordT_div hf hg]; omega
    simp only [eval0, hu, hord, ↓reduceDIte]
    let h := IsFractionRing.div_surjective (A := MvPolynomial (Option (Fin q)) ℂ) (ι f / ι g)
    let f' := h.choose
    let g' := h.choose_spec.choose
    have hg'_ne : g' ≠ 0 := nonZeroDivisors.ne_zero h.choose_spec.choose_spec.1
    have hιg' : ι g' ≠ 0 := fun h0 => hg'_ne (IsFractionRing.injective _ _ (by rw [h0, map_zero]))
    have hf'_ne : f' ≠ 0 := by
      intro h0
      have heq' : ι f' / ι g' = ι f / ι g := h.choose_spec.choose_spec.2
      rw [h0, map_zero, zero_div] at heq'
      exact hu heq'.symm
    have hcross : f' * g = f * g' := by
      apply IsFractionRing.injective (MvPolynomial (Option (Fin q)) ℂ) (RatFuncField (Option (Fin q)) ℂ)
      rw [map_mul, map_mul]
      exact (div_eq_div_iff hιg' hιg).mp h.choose_spec.choose_spec.2
    have hpf : toPolyT f ≠ 0 := fun h0 => hf (toPolyT_injective (by rw [h0, map_zero]))
    have hpg : toPolyT g ≠ 0 := fun h0 => hg (toPolyT_injective (by rw [h0, map_zero]))
    have hpf' : toPolyT f' ≠ 0 := fun h0 => hf'_ne (toPolyT_injective (by rw [h0, map_zero]))
    have hpg' : toPolyT g' ≠ 0 := fun h0 => hg'_ne (toPolyT_injective (by rw [h0, map_zero]))
    have hle_f' : ordPoly (toPolyT g') ≤ ordPoly (toPolyT f') := by
      have h1 := congrArg (fun p => ordPoly (toPolyT p)) hcross
      rw [map_mul, map_mul, ordPoly_mul hpf' hpg, ordPoly_mul hpf hpg'] at h1
      omega
    have hd_g : (divXPow (toPolyT g) (ordPoly (toPolyT g))).coeff 0 ≠ 0 := by
      intro hc0
      have hfac := X_pow_mul_divXPow ((pow_X_dvd_iff_le_ordPoly hpg _).mpr le_rfl)
      obtain ⟨r, hr⟩ := Polynomial.X_dvd_iff.mpr hc0
      have hle1 : ordPoly (toPolyT g) + 1 ≤ ordPoly (toPolyT g) :=
        (pow_X_dvd_iff_le_ordPoly hpg _).mp ⟨r, by rw [pow_succ, mul_assoc, ← hr, hfac]⟩
      omega
    have hd_g' : (divXPow (toPolyT g') (ordPoly (toPolyT g'))).coeff 0 ≠ 0 := by
      intro hc0
      have hfac := X_pow_mul_divXPow ((pow_X_dvd_iff_le_ordPoly hpg' _).mpr le_rfl)
      obtain ⟨r, hr⟩ := Polynomial.X_dvd_iff.mpr hc0
      have hle1 : ordPoly (toPolyT g') + 1 ≤ ordPoly (toPolyT g') :=
        (pow_X_dvd_iff_le_ordPoly hpg' _).mp ⟨r, by rw [pow_succ, mul_assoc, ← hr, hfac]⟩
      omega
    change (divXPow (toPolyT f') (ordPoly (toPolyT g'))).coeff 0 /
        (divXPow (toPolyT g') (ordPoly (toPolyT g'))).coeff 0 =
      (divXPow (toPolyT f) (ordPoly (toPolyT g))).coeff 0 /
        (divXPow (toPolyT g) (ordPoly (toPolyT g))).coeff 0
    rw [div_eq_div_iff hd_g' hd_g]
    have hmul_poly : toPolyT f' * toPolyT g = toPolyT f * toPolyT g' := by
      rw [← map_mul, ← map_mul, hcross]
    have hfac_lhs : toPolyT f' * toPolyT g =
        Polynomial.X ^ (ordPoly (toPolyT g') + ordPoly (toPolyT g)) *
          (divXPow (toPolyT f') (ordPoly (toPolyT g')) * divXPow (toPolyT g) (ordPoly (toPolyT g))) := by
      rw [pow_add, mul_mul_mul_comm,
        X_pow_mul_divXPow ((pow_X_dvd_iff_le_ordPoly hpf' _).mpr hle_f'),
        X_pow_mul_divXPow ((pow_X_dvd_iff_le_ordPoly hpg _).mpr le_rfl)]
    have hfac_rhs : toPolyT f * toPolyT g' =
        Polynomial.X ^ (ordPoly (toPolyT g') + ordPoly (toPolyT g)) *
          (divXPow (toPolyT f) (ordPoly (toPolyT g)) * divXPow (toPolyT g') (ordPoly (toPolyT g'))) := by
      rw [add_comm, pow_add, mul_mul_mul_comm,
        X_pow_mul_divXPow ((pow_X_dvd_iff_le_ordPoly hpf _).mpr hle'),
        X_pow_mul_divXPow ((pow_X_dvd_iff_le_ordPoly hpg' _).mpr le_rfl)]
    rw [hfac_lhs, hfac_rhs] at hmul_poly
    have hcan := mul_left_cancel₀ (pow_ne_zero _ Polynomial.X_ne_zero) hmul_poly
    have hc0 := congrArg (fun p => p.coeff 0) hcan
    simpa [Polynomial.mul_coeff_zero] using hc0

lemma eval0_algebraMap {q : ℕ} (f : MvPolynomial (Option (Fin q)) ℂ) :
    eval0 (algebraMap (MvPolynomial (Option (Fin q)) ℂ) (RatFuncField (Option (Fin q)) ℂ) f) =
      algebraMap (MvPolynomial (Fin q) ℂ) (RatFuncField (Fin q) ℂ) (specializeZero f) := by
  have h := eval0_div (f := f) (g := 1) one_ne_zero (Or.inr (by rw [map_one, ordPoly_one]; exact Nat.zero_le _))
  simpa [map_one, div_one, ordPoly_one, divXPow_coeff, toPolyT_coeff_zero] using h

lemma eval0_eq_zero_iff {q : ℕ} {u : RatFuncField (Option (Fin q)) ℂ}
    (hu : u ≠ 0) (hge : 0 ≤ ordT u) :
    eval0 u = 0 ↔ 0 < ordT u := by
  obtain ⟨f, g, hg, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Option (Fin q)) ℂ) u
  have hg_ne : g ≠ 0 := nonZeroDivisors.ne_zero hg
  have hf_ne : f ≠ 0 := fun h0 => by rw [h0, map_zero, zero_div] at hu; exact hu rfl
  have hord := ordT_div hf_ne hg_ne
  rw [hord] at hge ⊢
  rw [eval0_div hg_ne (Or.inr (by omega))]
  have hpf : toPolyT f ≠ 0 := fun h0 => hf_ne (toPolyT_injective (by rw [h0, map_zero]))
  have hpg : toPolyT g ≠ 0 := fun h0 => hg_ne (toPolyT_injective (by rw [h0, map_zero]))
  have hd_g : (divXPow (toPolyT g) (ordPoly (toPolyT g))).coeff 0 ≠ 0 := by
    intro hc0
    have hfac := X_pow_mul_divXPow ((pow_X_dvd_iff_le_ordPoly hpg _).mpr le_rfl)
    obtain ⟨r, hr⟩ := Polynomial.X_dvd_iff.mpr hc0
    have hle1 : ordPoly (toPolyT g) + 1 ≤ ordPoly (toPolyT g) :=
      (pow_X_dvd_iff_le_ordPoly hpg _).mp ⟨r, by rw [pow_succ, mul_assoc, ← hr, hfac]⟩
    omega
  rw [div_eq_zero_iff, or_iff_left hd_g]
  constructor
  · intro hc0
    have hfac := X_pow_mul_divXPow ((pow_X_dvd_iff_le_ordPoly hpf (ordPoly (toPolyT g))).mpr (by omega))
    obtain ⟨r, hr⟩ := Polynomial.X_dvd_iff.mpr hc0
    have hle1 : ordPoly (toPolyT g) + 1 ≤ ordPoly (toPolyT f) :=
      (pow_X_dvd_iff_le_ordPoly hpf _).mp ⟨r, by rw [pow_succ, mul_assoc, ← hr, hfac]⟩
    omega
  · intro hlt
    have hdvd : Polynomial.X ^ (ordPoly (toPolyT g) + 1) ∣ toPolyT f :=
      (pow_X_dvd_iff_le_ordPoly hpf _).mpr (by omega)
    obtain ⟨r, hr⟩ := hdvd
    rw [divXPow_coeff, zero_add, hr, Polynomial.coeff_X_pow_mul', if_neg (by omega)]

lemma eval0_add {q : ℕ} {u v : RatFuncField (Option (Fin q)) ℂ}
    (hu : u = 0 ∨ 0 ≤ ordT u) (hv : v = 0 ∨ 0 ≤ ordT v) :
    eval0 (u + v) = eval0 u + eval0 v := by
  by_cases hu0 : u = 0
  · subst hu0; simp [eval0]
  by_cases hv0 : v = 0
  · subst hv0; simp [eval0]
  have hu_ge : 0 ≤ ordT u := hu.resolve_left hu0
  have hv_ge : 0 ≤ ordT v := hv.resolve_left hv0
  obtain ⟨f1, g1, hg1, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Option (Fin q)) ℂ) u
  obtain ⟨f2, g2, hg2, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Option (Fin q)) ℂ) v
  let ι := algebraMap (MvPolynomial (Option (Fin q)) ℂ) (RatFuncField (Option (Fin q)) ℂ)
  have hg1_ne : g1 ≠ 0 := nonZeroDivisors.ne_zero hg1
  have hg2_ne : g2 ≠ 0 := nonZeroDivisors.ne_zero hg2
  have hf1_ne : f1 ≠ 0 := fun h0 => by rw [h0, map_zero, zero_div] at hu0; exact hu0 rfl
  have hf2_ne : f2 ≠ 0 := fun h0 => by rw [h0, map_zero, zero_div] at hv0; exact hv0 rfl
  have hιg1 : ι g1 ≠ 0 := fun h0 => hg1_ne (IsFractionRing.injective (MvPolynomial (Option (Fin q)) ℂ)
    (RatFuncField (Option (Fin q)) ℂ) (by rw [map_zero]; exact h0))
  have hιg2 : ι g2 ≠ 0 := fun h0 => hg2_ne (IsFractionRing.injective (MvPolynomial (Option (Fin q)) ℂ)
    (RatFuncField (Option (Fin q)) ℂ) (by rw [map_zero]; exact h0))
  have hle1 : ordPoly (toPolyT g1) ≤ ordPoly (toPolyT f1) := by rw [ordT_div hf1_ne hg1_ne] at hu_ge; omega
  have hle2 : ordPoly (toPolyT g2) ≤ ordPoly (toPolyT f2) := by rw [ordT_div hf2_ne hg2_ne] at hv_ge; omega
  have hadd : ι f1 / ι g1 + ι f2 / ι g2 = ι (f1 * g2 + f2 * g1) / ι (g1 * g2) := by
    rw [div_add_div _ _ hιg1 hιg2, map_add, map_mul, map_mul, map_mul]; ring
  have hpf1 : toPolyT f1 ≠ 0 := fun h => hf1_ne (toPolyT_injective (by rw [h, map_zero]))
  have hpf2 : toPolyT f2 ≠ 0 := fun h => hf2_ne (toPolyT_injective (by rw [h, map_zero]))
  have hpg1 : toPolyT g1 ≠ 0 := fun h => hg1_ne (toPolyT_injective (by rw [h, map_zero]))
  have hpg2 : toPolyT g2 ≠ 0 := fun h => hg2_ne (toPolyT_injective (by rw [h, map_zero]))
  have hle_sum : f1 * g2 + f2 * g1 = 0 ∨ ordPoly (toPolyT (g1 * g2)) ≤ ordPoly (toPolyT (f1 * g2 + f2 * g1)) := by
    by_cases h0 : f1 * g2 + f2 * g1 = 0
    · exact Or.inl h0
    · right
      rw [map_add, map_mul, map_mul, map_mul, ordPoly_mul hpg1 hpg2]
      have hmin := ordPoly_add_ge_min (mul_ne_zero hpf1 hpg2) (mul_ne_zero hpf2 hpg1)
        (by rw [← map_mul, ← map_mul, ← map_add]; exact fun h => h0 (toPolyT_injective (by rw [h, map_zero])))
      rw [ordPoly_mul hpf1 hpg2, ordPoly_mul hpf2 hpg1] at hmin
      omega
  rw [hadd, eval0_div (mul_ne_zero hg1_ne hg2_ne) hle_sum,
    eval0_div hg1_ne (Or.inr hle1), eval0_div hg2_ne (Or.inr hle2)]
  have hfac1 := X_pow_mul_divXPow ((pow_X_dvd_iff_le_ordPoly hpf1 _).mpr hle1)
  have hfac2 := X_pow_mul_divXPow ((pow_X_dvd_iff_le_ordPoly hpf2 _).mpr hle2)
  have hfacg1 := X_pow_mul_divXPow ((pow_X_dvd_iff_le_ordPoly hpg1 _).mpr le_rfl)
  have hfacg2 := X_pow_mul_divXPow ((pow_X_dvd_iff_le_ordPoly hpg2 _).mpr le_rfl)
  have hnum_div : divXPow (toPolyT (f1 * g2 + f2 * g1)) (ordPoly (toPolyT (g1 * g2))) =
      divXPow (toPolyT f1) (ordPoly (toPolyT g1)) * divXPow (toPolyT g2) (ordPoly (toPolyT g2)) +
      divXPow (toPolyT f2) (ordPoly (toPolyT g2)) * divXPow (toPolyT g1) (ordPoly (toPolyT g1)) := by
    apply mul_left_cancel₀ (pow_ne_zero (ordPoly (toPolyT (g1 * g2))) Polynomial.X_ne_zero)
    rw [map_mul, ordPoly_mul hpg1 hpg2]
    have hmul_eq : Polynomial.X ^ (ordPoly (toPolyT g1) + ordPoly (toPolyT g2)) *
        (divXPow (toPolyT f1) (ordPoly (toPolyT g1)) * divXPow (toPolyT g2) (ordPoly (toPolyT g2)) +
         divXPow (toPolyT f2) (ordPoly (toPolyT g2)) * divXPow (toPolyT g1) (ordPoly (toPolyT g1))) =
        toPolyT (f1 * g2 + f2 * g1) := by
      rw [map_add, map_mul, map_mul, mul_add]
      congr 1
      · rw [pow_add, mul_mul_mul_comm, hfac1, hfacg2]
      · rw [add_comm, pow_add, mul_mul_mul_comm, hfac2, hfacg1]
    rw [hmul_eq, X_pow_mul_divXPow ⟨_, hmul_eq.symm⟩]
  have hden_div : divXPow (toPolyT (g1 * g2)) (ordPoly (toPolyT (g1 * g2))) =
      divXPow (toPolyT g1) (ordPoly (toPolyT g1)) * divXPow (toPolyT g2) (ordPoly (toPolyT g2)) := by
    apply mul_left_cancel₀ (pow_ne_zero (ordPoly (toPolyT (g1 * g2))) Polynomial.X_ne_zero)
    rw [X_pow_mul_divXPow ((pow_X_dvd_iff_le_ordPoly (by rw [map_mul]; exact mul_ne_zero hpg1 hpg2) _).mpr le_rfl),
      map_mul, ordPoly_mul hpg1 hpg2, pow_add, mul_mul_mul_comm, hfacg1, hfacg2]
  have hdg1 : (divXPow (toPolyT g1) (ordPoly (toPolyT g1))).coeff 0 ≠ 0 := by
    intro hc0; obtain ⟨r, hr⟩ := Polynomial.X_dvd_iff.mpr hc0
    have : ordPoly (toPolyT g1) + 1 ≤ ordPoly (toPolyT g1) :=
      (pow_X_dvd_iff_le_ordPoly hpg1 _).mp ⟨r, by rw [pow_succ, mul_assoc, ← hr, hfacg1]⟩
    omega
  have hdg2 : (divXPow (toPolyT g2) (ordPoly (toPolyT g2))).coeff 0 ≠ 0 := by
    intro hc0; obtain ⟨r, hr⟩ := Polynomial.X_dvd_iff.mpr hc0
    have : ordPoly (toPolyT g2) + 1 ≤ ordPoly (toPolyT g2) :=
      (pow_X_dvd_iff_le_ordPoly hpg2 _).mp ⟨r, by rw [pow_succ, mul_assoc, ← hr, hfacg2]⟩
    omega
  rw [hnum_div, hden_div, Polynomial.coeff_add, Polynomial.mul_coeff_zero,
    Polynomial.mul_coeff_zero, Polynomial.mul_coeff_zero, div_add_div _ _ hdg1 hdg2]
  ring

lemma eval0_mul {q : ℕ} {u v : RatFuncField (Option (Fin q)) ℂ}
    (hu : u = 0 ∨ 0 ≤ ordT u) (hv : v = 0 ∨ 0 ≤ ordT v) :
    eval0 (u * v) = eval0 u * eval0 v := by
  by_cases hu0 : u = 0
  · subst hu0; simp [eval0]
  by_cases hv0 : v = 0
  · subst hv0; simp [eval0]
  have hu_ge : 0 ≤ ordT u := hu.resolve_left hu0
  have hv_ge : 0 ≤ ordT v := hv.resolve_left hv0
  obtain ⟨f1, g1, hg1, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Option (Fin q)) ℂ) u
  obtain ⟨f2, g2, hg2, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Option (Fin q)) ℂ) v
  have hg1_ne : g1 ≠ 0 := nonZeroDivisors.ne_zero hg1
  have hg2_ne : g2 ≠ 0 := nonZeroDivisors.ne_zero hg2
  have hf1_ne : f1 ≠ 0 := fun h0 => by rw [h0, map_zero, zero_div] at hu0; exact hu0 rfl
  have hf2_ne : f2 ≠ 0 := fun h0 => by rw [h0, map_zero, zero_div] at hv0; exact hv0 rfl
  have hle1 : ordPoly (toPolyT g1) ≤ ordPoly (toPolyT f1) := by rw [ordT_div hf1_ne hg1_ne] at hu_ge; omega
  have hle2 : ordPoly (toPolyT g2) ≤ ordPoly (toPolyT f2) := by rw [ordT_div hf2_ne hg2_ne] at hv_ge; omega
  have hpf1 : toPolyT f1 ≠ 0 := fun h => hf1_ne (toPolyT_injective (by rw [h, map_zero]))
  have hpf2 : toPolyT f2 ≠ 0 := fun h => hf2_ne (toPolyT_injective (by rw [h, map_zero]))
  have hpg1 : toPolyT g1 ≠ 0 := fun h => hg1_ne (toPolyT_injective (by rw [h, map_zero]))
  have hpg2 : toPolyT g2 ≠ 0 := fun h => hg2_ne (toPolyT_injective (by rw [h, map_zero]))
  have hle_mul : ordPoly (toPolyT (g1 * g2)) ≤ ordPoly (toPolyT (f1 * f2)) := by
    rw [map_mul, map_mul, ordPoly_mul hpg1 hpg2, ordPoly_mul hpf1 hpf2]; omega
  rw [div_mul_div_comm, ← map_mul, ← map_mul,
    eval0_div (mul_ne_zero hg1_ne hg2_ne) (Or.inr hle_mul),
    eval0_div hg1_ne (Or.inr hle1), eval0_div hg2_ne (Or.inr hle2)]
  have hfac1 := X_pow_mul_divXPow ((pow_X_dvd_iff_le_ordPoly hpf1 _).mpr hle1)
  have hfac2 := X_pow_mul_divXPow ((pow_X_dvd_iff_le_ordPoly hpf2 _).mpr hle2)
  have hfacg1 := X_pow_mul_divXPow ((pow_X_dvd_iff_le_ordPoly hpg1 _).mpr le_rfl)
  have hfacg2 := X_pow_mul_divXPow ((pow_X_dvd_iff_le_ordPoly hpg2 _).mpr le_rfl)
  have hnum_div : divXPow (toPolyT (f1 * f2)) (ordPoly (toPolyT (g1 * g2))) =
      divXPow (toPolyT f1) (ordPoly (toPolyT g1)) * divXPow (toPolyT f2) (ordPoly (toPolyT g2)) := by
    apply mul_left_cancel₀ (pow_ne_zero (ordPoly (toPolyT (g1 * g2))) Polynomial.X_ne_zero)
    rw [X_pow_mul_divXPow ((pow_X_dvd_iff_le_ordPoly (by rw [map_mul]; exact mul_ne_zero hpf1 hpf2) _).mpr hle_mul),
      map_mul, map_mul, ordPoly_mul hpg1 hpg2, pow_add, mul_mul_mul_comm, hfac1, hfac2]
  have hden_div : divXPow (toPolyT (g1 * g2)) (ordPoly (toPolyT (g1 * g2))) =
      divXPow (toPolyT g1) (ordPoly (toPolyT g1)) * divXPow (toPolyT g2) (ordPoly (toPolyT g2)) := by
    apply mul_left_cancel₀ (pow_ne_zero (ordPoly (toPolyT (g1 * g2))) Polynomial.X_ne_zero)
    rw [X_pow_mul_divXPow ((pow_X_dvd_iff_le_ordPoly (by rw [map_mul]; exact mul_ne_zero hpg1 hpg2) _).mpr le_rfl),
      map_mul, ordPoly_mul hpg1 hpg2, pow_add, mul_mul_mul_comm, hfacg1, hfacg2]
  rw [hnum_div, hden_div, Polynomial.mul_coeff_zero, Polynomial.mul_coeff_zero, div_mul_div_comm]

lemma eval0_sum {q : ℕ} {ι : Type*} (s : Finset ι) (f : ι → RatFuncField (Option (Fin q)) ℂ)
    (hge : ∀ i ∈ s, f i = 0 ∨ 0 ≤ ordT (f i)) :
    eval0 (∑ i ∈ s, f i) = ∑ i ∈ s, eval0 (f i) := by
  classical
  have hsum_nonneg : ∀ t : Finset ι, (∀ i ∈ t, f i = 0 ∨ 0 ≤ ordT (f i)) →
      (∑ i ∈ t, f i) = 0 ∨ 0 ≤ ordT (∑ i ∈ t, f i) := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; left; simp
    | insert b t hb iht =>
      intro hgt
      rw [Finset.sum_insert hb]
      have hb_ge := hgt b (Finset.mem_insert_self b t)
      have ht_ge := iht (fun i hi => hgt i (Finset.mem_insert_of_mem hi))
      by_cases h1 : f b = 0
      · rw [h1, zero_add]; exact ht_ge
      by_cases h2 : ∑ i ∈ t, f i = 0
      · rw [h2, add_zero]; exact hb_ge
      by_cases h3 : f b + ∑ i ∈ t, f i = 0
      · exact Or.inl h3
      right
      exact le_trans (le_min (hb_ge.resolve_left h1) (ht_ge.resolve_left h2))
        (ordT_add_ge_min h1 h2 h3)
  induction s using Finset.induction_on with
  | empty => simp [eval0]
  | insert a s ha ih =>
    have hge_s : ∀ i ∈ s, f i = 0 ∨ 0 ≤ ordT (f i) := fun i hi => hge i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      eval0_add (hge a (Finset.mem_insert_self a s)) (hsum_nonneg s hge_s), ih hge_s]

/-- Partial derivative derivation `pderivKxt v` on `RatFuncField (Option (Fin q)) ℂ` extending
`MvPolynomial.pderiv v` by the quotient rule. -/
noncomputable def pderivKxt {q : ℕ} (v : Option (Fin q)) (u : RatFuncField (Option (Fin q)) ℂ) :
    RatFuncField (Option (Fin q)) ℂ :=
  let ι := algebraMap (MvPolynomial (Option (Fin q)) ℂ) (RatFuncField (Option (Fin q)) ℂ)
  let h := IsFractionRing.div_surjective (A := MvPolynomial (Option (Fin q)) ℂ) u
  let f := h.choose
  let g := h.choose_spec.choose
  (ι (MvPolynomial.pderiv v f) * ι g - ι f * ι (MvPolynomial.pderiv v g)) / (ι g) ^ 2

lemma pderivKxt_div {q : ℕ} (v : Option (Fin q)) {f g : MvPolynomial (Option (Fin q)) ℂ} (hg : g ≠ 0) :
    let ι := algebraMap (MvPolynomial (Option (Fin q)) ℂ) (RatFuncField (Option (Fin q)) ℂ)
    pderivKxt v (ι f / ι g) =
      (ι (MvPolynomial.pderiv v f) * ι g - ι f * ι (MvPolynomial.pderiv v g)) / (ι g) ^ 2 := by
  intro ι
  unfold pderivKxt
  let h := IsFractionRing.div_surjective (A := MvPolynomial (Option (Fin q)) ℂ) (ι f / ι g)
  let f' := h.choose
  let g' := h.choose_spec.choose
  have hg'_ne : g' ≠ 0 := nonZeroDivisors.ne_zero h.choose_spec.choose_spec.1
  have hιg : ι g ≠ 0 := fun h0 => hg (IsFractionRing.injective _ _ (by rw [h0, map_zero]))
  have hιg' : ι g' ≠ 0 := fun h0 => hg'_ne (IsFractionRing.injective _ _ (by rw [h0, map_zero]))
  have hcross : f' * g = f * g' := by
    apply IsFractionRing.injective (MvPolynomial (Option (Fin q)) ℂ) (RatFuncField (Option (Fin q)) ℂ)
    rw [map_mul, map_mul]
    exact (div_eq_div_iff hιg' hιg).mp h.choose_spec.choose_spec.2
  have hdp := congrArg (MvPolynomial.pderiv v) hcross
  simp only [MvPolynomial.pderiv_mul] at hdp
  have hdp_ι := congrArg ι hdp
  simp only [map_add, map_mul] at hdp_ι
  have hcross_ι : ι f' * ι g = ι f * ι g' := by rw [← map_mul, ← map_mul, hcross]
  rw [div_eq_div_iff (pow_ne_zero 2 hιg') (pow_ne_zero 2 hιg)]
  linear_combination (ι g * ι g') * hdp_ι - (ι g * ι (MvPolynomial.pderiv v g') + ι g' * ι (MvPolynomial.pderiv v g)) * hcross_ι

lemma pderivKxt_algebraMap {q : ℕ} (v : Option (Fin q)) (f : MvPolynomial (Option (Fin q)) ℂ) :
    pderivKxt v (algebraMap (MvPolynomial (Option (Fin q)) ℂ) (RatFuncField (Option (Fin q)) ℂ) f) =
      algebraMap (MvPolynomial (Option (Fin q)) ℂ) (RatFuncField (Option (Fin q)) ℂ) (MvPolynomial.pderiv v f) := by
  have h := pderivKxt_div v (f := f) (g := 1) one_ne_zero
  simpa [map_one, div_one, MvPolynomial.pderiv_one] using h

lemma pderivKxt_add {q : ℕ} (v : Option (Fin q)) (u w : RatFuncField (Option (Fin q)) ℂ) :
    pderivKxt v (u + w) = pderivKxt v u + pderivKxt v w := by
  obtain ⟨f1, g1, hg1, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Option (Fin q)) ℂ) u
  obtain ⟨f2, g2, hg2, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Option (Fin q)) ℂ) w
  let ι := algebraMap (MvPolynomial (Option (Fin q)) ℂ) (RatFuncField (Option (Fin q)) ℂ)
  have hg1_ne : g1 ≠ 0 := nonZeroDivisors.ne_zero hg1
  have hg2_ne : g2 ≠ 0 := nonZeroDivisors.ne_zero hg2
  have hιg1 : ι g1 ≠ 0 := fun h0 => hg1_ne (IsFractionRing.injective (MvPolynomial (Option (Fin q)) ℂ)
    (RatFuncField (Option (Fin q)) ℂ) (by rw [map_zero]; exact h0))
  have hιg2 : ι g2 ≠ 0 := fun h0 => hg2_ne (IsFractionRing.injective (MvPolynomial (Option (Fin q)) ℂ)
    (RatFuncField (Option (Fin q)) ℂ) (by rw [map_zero]; exact h0))
  rw [div_add_div _ _ hιg1 hιg2, mul_comm (ι g1) (ι f2), ← map_mul, ← map_mul, ← map_add, ← map_mul,
    pderivKxt_div v (mul_ne_zero hg1_ne hg2_ne), pderivKxt_div v hg1_ne, pderivKxt_div v hg2_ne]
  simp only [map_add, MvPolynomial.pderiv_mul, map_mul]
  dsimp only [ι] at hιg1 hιg2
  field_simp [hιg1, hιg2]
  ring

lemma pderivKxt_mul {q : ℕ} (v : Option (Fin q)) (u w : RatFuncField (Option (Fin q)) ℂ) :
    pderivKxt v (u * w) = pderivKxt v u * w + u * pderivKxt v w := by
  obtain ⟨f1, g1, hg1, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Option (Fin q)) ℂ) u
  obtain ⟨f2, g2, hg2, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Option (Fin q)) ℂ) w
  let ι := algebraMap (MvPolynomial (Option (Fin q)) ℂ) (RatFuncField (Option (Fin q)) ℂ)
  have hg1_ne : g1 ≠ 0 := nonZeroDivisors.ne_zero hg1
  have hg2_ne : g2 ≠ 0 := nonZeroDivisors.ne_zero hg2
  have hιg1 : ι g1 ≠ 0 := fun h0 => hg1_ne (IsFractionRing.injective (MvPolynomial (Option (Fin q)) ℂ)
    (RatFuncField (Option (Fin q)) ℂ) (by rw [map_zero]; exact h0))
  have hιg2 : ι g2 ≠ 0 := fun h0 => hg2_ne (IsFractionRing.injective (MvPolynomial (Option (Fin q)) ℂ)
    (RatFuncField (Option (Fin q)) ℂ) (by rw [map_zero]; exact h0))
  rw [div_mul_div_comm, ← map_mul, ← map_mul,
    pderivKxt_div v (mul_ne_zero hg1_ne hg2_ne), pderivKxt_div v hg1_ne, pderivKxt_div v hg2_ne]
  simp only [MvPolynomial.pderiv_mul, map_add, map_mul]
  field_simp [hιg1, hιg2]
  ring

lemma pderivKxt_div_rule {q : ℕ} (v : Option (Fin q))
    (u w : RatFuncField (Option (Fin q)) ℂ) (hw : w ≠ 0) :
    pderivKxt v (u / w) = (pderivKxt v u * w - u * pderivKxt v w) / w ^ 2 := by
  have h1 := pderivKxt_mul v (u / w) w
  rw [div_mul_cancel₀ u hw] at h1
  have h2 : pderivKxt v u * w = pderivKxt v (u / w) * w ^ 2 + u * pderivKxt v w := by
    rw [h1, add_mul, mul_assoc, ← sq, div_mul_eq_mul_div, div_mul_cancel₀ _ hw]
  rw [eq_div_iff (pow_ne_zero 2 hw)]
  linear_combination -h2

lemma pderivKxt_C {q : ℕ} (v : Option (Fin q)) (c : ℂ) :
    pderivKxt v (algebraMap ℂ (RatFuncField (Option (Fin q)) ℂ) c) = 0 := by
  have h : algebraMap ℂ (RatFuncField (Option (Fin q)) ℂ) c =
      algebraMap (MvPolynomial (Option (Fin q)) ℂ) (RatFuncField (Option (Fin q)) ℂ) (MvPolynomial.C c) := rfl
  rw [h, pderivKxt_algebraMap, MvPolynomial.pderiv_C, map_zero]

lemma pderivKxt_pow {q : ℕ} (v : Option (Fin q)) (u : RatFuncField (Option (Fin q)) ℂ) (n : ℕ) :
    pderivKxt v (u ^ n) = (n : RatFuncField (Option (Fin q)) ℂ) * u ^ (n - 1) * pderivKxt v u := by
  induction n with
  | zero =>
    have h1 : (1 : RatFuncField (Option (Fin q)) ℂ) = algebraMap ℂ _ 1 := by simp
    rw [pow_zero, h1, pderivKxt_C]; simp
  | succ n ih =>
    rw [pow_succ, pderivKxt_mul, ih]
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel, pow_succ, Nat.cast_succ]
      ring

lemma pderivKxt_sum {q : ℕ} {ι : Type*} (v : Option (Fin q)) (s : Finset ι)
    (f : ι → RatFuncField (Option (Fin q)) ℂ) :
    pderivKxt v (∑ i ∈ s, f i) = ∑ i ∈ s, pderivKxt v (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : (0 : RatFuncField (Option (Fin q)) ℂ) = algebraMap ℂ _ 0 := (map_zero _).symm
    simp only [Finset.sum_empty]
    conv_lhs => rw [h0]
    exact pderivKxt_C v 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, pderivKxt_add, ih]

/-- Clean direct proof that `∂_{x_j}` acts coefficientwise on `optionEquivLeft`, hence preserves
divisibility by `X^k` in `toPolyT`! -/
lemma toPolyT_pderiv_some_coeff {q : ℕ} (j : Fin q) (p : MvPolynomial (Option (Fin q)) ℂ) (n : ℕ) :
    (toPolyT (MvPolynomial.pderiv (some j) p)).coeff n =
      algebraMap (MvPolynomial (Fin q) ℂ) (RatFuncField (Fin q) ℂ)
        (MvPolynomial.pderiv j ((MvPolynomial.optionEquivLeft ℂ (Fin q) p).coeff n)) := by
  induction p using MvPolynomial.induction_on generalizing n with
  | C a =>
    simp only [MvPolynomial.pderiv_C, map_zero, Polynomial.coeff_zero,
      MvPolynomial.optionEquivLeft_C, Polynomial.coeff_C]
    split_ifs <;> simp
  | add p1 p2 h1 h2 =>
    simp [map_add, Polynomial.coeff_add, h1, h2]
  | mul_X p1 v h1 =>
    cases v with
    | none =>
      have hne : (none : Option (Fin q)) ≠ some j := by simp
      simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_eq_of_ne hne,
        mul_zero, add_zero, map_mul, toPolyT_X_none, MvPolynomial.optionEquivLeft_X_none]
      cases n with
      | zero => simp [Polynomial.coeff_mul_X]
      | succ m => simp [Polynomial.coeff_mul_X, h1 m]
    | some j' =>
      simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, map_add, map_mul,
        toPolyT_X_some, Polynomial.coeff_add, Polynomial.coeff_mul_C,
        MvPolynomial.optionEquivLeft_X_some]
      rw [h1 n]
      by_cases hjj : j = j'
      · subst hjj
        simp [Pi.single_eq_same, toPolyT]
      · have hne : (some j' : Option (Fin q)) ≠ some j := fun h => hjj (Option.some.inj h).symm
        simp [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne (Ne.symm hjj)]

lemma toPolyT_pderiv_none {q : ℕ} (p : MvPolynomial (Option (Fin q)) ℂ) :
    toPolyT (MvPolynomial.pderiv (none : Option (Fin q)) p) = (toPolyT p).derivative := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp [toPolyT, MvPolynomial.pderiv_C]
  | add p1 p2 h1 h2 =>
    simp [map_add, h1, h2]
  | mul_X p1 v h1 =>
    cases v with
    | none =>
      simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_eq_same,
        map_add, map_mul, map_one, toPolyT_X_none, Polynomial.derivative_mul,
        Polynomial.derivative_X, mul_one, h1]
    | some j =>
      have hne : (some j : Option (Fin q)) ≠ none := by simp
      simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_eq_of_ne hne,
        mul_zero, add_zero, map_mul, toPolyT_X_some, Polynomial.derivative_mul,
        Polynomial.derivative_C, zero_mul, h1]

lemma ordT_pderiv_some_ge_clean {q : ℕ} (j : Fin q) {u : RatFuncField (Option (Fin q)) ℂ}
    (hu : u ≠ 0) (hdu : pderivKxt (some j) u ≠ 0) :
    ordT u ≤ ordT (pderivKxt (some j) u) := by
  obtain ⟨f, g, hg, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Option (Fin q)) ℂ) u
  have hg_ne : g ≠ 0 := nonZeroDivisors.ne_zero hg
  have hf_ne : f ≠ 0 := fun h0 => hu (by simp [h0])
  have hdvd_pderiv : ∀ (p : MvPolynomial (Option (Fin q)) ℂ) (k : ℕ),
      Polynomial.X ^ k ∣ toPolyT p → Polynomial.X ^ k ∣ toPolyT (MvPolynomial.pderiv (some j) p) := by
    intro p k hk
    rw [Polynomial.X_pow_dvd_iff] at hk ⊢
    intro d hd
    rw [toPolyT_pderiv_some_coeff]
    have hcoeff0 : (MvPolynomial.optionEquivLeft ℂ (Fin q) p).coeff d = 0 := by
      apply IsFractionRing.injective (MvPolynomial (Fin q) ℂ) (RatFuncField (Fin q) ℂ)
      rw [map_zero]
      have h1 := hk d hd
      simpa [toPolyT, Polynomial.coeff_map] using h1
    rw [hcoeff0, map_zero, map_zero]
  rw [pderivKxt_div (some j) hg_ne, ← map_mul, ← map_mul, ← map_sub, ← map_pow] at hdu ⊢
  have hnum_ne : MvPolynomial.pderiv (some j) f * g - f * MvPolynomial.pderiv (some j) g ≠ 0 := by
    intro h0; rw [h0, map_zero, zero_div] at hdu; exact hdu rfl
  rw [ordT_div hnum_ne (pow_ne_zero 2 hg_ne), ordT_div hf_ne hg_ne]
  have hpf : toPolyT f ≠ 0 := fun h => hf_ne (toPolyT_injective (by rw [h, map_zero]))
  have hpg : toPolyT g ≠ 0 := fun h => hg_ne (toPolyT_injective (by rw [h, map_zero]))
  have hnum_p : toPolyT (MvPolynomial.pderiv (some j) f * g - f * MvPolynomial.pderiv (some j) g) ≠ 0 :=
    fun h => hnum_ne (toPolyT_injective (by rw [h, map_zero]))
  have hd1 : Polynomial.X ^ (ordPoly (toPolyT f) + ordPoly (toPolyT g)) ∣
      toPolyT (MvPolynomial.pderiv (some j) f * g) := by
    rw [map_mul, pow_add]
    exact mul_dvd_mul (hdvd_pderiv f _ ((pow_X_dvd_iff_le_ordPoly hpf _).mpr le_rfl))
      ((pow_X_dvd_iff_le_ordPoly hpg _).mpr le_rfl)
  have hd2 : Polynomial.X ^ (ordPoly (toPolyT f) + ordPoly (toPolyT g)) ∣
      toPolyT (f * MvPolynomial.pderiv (some j) g) := by
    rw [map_mul, pow_add]
    exact mul_dvd_mul ((pow_X_dvd_iff_le_ordPoly hpf _).mpr le_rfl)
      (hdvd_pderiv g _ ((pow_X_dvd_iff_le_ordPoly hpg _).mpr le_rfl))
  have hle : ordPoly (toPolyT f) + ordPoly (toPolyT g) ≤
      ordPoly (toPolyT (MvPolynomial.pderiv (some j) f * g - f * MvPolynomial.pderiv (some j) g)) :=
    (pow_X_dvd_iff_le_ordPoly hnum_p _).mp (by rw [map_sub]; exact dvd_sub hd1 hd2)
  have hpg2 : ordPoly (toPolyT (g ^ 2)) = 2 * ordPoly (toPolyT g) := by
    rw [sq, map_mul, ordPoly_mul hpg hpg]; ring
  rw [hpg2]
  omega

/-- For any `u` with `d = ordT u ≥ 1`, `∂_t u ≠ 0` and `ordT (∂_t u) = d - 1`. -/
lemma ordT_pderiv_none_of_pos {q : ℕ} {u : RatFuncField (Option (Fin q)) ℂ}
    (hu : u ≠ 0) (hpos : 0 < ordT u) :
    pderivKxt none u ≠ 0 ∧ ordT (pderivKxt none u) = ordT u - 1 := by
  obtain ⟨f, g, hg, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Option (Fin q)) ℂ) u
  have hg_ne : g ≠ 0 := nonZeroDivisors.ne_zero hg
  have hf_ne : f ≠ 0 := fun h0 => hu (by simp [h0])
  have hpf : toPolyT f ≠ 0 := fun h => hf_ne (toPolyT_injective (by rw [h, map_zero]))
  have hpg : toPolyT g ≠ 0 := fun h => hg_ne (toPolyT_injective (by rw [h, map_zero]))
  have hord := ordT_div hf_ne hg_ne
  rw [hord] at hpos ⊢
  let kf := ordPoly (toPolyT f)
  let kg := ordPoly (toPolyT g)
  have hlt_k : kg < kf := by omega
  let rf := divXPow (toPolyT f) kf
  let rg := divXPow (toPolyT g) kg
  have hfac_f : Polynomial.X ^ kf * rf = toPolyT f :=
    X_pow_mul_divXPow ((pow_X_dvd_iff_le_ordPoly hpf _).mpr le_rfl)
  have hfac_g : Polynomial.X ^ kg * rg = toPolyT g :=
    X_pow_mul_divXPow ((pow_X_dvd_iff_le_ordPoly hpg _).mpr le_rfl)
  have hrf_c0 : rf.coeff 0 ≠ 0 := by
    intro hc0; obtain ⟨r, hr⟩ := Polynomial.X_dvd_iff.mpr hc0
    have : kf + 1 ≤ kf := (pow_X_dvd_iff_le_ordPoly hpf _).mp ⟨r, by rw [pow_succ, mul_assoc, ← hr, hfac_f]⟩
    omega
  have hrg_c0 : rg.coeff 0 ≠ 0 := by
    intro hc0; obtain ⟨r, hr⟩ := Polynomial.X_dvd_iff.mpr hc0
    have : kg + 1 ≤ kg := (pow_X_dvd_iff_le_ordPoly hpg _).mp ⟨r, by rw [pow_succ, mul_assoc, ← hr, hfac_g]⟩
    omega
  let num := MvPolynomial.pderiv (none : Option (Fin q)) f * g - f * MvPolynomial.pderiv none g
  have htoPoly_num : toPolyT num = (toPolyT f).derivative * toPolyT g - toPolyT f * (toPolyT g).derivative := by
    simp [num, map_sub, map_mul, toPolyT_pderiv_none]
  have hnum_fac : toPolyT num =
      Polynomial.X ^ (kf + kg - 1) *
        (Polynomial.C (((kf : ℕ) : RatFuncField (Fin q) ℂ) - ((kg : ℕ) : RatFuncField (Fin q) ℂ)) * rf * rg +
          Polynomial.X * (rf.derivative * rg - rf * rg.derivative)) := by
    rw [htoPoly_num, ← hfac_f, ← hfac_g, Polynomial.derivative_mul, Polynomial.derivative_mul,
      Polynomial.derivative_X_pow, Polynomial.derivative_X_pow]
    obtain ⟨kf', hkf'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : kf ≠ 0)
    rw [hkf']
    by_cases hkg0 : kg = 0
    · rw [hkg0]
      simp only [Nat.add_zero, Nat.add_sub_cancel, Nat.succ_sub_one, pow_zero, one_mul,
        Nat.cast_zero, sub_zero, Polynomial.derivative_one, mul_zero, zero_add, Nat.cast_succ,
        Polynomial.C_add, Polynomial.C_1, Polynomial.C_0]
      rw [pow_succ]; ring
    · obtain ⟨kg', hkg'⟩ := Nat.exists_eq_succ_of_ne_zero hkg0
      rw [hkg']
      have h2 : kf' + 1 + (kg' + 1) - 1 = kf' + kg' + 1 := by omega
      rw [h2]
      simp only [Nat.add_sub_cancel, Polynomial.C_sub]
      have he1 : (Polynomial.X : Polynomial (RatFuncField (Fin q) ℂ)) ^ (kf' + kg' + 1) =
          Polynomial.X ^ kf' * Polynomial.X ^ (kg' + 1) := by
        have : kf' + kg' + 1 = kf' + (kg' + 1) := by omega
        rw [this, pow_add]
      have he2 : (Polynomial.X : Polynomial (RatFuncField (Fin q) ℂ)) ^ (kf' + kg' + 1) =
          Polynomial.X ^ (kf' + 1) * Polynomial.X ^ kg' := by
        have : kf' + kg' + 1 = (kf' + 1) + kg' := by omega
        rw [this, pow_add]
      have he3 : (Polynomial.X : Polynomial (RatFuncField (Fin q) ℂ)) ^ (kf' + kg' + 1) * Polynomial.X =
          Polynomial.X ^ (kf' + 1) * Polynomial.X ^ (kg' + 1) := by
        rw [← pow_succ]
        have : kf' + kg' + 1 + 1 = (kf' + 1) + (kg' + 1) := by omega
        rw [this, pow_add]
      calc ((Polynomial.C ((kf' + 1 : ℕ) : RatFuncField (Fin q) ℂ) * Polynomial.X ^ kf' * rf +
              Polynomial.X ^ (kf' + 1) * rf.derivative) * (Polynomial.X ^ (kg' + 1) * rg) -
            (Polynomial.X ^ (kf' + 1) * rf) *
              (Polynomial.C ((kg' + 1 : ℕ) : RatFuncField (Fin q) ℂ) * Polynomial.X ^ kg' * rg +
               Polynomial.X ^ (kg' + 1) * rg.derivative))
          = (Polynomial.X ^ kf' * Polynomial.X ^ (kg' + 1)) * (Polynomial.C ((kf' + 1 : ℕ) : RatFuncField (Fin q) ℂ) * rf * rg) -
            (Polynomial.X ^ (kf' + 1) * Polynomial.X ^ kg') * (Polynomial.C ((kg' + 1 : ℕ) : RatFuncField (Fin q) ℂ) * rf * rg) +
            (Polynomial.X ^ (kf' + 1) * Polynomial.X ^ (kg' + 1)) * (rf.derivative * rg - rf * rg.derivative) := by ring
        _ = Polynomial.X ^ (kf' + kg' + 1) *
              ((Polynomial.C (((kf' + 1 : ℕ) : RatFuncField (Fin q) ℂ)) -
                Polynomial.C (((kg' + 1 : ℕ) : RatFuncField (Fin q) ℂ))) * rf * rg +
               Polynomial.X * (rf.derivative * rg - rf * rg.derivative)) := by
            rw [← he1, ← he2, ← he3]; ring
  let rem := Polynomial.C (((kf : ℕ) : RatFuncField (Fin q) ℂ) - ((kg : ℕ) : RatFuncField (Fin q) ℂ)) * rf * rg +
    Polynomial.X * (rf.derivative * rg - rf * rg.derivative)
  have hrem_c0 : rem.coeff 0 ≠ 0 := by
    rw [show rem.coeff 0 = (((kf : ℕ) : RatFuncField (Fin q) ℂ) - ((kg : ℕ) : RatFuncField (Fin q) ℂ)) *
        rf.coeff 0 * rg.coeff 0 by
      simp only [rem, Polynomial.coeff_add, Polynomial.mul_coeff_zero, Polynomial.coeff_C_zero,
        Polynomial.coeff_X_zero, zero_mul, add_zero]]
    have hdiff : ((kf : ℕ) : RatFuncField (Fin q) ℂ) - ((kg : ℕ) : RatFuncField (Fin q) ℂ) ≠ 0 := by
      rw [sub_ne_zero]
      intro heq
      have hcast : algebraMap ℂ (RatFuncField (Fin q) ℂ) (kf : ℂ) =
          algebraMap ℂ (RatFuncField (Fin q) ℂ) (kg : ℂ) := by simpa using heq
      have hCeq : (kf : ℂ) = (kg : ℂ) := (algebraMap ℂ (RatFuncField (Fin q) ℂ)).injective hcast
      have : kf = kg := Nat.cast_injective hCeq
      omega
    exact mul_ne_zero (mul_ne_zero hdiff hrf_c0) hrg_c0
  have hrem_ne : rem ≠ 0 := fun h0 => hrem_c0 (by rw [h0, Polynomial.coeff_zero])
  have hnum_p_ne : toPolyT num ≠ 0 := by
    rw [hnum_fac]; exact mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) hrem_ne
  have hnum_ne : num ≠ 0 := fun h0 => hnum_p_ne (by rw [h0, map_zero])
  rw [pderivKxt_div none hg_ne, ← map_mul, ← map_mul, ← map_sub, ← map_pow]
  have hιnum : algebraMap (MvPolynomial (Option (Fin q)) ℂ) (RatFuncField (Option (Fin q)) ℂ) num ≠ 0 :=
    fun h => hnum_ne (IsFractionRing.injective _ _ (by rw [h, map_zero]))
  have hιg2 : algebraMap (MvPolynomial (Option (Fin q)) ℂ) (RatFuncField (Option (Fin q)) ℂ) (g ^ 2) ≠ 0 :=
    fun h => pow_ne_zero 2 hg_ne (IsFractionRing.injective _ _ (by rw [h, map_zero]))
  refine ⟨div_ne_zero hιnum hιg2, ?_⟩
  rw [ordT_div hnum_ne (pow_ne_zero 2 hg_ne)]
  have hord_num : ordPoly (toPolyT num) = kf + kg - 1 := by
    rw [hnum_fac, ordPoly_mul (pow_ne_zero _ Polynomial.X_ne_zero) hrem_ne,
      (ordPoly_eq_zero_iff hrem_ne).mpr hrem_c0, add_zero]
    apply le_antisymm
    · by_contra hgt; push_neg at hgt
      obtain ⟨w, hw⟩ := (pow_X_dvd_iff_le_ordPoly (pow_ne_zero (kf + kg - 1) Polynomial.X_ne_zero) _).mpr hgt
      have h1 := congrArg (fun f : Polynomial (RatFuncField (Fin q) ℂ) => f.coeff (kf + kg - 1)) hw
      rw [Polynomial.coeff_X_pow_self, Polynomial.coeff_X_pow_mul'] at h1
      simp at h1
    · exact (pow_X_dvd_iff_le_ordPoly (pow_ne_zero _ Polynomial.X_ne_zero) _).mp dvd_rfl
  have hord_g2 : ordPoly (toPolyT (g ^ 2)) = 2 * kg := by
    rw [sq, map_mul, ordPoly_mul hpg hpg]; ring
  rw [hord_num, hord_g2]
  omega

/-! ### 3. Main Theorem `C5`: `dividing_edge_field_degree_bound` -/

/-- Embed `RatFuncField (Fin q) ℂ →+* RatFuncField (Option (Fin q)) ℂ` via `x_j ↦ some j`. -/
noncomputable def embX {q : ℕ} : RatFuncField (Fin q) ℂ →+* RatFuncField (Option (Fin q)) ℂ :=
  IsFractionRing.lift (g := (algebraMap (MvPolynomial (Option (Fin q)) ℂ)
    (RatFuncField (Option (Fin q)) ℂ)).comp (MvPolynomial.rename (some : Fin q → Option (Fin q))).toRingHom)
    ((IsFractionRing.injective (MvPolynomial (Option (Fin q)) ℂ) (RatFuncField (Option (Fin q)) ℂ)).comp
      (MvPolynomial.rename_injective (some : Fin q → Option (Fin q)) (Option.some_injective _)))

lemma embX_algebraMap {q : ℕ} (f : MvPolynomial (Fin q) ℂ) :
    embX (algebraMap (MvPolynomial (Fin q) ℂ) (RatFuncField (Fin q) ℂ) f) =
      algebraMap (MvPolynomial (Option (Fin q)) ℂ) (RatFuncField (Option (Fin q)) ℂ)
        (MvPolynomial.rename some f) := by
  simp [embX]

lemma embX_ordT {q : ℕ} {h : RatFuncField (Fin q) ℂ} (hh : h ≠ 0) :
    ordT (embX h) = 0 ∧ eval0 (embX h) = h := by
  obtain ⟨p, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin q) ℂ) h
  have hs_ne : s ≠ 0 := nonZeroDivisors.ne_zero hs
  have hp_ne : p ≠ 0 := fun h0 => by rw [h0, map_zero, zero_div] at hh; exact hh rfl
  have hren_p : MvPolynomial.rename (some : Fin q → Option (Fin q)) p ≠ 0 :=
    fun h0 => hp_ne (MvPolynomial.rename_injective some (Option.some_injective _) (by simpa using h0))
  have hren_s : MvPolynomial.rename (some : Fin q → Option (Fin q)) s ≠ 0 :=
    fun h0 => hs_ne (MvPolynomial.rename_injective some (Option.some_injective _) (by simpa using h0))
  have htoPoly_ren : ∀ f : MvPolynomial (Fin q) ℂ,
      toPolyT (MvPolynomial.rename some f) =
        Polynomial.C (algebraMap (MvPolynomial (Fin q) ℂ) (RatFuncField (Fin q) ℂ) f) := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C a => simp [toPolyT, MvPolynomial.algebraMap_eq]
    | add f1 f2 h1 h2 => simp [map_add, h1, h2]
    | mul_X f1 j h1 => simp [map_mul, toPolyT_X_some, h1]
  have hord_ren : ∀ f : MvPolynomial (Fin q) ℂ, f ≠ 0 →
      ordPoly (toPolyT (MvPolynomial.rename some f)) = 0 := by
    intro f hf
    rw [htoPoly_ren f, ordPoly_eq_zero_iff]
    · simp only [Polynomial.coeff_C_zero]
      exact fun h0 => hf (IsFractionRing.injective (MvPolynomial (Fin q) ℂ) (RatFuncField (Fin q) ℂ)
        (by rw [h0, map_zero]))
    · intro h0
      exact hf (IsFractionRing.injective (MvPolynomial (Fin q) ℂ) (RatFuncField (Fin q) ℂ) (by
        have h1 := congrArg (fun g => g.coeff 0) h0
        simpa using h1))
  rw [map_div₀, embX_algebraMap, embX_algebraMap, ordT_div hren_p hren_s,
    hord_ren p hp_ne, hord_ren s hs_ne, sub_self]
  refine ⟨rfl, ?_⟩
  rw [eval0_div hren_s (Or.inr (by rw [hord_ren s hs_ne]; exact Nat.zero_le _)),
    hord_ren s hs_ne, divXPow_coeff, divXPow_coeff, zero_add, htoPoly_ren p, htoPoly_ren s]
  simp

set_option maxHeartbeats 800000 in
/-- Part 1 of `C5`: field-degree bound `[ℂ(x, t) : ℂ(F)] ≥ (r + 1) [ℂ(x) : ℂ(G)]`. -/
theorem field_degree_bound_core {q : ℕ}
    (F : Fin (q + 1) → MvPolynomial (Option (Fin q)) ℂ) (r : ℕ)
    (hdet : polyJacobianDet F ≠ 0)
    (ht_dvd : (MvPolynomial.X none) ^ r ∣ polyJacobianDet F)
    (hrank : genRank (deletedPolyJacobian F) = q) :
    let KF := generatedSubfield F
    let KG := generatedSubfield (fun i => specializeZero (F i))
    Module.Finite KF (RatFuncField (Option (Fin q)) ℂ) ∧
    Module.Finite KG (RatFuncField (Fin q) ℂ) ∧
    (r + 1) * Module.finrank KG (RatFuncField (Fin q) ℂ) ≤
      Module.finrank KF (RatFuncField (Option (Fin q)) ℂ) := by
  intro KF KG
  let Kx := RatFuncField (Fin q) ℂ
  let Kxt := RatFuncField (Option (Fin q)) ℂ
  let ιx := algebraMap (MvPolynomial (Fin q) ℂ) Kx
  let ιxt := algebraMap (MvPolynomial (Option (Fin q)) ℂ) Kxt
  -- 1. Select `q` rows of `deletedPolyJacobian F` forming a nonsingular `q × q` submatrix
  let Mdel : Matrix (Fin (q + 1)) (Fin q) Kx := (deletedPolyJacobian F).map ιx
  have hMdel_rank : Mdel.rank = q := hrank
  obtain ⟨rIdx, cIdx, hdet_sub_ne, _⟩ := exists_max_nonsingular_minor Mdel
  have hcIdx_bij : Function.Bijective cIdx :=
    (Fintype.bijective_iff_injective_and_card cIdx).mpr
      ⟨cIdx.injective, by rw [Fintype.card_fin, Fintype.card_fin, hMdel_rank]⟩
  let eC : Fin Mdel.rank ≃ Fin q := Equiv.ofBijective cIdx hcIdx_bij
  let rowPick : Fin q ↪ Fin (q + 1) :=
    ⟨fun a => rIdx (eC.symm a), rIdx.injective.comp eC.symm.injective⟩
  -- Pick the unique omitted row `iLast : Fin (q + 1)`
  have hex_miss : ∃ iLast : Fin (q + 1), iLast ∉ Finset.univ.image rowPick := by
    have hcard : (Finset.univ.image rowPick).card = q := by
      rw [Finset.card_image_of_injective _ rowPick.injective, Finset.card_univ, Fintype.card_fin]
    have hlt : (Finset.univ.image rowPick).card < (Finset.univ : Finset (Fin (q + 1))).card := by
      rw [hcard, Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨iLast, _, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨iLast, hnot⟩
  obtain ⟨iLast, hiLast⟩ := hex_miss
  let eRow : Fin (q + 1) ≃ Fin (q + 1) :=
    Equiv.ofBijective
      (Fin.lastCases iLast (fun a => rowPick a))
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
        intro u v
        refine Fin.lastCases ?_ ?_ u <;> refine Fin.lastCases ?_ ?_ v
        · intro _; rfl
        · intro b h'; exfalso; exact hiLast (by
            simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at h'
            rw [h']; exact Finset.mem_image_of_mem rowPick (Finset.mem_univ b))
        · intro a h'; exfalso; exact hiLast (by
            simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at h'
            rw [← h']; exact Finset.mem_image_of_mem rowPick (Finset.mem_univ a))
        · intro a b h'
          simp only [Fin.lastCases_castSucc] at h'
          exact congrArg Fin.castSucc (rowPick.injective h'),
        rfl⟩)
  let F' : Fin (q + 1) → MvPolynomial (Option (Fin q)) ℂ := fun i => F (eRow i)
  let Y : Fin q → MvPolynomial (Option (Fin q)) ℂ := fun a => F' a.castSucc
  let Z : MvPolynomial (Option (Fin q)) ℂ := F' (Fin.last q)
  let Y0 : Fin q → MvPolynomial (Fin q) ℂ := fun a => specializeZero (Y a)
  let Z0 : MvPolynomial (Fin q) ℂ := specializeZero Z
  -- `Y0` has nonzero Jacobian determinant!
  have hY0_det : (Matrix.of fun i j : Fin q => MvPolynomial.pderiv j (Y0 i)).det ≠ 0 := by
    intro h0
    apply hdet_sub_ne
    have hre : Mdel.submatrix rIdx cIdx =
        (ιx.mapMatrix (Matrix.of fun i j : Fin q => MvPolynomial.pderiv j (Y0 i))).reindex
          eC.symm eC.symm := by
      ext a b
      simp [Mdel, deletedPolyJacobian, Y0, Y, F', eRow, rowPick, eC, Fin.lastCases_castSucc]
    rw [hre, Matrix.det_reindex_self, ← RingHom.map_det, h0, map_zero]
  -- `F'` has `polyJacobianDet F' = ± polyJacobianDet F`, nonzero and divisible by `t^r`!
  have hF'_det_eq : polyJacobianDet F' = (Equiv.Perm.sign eRow : MvPolynomial (Option (Fin q)) ℂ) * polyJacobianDet F := by
    have hsub : (polyJacobian F').submatrix id (finOptionEquiv q).symm =
        ((polyJacobian F).submatrix id (finOptionEquiv q).symm).submatrix eRow id := by
      ext i j; rfl
    rw [polyJacobianDet, hsub, Matrix.det_permute eRow]
    rfl
  have hF'_det_ne : polyJacobianDet F' ≠ 0 := by
    rw [hF'_det_eq]
    have hsign : (Equiv.Perm.sign eRow : MvPolynomial (Option (Fin q)) ℂ) ≠ 0 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign eRow) with h | h <;> simp [h]
    exact mul_ne_zero hsign hdet
  have hF'_t_dvd : (MvPolynomial.X none) ^ r ∣ polyJacobianDet F' := by
    rw [hF'_det_eq]; exact dvd_mul_of_dvd_right ht_dvd _
  -- `KF = generatedSubfield F'` and `KG = generatedSubfield (specializeZero ∘ F')`
  have hKF_eq : KF = generatedSubfield F' := by
    simp only [KF, generatedSubfield, F']
    congr 1; ext x; simp only [Set.mem_range]
    exact ⟨fun ⟨i, hi⟩ => ⟨eRow.symm i, by simp [hi]⟩, fun ⟨i, hi⟩ => ⟨eRow i, hi⟩⟩
  have hKG_eq : KG = generatedSubfield (fun i => specializeZero (F' i)) := by
    simp only [KG, generatedSubfield, F']
    congr 1; ext x; simp only [Set.mem_range]
    exact ⟨fun ⟨i, hi⟩ => ⟨eRow.symm i, by simp [hi]⟩, fun ⟨i, hi⟩ => ⟨eRow i, hi⟩⟩
  -- 2. Finiteness of `Kx / KG` and `Kxt / KF`!
  have hfin_KG : Module.Finite KG Kx := by
    let KY0 := generatedSubfield Y0
    have hKY0_le : KY0 ≤ KG := by
      simp only [KY0, hKG_eq, generatedSubfield, IntermediateField.adjoin_le_iff]
      rintro _ ⟨a, rfl⟩
      exact IntermediateField.subset_adjoin ℂ _ ⟨a.castSucc, rfl⟩
    haveI hfin_Y0 : Module.Finite KY0 Kx := finite_ratFunc_over_generatedSubfield Y0 hY0_det
    obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := KY0) (M := Kx)
    refine Module.Finite.of_fg_top ⟨s, ?_⟩
    rw [eq_top_iff]
    intro x hxtop
    clear hxtop
    have hx : x ∈ Submodule.span KY0 (s : Set Kx) := hs.symm ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span hy
    | zero => exact zero_mem _
    | add y z _ _ hy hz => exact add_mem hy hz
    | smul c y _ hy =>
      change (⟨c.1, hKY0_le c.2⟩ : KG) • y ∈ Submodule.span KG (s : Set Kx)
      exact Submodule.smul_mem _ _ hy
  have hfin_KF : Module.Finite KF Kxt := by
    let eOpt := finOptionEquiv q
    let H : Fin (q + 1) → MvPolynomial (Fin (q + 1)) ℂ := fun i => MvPolynomial.rename eOpt (F' i)
    have hH_det : (Matrix.of fun i j : Fin (q + 1) => MvPolynomial.pderiv j (H i)).det ≠ 0 := by
      let renHom : MvPolynomial (Option (Fin q)) ℂ →+* MvPolynomial (Fin (q + 1)) ℂ :=
        (MvPolynomial.rename eOpt).toRingHom
      have hren : (Matrix.of fun i j => MvPolynomial.pderiv j (H i)) =
          renHom.mapMatrix ((polyJacobian F').submatrix id eOpt.symm) := by
        apply Matrix.ext; intro i j
        simp only [Matrix.of_apply, H, RingHom.mapMatrix_apply, Matrix.map_apply,
          Matrix.submatrix_apply, id_eq, polyJacobian, renHom, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe]
        have hpd := MvPolynomial.pderiv_rename (f := eOpt) eOpt.injective (eOpt.symm j) (F' i)
        rw [eOpt.apply_symm_apply] at hpd
        exact hpd
      rw [hren, ← RingHom.map_det]
      intro h0
      exact hF'_det_ne (MvPolynomial.rename_injective eOpt eOpt.injective (by simpa [renHom, polyJacobianDet] using h0))
    let ePoly : MvPolynomial (Option (Fin q)) ℂ ≃+* MvPolynomial (Fin (q + 1)) ℂ :=
      (MvPolynomial.renameEquiv ℂ eOpt).toRingEquiv
    let eField : Kxt ≃+* RatFuncField (Fin (q + 1)) ℂ :=
      IsFractionRing.ringEquivOfRingEquiv ePoly
    let eAlg : Kxt ≃ₐ[ℂ] RatFuncField (Fin (q + 1)) ℂ :=
      { eField with
        commutes' := fun c => by
          change eField (algebraMap (MvPolynomial (Option (Fin q)) ℂ) Kxt (MvPolynomial.C c)) =
            algebraMap (MvPolynomial (Fin (q + 1)) ℂ) (RatFuncField (Fin (q + 1)) ℂ) (MvPolynomial.C c)
          simp [eField, ePoly] }
    have heAlg_ι : ∀ g : MvPolynomial (Option (Fin q)) ℂ,
        eAlg (ιxt g) = algebraMap (MvPolynomial (Fin (q + 1)) ℂ) (RatFuncField (Fin (q + 1)) ℂ) (ePoly g) := by
      intro g
      exact IsFractionRing.ringEquivOfRingEquiv_algebraMap ePoly g
    have hmap_KF : (generatedSubfield F').map eAlg.toAlgHom = generatedSubfield H := by
      simp only [generatedSubfield, IntermediateField.adjoin_map]
      congr 1; ext x; simp only [Set.mem_image, Set.mem_range]
      constructor
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
        refine ⟨i, (heAlg_ι (F' i)).symm⟩
      · rintro ⟨i, rfl⟩
        exact ⟨ιxt (F' i), ⟨i, rfl⟩, heAlg_ι (F' i)⟩
    have heField_symm_mem : ∀ x ∈ generatedSubfield H, eAlg.symm x ∈ KF := by
      intro x hx
      rw [← hmap_KF] at hx
      rcases hx with ⟨y, hy, rfl⟩
      simpa [hKF_eq] using hy
    let eSub : generatedSubfield H →+* KF :=
      { toFun := fun x => ⟨eAlg.symm x.1, heField_symm_mem x.1 x.2⟩
        map_one' := Subtype.ext (map_one eAlg.symm)
        map_mul' := fun a b => Subtype.ext (map_mul eAlg.symm a.1 b.1)
        map_zero' := Subtype.ext (map_zero eAlg.symm)
        map_add' := fun a b => Subtype.ext (map_add eAlg.symm a.1 b.1) }
    have heSub_inj : Function.Injective eSub := fun a b h =>
      Subtype.ext (eAlg.symm.injective (congrArg Subtype.val h))
    let S : Set Kxt := Set.range (fun v : Option (Fin q) => ιxt (MvPolynomial.X v))
    have htop : IntermediateField.adjoin KF S = ⊤ := by
      rw [eq_top_iff]; intro x _
      obtain ⟨p, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Option (Fin q)) ℂ) x
      have hmem : ∀ g : MvPolynomial (Option (Fin q)) ℂ, ιxt g ∈ IntermediateField.adjoin KF S := by
        intro g
        induction g using MvPolynomial.induction_on with
        | C a =>
          have ha : ιxt (MvPolynomial.C a) = algebraMap KF Kxt (algebraMap ℂ KF a) := rfl
          rw [ha]; exact IntermediateField.algebraMap_mem _ _
        | add g1 g2 h1 h2 => rw [map_add]; exact add_mem h1 h2
        | mul_X g1 v h1 => rw [map_mul]; exact mul_mem h1 (IntermediateField.subset_adjoin KF S ⟨v, rfl⟩)
      exact div_mem (hmem p) (hmem s)
    have hfin_adjoin : Module.Finite KF (IntermediateField.adjoin KF S) := by
      apply IntermediateField.finiteDimensional_adjoin
      rintro _ ⟨v, rfl⟩
      obtain ⟨P, hP_ne, hP_eval⟩ :=
        isAlgebraic_over_generatedSubfield H hH_det (MvPolynomial.X (eOpt v))
      have hP_map_ne : P.map eSub ≠ 0 := by
        intro h0; apply hP_ne; apply Polynomial.ext; intro n
        have hn := congrArg (fun p => p.coeff n) h0
        rw [Polynomial.coeff_zero, Polynomial.coeff_map] at hn
        rw [Polynomial.coeff_zero]
        exact heSub_inj (by rw [hn, map_zero])
      refine IsAlgebraic.isIntegral ⟨P.map eSub, hP_map_ne, ?_⟩
      have hval : eAlg.symm (algebraMap (MvPolynomial (Fin (q + 1)) ℂ) (RatFuncField (Fin (q + 1)) ℂ)
          (MvPolynomial.X (eOpt v))) = ιxt (MvPolynomial.X v) := by
        apply eAlg.injective
        rw [AlgEquiv.apply_symm_apply]
        simpa [ePoly] using (heAlg_ι (MvPolynomial.X v)).symm
      have heval_eq : Polynomial.aeval (ιxt (MvPolynomial.X v)) (P.map eSub) =
          eAlg.symm (Polynomial.aeval
            (algebraMap (MvPolynomial (Fin (q + 1)) ℂ) (RatFuncField (Fin (q + 1)) ℂ)
              (MvPolynomial.X (eOpt v))) P) := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.aeval_def, ← hval]
        have hcomp : (algebraMap KF Kxt).comp eSub =
            eAlg.symm.toRingHom.comp (algebraMap (generatedSubfield H) (RatFuncField (Fin (q + 1)) ℂ)) := by
          ext x; rfl
        rw [hcomp]
        exact (Polynomial.hom_eval₂ P
          (algebraMap (generatedSubfield H) (RatFuncField (Fin (q + 1)) ℂ))
          eAlg.symm.toRingHom
          (algebraMap (MvPolynomial (Fin (q + 1)) ℂ) (RatFuncField (Fin (q + 1)) ℂ)
            (MvPolynomial.X (eOpt v)))).symm
      rw [heval_eq, hP_eval, map_zero]
    let eTop : (IntermediateField.adjoin KF S) ≃ₗ[KF] Kxt :=
      (IntermediateField.equivOfEq htop).toLinearEquiv.trans IntermediateField.topEquiv.toLinearEquiv
    exact Module.Finite.equiv eTop
  refine ⟨hfin_KF, hfin_KG, ?_⟩
  -- 3. Minimal polynomial `P(y, z)` of `Z0` over `KY0`, `L = P(Y, Z)`, and `d = ordT L`!
  have hY0_inj : Function.Injective (MvPolynomial.aeval Y0 : MvPolynomial (Fin q) ℂ →ₐ[ℂ] MvPolynomial (Fin q) ℂ) :=
    algIndependent_of_jacobian_det_ne_zero Y0 hY0_det
  have hspec_aevalY : ∀ p : MvPolynomial (Fin q) ℂ,
      specializeZero (MvPolynomial.aeval Y p) = MvPolynomial.aeval Y0 p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => simp [specializeZero, MvPolynomial.algebraMap_eq]
    | add p1 p2 h1 h2 => rw [map_add, specializeZero_add, map_add, h1, h2]
    | mul_X p1 a h1 => rw [map_mul, specializeZero_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X, h1]
  have hY_inj : Function.Injective (MvPolynomial.aeval Y : MvPolynomial (Fin q) ℂ →ₐ[ℂ] MvPolynomial (Option (Fin q)) ℂ) := by
    intro p1 p2 h
    apply hY0_inj
    rw [← hspec_aevalY, ← hspec_aevalY, h]
  have hφ0_inj : Function.Injective (ιx.comp (MvPolynomial.aeval Y0).toRingHom) :=
    fun a b h => hY0_inj (IsFractionRing.injective (MvPolynomial (Fin q) ℂ) Kx h)
  have hφY_inj : Function.Injective (ιxt.comp (MvPolynomial.aeval Y).toRingHom) :=
    fun a b h => hY_inj (IsFractionRing.injective (MvPolynomial (Option (Fin q)) ℂ) Kxt h)
  let φ0 : Kx →+* Kx := IsFractionRing.lift hφ0_inj
  let φY : Kx →+* Kxt := IsFractionRing.lift hφY_inj
  have hφ0_ι : ∀ p : MvPolynomial (Fin q) ℂ, φ0 (ιx p) = ιx (MvPolynomial.aeval Y0 p) := fun p =>
    IsFractionRing.lift_algebraMap hφ0_inj p
  have hφY_ι : ∀ p : MvPolynomial (Fin q) ℂ, φY (ιx p) = ιxt (MvPolynomial.aeval Y p) := fun p =>
    IsFractionRing.lift_algebraMap hφY_inj p
  have hφY_ord_eval0 : ∀ u : Kx, (u ≠ 0 → ordT (φY u) = 0) ∧ eval0 (φY u) = φ0 u := by
    intro u
    by_cases hu : u = 0
    · subst hu; simp [eval0]
    obtain ⟨p, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin q) ℂ) u
    have hs_ne : s ≠ 0 := nonZeroDivisors.ne_zero hs
    have hp_ne : p ≠ 0 := fun h0 => hu (by simp [h0])
    have hYp_ne : MvPolynomial.aeval Y p ≠ 0 := fun h0 => hp_ne (hY_inj (by rw [h0, map_zero]))
    have hYs_ne : MvPolynomial.aeval Y s ≠ 0 := fun h0 => hs_ne (hY_inj (by rw [h0, map_zero]))
    have hY0p_ne : MvPolynomial.aeval Y0 p ≠ 0 := fun h0 => hp_ne (hY0_inj (by rw [h0, map_zero]))
    have hY0s_ne : MvPolynomial.aeval Y0 s ≠ 0 := fun h0 => hs_ne (hY0_inj (by rw [h0, map_zero]))
    have hord_p : ordPoly (toPolyT (MvPolynomial.aeval Y p)) = 0 := by
      rw [ordPoly_eq_zero_iff (fun h0 => hYp_ne (toPolyT_injective (by rw [h0, map_zero]))),
        toPolyT_coeff_zero, hspec_aevalY]
      exact fun h0 => hY0p_ne (IsFractionRing.injective _ _ (by rw [h0, map_zero]))
    have hord_s : ordPoly (toPolyT (MvPolynomial.aeval Y s)) = 0 := by
      rw [ordPoly_eq_zero_iff (fun h0 => hYs_ne (toPolyT_injective (by rw [h0, map_zero]))),
        toPolyT_coeff_zero, hspec_aevalY]
      exact fun h0 => hY0s_ne (IsFractionRing.injective _ _ (by rw [h0, map_zero]))
    rw [map_div₀, hφY_ι, hφY_ι, map_div₀, hφ0_ι, hφ0_ι]
    constructor
    · intro _; rw [ordT_div hYp_ne hYs_ne, hord_p, hord_s, sub_self]
    · rw [eval0_div hYs_ne (Or.inr (by rw [hord_s]; exact Nat.zero_le _)),
        hord_s, divXPow_coeff, divXPow_coeff, zero_add, toPolyT_coeff_zero, toPolyT_coeff_zero,
        hspec_aevalY, hspec_aevalY]
  have hφ0_mem_KY0 : ∀ u : Kx, φ0 u ∈ generatedSubfield Y0 := by
    intro u
    obtain ⟨p, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin q) ℂ) u
    rw [map_div₀, hφ0_ι, hφ0_ι]
    have hpoly : ∀ g : MvPolynomial (Fin q) ℂ, ιx (MvPolynomial.aeval Y0 g) ∈ generatedSubfield Y0 := by
      intro g
      induction g using MvPolynomial.induction_on with
      | C a =>
        have ha : ιx (MvPolynomial.aeval Y0 (MvPolynomial.C a)) = algebraMap ℂ Kx a := by
          rw [MvPolynomial.aeval_C]; rfl
        rw [ha]; exact IntermediateField.algebraMap_mem _ _
      | add g1 g2 h1 h2 => rw [map_add, map_add]; exact add_mem h1 h2
      | mul_X g1 a h1 =>
        rw [map_mul, MvPolynomial.aeval_X, map_mul]
        exact mul_mem h1 (IntermediateField.subset_adjoin ℂ _ ⟨a, rfl⟩)
    exact div_mem (hpoly p) (hpoly s)
  have hφY_mem_KF : ∀ u : Kx, φY u ∈ KF := by
    intro u
    rw [hKF_eq]
    obtain ⟨p, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin q) ℂ) u
    rw [map_div₀, hφY_ι, hφY_ι]
    have hpoly : ∀ g : MvPolynomial (Fin q) ℂ, ιxt (MvPolynomial.aeval Y g) ∈ generatedSubfield F' := by
      intro g
      induction g using MvPolynomial.induction_on with
      | C a =>
        have ha : ιxt (MvPolynomial.aeval Y (MvPolynomial.C a)) = algebraMap ℂ Kxt a := by
          rw [MvPolynomial.aeval_C]; rfl
        rw [ha]; exact IntermediateField.algebraMap_mem _ _
      | add g1 g2 h1 h2 => rw [map_add, map_add]; exact add_mem h1 h2
      | mul_X g1 a h1 =>
        rw [map_mul, MvPolynomial.aeval_X, map_mul]
        exact mul_mem h1 (IntermediateField.subset_adjoin ℂ _ ⟨a.castSucc, rfl⟩)
    exact div_mem (hpoly p) (hpoly s)
  let KY0 := generatedSubfield Y0
  have hKY0_surj : Function.Surjective (fun u : Kx => (⟨φ0 u, hφ0_mem_KY0 u⟩ : KY0)) := by
    rintro ⟨x, hx⟩
    let rng : IntermediateField ℂ Kx :=
      { carrier := Set.range φ0
        mul_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a * b, map_mul _ _ _⟩
        one_mem' := ⟨1, map_one _⟩
        add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, map_add _ _ _⟩
        zero_mem' := ⟨0, map_zero _⟩
        inv_mem' := by rintro _ ⟨a, rfl⟩; exact ⟨a⁻¹, map_inv₀ _ _⟩
        algebraMap_mem' := fun c => ⟨algebraMap ℂ Kx c, by
          change φ0 (ιx (MvPolynomial.C c)) = ιx (MvPolynomial.C c)
          rw [hφ0_ι]; simp [MvPolynomial.algebraMap_eq]⟩ }
    have hle : KY0 ≤ rng := by
      simp only [KY0, generatedSubfield, IntermediateField.adjoin_le_iff]
      rintro _ ⟨a, rfl⟩
      exact ⟨ιx (MvPolynomial.X a), by rw [hφ0_ι, MvPolynomial.aeval_X]⟩
    obtain ⟨u, hu⟩ := hle hx
    exact ⟨u, Subtype.ext hu⟩
  let eY0 : Kx ≃+* KY0 :=
    RingEquiv.ofBijective
      ({ toFun := fun u => ⟨φ0 u, hφ0_mem_KY0 u⟩
         map_one' := Subtype.ext (map_one φ0)
         map_mul' := fun a b => Subtype.ext (map_mul φ0 a b)
         map_zero' := Subtype.ext (map_zero φ0)
         map_add' := fun a b => Subtype.ext (map_add φ0 a b) } : Kx →+* KY0)
      ⟨fun a b h => φ0.injective (congrArg Subtype.val h), hKY0_surj⟩
  have hZ0_int : IsIntegral KY0 (ιx Z0) :=
    (isAlgebraic_over_generatedSubfield Y0 hY0_det Z0).isIntegral
  let P_KY0 : Polynomial KY0 := minpoly KY0 (ιx Z0)
  have hP_KY0_monic : P_KY0.Monic := minpoly.monic hZ0_int
  have hP_KY0_irr : Irreducible P_KY0 := minpoly.irreducible hZ0_int
  let P : Polynomial Kx := P_KY0.map eY0.symm.toRingHom
  have hP_monic : P.Monic := hP_KY0_monic.map _
  have hP_ne : P ≠ 0 := hP_monic.ne_zero
  have hP_deg_pos : 1 ≤ P.natDegree := by
    have h1 : P.natDegree = P_KY0.natDegree := Polynomial.natDegree_map_eq_of_injective eY0.symm.injective _
    rw [h1]; exact minpoly.natDegree_pos hZ0_int
  have hP_map_φ0 : P.map φ0 = P_KY0.map (algebraMap KY0 Kx) := by
    rw [Polynomial.map_map]
    congr 1; ext x
    change φ0 (eY0.symm x) = x.1
    exact congrArg Subtype.val (eY0.apply_symm_apply x)
  have hP_eval0 : (P.map φ0).eval (ιx Z0) = 0 := by
    rw [hP_map_φ0, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact minpoly.aeval KY0 (ιx Z0)
  have hPz_eval0_ne : (P.derivative.map φ0).eval (ιx Z0) ≠ 0 := by
    have hder_ne : P_KY0.derivative ≠ 0 := by
      intro h0
      have hpos : 0 < P_KY0.natDegree := minpoly.natDegree_pos hZ0_int
      have hcoeff := congrArg (fun f : Polynomial KY0 => f.coeff (P_KY0.natDegree - 1)) h0
      rw [Polynomial.coeff_zero, Polynomial.coeff_derivative] at hcoeff
      have hidx : P_KY0.natDegree - 1 + 1 = P_KY0.natDegree := Nat.sub_add_cancel hpos
      rw [hidx, show P_KY0.coeff P_KY0.natDegree = 1 from hP_KY0_monic.leadingCoeff, one_mul] at hcoeff
      have hcast : ((P_KY0.natDegree - 1 : ℕ) : KY0) + 1 = (P_KY0.natDegree : KY0) := by
        calc ((P_KY0.natDegree - 1 : ℕ) : KY0) + 1
            = ((P_KY0.natDegree - 1 : ℕ) : KY0) + ((1 : ℕ) : KY0) := by simp
          _ = ((P_KY0.natDegree - 1 + 1 : ℕ) : KY0) := (Nat.cast_add _ _).symm
          _ = (P_KY0.natDegree : KY0) := by rw [hidx]
      rw [hcast] at hcoeff
      have hnat : ((P_KY0.natDegree : ℕ) : KY0) ≠ 0 := by
        intro hzero
        have hc0 : (P_KY0.natDegree : ℂ) = 0 :=
          (algebraMap ℂ KY0).injective (by simpa [map_natCast] using hzero)
        exact (Nat.cast_ne_zero.mpr (by omega : P_KY0.natDegree ≠ 0)) hc0
      exact hnat hcoeff
    have hder_deg : P_KY0.derivative.natDegree < P_KY0.natDegree :=
      Polynomial.natDegree_derivative_lt (minpoly.natDegree_pos hZ0_int).ne'
    have haeval_ne : Polynomial.aeval (ιx Z0) P_KY0.derivative ≠ 0 := by
      intro h0
      have hdvd : P_KY0 ∣ P_KY0.derivative := minpoly.dvd KY0 (ιx Z0) h0
      have hle : P_KY0.natDegree ≤ P_KY0.derivative.natDegree :=
        Polynomial.natDegree_le_of_dvd hdvd hder_ne
      omega
    have hmap_der : P.derivative.map φ0 = P_KY0.derivative.map (algebraMap KY0 Kx) := by
      rw [Polynomial.derivative_map, Polynomial.map_map]
      congr 1; ext x
      change φ0 (eY0.symm x) = x.1
      exact congrArg Subtype.val (eY0.apply_symm_apply x)
    rw [hmap_der, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact haeval_ne
  -- Helper: `eval0` of `(A.map φY).eval (ιxt Z)` equals `(A.map φ0).eval (ιx Z0)` for every `A : Polynomial Kx`!
  have heval0_polyY : ∀ A : Polynomial Kx,
      ((A.map φY).eval (ιxt Z) = 0 ∨ 0 ≤ ordT ((A.map φY).eval (ιxt Z))) ∧
      eval0 ((A.map φY).eval (ιxt Z)) = (A.map φ0).eval (ιx Z0) := by
    intro A
    have hterm_ge : ∀ k : ℕ,
        (φY (A.coeff k) * (ιxt Z) ^ k = 0 ∨ 0 ≤ ordT (φY (A.coeff k) * (ιxt Z) ^ k)) ∧
        eval0 (φY (A.coeff k) * (ιxt Z) ^ k) = φ0 (A.coeff k) * (ιx Z0) ^ k := by
      intro k
      have hZ_pow_ge : (ιxt Z) ^ k = 0 ∨ 0 ≤ ordT ((ιxt Z) ^ k) := by
        rw [← map_pow]
        by_cases h0 : Z ^ k = 0
        · left; rw [h0, map_zero]
        · right; rw [ordT_algebraMap h0]; exact Int.natCast_nonneg _
      have hZ_pow_ev : eval0 ((ιxt Z) ^ k) = (ιx Z0) ^ k := by
        rw [← map_pow, eval0_algebraMap, specializeZero_pow, map_pow]
      have hc_ge : φY (A.coeff k) = 0 ∨ 0 ≤ ordT (φY (A.coeff k)) := by
        by_cases hc : A.coeff k = 0
        · left; rw [hc, map_zero]
        · right; rw [(hφY_ord_eval0 (A.coeff k)).1 hc]
      constructor
      · by_cases h1 : φY (A.coeff k) = 0
        · left; rw [h1, zero_mul]
        by_cases h2 : (ιxt Z) ^ k = 0
        · left; rw [h2, mul_zero]
        right
        rw [ordT_mul h1 h2]
        have := hc_ge.resolve_left h1
        have := hZ_pow_ge.resolve_left h2
        omega
      · rw [eval0_mul hc_ge hZ_pow_ge, (hφY_ord_eval0 (A.coeff k)).2, hZ_pow_ev]
    have hsum_eq : (A.map φY).eval (ιxt Z) =
        ∑ k ∈ Finset.range (A.natDegree + 1), φY (A.coeff k) * (ιxt Z) ^ k := by
      rw [Polynomial.eval_eq_sum_range' (n := A.natDegree + 1)]
      · apply Finset.sum_congr rfl; intro k _; simp [Polynomial.coeff_map]
      · exact Nat.lt_succ_of_le Polynomial.natDegree_map_le
    have hsum_eq0 : (A.map φ0).eval (ιx Z0) =
        ∑ k ∈ Finset.range (A.natDegree + 1), φ0 (A.coeff k) * (ιx Z0) ^ k := by
      rw [Polynomial.eval_eq_sum_range' (n := A.natDegree + 1)]
      · apply Finset.sum_congr rfl; intro k _; simp [Polynomial.coeff_map]
      · exact Nat.lt_succ_of_le Polynomial.natDegree_map_le
    rw [hsum_eq, hsum_eq0]
    constructor
    · induction (Finset.range (A.natDegree + 1)) using Finset.induction_on with
      | empty => left; simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        by_cases h1 : φY (A.coeff a) * (ιxt Z) ^ a = 0
        · rw [h1, zero_add]; exact ih
        by_cases h2 : ∑ k ∈ s, φY (A.coeff k) * (ιxt Z) ^ k = 0
        · rw [h2, add_zero]; exact (hterm_ge a).1
        by_cases h3 : φY (A.coeff a) * (ιxt Z) ^ a + ∑ k ∈ s, φY (A.coeff k) * (ιxt Z) ^ k = 0
        · exact Or.inl h3
        right
        exact le_trans (le_min ((hterm_ge a).1.resolve_left h1) (ih.resolve_left h2))
          (ordT_add_ge_min h1 h2 h3)
    · rw [eval0_sum _ _ (fun k _ => (hterm_ge k).1)]
      apply Finset.sum_congr rfl; intro k _; exact (hterm_ge k).2
  -- Show `(A.map φY).eval (ιxt Z) = 0 ↔ A = 0` (algebraic independence of `F' = (Y, Z)`!)
  have hpolyY_inj : ∀ A : Polynomial Kx, (A.map φY).eval (ιxt Z) = 0 → A = 0 := by
    intro A hA0
    by_contra hAne
    -- Clear denominators of `A.coeff k` (`k ≤ A.natDegree`)!
    let getDen : ℕ → MvPolynomial (Fin q) ℂ := fun k =>
      (IsFractionRing.div_surjective (A := MvPolynomial (Fin q) ℂ) (A.coeff k)).choose_spec.choose
    let getNum : ℕ → MvPolynomial (Fin q) ℂ := fun k =>
      (IsFractionRing.div_surjective (A := MvPolynomial (Fin q) ℂ) (A.coeff k)).choose
    have hden_ne : ∀ k, getDen k ≠ 0 := fun k =>
      nonZeroDivisors.ne_zero (IsFractionRing.div_surjective (A := MvPolynomial (Fin q) ℂ) (A.coeff k)).choose_spec.choose_spec.1
    have hfrac : ∀ k, A.coeff k = ιx (getNum k) / ιx (getDen k) := fun k =>
      (IsFractionRing.div_surjective (A := MvPolynomial (Fin q) ℂ) (A.coeff k)).choose_spec.choose_spec.2.symm
    let D : MvPolynomial (Fin q) ℂ := ∏ k ∈ Finset.range (A.natDegree + 1), getDen k
    have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun k _ => hden_ne k)
    let cPoly : ℕ → MvPolynomial (Fin q) ℂ := fun k =>
      getNum k * ∏ j ∈ (Finset.range (A.natDegree + 1)).erase k, getDen j
    have hcPoly_eq : ∀ k ∈ Finset.range (A.natDegree + 1), ιx D * A.coeff k = ιx (cPoly k) := by
      intro k hk
      rw [hfrac k]
      have hD_fac : D = getDen k * ∏ j ∈ (Finset.range (A.natDegree + 1)).erase k, getDen j :=
        (Finset.mul_prod_erase _ _ hk).symm
      have hιden : ιx (getDen k) ≠ 0 := fun h => hden_ne k (IsFractionRing.injective _ _ (by rw [h, map_zero]))
      rw [hD_fac, map_mul]
      dsimp only [cPoly]; rw [map_mul]
      calc (ιx (getDen k) * ιx (∏ j ∈ (Finset.range (A.natDegree + 1)).erase k, getDen j)) *
            (ιx (getNum k) / ιx (getDen k))
          = (ιx (getNum k) / ιx (getDen k) * ιx (getDen k)) *
              ιx (∏ j ∈ (Finset.range (A.natDegree + 1)).erase k, getDen j) := by ring
        _ = ιx (getNum k) * ιx (∏ j ∈ (Finset.range (A.natDegree + 1)).erase k, getDen j) := by
              rw [div_mul_cancel₀ _ hιden]
    -- Build `Q_poly : MvPolynomial (Fin (q + 1)) ℂ` whose `aeval F'` is `0`!
    let Q_poly : MvPolynomial (Fin (q + 1)) ℂ :=
      ∑ k ∈ Finset.range (A.natDegree + 1),
        MvPolynomial.rename Fin.castSucc (cPoly k) * (MvPolynomial.X (Fin.last q)) ^ k
    have hQ_eval : MvPolynomial.aeval F' Q_poly = 0 := by
      apply IsFractionRing.injective (MvPolynomial (Option (Fin q)) ℂ) Kxt
      rw [map_zero]
      have h1 : ιxt (MvPolynomial.aeval F' Q_poly) = φY (ιx D) * (A.map φY).eval (ιxt Z) := by
        rw [Polynomial.eval_eq_sum_range' (n := A.natDegree + 1)
          (Nat.lt_succ_of_le Polynomial.natDegree_map_le), Finset.mul_sum]
        simp only [Q_poly, map_sum, map_mul, map_pow, MvPolynomial.aeval_X]
        apply Finset.sum_congr rfl; intro k hk
        have hren : MvPolynomial.aeval F' (MvPolynomial.rename Fin.castSucc (cPoly k)) =
            MvPolynomial.aeval Y (cPoly k) := by
          rw [MvPolynomial.aeval_rename]; rfl
        rw [hren, ← hφY_ι, ← hcPoly_eq k hk, map_mul, Polynomial.coeff_map, mul_assoc]
      rw [h1, hA0, mul_zero]
    -- Transfer `hQ_eval` along `finOptionEquiv q` to contradict `algIndependent_of_jacobian_det_ne_zero`!
    let eOpt := finOptionEquiv q
    let H : Fin (q + 1) → MvPolynomial (Fin (q + 1)) ℂ := fun i => MvPolynomial.rename eOpt (F' i)
    have hH_det : (Matrix.of fun i j : Fin (q + 1) => MvPolynomial.pderiv j (H i)).det ≠ 0 := by
      let renHom : MvPolynomial (Option (Fin q)) ℂ →+* MvPolynomial (Fin (q + 1)) ℂ :=
        (MvPolynomial.rename eOpt).toRingHom
      have hren : (Matrix.of fun i j => MvPolynomial.pderiv j (H i)) =
          renHom.mapMatrix ((polyJacobian F').submatrix id eOpt.symm) := by
        apply Matrix.ext; intro i j
        simp only [Matrix.of_apply, H, renHom, RingHom.mapMatrix_apply, Matrix.map_apply,
          Matrix.submatrix_apply, id_eq, polyJacobian, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        have hpd := MvPolynomial.pderiv_rename (f := eOpt) eOpt.injective (eOpt.symm j) (F' i)
        rw [eOpt.apply_symm_apply] at hpd
        exact hpd
      rw [hren, ← RingHom.map_det]
      intro h0
      exact hF'_det_ne (MvPolynomial.rename_injective eOpt eOpt.injective (by simpa [polyJacobianDet, renHom] using h0))
    have hHQ0 : MvPolynomial.aeval H Q_poly = 0 := by
      have hcomp : (MvPolynomial.aeval H : MvPolynomial (Fin (q + 1)) ℂ →ₐ[ℂ] MvPolynomial (Fin (q + 1)) ℂ) =
          (MvPolynomial.rename eOpt).comp (MvPolynomial.aeval F') := by
        apply MvPolynomial.algHom_ext; intro i; simp [H]
      rw [hcomp, AlgHom.comp_apply, hQ_eval, map_zero]
    have hQ0 : Q_poly = 0 := algIndependent_of_jacobian_det_ne_zero H hH_det (by rw [map_zero]; exact hHQ0)
    -- Extract the coefficient of `(X (Fin.last q)) ^ A.natDegree` in `Q_poly` -> `cPoly A.natDegree = 0`!
    have hlc_ne : A.coeff A.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hAne
    have hc_lc_ne : cPoly A.natDegree ≠ 0 := by
      intro h0
      have h1 := hcPoly_eq A.natDegree (Finset.mem_range.mpr (Nat.lt_succ_self _))
      rw [h0, map_zero] at h1
      have hιD : ιx D ≠ 0 := fun h => hD_ne (IsFractionRing.injective _ _ (by rw [h, map_zero]))
      exact mul_ne_zero hιD hlc_ne h1
    obtain ⟨s0, hs0⟩ := MvPolynomial.support_nonempty.mpr hc_lc_ne
    let sFull : Fin (q + 1) →₀ ℕ :=
      Finsupp.mapDomain Fin.castSucc s0 + Finsupp.single (Fin.last q) A.natDegree
    have hcoeff_sFull : Q_poly.coeff sFull = 0 := by
      rw [hQ0]; rfl
    rw [MvPolynomial.coeff_sum] at hcoeff_sFull
    have hterm_sFull : ∀ k ∈ Finset.range (A.natDegree + 1),
        (MvPolynomial.rename Fin.castSucc (cPoly k) * (MvPolynomial.X (Fin.last q)) ^ k).coeff sFull =
        if k = A.natDegree then (cPoly A.natDegree).coeff s0 else 0 := by
      intro k _
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_mul_monomial']
      split_ifs with hle hk hk2
      · subst hk
        have hsub : sFull - Finsupp.single (Fin.last q) A.natDegree = Finsupp.mapDomain Fin.castSucc s0 := by
          ext i; simp only [sFull, Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply]
          split_ifs <;> omega
        rw [hsub, MvPolynomial.coeff_rename_mapDomain _ (Fin.castSucc_injective q), mul_one]
      · have hpos : 0 < (sFull - Finsupp.single (Fin.last q) k) (Fin.last q) := by
          have hs0_last : Finsupp.mapDomain Fin.castSucc s0 (Fin.last q) = 0 := by
            rw [Finsupp.mapDomain_notin_range]
            rintro ⟨a, ha⟩; exact Fin.castSucc_ne_last a ha
          simp only [sFull, Finsupp.tsub_apply, Finsupp.add_apply, hs0_last, zero_add,
            Finsupp.single_eq_same]
          have hkle : k ≤ A.natDegree := by
            have := hle (Fin.last q)
            simp only [sFull, Finsupp.add_apply, hs0_last, zero_add, Finsupp.single_eq_same] at this
            exact this
          omega
        have hnot_mem : ∀ (g : MvPolynomial (Fin q) ℂ) (m : Fin (q + 1) →₀ ℕ),
            0 < m (Fin.last q) → (MvPolynomial.rename Fin.castSucc g).coeff m = 0 := by
          intro g m hm
          induction g using MvPolynomial.induction_on' generalizing m with
          | monomial d c =>
            rw [MvPolynomial.rename_monomial, MvPolynomial.coeff_monomial, if_neg]
            intro heq
            have hlast := congrArg (fun f : Fin (q + 1) →₀ ℕ => f (Fin.last q)) heq
            have h0 : Finsupp.mapDomain Fin.castSucc d (Fin.last q) = 0 := by
              rw [Finsupp.mapDomain_notin_range]
              rintro ⟨a, ha⟩; exact Fin.castSucc_ne_last a ha
            omega
          | add g1 g2 h1 h2 =>
            rw [map_add, MvPolynomial.coeff_add, h1 m hm, h2 m hm, add_zero]
        rw [mul_one]
        exact hnot_mem (cPoly k) _ hpos
      · exfalso; subst hk2
        apply hle
        intro i; simp [sFull]
      · rfl
    rw [Finset.sum_congr rfl hterm_sFull, Finset.sum_ite_eq',
      if_pos (Finset.mem_range.mpr (Nat.lt_succ_self _))] at hcoeff_sFull
    exact MvPolynomial.mem_support_iff.mp hs0 hcoeff_sFull
  -- Define `L := (P.map φY).eval (ιxt Z)`
  let L : Kxt := (P.map φY).eval (ιxt Z)
  have hL_ne : L ≠ 0 := fun h0 => hP_ne (hpolyY_inj P h0)
  have hL_mem_KF : L ∈ KF := by
    dsimp only [L]
    rw [Polynomial.eval_eq_sum_range' (n := P.natDegree + 1)
      (Nat.lt_succ_of_le Polynomial.natDegree_map_le)]
    apply sum_mem; intro k _
    rw [Polynomial.coeff_map]
    refine mul_mem (hφY_mem_KF (P.coeff k)) (pow_mem ?_ k)
    rw [hKF_eq]; exact IntermediateField.subset_adjoin ℂ _ ⟨Fin.last q, rfl⟩
  have hL_ge : 0 ≤ ordT L := (heval0_polyY P).1.resolve_left hL_ne
  have hL_eval0 : eval0 L = 0 := by rw [(heval0_polyY P).2, hP_eval0]
  have hL_pos : 0 < ordT L := (eval0_eq_zero_iff hL_ne hL_ge).mp hL_eval0
  let d : ℕ := (ordT L).toNat
  have hd_eq : (d : ℤ) = ordT L := Int.toNat_of_nonneg (le_of_lt hL_pos)
  have hd_pos : 1 ≤ d := by omega
  -- 4. Chain rule on `L` giving `r + 1 ≤ d`!
  -- Define `pderivKx : Fin q → Kx → Kx`
  let pderivKx : Fin q → Kx → Kx := fun i u =>
    let h := IsFractionRing.div_surjective (A := MvPolynomial (Fin q) ℂ) u
    (ιx (MvPolynomial.pderiv i h.choose) * ιx h.choose_spec.choose -
      ιx h.choose * ιx (MvPolynomial.pderiv i h.choose_spec.choose)) / (ιx h.choose_spec.choose) ^ 2
  have hpderivKx_div : ∀ (i : Fin q) {f g : MvPolynomial (Fin q) ℂ}, g ≠ 0 →
      pderivKx i (ιx f / ιx g) =
        (ιx (MvPolynomial.pderiv i f) * ιx g - ιx f * ιx (MvPolynomial.pderiv i g)) / (ιx g) ^ 2 := by
    intro i f g hg
    dsimp only [pderivKx]
    let h := IsFractionRing.div_surjective (A := MvPolynomial (Fin q) ℂ) (ιx f / ιx g)
    let f' := h.choose
    let g' := h.choose_spec.choose
    have hg'_ne : g' ≠ 0 := nonZeroDivisors.ne_zero h.choose_spec.choose_spec.1
    have hιg : ιx g ≠ 0 := fun h0 => hg (IsFractionRing.injective _ _ (by rw [h0, map_zero]))
    have hιg' : ιx g' ≠ 0 := fun h0 => hg'_ne (IsFractionRing.injective _ _ (by rw [h0, map_zero]))
    have hcross : f' * g = f * g' := by
      apply IsFractionRing.injective (MvPolynomial (Fin q) ℂ) Kx
      rw [map_mul, map_mul]
      exact (div_eq_div_iff hιg' hιg).mp h.choose_spec.choose_spec.2
    have hdp := congrArg (fun p => ιx (MvPolynomial.pderiv i p)) hcross
    simp only [MvPolynomial.pderiv_mul, map_add, map_mul] at hdp
    have hcross_ι : ιx f' * ιx g = ιx f * ιx g' := by rw [← map_mul, ← map_mul, hcross]
    rw [div_eq_div_iff (pow_ne_zero 2 hιg') (pow_ne_zero 2 hιg)]
    linear_combination (ιx g * ιx g') * hdp - (ιx g * ιx (MvPolynomial.pderiv i g') + ιx g' * ιx (MvPolynomial.pderiv i g)) * hcross_ι
  have hpderiv_φY : ∀ (v : Option (Fin q)) (u : Kx),
      pderivKxt v (φY u) = ∑ i : Fin q, φY (pderivKx i u) * pderivKxt v (ιxt (Y i)) := by
    intro v u
    obtain ⟨f, g, hg, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin q) ℂ) u
    change pderivKxt v (φY (ιx f / ιx g)) = ∑ i : Fin q, φY (pderivKx i (ιx f / ιx g)) * pderivKxt v (ιxt (Y i))
    have hg_ne : g ≠ 0 := nonZeroDivisors.ne_zero hg
    have hYg_ne : MvPolynomial.aeval Y g ≠ 0 := fun h0 => hg_ne (hY_inj (by rw [h0, map_zero]))
    have hιYg : ιxt (MvPolynomial.aeval Y g) ≠ 0 := fun h0 => hYg_ne (IsFractionRing.injective _ _ (by rw [h0, map_zero]))
    have hpoly_chain : ∀ p : MvPolynomial (Fin q) ℂ,
        pderivKxt v (ιxt (MvPolynomial.aeval Y p)) =
          ∑ i : Fin q, φY (ιx (MvPolynomial.pderiv i p)) * pderivKxt v (ιxt (Y i)) := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C a =>
        have hC : MvPolynomial.aeval Y (MvPolynomial.C a) = MvPolynomial.C a := by simp [MvPolynomial.algebraMap_eq]
        rw [hC, pderivKxt_algebraMap, MvPolynomial.pderiv_C, map_zero]
        symm; apply Finset.sum_eq_zero; intro i _; simp [MvPolynomial.pderiv_C]
      | add p1 p2 h1 h2 =>
        rw [map_add, map_add, pderivKxt_add, h1, h2]
        simp only [map_add, add_mul, Finset.sum_add_distrib]
      | mul_X p1 a h1 =>
        rw [map_mul, MvPolynomial.aeval_X, map_mul, pderivKxt_mul, h1]
        simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, map_add, map_mul, add_mul,
          Finset.sum_add_distrib]
        have hs1 : (∑ i : Fin q, φY (ιx (MvPolynomial.pderiv i p1)) * φY (ιx (MvPolynomial.X a)) *
            pderivKxt v (ιxt (Y i))) =
            (∑ i : Fin q, φY (ιx (MvPolynomial.pderiv i p1)) * pderivKxt v (ιxt (Y i))) * ιxt (Y a) := by
          rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _
          rw [hφY_ι (MvPolynomial.X a), MvPolynomial.aeval_X]; ring
        have hs2 : (∑ i : Fin q, φY (ιx p1) *
            φY (ιx (Pi.single (M := fun _ => MvPolynomial (Fin q) ℂ) i 1 a)) *
            pderivKxt v (ιxt (Y i))) =
            ιxt (MvPolynomial.aeval Y p1) * pderivKxt v (ιxt (Y a)) := by
          rw [Finset.sum_eq_single a]
          · rw [Pi.single_eq_same, map_one, map_one, mul_one, hφY_ι]
          · intro i _ hia; rw [Pi.single_eq_of_ne (Ne.symm hia), map_zero, map_zero, mul_zero, zero_mul]
          · intro h; exact (h (Finset.mem_univ a)).elim
        rw [hs1, hs2]
    rw [map_div₀, hφY_ι, hφY_ι, pderivKxt_div_rule v _ _ hιYg, hpoly_chain f, hpoly_chain g]
    simp_rw [hpderivKx_div _ hg_ne, map_div₀, map_sub, map_mul, map_pow, hφY_ι]
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl; intro i _
    field_simp [hιYg]
  let cCoeff : Fin q → Kxt := fun i =>
    ∑ k ∈ Finset.range (P.natDegree + 1), φY (pderivKx i (P.coeff k)) * (ιxt Z) ^ k
  let Pz : Kxt := (P.derivative.map φY).eval (ιxt Z)
  have hL_chain : ∀ v : Option (Fin q),
      pderivKxt v L = (∑ i : Fin q, cCoeff i * pderivKxt v (ιxt (Y i))) + Pz * pderivKxt v (ιxt Z) := by
    intro v
    have hL_sum : L = ∑ k ∈ Finset.range (P.natDegree + 1), φY (P.coeff k) * (ιxt Z) ^ k := by
      dsimp only [L]
      rw [Polynomial.eval_eq_sum_range' (n := P.natDegree + 1)
        (Nat.lt_succ_of_le Polynomial.natDegree_map_le)]
      apply Finset.sum_congr rfl; intro k _; simp [Polynomial.coeff_map]
    rw [hL_sum, pderivKxt_sum]
    have hterm : ∀ k ∈ Finset.range (P.natDegree + 1),
        pderivKxt v (φY (P.coeff k) * (ιxt Z) ^ k) =
          (∑ i : Fin q, φY (pderivKx i (P.coeff k)) * (ιxt Z) ^ k * pderivKxt v (ιxt (Y i))) +
          (φY (P.coeff k) * (k : Kxt) * (ιxt Z) ^ (k - 1)) * pderivKxt v (ιxt Z) := by
      intro k _
      rw [pderivKxt_mul, hpderiv_φY, pderivKxt_pow, Finset.sum_mul]
      congr 1
      · apply Finset.sum_congr rfl; intro i _; ring
      · ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      dsimp only [cCoeff]; rw [Finset.sum_mul]
    · rw [← Finset.sum_mul]
      congr 1
      -- Match `∑ k ≤ deg, φY(P.coeff k) * k * Z^(k-1)` with `Pz = (P.derivative.map φY).eval (ιxt Z)`!
      dsimp only [Pz]
      rw [Polynomial.eval_eq_sum_range' (n := P.natDegree)
        (Nat.lt_of_le_of_lt Polynomial.natDegree_map_le
          (Polynomial.natDegree_derivative_lt (by omega : P.natDegree ≠ 0)))]
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, Nat.add_sub_cancel]
      apply Finset.sum_congr rfl; intro k _
      rw [Polynomial.coeff_map φY, Polynomial.coeff_derivative, map_mul φY, map_add φY, map_natCast φY, map_one φY]
      push_cast; ring
  -- Build the `(q + 1) × (q + 1)` Jacobian matrix `J_YL` and compute its determinant!
  let J_F' : Matrix (Fin (q + 1)) (Fin (q + 1)) Kxt :=
    ((polyJacobian F').submatrix id (finOptionEquiv q).symm).map ιxt
  let J_YL : Matrix (Fin (q + 1)) (Fin (q + 1)) Kxt :=
    J_F'.updateRow (Fin.last q) (fun j => pderivKxt ((finOptionEquiv q).symm j) L)
  have hJ_YL_det : J_YL.det = Pz * ιxt (polyJacobianDet F') := by
    have hrow : (fun j : Fin (q + 1) => pderivKxt ((finOptionEquiv q).symm j) L) =
        (∑ i : Fin q, cCoeff i • J_F' i.castSucc) + Pz • J_F' (Fin.last q) := by
      funext j
      rw [hL_chain, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      congr 1
      · apply Finset.sum_congr rfl; intro i _
        change cCoeff i * pderivKxt ((finOptionEquiv q).symm j) (algebraMap _ _ (Y i)) =
          cCoeff i * algebraMap _ _ (MvPolynomial.pderiv ((finOptionEquiv q).symm j) (Y i))
        rw [pderivKxt_algebraMap]
      · change Pz * pderivKxt ((finOptionEquiv q).symm j) (algebraMap _ _ Z) =
          Pz * algebraMap _ _ (MvPolynomial.pderiv ((finOptionEquiv q).symm j) Z)
        rw [pderivKxt_algebraMap]
    rw [show J_YL = J_F'.updateRow (Fin.last q) ((∑ i : Fin q, cCoeff i • J_F' i.castSucc) +
        Pz • J_F' (Fin.last q)) by rw [← hrow],
      Matrix.det_updateRow_add]
    have hsum0 : ∀ s : Finset (Fin q),
        (J_F'.updateRow (Fin.last q) (∑ i ∈ s, cCoeff i • J_F' i.castSucc)).det = 0 := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty]
        exact Matrix.det_eq_zero_of_row_eq_zero (Fin.last q) (by simp)
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Matrix.det_updateRow_add, ih, add_zero,
          Matrix.det_updateRow_smul,
          Matrix.det_zero_of_row_eq (Fin.castSucc_ne_last a).symm
            (by simp [Matrix.updateRow_apply, (Fin.castSucc_ne_last a).symm]),
          mul_zero]
    rw [hsum0 Finset.univ, zero_add, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]
    congr 1
    change (ιxt.mapMatrix ((polyJacobian F').submatrix id (finOptionEquiv q).symm)).det = _
    rw [← RingHom.map_det, polyJacobianDet]
  -- Compute `ordT` of `J_YL.det` both ways -> `r + 1 ≤ d`!
  have hPz_ge : Pz = 0 ∨ 0 ≤ ordT Pz := (heval0_polyY P.derivative).1
  have hPz_ev : eval0 Pz = (P.derivative.map φ0).eval (ιx Z0) := (heval0_polyY P.derivative).2
  have hPz_ne : Pz ≠ 0 := by
    intro h0; rw [h0, show eval0 (0 : Kxt) = 0 by simp [eval0]] at hPz_ev; exact hPz_eval0_ne hPz_ev.symm
  have hPz_ord : ordT Pz = 0 := by
    have hge := hPz_ge.resolve_left hPz_ne
    have hnot : ¬ (0 < ordT Pz) := by
      rw [← eval0_eq_zero_iff hPz_ne hge, hPz_ev]; exact hPz_eval0_ne
    omega
  have hF'_det_ord : (r : ℤ) ≤ ordT (ιxt (polyJacobianDet F')) := by
    have hιne : ιxt (polyJacobianDet F') ≠ 0 := fun h => hF'_det_ne (IsFractionRing.injective _ _ (by rw [h, map_zero]))
    rw [ordT_algebraMap hF'_det_ne]
    obtain ⟨w, hw⟩ := hF'_t_dvd
    have hpf : toPolyT (polyJacobianDet F') ≠ 0 := fun h => hF'_det_ne (toPolyT_injective (by rw [h, map_zero]))
    have hdvd : Polynomial.X ^ r ∣ toPolyT (polyJacobianDet F') :=
      ⟨toPolyT w, by rw [hw, map_mul, map_pow, toPolyT_X_none]⟩
    exact_mod_cast (pow_X_dvd_iff_le_ordPoly hpf r).mp hdvd
  have hJ_YL_det_ne : J_YL.det ≠ 0 := by
    rw [hJ_YL_det]
    exact mul_ne_zero hPz_ne (fun h => hF'_det_ne (IsFractionRing.injective _ _ (by rw [h, map_zero])))
  have hr_le_ordJ : (r : ℤ) ≤ ordT J_YL.det := by
    rw [hJ_YL_det, ordT_mul hPz_ne (fun h => hF'_det_ne (IsFractionRing.injective _ _ (by rw [h, map_zero]))),
      hPz_ord, zero_add]
    exact hF'_det_ord
  -- Expand `J_YL.det` along `Fin.last q` to prove `ordT J_YL.det = d - 1`!
  have hord_J_eq : ordT J_YL.det = (d : ℤ) - 1 := by
    rw [Matrix.det_succ_row J_YL (Fin.last q), Fin.sum_univ_castSucc]
    let lastTerm : Kxt := (-1 : Kxt) ^ ((Fin.last q).val + (Fin.last q).val) *
      J_YL (Fin.last q) (Fin.last q) *
      (J_YL.submatrix (Fin.last q).succAbove (Fin.last q).succAbove).det
    let initSum : Kxt := ∑ j : Fin q,
      (-1 : Kxt) ^ ((Fin.last q).val + j.castSucc.val) *
      J_YL (Fin.last q) j.castSucc *
      (J_YL.submatrix (Fin.last q).succAbove j.castSucc.succAbove).det
    change ordT (initSum + lastTerm) = (d : ℤ) - 1
    -- Compute `lastTerm ≠ 0` and `ordT lastTerm = d - 1`
    have hsign_last : (-1 : Kxt) ^ ((Fin.last q).val + (Fin.last q).val) = 1 := by
      simp only [Fin.val_last, ← two_mul, pow_mul]; norm_num
    have hEntry_last : J_YL (Fin.last q) (Fin.last q) = pderivKxt none L := by
      simp [J_YL, Matrix.updateRow_self, finOptionEquiv]
    have hCof_last : (J_YL.submatrix (Fin.last q).succAbove (Fin.last q).succAbove).det =
        ιxt (Matrix.of fun i j : Fin q => MvPolynomial.pderiv (some j) (Y i)).det := by
      have hsub : J_YL.submatrix (Fin.last q).succAbove (Fin.last q).succAbove =
          ιxt.mapMatrix (Matrix.of fun i j : Fin q => MvPolynomial.pderiv (some j) (Y i)) := by
        apply Matrix.ext; intro a b
        simp [J_YL, J_F', Matrix.submatrix_apply, Matrix.updateRow_apply, Fin.succAbove_last,
          Fin.castSucc_ne_last, polyJacobian, finOptionEquiv, Y]
      rw [hsub, ← RingHom.map_det]
    have hCof_ev : eval0 (ιxt (Matrix.of fun i j : Fin q => MvPolynomial.pderiv (some j) (Y i)).det) =
        ιx (Matrix.of fun i j : Fin q => MvPolynomial.pderiv j (Y0 i)).det := by
      rw [eval0_algebraMap]
      have hspec_pd : ∀ (j : Fin q) (p : MvPolynomial (Option (Fin q)) ℂ),
          specializeZero (MvPolynomial.pderiv (some j) p) = MvPolynomial.pderiv j (specializeZero p) := by
        intro j p
        induction p using MvPolynomial.induction_on with
        | C a => simp [specializeZero, MvPolynomial.pderiv_C]
        | add p1 p2 h1 h2 => rw [map_add, specializeZero_add, specializeZero_add, map_add, h1, h2]
        | mul_X p1 v h1 =>
          rw [MvPolynomial.pderiv_mul, specializeZero_add, specializeZero_mul, specializeZero_mul,
            specializeZero_mul, MvPolynomial.pderiv_mul, h1]
          cases v with
          | none =>
            have hX0 : specializeZero (MvPolynomial.X (none : Option (Fin q)) :
                MvPolynomial (Option (Fin q)) ℂ) = 0 := by simp [specializeZero]
            have hpd0 : MvPolynomial.pderiv (some j) (MvPolynomial.X (none : Option (Fin q)) :
                MvPolynomial (Option (Fin q)) ℂ) = 0 := by
              rw [MvPolynomial.pderiv_X]
              exact Pi.single_eq_of_ne (M := fun _ : Option (Fin q) => MvPolynomial (Option (Fin q)) ℂ)
                (Option.some_ne_none j).symm (1 : MvPolynomial (Option (Fin q)) ℂ)
            simp [hX0, hpd0, specializeZero]
          | some k =>
            have hXk : specializeZero (MvPolynomial.X (some k : Option (Fin q)) :
                MvPolynomial (Option (Fin q)) ℂ) = (MvPolynomial.X k : MvPolynomial (Fin q) ℂ) := by
              simp [specializeZero]
            rw [hXk, MvPolynomial.pderiv_X, MvPolynomial.pderiv_X]
            by_cases hkj : k = j
            · subst hkj; simp [specializeZero]
            · have h1 : Pi.single (M := fun _ : Fin q => MvPolynomial (Fin q) ℂ) j
                  (1 : MvPolynomial (Fin q) ℂ) k = 0 :=
                Pi.single_eq_of_ne hkj _
              have h2 : Pi.single (M := fun _ : Option (Fin q) => MvPolynomial (Option (Fin q)) ℂ)
                  (some j) (1 : MvPolynomial (Option (Fin q)) ℂ) (some k) = 0 :=
                Pi.single_eq_of_ne (fun h : some k = some j => hkj (Option.some.inj h)) _
              simp [h1, h2, specializeZero]
      have hmat : ((MvPolynomial.eval₂Hom MvPolynomial.C (Option.elim' 0 MvPolynomial.X)).mapMatrix
          (Matrix.of fun i j : Fin q => MvPolynomial.pderiv (some j) (Y i))) =
          Matrix.of fun i j : Fin q => MvPolynomial.pderiv j (Y0 i) := by
        apply Matrix.ext; intro a b; exact hspec_pd b (Y a)
      change ιx ((MvPolynomial.eval₂Hom MvPolynomial.C (Option.elim' 0 MvPolynomial.X)) _) = _
      rw [RingHom.map_det, hmat]
    have hCof_ne : (J_YL.submatrix (Fin.last q).succAbove (Fin.last q).succAbove).det ≠ 0 := by
      rw [hCof_last]; intro h0
      rw [h0, show eval0 (0 : Kxt) = 0 by simp [eval0]] at hCof_ev
      exact hY0_det (IsFractionRing.injective _ _ (by rw [← hCof_ev, map_zero]))
    have hCof_ord : ordT (J_YL.submatrix (Fin.last q).succAbove (Fin.last q).succAbove).det = 0 := by
      rw [hCof_last]
      have hdetP_ne : (Matrix.of fun i j : Fin q => MvPolynomial.pderiv (some j) (Y i)).det ≠ 0 := by
        intro h0; rw [h0, map_zero] at hCof_last; exact hCof_ne hCof_last
      have hge : 0 ≤ ordT (ιxt (Matrix.of fun i j : Fin q => MvPolynomial.pderiv (some j) (Y i)).det) := by
        rw [ordT_algebraMap hdetP_ne]; exact Int.natCast_nonneg _
      have hnot : ¬ (0 < ordT (ιxt (Matrix.of fun i j : Fin q => MvPolynomial.pderiv (some j) (Y i)).det)) := by
        rw [← eval0_eq_zero_iff (by rw [← hCof_last]; exact hCof_ne) hge, hCof_ev]
        exact fun h0 => hY0_det (IsFractionRing.injective _ _ (by rw [h0, map_zero]))
      omega
    have hdt := ordT_pderiv_none_of_pos hL_ne hL_pos
    have hlast_ne : lastTerm ≠ 0 := by
      dsimp only [lastTerm]; rw [hsign_last, one_mul, hEntry_last]
      exact mul_ne_zero hdt.1 hCof_ne
    have hlast_ord : ordT lastTerm = (d : ℤ) - 1 := by
      dsimp only [lastTerm]; rw [hsign_last, one_mul, hEntry_last, ordT_mul hdt.1 hCof_ne,
        hdt.2, hCof_ord, add_zero, ← hd_eq]
    -- Show every term in `initSum` is `0` or has `ordT ≥ d`!
    have hinit_ge : initSum = 0 ∨ (d : ℤ) ≤ ordT initSum := by
      have hterm_ge : ∀ j : Fin q,
          ((-1 : Kxt) ^ ((Fin.last q).val + j.castSucc.val) *
            J_YL (Fin.last q) j.castSucc *
            (J_YL.submatrix (Fin.last q).succAbove j.castSucc.succAbove).det) = 0 ∨
          (d : ℤ) ≤ ordT ((-1 : Kxt) ^ ((Fin.last q).val + j.castSucc.val) *
            J_YL (Fin.last q) j.castSucc *
            (J_YL.submatrix (Fin.last q).succAbove j.castSucc.succAbove).det) := by
        intro j
        have hEnt : J_YL (Fin.last q) j.castSucc = pderivKxt (some j) L := by
          simp [J_YL, Matrix.updateRow_self, finOptionEquiv]
        by_cases hpd0 : pderivKxt (some j) L = 0
        · left; rw [hEnt, hpd0, mul_zero, zero_mul]
        have hCof_poly : ∃ p : MvPolynomial (Option (Fin q)) ℂ,
            (J_YL.submatrix (Fin.last q).succAbove j.castSucc.succAbove).det = ιxt p := by
          let Mpoly : Matrix (Fin q) (Fin q) (MvPolynomial (Option (Fin q)) ℂ) :=
            ((polyJacobian F').submatrix id (finOptionEquiv q).symm).submatrix
              (Fin.last q).succAbove j.castSucc.succAbove
          refine ⟨Mpoly.det, ?_⟩
          have hsub : J_YL.submatrix (Fin.last q).succAbove j.castSucc.succAbove = ιxt.mapMatrix Mpoly := by
            apply Matrix.ext; intro a b
            simp [J_YL, J_F', Mpoly, Matrix.submatrix_apply, Matrix.updateRow_apply,
              Fin.succAbove_last, Fin.castSucc_ne_last]
          rw [hsub, ← RingHom.map_det]
        obtain ⟨pCof, hpCof⟩ := hCof_poly
        by_cases hp0 : pCof = 0
        · left; rw [hpCof, hp0, map_zero, mul_zero]
        right
        have hsign_ne : (-1 : Kxt) ^ ((Fin.last q).val + j.castSucc.val) ≠ 0 :=
          pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
        have hneg1_ord : ordT (-1 : Kxt) = 0 := by
          have h1 : ordT ((-1 : Kxt) * (-1 : Kxt)) = 0 := by
            have hmul1 : (-1 : Kxt) * (-1 : Kxt) = ιxt 1 := by rw [map_one]; ring
            rw [hmul1, ordT_algebraMap one_ne_zero]; simp [ordPoly_one]
          rw [ordT_mul (neg_ne_zero.mpr one_ne_zero) (neg_ne_zero.mpr one_ne_zero)] at h1
          omega
        have hsign_ord : ordT ((-1 : Kxt) ^ ((Fin.last q).val + j.castSucc.val)) = 0 := by
          rw [← zpow_natCast, ordT_zpow (neg_ne_zero.mpr one_ne_zero), hneg1_ord, mul_zero]
        have hιp : ιxt pCof ≠ 0 := fun h => hp0 (IsFractionRing.injective _ _ (by rw [h, map_zero]))
        rw [hEnt, hpCof, ordT_mul (mul_ne_zero hsign_ne hpd0) hιp, ordT_mul hsign_ne hpd0,
          hsign_ord, zero_add, ordT_algebraMap hp0]
        have h1 := ordT_pderiv_some_ge_clean j hL_ne hpd0
        rw [← hd_eq] at h1
        have h2 : (0 : ℤ) ≤ (ordPoly (toPolyT pCof) : ℤ) := Int.natCast_nonneg _
        omega
      -- Induction on `Finset.univ`
      have hgen : ∀ s : Finset (Fin q),
          (∑ j ∈ s, (-1 : Kxt) ^ ((Fin.last q).val + j.castSucc.val) *
            J_YL (Fin.last q) j.castSucc *
            (J_YL.submatrix (Fin.last q).succAbove j.castSucc.succAbove).det) = 0 ∨
          (d : ℤ) ≤ ordT (∑ j ∈ s, (-1 : Kxt) ^ ((Fin.last q).val + j.castSucc.val) *
            J_YL (Fin.last q) j.castSucc *
            (J_YL.submatrix (Fin.last q).succAbove j.castSucc.succAbove).det) := by
        intro s
        induction s using Finset.induction_on with
        | empty => left; simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha]
          by_cases h1 : ((-1 : Kxt) ^ ((Fin.last q).val + a.castSucc.val) *
              J_YL (Fin.last q) a.castSucc *
              (J_YL.submatrix (Fin.last q).succAbove a.castSucc.succAbove).det) = 0
          · rw [h1, zero_add]; exact ih
          by_cases h2 : (∑ j ∈ s, (-1 : Kxt) ^ ((Fin.last q).val + j.castSucc.val) *
              J_YL (Fin.last q) j.castSucc *
              (J_YL.submatrix (Fin.last q).succAbove j.castSucc.succAbove).det) = 0
          · rw [h2, add_zero]; exact hterm_ge a
          by_cases h3 : ((-1 : Kxt) ^ ((Fin.last q).val + a.castSucc.val) *
              J_YL (Fin.last q) a.castSucc *
              (J_YL.submatrix (Fin.last q).succAbove a.castSucc.succAbove).det) +
              (∑ j ∈ s, (-1 : Kxt) ^ ((Fin.last q).val + j.castSucc.val) *
              J_YL (Fin.last q) j.castSucc *
              (J_YL.submatrix (Fin.last q).succAbove j.castSucc.succAbove).det) = 0
          · exact Or.inl h3
          right
          exact le_trans (le_min ((hterm_ge a).resolve_left h1) (ih.resolve_left h2))
            (ordT_add_ge_min h1 h2 h3)
      exact hgen Finset.univ
    rcases hinit_ge with h0 | hge
    · rw [h0, zero_add, hlast_ord]
    · by_cases hi0 : initSum = 0
      · rw [hi0, zero_add, hlast_ord]
      · rw [add_comm, (ordT_add_eq_of_lt hlast_ne hi0 (by omega)).2, hlast_ord]
  have hr1_le_d : r + 1 ≤ d := by omega
  -- 5. Structure of nonzero elements of `KF`: `ordT u = m * d` and `eval0 (u * L^(-m)) ∈ KG \ {0}`!
  have hKF_struct : ∀ u : Kxt, u ∈ KF → u ≠ 0 →
      ∃ m : ℤ, ordT u = m * (d : ℤ) ∧ eval0 (u * L ^ (-m)) ∈ KG ∧ eval0 (u * L ^ (-m)) ≠ 0 := by
    -- Every element of `KF` is `(A.map φY).eval (ιxt Z) / (B.map φY).eval (ιxt Z)` for `A, B : Polynomial Kx`, `B ≠ 0`!
    let evalYZ : Polynomial Kx →+* Kxt := Polynomial.eval₂RingHom φY (ιxt Z)
    have hevalYZ_eq : ∀ A : Polynomial Kx, evalYZ A = (A.map φY).eval (ιxt Z) := fun A => by
      simp [evalYZ, Polynomial.eval_map]
    let rngYZ : IntermediateField ℂ Kxt :=
      { carrier := {x | ∃ A B : Polynomial Kx, B ≠ 0 ∧ x = evalYZ A / evalYZ B}
        mul_mem' := by
          rintro _ _ ⟨A1, B1, hB1, rfl⟩ ⟨A2, B2, hB2, rfl⟩
          exact ⟨A1 * A2, B1 * B2, mul_ne_zero hB1 hB2, by rw [map_mul, map_mul, div_mul_div_comm]⟩
        one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
        add_mem' := by
          rintro _ _ ⟨A1, B1, hB1, rfl⟩ ⟨A2, B2, hB2, rfl⟩
          have heB1 : evalYZ B1 ≠ 0 := fun h => hB1 (hpolyY_inj B1 (by rwa [← hevalYZ_eq]))
          have heB2 : evalYZ B2 ≠ 0 := fun h => hB2 (hpolyY_inj B2 (by rwa [← hevalYZ_eq]))
          exact ⟨A1 * B2 + A2 * B1, B1 * B2, mul_ne_zero hB1 hB2, by
            rw [map_add, map_mul, map_mul, map_mul, div_add_div _ _ heB1 heB2, mul_comm (evalYZ B1) (evalYZ A2)]⟩
        zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
        inv_mem' := by
          rintro _ ⟨A, B, hB, rfl⟩
          by_cases hA : A = 0
          · subst hA; exact ⟨0, 1, one_ne_zero, by simp⟩
          · exact ⟨B, A, hA, by rw [inv_div]⟩
        algebraMap_mem' := fun c => ⟨Polynomial.C (algebraMap ℂ Kx c), 1, one_ne_zero, by
          simp only [evalYZ, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, map_one, div_one]
          symm
          change φY (ιx (MvPolynomial.C c)) = ιxt (MvPolynomial.C c)
          rw [hφY_ι]; simp [MvPolynomial.algebraMap_eq]⟩ }
    have hKF_le_rng : KF ≤ rngYZ := by
      simp only [KF, hKF_eq, generatedSubfield, IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      refine Fin.lastCases ?_ ?_ i
      · exact ⟨Polynomial.X, 1, one_ne_zero, by
          change ιxt Z = Polynomial.eval₂ φY (ιxt Z) Polynomial.X / Polynomial.eval₂ φY (ιxt Z) 1
          simp⟩
      · intro a
        exact ⟨Polynomial.C (ιx (MvPolynomial.X a)), 1, one_ne_zero, by
          change ιxt (Y a) = Polynomial.eval₂ φY (ιxt Z) (Polynomial.C (ιx (MvPolynomial.X a))) /
            Polynomial.eval₂ φY (ιxt Z) 1
          simp [hφY_ι]⟩
    -- Factor out powers of `P` from any nonzero `A : Polynomial Kx`!
    have hfactor_P : ∀ A : Polynomial Kx, A ≠ 0 →
        ∃ (m : ℕ) (A₀ : Polynomial Kx), A = P ^ m * A₀ ∧ ¬ (P ∣ A₀) := by
      intro A
      suffices h : ∀ n : ℕ, ∀ B : Polynomial Kx, B.natDegree ≤ n → B ≠ 0 →
          ∃ (m : ℕ) (B₀ : Polynomial Kx), B = P ^ m * B₀ ∧ ¬ (P ∣ B₀) from
        h A.natDegree A le_rfl
      intro n
      induction n with
      | zero =>
        intro B hdeg hB
        refine ⟨0, B, by simp, ?_⟩
        intro hdvd
        have hle := Polynomial.natDegree_le_of_dvd hdvd hB
        omega
      | succ n ih =>
        intro B hdeg hB
        by_cases hdvd : P ∣ B
        · obtain ⟨Q, rfl⟩ := hdvd
          have hQ_ne : Q ≠ 0 := right_ne_zero_of_mul hB
          have hQ_deg : Q.natDegree ≤ n := by
            have h1 := Polynomial.natDegree_mul hP_ne hQ_ne
            omega
          obtain ⟨m, Q₀, hQ_eq, hnot⟩ := ih Q hQ_deg hQ_ne
          exact ⟨m + 1, Q₀, by rw [hQ_eq, pow_succ']; ring, hnot⟩
        · exact ⟨0, B, by simp, hdvd⟩
    -- If `¬ (P ∣ A₀)`, then `eval0 (evalYZ A₀) ∈ KG \ {0}` and `ordT (evalYZ A₀) = 0`!
    have hcoprime_P : ∀ A₀ : Polynomial Kx, ¬ (P ∣ A₀) →
        evalYZ A₀ ≠ 0 ∧ ordT (evalYZ A₀) = 0 ∧ eval0 (evalYZ A₀) ∈ KG ∧ eval0 (evalYZ A₀) ≠ 0 := by
      intro A₀ hnot
      have hA0_ne : A₀ ≠ 0 := fun h0 => hnot (h0 ▸ dvd_zero P)
      have hev_ne : (A₀.map φ0).eval (ιx Z0) ≠ 0 := by
        intro h0
        apply hnot
        have haeval0 : Polynomial.aeval (ιx Z0) (A₀.map eY0.toRingHom) = 0 := by
          rw [Polynomial.aeval_def, Polynomial.eval₂_map]
          have hcomp : (algebraMap KY0 Kx).comp eY0.toRingHom = φ0 := by ext x; rfl
          rw [hcomp, ← Polynomial.eval_map]; exact h0
        obtain ⟨Q, hQ⟩ := minpoly.dvd KY0 (ιx Z0) haeval0
        refine ⟨Q.map eY0.symm.toRingHom, ?_⟩
        have hback := congrArg (Polynomial.map eY0.symm.toRingHom) hQ
        rw [Polynomial.map_map, Polynomial.map_mul] at hback
        have hid : eY0.symm.toRingHom.comp eY0.toRingHom = RingHom.id Kx := by ext x; simp
        rw [hid, Polynomial.map_id] at hback
        exact hback
      have hev_mem : (A₀.map φ0).eval (ιx Z0) ∈ KG := by
        rw [Polynomial.eval_eq_sum_range' (n := A₀.natDegree + 1)
          (Nat.lt_succ_of_le Polynomial.natDegree_map_le)]
        apply sum_mem; intro k _
        rw [Polynomial.coeff_map]
        have hKY0_le : KY0 ≤ KG := by
          simp only [KY0, hKG_eq, generatedSubfield, IntermediateField.adjoin_le_iff]
          rintro _ ⟨a, rfl⟩; exact IntermediateField.subset_adjoin ℂ _ ⟨a.castSucc, rfl⟩
        refine mul_mem (hKY0_le (hφ0_mem_KY0 (A₀.coeff k))) (pow_mem ?_ k)
        rw [hKG_eq]; exact IntermediateField.subset_adjoin ℂ _ ⟨Fin.last q, rfl⟩
      have hev_eq : eval0 (evalYZ A₀) = (A₀.map φ0).eval (ιx Z0) := by
        rw [hevalYZ_eq]; exact (heval0_polyY A₀).2
      have hge := (heval0_polyY A₀).1
      rw [← hevalYZ_eq] at hge
      have hne : evalYZ A₀ ≠ 0 := fun h0 => by
        rw [h0, show eval0 (0 : Kxt) = 0 by simp [eval0]] at hev_eq; exact hev_ne hev_eq.symm
      have hord0 : ordT (evalYZ A₀) = 0 := by
        have h1 := hge.resolve_left hne
        have hnot_pos : ¬ (0 < ordT (evalYZ A₀)) := by
          rw [← eval0_eq_zero_iff hne h1, hev_eq]; exact hev_ne
        omega
      exact ⟨hne, hord0, hev_eq ▸ hev_mem, hev_eq ▸ hev_ne⟩
    intro u hu_mem hu_ne
    obtain ⟨A, B, hB_ne, rfl⟩ := hKF_le_rng hu_mem
    have hA_ne : A ≠ 0 := fun h0 => hu_ne (by simp [h0])
    obtain ⟨m1, A₀, rfl, hnotA⟩ := hfactor_P A hA_ne
    obtain ⟨m2, B₀, rfl, hnotB⟩ := hfactor_P B hB_ne
    obtain ⟨hA0_ne, hA0_ord, hA0_mem, hA0_ev⟩ := hcoprime_P A₀ hnotA
    obtain ⟨hB0_ne, hB0_ord, hB0_mem, hB0_ev⟩ := hcoprime_P B₀ hnotB
    have hevP : evalYZ P = L := hevalYZ_eq P
    let m : ℤ := (m1 : ℤ) - (m2 : ℤ)
    have hratio : evalYZ (P ^ m1 * A₀) / evalYZ (P ^ m2 * B₀) = L ^ m * (evalYZ A₀ / evalYZ B₀) := by
      rw [map_mul, map_mul, map_pow, map_pow, hevP]
      have hLm : L ^ m = L ^ m1 / L ^ m2 := by
        dsimp only [m]; rw [zpow_sub₀ hL_ne, zpow_natCast, zpow_natCast]
      rw [hLm, div_mul_div_comm]
    have hquot_ne : evalYZ A₀ / evalYZ B₀ ≠ 0 := div_ne_zero hA0_ne hB0_ne
    have hquot_ord : ordT (evalYZ A₀ / evalYZ B₀) = 0 := by
      rw [div_eq_mul_inv, ordT_mul hA0_ne (inv_ne_zero hB0_ne), ordT_inv hB0_ne, hA0_ord, hB0_ord]
      ring
    have hquot_ev : eval0 (evalYZ A₀ / evalYZ B₀) = eval0 (evalYZ A₀) / eval0 (evalYZ B₀) := by
      have h1 := eval0_mul (u := evalYZ A₀ / evalYZ B₀) (v := evalYZ B₀)
        (Or.inr (by rw [hquot_ord])) (Or.inr (by rw [hB0_ord]))
      rw [div_mul_cancel₀ _ hB0_ne] at h1
      exact eq_div_of_mul_eq hB0_ev h1.symm
    refine ⟨m, ?_, ?_, ?_⟩
    · rw [hratio, ordT_mul (zpow_ne_zero m hL_ne) hquot_ne, ordT_zpow hL_ne m, ← hd_eq, hquot_ord, add_zero]
    · have hcancel : evalYZ (P ^ m1 * A₀) / evalYZ (P ^ m2 * B₀) * L ^ (-m) = evalYZ A₀ / evalYZ B₀ := by
        rw [hratio, mul_right_comm, ← zpow_add₀ hL_ne, add_neg_cancel, zpow_zero, one_mul]
      rw [hcancel, hquot_ev]; exact div_mem hA0_mem hB0_mem
    · have hcancel : evalYZ (P ^ m1 * A₀) / evalYZ (P ^ m2 * B₀) * L ^ (-m) = evalYZ A₀ / evalYZ B₀ := by
        rw [hratio, mul_right_comm, ← zpow_add₀ hL_ne, add_neg_cancel, zpow_zero, one_mul]
      rw [hcancel, hquot_ev]; exact div_ne_zero hA0_ev hB0_ev
  -- 6. Linear independence of `{t^j * embX (h i) | i : Fin b, j : Fin d}` over `KF`!
  let b := Module.finrank KG Kx
  let h : Module.Basis (Fin b) KG Kx := Module.finBasis KG Kx
  let t : Kxt := ιxt (MvPolynomial.X none)
  have ht_ne : t ≠ 0 := fun h0 =>
    MvPolynomial.X_ne_zero (none : Option (Fin q))
      (IsFractionRing.injective (MvPolynomial (Option (Fin q)) ℂ) Kxt (by simpa [t, ιxt] using h0))
  have ht_ord : ordT t = 1 := by
    rw [ordT_algebraMap (MvPolynomial.X_ne_zero none), toPolyT_X_none]
    have h1 : ordPoly (Polynomial.X : Polynomial Kx) = 1 := by
      apply le_antisymm
      · by_contra hgt; push_neg at hgt
        obtain ⟨w, hw⟩ := (pow_X_dvd_iff_le_ordPoly Polynomial.X_ne_zero 2).mpr hgt
        have hc1 := congrArg (fun f : Polynomial Kx => f.coeff 1) hw
        rw [Polynomial.coeff_X_one, Polynomial.coeff_X_pow_mul'] at hc1
        simp at hc1
      · exact (pow_X_dvd_iff_le_ordPoly Polynomial.X_ne_zero 1).mp (by simp)
    simp [h1]
  let fam : Fin b × Fin d → Kxt := fun p => t ^ p.2.val * embX (h p.1)
  have hfam_ind : LinearIndependent KF fam := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hnot_zero
    push_neg at hnot_zero
    -- Group sum by `j : Fin d`: `S j := ∑ i : Fin b, (c (i, j) : Kxt) * embX (h i)`
    let S : Fin d → Kxt := fun j => ∑ i : Fin b, (c (i, j) : Kxt) * embX (h i)
    have hsum_j : ∑ j : Fin d, t ^ j.val * S j = 0 := by
      have h1 : ∑ p : Fin b × Fin d, (c p : Kxt) * fam p = ∑ j : Fin d, t ^ j.val * S j := by
        rw [Fintype.sum_prod_type_right]
        apply Finset.sum_congr rfl; intro j _
        simp only [S, fam]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _; ring
      rw [← h1]
      simp only [Algebra.smul_def] at hc
      exact hc
    -- For every `j : Fin d`, if `∃ i, c (i, j) ≠ 0`, then `S j ≠ 0` and `∃ m, ordT (S j) = m * d`!
    have hSj_prop : ∀ j : Fin d, (∃ i : Fin b, c (i, j) ≠ 0) →
        S j ≠ 0 ∧ ∃ m : ℤ, ordT (S j) = m * (d : ℤ) := by
      intro j ⟨i0, hi0⟩
      let nz : Finset (Fin b) := Finset.univ.filter (fun i => c (i, j) ≠ 0)
      have hnz : nz.Nonempty := ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0⟩⟩
      -- For each `i ∈ nz`, pick `m_i` from `hKF_struct`!
      have hm_ex : ∀ i : Fin b, (c (i, j) : Kxt) ≠ 0 →
          ∃ m : ℤ, ordT (c (i, j) : Kxt) = m * (d : ℤ) ∧
            eval0 ((c (i, j) : Kxt) * L ^ (-m)) ∈ KG ∧ eval0 ((c (i, j) : Kxt) * L ^ (-m)) ≠ 0 :=
        fun i hi => hKF_struct (c (i, j) : Kxt) (c (i, j)).2 hi
      obtain ⟨iMin, hiMin_mem, hiMin_le⟩ := nz.exists_min_image (fun i => ordT (c (i, j) : Kxt)) hnz
      have hcMin_ne : (c (iMin, j) : Kxt) ≠ 0 := fun h0 =>
        (Finset.mem_filter.mp hiMin_mem).2 (Subtype.ext h0)
      obtain ⟨mMin, hmMin_ord, hmMin_KG, hmMin_ev⟩ := hm_ex iMin hcMin_ne
      -- Multiply `S j` by `L ^ (-mMin)`!
      let w : Fin b → Kxt := fun i => (c (i, j) : Kxt) * L ^ (-mMin)
      have hw_ge : ∀ i : Fin b, w i = 0 ∨ 0 ≤ ordT (w i) := by
        intro i
        by_cases hci : c (i, j) = 0
        · left; simp [w, hci]
        · right
          have hci_val : (c (i, j) : Kxt) ≠ 0 := fun h0 => hci (Subtype.ext h0)
          rw [ordT_mul hci_val (zpow_ne_zero _ hL_ne), ordT_zpow hL_ne (-mMin), ← hd_eq]
          have hle := hiMin_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci⟩)
          rw [hmMin_ord] at hle
          linarith
      have hw_KG : ∀ i : Fin b, eval0 (w i) ∈ KG := by
        intro i
        by_cases hci : c (i, j) = 0
        · simp [w, hci, eval0]
        · have hci_val : (c (i, j) : Kxt) ≠ 0 := fun h0 => hci (Subtype.ext h0)
          obtain ⟨mi, hmi_ord, hmi_KG, _⟩ := hm_ex i hci_val
          have hle := hiMin_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci⟩)
          rw [hmMin_ord, hmi_ord] at hle
          by_cases heq : mi = mMin
          · subst heq; exact hmi_KG
          · have hd_posZ : (0 : ℤ) < (d : ℤ) := by exact_mod_cast (by omega : 0 < d)
            have hle' : mMin ≤ mi := le_of_mul_le_mul_right hle hd_posZ
            have hlt : mMin < mi := by omega
            have hw_ne : w i ≠ 0 := mul_ne_zero hci_val (zpow_ne_zero _ hL_ne)
            have hw_pos : 0 < ordT (w i) := by
              rw [ordT_mul hci_val (zpow_ne_zero _ hL_ne), ordT_zpow hL_ne (-mMin), ← hd_eq, hmi_ord]
              have hmul_pos : (0 : ℤ) < (mi - mMin) * (d : ℤ) := mul_pos (by omega) hd_posZ
              linarith
            have h0 : eval0 (w i) = 0 := (eval0_eq_zero_iff hw_ne (le_of_lt hw_pos)).mpr hw_pos
            rw [h0]; exact zero_mem KG
      have hterm_ge : ∀ i : Fin b, w i * embX (h i) = 0 ∨ 0 ≤ ordT (w i * embX (h i)) := by
        intro i
        by_cases hwi : w i = 0
        · left; rw [hwi, zero_mul]
        have hhi : h i ≠ 0 := h.ne_zero i
        have hemb_ne : embX (h i) ≠ 0 := fun h0 => hhi (embX.injective (by rw [h0, map_zero]))
        right
        rw [ordT_mul hwi hemb_ne, (embX_ordT hhi).1, add_zero]
        exact (hw_ge i).resolve_left hwi
      have hSj_scale : S j * L ^ (-mMin) = ∑ i : Fin b, w i * embX (h i) := by
        simp only [S, w]; rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; ring
      have hev_Sj : eval0 (S j * L ^ (-mMin)) = ∑ i : Fin b, (⟨eval0 (w i), hw_KG i⟩ : KG) • h i := by
        rw [hSj_scale, eval0_sum _ _ (fun i _ => hterm_ge i)]
        apply Finset.sum_congr rfl; intro i _
        have hhi : h i ≠ 0 := h.ne_zero i
        rw [eval0_mul (hw_ge i) (Or.inr (by rw [(embX_ordT hhi).1])), (embX_ordT hhi).2]
        rfl
      have hev_Sj_ne : eval0 (S j * L ^ (-mMin)) ≠ 0 := by
        rw [hev_Sj]
        intro hlin0
        have hall0 := Fintype.linearIndependent_iff.mp h.linearIndependent _ hlin0
        have hmin0 := congrArg Subtype.val (hall0 iMin)
        exact hmMin_ev hmin0
      have hSjL_ne : S j * L ^ (-mMin) ≠ 0 := by
        intro h0; rw [h0, show eval0 (0 : Kxt) = 0 by simp [eval0]] at hev_Sj_ne; exact hev_Sj_ne rfl
      have hSj_ne : S j ≠ 0 := left_ne_zero_of_mul hSjL_ne
      have hSjL_ge : 0 ≤ ordT (S j * L ^ (-mMin)) := by
        rw [hSj_scale]
        have hgen : ∀ s : Finset (Fin b),
            (∑ i ∈ s, w i * embX (h i)) = 0 ∨ 0 ≤ ordT (∑ i ∈ s, w i * embX (h i)) := by
          intro s
          induction s using Finset.induction_on with
          | empty => left; simp
          | insert a s ha ih =>
            rw [Finset.sum_insert ha]
            by_cases h1 : w a * embX (h a) = 0
            · rw [h1, zero_add]; exact ih
            by_cases h2 : ∑ i ∈ s, w i * embX (h i) = 0
            · rw [h2, add_zero]; exact hterm_ge a
            by_cases h3 : w a * embX (h a) + ∑ i ∈ s, w i * embX (h i) = 0
            · exact Or.inl h3
            right
            exact le_trans (le_min ((hterm_ge a).resolve_left h1) (ih.resolve_left h2))
              (ordT_add_ge_min h1 h2 h3)
        exact (hgen Finset.univ).resolve_left (by rwa [← hSj_scale])
      have hSjL_ord0 : ordT (S j * L ^ (-mMin)) = 0 := by
        have hnot_pos : ¬ (0 < ordT (S j * L ^ (-mMin))) := by
          rw [← eval0_eq_zero_iff hSjL_ne hSjL_ge]; exact hev_Sj_ne
        omega
      rw [ordT_mul hSj_ne (zpow_ne_zero _ hL_ne), ordT_zpow hL_ne (-mMin), ← hd_eq] at hSjL_ord0
      exact ⟨hSj_ne, mMin, by linarith⟩
    -- Pick `j0` minimizing `ordT (t ^ j.val * S j)` among `j` with `S j ≠ 0`!
    let active : Finset (Fin d) := Finset.univ.filter (fun j => S j ≠ 0)
    have hactive_ne : active.Nonempty := by
      obtain ⟨⟨i0, j0⟩, hne0⟩ := hnot_zero
      exact ⟨j0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hSj_prop j0 ⟨i0, hne0⟩).1⟩⟩
    obtain ⟨j0, hj0_mem, hj0_min⟩ := active.exists_min_image (fun j => ordT (t ^ j.val * S j)) hactive_ne
    have hSj0_ne : S j0 ≠ 0 := (Finset.mem_filter.mp hj0_mem).2
    have hterm_j0_ne : t ^ j0.val * S j0 ≠ 0 := mul_ne_zero (pow_ne_zero _ ht_ne) hSj0_ne
    have hstrict : ∀ j ∈ active.erase j0, ordT (t ^ j0.val * S j0) < ordT (t ^ j.val * S j) := by
      intro j hj
      have hj_ne : j ≠ j0 := (Finset.mem_erase.mp hj).1
      have hj_act : j ∈ active := (Finset.mem_erase.mp hj).2
      have hSj_ne : S j ≠ 0 := (Finset.mem_filter.mp hj_act).2
      have hle := hj0_min j hj_act
      have hne_ord : ordT (t ^ j0.val * S j0) ≠ ordT (t ^ j.val * S j) := by
        have hex0 : ∃ i, c (i, j0) ≠ 0 := by
          by_contra hall; push_neg at hall
          exact hSj0_ne (Finset.sum_eq_zero (fun i _ => by simp [hall i]))
        have hex1 : ∃ i, c (i, j) ≠ 0 := by
          by_contra hall; push_neg at hall
          exact hSj_ne (Finset.sum_eq_zero (fun i _ => by simp [hall i]))
        obtain ⟨_, m0, hm0⟩ := hSj_prop j0 hex0
        obtain ⟨_, m1, hm1⟩ := hSj_prop j hex1
        have hot0 : ordT (t ^ j0.val) = (j0.val : ℤ) := by
          rw [← zpow_natCast, ordT_zpow ht_ne, ht_ord, mul_one]
        have hot1 : ordT (t ^ j.val) = (j.val : ℤ) := by
          rw [← zpow_natCast, ordT_zpow ht_ne, ht_ord, mul_one]
        rw [ordT_mul (pow_ne_zero _ ht_ne) hSj0_ne, ordT_mul (pow_ne_zero _ ht_ne) hSj_ne,
          hot0, hot1, hm0, hm1]
        intro heq
        have hmod := congrArg (fun z : ℤ => z % (d : ℤ)) heq
        simp only [Int.add_mul_emod_self_right] at hmod
        have h0 : (j0.val : ℤ) % (d : ℤ) = (j0.val : ℤ) :=
          Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast j0.isLt)
        have h1 : (j.val : ℤ) % (d : ℤ) = (j.val : ℤ) :=
          Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast j.isLt)
        rw [h0, h1] at hmod
        exact hj_ne (Fin.ext (by omega)).symm
      omega
    -- Rewrite `∑ j, t ^ j.val * S j` over `active` and split off `j0`!
    have hsum_act : ∑ j : Fin d, t ^ j.val * S j =
        t ^ j0.val * S j0 + ∑ j ∈ active.erase j0, t ^ j.val * S j := by
      rw [← Finset.sum_subset (Finset.subset_univ active) (fun j _ hj => by
        simp only [active, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
        rw [hj, mul_zero])]
      exact (Finset.add_sum_erase active (fun j => t ^ j.val * S j) hj0_mem).symm
    have hrest_gt : (∑ j ∈ active.erase j0, t ^ j.val * S j) = 0 ∨
        ordT (t ^ j0.val * S j0) < ordT (∑ j ∈ active.erase j0, t ^ j.val * S j) := by
      have hgen : ∀ s : Finset (Fin d),
          (∀ j ∈ s, ordT (t ^ j0.val * S j0) < ordT (t ^ j.val * S j)) →
          (∑ j ∈ s, t ^ j.val * S j) = 0 ∨
            ordT (t ^ j0.val * S j0) < ordT (∑ j ∈ s, t ^ j.val * S j) := by
        intro s hs
        induction s using Finset.induction_on with
        | empty => left; simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha]
          have ha_lt := hs a (Finset.mem_insert_self a s)
          have ih' := ih (fun j hj => hs j (Finset.mem_insert_of_mem hj))
          by_cases h1 : t ^ a.val * S a = 0
          · rw [h1, zero_add]; exact ih'
          by_cases h2 : ∑ j ∈ s, t ^ j.val * S j = 0
          · rw [h2, add_zero]; exact Or.inr ha_lt
          by_cases h3 : t ^ a.val * S a + ∑ j ∈ s, t ^ j.val * S j = 0
          · exact Or.inl h3
          right
          exact lt_of_lt_of_le (lt_min ha_lt (ih'.resolve_left h2)) (ordT_add_ge_min h1 h2 h3)
      exact hgen (active.erase j0) hstrict
    rw [hsum_act] at hsum_j
    rcases hrest_gt with h0 | hlt
    · rw [h0, add_zero] at hsum_j; exact hterm_j0_ne hsum_j
    · by_cases hr0 : ∑ j ∈ active.erase j0, t ^ j.val * S j = 0
      · rw [hr0, add_zero] at hsum_j; exact hterm_j0_ne hsum_j
      · exact (ordT_add_eq_of_lt hterm_j0_ne hr0 hlt).1 hsum_j
  -- Conclude `(r + 1) * b ≤ d * b ≤ finrank KF Kxt`!
  have hcard_le : Fintype.card (Fin b × Fin d) ≤ Module.finrank KF Kxt :=
    hfam_ind.fintype_card_le_finrank
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hcard_le
  calc (r + 1) * b ≤ d * b := Nat.mul_le_mul_right b hr1_le_d
    _ = b * d := mul_comm d b
    _ ≤ Module.finrank KF Kxt := hcard_le

/-- **C5:** Field-degree sufficient condition `[ℂ(x, t) : ℂ(F)] ≥ (r + 1) [ℂ(x) : ℂ(G)]`,
rational-inverse corollary (`r ≥ 1` and `ℂ(F) = ℂ(x, t)` implies `rank J_G < p - 1`), and
unidentifiability for every rank-deficient real polynomial map. -/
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
  refine ⟨fun F r hdet ht hrank => field_degree_bound_core F r hdet ht hrank, ?_, ?_⟩
  · -- Part 2: Rational-inverse corollary (5 lines from Part 1!)
    intro q F hdet ht htop
    by_contra hnot
    push_neg at hnot
    have hle : genRank (deletedPolyJacobian F) ≤ q := by
      let Kx := RatFuncField (Fin q) ℂ
      let M := (deletedPolyJacobian F).map (algebraMap (MvPolynomial (Fin q) ℂ) Kx)
      calc M.rank = Module.finrank Kx (LinearMap.range M.mulVecLin) := rfl
        _ ≤ Module.finrank Kx (Fin q → Kx) := LinearMap.finrank_range_le M.mulVecLin
        _ = q := by rw [Module.finrank_pi, Fintype.card_fin]
    have heq : genRank (deletedPolyJacobian F) = q := le_antisymm hle hnot
    have hbound := (field_degree_bound_core F 1 hdet (by simpa using ht) heq)
    haveI : Module.Finite (generatedSubfield (fun i => specializeZero (F i)))
        (RatFuncField (Fin q) ℂ) := hbound.2.1
    have hKG_pos : 0 < Module.finrank (generatedSubfield (fun i => specializeZero (F i)))
        (RatFuncField (Fin q) ℂ) :=
      Module.finrank_pos
    have hKF_one : Module.finrank (generatedSubfield F) (RatFuncField (Option (Fin q)) ℂ) = 1 := by
      have hsub : generatedSubfield F = ⊤ := htop
      let eTop : (generatedSubfield F) ≃ₗ[generatedSubfield F] RatFuncField (Option (Fin q)) ℂ :=
        { toFun := Subtype.val
          invFun := fun x => ⟨x, hsub.symm ▸ IntermediateField.mem_top⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      rw [← LinearEquiv.finrank_eq eTop, Module.finrank_self]
    have h2 := hbound.2.2
    rw [hKF_one] at h2
    omega
  · -- Part 3: Rank-deficient real polynomial unidentifiability
    intro q m G hrank
    exact realPolyMap_rank_deficient_unidentifiable G hrank

end DividingEdgeCounterexample
