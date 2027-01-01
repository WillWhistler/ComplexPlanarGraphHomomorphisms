module

public import SymPlGH.Paper.Section15StepsBundlesRenumber

/-!
# Section 15.11, group D10: renumbering the lists carries the lifts

For a renumbering `β : 𝒩_A → 𝒩_B` of the lists (`ListIso`) through which the list wire passes every string compatibly
(`RenumPasses`), with `β ⊗ 1` on every `𝒩 ⊗ T`, the products over the list algebras, the concatenations, the legs and
their caps over `𝒩_A` are carried to those over `𝒩_B`, at the place `p_B = β p_A`; so the lift of an object at `p_A`,
with its passages through the strings, is carried to a lift at `p_B` (proofs of Lemmas 15.57 and 15.59).

* `balanceWith_renum`: the product over the list algebra is carried by `β`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.TwoSorted
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Balance

variable {F : CodeFamily Bool} {N : ℕ} {sA sB : Fin N → Bool} {β : Matrix (F.Tup sB) (F.Tup sA) ℂ}
  (hβ : ListIso β) {X X' X₂ X₂' : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X'] [Fintype X₂]
  [DecidableEq X₂] [Fintype X₂'] [DecidableEq X₂']

theorem renum_mulVec_single_apply {A B : Type} [Fintype B] [DecidableEq B] (U : Matrix A B ℂ) (b : B) (a : A) :
    (U *ᵥ (Pi.single b 1 : B → ℂ)) a = U a b := by
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

include hβ in
/-- **The product over the list algebra is carried by `β`**: if `U` carries the right action `r_A` to `r_B` and `V` the
left action `l_A` to `l_B`, then `B_B (U ⊗ V) = (U ⊗ V) B_A`. -/
theorem balanceWith_renum {rA : (F.Tup sA → ℂ) → Matrix X X ℂ} {lA : (F.Tup sA → ℂ) → Matrix X' X' ℂ}
    {rB : (F.Tup sB → ℂ) → Matrix X₂ X₂ ℂ} {lB : (F.Tup sB → ℂ) → Matrix X₂' X₂' ℂ}
    (erB : ∀ η, rB η = ∑ a, η a • rB (Pi.single a 1)) (elB : ∀ η, lB η = ∑ a, η a • lB (Pi.single a 1))
    (U : Matrix X₂ X ℂ) (V : Matrix X₂' X' ℂ) (hU : ∀ η, U * rA η = rB (β *ᵥ η) * U)
    (hV : ∀ η, V * lA η = lB (β *ᵥ η) * V) :
    balanceWith sB rB lB * (U ⊗ₖ V) = (U ⊗ₖ V) * balanceWith sA rA lA := by
  have hK : ∀ a b : F.Tup sA, rB (β *ᵥ Pi.single a 1) ⊗ₖ lB (β *ᵥ Pi.single b 1) =
      ∑ p : F.Tup sB × F.Tup sB, (β p.1 a * β p.2 b) • (rB (Pi.single p.1 1) ⊗ₖ lB (Pi.single p.2 1)) := by
    intro a b
    rw [erB, elB, Fintype.sum_prod_type, ← sum_kron_const]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← const_kron_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [renum_mulVec_single_apply, renum_mulVec_single_apply, smul_kronecker, kronecker_smul, smul_smul]
  have h1 : balanceWith sB rB lB = ∑ q : F.Tup sA × F.Tup sA,
      coUnit (F.frameMul sA) (F.frameUnit sA) q • (rB (β *ᵥ Pi.single q.1 1) ⊗ₖ lB (β *ᵥ Pi.single q.2 1)) := by
    unfold balanceWith
    rw [hβ.coUnit_eq]
    simp only [hK, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Matrix.mulVec, dotProduct, Finset.sum_smul, Matrix.kroneckerMap_apply]
    refine Finset.sum_congr rfl fun q _ => ?_
    congr 1
    ring
  rw [h1, balanceWith, Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, ← mul_kronecker_mul, ← mul_kronecker_mul, ← hU, ← hV]

end Balance

section Concat

/-- `y ↦ e_c ⊗ y`, on any list algebra. -/
def insAt {F : CodeFamily Bool} {N : ℕ} (sort : Fin N → Bool) (Y : Type) [DecidableEq Y] (c : F.Tup sort) : Matrix (F.Tup sort × Y) Y ℂ :=
  Matrix.of fun p y => if p.1 = c ∧ p.2 = y then 1 else 0

theorem renum_submatrix_id_mul {m n p m' : Type} [Fintype n] (A : Matrix m n ℂ) (B : Matrix n p ℂ) (e : m' → m) :
    A.submatrix e id * B = (A * B).submatrix e id := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id]


variable {l r : ℕ} {Pr : Presentation l r} {R : ResiduePalette Pr} {F : CodeFamily Bool} {q : ℕ}
  (K : KindCharts R F q) {N : ℕ} {sA sB : Fin N → Bool} {β : Matrix (F.Tup sB) (F.Tup sA) ℂ} (hβ : ListIso β)

include hβ in
theorem adjRight_renum_single {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y) (b : F.Tup sA) :
    ∑ b' : F.Tup sB, β b' b • adjRight F sB P (Pi.single b' 1) = adjRight F sB P (β *ᵥ Pi.single b 1) := by
  rw [(isRightActionOf_adjRight (sort := sB) P).expand (β *ᵥ Pi.single b 1)]
  simp only [renum_mulVec_single_apply]

theorem renumW_append (S S' : List Bool) :
    renumW β (strType q (S ++ S')) =
      (renumW β (strType q S) ⊗ₖ (1 : Matrix (strType q S') (strType q S') ℂ)).submatrix
        (strSplit sB S S') (strSplit sA S S') := by
  ext ⟨g, s⟩ ⟨g', s'⟩
  have hs : strSplit sB S S' (g, s) = ((g, (strAppendEquiv S S' s).1), (strAppendEquiv S S' s).2) := rfl
  have hs' : strSplit sA S S' (g', s') = ((g', (strAppendEquiv S S' s').1), (strAppendEquiv S S' s').2) := rfl
  rw [Matrix.submatrix_apply, hs, hs']
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply]
  have e : s = s' ↔ (strAppendEquiv S S' s).1 = (strAppendEquiv S S' s').1 ∧
      (strAppendEquiv S S' s).2 = (strAppendEquiv S S' s').2 := by
    rw [← Prod.ext_iff, (strAppendEquiv S S').injective.eq_iff]
  by_cases h1 : (strAppendEquiv S S' s).1 = (strAppendEquiv S S' s').1 <;>
    by_cases h2 : (strAppendEquiv S S' s).2 = (strAppendEquiv S S' s').2 <;> simp_all

omit hβ in
theorem concatSplit_eq_sum (sort : Fin N → Bool) (S S' : List Bool) :
    concatSplit K sort S S' =
      ∑ c : F.Tup sort, adjRight F sort (K.strCarrier S) (Pi.single c 1) ⊗ₖ (insAt sort (strType q S') c)ᴴ := by
  ext ⟨u, s2⟩ ⟨u', ⟨c, t'⟩⟩
  rw [concatSplit_apply, Matrix.sum_apply, Finset.sum_eq_single c]
  · simp only [Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply, insAt, Matrix.of_apply]
    by_cases h : s2 = t'
    · subst h; simp
    · simp [h, Ne.symm h]
  · intro b _ hb
    simp [Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply, insAt, Ne.symm hb]
  · simp

omit hβ in
theorem insH_adj_renumW {Y : Type} [Fintype Y] [DecidableEq Y] (b' : F.Tup sB) :
    (insAt sB Y b')ᴴ * renumW β Y = ∑ b : F.Tup sA, β b' b • (insAt sA Y b)ᴴ := by
  ext y ⟨g, y'⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]
  simp only [Matrix.conjTranspose_apply, insAt, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single b' (fun x _ hx => Finset.sum_eq_zero fun z _ => by simp [hx]) (by simp)]
  rw [Finset.sum_eq_single y (fun x _ hx => by simp [hx]) (by simp)]
  rw [Finset.sum_eq_single g (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
  by_cases h : y' = y
  · subst h; simp
  · simp [h, Ne.symm h]

include hβ in
theorem concatSplit_renum (S S' : List Bool) (hS : RenumPasses β (K.strCarrier S)) :
    concatSplit K sB S S' * (renumW β (strType q S) ⊗ₖ renumW β (strType q S')) =
      (renumW β (strType q S) ⊗ₖ (1 : Matrix (strType q S') (strType q S') ℂ)) * concatSplit K sA S S' := by
  rw [concatSplit_eq_sum, concatSplit_eq_sum, Matrix.sum_mul, Matrix.mul_sum]
  have e1 : ∀ b' : F.Tup sB, (adjRight F sB (K.strCarrier S) (Pi.single b' 1) ⊗ₖ (insAt sB (strType q S') b')ᴴ) *
      (renumW β (strType q S) ⊗ₖ renumW β (strType q S')) =
      ∑ b : F.Tup sA, β b' b • ((adjRight F sB (K.strCarrier S) (Pi.single b' 1) * renumW β (strType q S)) ⊗ₖ
        (insAt sA (strType q S') b)ᴴ) := by
    intro b'
    rw [← mul_kronecker_mul, insH_adj_renumW, ← const_kron_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [kronecker_smul]
  rw [Finset.sum_congr rfl fun b' _ => e1 b', Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← mul_kronecker_mul, Matrix.one_mul, renumW_adjRight hβ (K.strCarrier S) hS, ← adjRight_renum_single hβ,
    Matrix.sum_mul, ← sum_kron_const]
  refine Finset.sum_congr rfl fun b' _ => ?_
  rw [Matrix.smul_mul, smul_kronecker]

include hβ in
/-- **The concatenation is carried by `β`**: `ε_B (W ⊗ W) = W ε_A`. -/
theorem strConcat_renum (S S' : List Bool) (hS : RenumPasses β (K.strCarrier S)) :
    strConcat K sB S S' * (renumW β (strType q S) ⊗ₖ renumW β (strType q S')) =
      renumW β (strType q (S ++ S')) * strConcat K sA S S' := by
  rw [strConcat_eq_submatrix, strConcat_eq_submatrix, renum_submatrix_id_mul, concatSplit_renum K hβ S S' hS,
    renumW_append, Matrix.submatrix_mul_equiv]

end Concat

section Legs

variable {l r : ℕ} {Pr : Presentation l r} {R : ResiduePalette Pr} {F : CodeFamily Bool} {q : ℕ}
  (K : KindCharts R F q) {N : ℕ} {sA sB : Fin N → Bool} {β : Matrix (F.Tup sB) (F.Tup sA) ℂ} (hβ : ListIso β)

include hβ in
theorem renumW_adj_adjRight {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y) (hP : RenumPasses β P)
    (η : F.Tup sB → ℂ) :
    (renumW β Y)ᴴ * adjRight F sB P η = adjRight F sA P (βᴴ *ᵥ η) * (renumW β Y)ᴴ := by
  have h := renumW_adjRight hβ P hP (βᴴ *ᵥ η)
  rw [Matrix.mulVec_mulVec, hβ.coiso, Matrix.one_mulVec] at h
  calc (renumW β Y)ᴴ * adjRight F sB P η
      = (renumW β Y)ᴴ * (adjRight F sB P η * (renumW β Y * (renumW β Y)ᴴ)) := by
        rw [renumW_coiso hβ, Matrix.mul_one]
    _ = (renumW β Y)ᴴ * (renumW β Y * adjRight F sA P (βᴴ *ᵥ η)) * (renumW β Y)ᴴ := by
        rw [h]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [← Matrix.mul_assoc, renumW_iso hβ, Matrix.one_mul]

include hβ in
theorem renumW_adj_adjLeft {Y : Type} [Fintype Y] [DecidableEq Y] (η : F.Tup sB → ℂ) :
    (renumW β Y)ᴴ * adjLeft (Y := Y) F sB η = adjLeft (Y := Y) F sA (βᴴ *ᵥ η) * (renumW β Y)ᴴ := by
  have h := renumW_adjLeft hβ (Y := Y) (βᴴ *ᵥ η)
  rw [Matrix.mulVec_mulVec, hβ.coiso, Matrix.one_mulVec] at h
  calc (renumW β Y)ᴴ * adjLeft (Y := Y) F sB η
      = (renumW β Y)ᴴ * (adjLeft (Y := Y) F sB η * (renumW β Y * (renumW β Y)ᴴ)) := by
        rw [renumW_coiso hβ, Matrix.mul_one]
    _ = (renumW β Y)ᴴ * (renumW β Y * adjLeft (Y := Y) F sA (βᴴ *ᵥ η)) * (renumW β Y)ᴴ := by
        rw [h]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [← Matrix.mul_assoc, renumW_iso hβ, Matrix.one_mul]

omit hβ in
theorem insertVec_renum {Y : Type} [Fintype Y] [DecidableEq Y] (v : Y → ℂ) :
    insertVec F sB v * β = renumW β Y * insertVec F sA v := by
  ext ⟨g, y⟩ w
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [insertVec, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Finset.sum_eq_single w (fun b _ hb => by simp [hb]) (by simp)]
  rw [Finset.sum_eq_single y (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp [mul_comm]

include hβ in
theorem cupMap_adj_renum :
    (cupMap F (q := q) sB)ᴴ * renumW β (strType q [false, true]) = β * (cupMap F (q := q) sA)ᴴ := by
  have h := insertVec_renum (F := F) (β := β) (legCupVec (q := q) [false, true] rfl)
  have h' : (cupMap F (q := q) sB)ᴴ = β * (cupMap F (q := q) sA)ᴴ * (renumW β (strType q [false, true]))ᴴ := by
    have e := congrArg Matrix.conjTranspose h
    rw [conjTranspose_mul, conjTranspose_mul] at e
    calc (cupMap F (q := q) sB)ᴴ = (β * βᴴ) * (cupMap F (q := q) sB)ᴴ := by rw [hβ.coiso, Matrix.one_mul]
      _ = β * (βᴴ * (cupMap F (q := q) sB)ᴴ) := by rw [Matrix.mul_assoc]
      _ = _ := by unfold cupMap; rw [e, Matrix.mul_assoc]
  rw [h', Matrix.mul_assoc, renumW_iso hβ, Matrix.mul_one]

include hβ in
/-- **The cap of the leg is carried by `β`**, at the place `p_B = β p_A`. -/
theorem legCap_renum (hP : ∀ T, RenumPasses β (K.strCarrier T)) (pA : F.Tup sA → ℂ) :
    legCap K sB (β *ᵥ pA) * (renumW β (strType q [false]) ⊗ₖ renumW β (strType q [true])) =
      β * legCap K sA pA := by
  unfold legCap legHs legMs
  rw [Matrix.mul_assoc, ← mul_kronecker_mul, ← renumW_adjRight hβ _ (hP [false]), ← renumW_adjLeft hβ,
    mul_kronecker_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ (strConcatTo K sB [false] [true] [false, true] rfl),
    show strConcatTo K sB [false] [true] [false, true] rfl = strConcat K sB [false] [true] from rfl,
    strConcat_renum K hβ [false] [true] (hP [false]), ← Matrix.mul_assoc, cupMap_adj_renum hβ]
  simp only [Matrix.mul_assoc]
  rfl

include hβ in
theorem padConc_renum (hP : ∀ T, RenumPasses β (K.strCarrier T)) (T : List Bool) :
    padConc K sB T * ((renumW β (strType q [true]) ⊗ₖ renumW β (strType q T)) ⊗ₖ renumW β (strType q [false])) =
      renumW β (strType q (padded T)) * padConc K sA T := by
  unfold padConc
  rw [Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul,
    show strConcatTo K sB [true] T (true :: T) rfl = strConcat K sB [true] T from rfl,
    strConcat_renum K hβ [true] T (hP [true]), ← Matrix.mul_one (renumW β (strType q [false])),
    mul_kronecker_mul, ← Matrix.mul_assoc,
    show strConcatTo K sB (true :: T) [false] (padded T) rfl = strConcat K sB (true :: T) [false] from rfl,
    strConcat_renum K hβ (true :: T) [false] (hP (true :: T)), Matrix.mul_assoc]
  rfl

end Legs

section Conj

variable {Ma Mb Ha Hb L Xo : Type} [Fintype Ma] [DecidableEq Ma] [Fintype Mb] [DecidableEq Mb] [Fintype Ha]
  [DecidableEq Ha] [Fintype Hb] [DecidableEq Hb] [Fintype L] [DecidableEq L] [Fintype Xo] [DecidableEq Xo]

theorem renum_kron_assoc {a a' b b' c c' : Type} (A : Matrix a a' ℂ) (B : Matrix b b' ℂ) (C : Matrix c c' ℂ) :
    (A ⊗ₖ (B ⊗ₖ C)).submatrix (Equiv.prodAssoc a b c) (Equiv.prodAssoc a' b' c') = (A ⊗ₖ B) ⊗ₖ C := by
  ext ⟨⟨i, j⟩, k⟩ ⟨⟨i', j'⟩, k'⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.submatrix_apply, Equiv.prodAssoc_apply, mul_assoc]

theorem renum_kron_assoc_symm {a a' b b' c c' : Type} (A : Matrix a a' ℂ) (B : Matrix b b' ℂ) (C : Matrix c c' ℂ) :
    ((A ⊗ₖ B) ⊗ₖ C).submatrix (Equiv.prodAssoc a b c).symm (Equiv.prodAssoc a' b' c').symm = A ⊗ₖ (B ⊗ₖ C) := by
  ext ⟨i, j, k⟩ ⟨i', j', k'⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply, mul_assoc]

theorem renum_sub3 {m n o p m' n' o' p' : Type} [Fintype n] [Fintype o] [Fintype n'] [Fintype o']
    (X : Matrix m n ℂ) (Y : Matrix n o ℂ) (Z : Matrix o p ℂ) (e : m' → m) (g : n' ≃ n) (h : o' ≃ o) (f : p' → p) :
    (X * Y * Z).submatrix e f = X.submatrix e g * Y.submatrix g h * Z.submatrix h f := by
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]

/-- **The composite of the two legs of a lift, conjugated** (the host clause of a lift, read through unitaries). -/
theorem host_conj (Wt : Matrix Mb Ma ℂ) (Wf : Matrix Hb Ha ℂ) (ψ : Matrix (Ha × Xo) (L × Ha) ℂ)
    (φ : Matrix (Ma × L) (Xo × Ma) ℂ) (it : Wtᴴ * Wt = 1) (ct : Wt * Wtᴴ = 1) (iff : Wfᴴ * Wf = 1)
    (cf : Wf * Wfᴴ = 1) :
    ((1 : Matrix Mb Mb ℂ) ⊗ₖ ((Wf ⊗ₖ (1 : Matrix Xo Xo ℂ)) * ψ * ((1 : Matrix L L ℂ) ⊗ₖ Wfᴴ))).submatrix
        (Equiv.prodAssoc Mb Hb Xo) id *
      ((((Wt ⊗ₖ (1 : Matrix L L ℂ)) * φ * ((1 : Matrix Xo Xo ℂ) ⊗ₖ Wtᴴ)) ⊗ₖ (1 : Matrix Hb Hb ℂ)).submatrix
        (Equiv.prodAssoc Mb L Hb).symm (Equiv.prodAssoc Xo Mb Hb).symm) =
    ((Wt ⊗ₖ Wf) ⊗ₖ (1 : Matrix Xo Xo ℂ)) *
      (((1 : Matrix Ma Ma ℂ) ⊗ₖ ψ).submatrix (Equiv.prodAssoc Ma Ha Xo) id *
        ((φ ⊗ₖ (1 : Matrix Ha Ha ℂ)).submatrix (Equiv.prodAssoc Ma L Ha).symm (Equiv.prodAssoc Xo Ma Ha).symm)) *
      ((1 : Matrix Xo Xo ℂ) ⊗ₖ (Wtᴴ ⊗ₖ Wfᴴ)) := by
  have h1 : (1 : Matrix Mb Mb ℂ) ⊗ₖ ((Wf ⊗ₖ (1 : Matrix Xo Xo ℂ)) * ψ * ((1 : Matrix L L ℂ) ⊗ₖ Wfᴴ)) =
      (Wt ⊗ₖ (Wf ⊗ₖ (1 : Matrix Xo Xo ℂ))) * ((1 : Matrix Ma Ma ℂ) ⊗ₖ ψ) *
        (Wtᴴ ⊗ₖ ((1 : Matrix L L ℂ) ⊗ₖ Wfᴴ)) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, ct]
  have h2 : ((Wt ⊗ₖ (1 : Matrix L L ℂ)) * φ * ((1 : Matrix Xo Xo ℂ) ⊗ₖ Wtᴴ)) ⊗ₖ (1 : Matrix Hb Hb ℂ) =
      ((Wt ⊗ₖ (1 : Matrix L L ℂ)) ⊗ₖ Wf) * (φ ⊗ₖ (1 : Matrix Ha Ha ℂ)) *
        (((1 : Matrix Xo Xo ℂ) ⊗ₖ Wtᴴ) ⊗ₖ Wfᴴ) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, cf]
  rw [h1, h2, renum_sub3 _ _ _ _ (Equiv.prodAssoc Ma Ha Xo) (Equiv.refl _),
    renum_sub3 _ _ _ _ (Equiv.prodAssoc Ma L Ha).symm (Equiv.prodAssoc Xo Ma Ha).symm]
  have e1 : (Wt ⊗ₖ (Wf ⊗ₖ (1 : Matrix Xo Xo ℂ))).submatrix (Equiv.prodAssoc Mb Hb Xo) (Equiv.prodAssoc Ma Ha Xo) =
      (Wt ⊗ₖ Wf) ⊗ₖ (1 : Matrix Xo Xo ℂ) := renum_kron_assoc _ _ _
  have e2 : (Wtᴴ ⊗ₖ ((1 : Matrix L L ℂ) ⊗ₖ Wfᴴ)) *
      (((Wt ⊗ₖ (1 : Matrix L L ℂ)) ⊗ₖ Wf)).submatrix (Equiv.prodAssoc Mb L Hb).symm (Equiv.prodAssoc Ma L Ha).symm =
      1 := by
    rw [renum_kron_assoc_symm, ← mul_kronecker_mul, ← mul_kronecker_mul, it, iff, Matrix.one_mul, one_kronecker_one,
      one_kronecker_one]
  have e3 : (((1 : Matrix Xo Xo ℂ) ⊗ₖ Wtᴴ) ⊗ₖ Wfᴴ).submatrix (Equiv.prodAssoc Xo Ma Ha).symm
      (Equiv.prodAssoc Xo Mb Hb).symm = (1 : Matrix Xo Xo ℂ) ⊗ₖ (Wtᴴ ⊗ₖ Wfᴴ) := renum_kron_assoc_symm _ _ _
  rw [e1, e3]
  simp only [Equiv.coe_refl, Matrix.submatrix_id_id, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Wtᴴ ⊗ₖ ((1 : Matrix L L ℂ) ⊗ₖ Wfᴴ)), e2, Matrix.one_mul]

/-- The Morita clause of a lift, as a map, conjugated. -/
theorem morita_conj_mat (Wt : Matrix Mb Ma ℂ) (Wf : Matrix Hb Ha ℂ) (ψ : Matrix (Ha × Xo) (L × Ha) ℂ)
    (φ : Matrix (Ma × L) (Xo × Ma) ℂ) (it : Wtᴴ * Wt = 1) (ct : Wt * Wtᴴ = 1) (iff : Wfᴴ * Wf = 1)
    (cf : Wf * Wfᴴ = 1) :
    ((1 : Matrix Hb Hb ℂ) ⊗ₖ ((Wt ⊗ₖ (1 : Matrix L L ℂ)) * φ * ((1 : Matrix Xo Xo ℂ) ⊗ₖ Wtᴴ))) *
      ((((Wf ⊗ₖ (1 : Matrix Xo Xo ℂ)) * ψ * ((1 : Matrix L L ℂ) ⊗ₖ Wfᴴ)) ⊗ₖ (1 : Matrix Mb Mb ℂ)).submatrix
        (Equiv.prodAssoc Hb Xo Mb).symm (Equiv.prodAssoc L Hb Mb).symm) =
    (Wf ⊗ₖ (Wt ⊗ₖ (1 : Matrix L L ℂ))) *
      (((1 : Matrix Ha Ha ℂ) ⊗ₖ φ) * ((ψ ⊗ₖ (1 : Matrix Ma Ma ℂ)).submatrix
        (Equiv.prodAssoc Ha Xo Ma).symm (Equiv.prodAssoc L Ha Ma).symm)) *
      ((1 : Matrix L L ℂ) ⊗ₖ (Wfᴴ ⊗ₖ Wtᴴ)) := by
  have h1 : (1 : Matrix Hb Hb ℂ) ⊗ₖ ((Wt ⊗ₖ (1 : Matrix L L ℂ)) * φ * ((1 : Matrix Xo Xo ℂ) ⊗ₖ Wtᴴ)) =
      (Wf ⊗ₖ (Wt ⊗ₖ (1 : Matrix L L ℂ))) * ((1 : Matrix Ha Ha ℂ) ⊗ₖ φ) *
        (Wfᴴ ⊗ₖ ((1 : Matrix Xo Xo ℂ) ⊗ₖ Wtᴴ)) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, cf]
  have h2 : ((Wf ⊗ₖ (1 : Matrix Xo Xo ℂ)) * ψ * ((1 : Matrix L L ℂ) ⊗ₖ Wfᴴ)) ⊗ₖ (1 : Matrix Mb Mb ℂ) =
      ((Wf ⊗ₖ (1 : Matrix Xo Xo ℂ)) ⊗ₖ Wt) * (ψ ⊗ₖ (1 : Matrix Ma Ma ℂ)) *
        (((1 : Matrix L L ℂ) ⊗ₖ Wfᴴ) ⊗ₖ Wtᴴ) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, ct]
  rw [h1, h2, renum_sub3 _ _ _ _ (Equiv.prodAssoc Ha Xo Ma).symm (Equiv.prodAssoc L Ha Ma).symm]
  have e2 : (Wfᴴ ⊗ₖ ((1 : Matrix Xo Xo ℂ) ⊗ₖ Wtᴴ)) *
      ((Wf ⊗ₖ (1 : Matrix Xo Xo ℂ)) ⊗ₖ Wt).submatrix (Equiv.prodAssoc Hb Xo Mb).symm (Equiv.prodAssoc Ha Xo Ma).symm =
      1 := by
    rw [renum_kron_assoc_symm, ← mul_kronecker_mul, ← mul_kronecker_mul, it, iff, Matrix.one_mul, one_kronecker_one,
      one_kronecker_one]
  have e3 : (((1 : Matrix L L ℂ) ⊗ₖ Wfᴴ) ⊗ₖ Wtᴴ).submatrix (Equiv.prodAssoc L Ha Ma).symm
      (Equiv.prodAssoc L Hb Mb).symm = (1 : Matrix L L ℂ) ⊗ₖ (Wfᴴ ⊗ₖ Wtᴴ) := renum_kron_assoc_symm _ _ _
  rw [e3]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Wfᴴ ⊗ₖ ((1 : Matrix Xo Xo ℂ) ⊗ₖ Wtᴴ)), e2, Matrix.one_mul]

theorem renum_prod_mulVec {A B C : Type} [Fintype B] [Fintype C] [DecidableEq C] (U : Matrix A B ℂ)
    (x : B → ℂ) (y : C → ℂ) :
    (fun p : C × A => y p.1 * (U *ᵥ x) p.2) = ((1 : Matrix C C ℂ) ⊗ₖ U) *ᵥ (fun p : C × B => y p.1 * x p.2) := by
  funext p
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    ite_mul, one_mul, zero_mul]
  rw [Finset.mul_sum]
  rw [Finset.sum_eq_single p.1 (fun b _ hb => Finset.sum_eq_zero fun c _ => by simp [Ne.symm hb]) (by simp)]
  exact Finset.sum_congr rfl fun _ _ => by simp only [if_true]; ring

theorem renum_prod_mulVec' {A B C D : Type} [Fintype B] [Fintype D] [Fintype C] [DecidableEq C] (U : Matrix A B ℂ)
    (V : Matrix C D ℂ) (x : B × D → ℂ) (y : L → ℂ) :
    (fun p : A × (C × L) => ((U ⊗ₖ V) *ᵥ x) (p.1, p.2.1) * y p.2.2) =
      (U ⊗ₖ (V ⊗ₖ (1 : Matrix L L ℂ))) *ᵥ (fun p : B × (D × L) => x (p.1, p.2.1) * y p.2.2) := by
  funext p
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

/-- **The Morita clause of a lift is carried by unitaries.** -/
theorem morita_conj (Wt : Matrix Mb Ma ℂ) (Wf : Matrix Hb Ha ℂ) (ψ : Matrix (Ha × Xo) (L × Ha) ℂ)
    (φ : Matrix (Ma × L) (Xo × Ma) ℂ) (it : Wtᴴ * Wt = 1) (ct : Wt * Wtᴴ = 1) (iff : Wfᴴ * Wf = 1)
    (cf : Wf * Wfᴴ = 1) (cvA : Ha × Ma → ℂ) (lv : L → ℂ)
    (hA : (((1 : Matrix Ha Ha ℂ) ⊗ₖ φ) * ((ψ ⊗ₖ (1 : Matrix Ma Ma ℂ)).submatrix
        (Equiv.prodAssoc Ha Xo Ma).symm (Equiv.prodAssoc L Ha Ma).symm)) *ᵥ
        (fun p : L × (Ha × Ma) => lv p.1 * cvA p.2) =
      ((1 : Matrix Ha Ha ℂ) ⊗ₖ (φ * φᴴ)) *ᵥ (fun p : Ha × (Ma × L) => cvA (p.1, p.2.1) * lv p.2.2)) :
    (((1 : Matrix Hb Hb ℂ) ⊗ₖ ((Wt ⊗ₖ (1 : Matrix L L ℂ)) * φ * ((1 : Matrix Xo Xo ℂ) ⊗ₖ Wtᴴ))) *
      ((((Wf ⊗ₖ (1 : Matrix Xo Xo ℂ)) * ψ * ((1 : Matrix L L ℂ) ⊗ₖ Wfᴴ)) ⊗ₖ (1 : Matrix Mb Mb ℂ)).submatrix
        (Equiv.prodAssoc Hb Xo Mb).symm (Equiv.prodAssoc L Hb Mb).symm)) *ᵥ
        (fun p : L × (Hb × Mb) => lv p.1 * ((Wf ⊗ₖ Wt) *ᵥ cvA) p.2) =
      ((1 : Matrix Hb Hb ℂ) ⊗ₖ (((Wt ⊗ₖ (1 : Matrix L L ℂ)) * φ * ((1 : Matrix Xo Xo ℂ) ⊗ₖ Wtᴴ)) *
        ((Wt ⊗ₖ (1 : Matrix L L ℂ)) * φ * ((1 : Matrix Xo Xo ℂ) ⊗ₖ Wtᴴ))ᴴ)) *ᵥ
        (fun p : Hb × (Mb × L) => ((Wf ⊗ₖ Wt) *ᵥ cvA) (p.1, p.2.1) * lv p.2.2) := by
  rw [morita_conj_mat Wt Wf ψ φ it ct iff cf, renum_prod_mulVec, renum_prod_mulVec', Matrix.mulVec_mulVec,
    Matrix.mul_assoc, ← mul_kronecker_mul, ← mul_kronecker_mul, iff, it, Matrix.one_mul, one_kronecker_one,
    one_kronecker_one, Matrix.mul_one, ← Matrix.mulVec_mulVec, hA, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  congr 1
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  congr 1
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one,
    conjTranspose_one, conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc ((1 : Matrix Xo Xo ℂ) ⊗ₖ Wtᴴ), ← mul_kronecker_mul, Matrix.one_mul, it, one_kronecker_one,
    Matrix.one_mul, ← mul_kronecker_mul, it, Matrix.mul_one, one_kronecker_one, Matrix.mul_one]

end Conj

section PadConj

variable {Ma Mb Na Nb Ha Hb L Xo : Type} [Fintype Ma] [DecidableEq Ma] [Fintype Mb] [DecidableEq Mb] [Fintype Na]
  [DecidableEq Na] [Fintype Nb] [DecidableEq Nb] [Fintype Ha] [DecidableEq Ha] [Fintype Hb] [DecidableEq Hb]
  [Fintype L] [DecidableEq L] [Fintype Xo] [DecidableEq Xo]

/-- Two conjugated factors whose inner unitaries cancel. -/
theorem conj_mul_conj {a b c d f g : Type} [Fintype b] [Fintype c] [Fintype d] [Fintype f]
    [DecidableEq c] (U : Matrix a b ℂ) (X : Matrix b c ℂ) (V : Matrix c d ℂ) (U' : Matrix d c ℂ) (Y : Matrix c f ℂ)
    (V' : Matrix f g ℂ) (h : V * U' = 1) : (U * X * V) * (U' * Y * V') = U * (X * Y) * V' := by
  rw [Matrix.mul_assoc U X V, Matrix.mul_assoc U, Matrix.mul_assoc X, ← Matrix.mul_assoc V, ← Matrix.mul_assoc V,
    h, Matrix.one_mul]
  simp only [Matrix.mul_assoc]

/-- **The padding clause of the passage of a lift, conjugated**: the three factors of `X ⊗ M ⊗ (𝒩 ⊗ T) ⊗ H` carried by
unitaries. -/
theorem pad_conj (Wt : Matrix Mb Ma ℂ) (WT : Matrix Nb Na ℂ) (Wf : Matrix Hb Ha ℂ) (ψ : Matrix (Ha × Xo) (L × Ha) ℂ)
    (Rm : Matrix (Na × L) (L × Na) ℂ) (φ : Matrix (Ma × L) (Xo × Ma) ℂ) (it : Wtᴴ * Wt = 1) (ct : Wt * Wtᴴ = 1)
    (iT : WTᴴ * WT = 1) (cT : WT * WTᴴ = 1) (iff : Wfᴴ * Wf = 1) (cf : Wf * Wfᴴ = 1) :
    ((1 : Matrix Mb Mb ℂ) ⊗ₖ ((1 : Matrix Nb Nb ℂ) ⊗ₖ ((Wf ⊗ₖ (1 : Matrix Xo Xo ℂ)) * ψ *
        ((1 : Matrix L L ℂ) ⊗ₖ Wfᴴ)))).submatrix
        ((Equiv.prodAssoc (Mb × Nb) Hb Xo).trans (Equiv.prodAssoc Mb Nb (Hb × Xo))) id *
      (((1 : Matrix Mb Mb ℂ) ⊗ₖ ((WT ⊗ₖ (1 : Matrix L L ℂ)) * Rm * ((1 : Matrix L L ℂ) ⊗ₖ WTᴴ))) ⊗ₖ
          (1 : Matrix Hb Hb ℂ)).submatrix
        ((Equiv.prodCongr (Equiv.refl Mb) (Equiv.prodAssoc Nb L Hb)).symm.trans
          (Equiv.prodAssoc Mb (Nb × L) Hb).symm)
        (Equiv.prodCongr (Equiv.prodAssoc Mb L Nb) (Equiv.refl Hb)) *
      (((((Wt ⊗ₖ (1 : Matrix L L ℂ)) * φ * ((1 : Matrix Xo Xo ℂ) ⊗ₖ Wtᴴ)) ⊗ₖ (1 : Matrix Nb Nb ℂ)) ⊗ₖ
          (1 : Matrix Hb Hb ℂ)).submatrix id
        ((Equiv.prodAssoc Xo (Mb × Nb) Hb).symm.trans
          (Equiv.prodCongr (Equiv.prodAssoc Xo Mb Nb).symm (Equiv.refl Hb)))) =
    (((Wt ⊗ₖ WT) ⊗ₖ Wf) ⊗ₖ (1 : Matrix Xo Xo ℂ)) *
      (((1 : Matrix Ma Ma ℂ) ⊗ₖ ((1 : Matrix Na Na ℂ) ⊗ₖ ψ)).submatrix
          ((Equiv.prodAssoc (Ma × Na) Ha Xo).trans (Equiv.prodAssoc Ma Na (Ha × Xo))) id *
        (((1 : Matrix Ma Ma ℂ) ⊗ₖ Rm) ⊗ₖ (1 : Matrix Ha Ha ℂ)).submatrix
          ((Equiv.prodCongr (Equiv.refl Ma) (Equiv.prodAssoc Na L Ha)).symm.trans
            (Equiv.prodAssoc Ma (Na × L) Ha).symm)
          (Equiv.prodCongr (Equiv.prodAssoc Ma L Na) (Equiv.refl Ha)) *
        (((φ ⊗ₖ (1 : Matrix Na Na ℂ)) ⊗ₖ (1 : Matrix Ha Ha ℂ)).submatrix id
          ((Equiv.prodAssoc Xo (Ma × Na) Ha).symm.trans
            (Equiv.prodCongr (Equiv.prodAssoc Xo Ma Na).symm (Equiv.refl Ha))))) *
      ((1 : Matrix Xo Xo ℂ) ⊗ₖ ((Wt ⊗ₖ WT) ⊗ₖ Wf)ᴴ) := by
  -- the three factors, each conjugated
  have h1 : ((1 : Matrix Mb Mb ℂ) ⊗ₖ ((1 : Matrix Nb Nb ℂ) ⊗ₖ ((Wf ⊗ₖ (1 : Matrix Xo Xo ℂ)) * ψ *
        ((1 : Matrix L L ℂ) ⊗ₖ Wfᴴ)))).submatrix
        ((Equiv.prodAssoc (Mb × Nb) Hb Xo).trans (Equiv.prodAssoc Mb Nb (Hb × Xo))) id =
      (((Wt ⊗ₖ WT) ⊗ₖ Wf) ⊗ₖ (1 : Matrix Xo Xo ℂ)) *
        ((1 : Matrix Ma Ma ℂ) ⊗ₖ ((1 : Matrix Na Na ℂ) ⊗ₖ ψ)).submatrix
          ((Equiv.prodAssoc (Ma × Na) Ha Xo).trans (Equiv.prodAssoc Ma Na (Ha × Xo))) id *
        (Wtᴴ ⊗ₖ (WTᴴ ⊗ₖ ((1 : Matrix L L ℂ) ⊗ₖ Wfᴴ))) := by
    have e : (1 : Matrix Mb Mb ℂ) ⊗ₖ ((1 : Matrix Nb Nb ℂ) ⊗ₖ ((Wf ⊗ₖ (1 : Matrix Xo Xo ℂ)) * ψ *
        ((1 : Matrix L L ℂ) ⊗ₖ Wfᴴ))) =
        (Wt ⊗ₖ (WT ⊗ₖ (Wf ⊗ₖ (1 : Matrix Xo Xo ℂ)))) * ((1 : Matrix Ma Ma ℂ) ⊗ₖ ((1 : Matrix Na Na ℂ) ⊗ₖ ψ)) *
          (Wtᴴ ⊗ₖ (WTᴴ ⊗ₖ ((1 : Matrix L L ℂ) ⊗ₖ Wfᴴ))) := by
      rw [← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one,
        Matrix.mul_one, ct, cT]
    rw [e, renum_sub3 _ _ _ _ ((Equiv.prodAssoc (Ma × Na) Ha Xo).trans (Equiv.prodAssoc Ma Na (Ha × Xo)))
      (Equiv.refl _)]
    congr 1
    congr 1
    ext ⟨⟨⟨m, n⟩, h⟩, x⟩ ⟨⟨⟨m', n'⟩, h'⟩, x'⟩
    simp only [Matrix.submatrix_apply, Equiv.trans_apply, Equiv.prodAssoc_apply, Matrix.kroneckerMap_apply,
      mul_assoc]
  have h2 : (((1 : Matrix Mb Mb ℂ) ⊗ₖ ((WT ⊗ₖ (1 : Matrix L L ℂ)) * Rm * ((1 : Matrix L L ℂ) ⊗ₖ WTᴴ))) ⊗ₖ
          (1 : Matrix Hb Hb ℂ)).submatrix
        ((Equiv.prodCongr (Equiv.refl Mb) (Equiv.prodAssoc Nb L Hb)).symm.trans
          (Equiv.prodAssoc Mb (Nb × L) Hb).symm)
        (Equiv.prodCongr (Equiv.prodAssoc Mb L Nb) (Equiv.refl Hb)) =
      (Wt ⊗ₖ (WT ⊗ₖ ((1 : Matrix L L ℂ) ⊗ₖ Wf))) *
        (((1 : Matrix Ma Ma ℂ) ⊗ₖ Rm) ⊗ₖ (1 : Matrix Ha Ha ℂ)).submatrix
          ((Equiv.prodCongr (Equiv.refl Ma) (Equiv.prodAssoc Na L Ha)).symm.trans
            (Equiv.prodAssoc Ma (Na × L) Ha).symm)
          (Equiv.prodCongr (Equiv.prodAssoc Ma L Na) (Equiv.refl Ha)) *
        (((Wtᴴ ⊗ₖ (1 : Matrix L L ℂ)) ⊗ₖ WTᴴ) ⊗ₖ Wfᴴ) := by
    have e : ((1 : Matrix Mb Mb ℂ) ⊗ₖ ((WT ⊗ₖ (1 : Matrix L L ℂ)) * Rm * ((1 : Matrix L L ℂ) ⊗ₖ WTᴴ))) ⊗ₖ
          (1 : Matrix Hb Hb ℂ) =
        ((Wt ⊗ₖ (WT ⊗ₖ (1 : Matrix L L ℂ))) ⊗ₖ Wf) * (((1 : Matrix Ma Ma ℂ) ⊗ₖ Rm) ⊗ₖ (1 : Matrix Ha Ha ℂ)) *
          ((Wtᴴ ⊗ₖ ((1 : Matrix L L ℂ) ⊗ₖ WTᴴ)) ⊗ₖ Wfᴴ) := by
      rw [← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one,
        Matrix.mul_one, ct, cf]
    rw [e, renum_sub3 _ _ _ _
      ((Equiv.prodCongr (Equiv.refl Ma) (Equiv.prodAssoc Na L Ha)).symm.trans (Equiv.prodAssoc Ma (Na × L) Ha).symm)
      (Equiv.prodCongr (Equiv.prodAssoc Ma L Na) (Equiv.refl Ha))]
    congr 1
    · congr 1
      ext ⟨m, n, l, h⟩ ⟨m', n', l', h'⟩
      simp only [Matrix.submatrix_apply, Equiv.trans_apply, Equiv.prodAssoc_symm_apply, Equiv.prodCongr_symm,
        Equiv.prodCongr_apply, Equiv.refl_symm, Equiv.coe_refl, Prod.map_apply, id, Matrix.kroneckerMap_apply,
        mul_assoc]
    · ext ⟨⟨⟨m, l⟩, n⟩, h⟩ ⟨⟨⟨m', l'⟩, n'⟩, h'⟩
      simp only [Matrix.submatrix_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id,
        Equiv.prodAssoc_apply, Matrix.kroneckerMap_apply, mul_assoc]
  have h3 : (((((Wt ⊗ₖ (1 : Matrix L L ℂ)) * φ * ((1 : Matrix Xo Xo ℂ) ⊗ₖ Wtᴴ)) ⊗ₖ (1 : Matrix Nb Nb ℂ)) ⊗ₖ
          (1 : Matrix Hb Hb ℂ)).submatrix id
        ((Equiv.prodAssoc Xo (Mb × Nb) Hb).symm.trans
          (Equiv.prodCongr (Equiv.prodAssoc Xo Mb Nb).symm (Equiv.refl Hb)))) =
      (((Wt ⊗ₖ (1 : Matrix L L ℂ)) ⊗ₖ WT) ⊗ₖ Wf) *
        (((φ ⊗ₖ (1 : Matrix Na Na ℂ)) ⊗ₖ (1 : Matrix Ha Ha ℂ)).submatrix id
          ((Equiv.prodAssoc Xo (Ma × Na) Ha).symm.trans
            (Equiv.prodCongr (Equiv.prodAssoc Xo Ma Na).symm (Equiv.refl Ha)))) *
        ((1 : Matrix Xo Xo ℂ) ⊗ₖ ((Wt ⊗ₖ WT) ⊗ₖ Wf)ᴴ) := by
    have e : ((((Wt ⊗ₖ (1 : Matrix L L ℂ)) * φ * ((1 : Matrix Xo Xo ℂ) ⊗ₖ Wtᴴ)) ⊗ₖ (1 : Matrix Nb Nb ℂ)) ⊗ₖ
          (1 : Matrix Hb Hb ℂ)) =
        (((Wt ⊗ₖ (1 : Matrix L L ℂ)) ⊗ₖ WT) ⊗ₖ Wf) * ((φ ⊗ₖ (1 : Matrix Na Na ℂ)) ⊗ₖ (1 : Matrix Ha Ha ℂ)) *
          ((((1 : Matrix Xo Xo ℂ) ⊗ₖ Wtᴴ) ⊗ₖ WTᴴ) ⊗ₖ Wfᴴ) := by
      rw [← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one,
        Matrix.mul_one, cT, cf]
    rw [e, renum_sub3 _ _ _ _ (Equiv.refl _)
      ((Equiv.prodAssoc Xo (Ma × Na) Ha).symm.trans (Equiv.prodCongr (Equiv.prodAssoc Xo Ma Na).symm (Equiv.refl Ha)))]
    congr 1
    rw [conjTranspose_kronecker, conjTranspose_kronecker]
    ext ⟨x, ⟨m, n⟩, h⟩ ⟨x', ⟨m', n'⟩, h'⟩
    simp only [Matrix.submatrix_apply, Equiv.trans_apply, Equiv.prodAssoc_symm_apply, Equiv.prodCongr_apply,
      Equiv.coe_refl, Prod.map_apply, id, Matrix.kroneckerMap_apply, mul_assoc]
  rw [h1, h2, h3]
  rw [conj_mul_conj _ _ _ _ _ _ (by
      rw [← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, it, iT, iff, Matrix.one_mul,
        one_kronecker_one, one_kronecker_one, one_kronecker_one])]
  rw [conj_mul_conj _ _ _ _ _ _ (by
      rw [← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, it, iT, iff, Matrix.one_mul,
        one_kronecker_one, one_kronecker_one, one_kronecker_one])]

/-- The last step of carrying a padding clause: `P_B = W P_A W₃^*`, `c_B (1 ⊗ W) = (W ⊗ 1) c_A`. -/
theorem pad_finish {pa pb qa qb X : Type} [Fintype pa] [DecidableEq pa] [Fintype pb] [DecidableEq pb] [Fintype qa]
    [DecidableEq qa] [Fintype qb] [DecidableEq qb] [Fintype X] [DecidableEq X]
    (W : Matrix pb pa ℂ) (W3 : Matrix qb qa ℂ) (PA : Matrix pa qa ℂ) (Y : Matrix (qa × X) (X × qa) ℂ)
    (cA : Matrix (pa × X) (X × pa) ℂ) (cB : Matrix (pb × X) (X × pb) ℂ) (hW3 : W3ᴴ * W3 = 1)
    (hY : (PA ⊗ₖ (1 : Matrix X X ℂ)) * Y = cA * ((1 : Matrix X X ℂ) ⊗ₖ PA))
    (hc : (W ⊗ₖ (1 : Matrix X X ℂ)) * cA = cB * ((1 : Matrix X X ℂ) ⊗ₖ W)) :
    ((W * PA * W3ᴴ) ⊗ₖ (1 : Matrix X X ℂ)) * ((W3 ⊗ₖ (1 : Matrix X X ℂ)) * Y * ((1 : Matrix X X ℂ) ⊗ₖ W3ᴴ)) =
      cB * ((1 : Matrix X X ℂ) ⊗ₖ (W * PA * W3ᴴ)) := by
  have e1 : (W * PA * W3ᴴ) ⊗ₖ (1 : Matrix X X ℂ) =
      (W ⊗ₖ (1 : Matrix X X ℂ)) * (PA ⊗ₖ (1 : Matrix X X ℂ)) * (W3ᴴ ⊗ₖ (1 : Matrix X X ℂ)) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one]
  have e2 : (1 : Matrix X X ℂ) ⊗ₖ (W * PA * W3ᴴ) =
      ((1 : Matrix X X ℂ) ⊗ₖ W) * ((1 : Matrix X X ℂ) ⊗ₖ PA) * ((1 : Matrix X X ℂ) ⊗ₖ W3ᴴ) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one]
  rw [e1, e2]
  calc (W ⊗ₖ (1 : Matrix X X ℂ)) * (PA ⊗ₖ (1 : Matrix X X ℂ)) * (W3ᴴ ⊗ₖ (1 : Matrix X X ℂ)) *
        ((W3 ⊗ₖ (1 : Matrix X X ℂ)) * Y * ((1 : Matrix X X ℂ) ⊗ₖ W3ᴴ))
      = (W ⊗ₖ (1 : Matrix X X ℂ)) * ((PA ⊗ₖ (1 : Matrix X X ℂ)) *
          ((W3ᴴ ⊗ₖ (1 : Matrix X X ℂ)) * (W3 ⊗ₖ (1 : Matrix X X ℂ))) * Y) * ((1 : Matrix X X ℂ) ⊗ₖ W3ᴴ) := by
        simp only [Matrix.mul_assoc]
    _ = (W ⊗ₖ (1 : Matrix X X ℂ)) * cA * ((1 : Matrix X X ℂ) ⊗ₖ PA) * ((1 : Matrix X X ℂ) ⊗ₖ W3ᴴ) := by
        rw [← mul_kronecker_mul, hW3, Matrix.mul_one, one_kronecker_one, Matrix.mul_one, hY]
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [hc]; simp only [Matrix.mul_assoc]

end PadConj

section LiftRenum

variable {l r : ℕ} {Pr : Presentation l r} {R : ResiduePalette Pr} {F : CodeFamily Bool} {q : ℕ}
  {K : KindCharts R F q} {N : ℕ} {sA sB : Fin N → Bool} {β : Matrix (F.Tup sB) (F.Tup sA) ℂ} (hβ : ListIso β)
  (hP : ∀ T, RenumPasses β (K.strCarrier T)) {pA : F.Tup sA → ℂ} {Xo : Type} [Fintype Xo] [DecidableEq Xo]
  {cXA : ∀ T : List Bool, Matrix ((F.Tup sA × strType q (padded T)) × Xo) (Xo × (F.Tup sA × strType q (padded T))) ℂ}
  {cXB : ∀ T : List Bool, Matrix ((F.Tup sB × strType q (padded T)) × Xo) (Xo × (F.Tup sB × strType q (padded T))) ℂ}
  (hcX : ∀ T, (renumW β (strType q (padded T)) ⊗ₖ (1 : Matrix Xo Xo ℂ)) * cXA T =
    cXB T * ((1 : Matrix Xo Xo ℂ) ⊗ₖ renumW β (strType q (padded T))))

section Helpers

variable {A A' B B' P Q : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A'] [Fintype B]
  [DecidableEq B] [Fintype B'] [DecidableEq B'] [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]

/-- `(U ⊗ 1) X (1 ⊗ V^*)`. -/
abbrev conjLR (U : Matrix A' A ℂ) (V : Matrix B' B ℂ) (X : Matrix (A × P) (Q × B) ℂ) : Matrix (A' × P) (Q × B') ℂ :=
  (U ⊗ₖ (1 : Matrix P P ℂ)) * X * ((1 : Matrix Q Q ℂ) ⊗ₖ Vᴴ)

theorem conjLR_gram (U : Matrix A' A ℂ) (V : Matrix B' B ℂ) (X : Matrix (A × P) (Q × B) ℂ) (hU : Uᴴ * U = 1) :
    (conjLR U V X)ᴴ * conjLR U V X = ((1 : Matrix Q Q ℂ) ⊗ₖ V) * (Xᴴ * X) * ((1 : Matrix Q Q ℂ) ⊗ₖ Vᴴ) := by
  simp only [conjLR, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose,
    Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Uᴴ ⊗ₖ (1 : Matrix P P ℂ)), ← mul_kronecker_mul, hU, Matrix.one_mul, one_kronecker_one,
    Matrix.one_mul]

theorem conjLR_range (U : Matrix A' A ℂ) (V : Matrix B' B ℂ) (X : Matrix (A × P) (Q × B) ℂ) (hV : Vᴴ * V = 1) :
    conjLR U V X * (conjLR U V X)ᴴ = (U ⊗ₖ (1 : Matrix P P ℂ)) * (X * Xᴴ) * (Uᴴ ⊗ₖ (1 : Matrix P P ℂ)) := by
  simp only [conjLR, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose,
    Matrix.mul_assoc]
  rw [← Matrix.mul_assoc ((1 : Matrix Q Q ℂ) ⊗ₖ Vᴴ), ← mul_kronecker_mul, hV, Matrix.one_mul, one_kronecker_one,
    Matrix.one_mul]

end Helpers

include hβ in
theorem bimod_renumber_l_beta {X : Type} [Fintype X] [DecidableEq X]
    (B : BimoduleWire (F.frameMul sA) (F.frameUnit sA) X) (η : F.Tup sA → ℂ) :
    (B.renumber hβ).l (β *ᵥ η) = B.l η := by
  show B.l (βᴴ *ᵥ (β *ᵥ η)) = B.l η
  rw [Matrix.mulVec_mulVec, hβ.iso, Matrix.one_mulVec]

include hβ in
theorem bimod_renumber_r_beta {X : Type} [Fintype X] [DecidableEq X]
    (B : BimoduleWire (F.frameMul sA) (F.frameUnit sA) X) (η : F.Tup sA → ℂ) :
    (B.renumber hβ).r (β *ᵥ η) = B.r η := by
  show B.r (βᴴ *ᵥ (β *ᵥ η)) = B.r η
  rw [Matrix.mulVec_mulVec, hβ.iso, Matrix.one_mulVec]

include hβ hP in
theorem balance_renum_right {X : Type} [Fintype X] [DecidableEq X]
    (B : BimoduleWire (F.frameMul sA) (F.frameUnit sA) X) (T : List Bool) :
    balanceWith sB (adjRight F sB (K.strCarrier T)) (B.renumber hβ).l *
        (renumW β (strType q T) ⊗ₖ (1 : Matrix X X ℂ)) =
      (renumW β (strType q T) ⊗ₖ (1 : Matrix X X ℂ)) * balanceWith sA (adjRight F sA (K.strCarrier T)) B.l :=
  balanceWith_renum hβ (isRightActionOf_adjRight (sort := sB) _).expand (B.renumber hβ).isLeftActionOf.expand _ _
    (fun η => renumW_adjRight hβ _ (hP T) η)
    (fun η => by rw [bimod_renumber_l_beta hβ, Matrix.one_mul, Matrix.mul_one])

include hβ in
theorem balance_renum_left {X : Type} [Fintype X] [DecidableEq X]
    (B : BimoduleWire (F.frameMul sA) (F.frameUnit sA) X) (T : List Bool) :
    balanceWith sB (B.renumber hβ).r (adjLeft (Y := strType q T) F sB) *
        ((1 : Matrix X X ℂ) ⊗ₖ renumW β (strType q T)) =
      ((1 : Matrix X X ℂ) ⊗ₖ renumW β (strType q T)) * balanceWith sA B.r (adjLeft (Y := strType q T) F sA) :=
  balanceWith_renum hβ (B.renumber hβ).isRightActionOf.expand (isLeftActionOf_adjLeft (sort := sB)).expand _ _
    (fun η => by rw [bimod_renumber_r_beta hβ, Matrix.one_mul, Matrix.mul_one])
    (fun η => renumW_adjLeft hβ η)

include hβ hP hcX in
/-- **A lift carried by a renumbering of the lists**: the lift `X^♮` at `p_A` over `𝒩_A`, read over `𝒩_B` through
`β`, is a lift at `p_B = β p_A` of the object with the passages `c_B` (Lemma 15.57, proof; Lemma 15.59, proof). -/
def LiftAt.renumber (Λ : LiftAt K sA pA Xo cXA) : LiftAt K sB (β *ᵥ pA) Xo cXB where
  L := Λ.L
  bim := Λ.bim.renumber hβ
  φ := conjLR (renumW β (strType q [true])) (renumW β (strType q [true])) Λ.φ
  φ_source := by
    rw [conjLR_gram _ _ _ (renumW_iso hβ), Λ.φ_source, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul,
      Matrix.one_mul, legMs, legMs, renumW_adjLeft hβ, Matrix.mul_assoc, renumW_coiso hβ, Matrix.mul_one]
  φ_range := by
    rw [conjLR_range _ _ _ (renumW_iso hβ), Λ.φ_range, ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul,
      legMs, renumW_adjLeft hβ, ← Matrix.mul_one (1 : Matrix Λ.L Λ.L ℂ), mul_kronecker_mul, Matrix.mul_one,
      Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (renumW β (strType q [true]) ⊗ₖ (1 : Matrix Λ.L Λ.L ℂ)),
      ← balance_renum_right hβ hP, Matrix.mul_assoc, ← mul_kronecker_mul, renumW_coiso hβ, Matrix.one_mul,
      one_kronecker_one, Matrix.mul_one]
  φ_right η := by
    have h1 : ((1 : Matrix Xo Xo ℂ) ⊗ₖ (renumW β (strType q [true]))ᴴ) *
        ((1 : Matrix Xo Xo ℂ) ⊗ₖ adjRight F sB (K.strCarrier [true]) η) =
        ((1 : Matrix Xo Xo ℂ) ⊗ₖ adjRight F sA (K.strCarrier [true]) (βᴴ *ᵥ η)) *
          ((1 : Matrix Xo Xo ℂ) ⊗ₖ (renumW β (strType q [true]))ᴴ) := by
      rw [← mul_kronecker_mul, ← mul_kronecker_mul, renumW_adj_adjRight hβ _ (hP [true])]
    have h2 : (renumW β (strType q [true]) ⊗ₖ (1 : Matrix Λ.L Λ.L ℂ)) *
        ((1 : Matrix (F.Tup sA × strType q [true]) _ ℂ) ⊗ₖ Λ.bim.r (βᴴ *ᵥ η)) =
        ((1 : Matrix (F.Tup sB × strType q [true]) _ ℂ) ⊗ₖ Λ.bim.r (βᴴ *ᵥ η)) *
          (renumW β (strType q [true]) ⊗ₖ (1 : Matrix Λ.L Λ.L ℂ)) := by
      rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
    have hr : Λ.φ * ((1 : Matrix Xo Xo ℂ) ⊗ₖ adjRight F sA (K.strCarrier [true]) (βᴴ *ᵥ η)) =
        ((1 : Matrix (F.Tup sA × strType q [true]) _ ℂ) ⊗ₖ Λ.bim.r (βᴴ *ᵥ η)) * Λ.φ := Λ.φ_right _
    show (renumW β (strType q [true]) ⊗ₖ (1 : Matrix Λ.L Λ.L ℂ)) * Λ.φ *
        ((1 : Matrix Xo Xo ℂ) ⊗ₖ (renumW β (strType q [true]))ᴴ) *
        ((1 : Matrix Xo Xo ℂ) ⊗ₖ adjRight F sB (K.strCarrier [true]) η) =
      ((1 : Matrix (F.Tup sB × strType q [true]) _ ℂ) ⊗ₖ Λ.bim.r (βᴴ *ᵥ η)) *
        ((renumW β (strType q [true]) ⊗ₖ (1 : Matrix Λ.L Λ.L ℂ)) * Λ.φ *
          ((1 : Matrix Xo Xo ℂ) ⊗ₖ (renumW β (strType q [true]))ᴴ))
    rw [Matrix.mul_assoc _ ((1 : Matrix Xo Xo ℂ) ⊗ₖ (renumW β (strType q [true]))ᴴ), h1, ← Matrix.mul_assoc,
      Matrix.mul_assoc (renumW β (strType q [true]) ⊗ₖ (1 : Matrix Λ.L Λ.L ℂ)), hr]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (renumW β (strType q [true]) ⊗ₖ (1 : Matrix Λ.L Λ.L ℂ))
      ((1 : Matrix (F.Tup sA × strType q [true]) _ ℂ) ⊗ₖ Λ.bim.r (βᴴ *ᵥ η)), h2]
    simp only [Matrix.mul_assoc]
    rfl
  ψ := conjLR (renumW β (strType q [false])) (renumW β (strType q [false])) Λ.ψ
  ψ_source := by
    rw [conjLR_gram _ _ _ (renumW_iso hβ), Λ.ψ_source, ← Matrix.mul_assoc, ← balance_renum_left hβ, Matrix.mul_assoc,
      Matrix.mul_assoc, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul, legHs, legHs,
      ← Matrix.mul_assoc (renumW β (strType q [false])), renumW_adjRight hβ _ (hP [false]), Matrix.mul_assoc,
      renumW_coiso hβ, Matrix.mul_one]
  ψ_range := by
    rw [conjLR_range _ _ _ (renumW_iso hβ), Λ.ψ_range, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one,
      Matrix.mul_one, legHs, legHs, renumW_adjRight hβ _ (hP [false]), Matrix.mul_assoc, renumW_coiso hβ,
      Matrix.mul_one]
  ψ_left η := by
    have hl : Λ.ψ * (Λ.bim.l (βᴴ *ᵥ η) ⊗ₖ (1 : Matrix (F.Tup sA × strType q [false]) _ ℂ)) =
        (adjLeft F sA (βᴴ *ᵥ η) ⊗ₖ (1 : Matrix Xo Xo ℂ)) * Λ.ψ := Λ.ψ_left _
    have h1 : ((1 : Matrix Λ.L Λ.L ℂ) ⊗ₖ (renumW β (strType q [false]))ᴴ) *
        (Λ.bim.l (βᴴ *ᵥ η) ⊗ₖ (1 : Matrix (F.Tup sB × strType q [false]) _ ℂ)) =
        (Λ.bim.l (βᴴ *ᵥ η) ⊗ₖ (1 : Matrix (F.Tup sA × strType q [false]) _ ℂ)) *
          ((1 : Matrix Λ.L Λ.L ℂ) ⊗ₖ (renumW β (strType q [false]))ᴴ) := by
      rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
    have h2 : (renumW β (strType q [false]) ⊗ₖ (1 : Matrix Xo Xo ℂ)) *
        (adjLeft F sA (βᴴ *ᵥ η) ⊗ₖ (1 : Matrix Xo Xo ℂ)) =
        (adjLeft F sB η ⊗ₖ (1 : Matrix Xo Xo ℂ)) * (renumW β (strType q [false]) ⊗ₖ (1 : Matrix Xo Xo ℂ)) := by
      have e := renumW_adjLeft hβ (Y := strType q [false]) (βᴴ *ᵥ η)
      rw [Matrix.mulVec_mulVec, hβ.coiso, Matrix.one_mulVec] at e
      calc (renumW β (strType q [false]) ⊗ₖ (1 : Matrix Xo Xo ℂ)) *
            (adjLeft F sA (βᴴ *ᵥ η) ⊗ₖ (1 : Matrix Xo Xo ℂ))
          = (renumW β (strType q [false]) * adjLeft F sA (βᴴ *ᵥ η)) ⊗ₖ
              ((1 : Matrix Xo Xo ℂ) * (1 : Matrix Xo Xo ℂ)) := (mul_kronecker_mul _ _ _ _).symm
        _ = (adjLeft F sB η * renumW β (strType q [false])) ⊗ₖ ((1 : Matrix Xo Xo ℂ) * (1 : Matrix Xo Xo ℂ)) := by
            rw [e]
        _ = _ := mul_kronecker_mul _ _ _ _
    show (renumW β (strType q [false]) ⊗ₖ (1 : Matrix Xo Xo ℂ)) * Λ.ψ *
        ((1 : Matrix Λ.L Λ.L ℂ) ⊗ₖ (renumW β (strType q [false]))ᴴ) *
        (Λ.bim.l (βᴴ *ᵥ η) ⊗ₖ (1 : Matrix (F.Tup sB × strType q [false]) _ ℂ)) =
      (adjLeft F sB η ⊗ₖ (1 : Matrix Xo Xo ℂ)) * ((renumW β (strType q [false]) ⊗ₖ (1 : Matrix Xo Xo ℂ)) * Λ.ψ *
        ((1 : Matrix Λ.L Λ.L ℂ) ⊗ₖ (renumW β (strType q [false]))ᴴ))
    rw [Matrix.mul_assoc _ ((1 : Matrix Λ.L Λ.L ℂ) ⊗ₖ (renumW β (strType q [false]))ᴴ), h1, ← Matrix.mul_assoc,
      Matrix.mul_assoc (renumW β (strType q [false]) ⊗ₖ (1 : Matrix Xo Xo ℂ)), hl]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (renumW β (strType q [false]) ⊗ₖ (1 : Matrix Xo Xo ℂ))
      (adjLeft F sA (βᴴ *ᵥ η) ⊗ₖ (1 : Matrix Xo Xo ℂ)), h2]
    simp only [Matrix.mul_assoc]
    rfl
  host := by
    have hA : (strConcatTo K sA [true] [false] (padded []) rfl ⊗ₖ (1 : Matrix Xo Xo ℂ)) *
        (((1 : Matrix (F.Tup sA × strType q [true]) (F.Tup sA × strType q [true]) ℂ) ⊗ₖ Λ.ψ).submatrix
          (Equiv.prodAssoc (F.Tup sA × strType q [true]) (F.Tup sA × strType q [false]) Xo) id *
        ((Λ.φ ⊗ₖ (1 : Matrix (F.Tup sA × strType q [false]) (F.Tup sA × strType q [false]) ℂ)).submatrix
          (Equiv.prodAssoc (F.Tup sA × strType q [true]) Λ.L (F.Tup sA × strType q [false])).symm
          (Equiv.prodAssoc Xo (F.Tup sA × strType q [true]) (F.Tup sA × strType q [false])).symm)) =
        cXA [] * ((1 : Matrix Xo Xo ℂ) ⊗ₖ strConcatTo K sA [true] [false] (padded []) rfl) := by
      rw [← Matrix.mul_assoc]; exact Λ.host
    have hε : strConcatTo K sB [true] [false] (padded []) rfl *
        (renumW β (strType q [true]) ⊗ₖ renumW β (strType q [false])) =
        renumW β (strType q (padded [])) * strConcatTo K sA [true] [false] (padded []) rfl :=
      strConcat_renum K hβ [true] [false] (hP [true])
    have hε' : strConcatTo K sB [true] [false] (padded []) rfl =
        renumW β (strType q (padded [])) * strConcatTo K sA [true] [false] (padded []) rfl *
          (renumW β (strType q [true]) ⊗ₖ renumW β (strType q [false]))ᴴ := by
      rw [← hε, Matrix.mul_assoc, conjTranspose_kronecker, ← mul_kronecker_mul, renumW_coiso hβ, renumW_coiso hβ,
        one_kronecker_one, Matrix.mul_one]
    rw [Matrix.mul_assoc, host_conj _ _ Λ.ψ Λ.φ (renumW_iso hβ) (renumW_coiso hβ) (renumW_iso hβ)
      (renumW_coiso hβ), ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.mul_one, hε,
      ← Matrix.one_mul (1 : Matrix Xo Xo ℂ), mul_kronecker_mul, Matrix.mul_assoc _ _ (_ * _), hA,
      ← Matrix.mul_assoc, hcX [], Matrix.mul_assoc, Matrix.mul_assoc, ← mul_kronecker_mul, ← mul_kronecker_mul,
      Matrix.one_mul, Matrix.one_mul, hε']
    simp only [Matrix.mul_assoc]
    rw [conjTranspose_kronecker (renumW β (strType q [true])) (renumW β (strType q [false]))]
  morita lv := by
    have hcap : (legCap K sB (β *ᵥ pA))ᴴ *ᵥ F.frameUnit sB =
        (renumW β (strType q [false]) ⊗ₖ renumW β (strType q [true])) *ᵥ ((legCap K sA pA)ᴴ *ᵥ F.frameUnit sA) := by
      have e := legCap_renum K hβ hP pA
      have e' : legCap K sB (β *ᵥ pA) = β * legCap K sA pA *
          (renumW β (strType q [false]) ⊗ₖ renumW β (strType q [true]))ᴴ := by
        rw [← e, Matrix.mul_assoc, conjTranspose_kronecker, ← mul_kronecker_mul, renumW_coiso hβ, renumW_coiso hβ,
          one_kronecker_one, Matrix.mul_one]
      rw [e', conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, hβ.unit_symm, Matrix.mulVec_mulVec]
    have hA : (((1 : Matrix (F.Tup sA × strType q [false]) _ ℂ) ⊗ₖ Λ.φ) *
        ((Λ.ψ ⊗ₖ (1 : Matrix (F.Tup sA × strType q [true]) _ ℂ)).submatrix
          (Equiv.prodAssoc (F.Tup sA × strType q [false]) Xo (F.Tup sA × strType q [true])).symm
          (Equiv.prodAssoc Λ.L (F.Tup sA × strType q [false]) (F.Tup sA × strType q [true])).symm)) *ᵥ
        (fun p : Λ.L × ((F.Tup sA × strType q [false]) × (F.Tup sA × strType q [true])) =>
          lv p.1 * ((legCap K sA pA)ᴴ *ᵥ F.frameUnit sA) p.2) =
        ((1 : Matrix (F.Tup sA × strType q [false]) _ ℂ) ⊗ₖ (Λ.φ * Λ.φᴴ)) *ᵥ
        (fun p : (F.Tup sA × strType q [false]) × ((F.Tup sA × strType q [true]) × Λ.L) =>
          ((legCap K sA pA)ᴴ *ᵥ F.frameUnit sA) (p.1, p.2.1) * lv p.2.2) := Λ.morita lv
    show (((1 : Matrix (F.Tup sB × strType q [false]) _ ℂ) ⊗ₖ
        conjLR (renumW β (strType q [true])) (renumW β (strType q [true])) Λ.φ) *
        ((conjLR (renumW β (strType q [false])) (renumW β (strType q [false])) Λ.ψ ⊗ₖ
          (1 : Matrix (F.Tup sB × strType q [true]) _ ℂ)).submatrix _ _)) *ᵥ _ = _
    rw [hcap]
    exact morita_conj _ _ Λ.ψ Λ.φ (renumW_iso hβ) (renumW_coiso hβ) (renumW_iso hβ) (renumW_coiso hβ) _ lv hA

include hβ hP hcX in
/-- The padding clause of a passage of a lift, carried by a renumbering of the lists. -/
theorem padding_renum (Λ : LiftAt K sA pA Xo cXA) (T : List Bool)
    {Rm : Matrix ((F.Tup sA × strType q T) × Λ.L) (Λ.L × (F.Tup sA × strType q T)) ℂ}
    (h5 : (padConc K sA T ⊗ₖ (1 : Matrix Xo Xo ℂ)) *
      (((1 : Matrix (F.Tup sA × strType q [true]) (F.Tup sA × strType q [true]) ℂ) ⊗ₖ
          ((1 : Matrix (F.Tup sA × strType q T) (F.Tup sA × strType q T) ℂ) ⊗ₖ Λ.ψ)).submatrix
        ((Equiv.prodAssoc ((F.Tup sA × strType q [true]) × (F.Tup sA × strType q T)) (F.Tup sA × strType q [false]) Xo).trans
          (Equiv.prodAssoc (F.Tup sA × strType q [true]) (F.Tup sA × strType q T) ((F.Tup sA × strType q [false]) × Xo)))
        id) *
      ((((1 : Matrix (F.Tup sA × strType q [true]) (F.Tup sA × strType q [true]) ℂ) ⊗ₖ Rm) ⊗ₖ
          (1 : Matrix (F.Tup sA × strType q [false]) (F.Tup sA × strType q [false]) ℂ)).submatrix
        ((Equiv.prodCongr (Equiv.refl (F.Tup sA × strType q [true]))
            (Equiv.prodAssoc (F.Tup sA × strType q T) Λ.L (F.Tup sA × strType q [false]))).symm.trans
          (Equiv.prodAssoc (F.Tup sA × strType q [true]) ((F.Tup sA × strType q T) × Λ.L) (F.Tup sA × strType q [false])).symm)
        (Equiv.prodCongr (Equiv.prodAssoc (F.Tup sA × strType q [true]) Λ.L (F.Tup sA × strType q T))
          (Equiv.refl (F.Tup sA × strType q [false])))) *
      (((Λ.φ ⊗ₖ (1 : Matrix (F.Tup sA × strType q T) (F.Tup sA × strType q T) ℂ)) ⊗ₖ
          (1 : Matrix (F.Tup sA × strType q [false]) (F.Tup sA × strType q [false]) ℂ)).submatrix id
        ((Equiv.prodAssoc Xo ((F.Tup sA × strType q [true]) × (F.Tup sA × strType q T)) (F.Tup sA × strType q [false])).symm.trans
          (Equiv.prodCongr (Equiv.prodAssoc Xo (F.Tup sA × strType q [true]) (F.Tup sA × strType q T)).symm
            (Equiv.refl (F.Tup sA × strType q [false]))))) =
    cXA T * ((1 : Matrix Xo Xo ℂ) ⊗ₖ padConc K sA T)) :
    (padConc K sB T ⊗ₖ (1 : Matrix Xo Xo ℂ)) *
      (((1 : Matrix (F.Tup sB × strType q [true]) (F.Tup sB × strType q [true]) ℂ) ⊗ₖ
          ((1 : Matrix (F.Tup sB × strType q T) (F.Tup sB × strType q T) ℂ) ⊗ₖ
            conjLR (renumW β (strType q [false])) (renumW β (strType q [false])) Λ.ψ)).submatrix
        ((Equiv.prodAssoc ((F.Tup sB × strType q [true]) × (F.Tup sB × strType q T)) (F.Tup sB × strType q [false]) Xo).trans
          (Equiv.prodAssoc (F.Tup sB × strType q [true]) (F.Tup sB × strType q T) ((F.Tup sB × strType q [false]) × Xo)))
        id) *
      ((((1 : Matrix (F.Tup sB × strType q [true]) (F.Tup sB × strType q [true]) ℂ) ⊗ₖ
            conjLR (renumW β (strType q T)) (renumW β (strType q T)) Rm) ⊗ₖ
          (1 : Matrix (F.Tup sB × strType q [false]) (F.Tup sB × strType q [false]) ℂ)).submatrix
        ((Equiv.prodCongr (Equiv.refl (F.Tup sB × strType q [true]))
            (Equiv.prodAssoc (F.Tup sB × strType q T) Λ.L (F.Tup sB × strType q [false]))).symm.trans
          (Equiv.prodAssoc (F.Tup sB × strType q [true]) ((F.Tup sB × strType q T) × Λ.L) (F.Tup sB × strType q [false])).symm)
        (Equiv.prodCongr (Equiv.prodAssoc (F.Tup sB × strType q [true]) Λ.L (F.Tup sB × strType q T))
          (Equiv.refl (F.Tup sB × strType q [false])))) *
      (((conjLR (renumW β (strType q [true])) (renumW β (strType q [true])) Λ.φ ⊗ₖ
            (1 : Matrix (F.Tup sB × strType q T) (F.Tup sB × strType q T) ℂ)) ⊗ₖ
          (1 : Matrix (F.Tup sB × strType q [false]) (F.Tup sB × strType q [false]) ℂ)).submatrix id
        ((Equiv.prodAssoc Xo ((F.Tup sB × strType q [true]) × (F.Tup sB × strType q T)) (F.Tup sB × strType q [false])).symm.trans
          (Equiv.prodCongr (Equiv.prodAssoc Xo (F.Tup sB × strType q [true]) (F.Tup sB × strType q T)).symm
            (Equiv.refl (F.Tup sB × strType q [false]))))) =
    cXB T * ((1 : Matrix Xo Xo ℂ) ⊗ₖ padConc K sB T) := by
  have hpc := pad_conj (renumW β (strType q [true])) (renumW β (strType q T)) (renumW β (strType q [false]))
    Λ.ψ Rm Λ.φ (renumW_iso hβ) (renumW_coiso hβ) (renumW_iso hβ) (renumW_coiso hβ) (renumW_iso hβ)
    (renumW_coiso hβ) (Xo := Xo)
  have hpd := padConc_renum K hβ hP T
  have hpd' : padConc K sB T = renumW β (strType q (padded T)) * padConc K sA T *
      ((renumW β (strType q [true]) ⊗ₖ renumW β (strType q T)) ⊗ₖ renumW β (strType q [false]))ᴴ := by
    rw [← hpd, Matrix.mul_assoc, conjTranspose_kronecker, conjTranspose_kronecker, ← mul_kronecker_mul,
      ← mul_kronecker_mul, renumW_coiso hβ, renumW_coiso hβ, renumW_coiso hβ, one_kronecker_one, one_kronecker_one,
      Matrix.mul_one]
  rw [Matrix.mul_assoc] at hpc
  rw [Matrix.mul_assoc, Matrix.mul_assoc, hpc, hpd']
  refine pad_finish _ _ _ _ _ _ ?_ ?_ (hcX T)
  · rw [conjTranspose_kronecker, conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul,
      renumW_iso hβ, renumW_iso hβ, renumW_iso hβ, one_kronecker_one, one_kronecker_one]
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
    exact h5

include hβ hP hcX in
/-- **The passages of a lift are carried by a renumbering of the lists**: `R_B = (W ⊗ 1) R_A (1 ⊗ W^*)` is the passage of
the lift at `p_B` through `T`. -/
theorem isLiftPassage_renumber (Λ : LiftAt K sA pA Xo cXA) (T : List Bool)
    {Rm : Matrix ((F.Tup sA × strType q T) × Λ.L) (Λ.L × (F.Tup sA × strType q T)) ℂ}
    (hR : IsLiftPassage Λ T Rm) :
    IsLiftPassage (Λ.renumber hβ hP hcX) T (conjLR (renumW β (strType q T)) (renumW β (strType q T)) Rm) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hR
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show (conjLR (renumW β (strType q T)) (renumW β (strType q T)) Rm)ᴴ *
        conjLR (renumW β (strType q T)) (renumW β (strType q T)) Rm =
      balanceWith sB (Λ.bim.renumber hβ).r (adjLeft (Y := strType q T) F sB)
    rw [conjLR_gram _ _ _ (renumW_iso hβ), h1, ← balance_renum_left hβ, Matrix.mul_assoc,
      ← mul_kronecker_mul, renumW_coiso hβ, Matrix.one_mul, one_kronecker_one, Matrix.mul_one]
  · show conjLR (renumW β (strType q T)) (renumW β (strType q T)) Rm *
        (conjLR (renumW β (strType q T)) (renumW β (strType q T)) Rm)ᴴ =
      balanceWith sB (adjRight F sB (K.strCarrier T)) (Λ.bim.renumber hβ).l
    rw [conjLR_range _ _ _ (renumW_iso hβ), h2, ← balance_renum_right hβ hP, Matrix.mul_assoc,
      ← mul_kronecker_mul, renumW_coiso hβ, Matrix.one_mul, one_kronecker_one, Matrix.mul_one]
  · intro η
    have hl : Rm * (Λ.bim.l (βᴴ *ᵥ η) ⊗ₖ (1 : Matrix (F.Tup sA × strType q T) _ ℂ)) =
        (adjLeft F sA (βᴴ *ᵥ η) ⊗ₖ (1 : Matrix Λ.L Λ.L ℂ)) * Rm := h3 _
    have e := renumW_adjLeft hβ (Y := strType q T) (βᴴ *ᵥ η)
    rw [Matrix.mulVec_mulVec, hβ.coiso, Matrix.one_mulVec] at e
    show (renumW β (strType q T) ⊗ₖ (1 : Matrix Λ.L Λ.L ℂ)) * Rm *
        ((1 : Matrix Λ.L Λ.L ℂ) ⊗ₖ (renumW β (strType q T))ᴴ) *
        (Λ.bim.l (βᴴ *ᵥ η) ⊗ₖ (1 : Matrix (F.Tup sB × strType q T) _ ℂ)) =
      (adjLeft F sB η ⊗ₖ (1 : Matrix Λ.L Λ.L ℂ)) * ((renumW β (strType q T) ⊗ₖ (1 : Matrix Λ.L Λ.L ℂ)) * Rm *
        ((1 : Matrix Λ.L Λ.L ℂ) ⊗ₖ (renumW β (strType q T))ᴴ))
    have k1 : ((1 : Matrix Λ.L Λ.L ℂ) ⊗ₖ (renumW β (strType q T))ᴴ) *
        (Λ.bim.l (βᴴ *ᵥ η) ⊗ₖ (1 : Matrix (F.Tup sB × strType q T) _ ℂ)) =
        (Λ.bim.l (βᴴ *ᵥ η) ⊗ₖ (1 : Matrix (F.Tup sA × strType q T) _ ℂ)) *
          ((1 : Matrix Λ.L Λ.L ℂ) ⊗ₖ (renumW β (strType q T))ᴴ) := by
      rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
    have k2 : (renumW β (strType q T) ⊗ₖ (1 : Matrix Λ.L Λ.L ℂ)) *
        (adjLeft F sA (βᴴ *ᵥ η) ⊗ₖ (1 : Matrix Λ.L Λ.L ℂ)) =
        (adjLeft F sB η ⊗ₖ (1 : Matrix Λ.L Λ.L ℂ)) * (renumW β (strType q T) ⊗ₖ (1 : Matrix Λ.L Λ.L ℂ)) := by
      calc (renumW β (strType q T) ⊗ₖ (1 : Matrix Λ.L Λ.L ℂ)) * (adjLeft F sA (βᴴ *ᵥ η) ⊗ₖ (1 : Matrix Λ.L Λ.L ℂ))
          = (renumW β (strType q T) * adjLeft F sA (βᴴ *ᵥ η)) ⊗ₖ
              ((1 : Matrix Λ.L Λ.L ℂ) * (1 : Matrix Λ.L Λ.L ℂ)) := (mul_kronecker_mul _ _ _ _).symm
        _ = (adjLeft F sB η * renumW β (strType q T)) ⊗ₖ ((1 : Matrix Λ.L Λ.L ℂ) * (1 : Matrix Λ.L Λ.L ℂ)) := by
            rw [e]
        _ = _ := mul_kronecker_mul _ _ _ _
    rw [Matrix.mul_assoc _ ((1 : Matrix Λ.L Λ.L ℂ) ⊗ₖ (renumW β (strType q T))ᴴ), k1, ← Matrix.mul_assoc,
      Matrix.mul_assoc (renumW β (strType q T) ⊗ₖ (1 : Matrix Λ.L Λ.L ℂ)), hl]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (renumW β (strType q T) ⊗ₖ (1 : Matrix Λ.L Λ.L ℂ))
      (adjLeft F sA (βᴴ *ᵥ η) ⊗ₖ (1 : Matrix Λ.L Λ.L ℂ)), k2]
    simp only [Matrix.mul_assoc]
    rfl
  · intro η
    have hr : Rm * ((1 : Matrix Λ.L Λ.L ℂ) ⊗ₖ adjRight F sA (K.strCarrier T) (βᴴ *ᵥ η)) =
        ((1 : Matrix (F.Tup sA × strType q T) _ ℂ) ⊗ₖ Λ.bim.r (βᴴ *ᵥ η)) * Rm := h4 _
    show (renumW β (strType q T) ⊗ₖ (1 : Matrix Λ.L Λ.L ℂ)) * Rm *
        ((1 : Matrix Λ.L Λ.L ℂ) ⊗ₖ (renumW β (strType q T))ᴴ) *
        ((1 : Matrix Λ.L Λ.L ℂ) ⊗ₖ adjRight F sB (K.strCarrier T) η) =
      ((1 : Matrix (F.Tup sB × strType q T) _ ℂ) ⊗ₖ Λ.bim.r (βᴴ *ᵥ η)) *
        ((renumW β (strType q T) ⊗ₖ (1 : Matrix Λ.L Λ.L ℂ)) * Rm *
          ((1 : Matrix Λ.L Λ.L ℂ) ⊗ₖ (renumW β (strType q T))ᴴ))
    have k1 : ((1 : Matrix Λ.L Λ.L ℂ) ⊗ₖ (renumW β (strType q T))ᴴ) *
        ((1 : Matrix Λ.L Λ.L ℂ) ⊗ₖ adjRight F sB (K.strCarrier T) η) =
        ((1 : Matrix Λ.L Λ.L ℂ) ⊗ₖ adjRight F sA (K.strCarrier T) (βᴴ *ᵥ η)) *
          ((1 : Matrix Λ.L Λ.L ℂ) ⊗ₖ (renumW β (strType q T))ᴴ) := by
      rw [← mul_kronecker_mul, ← mul_kronecker_mul, renumW_adj_adjRight hβ _ (hP T)]
    have k2 : (renumW β (strType q T) ⊗ₖ (1 : Matrix Λ.L Λ.L ℂ)) *
        ((1 : Matrix (F.Tup sA × strType q T) _ ℂ) ⊗ₖ Λ.bim.r (βᴴ *ᵥ η)) =
        ((1 : Matrix (F.Tup sB × strType q T) _ ℂ) ⊗ₖ Λ.bim.r (βᴴ *ᵥ η)) *
          (renumW β (strType q T) ⊗ₖ (1 : Matrix Λ.L Λ.L ℂ)) := by
      rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
    rw [Matrix.mul_assoc _ ((1 : Matrix Λ.L Λ.L ℂ) ⊗ₖ (renumW β (strType q T))ᴴ), k1, ← Matrix.mul_assoc,
      Matrix.mul_assoc (renumW β (strType q T) ⊗ₖ (1 : Matrix Λ.L Λ.L ℂ)), hr]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (renumW β (strType q T) ⊗ₖ (1 : Matrix Λ.L Λ.L ℂ))
      ((1 : Matrix (F.Tup sA × strType q T) _ ℂ) ⊗ₖ Λ.bim.r (βᴴ *ᵥ η)), k2]
    simp only [Matrix.mul_assoc]
    rfl
  · exact padding_renum hβ hP hcX Λ T h5

end LiftRenum

section PlaceRenum

open SymPlGH.Evaluation.Odd

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {N : ℕ} {sA sB : Fin N → Bool}
  {β : Matrix ((shoreFamily M).Tup sB) ((shoreFamily M).Tup sA) ℂ} (hβ : ListIso β)
  (hP : ∀ T, RenumPasses β ((shoreKindCharts M).strCarrier T)) {pA : (shoreFamily M).Tup sA → ℂ}
  {Xo : Type} [Fintype Xo] [DecidableEq Xo]
  {cXA : ∀ T : List Bool, Matrix (((shoreFamily M).Tup sA × strType q (padded T)) × Xo)
    (Xo × ((shoreFamily M).Tup sA × strType q (padded T))) ℂ}
  {cXB : ∀ T : List Bool, Matrix (((shoreFamily M).Tup sB × strType q (padded T)) × Xo)
    (Xo × ((shoreFamily M).Tup sB × strType q (padded T))) ℂ}
  (hcX : ∀ T, (renumW β (strType q (padded T)) ⊗ₖ (1 : Matrix Xo Xo ℂ)) * cXA T =
    cXB T * ((1 : Matrix Xo Xo ℂ) ⊗ₖ renumW β (strType q (padded T))))

include hβ hP hcX in
/-- **An object with its lift at `p_A`, carried to `p_B = β p_A`** by a renumbering of the lists: the lift and its
passages through every string (proofs of Lemmas 15.57 and 15.59). -/
def PlaceLift.renumber (Y : PlaceLift (M := M) (sort := sA) (pc := pA) Xo cXA) :
    PlaceLift (M := M) (sort := sB) (pc := β *ᵥ pA) Xo cXB where
  Λ := Y.Λ.renumber hβ hP hcX
  R T := conjLR (renumW β (strType q T)) (renumW β (strType q T)) (Y.R T)
  isPass T := isLiftPassage_renumber hβ hP hcX Y.Λ T (Y.isPass T)

theorem PlaceLift.renumber_L (Y : PlaceLift (M := M) (sort := sA) (pc := pA) Xo cXA) :
    (Y.renumber hβ hP hcX).Λ.L = Y.Λ.L := rfl

theorem PlaceLift.renumber_R (Y : PlaceLift (M := M) (sort := sA) (pc := pA) Xo cXA) (T : List Bool) :
    (Y.renumber hβ hP hcX).R T = conjLR (renumW β (strType q T)) (renumW β (strType q T)) (Y.R T) := rfl

end PlaceRenum

end SymPlGH.Paper.Section15Steps
