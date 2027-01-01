module

public import SymPlGH.Evaluation.Odd.Record.UnitComponents
public import SymPlGH.Evaluation.Odd.Record.Loop
public import SymPlGH.Evaluation.Odd.Record.TermRight
public import SymPlGH.Evaluation.Odd.Record.NodeFactor

@[expose] public section

attribute [local simp] Function.swap

/-!
# The slot twists

Lemma 13.27 (the slot arrows: `α_g` moves the reader slots, `W_g (1 ⊗ Θ_i) = (Θ_{g(i)} ⊗ 1)
W_g`), Lemma 15.17, Lemma 13.27 (`α_g` is an algebra automorphism of
`R` passing the letters).

The slot twist of a map on `F(Y) → F(V)` conjugates its regular factor by `α_g` (`slotTwist`, `otwist` on opened
maps). Since `α_g` passes every physical letter (`slotComm_word`), a central multiplication passing a passage on the
range of a projection `Q` is carried by the twist to one passing the same passage on the twisted range
(`passesOn_slotTwist`). The neutral projections are slot covariant when the projection of a piece moved by `g` is the
twist of the projection of the piece (`VerificationInput.ProjSlotCovariant`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **The slot twist** of a map `F(Y) → F(V)` read at the unit: its regular factor conjugated by `α_g`. -/
def slotTwist (g : R.Perms) {V Y : Type} [Fintype V] [DecidableEq V] [Fintype Y] [DecidableEq Y]
    (X : Matrix (R.Reg × V) (R.Reg × Y) L.K) : Matrix (R.Reg × V) (R.Reg × Y) L.K :=
  (R.slotAction g ⊗ₖ (1 : Matrix V V L.K)) * X * (R.slotAction g⁻¹ ⊗ₖ (1 : Matrix Y Y L.K))

/-- **The slot twist of an opened map**: the twist of its value at the unit, extended on the left. -/
def otwist (g : R.Perms) {u v : List (Fin R.letters)} (f : R.OMap u v) : R.OMap u v :=
  leftExtend (R.regAlgebra laws) (slotTwist g (atUnit (R.regAlgebra laws) f))

/-- The unit reading of a twisted map is the slot twist of its unit reading. -/
theorem atUnit_otwist (g : R.Perms) {u v : List (Fin R.letters)} (f : R.OMap u v) :
    atUnit (R.regAlgebra laws) (otwist laws g f) = slotTwist g (atUnit (R.regAlgebra laws) f) :=
  atUnit_leftExtend _ _

include laws in
/-- `α_g L_x α_g⁻¹ = L_{α_g x}` (Lemma 13.27: `α_g` is an algebra automorphism). -/
theorem slotAction_conj_leftMul (g : R.Perms) (x : R.Reg → L.K) :
    R.slotAction g * R.leftMul x * R.slotAction g⁻¹ = R.leftMul (R.slotAction g *ᵥ x) := by
  have h1 : R.slotAction g * R.leftMul x = R.leftMul (R.slotAction g *ᵥ x) * R.slotAction g :=
    R.slotAction_leftMul laws g x
  rw [h1, Matrix.mul_assoc, R.slotAction_mul_inv laws, Matrix.mul_one]

/-- `(A ⊗ 1)(B ⊗ 1) = (A B) ⊗ 1`. -/
theorem kron_one_mul_kron_one {Y : Type} [Fintype Y] [DecidableEq Y] (A B : Matrix R.Reg R.Reg L.K) :
    (A ⊗ₖ (1 : Matrix Y Y L.K)) * (B ⊗ₖ (1 : Matrix Y Y L.K)) = (A * B) ⊗ₖ (1 : Matrix Y Y L.K) := by
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]

/-- `(1 ⊗ A)(1 ⊗ B) = 1 ⊗ (A B)`. -/
theorem one_kron_mul_one_kron {Y : Type} [Fintype Y] [DecidableEq Y] (A B : Matrix R.Reg R.Reg L.K) :
    ((1 : Matrix Y Y L.K) ⊗ₖ A) * ((1 : Matrix Y Y L.K) ⊗ₖ B) = (1 : Matrix Y Y L.K) ⊗ₖ (A * B) := by
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]

section Calculus

variable {V Y W : Type} [Fintype V] [DecidableEq V] [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W]

include laws in
/-- The slot twist is multiplicative. -/
theorem slotTwist_mul (g : R.Perms) (X : Matrix (R.Reg × W) (R.Reg × V) L.K)
    (Z : Matrix (R.Reg × V) (R.Reg × Y) L.K) : slotTwist g (X * Z) = slotTwist g X * slotTwist g Z := by
  unfold slotTwist
  have h : (R.slotAction g⁻¹ ⊗ₖ (1 : Matrix V V L.K)) * (R.slotAction g ⊗ₖ (1 : Matrix V V L.K)) = 1 := by
    rw [kron_one_mul_kron_one, R.slotAction_inv_mul laws, Matrix.one_kronecker_one]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (R.slotAction g⁻¹ ⊗ₖ (1 : Matrix V V L.K)) (R.slotAction g ⊗ₖ (1 : Matrix V V L.K)), h,
    Matrix.one_mul]

omit [Fintype V] in
/-- The record adjoint of `A ⊗ 1` is the adjoint of `A` tensored with the identity. -/
theorem adj_kron_one (A : Matrix R.Reg R.Reg L.K) :
    R.adj (A ⊗ₖ (1 : Matrix V V L.K)) = R.adj A ⊗ₖ (1 : Matrix V V L.K) := by
  ext ⟨i, v⟩ ⟨j, w⟩
  simp only [RecordDatum.adj, Matrix.map_apply, Matrix.transpose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    map_mul]
  by_cases h : v = w
  · subst h; simp
  · simp [h, Ne.symm h]

include laws in
/-- The slot twist commutes with the adjoint (`α_g^* = α_g⁻¹`). -/
theorem slotTwist_adj (g : R.Perms) (X : Matrix (R.Reg × V) (R.Reg × Y) L.K) :
    slotTwist g (R.adj X) = R.adj (slotTwist g X) := by
  unfold slotTwist
  rw [adj_mul, adj_mul, adj_kron_one, adj_kron_one, R.adj_slotAction laws, R.adj_slotAction laws, inv_inv,
    Matrix.mul_assoc]

omit [Fintype V] [Fintype W] in
/-- `A ⊗ 1` on a product factor is `A ⊗ 1 ⊗ 1` reassociated. -/
theorem kron_one_prodAssoc (A : Matrix R.Reg R.Reg L.K) :
    (A ⊗ₖ (1 : Matrix (V × W) (V × W) L.K)) =
      ((A ⊗ₖ (1 : Matrix V V L.K)) ⊗ₖ (1 : Matrix W W L.K)).submatrix (Equiv.prodAssoc R.Reg V W).symm
        (Equiv.prodAssoc R.Reg V W).symm := by
  ext ⟨a, v, w⟩ ⟨b, v', w'⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply, Matrix.one_apply,
    Prod.mk.injEq]
  split_ifs <;> simp_all

omit [Fintype Y] [Fintype W] in
/-- `1 ⊗ A ⊗ 1` is `1 ⊗ (A ⊗ 1)` reassociated. -/
theorem one_kron_prodAssoc (A : Matrix R.Reg R.Reg L.K) :
    ((1 : Matrix Y Y L.K) ⊗ₖ (A ⊗ₖ (1 : Matrix W W L.K))) =
      (((1 : Matrix Y Y L.K) ⊗ₖ A) ⊗ₖ (1 : Matrix W W L.K)).submatrix (Equiv.prodAssoc Y R.Reg W).symm
        (Equiv.prodAssoc Y R.Reg W).symm := by
  ext ⟨y, a, w⟩ ⟨z, b, w'⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply]
  ring

include laws in
/-- Twisting a tensor product with a first-factor passage reassociates the slot action. -/
theorem twist_tensor_first {T : Type} (g : R.Perms) (PY : RefPassage R.Reg Y L.K)
    (hP : R.SlotComm PY (R.slotAction g)) (Zh : Matrix (R.Reg × V) (R.Reg × Y) L.K) (M : Matrix (Y × (R.Reg × W)) T L.K) :
    (R.slotAction g ⊗ₖ (1 : Matrix (V × W) (V × W) L.K)) *
        (((Zh * PY.cinv) ⊗ₖ (1 : Matrix W W L.K)).submatrix (Equiv.prodAssoc R.Reg V W).symm
          (Equiv.prodAssoc Y R.Reg W).symm * M) =
      ((slotTwist g Zh * PY.cinv) ⊗ₖ (1 : Matrix W W L.K)).submatrix (Equiv.prodAssoc R.Reg V W).symm
          (Equiv.prodAssoc Y R.Reg W).symm *
        ((((1 : Matrix Y Y L.K) ⊗ₖ R.slotAction g) ⊗ₖ (1 : Matrix W W L.K)).submatrix
          (Equiv.prodAssoc Y R.Reg W).symm (Equiv.prodAssoc Y R.Reg W).symm * M) := by
  have hI : (R.slotAction g ⊗ₖ (1 : Matrix V V L.K)) * (Zh * PY.cinv) =
      slotTwist g Zh * PY.cinv * ((1 : Matrix Y Y L.K) ⊗ₖ R.slotAction g) := by
    unfold slotTwist
    simp only [Matrix.mul_assoc]
    rw [R.slotComm_cinv PY hP, ← Matrix.mul_assoc (R.slotAction g⁻¹ ⊗ₖ (1 : Matrix Y Y L.K)),
      kron_one_mul_kron_one, R.slotAction_inv_mul laws, Matrix.one_kronecker_one, Matrix.one_mul]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, kron_one_prodAssoc (R.slotAction g), Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hI]

include laws in
/-- Twisting a tensor product moves the slot action to the second factor. -/
theorem twist_tensor_second {Y' : Type} [Fintype Y'] [DecidableEq Y'] (g : R.Perms)
    (Xh : Matrix (R.Reg × W) (R.Reg × Y') L.K) (M : Matrix (Y × (R.Reg × Y')) (R.Reg × (Y × Y')) L.K) :
    (((1 : Matrix Y Y L.K) ⊗ₖ R.slotAction g) ⊗ₖ (1 : Matrix W W L.K)).submatrix
        (Equiv.prodAssoc Y R.Reg W).symm (Equiv.prodAssoc Y R.Reg W).symm * (((1 : Matrix Y Y L.K) ⊗ₖ Xh) * M) =
      ((1 : Matrix Y Y L.K) ⊗ₖ slotTwist g Xh) *
        ((1 : Matrix Y Y L.K) ⊗ₖ (R.slotAction g ⊗ₖ (1 : Matrix Y' Y' L.K)) * M) := by
  have hI : (R.slotAction g ⊗ₖ (1 : Matrix W W L.K)) * Xh = slotTwist g Xh * (R.slotAction g ⊗ₖ (1 : Matrix Y' Y' L.K)) := by
    unfold slotTwist
    simp only [Matrix.mul_assoc]
    rw [kron_one_mul_kron_one, R.slotAction_inv_mul laws, Matrix.one_kronecker_one, Matrix.mul_one]
  rw [← one_kron_prodAssoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, hI]

/-- Twisting a tensor product moves the slot action to the third factor. -/
theorem twist_tensor_third {Y' : Type} [Fintype Y'] [DecidableEq Y'] (g : R.Perms) (PY : RefPassage R.Reg Y L.K)
    (hP : R.SlotComm PY (R.slotAction g)) (M : Matrix (R.Reg × (Y × Y')) (R.Reg × (Y × Y')) L.K) :
    (1 : Matrix Y Y L.K) ⊗ₖ (R.slotAction g ⊗ₖ (1 : Matrix Y' Y' L.K)) *
        ((PY.c ⊗ₖ (1 : Matrix Y' Y' L.K)).submatrix (Equiv.prodAssoc Y R.Reg Y').symm
          (Equiv.prodAssoc R.Reg Y Y').symm * M) =
      (PY.c ⊗ₖ (1 : Matrix Y' Y' L.K)).submatrix (Equiv.prodAssoc Y R.Reg Y').symm
          (Equiv.prodAssoc R.Reg Y Y').symm * ((R.slotAction g ⊗ₖ (1 : Matrix (Y × Y') (Y × Y') L.K)) * M) := by
  rw [one_kron_prodAssoc, kron_one_prodAssoc (V := Y) (W := Y'), ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, hP]

include laws in
/-- **The slot twist of the tensor rule** (Lemma 13.25): the twist of `f ⊗ f'` at the unit is the tensor rule of the
twists, `α_g` passing the letters of the first factor. -/
theorem slotTwist_tensorConj (g : R.Perms) {Y' V' : Type} [Fintype Y'] [DecidableEq Y'] [Fintype V']
    [DecidableEq V'] (PY : RefPassage R.Reg Y L.K) (hP : R.SlotComm PY (R.slotAction g))
    (Z : Matrix (R.Reg × V) ((R.Reg × R.Reg) × Y) L.K) (X : Matrix (R.Reg × V') ((R.Reg × R.Reg) × Y') L.K) :
    slotTwist g (tensorConj (R.regAlgebra laws) PY Z X) =
      tensorConj (R.regAlgebra laws) PY (leftExtend (R.regAlgebra laws) (slotTwist g (atUnit (R.regAlgebra laws) Z)))
        (leftExtend (R.regAlgebra laws) (slotTwist g (atUnit (R.regAlgebra laws) X))) := by
  rw [tensorConj_eq_mul, tensorConj_eq_mul, atUnit_leftExtend, atUnit_leftExtend]
  conv_lhs => unfold slotTwist
  simp only [Matrix.mul_assoc]
  rw [twist_tensor_first laws g PY hP, twist_tensor_second laws g, twist_tensor_third g PY hP,
    kron_one_mul_kron_one, R.slotAction_mul_inv laws, Matrix.one_kronecker_one, Matrix.mul_one]

/-- The slot twist commutes with reindexing. -/
theorem slotTwist_submatrix (g : R.Perms) {V₀ Y₀ : Type} [Fintype V₀] [DecidableEq V₀] [Fintype Y₀] [DecidableEq Y₀]
    (M : Matrix (R.Reg × V) (R.Reg × Y) L.K) (eV : V₀ ≃ V) (eY : Y₀ ≃ Y) :
    slotTwist g (M.submatrix (Equiv.prodCongr (Equiv.refl _) eV) (Equiv.prodCongr (Equiv.refl _) eY)) =
      (slotTwist g M).submatrix (Equiv.prodCongr (Equiv.refl _) eV) (Equiv.prodCongr (Equiv.refl _) eY) := by
  ext ⟨r, v⟩ ⟨r', y⟩
  simp only [slotTwist, Matrix.submatrix_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id_eq,
    mul_kron_one_apply, kron_one_mul_apply]

/-- **The slot twist of a tensor product of opened maps** is the tensor product of the twists. -/
theorem otwist_otensor (g : R.Perms) {u v u' v' : List (Fin R.letters)} (f : R.OMap u v) (f' : R.OMap u' v') :
    otwist laws g (otensor laws f f') = otensor laws (otwist laws g f) (otwist laws g f') := by
  rw [R.eq_leftExtend_atUnit laws (leftLinear_otensor laws (otwist laws g f) (otwist laws g f'))]
  unfold otwist
  congr 1
  rw [atUnit_otensor, atUnit_otensor, slotTwist_submatrix,
    slotTwist_tensorConj laws g _ (R.slotComm_word laws g u)]

/-- The slot twist commutes with the casts of the words. -/
theorem otwist_ocast (g : R.Perms) {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v') (f : R.OMap u v) :
    otwist laws g (ocast R hu hv f) = ocast R hu hv (otwist laws g f) := by
  subst hu hv
  rfl

/-- **The slot twist of a composite** with a left-linear outer map. -/
theorem otwist_ocomp (g : R.Perms) {u v w : List (Fin R.letters)} {h : R.OMap v w} (hh : R.LeftLinear h)
    (f : R.OMap u v) : otwist laws g (ocomp laws h f) = ocomp laws (otwist laws g h) (otwist laws g f) := by
  have e1 : ocomp laws h f = leftExtend (R.regAlgebra laws) (atUnit (R.regAlgebra laws) h * atUnit (R.regAlgebra laws) f) := by
    conv_lhs => rw [R.eq_leftExtend_atUnit laws hh]
    rw [ocomp, compNode_leftExtend]
  unfold otwist
  rw [e1, atUnit_leftExtend, ocomp, compNode_leftExtend, atUnit_leftExtend, slotTwist_mul laws]

/-- **The slot twist of an adjoint.** -/
theorem otwist_oadj (g : R.Perms) {u v : List (Fin R.letters)} (f : R.OMap u v) :
    otwist laws g (oadj laws f) = oadj laws (otwist laws g f) := by
  unfold otwist oadj
  rw [atUnit_leftExtend, atUnit_leftExtend, slotTwist_adj laws]

/-- **The completions of plain maps are fixed by the slot twists**: `α_g` passes the letters. -/
theorem otwist_ocomplete (g : R.Perms) {u v : List (Fin R.letters)}
    (f : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim u) L.K) :
    otwist laws g (ocomplete laws f) = ocomplete laws f := by
  unfold otwist ocomplete
  rw [completion_eq_leftExtend, atUnit_leftExtend]
  congr 1
  unfold slotTwist conjugate
  have h1 : (R.slotAction g ⊗ₖ (1 : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim v) L.K)) *
      (wordPassage (R.refPassage laws) v).cinv =
      (wordPassage (R.refPassage laws) v).cinv *
        ((1 : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim v) L.K) ⊗ₖ R.slotAction g) :=
    (R.slotComm_cinv _ (R.slotComm_word laws g v)).symm
  have h2 : (wordPassage (R.refPassage laws) u).c *
      (R.slotAction g⁻¹ ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) =
      ((1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K) ⊗ₖ R.slotAction g⁻¹) *
        (wordPassage (R.refPassage laws) u).c :=
    R.slotComm_word laws g⁻¹ u
  have h3 : ∀ M : Matrix (WordIdx R.letterDim u × R.Reg) (R.Reg × WordIdx R.letterDim u) L.K,
      ((1 : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim v) L.K) ⊗ₖ R.slotAction g) *
        ((f ⊗ₖ (1 : Matrix R.Reg R.Reg L.K)) *
          (((1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K) ⊗ₖ R.slotAction g⁻¹) * M)) =
      (f ⊗ₖ (1 : Matrix R.Reg R.Reg L.K)) * M := by
    intro M
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, R.slotAction_mul_inv laws]
  simp only [Matrix.mul_assoc]
  rw [h2, ← Matrix.mul_assoc (R.slotAction g ⊗ₖ (1 : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim v) L.K)),
    h1, Matrix.mul_assoc, h3]

end Calculus

end RecordDatum

namespace VerificationInput

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (I : VerificationInput R laws)

/-- A slot permutation keeps the letter of a piece. -/
theorem base_pieceTw (g : R.Perms) (p : Fin I.pieces) : I.base (I.pieceTw g p) = I.base p := by
  unfold pieceTw
  split_ifs with h
  · rw [I.base_pieceAt, ← h.choose_spec, I.base_pieceAt]
  · rfl

variable (laws) in
/-- **The neutral projections are slot covariant** (Lemma 13.27): the projection of the piece moved by `g` is the
slot twist of the projection of the piece. -/
def ProjSlotCovariant (Q : R.LetterProjections I.base) : Prop :=
  ∀ (g : R.Perms) (a : Fin I.pieces),
    Q (I.pieceTw g a) = ocast R (congrArg (fun x => [x, R.dual x]) (I.base_pieceTw g a)).symm
      (congrArg (fun x => [x, R.dual x]) (I.base_pieceTw g a)).symm (otwist laws g (Q a))

/-- The identity permutation keeps the pieces. -/
theorem pieceTw_one (p : Fin I.pieces) : I.pieceTw 1 p = p := by
  unfold pieceTw
  split_ifs with h
  · rw [RecordDatum.readerAct_one]
    exact h.choose_spec
  · rfl

end VerificationInput

end SymPlGH.Evaluation.Odd.Record
