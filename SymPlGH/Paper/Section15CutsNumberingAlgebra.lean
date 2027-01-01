module

public import SymPlGH.Paper.Section15PieceTransportCellTests
public import SymPlGH.Paper.Section15Lemma1567Printed
public import SymPlGH.Evaluation.Odd.Record.Lift.LiftCentre
public import SymPlGH.Evaluation.Odd.Record.SameTransportWeak

/-!
# Lemma 15.72(iii): the algebra `𝒩` of numberings of the family, and the two actions on the lifts

From the paragraph after Lemma 15.67, `𝒩` is the algebra of numberings of the family of the coarse label wires and the
bundles of the grade labels, of the centre, of `J` and of `J′`. Its numbering is a resolution `R'` of the regular
frame of coordinates of the family, with product and unit `(Cd.compMul R'.ι, Cd.compUnit R'.ι)` (`frobRegAlg`).

* `bendWire_regC`: the reference of the bend datum on the frame of `R'`, read in `ℂ`, **is** the algebra `𝒩` of
  numberings `frobRegAlg R'`; `vecC_prod`, `vecC_star`, `isCentral_iff_regAlgCentral`, `vecC_unit`, `vecC_smul`,
  `vecC_injective`, `vecC_single`: the elements of the reference are a form over the record field of `𝒩`, with
  its product, unit, adjoint and centre (`numberingForm_15_72`).
* `unitValC_rcut`, `ocut_eq_rcut_iff_unitValC`: the right cut of a bimodule map is the right action of the word after
  it; the two cuts agree exactly when the two actions agree on its value.
* `printLeft`, `printRight`, `printLift`: the lift `X ⊗ ℛ` with `ℛ` acting on the right by its product and on the left
  after it has been carried past the lift by the inverse of the passage; `passage_openedRight`,
  `passage_leftAct`: the passage of the word carries the two actions of the opened word to these;
  `ocut_eq_rcut_iff_print`: **the two cuts of `z` agree on a bimodule map exactly when the two actions of `z` agree on
  its lift `X ⊗ ℛ`**, the test of `𝒞` in Lemma 15.72(iii).

Paper: paragraph after Lemma 15.67 (the algebra of numberings of the family, the lift `X^♮_c ⊗ ℛ`); Lemma 15.72(iii);
step 15.p.9.cuts.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps

open Matrix CategoryTheory SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Codes SymPlGH.Evaluation.Odd.Record.RecordDatum
  SymPlGH.Evaluation.Odd.Chains
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

/-! ### The operations of a regular algebra over `ℂ` -/

section Num

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] (A : RegAlgebra Λ ℂ)

/-- The product of two elements of a regular algebra. -/
def regAlgProd (x y : Λ → ℂ) : Λ → ℂ := fun i => ∑ a, ∑ b, A.mul i (a, b) * x a * y b

/-- The adjoint of an element of a regular algebra: the adjoint of its left multiplication applied to the unit. -/
def regAlgStar (x : Λ → ℂ) : Λ → ℂ := (leftMulR A x)ᴴ *ᵥ A.unit

/-- An element of the centre of a regular algebra. -/
def RegAlgCentral (x : Λ → ℂ) : Prop := leftMulR A x = rightMulR A x

end Num

/-! ### The reference of a datum, read in `ℂ` -/

section Reference

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

theorem leftMulR_regC_vecC (z : R.Reg → L.K) : leftMulR (R.regC laws) (R.vecC z) = R.leftMulC z := by
  ext i b
  simp [leftMulR, leftMulC, RecordDatum.leftMul, RegAlgebra.mapRing, regAlgebra, map_sum, map_mul]

theorem rightMulR_regC_vecC (z : R.Reg → L.K) :
    rightMulR (R.regC laws) (R.vecC z) = (R.rightMul z).map L.complexEmbedding := by
  ext i a
  simp [rightMulR, RecordDatum.rightMul, RegAlgebra.mapRing, regAlgebra, map_sum, map_mul]

/-- The product of the datum, read in `ℂ`, is the product of its reference in `ℂ`. -/
theorem vecC_prod (z z' : R.Reg → L.K) :
    R.vecC (R.prod z z') = regAlgProd (R.regC laws) (R.vecC z) (R.vecC z') := by
  funext i
  simp [regAlgProd, RecordDatum.vecC, RecordDatum.prod, RegAlgebra.mapRing, regAlgebra, map_sum, map_mul]

/-- The unit of the datum, read in `ℂ`, is the unit of its reference in `ℂ`. -/
theorem vecC_unit : R.vecC R.unit = (R.regC laws).unit := rfl

/-- The adjoint of the datum, read in `ℂ`, is the adjoint of its reference in `ℂ`. -/
theorem vecC_star (z : R.Reg → L.K) : R.vecC (R.star z) = regAlgStar (R.regC laws) (R.vecC z) := by
  rw [regAlgStar, leftMulR_regC_vecC, leftMulC_conjTranspose laws, ← leftMulC_mulVec_unit laws]
  rfl

/-- The centre of the datum is the centre of its reference in `ℂ`. -/
theorem isCentral_iff_regAlgCentral (z : R.Reg → L.K) :
    R.IsCentral z ↔ RegAlgCentral (R.regC laws) (R.vecC z) := by
  rw [RegAlgCentral, leftMulR_regC_vecC, rightMulR_regC_vecC, leftMulC, RecordDatum.IsCentral]
  constructor
  · intro h; rw [h]
  · intro h
    ext i j
    exact L.complexEmbedding.injective (congrFun (congrFun h i) j)

omit laws in
/-- Reading in `ℂ` is linear over the record field. -/
theorem vecC_smul (c : L.K) (z : R.Reg → L.K) : R.vecC (c • z) = L.complexEmbedding c • R.vecC z := by
  funext i
  simp [RecordDatum.vecC]

omit laws in
theorem vecC_add (z z' : R.Reg → L.K) : R.vecC (z + z') = R.vecC z + R.vecC z' := by
  funext i
  simp [RecordDatum.vecC]

omit laws in
/-- Reading in `ℂ` is injective. -/
theorem vecC_injective : Function.Injective (fun z : R.Reg → L.K => R.vecC z) := by
  intro z z' h
  funext i
  exact L.complexEmbedding.injective (congrFun h i)

omit laws in
/-- The coordinate vectors are read as the coordinate vectors: the elements of the datum span its reference in `ℂ`. -/
theorem vecC_single (i : R.Reg) : R.vecC (Pi.single i 1) = Pi.single i 1 := by
  funext j
  by_cases h : j = i
  · subst h; simp [RecordDatum.vecC]
  · simp [RecordDatum.vecC, h]

end Reference

/-! ### The reference of the bend datum is the algebra `𝒩` of numberings -/

section Bend

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period] {ι : Type} [Fintype ι] [DecidableEq ι] {F : FrobCodeFamily ι} {Cd : F.Coords} {k : ℕ}
  (R' : Cd.FrameResolution k) {Lt : ResolvedLetters R'.toSlotFrame (2 * period) (fun _ => qP)}
  {letterSort : Fin (2 * period) → ι}
  {lrd : (a : Fin (2 * period)) → Fin (Fintype.card (Cd.X (letterSort a))) →
    Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  (X : ResolvedChargedData D period R'.toSlotFrame Lt letterSort lrd) (E : X.ExtendedReaders) (s : Bool)

/-- **The reference of the bend datum on the frame of a numbering is the algebra `𝒩` of numberings of the family**
(paragraph after Lemma 15.67): read in `ℂ`, its product and unit are `Cd.compMul R'.ι` and `Cd.compUnit R'.ι`. -/
theorem bendWire_regC :
    (X.bendWireDatum E s).regC (X.bendWireDatum_laws E s) = frobRegAlg R' := by
  have hm : ((X.bendWireDatum E s).regC (X.bendWireDatum_laws E s)).mul = (frobRegAlg R').mul := by
    ext i ⟨a, b⟩
    exact X.emb_mul_eq i a b
  have hu : ((X.bendWireDatum E s).regC (X.bendWireDatum_laws E s)).unit = (frobRegAlg R').unit := by
    funext i
    exact (X.unitVecC_eq i).symm
  cases h1 : (X.bendWireDatum E s).regC (X.bendWireDatum_laws E s)
  cases h2 : frobRegAlg R'
  rw [h1, h2] at hm hu
  cases hm
  cases hu
  rfl

/-- **The elements of the reference of the bend datum are a form over the record field of the algebra `𝒩` of
numberings of the family** (paragraph after Lemma 15.67; Lemma 15.72(iii)): reading in `ℂ` is injective and linear
over the field, reaches every coordinate vector, and carries the product, the unit, the adjoint and the centre of the
reference to those of `𝒩 = frobRegAlg R'`. -/
theorem numberingForm_15_72 :
    Function.Injective (fun z : (X.bendWireDatum E s).Reg → X.L.K => (X.bendWireDatum E s).vecC z) ∧
    (∀ (c : X.L.K) z, (X.bendWireDatum E s).vecC (c • z) = X.L.complexEmbedding c • (X.bendWireDatum E s).vecC z) ∧
    (∀ z z', (X.bendWireDatum E s).vecC (z + z') = (X.bendWireDatum E s).vecC z + (X.bendWireDatum E s).vecC z') ∧
    (∀ i, (X.bendWireDatum E s).vecC (Pi.single i 1) = Pi.single i 1) ∧
    (∀ z z', (X.bendWireDatum E s).vecC ((X.bendWireDatum E s).prod z z') =
      regAlgProd (frobRegAlg R') ((X.bendWireDatum E s).vecC z) ((X.bendWireDatum E s).vecC z')) ∧
    (X.bendWireDatum E s).vecC (X.bendWireDatum E s).unit = (frobRegAlg R').unit ∧
    (∀ z, (X.bendWireDatum E s).vecC ((X.bendWireDatum E s).star z) =
      regAlgStar (frobRegAlg R') ((X.bendWireDatum E s).vecC z)) ∧
    (∀ z, (X.bendWireDatum E s).IsCentral z ↔ RegAlgCentral (frobRegAlg R') ((X.bendWireDatum E s).vecC z)) := by
  have hR := bendWire_regC R' X E s
  refine ⟨vecC_injective, vecC_smul, vecC_add, vecC_single, fun z z' => ?_, ?_, fun z => ?_, fun z => ?_⟩
  · rw [← hR]; exact vecC_prod (X.bendWireDatum_laws E s) z z'
  · rw [← hR]; rfl
  · rw [← hR]; exact vecC_star (X.bendWireDatum_laws E s) z
  · rw [← hR]; exact isCentral_iff_regAlgCentral (X.bendWireDatum_laws E s) z

end Bend

/-! ### The two cuts and the two actions -/

section Actions

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **The right cut of a bimodule map is the right action of the word after it.** -/
theorem unitValC_rcut {z : R.Reg → L.K} (hz : R.IsCentral z) {u : List (Fin R.letters)} {P : R.OMap u u}
    (hP : R.OBimod laws P) :
    R.unitValC laws (rcut laws z P) = R.openedRight laws u (R.leftMulC z) * R.unitValC laws P := by
  have e : rcut laws z P = ocomp laws (rcut laws z (oid laws u)) P := by
    rw [← rcut_ocomp hz (oid laws u) P hP, ocomp_oid_left laws P hP.1]
  have h1 : R.unitValC laws (rcut laws z (oid laws u)) = R.openedRight laws u (R.leftMulC z) := by
    have h := congrArg BimCat.mat (R.openedHom_rcut_oid (laws := laws) hz u)
    rw [openedHom_mat, BimCat.mat_unitRight] at h
    exact h
  rw [e, unitValC, ocomp, atUnit_compNode, Matrix.map_mul]
  exact congrArg (· * R.unitValC laws P) h1

/-- **The two cuts of a central element agree on a bimodule map exactly when its two actions agree on the value of the
map**: `ocut z P = rcut z P ↔ (z ⊗ 1) P = r_z P`. -/
theorem ocut_eq_rcut_iff_unitValC {z : R.Reg → L.K} (hz : R.IsCentral z) {u : List (Fin R.letters)}
    {P : R.OMap u u} (hP : R.OBimod laws P) :
    ocut R z P = rcut laws z P ↔
      (R.leftMulC z ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) ℂ)) * R.unitValC laws P =
        R.openedRight laws u (R.leftMulC z) * R.unitValC laws P := by
  constructor
  · intro h
    rw [← unitValC_ocut, ← unitValC_rcut laws hz hP, h]
  · intro h
    apply R.openedHom_injective laws (obimod_ocut hz hP) (obimod_rcut hz hP)
    apply BimCat.mat_injective
    rw [openedHom_mat, openedHom_mat, unitValC_ocut, unitValC_rcut laws hz hP, h]

/-- **The left action of `ℛ` on the lift `X ⊗ ℛ`**: carried past the lift by the inverse of the passage, multiplied,
and carried back. -/
def printLeft (u : List (Fin R.letters)) (z : R.Reg → L.K) :
    Matrix (WordIdx R.letterDim u × R.Reg) (WordIdx R.letterDim u × R.Reg) ℂ :=
  (R.wordPassC laws u).c * (R.leftMulC z ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) ℂ)) *
    (R.wordPassC laws u).cinv

/-- **The right action of `ℛ` on the lift `X ⊗ ℛ`**: its product on the right. -/
def printRight (u : List (Fin R.letters)) (z : R.Reg → L.K) :
    Matrix (WordIdx R.letterDim u × R.Reg) (WordIdx R.letterDim u × R.Reg) ℂ :=
  (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) ℂ) ⊗ₖ rightMulR (R.regC laws) (R.vecC z)

/-- **A map of the opened word as a map of the lift `X ⊗ ℛ`**: carried through the passage of the word. -/
def printLift {u : List (Fin R.letters)}
    (M : Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim u) ℂ) :
    Matrix (WordIdx R.letterDim u × R.Reg) (WordIdx R.letterDim u × R.Reg) ℂ :=
  (R.wordPassC laws u).c * M * (R.wordPassC laws u).cinv

/-- **The passage carries the right action of the opened word to the product on the right of `X ⊗ ℛ`.** -/
theorem passage_openedRight (u : List (Fin R.letters)) (z : R.Reg → L.K) :
    (R.wordPassC laws u).c * R.openedRight laws u (R.leftMulC z) = printRight laws u z * (R.wordPassC laws u).c := by
  rw [openedRight, leftMulC_mulVec_unit laws, SymPlGH.Evaluation.Odd.Record.passRightAct, printRight, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    (R.wordPassC laws u).c_cinv, Matrix.one_mul]

/-- **The passage carries the left action of the opened word to the left action of `X ⊗ ℛ` after the inverse
passage.** -/
theorem passage_leftAct (u : List (Fin R.letters)) (z : R.Reg → L.K) :
    (R.wordPassC laws u).c *
        (R.leftMulC z ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) ℂ)) =
      printLeft laws u z * (R.wordPassC laws u).c := by
  rw [printLeft, Matrix.mul_assoc _ (R.wordPassC laws u).cinv, (R.wordPassC laws u).cinv_c, Matrix.mul_one]

/-- **The test of `𝒞` on a lift** (Lemma 15.72(iii); step 15.p.9.cuts; the lift `X^♮_c ⊗ ℛ` of the paragraph after
Lemma 15.67): the two cuts of a central element agree on a bimodule map exactly when the two actions of the element on
the lift `X ⊗ ℛ`, the product on the right and the left action after the inverse passage, agree on the map carried
to the lift. -/
theorem ocut_eq_rcut_iff_print {z : R.Reg → L.K} (hz : R.IsCentral z) {u : List (Fin R.letters)}
    {P : R.OMap u u} (hP : R.OBimod laws P) :
    ocut R z P = rcut laws z P ↔
      printLeft laws u z * printLift laws (R.unitValC laws P) =
        printRight laws u z * printLift laws (R.unitValC laws P) := by
  rw [ocut_eq_rcut_iff_unitValC laws hz hP]
  have hl : printLeft laws u z * printLift laws (R.unitValC laws P) =
      (R.wordPassC laws u).c *
        ((R.leftMulC z ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) ℂ)) * R.unitValC laws P) *
        (R.wordPassC laws u).cinv := by
    rw [printLift, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← passage_leftAct, Matrix.mul_assoc _ _ (R.unitValC laws P)]
  have hr : printRight laws u z * printLift laws (R.unitValC laws P) =
      (R.wordPassC laws u).c * (R.openedRight laws u (R.leftMulC z) * R.unitValC laws P) *
        (R.wordPassC laws u).cinv := by
    rw [printLift, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← passage_openedRight,
      Matrix.mul_assoc _ _ (R.unitValC laws P)]
  rw [hl, hr]
  constructor
  · intro h; rw [h]
  · intro h
    have h' := congrArg (fun M => (R.wordPassC laws u).cinv * M * (R.wordPassC laws u).c) h
    simp only [← Matrix.mul_assoc, (R.wordPassC laws u).cinv_c, Matrix.one_mul] at h'
    simpa only [Matrix.mul_assoc, (R.wordPassC laws u).cinv_c, Matrix.mul_one] using h'

end Actions

end SymPlGH.Paper.Section15Steps
