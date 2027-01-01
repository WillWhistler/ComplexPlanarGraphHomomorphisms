module

public import SymPlGH.Problem.Masked.MaskedFineBraidFamily
public import SymPlGH.Problem.Placed.PlacedMaskedReturn
public import SymPlGH.Evaluation.Odd.Structure.DoubleHadamard

/-!
# The fine family of a support pair from placed masks and flat fields (Lemma 15.16)

Lemma 15.16 (the fine self-passages `R_L`, `R_R`), Lemma 15.16
(the host twist `τ` and its inverse `R_0`), and Lemma 15.16 (the fine family carries the identity
wires and the COPY of both fine strands).

The library proves each piece at a palette with one common modulus, a marked mirror and a
conjugation of the coefficient field (`PlacedFineClassProjection.exists_paidFineSelfPassage`,
`exists_paidFineHostTwist`, `paid_leftFineClassProduct`), and assembles the family from a placed
tag-one pair (`Spectator.PlacedTagOneSupportPair.exists_nativeFineProbeFamily`). Here the
inputs of Lemma 15.16 are hypotheses: the two actual masks `1_S`, `1_T` of grade zero (Section 15)
and on each shore an actual field of grade `−1`, zero off the support and unimodular on it (the
flat field `w` and its transform on `T`, Lemma 15.16). No properness of the supports is
used. The two class charts are free matrix variables with an equation to the core, so that a
chart of the original core can be used at a palette whose core is equal to it.

* `PlacedUnaryField.swapShores`: a placed left field is a placed right field of the transposed
  palette, with the same grade.
* `SupportFinePalette`: the data of a palette at which the fine classes and their passages of Lemma 15.16 are
  read.
* `exists_fineFamily_of_placements`, `SupportFinePalette.exists_fineFamily`: the neutral fine family
  of Lemma 15.16 on `D_L ⊕ D_R`
  (`FineProbeLabel S T`), its two self-passages with magic Gram projections (Lemma 15.16),
  the host twist as the conjugate of the double fine four-cycle and its inverse (Lemma 15.16).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.TwoSorted

open Matrix SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.TwoSorted.SelectedUnary
open SymPlGH.TwoSorted.FieldReaderCycle (leftColourEmbedding controlEmbedding)
open SymPlGH.TwoSorted.UnmarkedUnary (Colour)
open scoped Classical Matrix

section Swap

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

/-- A placed left field read on the transposed palette, where it is a right field of the same
grade. -/
def PlacedUnaryField.swapShores {grade : ZMod (R.shoreOrder false)} {table : Fin l → P.field.K}
    (A : PlacedUnaryField R false grade (table ∘ leftUnaryIndex)) :
    PlacedUnaryField R.transpose true grade (table ∘ rightUnaryIndex) where
  gadget := A.gadget.swapShores (fun _ => rfl)
  scale := A.scale
  scaleLive := A.scaleLive
  compensated := by
    have h := A.compensated
    rw [ResidueBoundaryGadget.unaryCurrent_left] at h
    rw [ResidueBoundaryGadget.unaryCurrent_right]
    convert h using 2
    rw [ResidueBoundaryGadget.swapShores_portCurrent]
    rfl
  read x := by
    rcases x with ⟨a | b, typed⟩
    · cases typed
    · have swap := A.gadget.swapShores_tensor (fun _ => rfl) (fun _ => Sum.inl b)
      have read := A.read ⟨Sum.inl b, rfl⟩
      exact swap.trans (read.trans rfl)

end Swap

section Family

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}

local notation "emb" => P.field.complexEmbedding
local notation "L" => physicalPinChart (leftColourEmbedding q q)
local notation "K" => physicalPinChart (controlEmbedding q q)
local notation "ls" => (fun _ : Fin 1 => false)
local notation "rs" => (fun _ : Fin 1 => true)

set_option maxHeartbeats 3000000 in
/-- **The fine family of Lemma 15.16** at a palette with one
common modulus, a marked mirror, a conjugation of the field and the square roots of the two
class counts. The inputs are the two actual masks `1_S`, `1_T` and an actual field of grade `−1`
on each shore, zero off its support and unimodular on it; the class charts of `H` on `S` and of
`Hᵀ` on `T` are given for a matrix `H` equal to the core. The family has the two fine charts, its
self-passages have magic Gram projections, the passage of `D_L` through `D_R` is the conjugate of
the double fine four-cycle and the passage back is its adjoint. The self-passage `R_L` is
`(j_L^* ⊗ I) ĉ (I ⊗ j_L)` (Lemma 15.16): the restriction by the reference source inclusion of the
endomorphism cable of the charged fine crossing of the flat field; `R_R` is the same formula for the T-form at the
left flat field (Lemma 15.16). -/
theorem exists_fineFamilyRL_of_placements
    (common : R.rightOrder = R.leftOrder) (periodic : ∀ a b, P.block a b ^ R.leftOrder = 1)
    (hadamard : Matrix.IsHadamard (Matrix.of fun i j : Fin q => emb (P.block i j)))
    (M : MarkedMirrorPlacement R) (power : ∀ a b, P.block a b ^ M.period = 1)
    (edge : ∀ a b, emb (P.block a b ^ (M.period - 1)) = star (emb (P.block a b)))
    (left : ∀ i a, emb (P.leftFields.get (M.leftLabel i) a) = star (emb (P.leftFields.get i a)))
    (right : ∀ i b, emb (P.rightFields.get (M.rightLabel i) b) = star (emb (P.rightFields.get i b)))
    (conj : P.field.K →+* P.field.K) (keep : ∀ a, emb (conj a) = star (emb a))
    (finite : ∀ {n : ℕ} (word : Fin n → Bool), (ResidueBoundaryGadget.rays R word).Finite)
    {S T : Finset (Fin q)} (sLive : S.Nonempty) (tLive : T.Nonempty)
    (hL hR : P.field.K)
    (readL : emb hL = balancedCopyScale (Fintype.card (Fin (Fintype.card (Fin q) / S.card))))
    (readR : emb hR = balancedCopyScale (Fintype.card (Fin (Fintype.card (Fin q) / T.card))))
    {maskR fieldR maskL fieldL : Fin q → P.field.K}
    (placedMaskR : PlacedUnaryField R true 0 (maskR ∘ rightUnaryIndex))
    (readMaskR : ∀ a, emb (maskR a) = if a ∈ S then 1 else 0)
    (placedFieldR : PlacedUnaryField R true (-1) (fieldR ∘ rightUnaryIndex))
    (offR : ∀ a, a ∉ S → fieldR a = 0) (unitR : ∀ a ∈ S, star (emb (fieldR a)) * emb (fieldR a) = 1)
    (placedMaskL : PlacedUnaryField R false 0 (maskL ∘ leftUnaryIndex))
    (readMaskL : ∀ a, emb (maskL a) = if a ∈ T then 1 else 0)
    (placedFieldL : PlacedUnaryField R false (-1) (fieldL ∘ leftUnaryIndex))
    (offL : ∀ a, a ∉ T → fieldL a = 0) (unitL : ∀ a ∈ T, star (emb (fieldL a)) * emb (fieldL a) = 1)
    {H : Matrix (Fin q) (Fin q) ℂ} (core : (Matrix.of fun i j : Fin q => emb (P.block i j)) = H)
    (CR : MaskedHadamardClassNumbering H S) (FR : MaskedDoubleHadamardForm CR)
    (CL : MaskedHadamardClassNumbering Hᵀ T) (FL : MaskedDoubleHadamardForm CL) :
    ∃ F : NativeNeutralProbeFamily R (FineProbeLabel S T),
      F.shore = id ∧
      F.chart false = L * (hadamardClassIncidence :
        Matrix (Fin (Fintype.card (Fin q) / S.card) × S) S ℂ).submatrix CR.row (Equiv.refl _) ∧
      F.chart true = K * (hadamardClassIncidence :
        Matrix (Fin (Fintype.card (Fin q) / T.card) × T) T ℂ).submatrix CL.row (Equiv.refl _) ∧
      CheckerboardBlockProjections (F.exchange false false).exchange ∧
      CheckerboardBlockProjections (F.exchange true true).exchange ∧
      (F.exchange false true).exchange = (doubleFineFourCycle CR CL).map (starRingEnd ℂ) ∧
      (F.exchange true false).exchange = (F.exchange false true).exchangeᴴ ∧
      (∀ i x j, star (F.chart i x j) = F.chart i x j) ∧
      (F.exchange false false).exchange = restrictProbePassage FR.referenceSourceEndInclusion
        (reverseEndPassage (checkerboardMatePassage
          (FR.chargedFineCrossing fun s : S => emb (fieldR (CR.column.symm (CR.referenceClass, s)))))) ∧
      (F.exchange true true).exchange = restrictProbePassage FL.referenceSourceEndInclusion
        (reverseEndPassage (checkerboardMatePassage
          (FL.chargedFineCrossing fun t : T => emb (fieldL (CL.column.symm (CL.referenceClass, t)))))) := by
  subst core
  have periodicT : ∀ a b, P.transpose.block a b ^ R.transpose.leftOrder = 1 := by
    intro a b
    change P.block b a ^ R.rightOrder = 1
    rw [common]
    exact periodic b a
  have embedTorsion (a b : Fin q) : emb (P.block a b) ^ R.leftOrder = 1 := by
    rw [← map_pow, periodic, map_one]
  have finiteT {n : ℕ} (word : Fin n → Bool) : (ResidueBoundaryGadget.rays R.transpose word).Finite :=
    ResidueBoundaryGadget.finite_rays_transpose R (fun i => !word i) word
      (fun i => (Bool.not_not (word i)).symm) (finite _)
  have commonT : R.transpose.rightOrder = R.transpose.leftOrder := common.symm
  have embedTorsionT (a b : Fin q) :
      P.transpose.field.complexEmbedding (P.transpose.block a b) ^ R.transpose.leftOrder = 1 := by
    rw [← map_pow, periodicT, map_one]
  let maskT := placedMaskL.swapShores
  let fieldT := placedFieldL.swapShores
  obtain ⟨A₀⟩ := nonempty_placedMaskedHadamardForm (R := R) emb embedTorsion hadamard common maskR
    placedMaskR S sLive readMaskR (finite _) (finite _)
  obtain ⟨B₀⟩ := nonempty_placedMaskedHadamardForm (R := R.transpose) P.transpose.field.complexEmbedding
    embedTorsionT hadamard.transpose commonT maskL maskT T tLive readMaskL (finiteT _) (finiteT _)
  let A : PlacedMaskedHadamardForm R emb S := ⟨CR, FR, A₀.classMean, A₀.classSupport, A₀.charged⟩
  let B : PlacedMaskedHadamardForm R.transpose P.transpose.field.complexEmbedding T :=
    ⟨CL, FL, B₀.classMean, B₀.classSupport, B₀.charged⟩
  obtain ⟨G⟩ := nonempty_placedMaskedReturn (R := R) common periodic maskR placedMaskR S readMaskR
  obtain ⟨G'⟩ := nonempty_placedMaskedReturn (R := R.transpose) commonT periodicT maskL maskT T readMaskL
  obtain ⟨QL⟩ := G.nonempty_fineClassProjection CR FR hadamard M edge left right
  obtain ⟨QR⟩ := G'.nonempty_fineClassProjection CL FL hadamard.transpose M.swapShores
    (fun a b => edge b a) right left
  let JL := L * A.numbering.fineInclusion
  let JR := K * B.numbering.fineInclusion
  -- the self-passage of the left fine strand Lemma 15.16
  have flatR (s : S) : let w := emb (fieldR (CR.column.symm (CR.referenceClass, s))); star w * w = 1 := by
    apply unitR
    apply (CR.maskClass _).mp
    rw [Equiv.apply_symm_apply]
  have wireR := R.paid_neutralRightBankIdentity M (Fin.pos CR.anchor.val) power hadamard
  obtain ⟨UL, ULeq, blocksL, _⟩ := QL.exists_paidFineSelfPassage FR hadamard M power edge left right conj keep
    placedMaskR readMaskR placedFieldR offR flatR wireR (finite _)
  -- the self-passage of the right fine strand Lemma 15.16, on the transposed palette
  have flatL (s : T) : let w := emb (fieldL (CL.column.symm (CL.referenceClass, s))); star w * w = 1 := by
    apply unitL
    apply (CL.maskClass _).mp
    rw [Equiv.apply_symm_apply]
  have wireL := R.transpose.paid_neutralRightBankIdentity M.swapShores (Fin.pos CL.anchor.val)
    (fun a b => power b a) hadamard.transpose
  obtain ⟨UR', UReq, blocksR, _⟩ := QR.exists_paidFineSelfPassage FL hadamard.transpose M.swapShores
    (fun a b => power b a) (fun a b => edge b a) right left conj keep maskT readMaskL fieldT offL flatL
    wireL (finiteT _)
  have flipChart : swapPacketChart L = K := by convert swapPacketChart_leftColour q q
  have movedChart : swapPacketChart (L * B.numbering.fineInclusion) = JR :=
    (swapPacketChart_mul_columns L B.numbering.fineInclusion).trans
      (congrArg (· * B.numbering.fineInclusion) flipChart)
  have switched : ∃ Y : NativeProbeExchange R emb rs rs JR JR, CheckerboardBlockProjections Y.exchange ∧
      Y.exchange = UR'.exchange := by
    have moved : ∃ Y : NativeProbeExchange R emb rs rs
        (swapPacketChart (L * B.numbering.fineInclusion)) (swapPacketChart (L * B.numbering.fineInclusion)),
        CheckerboardBlockProjections Y.exchange ∧ Y.exchange = UR'.exchange := ⟨UR'.swapShores, blocksR, rfl⟩
    rwa [movedChart] at moved
  obtain ⟨UR, blocksR', URex⟩ := switched
  -- the identities, the COPY and the host twist (Lemma 15.16), as in the library
  have lIso : JLᴴ * JL = 1 := by
    rw [show JL = L * A.numbering.fineInclusion from rfl, Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc Lᴴ L, physicalPinChart_isometry, Matrix.one_mul, A.numbering.fineInclusion_isometry]
  have rIso : JRᴴ * JR = 1 := by
    rw [show JR = K * B.numbering.fineInclusion from rfl, Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc Kᴴ K, physicalPinChart_isometry, Matrix.one_mul, B.numbering.fineInclusion_isometry]
  have lWire : (1 : Matrix S S ℂ) ∈ R.currentCodeMapBank ls ls 0 0 JL JL :=
    ⟨QL.rectangular, QL.scalar⁻¹, inv_ne_zero QL.scalarLive,
      by simpa only [Matrix.mul_one] using QL.rectangular_table⟩
  obtain ⟨V, s, live, readV⟩ := QR.right_mem_currentBank
  have rWire : (1 : Matrix T T ℂ) ∈ R.currentCodeMapBank rs rs 0 0 JR JR := by
    refine ⟨V, s, live, ?_⟩
    change V.table.map emb = emb s • ((K * B.numbering.fineInclusion) * 1 * (K * B.numbering.fineInclusion)ᴴ)
    rw [readV, Matrix.mul_one, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
    rfl
  have lProd := R.paid_leftFineClassProduct QL hL readL
  have rProd := R.paid_rightFineClassProduct QR hR readR
  have lCopy : coordinateCopy (C := S) ∈ R.currentCodeMapBank ls (Fin.append ls ls) 0 (Fin.append 0 0)
      JL (orderedProductChart JL JL) := by
    simpa only [Matrix.conjTranspose_conjTranspose] using
      R.currentCodeMapBank_adjoint M edge left right conj keep lProd
  have rCopy : coordinateCopy (C := T) ∈ R.currentCodeMapBank rs (Fin.append rs rs) 0 (Fin.append 0 0)
      JR (orderedProductChart JR JR) := by
    simpa only [Matrix.conjTranspose_conjTranspose] using
      R.currentCodeMapBank_adjoint M edge left right conj keep rProd
  obtain ⟨twist, twistRead, _, _⟩ := QL.exists_paidFineHostTwist QR A.form B.form hadamard M power edge
    left right conj keep wireR
  let back := twist.inverse M conj keep edge left right
  let F := NativeNeutralProbeFamily.ofTwoShores lIso rIso lWire rWire lCopy rCopy UL UR twist back
  have lReal : JL.map (starRingEnd ℂ) = JL :=
    SymmetricCycleRead.finePhysicalChart_real A.numbering (leftColourEmbedding q q)
  have rReal : JR.map (starRingEnd ℂ) = JR :=
    SymmetricCycleRead.finePhysicalChart_real B.numbering (controlEmbedding q q)
  refine ⟨F, rfl, rfl, rfl, blocksL, blocksR', twistRead, rfl, ?_, ULeq, URex.trans UReq⟩
  intro i x j
  cases i
  · exact congrArg (fun N : Matrix (Fin 1 → Fin q ⊕ Fin q) S ℂ => N x j) lReal
  · exact congrArg (fun N : Matrix (Fin 1 → Fin q ⊕ Fin q) T ℂ => N x j) rReal

/-- **The fine palette of a support pair** (Section 15): a palette with one
common modulus that is a period of the interaction, a marked mirror closed under conjugation, a
conjugation of its field, the square roots of the two class counts, finite raw type, the two
actual masks `1_S`, `1_T` of grade zero and on each shore an actual field of grade `−1`, zero off
the support and unimodular on it; its core is the matrix `H`. All constructions of Theorem 15.11 and Lemma 15.16
are read at such a palette. -/
structure SupportFinePalette (H : Matrix (Fin q) (Fin q) ℂ) (S T : Finset (Fin q)) where
  presentation : Presentation q q
  palette : ResiduePalette presentation
  core : (Matrix.of fun i j : Fin q => presentation.field.complexEmbedding (presentation.block i j)) = H
  hadamard : Matrix.IsHadamard
    (Matrix.of fun i j : Fin q => presentation.field.complexEmbedding (presentation.block i j))
  common : palette.rightOrder = palette.leftOrder
  periodic : ∀ a b, presentation.block a b ^ palette.leftOrder = 1
  mirror : MarkedMirrorPlacement palette
  power : ∀ a b, presentation.block a b ^ mirror.period = 1
  edge : ∀ a b, presentation.field.complexEmbedding (presentation.block a b ^ (mirror.period - 1)) =
    star (presentation.field.complexEmbedding (presentation.block a b))
  left : ∀ i a, presentation.field.complexEmbedding (presentation.leftFields.get (mirror.leftLabel i) a) =
    star (presentation.field.complexEmbedding (presentation.leftFields.get i a))
  right : ∀ i b, presentation.field.complexEmbedding (presentation.rightFields.get (mirror.rightLabel i) b) =
    star (presentation.field.complexEmbedding (presentation.rightFields.get i b))
  conj : presentation.field.K →+* presentation.field.K
  keep : ∀ a, presentation.field.complexEmbedding (conj a) = star (presentation.field.complexEmbedding a)
  finite : ∀ {n : ℕ} (word : Fin n → Bool), (ResidueBoundaryGadget.rays palette word).Finite
  sLive : S.Nonempty
  tLive : T.Nonempty
  rootL : presentation.field.K
  rootR : presentation.field.K
  readRootL : presentation.field.complexEmbedding rootL =
    balancedCopyScale (Fintype.card (Fin (Fintype.card (Fin q) / S.card)))
  readRootR : presentation.field.complexEmbedding rootR =
    balancedCopyScale (Fintype.card (Fin (Fintype.card (Fin q) / T.card)))
  maskR : Fin q → presentation.field.K
  placedMaskR : PlacedUnaryField palette true 0 (maskR ∘ rightUnaryIndex)
  readMaskR : ∀ a, presentation.field.complexEmbedding (maskR a) = if a ∈ S then 1 else 0
  fieldR : Fin q → presentation.field.K
  placedFieldR : PlacedUnaryField palette true (-1) (fieldR ∘ rightUnaryIndex)
  offR : ∀ a, a ∉ S → fieldR a = 0
  unitR : ∀ a ∈ S, star (presentation.field.complexEmbedding (fieldR a)) *
    presentation.field.complexEmbedding (fieldR a) = 1
  maskL : Fin q → presentation.field.K
  placedMaskL : PlacedUnaryField palette false 0 (maskL ∘ leftUnaryIndex)
  readMaskL : ∀ a, presentation.field.complexEmbedding (maskL a) = if a ∈ T then 1 else 0
  fieldL : Fin q → presentation.field.K
  placedFieldL : PlacedUnaryField palette false (-1) (fieldL ∘ leftUnaryIndex)
  offL : ∀ a, a ∉ T → fieldL a = 0
  unitL : ∀ a ∈ T, star (presentation.field.complexEmbedding (fieldL a)) *
    presentation.field.complexEmbedding (fieldL a) = 1

/-- **The fine family of Lemma 15.16** at a fine palette of a support
pair, for the class charts of `H` on `S` and of `Hᵀ` on `T`. -/
theorem SupportFinePalette.exists_fineFamilyRL {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
    (X : SupportFinePalette H S T)
    (CR : MaskedHadamardClassNumbering H S) (FR : MaskedDoubleHadamardForm CR)
    (CL : MaskedHadamardClassNumbering Hᵀ T) (FL : MaskedDoubleHadamardForm CL) :
    ∃ F : NativeNeutralProbeFamily X.palette (FineProbeLabel S T),
      F.shore = id ∧
      F.chart false = physicalPinChart (leftColourEmbedding q q) * (hadamardClassIncidence :
        Matrix (Fin (Fintype.card (Fin q) / S.card) × S) S ℂ).submatrix CR.row (Equiv.refl _) ∧
      F.chart true = physicalPinChart (controlEmbedding q q) * (hadamardClassIncidence :
        Matrix (Fin (Fintype.card (Fin q) / T.card) × T) T ℂ).submatrix CL.row (Equiv.refl _) ∧
      CheckerboardBlockProjections (F.exchange false false).exchange ∧
      CheckerboardBlockProjections (F.exchange true true).exchange ∧
      (F.exchange false true).exchange = (doubleFineFourCycle CR CL).map (starRingEnd ℂ) ∧
      (F.exchange true false).exchange = (F.exchange false true).exchangeᴴ ∧
      (∀ i x j, star (F.chart i x j) = F.chart i x j) ∧
      (F.exchange false false).exchange = restrictProbePassage FR.referenceSourceEndInclusion
        (reverseEndPassage (checkerboardMatePassage (FR.chargedFineCrossing fun s : S =>
          X.presentation.field.complexEmbedding (X.fieldR (CR.column.symm (CR.referenceClass, s)))))) ∧
      (F.exchange true true).exchange = restrictProbePassage FL.referenceSourceEndInclusion
        (reverseEndPassage (checkerboardMatePassage (FL.chargedFineCrossing fun t : T =>
          X.presentation.field.complexEmbedding (X.fieldL (CL.column.symm (CL.referenceClass, t)))))) :=
  exists_fineFamilyRL_of_placements X.common X.periodic X.hadamard X.mirror X.power X.edge X.left X.right
    X.conj X.keep X.finite X.sLive X.tLive X.rootL X.rootR X.readRootL X.readRootR X.placedMaskR
    X.readMaskR X.placedFieldR X.offR X.unitR X.placedMaskL X.readMaskL X.placedFieldL X.offL X.unitL
    X.core CR FR CL FL


/-- **The fine family of Lemma 15.16** at a fine palette of a support
pair, for the class charts of `H` on `S` and of `Hᵀ` on `T`. -/
theorem SupportFinePalette.exists_fineFamily {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
    (X : SupportFinePalette H S T)
    (CR : MaskedHadamardClassNumbering H S) (FR : MaskedDoubleHadamardForm CR)
    (CL : MaskedHadamardClassNumbering Hᵀ T) (FL : MaskedDoubleHadamardForm CL) :
    ∃ F : NativeNeutralProbeFamily X.palette (FineProbeLabel S T),
      F.shore = id ∧
      F.chart false = physicalPinChart (leftColourEmbedding q q) * (hadamardClassIncidence :
        Matrix (Fin (Fintype.card (Fin q) / S.card) × S) S ℂ).submatrix CR.row (Equiv.refl _) ∧
      F.chart true = physicalPinChart (controlEmbedding q q) * (hadamardClassIncidence :
        Matrix (Fin (Fintype.card (Fin q) / T.card) × T) T ℂ).submatrix CL.row (Equiv.refl _) ∧
      CheckerboardBlockProjections (F.exchange false false).exchange ∧
      CheckerboardBlockProjections (F.exchange true true).exchange ∧
      (F.exchange false true).exchange = (doubleFineFourCycle CR CL).map (starRingEnd ℂ) ∧
      (F.exchange true false).exchange = (F.exchange false true).exchangeᴴ ∧
      (∀ i x j, star (F.chart i x j) = F.chart i x j) := by
  obtain ⟨F, h1, h2, h3, h4, h5, h6, h7, h8, -⟩ := X.exists_fineFamilyRL CR FR CL FL
  exact ⟨F, h1, h2, h3, h4, h5, h6, h7, h8⟩

end Family

end SymPlGH.TwoSorted
