module

public import SymPlGH.Evaluation.Odd.Structure.FineFamily
public import SymPlGH.Core.Checkerboard.CheckerboardReverseEndAction
public import SymPlGH.Problem.Masked.MaskedFineSelfPassage

@[expose] public section

attribute [local simp] Function.swap

/-!
# The cable of the masked passage through `End(Y)` in block form (Lemma 15.16)

The cable `ĉ : D_L ⊗ End(Y) → End(Y) ⊗ D_L` of `c` through `End(Y) = Y ⊗ Yᵛ` is an actual unitary natural
for the product of `End(Y)`, with `ĉ(η ⊗ X) = X ⊗ η` and `ĉ(d ⊗ I_Y) = I_Y ⊗ d` (Lemma 15.16).

For a passage `L` with magic blocks `E_{zk}`, its reverse cable through the endomorphisms of the
carrier has, on matrix coordinates, the `D`-blocks `c_{ba}(X) = (∑_k E_{bk} Xᵀ E_{ak})ᵀ`
(`reverseEnd_moritaBlock`), and these satisfy the product square
`c_{ba}(XY) = ∑_k c_{ka}(X) c_{bk}(Y)`, the unit flip `c_{ba}(1) = [a = b]` and the adjoint square
`c_{ba}(Xᴴ) = (c_{ab}(X))ᴴ` (`reverseEnd_morita`): `ĉ` is a star representation of the passage, in the
block form `Σ_{x' y'} c((x,y),b)(a,(x',y')) X(x',y')` of the Morita chain of Lemma 15.16.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.CopyPartition

open Matrix
open scoped Matrix Classical
open SymPlGH.ChannelProjection (entries)

variable {C I : Type} [Fintype C] [DecidableEq C] [Fintype I] [DecidableEq I]

omit [DecidableEq C] [DecidableEq I] in
/-- The `D`-blocks of the reverse cable on matrix coordinates. -/
theorem reverseEnd_moritaBlock (L : Matrix (C × I) (I × C) ℂ) (b a : I) (X : Matrix C C ℂ) :
    (Matrix.of fun x y => ∑ x', ∑ y', reverseEndPassage L ((x, y), b) (a, (x', y')) * X x' y') =
      (reverseEndAction L b a Xᵀ)ᵀ := by
  ext x y
  have h := congrFun (reverseEndPassage_block_mulVec L b a Xᵀ) (x, y)
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, passageBlock, entries,
    Matrix.transpose_apply] at h
  simpa only [Matrix.of_apply, Matrix.transpose_apply] using h

/-- **The reverse cable is a star representation** in the block form of the Morita chain: product
square, unit flip and adjoint square. -/
theorem reverseEnd_morita (L : Matrix (C × I) (I × C) ℂ) (laws : CheckerboardBlockProjections L) :
    let blk := fun (b a : I) (X : Matrix C C ℂ) =>
      Matrix.of fun x y => ∑ x', ∑ y', reverseEndPassage L ((x, y), b) (a, (x', y')) * X x' y'
    (∀ a b (X Y : Matrix C C ℂ), blk b a (X * Y) = ∑ k, blk k a X * blk b k Y) ∧
    (∀ a b, blk b a 1 = if a = b then 1 else 0) ∧
    (∀ a b (X : Matrix C C ℂ), blk b a Xᴴ = (blk a b X)ᴴ) := by
  intro blk
  have read (b a : I) (X : Matrix C C ℂ) : blk b a X = (reverseEndAction L b a Xᵀ)ᵀ :=
    reverseEnd_moritaBlock L b a X
  refine ⟨fun a b X Y => ?_, fun a b => ?_, fun a b X => ?_⟩
  · simp only [read]
    rw [Matrix.transpose_mul, ← reverseEndAction_mul laws, Matrix.transpose_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [Matrix.transpose_mul]
  · rw [read, Matrix.transpose_one, reverseEndAction_one laws]
    by_cases e : b = a
    · subst e; simp
    · simp [e, Ne.symm e]
  · have adj (A : Matrix C C ℂ) : reverseEndAction L b a Aᴴ = (reverseEndAction L a b A)ᴴ := by
      simp only [reverseEndAction, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul,
        (laws.hermitian a _).eq, (laws.hermitian b _).eq, Matrix.mul_assoc]
    have t1 (M : Matrix C C ℂ) : (Mᴴ)ᵀ = (Mᵀ)ᴴ := by ext; simp
    rw [read, read, t1 X, adj, t1]

end SymPlGH.CopyPartition

namespace SymPlGH.TwoSorted

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.TwoSorted.FieldReaderCycle (leftColourEmbedding controlEmbedding)
open scoped Classical Matrix Kronecker

variable {q : ℕ}

set_option maxHeartbeats 3000000 in
/-- **(Lemma 15.16) at the fine palette of a support pair**: the cable `ĉ` of the masked passage `c`
(Lemma 15.16, the charged fine crossing with the flat field `w`) through the endomorphisms of the
masked space is a placed operator of the palette, a star representation in block form, and it
keeps the range of the fine end inclusion (the invariance of the text). -/
theorem SupportFinePalette.fineCable {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
    (X : SupportFinePalette H S T)
    (CR : MaskedHadamardClassNumbering H S) (FR : MaskedDoubleHadamardForm CR) :
    let w := fun s : S => X.presentation.field.complexEmbedding (X.fieldR (CR.column.symm (CR.referenceClass, s)))
    let c := reverseEndPassage (checkerboardMatePassage (FR.chargedFineCrossing w))
    let V := FR.referenceSourceEndInclusion
    let JL := physicalPinChart (leftColourEmbedding q q) * (hadamardClassIncidence :
      Matrix (Fin (Fintype.card (Fin q) / S.card) × S) S ℂ).submatrix CR.row (Equiv.refl _)
    let JR := physicalPinChart (controlEmbedding q q) * CR.referenceMaskInclusion
    let J := orderedProductChart JR JR
    let p : X.palette.PortCurrent := X.placedFieldR.gadget.portCurrent 0
    let cur := fun x : X.palette.PortCurrent => fun _ : Fin 1 => x
    let blk := fun (b a : S) (Y : Matrix S S ℂ) =>
      Matrix.of fun x y => ∑ x', ∑ y', c ((x, y), b) (a, (x', y')) * Y x' y'
    ((∀ a b (Y Z : Matrix S S ℂ), blk b a (Y * Z) = ∑ k, blk k a Y * blk b k Z) ∧
      (∀ a b, blk b a 1 = if a = b then 1 else 0) ∧
      (∀ a b (Y : Matrix S S ℂ), blk b a Yᴴ = (blk a b Y)ᴴ)) ∧
    c * ((1 : Matrix S S ℂ) ⊗ₖ (V * Vᴴ)) = ((V * Vᴴ) ⊗ₖ (1 : Matrix S S ℂ)) * c ∧
    c ∈ X.palette.currentCodeMapBank
      (Fin.append (fun _ : Fin 1 => false) (Fin.append (fun _ : Fin 1 => true) (fun _ : Fin 1 => true)))
      (Fin.append (Fin.append (fun _ : Fin 1 => true) (fun _ : Fin 1 => true)) (fun _ : Fin 1 => false))
      (Fin.append (cur 0) (Fin.append (cur p) (cur (-p)))) (Fin.append (Fin.append (cur p) (cur (-p))) (cur 0))
      (orderedProductChart JL J) (orderedProductChart J JL) := by
  intro w c V JL JR J p cur blk
  obtain ⟨Q, R, core, hadamard, common, periodic, M, power, edge, left, right, conj, keep, finite, sLive,
    tLive, hL, hR, readL, readR, maskR, placedMaskR, readMaskR, fieldR, placedFieldR, offR, unitR, maskL,
    placedMaskL, readMaskL, fieldL, placedFieldL, offL, unitL⟩ := X
  subst core
  let emb := Q.field.complexEmbedding
  have flat (s : S) : star (w s) * w s = 1 := by
    apply unitR
    apply (CR.maskClass _).mp
    rw [Equiv.apply_symm_apply]
  have crossBlocks := FR.chargedFineCrossing_blocks w flat
  have morita := reverseEnd_morita _ crossBlocks.matePassage
  obtain ⟨G⟩ := nonempty_placedMaskedReturn (R := R) common periodic maskR placedMaskR S readMaskR
  obtain ⟨QL⟩ := G.nonempty_fineClassProjection CR FR hadamard M edge left right
  have wire := R.paid_neutralRightBankIdentity M (Fin.pos CR.anchor.val) power hadamard
  obtain ⟨_, _, _, range⟩ := QL.exists_paidFineSelfPassage FR hadamard M power edge left right conj keep
    placedMaskR readMaskR placedFieldR offR flat wire (finite _)
  refine ⟨morita, range, ?_⟩
  have lIso : JLᴴ * JL = 1 := by
    rw [show JL = physicalPinChart (leftColourEmbedding q q) * CR.fineInclusion from rfl,
      Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (physicalPinChart _)ᴴ,
      physicalPinChart_isometry, Matrix.one_mul, CR.fineInclusion_isometry]
  have rIso : JRᴴ * JR = 1 := by
    rw [show JR = physicalPinChart (controlEmbedding q q) * CR.referenceMaskInclusion from rfl,
      Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (physicalPinChart _)ᴴ,
      physicalPinChart_isometry, Matrix.one_mul, CR.referenceMaskInclusion_isometry]
  have lReal : JL.map star = JL :=
    SymmetricCycleRead.finePhysicalChart_real CR (leftColourEmbedding q q)
  have rReal : JR.map star = JR := by
    ext x i
    simp only [JR, Matrix.map_apply, Matrix.mul_apply, physicalPinChart,
      MaskedHadamardClassNumbering.referenceMaskInclusion, Matrix.of_apply, star_sum, star_mul',
      apply_ite star, star_one, star_zero]
  have placeField := placedFieldR.paid_referenceMaskDiagonal (C := CR) offR wire
  have placeFieldAdj := R.currentCodeMapBank_adjoint M edge left right conj keep placeField
  have phaseIso : (Matrix.diagonal w)ᴴ * Matrix.diagonal w = 1 := by
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    exact (congrArg Matrix.diagonal (funext flat)).trans Matrix.diagonal_one
  have rightWire : (1 : Matrix S S ℂ) ∈ R.currentCodeMapBank (fun _ : Fin 1 => true) (fun _ : Fin 1 => true)
      (cur p) (cur p) JR JR := by
    have product := R.currentCodeMapBank_series (by convert rIso) placeFieldAdj placeField
    rw [show Matrix.diagonal w * (Matrix.diagonal w)ᴴ = 1 from
      (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl S)).mp phaseIso] at product
    exact product
  have cross := QL.paid_chargedFineCrossing FR hadamard M power edge left right conj keep placedMaskR readMaskR
    placedFieldR offR wire
  change reverseEndPassage (checkerboardMatePassage (FR.chargedFineCrossing w)) ∈ _
  rw [reverseEndPassage_eq_mixed, checkerboardMatePassage_mate]
  have zeroCurrent : (0 : Fin 1 → R.PortCurrent) = cur 0 := funext fun i => Pi.zero_apply i
  have paid := R.currentCodeMapBank_doubledOneSiteProbe rIso lIso lReal cross rightWire
  simp only [rReal, zeroCurrent] at paid
  have hn : (-fun _ : Fin 1 => placedFieldR.gadget.portCurrent 0) = cur (-p) := funext fun _ => rfl
  rw [hn] at paid
  exact paid

set_option maxHeartbeats 3000000 in
/-- **(Lemma 15.16) at the fine palette of a support pair**: the masked passage `c` (the charged fine
crossing with the flat field `w`) is a placed operator of the palette, its blocks form a magic array,
every block fixes or kills the seed `w` (`c(d ⊗ w) = w ⊗ d`) and the unit passes it. -/
theorem SupportFinePalette.maskedPassage {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
    (X : SupportFinePalette H S T)
    (CR : MaskedHadamardClassNumbering H S) (FR : MaskedDoubleHadamardForm CR) :
    let w := fun s : S => X.presentation.field.complexEmbedding (X.fieldR (CR.column.symm (CR.referenceClass, s)))
    let c := FR.chargedFineCrossing w
    let JL := physicalPinChart (leftColourEmbedding q q) * (hadamardClassIncidence :
      Matrix (Fin (Fintype.card (Fin q) / S.card) × S) S ℂ).submatrix CR.row (Equiv.refl _)
    let JR := physicalPinChart (controlEmbedding q q) * CR.referenceMaskInclusion
    let p : X.palette.PortCurrent := X.placedFieldR.gadget.portCurrent 0
    let cur := fun x : X.palette.PortCurrent => fun _ : Fin 1 => x
    CheckerboardBlockProjections c ∧
      (∀ a b, passageBlock c a b *ᵥ w = if a = b then w else 0) ∧
      MatrixPassNatural unitCarrierPassage c (Matrix.of fun (_ : S) (_ : Unit) => (1 : ℂ)) ∧
      c ∈ X.palette.currentCodeMapBank (Fin.append (fun _ : Fin 1 => false) (fun _ : Fin 1 => true))
        (Fin.append (fun _ : Fin 1 => true) (fun _ : Fin 1 => false))
        (Fin.append (cur 0) (cur p)) (Fin.append (cur p) (cur 0))
        (orderedProductChart JL JR) (orderedProductChart JR JL) := by
  intro w c JL JR p cur
  obtain ⟨Q, R, core, hadamard, common, periodic, M, power, edge, left, right, conj, keep, finite, sLive,
    tLive, hL, hR, readL, readR, maskR, placedMaskR, readMaskR, fieldR, placedFieldR, offR, unitR, maskL,
    placedMaskL, readMaskL, fieldL, placedFieldL, offL, unitL⟩ := X
  subst core
  have flat (s : S) : star (w s) * w s = 1 := by
    apply unitR
    apply (CR.maskClass _).mp
    rw [Equiv.apply_symm_apply]
  obtain ⟨seed, unit⟩ := FR.chargedFineCrossing_units w flat
  obtain ⟨G⟩ := nonempty_placedMaskedReturn (R := R) common periodic maskR placedMaskR S readMaskR
  obtain ⟨QL⟩ := G.nonempty_fineClassProjection CR FR hadamard M edge left right
  have wire := R.paid_neutralRightBankIdentity M (Fin.pos CR.anchor.val) power hadamard
  exact ⟨FR.chargedFineCrossing_blocks w flat, seed, unit,
    QL.paid_chargedFineCrossing FR hadamard M power edge left right conj keep placedMaskR readMaskR
      placedFieldR offR wire⟩

end SymPlGH.TwoSorted
