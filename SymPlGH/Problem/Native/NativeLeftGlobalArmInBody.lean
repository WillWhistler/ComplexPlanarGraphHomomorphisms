module

public import SymPlGH.Problem.Native.NativeLeftGlobalArm
public import SymPlGH.Problem.Initial.InitialLeftMirrorBody

/-!
# The original left arm with its common source-one exit

Keep the old matched split coordinates and the same pair of host
rails. The arm exits through the actual common roster slot; its
placement retains the two individual old read and write receipts.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.TwoSorted.FramedProductData

open SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.TwoSorted.RightCarryLabel SymPlGH.Envelope
open SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers SymPlGH.TwoSorted.NativePacketCut
open scoped Classical Matrix Kronecker

section Restore

variable {n m q : ℕ} {P : Presentation q q} {R : ResiduePalette P} (D : FramedProductData P R)
  {u : Fin n → Bool} {v : Fin m → Bool}
  {p : Fin n → D.transpose.residuePalette.PortCurrent} {t : Fin m → D.residuePalette.PortCurrent}
  (T : MarkedRectangularOperator D.residuePalette (Bool.not ∘ u) v (Prod.swap ∘ p) t)

def restoreForBody : MarkedRectangularOperator D.transpose.residuePalette u (Bool.not ∘ v) p (Prod.swap ∘ t) :=
  (D.transverseRectangle T.swapShores).castWordsAndCurrents (funext fun j => Bool.not_not (u j)) rfl
    (funext fun j => Prod.swap_swap (p j)) rfl

private theorem restoreForBody_table :
    (restoreForBody D T).table.map D.transpose.presentation.field.complexEmbedding =
      (T.table.map D.presentation.field.complexEmbedding).submatrix (swapPacketPins m).symm
          (swapPacketPins n).symm := by
  let G := D.transverseRectangle T.swapShores
  have cast := table_castWordsAndCurrents G (funext fun j => Bool.not_not (u j)) rfl
    (funext fun j => Prod.swap_swap (p j)) rfl
  have raw := cast.trans (D.table_transverseRectangle T.swapShores)
  exact (congrArg (fun A => A.map D.transpose.presentation.field.complexEmbedding) raw).trans
    (table_map_swapShores (embed := D.presentation.field.complexEmbedding) T)

end Restore

variable {q period phasePeriod : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R} [Nonempty (Fin q)]
  {LM : NativeUniformCodeModel (P := D.transpose.presentation) D.transpose.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
    D.presentation.field.complexEmbedding}
  {QM : NativeUniformCodeModel (P := D.transpose.presentation) D.transpose.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
    D.presentation.field.complexEmbedding}
  {Q : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding}
  (ML : NativeBankShoreData LM) (MR : NativeBankShoreData QM)
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData Q)
  (M : D.transpose.RightEntranceCarriers MR.control period phasePeriod)
  (C : D.RightEntranceCarriers DR.control period phasePeriod)
  (divides : phasePeriod ∣ period) (tag : RightCarryLabel period phasePeriod)
  (base one : NativeSourceUnit period phasePeriod)

local notation "Colour" => Fin q ⊕ Fin q
local notation "pal" => D.transpose.residuePalette
local notation "K" => D.presentation.field.K
local notation "KM" => D.transpose.presentation.field.K
local notation "emb" => D.presentation.field.complexEmbedding
local notation "mirror" => D.transpose.presentation.field.complexEmbedding
local notation "old" => M.basedFinePacketCut ML MR base tag
local notation "segment" => originalLeftGlobalSegment ML MR DL DR M C divides tag
local notation "enc" => (M.carryRosterAt ML MR base).encoding tag
local notation
    "classAt" => fieldReaderClass (rightPowerConjugateRows (P := D.transpose.presentation) MR.control.conjugate 2)

variable (E : NativeSourceOneEncoding one (originalLeftGlobalSegment ML MR DL DR M C divides tag).packet)

local notation "F" => originalLeftGlobalArmWrite ML MR DL DR M C divides tag base one E

/-- The actual global exit, drawn inside the existing mirror left
body so its downstream physical pin names stay in output order. -/
def leftGlobalArmMirrorRectangle : MarkedRectangularOperator (pal) (enc).word (Bool.not ∘ E.word)
    (enc).currents (Prod.swap ∘ E.currents) :=
  restoreForBody D (F).placed

theorem mirrorBridge_column (i : (segment).Index) :
    (leftGlobalArmMirrorRectangle ML MR DL DR M C divides tag base one E).table.map mirror *ᵥ
      (((old).gauge : ℂ) • (old).chart.col i) =
      mirror (show KM from ((F).scale : K)) •
        (((E.encoded.cut.gauge : ℂ) • E.ambientInclusion.col i) ∘ (swapPacketPins _).symm) := by
  let inlet := (swapPacketPins (l := q) (r := q) (enc).arity).symm
  let outlet := (swapPacketPins (l := q) (r := q) E.arity).symm
  let a := ((old).gauge : ℂ) • (old).chart.col i
  let M₁ := (F).placed.table.map emb
  have table : (leftGlobalArmMirrorRectangle ML MR DL DR M C divides tag base one E).table.map mirror =
      M₁.submatrix outlet inlet := restoreForBody_table D (F).placed
  have read := originalLeftGlobalArmWrite_column ML MR DL DR M C divides tag base one E i
  change (M₁ *ᵥ (a ∘ inlet.symm)) = _ at read
  calc
    _ = (M₁.submatrix outlet inlet) *ᵥ a := congrArg (· *ᵥ a) table
    _ = (M₁ *ᵥ (a ∘ inlet.symm)) ∘ outlet := Matrix.submatrix_mulVec_equiv M₁ a outlet inlet
    _ = _ := congrArg (· ∘ outlet) read

/-- The actual original left arm and both host rails in the
common cut layout. Only the charged old leg changes its encoding. -/
def originalLeftGlobalArmLeaf : LeftMirrorBody ML MR M base tag where
  arity := E.arity+2
  word := Fin.append (Bool.not ∘ E.word) (Fin.append (fun _ : Fin 1 => true) (fun _ : Fin 1 => true))
  currents := Fin.append (Prod.swap ∘ E.currents) (Fin.append (fun _ : Fin 1 => 1) (fun _ : Fin 1 => -1))
  placed := (leftGlobalArmMirrorRectangle ML MR DL DR M C divides tag base one E).parallel M.leftMirrorEntranceHostLeaf
  scale := (show KMˣ from (F).scale) * (show KMˣ from M.originalLeftEntranceHostLeafUnit)
  column i := orderedColumn (((E.encoded.cut.gauge : ℂ) • E.ambientInclusion.col ((classAt) i)) ∘
      (swapPacketPins _).symm)
    ((leftMirrorEntranceHostLeafChart (q := q)).col i)
  read i := by
    let a := (((old).gauge : ℂ) • (old).chart.col ((classAt) i))
    let b := MR.control.hostPacketCut.chart.col i
    let G₁ := leftGlobalArmMirrorRectangle ML MR DL DR M C divides tag base one E
    have source : M.leftMirrorInputColumn ML MR base tag i = orderedColumn a b :=
      M.leftMirrorInputColumn_read ML MR base tag i
    rw [source]
    refine (table_map_parallel_mulVec G₁ M.leftMirrorEntranceHostLeaf mirror a b).trans ?_
    have paid := congrArg (fun T : Matrix (Fin 2 → Colour) (Fin q) ℂ => T.col i)
      (M.leftMirrorEntranceHostLeafChart_read C.hadamard)
    change (M.leftMirrorEntranceHostLeaf).table.map mirror *ᵥ b =
      mirror (show KM from (M.originalLeftEntranceHostLeafUnit : K)) •
        (leftMirrorEntranceHostLeafChart (q := q)).col i at paid
    dsimp only [G₁,a]
    rw [mirrorBridge_column ML MR DL DR M C divides tag base one E,paid,orderedColumn_smul,Units.val_mul,map_mul]

end SymPlGH.TwoSorted.FramedProductData
