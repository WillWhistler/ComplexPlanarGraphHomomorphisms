module

public import SymPlGH.Problem.NativePacket.NativePacketCompletionPay
public import SymPlGH.Problem.NativePacket.NativePacketReversedPassage
public import SymPlGH.Problem.Native.NativeBankEntryPlacement
public import SymPlGH.Problem.Checkerboard.CheckerboardPacketEndTables

/-!
# The original selected bank at one source

The same selected occupied projector supplies both marked passages.
Its two bank actions and its source cube are read on that chart.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeBankShoreData

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {side oppositeSide : Bool}
  {colour oppositeColour : I ↪ Fin l ⊕ Fin r}
  {C : NativeUniformCodeModel R side colour embed} (D : NativeBankShoreData C)
  (probe : CheckerboardEncoderControl R oppositeSide oppositeColour embed)

local notation "host" => neutralChannelWord side
local notation "Atom" => Fin C.split.blockCount
local notation "Source" => PlacedCheckerboardSource R side oppositeSide colour oppositeColour embed
local notation "cross[" p "]" => checkerboardSourceCrossing (PlacedCheckerboardSource.matrix p)
local notation "bank[" x
    "]" => C.carriedAtomProbeChart (NativeBasedCurrentPlacement.representative (ActualCurrentBank.selected x)) D.root
local notation "own[" x "]" => checkerboardCurrentOppositePassage (Real.sqrt (Fintype.card I : ℝ) : ℂ) bank[x]
local notation "other[" x "," s "]" => restrictProbePassage bank[x] (mixedProbePassage cross[s] cross[s])

/-- Both passages are the actual ones on the selected chart. -/
structure SelectedBankPacket (x : D.Label) (source : Source) where
  own : NativePacketPassage (D.labelPacketCut x) side colour
  opposite : NativePacketPassage (D.labelPacketCut x) oppositeSide oppositeColour
  ownRead : own.operator = own[x]
  oppositeRead : opposite.operator = other[x,source]
  cube : NativeSourceCube cross[source] cross[source] own.operator opposite.operator

private theorem appendZero (m n : ℕ) :
    Fin.append (0 : Fin m → R.PortCurrent) (0 : Fin n → R.PortCurrent) = 0 := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · exact Fin.append_left _ _ j
  · exact Fin.append_right _ _ j

private def fromNeutralReverse {s : Bool} {c : I ↪ Fin l ⊕ Fin r}
    (control : CheckerboardEncoderControl R s c embed) (x : D.Label)
    (op : Matrix (Atom × I) (I × Atom) ℂ) (blocks : CheckerboardBlockProjections op)
    (G : MarkedRectangularOperator R (Fin.append host (fun _ : Fin 1 => s))
      (Fin.append (fun _ : Fin 1 => s) host) 0 0) (scale : P.field.Kˣ)
    (read : let H := physicalPinChart (singleHostNumbering c)
      let J := C.physicalCarriedAtomChart x.selected.representative D.root
      G.table.map embed = embed (scale : P.field.K) • (orderedProductChart H J * opᴴ * (orderedProductChart J H)ᴴ)) :
    NativePacketPassage (D.labelPacketCut x) s c := by
  let turned := G.castWordsAndCurrents rfl rfl (appendZero (R := R) 2 1).symm (appendZero (R := R) 1 2).symm
  exact NativePacketPassage.ofReverse control (D.labelPacketCut x) op blocks turned scale (by
    rw [show turned.table = G.table from table_castWordsAndCurrents _ _ _ _ _, D.labelPacketCut_chart]
    exact read)

include probe in
/-- Use the selected original bank projector and the two literal
host crossings at a given source. -/
theorem exists_selectedBankPacket (x : D.Label) (source : Source) : Nonempty (D.SelectedBankPacket x source) := by
  let M := x.selected
  have line : C.split.codeAtom D.root *ᵥ (1 : I → ℂ) = 1 := (D.line D.root).trans (ite_eq_left rfl)
  obtain ⟨p,atoms⟩ := C.carriedCurrent_atomPermutation_of_channel D.control D.finiteHost D.root line M
  have blockOwn := (C.carriedAtomProbeChart_ownPassage_of_components D.root D.finiteSite
    M.representative M.iso p atoms D.classes D.size D.sizeLive D.sizes D.average
    M.componentPermutation M.components).2.2.2
  obtain ⟨G,g,readG⟩ := C.exists_markedBankOwnPassage D.control M
  obtain ⟨old,oldChart,old_read,cube,blockOpposite⟩ := C.exists_bankCurrent_asOldPassage_withBlocks
    D.control probe.complete D.finiteHost D.finiteSite D.size D.sizeLive D.sizes D.average
    M p atoms source source probe.wire probe.wireScale probe.table_map_wireProjection
  let A := D.fromNeutralReverse D.control x own[x] blockOwn G g readG
  have marked := old.passageRead
  rw [oldChart,old_read] at marked
  let B := D.fromNeutralReverse probe x other[x,source] blockOpposite old.placed old.passageScale marked
  have mirrors : cross[source.mirrorSource D.control] = cross[source]ᴴ :=
    checkerboardSourceCrossing_conjTranspose source.matrix
  change NativeSourceCube cross[source.mirrorSource D.control] cross[source.mirrorSource D.control]
    old.passageᴴ own[x] at cube
  rw [old_read,Matrix.conjTranspose_conjTranspose,mirrors] at cube
  have unitary := checkerboardSourceCrossing_unitary source.hadamard
  have backward := cube.adjoint_sources (by rw [Matrix.conjTranspose_conjTranspose]; exact unitary.1)
    (by rw [Matrix.conjTranspose_conjTranspose]; exact unitary.2)
  refine ⟨⟨A,B,rfl,rfl,?_⟩⟩
  change NativeSourceCube cross[source] cross[source] own[x] other[x,source]
  simpa only [Matrix.conjTranspose_conjTranspose] using backward

/-- Choose the two originally placed passages together on the same
selected bank entry. -/
def selectedBankPacket (x : D.Label) (source : Source) : D.SelectedBankPacket x source :=
  Classical.choice (D.exists_selectedBankPacket probe x source)

end SymPlGH.TwoSorted.NativeBankShoreData

namespace SymPlGH.TwoSorted.NativeBankShoreData.SelectedBankPacket

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {L : NativeUniformCodeModel R false lc embed} {N : NativeUniformCodeModel R true rc embed}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData N}
  {source : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}

/-- The left-bank entry reads the global source in its given order. -/
def onLeft {x : DL.Label} (A : DL.SelectedBankPacket x (source one)) :
    NativeMarkedSourcePacket source one one (neutralChannelWord false) 0 (Fin L.split.blockCount) where
  cut := DL.labelPacketCut x
  left := A.own
  right := A.opposite
  cube := A.cube

/-- The right-bank entry reads the same global source with its
opposite shore as the first physical carrier. -/
def onRight {x : DR.Label} (B : DR.SelectedBankPacket x ((source one).mirrorSource DL.control)) :
    NativeMarkedSourcePacket source one one (neutralChannelWord true) 0 (Fin N.split.blockCount) where
  cut := DR.labelPacketCut x
  left := B.opposite
  right := B.own
  cube := by
    let S := checkerboardSourceCrossing (source one).matrix
    have mirror : checkerboardSourceCrossing ((source one).mirrorSource DL.control).matrix = Sᴴ :=
      checkerboardSourceCrossing_conjTranspose (source one).matrix
    have cube := B.cube
    rw [mirror] at cube
    have unitary := checkerboardSourceCrossing_unitary (source one).hadamard
    have reflected := cube.adjoint_sources
      (by rw [Matrix.conjTranspose_conjTranspose]; exact unitary.1)
      (by rw [Matrix.conjTranspose_conjTranspose]; exact unitary.2)
    simpa only [Matrix.conjTranspose_conjTranspose] using reflected

end SymPlGH.TwoSorted.NativeBankShoreData.SelectedBankPacket
