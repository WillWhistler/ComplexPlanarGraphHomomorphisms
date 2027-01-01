module

public import SymPlGH.Core.OrderedCodePassageSquares
public import SymPlGH.Problem.Native.NativeBankCodePassage
public import SymPlGH.Problem.Native.NativeCodeRegularLetter
public import SymPlGH.Problem.Native.NativeMixedSourceReference
public import SymPlGH.Problem.Checkerboard.CheckerboardPacketEndTables

/-!
# The regular reference passes an original bank letter

Finite type supplies the cofacial self-braid on the two ambient
source rails. Its restriction, COPY and adjoint all use the
same selected current projector and the same original code chart.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FramedProductData

open SymPlGH CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator Matrix
open scoped Classical Matrix

variable {l r width n : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  (D : FramedProductData P R)
  {I C U : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype C] [DecidableEq C] [Nonempty C]
  {side codeSide : Bool} {colour : I ↪ Fin l ⊕ Fin r} {start stop : U}
  {S : CodeDiagramSeed C}

local notation "pal" => D.residuePalette
local notation "emb" => D.presentation.field.complexEmbedding
local notation "host" => neutralChannelWord side
local notation "site" => (fun _ : Fin 1 => side)
local notation "codeWord" => (fun _ : Fin (width*1) => codeSide)
local notation "H" => physicalPinChart (singleHostNumbering colour)

variable {Q : NativeUniformCodeModel D.residuePalette side colour D.presentation.field.complexEmbedding}
  (B : NativeBankShoreData Q) (x : B.Label)
  (A : NativeCodeDiagramPlacement D.residuePalette codeSide width D.presentation.field.complexEmbedding S)

local notation "J" => (Matrix.submatrix (A.inclusion 1) id (Equiv.symm (oneCodeIndex C)))
local notation "Probe" => NativeProbePlacement (I := I) (D := C) pal colour emb side codeWord J
local notation "Code[" i "]" => (NativeCodeDiagramPlacement.occupiedReference A i)

/-- The regular reference chart of the bank. -/
def bankReference : NativeReferenceChart D.residuePalette D.presentation.field.complexEmbedding where
  width := 2
  shore := host
  currents := 0
  Label := Fin Q.split.blockCount
  finite := inferInstance
  discrete := inferInstance
  cut := B.labelPacketCut x


set_option backward.isDefEq.respectTransparency.types false in
/-- The reindexed occupied cut of a probe. -/
def occupiedOneCode (V : Probe) :
    NativePacketCut.OrderedReindex (NativeProbePlacement.occupiedCut V)
      (NativeReferenceChart.cut (A.occupiedReference 1)) where
  arity := rfl
  labels := oneCodeIndex C
  shore := rfl
  currents := rfl
  gauge := rfl
  chart := by
    ext pins t
    change A.inclusion 1 pins ((oneCodeIndex C).symm ((oneCodeIndex C) t)) = A.inclusion 1 pins t
    rw [Equiv.symm_apply_apply]

/-- The selected bank label's two physical source rails in the
original occupied code coordinates. -/
def bankLetterCodePassage (V : U → Probe) :
    Matrix (Fin Q.split.blockCount × C) (C × Fin Q.split.blockCount) ℂ :=
  restrictProbePassage (Q.carriedAtomProbeChart x.selected.representative B.root)
    (mixedProbePassage (V start).passage (V stop).passage)

local notation "bankPass[" V "]" => D.bankLetterCodePassage B x A (start := start) (stop := stop) V

set_option backward.isDefEq.respectTransparency.types false in
/-- Read a single code generator on the original selected bank
current, retaining its block projection laws and the exact price
of its marked crossing. -/
theorem exists_bankLetterOneCode (V : U → Probe) :
    let carrier := D.bankReference B x
    let pass := bankPass[V]
    CheckerboardBlockProjections pass ∧
      ∃ one : (Code[1].cut.tensor carrier.cut).PaidMap (carrier.cut.tensor Code[1].cut)
        (orderedCablePassage pass 1),
        (one.scale : D.presentation.field.K) =
          ((carrier.cut.projectorScale : D.presentation.field.K) * (V start).identityScale) *
            (((B.control.wireScale : D.presentation.field.K)^2 * (V start).placementScale *
              (V stop).placementScale) * ((V start).identityScale * carrier.cut.projectorScale)) := by
  intro carrier pass
  obtain ⟨laws,cross,price⟩ := B.exists_label_mixedSourceProbe x (V start) (V stop)
  let tag := occupiedOneCode D A (V start)
  let idTag := NativePacketCut.OrderedReindex.refl carrier.cut
  let placed := (idTag.tensor tag).output ((tag.tensor idTag).input cross)
  let one : (Code[1].cut.tensor carrier.cut).PaidMap (carrier.cut.tensor Code[1].cut)
      (orderedCablePassage pass 1) := ⟨placed.placed,placed.scale,by
    rw [orderedCablePassage_one]
    exact placed.read⟩
  refine ⟨laws,one,?_⟩
  change (cross.scale : D.presentation.field.K) = _
  exact price

variable (square : S.exchange * S.exchange = 1) (braid : SatisfiesAdjacentBraid S.exchange)
  (self : S.exchangeᴴ = S.exchange)
  (fixed : ∀ c x, S.exchange x (fun _ => c) = if x = (fun _ => c) then 1 else 0)
  (copy : SatisfiesCopyNaturality S.exchange)

local notation "O" => Subtype.val (physicalDistinctTupleProjection (n := n) S.exchange square braid self fixed copy)
local notation "Regular" => (fun _ : U => Code[n+2])

end SymPlGH.TwoSorted.FramedProductData
