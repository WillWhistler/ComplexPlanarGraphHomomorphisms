module

public import SymPlGH.Problem.Native.NativeBankCarrier
public import SymPlGH.Problem.BankInterchangeNaturality

/-!
# The actual two-shore bank interchange

At the original source crossing, the left current is the old
carrier for right-current transport. The returned support selects
the right output label. The left label and its marked cut persist.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.Core SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I : Type} [Fintype I] [DecidableEq I] {leftSide rightSide : Bool}
  {leftColour rightColour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  (L : NativeUniformCodeModel R leftSide leftColour embed)
  (N : NativeUniformCodeModel R rightSide rightColour embed)

local notation "LAtom" => Fin L.split.blockCount
local notation "RAtom" => Fin N.split.blockCount
local notation "hostL" => neutralChannelWord leftSide
local notation "hostR" => neutralChannelWord rightSide
local notation "Source" => PlacedCheckerboardSource R leftSide rightSide leftColour rightColour embed
local notation "Id" => (1 : Matrix I I ℂ)
local notation "own[" J "]" => checkerboardCurrentOppositePassage (Real.sqrt (Fintype.card I : ℝ) : ℂ) J
local notation "cross[" a "]" => checkerboardSourceCrossing (PlacedCheckerboardSource.matrix a)
local notation "opp[" J "," a "]" => restrictProbePassage J (mixedProbePassage cross[a] cross[a])

/-- The forward map sorts the original two bank entries. The
compiler expands them in their original order by its genuine
adjoint, which preserves both passages and the two vacua. -/
structure BankCurrentInterchange
    (leftControl : CheckerboardEncoderControl R leftSide leftColour embed)
    (rightControl : CheckerboardEncoderControl R rightSide rightColour embed)
    {leftRoot : LAtom} {rightRoot : RAtom} {leftClasses rightClasses : Setoid I}
    (left : ActualCurrentBank L leftRoot leftClasses) (right : ActualCurrentBank N rightRoot rightClasses)
    (source : Source) where
  output : ActualCurrentBank N rightRoot rightClasses
  forward : Matrix (RAtom × LAtom) (LAtom × RAtom) ℂ
  iso : forwardᴴ * forward = 1
  coiso : forward * forwardᴴ = 1
  vacuum : forward *ᵥ Pi.single (leftRoot,rightRoot) 1 = Pi.single (rightRoot,leftRoot) 1
  adjointVacuum : forwardᴴ *ᵥ Pi.single (rightRoot,leftRoot) 1 = Pi.single (leftRoot,rightRoot) 1
  placed : MarkedRectangularOperator R (Fin.append hostL hostR) (Fin.append hostR hostL) 0 0
  scale : P.field.Kˣ
  read :
    let J := L.physicalCarriedAtomChart left.selected.representative leftRoot
    let K := N.physicalCarriedAtomChart right.selected.representative rightRoot
    let T := N.physicalCarriedAtomChart output.selected.representative rightRoot
    placed.table.map embed = embed (scale : P.field.K) •
      (orderedProductChart T J * forward * (orderedProductChart J K)ᴴ) ∧
    (placed.adjoint rightControl.mirror).table.map embed = embed (rightControl.conjugate (scale : P.field.K)) •
      (orderedProductChart J K * forwardᴴ * (orderedProductChart T J)ᴴ)
  naturalLeft :
    let leftChart := L.carriedAtomProbeChart left.selected.representative leftRoot
    let rightChart := N.carriedAtomProbeChart right.selected.representative rightRoot
    let outChart := N.carriedAtomProbeChart output.selected.representative rightRoot
    let mirror := source.mirrorSource leftControl
    let start := successiveCarrierPassage own[leftChart] opp[rightChart,mirror]
    let finish := successiveCarrierPassage opp[outChart,mirror] own[leftChart]
    finish * (Id ⊗ₖ forward) = (forward ⊗ₖ Id) * start ∧
    start * (Id ⊗ₖ forwardᴴ) = (forwardᴴ ⊗ₖ Id) * finish
  naturalRight :
    let leftChart := L.carriedAtomProbeChart left.selected.representative leftRoot
    let rightChart := N.carriedAtomProbeChart right.selected.representative rightRoot
    let outChart := N.carriedAtomProbeChart output.selected.representative rightRoot
    let start := successiveCarrierPassage opp[leftChart,source] own[rightChart]
    let finish := successiveCarrierPassage own[outChart] opp[leftChart,source]
    finish * (Id ⊗ₖ forward) = (forward ⊗ₖ Id) * start ∧
    start * (Id ⊗ₖ forwardᴴ) = (forwardᴴ ⊗ₖ Id) * finish

variable [Nonempty I]

/-- Both fixed-bank entries admit an actual source-one interchange.
No output bank label or square for that interchange is supplied. -/
theorem exists_bankCurrentInterchange
    (leftControl : CheckerboardEncoderControl R leftSide leftColour embed)
    (rightControl : CheckerboardEncoderControl R rightSide rightColour embed)
    (rightTyped : ∀ i, shoreSide (rightColour i) = rightSide)
    (leftFinite : (ResidueBoundaryGadget.rays R (operatorContour hostL hostL)).Finite)
    (leftSite : (ResidueBoundaryGadget.rays R hostL).Finite)
    (rightFinite : (ResidueBoundaryGadget.rays R (operatorContour hostR hostR)).Finite)
    (rightSite : (ResidueBoundaryGadget.rays R hostR).Finite)
    (leftRoot : LAtom) (rightRoot : RAtom)
    (leftLine : L.split.codeAtom leftRoot *ᵥ (1 : I → ℂ) = 1)
    (rightLine : ∀ a, N.split.codeAtom a *ᵥ (1 : I → ℂ) = if a = rightRoot then 1 else 0)
    (leftClasses rightClasses : Setoid I)
    (leftSize rightSize : ℕ) (LeftLive : 0 < leftSize) (RightLive : 0 < rightSize)
    (leftSizes : ∀ i, (matrixAverageClass leftClasses i).card = leftSize)
    (rightSizes : ∀ i, (matrixAverageClass rightClasses i).card = rightSize)
    (leftAverage : L.split.codeAtom leftRoot = (matrixClassAverage leftClasses).map Complex.ofReal)
    (rightAverage : N.split.codeAtom rightRoot = (matrixClassAverage rightClasses).map Complex.ofReal)
    (left : ActualCurrentBank L leftRoot leftClasses) (right : ActualCurrentBank N rightRoot rightClasses)
    (source : Source)
    (leftIdentity : MarkedRectangularOperator R (fun _ : Fin 1 => leftSide) (fun _ : Fin 1 => leftSide) 0 0)
    (rightIdentity : MarkedRectangularOperator R (fun _ : Fin 1 => rightSide) (fun _ : Fin 1 => rightSide) 0 0)
    (lScale rScale : P.field.Kˣ)
    (leftRead : leftIdentity.table.map embed = embed (lScale : P.field.K) •
      (physicalPinChart (singleHostNumbering leftColour) * (physicalPinChart (singleHostNumbering leftColour))ᴴ))
    (rightRead : rightIdentity.table.map embed = embed (rScale : P.field.K) •
      (physicalPinChart (singleHostNumbering rightColour) * (physicalPinChart (singleHostNumbering rightColour))ᴴ)) :
    Nonempty (BankCurrentInterchange L N leftControl rightControl left right source) := by
  let _ : Nonempty LAtom := ⟨leftRoot⟩
  let M := left.selected
  let V := right.selected
  let leftChart := L.carriedAtomProbeChart M.representative leftRoot
  let leftOwn := own[leftChart]
  let leftOpp := opp[leftChart,source]
  let rightChart := N.carriedAtomProbeChart V.representative rightRoot
  let mirror := source.mirrorSource leftControl
  let src := fun _ : Bool => mirror
  obtain ⟨p,lAtoms⟩ := L.carriedCurrent_atomPermutation_of_channel leftControl leftFinite leftRoot leftLine M
  obtain ⟨old,chart,passage,cube⟩ := L.exists_bankCurrent_asOldPassage leftControl rightControl.complete
    leftFinite leftSite leftSize LeftLive leftSizes leftAverage M p lAtoms source source
    rightIdentity rScale rightRead
  obtain ⟨T⟩ := N.exists_nativeWholeCurrentTransport rightControl rightTyped rightFinite rightSite rightRoot
    rightLine rightClasses rightSize RightLive rightSizes rightAverage V old leftOwn src src (fun _ => cube)
    leftIdentity lScale leftRead
  let W := T.outputBankLabel.selected
  let outChart := N.carriedAtomProbeChart W.representative rightRoot
  let β := T.bankTransport
  have rightMarked : N.split.codeAtom rightRoot *ᵥ (1 : I → ℂ) = 1 :=
    (rightLine rightRoot).trans (ite_eq_left rfl)
  obtain ⟨atoms,_,_,_,_,slides,iso,coiso,mark,_,read,adjointRead⟩ := T.read_inBankChart rightMarked
  rw [chart] at read adjointRead
  let sourceVac : Matrix (LAtom × RAtom) LAtom ℂ :=
    cornerRegisterEmbedding (sourceVacuum (X := LAtom) rightRoot)
  let targetVac : Matrix (RAtom × LAtom) LAtom ℂ :=
    cornerRegisterEmbedding (targetVacuum (X := LAtom) rightRoot)
  have vac : β *ᵥ Pi.single (leftRoot,rightRoot) 1 = Pi.single (rightRoot,leftRoot) 1 := by
    have applyMark := congrArg (· *ᵥ (Pi.single leftRoot 1 : LAtom → ℂ)) mark
    have leftReadVac : sourceVac *ᵥ Pi.single leftRoot 1 = Pi.single (leftRoot,rightRoot) 1 := by
      rw [Matrix.mulVec_single_one]
      ext ⟨a,b⟩
      change (if (a,b) = (leftRoot,rightRoot) then (1 : ℂ) else 0) =
        (Pi.single (leftRoot,rightRoot) 1 : LAtom × RAtom → ℂ) (a,b)
      by_cases same : (a,b) = (leftRoot,rightRoot) <;> simp [same]
    have rightReadVac : targetVac *ᵥ Pi.single leftRoot 1 = Pi.single (rightRoot,leftRoot) 1 := by
      rw [Matrix.mulVec_single_one]
      ext ⟨a,b⟩
      change (if (a,b) = (rightRoot,leftRoot) then (1 : ℂ) else 0) =
        (Pi.single (rightRoot,leftRoot) 1 : RAtom × LAtom → ℂ) (a,b)
      by_cases same : (a,b) = (rightRoot,leftRoot) <;> simp [same]
    change (β * sourceVac) *ᵥ (Pi.single leftRoot 1) = targetVac *ᵥ Pi.single leftRoot 1 at applyMark
    rwa [← Matrix.mulVec_mulVec, leftReadVac, rightReadVac] at applyMark
  have backVac : βᴴ *ᵥ Pi.single (rightRoot,leftRoot) 1 = Pi.single (leftRoot,rightRoot) 1 := by
    have eq := congrArg (βᴴ *ᵥ ·) vac
    change βᴴ *ᵥ (β *ᵥ Pi.single (leftRoot,rightRoot) 1) = βᴴ *ᵥ Pi.single (rightRoot,leftRoot) 1 at eq
    rw [Matrix.mulVec_mulVec, show βᴴ * β = 1 from iso, Matrix.one_mulVec] at eq
    exact eq.symm
  let A := old.passage
  let S := secondProbeExchange A
  obtain ⟨_,sCoiso⟩ :=
    reindexPassage_unitary (Equiv.prodComm LAtom I) (Equiv.prodComm I LAtom) A old.iso old.coiso
  have herm (z i : I) : (oldCarrierPassageBlock A z i).IsHermitian :=
    (passageBlock_projection_of_copyNatural S sCoiso old.copyNatural z i).1
  obtain ⟨q,vAtoms⟩ := N.carriedCurrent_atomPermutation_of_channel rightControl rightFinite rightRoot rightMarked V
  have ownSquare :=
    N.carriedAtomProbeChart_ownTransport rightRoot rightSite V.representative W.representative V.iso W.iso
      q T.atomPermutation vAtoms atoms rightClasses rightSize RightLive rightSizes rightAverage
      V.componentPermutation W.componentPermutation V.components W.components A old.iso old.coiso herm
      old.copyNatural β slides
  obtain ⟨vRight,vLeft,vRange⟩ := N.carriedAtomProbeChart_sameLiftRange_of_components rightRoot rightSite
    V.representative V.iso q vAtoms rightClasses rightSize RightLive rightSizes rightAverage V.componentPermutation
        V.components
  obtain ⟨wRight,wLeft,wRange⟩ := N.carriedAtomProbeChart_sameLiftRange_of_components rightRoot rightSite
    W.representative W.iso T.atomPermutation atoms rightClasses rightSize RightLive rightSizes rightAverage
    W.componentPermutation W.components
  have vPass := checkerboardCurrentOppositePassage_unitary _ rightChart vLeft vRight vRange
  have wPass := checkerboardCurrentOppositePassage_unitary _ outChart wLeft wRight wRange
  have ownNatural := bankInterchange_ownNaturality own[rightChart] own[outChart] A β vPass.2 wPass.1 iso coiso ownSquare
  have readA : Aᴴ = leftOpp := by
    change old.passageᴴ = leftOpp
    rw [passage, Matrix.conjTranspose_conjTranspose]
  obtain ⟨oppNatural,_,_,_⟩ := N.nativeBasedCurrentTransport_oppositeSquare rightControl rightFinite rightRoot
    V.representative W.representative V.iso V.coiso W.iso W.coiso V.channel W.channel
    V.projector W.projector V.projectorScale W.projectorScale V.projectorRead W.projectorRead
    A leftOwn old.iso old.coiso herm β slides mirror.hadamard mirror.hadamard mirror.hadamard mirror.hadamard
    cube cube mirror.placed mirror.placed mirror.placed mirror.placed leftIdentity
    mirror.scale mirror.scale mirror.scale mirror.scale lScale mirror.read mirror.read mirror.read mirror.read leftRead
  let lIn := successiveCarrierPassage leftOwn opp[rightChart,mirror]
  let lOut := successiveCarrierPassage opp[outChart,mirror] leftOwn
  let rIn := successiveCarrierPassage leftOpp own[rightChart]
  let rOut := successiveCarrierPassage own[outChart] leftOpp
  have rNatural : rOut * (Id ⊗ₖ β) = (β ⊗ₖ Id) * rIn := by
    rw [show rOut = successiveCarrierPassage own[outChart] leftOpp from rfl,
      show rIn = successiveCarrierPassage leftOpp own[rightChart] from rfl, ← readA]
    exact ownNatural
  exact ⟨{
    output := T.outputBankLabel
    forward := β
    iso := iso
    coiso := coiso
    vacuum := vac
    adjointVacuum := backVac
    placed := T.placed
    scale := T.scale
    read := ⟨read,adjointRead⟩
    naturalLeft := ⟨oppNatural,unitaryCarrierMap_adjoint lIn lOut β iso coiso oppNatural⟩
    naturalRight := ⟨rNatural,unitaryCarrierMap_adjoint rIn rOut β iso coiso rNatural⟩ }⟩

end SymPlGH.TwoSorted
