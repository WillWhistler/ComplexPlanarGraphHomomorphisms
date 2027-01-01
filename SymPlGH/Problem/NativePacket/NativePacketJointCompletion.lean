module

public import SymPlGH.Problem.NativePacket.NativePacketFirstCompletion
public import SymPlGH.Problem.NativePacket.NativePacketSecondFilled
public import SymPlGH.Problem.NativePacket.NativePacketCutAssociation
public import SymPlGH.Problem.Native.NativeIdentityBankLabel
public import SymPlGH.Core.Native.NativePacketClosureNaturality

/-!
# The two original paid readers of a nonzero source-one state

The first reader is bent by the selected marked cup. The second
reader uses that filled state. The corresponding marked cap restores
the original state from the two bank vacuum coordinates.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeBankShoreData

open SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Kronecker

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I X U : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype X] [DecidableEq X]
  {lc rc : I ↪ Fin l ⊕ Fin r} {L : NativeUniformCodeModel R false lc embed} {N : NativeUniformCodeModel R true rc embed}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData N)
  {source : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  {u : Fin n → Bool} {p : Fin n → R.PortCurrent} (Y : NativeMarkedSourcePacket source one one u p X)

local notation "LAtom" => Fin L.split.blockCount
local notation "RAtom" => Fin N.split.blockCount
local notation "Id" => (1 : Matrix I I ℂ)
local notation "empty" => NativePacketCut.empty R embed
local notation "sourceL" => source one
local notation "sourceR" => PlacedCheckerboardSource.mirrorSource (source one) DL.control
local notation "cross[" s "]" => checkerboardSourceCrossing (PlacedCheckerboardSource.matrix s)
local notation "selectedL[" x "]" => DL.selectedBankPacket DR.control x (source one)
local notation "selectedR[" x "]" => DR.selectedBankPacket DL.control x sourceR
local notation "left[" x "]" => SelectedBankPacket.onLeft (source := source) (one := one) selectedL[x]
local notation "right[" x "]" => SelectedBankPacket.onRight (source := source) (one := one) selectedR[x]

/-- The nonzero fixed coupon is paid on the two original bank
cuts, is natural for both whole passages, and restores the given state. -/
theorem exists_packetJointCompletion_nonzero {ψ : X → ℂ} (live : ψ ≠ 0)
    (state : (empty).PaidMap Y.cut (Matrix.of fun x (_ : Unit) => ψ x)) :
    ∃ (rightLabel : DR.Label) (leftLabel : DL.Label) (J : Matrix X (RAtom × LAtom) ℂ),
      let B := right[rightLabel]
      let A := left[leftLabel]
      Nonempty ((B.cut.tensor A.cut).PaidMap Y.cut J) ∧
      J *ᵥ (fun (b,a) => (Pi.single DR.root 1 : RAtom → ℂ) b * (Pi.single DL.root 1 : LAtom → ℂ) a) = ψ ∧
      Y.left.operator * (Id ⊗ₖ J) = (J ⊗ₖ Id) * successiveCarrierPassage B.left.operator A.left.operator ∧
      Y.right.operator * (Id ⊗ₖ J) = (J ⊗ₖ Id) * successiveCarrierPassage B.right.operator A.right.operator := by
  obtain ⟨a,Ta,JA,⟨first⟩,firstVacuum,firstLeft,_⟩ :=
    DL.exists_packetCompletionOfNonzeroState DR.control sourceL Y.left live state
  let M := left[a]
  let A := left[Ta.inverse]
  let word := Y.successive DL.control DR.control M
  obtain ⟨α,nonzero,original,⟨filled⟩,transparent⟩ := DL.exists_secondFilledPacketState DR Y a Ta JA first
    (firstVacuum.symm ▸ live) firstLeft
  obtain ⟨b,Tb,JB,⟨second⟩,secondVacuum,secondRight,secondOther⟩ :=
    DR.exists_packetCompletionOfNonzeroState DL.control sourceR word.right nonzero filled
  let B := right[Tb.inverse]
  have mirror : cross[sourceR] = cross[sourceL]ᴴ :=
    checkerboardSourceCrossing_conjTranspose (source one).matrix
  have cube : MatrixPassNatural (successiveCablePassage word.right.operator word.left.operator)
      (successiveCablePassage word.left.operator word.right.operator) cross[sourceR]ᴴ := by
    rw [mirror,Matrix.conjTranspose_conjTranspose]
    exact word.cube
  have secondLeft := secondOther word.left transparent cube
  let S := DL.inverseTracePairing a Ta.inverse
  let cap := pairingRow Sᵀ
  have capRead : DL.inverseEvaluationRow Ta.inverse a = cap := by
    change pairingRow (DL.inverseTracePairing Ta.inverse a) = pairingRow Sᵀ
    rw [DL.inverseTracePairing_opposite]
  obtain ⟨evaluation⟩ := DL.exists_packetTraceCap Ta.inverse a
  have cutCap : (M.cut.tensor A.cut).PaidMap (empty) cap := capRead ▸ evaluation
  refine ⟨Tb.inverse,Ta.inverse,closePairedEndMatrix JB cap,⟨second.closePairedEnd cutCap⟩,?_,?_,?_⟩
  · exact (closePairedEndMatrix_restore JA S JB (DL.inverseTracePairing_unitary Ta).2 _ _
      (secondVacuum.trans original)).trans firstVacuum
  · have chart := DL.inverse_bank_trace_chart_span Ta
    let K := L.carriedAtomProbeChart Ta.inverse.selected.representative DL.root
    let V := L.carriedAtomProbeChart a.selected.representative DL.root
    have reflected : K.map (starRingEnd ℂ) * Sᵀᵀ = V.submatrix Prod.swap id := by
      rw [Matrix.transpose_transpose]
      exact chart.1
    have aRead : A.left.operator = (selectedL[Ta.inverse]).own.operator := rfl
    have mRead : M.left.operator = (selectedL[a]).own.operator := rfl
    have ownInverse := (selectedL[Ta.inverse]).ownRead
    have ownOriginal := (selectedL[a]).ownRead
    have mate := ownPassage_traceMate (Real.sqrt (Fintype.card I : ℝ) : ℂ) K V Sᵀ chart.2 reflected
    have trace := traceCap_forward Sᵀ A.left.operator M.left.operator A.left.unitary M.left.unitary
      (by simpa only [aRead,mRead,ownInverse,ownOriginal] using mate)
    have fromSecond : successiveCarrierPassage Y.left.operator M.left.operator * (Id ⊗ₖ JB) =
        (JB ⊗ₖ Id) * B.left.operator := by
      change word.left.operator * (Id ⊗ₖ JB) = (JB ⊗ₖ Id) * (selectedR[Tb.inverse]).opposite.operator
      rw [(selectedR[Tb.inverse]).oppositeRead]
      exact secondLeft
    exact closePairedEndMatrix_natural Y.left.operator M.left.operator A.left.operator B.left.operator JB cap fromSecond
        trace
  · have chart := DL.inverse_bank_trace_chart_span Ta
    let K := L.carriedAtomProbeChart Ta.inverse.selected.representative DL.root
    let V := L.carriedAtomProbeChart a.selected.representative DL.root
    have reflected : K.map (starRingEnd ℂ) * Sᵀᵀ = V.submatrix Prod.swap id := by
      rw [Matrix.transpose_transpose]
      exact chart.1
    have aRead : A.right.operator = (selectedL[Ta.inverse]).opposite.operator := rfl
    have mRead : M.right.operator = (selectedL[a]).opposite.operator := rfl
    have otherInverse := (selectedL[Ta.inverse]).oppositeRead
    have otherOriginal := (selectedL[a]).oppositeRead
    have mate := oppositePassage_traceMate K V Sᵀ cross[sourceL]
      (checkerboardSourceCrossing_block_hermitian (source one).matrix) chart.2 reflected
    have trace := traceCap_forward Sᵀ A.right.operator M.right.operator A.right.unitary M.right.unitary
      (by simpa only [aRead,mRead,otherInverse,otherOriginal] using mate)
    have fromSecond : successiveCarrierPassage Y.right.operator M.right.operator * (Id ⊗ₖ JB) =
        (JB ⊗ₖ Id) * B.right.operator := by
      change word.right.operator * (Id ⊗ₖ JB) = (JB ⊗ₖ Id) * (selectedR[Tb.inverse]).own.operator
      rw [(selectedR[Tb.inverse]).ownRead]
      exact secondRight
    exact closePairedEndMatrix_natural Y.right.operator M.right.operator A.right.operator B.right.operator JB cap
        fromSecond trace

/-- Complete any original fixed filled state using the two selected
banks. For zero, the original marked state is joined after the two
genuine vacuum caps. -/
theorem exists_packetJointCompletion {ψ : X → ℂ}
    (state : (empty).PaidMap Y.cut (Matrix.of fun x (_ : Unit) => ψ x)) :
    ∃ (rightLabel : DR.Label) (leftLabel : DL.Label) (J : Matrix X (RAtom × LAtom) ℂ),
      let B := right[rightLabel]
      let A := left[leftLabel]
      Nonempty ((B.cut.tensor A.cut).PaidMap Y.cut J) ∧
      J *ᵥ (fun (b,a) => (Pi.single DR.root 1 : RAtom → ℂ) b * (Pi.single DL.root 1 : LAtom → ℂ) a) = ψ ∧
      Y.left.operator * (Id ⊗ₖ J) = (J ⊗ₖ Id) * successiveCarrierPassage B.left.operator A.left.operator ∧
      Y.right.operator * (Id ⊗ₖ J) = (J ⊗ₖ Id) * successiveCarrierPassage B.right.operator A.right.operator := by
  by_cases live : ψ = 0
  · subst ψ
    change (empty).PaidMap Y.cut (0 : Matrix X Unit ℂ) at state
    let x := DL.identityBankLabel
    let y := DR.identityBankLabel
    obtain ⟨a⟩ := DL.exists_inverseBankVacuum DR.control x sourceL
    obtain ⟨b⟩ := DR.exists_inverseBankVacuum DL.control y sourceR
    let leftCap := DL.packetVacuumCap a
    let rightCap := DR.packetVacuumCap b
    have emptyWord : Fin.append (Fin.elim0 : Fin 0 → Bool) Fin.elim0 = Fin.elim0 :=
      funext fun i => i.elim0
    have emptyCurrents : Fin.append (0 : Fin 0 → R.PortCurrent) (0 : Fin 0 → R.PortCurrent) = 0 :=
      funext fun i => i.elim0
    let paidCaps := (rightCap.placed.parallel leftCap.placed).castOutputWord emptyWord emptyCurrents
    let G := paidCaps.series state.placed
    have vanishes : state.placed.table.map embed = 0 := by
      rw [state.read, Matrix.mul_zero, Matrix.zero_mul, smul_zero]
    refine ⟨y,x,0,⟨⟨G,state.scale * (rightCap.scale * leftCap.scale),?_⟩⟩,?_⟩
    · rw [show G = paidCaps.series state.placed from rfl, table_map_series, vanishes,
        Matrix.zero_mul, Matrix.mul_zero, Matrix.zero_mul, smul_zero]
    · simp only [Matrix.zero_mulVec, Matrix.kronecker_zero, Matrix.zero_kronecker,
        Matrix.mul_zero, Matrix.zero_mul, and_self]
  · exact DL.exists_packetJointCompletion_nonzero DR Y live state

end SymPlGH.TwoSorted.NativeBankShoreData
