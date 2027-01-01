module

public import SymPlGH.Problem.Native.NativeSelectedBankPacket
public import SymPlGH.Problem.NativePacket.NativePacketTracePair
public import SymPlGH.Problem.Native.NativeBankTraceMates
public import SymPlGH.Problem.Native.NativeSuccessiveSourcePacket
public import SymPlGH.Core.Native.NativePacketBentTrace

/-!
# The literal nonzero state for the second source-one reader

The marked cup of the selected inverse and current feeds the first
reader once. The original left passage is transparent on the whole
sequential packet.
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

local notation "Atom" => Fin L.split.blockCount
local notation "Id" => (1 : Matrix I I ℂ)
local notation "selected[" x "]" => DL.selectedBankPacket DR.control x (source one)
local notation "bank[" x "]" => L.carriedAtomProbeChart
  (NativeBasedCurrentPlacement.representative (ActualCurrentBank.selected x)) DL.root
local notation "own[" x "]" => checkerboardCurrentOppositePassage (Real.sqrt (Fintype.card I : ℝ) : ℂ) bank[x]

/-- The checked first reader makes a nonzero filled state on the
literal sequential packet, transparent for its entire left passage. -/
theorem exists_secondFilledPacketState (x : DL.Label)
    (T : DL.InverseBankVacuum DR.control x (source one)) (J : Matrix X Atom ℂ)
    (first : (DL.labelPacketCut T.inverse).PaidMap Y.cut J)
    (nonzero : J *ᵥ Pi.single DL.root 1 ≠ 0)
    (intertwines : Y.left.operator * (Id ⊗ₖ J) = (J ⊗ₖ Id) * own[T.inverse]) :
    let M := (selected[x]).onLeft (source := source) (one := one)
    let word := Y.successive DL.control DR.control M
    ∃ α : X × Atom → ℂ, α ≠ 0 ∧
      α = (bentTraceColumn J (DL.inverseTracePairing x T.inverse)).col () ∧
      Nonempty ((NativePacketCut.empty R embed).PaidMap word.cut (Matrix.of fun z (_ : Unit) => α z)) ∧
      ∀ a b, passageBlock word.left.operator a b *ᵥ α = if a = b then α else 0 := by
  intro M word
  let selected := selected[x]
  let inverse := selected[T.inverse]
  let trace := DL.inverseTracePairing x T.inverse
  let S := (pairingRow trace)ᴴ
  let f := bentTraceColumn J trace
  let α := f.col ()
  obtain ⟨cup⟩ := DL.exists_packetTraceCup T.inverse x
  let paid := cup.series (first.tensor (NativePacketCut.PaidMap.identity (DL.labelPacketCut x)))
  have filled : (NativePacketCut.empty R embed).PaidMap word.cut f := by
    change (NativePacketCut.empty R embed).PaidMap (Y.cut.tensor (DL.labelPacketCut x)) f
    exact paid
  have αCol : (Matrix.of fun z (_ : Unit) => α z) = f := by
    ext z ⟨⟩
    rfl
  have traceIso := DL.inverseTracePairing_unitary T
  refine ⟨α,bentTraceColumn_nonzero J trace traceIso.2 nonzero,rfl,⟨αCol.symm ▸ filled⟩,?_⟩
  let P := selected.own.operator
  let Q := inverse.own.operator
  let C := successiveCarrierPassage Q P
  let E := successiveCarrierPassage Y.left.operator P
  have cupTransparent : ∀ a b, passageBlock C a b *ᵥ S.col () = if a = b then S.col () else 0 := by
    have spans := DL.inverse_bank_trace_chart_span T
    have mate := ownPassage_traceMate (Real.sqrt (Fintype.card I : ℝ) : ℂ) bank[x] bank[T.inverse]
      trace spans.1 spans.2
    have original : P = own[x] := selected.ownRead
    have reflected : Q = own[T.inverse] := inverse.ownRead
    apply traceCup_transparent trace P Q selected.own.unitary inverse.own.unitary
    simpa only [original,reflected] using mate
  have fromFirst : ∀ a b, passageBlock Y.left.operator a b * J = J * passageBlock Q a b := by
    have read : Q = own[T.inverse] := inverse.ownRead
    apply (matrixCarrierNaturality_iff_block Q Y.left.operator J).mp
    rwa [read]
  have product : E * (Id ⊗ₖ (J ⊗ₖ (1 : Matrix Atom Atom ℂ))) =
      ((J ⊗ₖ (1 : Matrix Atom Atom ℂ)) ⊗ₖ Id) * C := by
    exact (matrixCarrierNaturality_iff_block C E _).mpr
      (successiveCarrierPassage_hostChart_slide Y.left.operator P Q P J 1 fromFirst
        (fun _ _ => by rw [Matrix.mul_one,Matrix.one_mul]))
  have move := transparent_mulVec_of_carrier_natural C E (J ⊗ₖ (1 : Matrix Atom Atom ℂ))
    (S.col ()) product cupTransparent
  have named : ((J ⊗ₖ (1 : Matrix Atom Atom ℂ)) *ᵥ S.col ()) = α :=
    Matrix.col_mul_eq_mulVec_col.symm
  rw [named] at move
  exact move

end SymPlGH.TwoSorted.NativeBankShoreData
