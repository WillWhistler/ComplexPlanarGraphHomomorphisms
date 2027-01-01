module

public import SymPlGH.Problem.NativePacket.NativePacketCompletionPay
public import SymPlGH.Problem.NativePacket.NativePacketFilledResponse
public import SymPlGH.Problem.Native.NativeNonzeroFilledCurrent
public import SymPlGH.Problem.Native.NativeFilledCompletionSelected
public import SymPlGH.Problem.Native.NativeDetachedBankChoice

/-!
# The nonzero reader on the original packet cut

The selected inverse restores the original state and intertwines the
marked own passage. Transparency and the source cube also give the
opposite passage equation on the same selected coordinates.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeBankShoreData

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Kronecker

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I X : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype X] [DecidableEq X]
  {side otherSide : Bool} {colour otherColour : I ↪ Fin l ⊕ Fin r}
  {C : NativeUniformCodeModel R side colour embed} (D : NativeBankShoreData C)
  {u : Fin n → Bool} {p : Fin n → R.PortCurrent} {A : NativePacketCut R embed u p X}

local notation "Atom" => Fin C.split.blockCount
local notation "Id" => (1 : Matrix I I ℂ)
local notation "cross[" source "]" => checkerboardSourceCrossing (PlacedCheckerboardSource.matrix source)
local notation "bank[" x
    "]" => C.carriedAtomProbeChart (NativeBasedCurrentPlacement.representative (ActualCurrentBank.selected x)) D.root
local notation "own[" x "]" => checkerboardCurrentOppositePassage (Real.sqrt (Fintype.card I : ℝ) : ℂ) bank[x]
local notation "other[" x "," s "]" => restrictProbePassage bank[x] (mixedProbePassage cross[s] cross[s])

omit [Fintype I] [DecidableEq I] [DecidableEq X] [Nonempty I] in
private theorem response_smul (pass : Matrix (X × I) (I × X) ℂ) (ψ : X → ℂ) (s : ℂ) :
    filledReaderResponse pass (s • ψ) = s • filledReaderResponse pass ψ := by
  ext ⟨x,z⟩ y
  change (passageBlock pass z y *ᵥ (s • ψ)) x = s * (passageBlock pass z y *ᵥ ψ) x
  rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]

/-- Complete a nonzero literal marked state with one selected inverse.
Both the read and the restored vacuum use the original signed chart. -/
theorem exists_packetCompletionOfNonzeroState_withBankRead
    (probe : CheckerboardEncoderControl R otherSide otherColour embed)
    (source : PlacedCheckerboardSource R side otherSide colour otherColour embed)
    (W : NativePacketPassage A side colour) {ψ : X → ℂ} (live : ψ ≠ 0)
    (state : (NativePacketCut.empty R embed).PaidMap A (Matrix.of fun x (_ : Unit) => ψ x)) :
    ∃ a : D.Label, ∃ T : D.InverseBankVacuum probe a source, ∃ M : Matrix X Atom ℂ,
      Nonempty ((D.labelPacketCut T.inverse).PaidMap A M) ∧
      M *ᵥ Pi.single D.root 1 = ψ ∧
      W.operator * (Id ⊗ₖ M) = (M ⊗ₖ Id) * own[T.inverse] ∧
      (∀ b : D.Label, b.selected.occupiedProjector * filledReaderMap W.operator ψ =
        filledReaderMap W.operator ψ ↔ b = a) ∧
      ∀ other : NativePacketPassage A otherSide otherColour,
        (∀ y x, passageBlock other.operator y x *ᵥ ψ = if y = x then ψ else 0) →
        MatrixPassNatural (successiveCablePassage W.operator other.operator)
          (successiveCablePassage other.operator W.operator) cross[source]ᴴ →
        other.operator * (Id ⊗ₖ M) = (M ⊗ₖ Id) * other[T.inverse,source] := by
  let γ : ℂ := A.gauge
  let raw := γ • ψ
  have rawLive : raw ≠ 0 := smul_ne_zero A.gauge.ne_zero live
  have native := W.channels_of_filledState D.control state live
  obtain ⟨c,_,forward,backward,⟨F⟩⟩ := D.exists_nonzeroFilledReaderCurrent W.blocks raw rawLive native
  let φ := (c : ℂ) • raw
  let β := (c : ℂ) * γ
  have βLive : β ≠ 0 := mul_ne_zero c.ne_zero A.gauge.ne_zero
  have verification : φ = β • ψ := smul_smul _ _ _
  let a := ActualCurrentBank.label F.placed
  obtain ⟨T⟩ := D.exists_inverseBankVacuum probe a source
  obtain ⟨U,compare,iso,coiso,root⟩ := F.exists_completionBankChart T
  obtain ⟨fine⟩ := F.exists_individualCodeClasses forward backward
  let M := β⁻¹ • (F.completionTable * Uᴴ)
  let G := W.filledResponse D.control state
  let s := W.scale * D.control.wireScale * state.scale
  have exactRead : (G.table.submatrix (fun (t,z) => Fin.snoc t (colour z)) (singleHostNumbering colour)).map embed =
      (embed (s : P.field.K) * γ * β⁻¹) • ((A.chart ⊗ₖ Id) * filledReaderResponse W.operator φ) := by
    have read := W.table_filledResponse_numbered D.control state
    change _ = embed (s : P.field.K) • ((A.chart ⊗ₖ Id) * filledReaderResponse W.operator raw) at read
    rw [verification, response_smul, Matrix.mul_smul, smul_smul, mul_assoc _ β⁻¹ β,
      inv_mul_cancel₀ βLive, mul_one]
    rw [show raw = γ • ψ from rfl, response_smul, Matrix.mul_smul, smul_smul] at read
    exact read
  refine ⟨a,T,M,⟨F.packetCompletionOfResponse T U compare G s β⁻¹ exactRead⟩,?_,?_,?_,?_⟩
  · rw [show M = β⁻¹ • (F.completionTable * Uᴴ) from rfl, Matrix.smul_mulVec,
      F.selected_completion_vacuum W.blocks U root]
    change β⁻¹ • φ = ψ
    rw [verification, smul_smul, inv_mul_cancel₀ βLive, one_smul]
  · have commute := F.selected_completion_own W.blocks fine T U compare iso coiso
    simpa only [M, Matrix.kronecker_smul,Matrix.smul_kronecker,Matrix.mul_smul,Matrix.smul_mul] using
      congrArg (β⁻¹ • ·) commute
  · intro b
    have comparison := F.occupiedProjector_fixes_iff_label b
    have response : filledReaderMap W.operator φ = β • filledReaderMap W.operator ψ := by
      rw [verification,filledReaderMap_smul]
    rw [show filledReaderMap W.operator ((c : ℂ) • raw) = _ from response,Matrix.mul_smul,
      (smul_right_injective (Matrix (I × I) X ℂ) βLive).eq_iff] at comparison
    exact comparison
  · intro other transparent cube
    have fill (y x : I) : passageBlock other.operator y x *ᵥ φ = if y = x then φ else 0 := by
      rw [verification, Matrix.mulVec_smul, transparent, smul_ite, smul_zero]
    have sourceIso : cross[source]ᴴ * (cross[source]ᴴ)ᴴ = 1 := by
      rw [Matrix.conjTranspose_conjTranspose]
      exact (checkerboardSourceCrossing_unitary source.hadamard).1
    have hermitian (y x : I) : (passageBlock (cross[source]ᴴ)ᴴ y x).IsHermitian := by
      rw [Matrix.conjTranspose_conjTranspose]
      exact checkerboardSourceCrossing_block_hermitian source.matrix y x
    have commute := F.selected_completion_opposite other.operator cross[source]ᴴ cube fill sourceIso hermitian
      T U compare iso coiso
    rw [Matrix.conjTranspose_conjTranspose] at commute
    simpa only [M, Matrix.kronecker_smul,Matrix.smul_kronecker,Matrix.mul_smul,Matrix.smul_mul] using
      congrArg (β⁻¹ • ·) commute

/-- The same marked inverse restores the original nonzero
state and serves both passages on its original signed cut. -/
theorem exists_packetCompletionOfNonzeroState
    (probe : CheckerboardEncoderControl R otherSide otherColour embed)
    (source : PlacedCheckerboardSource R side otherSide colour otherColour embed)
    (W : NativePacketPassage A side colour) {ψ : X → ℂ} (live : ψ ≠ 0)
    (state : (NativePacketCut.empty R embed).PaidMap A (Matrix.of fun x (_ : Unit) => ψ x)) :
    ∃ a : D.Label, ∃ T : D.InverseBankVacuum probe a source, ∃ M : Matrix X Atom ℂ,
      Nonempty ((D.labelPacketCut T.inverse).PaidMap A M) ∧
      M *ᵥ Pi.single D.root 1 = ψ ∧
      W.operator * (Id ⊗ₖ M) = (M ⊗ₖ Id) * own[T.inverse] ∧
      ∀ other : NativePacketPassage A otherSide otherColour,
        (∀ y x, passageBlock other.operator y x *ᵥ ψ = if y = x then ψ else 0) →
        MatrixPassNatural (successiveCablePassage W.operator other.operator)
          (successiveCablePassage other.operator W.operator) cross[source]ᴴ →
        other.operator * (Id ⊗ₖ M) = (M ⊗ₖ Id) * other[T.inverse,source] := by
  obtain ⟨a,T,M,paid,restores,own,_,opposite⟩ :=
    D.exists_packetCompletionOfNonzeroState_withBankRead probe source W live state
  exact ⟨a,T,M,paid,restores,own,opposite⟩

end SymPlGH.TwoSorted.NativeBankShoreData
