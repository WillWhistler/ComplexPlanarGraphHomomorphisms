module

public import SymPlGH.Problem.Native.NativeOwnerBankEntry
public import SymPlGH.Problem.Marked.MarkedVacuumGateRead
public import SymPlGH.Problem.Native.NativeCurrentMarkedVacuum
public import SymPlGH.Problem.Native.NativeCurrentVacuumTransport
public import SymPlGH.Core.Checkerboard.CheckerboardMixedIdentityAnchor

/-!
# The marked bank state at the other physical shore

The mixed source crossing preserves the uniform anchor. In the
carried chart this anchor selects just the marked atom, so
unitarity determines the passage of its vacuum on every input.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeBankShoreData

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open CategoryTheory MonoidalCategory SymPlGH.TwoSorted.MarkedOwnerCut
open scoped Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {side oppositeSide : Bool}
  {colour oppositeColour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  {C : NativeUniformCodeModel R side colour embed}
  (D : NativeBankShoreData C)

local notation "Atom" => Fin C.split.blockCount

private theorem markedAnchor_entry (M : NativeBasedCurrentPlacement C D.root D.classes) (a : Atom) :
    checkerboardCodeAnchor (C.carriedAtomProbeChart M.representative D.root) () a =
      if a = D.root then (C.codeAtomLength D.root)⁻¹ else 0 := by
  have live : (Fintype.card I : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [checkerboardCodeAnchor, checkerboardHostCounit, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply, one_mul,
    C.carriedCurrent_rowSum D.root M.representative M.unit D.line]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ live, one_mul]

/-- The exact numbered forward and reflected source crossing
send the marked bank column to itself on the other shore. -/
theorem opposite_gateVacuum_read
    (probe : CheckerboardEncoderControl R oppositeSide oppositeColour embed)
    (x : D.Label)
    (source : PlacedCheckerboardSource R side oppositeSide colour oppositeColour embed) :
    let J := C.carriedAtomProbeChart x.selected.representative D.root
    let S := checkerboardSourceCrossing source.matrix
    let T := restrictProbePassage J (mixedProbePassage S S)
    T * cornerRegisterEmbedding (sourceVacuum (X := I) D.root) =
      cornerRegisterEmbedding (targetVacuum (X := I) D.root) ∧
    Tᴴ * cornerRegisterEmbedding (targetVacuum (X := I) D.root) =
      cornerRegisterEmbedding (sourceVacuum (X := I) D.root) := by
  intro J S T
  let M := x.selected
  let F := leftKrausFactor M.representative (C.codeAtomMatrix.submatrix Prod.swap id)
  have chartIso : Jᴴ * J = 1 := C.carriedAtomProbeChart_isometry _ M.iso M.coiso _
  obtain ⟨lift,blocks,_⟩ := C.checkerboard_mixed_source_restriction D.control source.hadamard source.hadamard
    D.finiteHost F Nat.one_pos M.channel (C.carriedCurrent_absorption M.representative)
    J chartIso (C.carriedCurrent_fullRank D.root M.representative M.iso M.coiso).2
    source.placed source.placed probe.wire M.projector source.scale source.scale probe.wireScale
    M.projectorScale source.read source.read
    (MarkedCheckerboardWrapper.table_map_encoderControlWire probe) M.projectorRead
  have anchor (j i : I) :=
    checkerboardCodeAnchor_mixedPassage source.hadamard source.hadamard J T
      (fun z y => (lift z y).symm) j i
  let A := checkerboardCodeAnchor J
  let c := (C.codeAtomLength D.root)⁻¹
  have cLive : c ≠ 0 := inv_ne_zero (C.atomChartLength_live D.root)
  have marked (j i : I) : T (D.root,j) (i,D.root) = if j = i then 1 else 0 := by
    have entry (a : Atom) : A () a = if a = D.root then c else 0 := D.markedAnchor_entry M a
    have eq := congrArg (fun K : Matrix Unit Atom ℂ => K () D.root) (anchor j i)
    change (A * passageBlock T j i) () D.root = ((if j = i then A else 0) : Matrix Unit Atom ℂ) () D.root at eq
    rw [Matrix.mul_apply, Finset.sum_eq_single D.root] at eq
    · apply mul_left_cancel₀ cLive
      simpa only [entry, ite_true, Matrix.ite_apply, Matrix.zero_apply, mul_ite, mul_one, mul_zero,
        passageBlock, Matrix.submatrix_apply] using eq
    · intro a _ away
      simp [entry,away]
    · simp
  have tIso : Tᴴ * T = 1 := blocks.unitary.1
  have forward := currentTransport_vacuum T D.root D.root tIso marked
  have reflected := congrArg (fun K : Matrix (Atom × I) I ℂ => Tᴴ * K) forward
  change Tᴴ * (T * _) = Tᴴ * _ at reflected
  rw [← Matrix.mul_assoc, tIso, Matrix.one_mul] at reflected
  exact ⟨forward,reflected.symm⟩

end SymPlGH.TwoSorted.NativeBankShoreData
