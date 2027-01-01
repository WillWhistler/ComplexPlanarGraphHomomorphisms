module

public import SymPlGH.Problem.NativePacket.NativePacketPaidBend
public import SymPlGH.Problem.Native.NativeFilledReaderChannel
public import SymPlGH.Problem.Marked.MarkedLeafStateInsertion
public import SymPlGH.Problem.Checkerboard.CheckerboardPacketEndTables

/-!
# Fill the original passage on a signed packet

The state occurs once beside the original host wire. The auxiliary
boundary retains its currents, and the last host slot stays neutral.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativePacketPassage

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Kronecker

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  {side : Bool} {colour : I ↪ Fin l ⊕ Fin r} {u : Fin n → Bool} {p : Fin n → R.PortCurrent}
  {A : NativePacketCut R embed u p X} (W : NativePacketPassage A side colour)
  (control : CheckerboardEncoderControl R side colour embed)
  {ψ : X → ℂ} (state : (NativePacketCut.empty R embed).PaidMap A (Matrix.of fun x (_ : Unit) => ψ x))

local notation "Colour" => Fin l ⊕ Fin r
local notation "site" => (fun _ : Fin 1 => side)
local notation "H" => physicalPinChart (singleHostNumbering colour)
local notation "Id" => (1 : Matrix I I ℂ)
local notation "rawState" => ((A.gauge : ℂ) • ψ)

/-- Joining the literal state to the host passage gives the same
old output sites followed by the neutral host. -/
def filledResponse : MarkedRectangularOperator R site (Fin.snoc u side) 0 (Fin.snoc p 0) :=
  ((control.wire.insertStateRight state.placed).series W.placed).castWordsAndCurrents rfl
    (Fin.append_right_eq_snoc u site) rfl (Fin.append_right_eq_snoc p (0 : Fin 1 → R.PortCurrent))

private theorem response_mul_insert (v : X → ℂ) :
    W.operator * (Matrix.of fun (i,j) k => Id i k * v j) = filledReaderResponse W.operator v := by
  ext ⟨j,z⟩ x
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.of_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
  rw [Finset.sum_eq_single x]
  · simp only [ite_true]
    rfl
  · intro y _ different
    simp only [different, ite_false, Finset.sum_const_zero]
  · simp

/-- The marked response has the same original field units as
its three factors, with the original chart length on the filled state. -/
theorem table_map_filledResponse : (W.filledResponse control state).table.map embed =
    embed ((W.scale * control.wireScale * state.scale : P.field.Kˣ) : P.field.K) •
      (orderedProductChart A.chart H * filledReaderResponse W.operator rawState * Hᴴ) := by
  let N : Matrix (I × X) I ℂ := Matrix.of fun (i,j) k => Id i k * rawState j
  have wireRead : control.wire.table.map embed = embed (control.wireScale : P.field.K) • (H * Id * Hᴴ) := by
    rw [Matrix.mul_one]
    exact control.table_map_wireProjection
  have stateRead : state.placed.table.map embed = embed (state.scale : P.field.K) •
      (A.chart * (Matrix.of fun x (_ : Unit) => rawState x) * emptyPacketChartᴴ) := by
    rw [show (Matrix.of fun x (_ : Unit) => rawState x) =
      ((A.gauge : ℂ) • (Matrix.of fun x (_ : Unit) => ψ x) : Matrix X Unit ℂ) from rfl,
      Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    have read := state.read
    change _ = (embed (state.scale : P.field.K) * ((A.gauge / 1 : ℂˣ) : ℂ)) • _ at read
    rwa [div_one] at read
  have insert : (control.wire.insertStateRight state.placed).table.map embed =
      embed ((control.wireScale : P.field.K) * state.scale) • (orderedProductChart H A.chart * N * Hᴴ) :=
    table_map_insertStateRight control.wire state.placed embed H A.chart rawState
      control.wireScale state.scale wireRead stateRead
  have iso : (orderedProductChart H A.chart)ᴴ * orderedProductChart H A.chart = 1 :=
    orderedProductChart_isometry H A.chart (physicalPinChart_isometry _) A.isometry
  rw [filledResponse, table_castWordsAndCurrents, table_map_series, W.read, insert,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← map_mul]
  have sewn : (orderedProductChart A.chart H * W.operator * (orderedProductChart H A.chart)ᴴ) *
      (orderedProductChart H A.chart * N * Hᴴ) =
      orderedProductChart A.chart H * (W.operator * N) * Hᴴ := by
    calc
      _ = (orderedProductChart A.chart H * W.operator) *
          (((orderedProductChart H A.chart)ᴴ * orderedProductChart H A.chart) * (N * Hᴴ)) := by
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [iso, Matrix.one_mul]; simp only [Matrix.mul_assoc]
  rw [sewn, W.response_mul_insert]
  simp only [Units.val_mul, mul_assoc]

/-- Read the response on the named host colours and the unchanged
physical numbering of the original packet. -/
theorem table_filledResponse_numbered :
    (((W.filledResponse control state).table).submatrix
      (fun (t,z) => Fin.snoc t (colour z)) (singleHostNumbering colour)).map embed =
    embed ((W.scale * control.wireScale * state.scale : P.field.Kˣ) : P.field.K) •
      ((A.chart ⊗ₖ Id) * filledReaderResponse W.operator rawState) := by
  let inputs := singleHostNumbering colour
  let outputs : (Fin n → Colour) × I → (Fin (n+1) → Colour) := fun (t,z) => Fin.snoc t (colour z)
  let Q := orderedProductChart A.chart H
  have numbered : Q.submatrix outputs id = A.chart ⊗ₖ Id := by
    ext ⟨t,z⟩ ⟨x,y⟩
    change orderedProductChart A.chart H (Fin.snoc t (colour z)) (x,y) = A.chart t x * Id z y
    have placed : Fin.append t (inputs z) = Fin.snoc t (colour z) := Fin.append_right_eq_snoc t (inputs z)
    rw [← placed]
    change (A.chart ⊗ₖ H) ((Fin.appendEquiv n 1).symm ((Fin.appendEquiv n 1) (t,inputs z))) (x,y) = _
    rw [Equiv.symm_apply_apply, Matrix.kronecker_apply]
    have pin := congrArg (fun M : Matrix I I ℂ => M z y) (physicalPinChart_read inputs)
    exact congrArg (A.chart t x * ·) pin
  change ((W.filledResponse control state).table.map embed).submatrix outputs inputs = _
  rw [W.table_map_filledResponse control state]
  have read : (Q * filledReaderResponse W.operator rawState * Hᴴ).submatrix outputs inputs =
      (A.chart ⊗ₖ Id) * filledReaderResponse W.operator rawState := by
    rw [Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
      Matrix.submatrix_mul _ _ _ id id Function.bijective_id, Matrix.submatrix_id_id,
      ← Matrix.conjTranspose_submatrix, physicalPinChart_read, Matrix.conjTranspose_one,
      Matrix.mul_one, numbered]
  exact congrArg (fun M : Matrix ((Fin n → Colour) × I) I ℂ =>
    embed ((W.scale * control.wireScale * state.scale : P.field.Kˣ) : P.field.K) • M) read

variable [Nonempty I]

include control state in
/-- The same marked response gives native anchored channels on the
neutral host. Its signed auxiliary seam is used with its genuine adjoint. -/
theorem channels_of_filledState (live : ψ ≠ 0) :
    let F := filledReaderFactor W.operator rawState
    let T := (star rawState ⬝ᵥ rawState)⁻¹ • adjacentChoiOperator (F * Fᴴ)
    NativeAnchoredChannel R (neutralChannelWord side) (physicalChannelNumbering colour) embed T ∧
    NativeAnchoredChannel R (neutralChannelWord side) (physicalChannelNumbering colour) embed Tᴴ := by
  let aux : (Fin n → Colour) ↪ (Fin n → Colour) := Function.Embedding.refl _
  exact nativeChannels_of_markedFilledResponseWithCurrents colour aux (fun a _ => ⟨a,rfl⟩) embed
    control.mirror control.conjugate control.compatible control.edge control.left control.right
    (W.filledResponse control state) (Fin.snoc_last _ _) W.blocks rawState
    (smul_ne_zero A.gauge.ne_zero live) A.chart A.isometry (W.scale * control.wireScale * state.scale)
    (W.table_filledResponse_numbered control state)

end SymPlGH.TwoSorted.NativePacketPassage
