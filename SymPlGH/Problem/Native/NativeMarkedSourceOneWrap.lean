module

public import SymPlGH.Problem.Native.NativeMarkedSourcePacket
public import SymPlGH.Problem.Checkerboard.CheckerboardPacketEndTables

/-!
# Source-one insertion on a marked segment

The endpoint vacua are placed beside the original wire. The two
passages run through all three factors at the prescribed sources.
The insertion intertwines the left passage on the original chart.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Kronecker

variable {l r n m k : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {embed : P.field.K →+* ℂ}
  {I X Y Z : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
  {leftColour rightColour : I ↪ Fin l ⊕ Fin r}
  {U : Type} {source : U → PlacedCheckerboardSource (P := P) (I := I) R false true leftColour rightColour embed}
  {u : Fin n → Bool} {v : Fin m → Bool} {w : Fin k → Bool}
  {p : Fin n → R.PortCurrent} {q : Fin m → R.PortCurrent} {t : Fin k → R.PortCurrent}

local notation "Colour" => Fin l ⊕ Fin r
local notation "J₀" => (emptyPacketChart : Matrix (Fin 0 → Colour) Unit ℂ)

/-- The actual state and cap on an endpoint current, with the left
strand passing transparently through the normalized state. -/
structure NativeEndpointVacuum {a b : U} (A : NativeMarkedSourcePacket source a b u p X) where
  vacuum : Matrix X Unit ℂ
  norm : vacuumᴴ * vacuum = 1
  state : MarkedRectangularOperator R Fin.elim0 u 0 p
  stateScale : P.field.Kˣ
  stateRead : state.table.map embed = (embed (stateScale : P.field.K) * (A.cut.gauge : ℂ)) •
    (A.cut.chart * vacuum * J₀ᴴ)
  cap : MarkedRectangularOperator R u Fin.elim0 p 0
  capScale : P.field.Kˣ
  capRead : cap.table.map embed = (embed (capScale : P.field.K) * (A.cut.gauge⁻¹ : ℂˣ)) •
    (J₀ * vacuumᴴ * A.cut.chartᴴ)
  transparent : ∀ j i, passageBlock A.left.operator j i * vacuum = if j = i then vacuum else 0

namespace NativePacketPassage

/-- The three original passages are composed in the order of the
three carriers, with the exact field factors from their marks. -/
def enclose {side : Bool} {colour : I ↪ Colour}
    (host : CheckerboardEncoderControl R side colour embed)
    {A : NativePacketCut R embed u p X} {B : NativePacketCut R embed v q Y}
    {C : NativePacketCut R embed w t Z}
    (first : NativePacketPassage A side colour) (middle : NativePacketPassage B side colour)
    (last : NativePacketPassage C side colour) : NativePacketPassage (A.tensor (B.tensor C)) side colour := by
  let H := physicalPinChart (singleHostNumbering colour)
  let G := checkerboardEnclosingPassage host.wire A.projector B.projector C.projector
    first.placed middle.placed last.placed
  let e := host.wireScale
  let x := A.projectorScale
  let y := B.projectorScale
  let z := C.projectorScale
  let f := first.scale
  let g := middle.scale
  let h := last.scale
  have action {j : ℕ} {s : Fin j → Bool} {i : Fin j → R.PortCurrent} {K : Type}
      [Fintype K] [DecidableEq K] {Q : NativePacketCut R embed s i K}
      (P₀ : NativePacketPassage Q side colour) :
      P₀.placed.table.map embed * orderedProductChart H Q.chart =
        embed (P₀.scale : P.field.K) • (orderedProductChart Q.chart H * P₀.operator) :=
    table_map_onChart_of_supported _ embed _ _ _ _
      (orderedProductChart_isometry H Q.chart (physicalPinChart_isometry _) Q.isometry) P₀.read
  refine {
    operator := successiveCarrierPassage first.operator (successiveCarrierPassage middle.operator last.operator)
    blocks := first.blocks.successiveCarrier (middle.blocks.successiveCarrier last.blocks)
    placed := G
    scale := (e * (x * (y * z))) * ((x * ((y * h) * (g * z))) * (f * (y * z)))
    read := ?_ }
  exact table_map_checkerboardEnclosingPassage host.wire A.projector B.projector C.projector
      first.placed middle.placed last.placed embed H A.chart B.chart C.chart
      A.isometry B.isometry C.isometry first.operator middle.operator last.operator e x y z f g h
      host.table_map_wireProjection A.projectorRead B.projectorRead C.projectorRead
      (action first) (action middle) (action last)

end NativePacketPassage

namespace NativeMarkedSourcePacket

/-- Enclosing the original segment composes its three source paths.
The intermediate crossings are the ones shared at its two ends. -/
def enclose {one a b : U}
    (leftHost : CheckerboardEncoderControl R false leftColour embed)
    (rightHost : CheckerboardEncoderControl R true rightColour embed)
    (first : NativeMarkedSourcePacket source one a u p X)
    (middle : NativeMarkedSourcePacket source a b v q Y)
    (last : NativeMarkedSourcePacket source b one w t Z) :
    NativeMarkedSourcePacket source one one (Fin.append u (Fin.append v w))
      (Fin.append p (Fin.append q t)) (X × (Y × Z)) where
  cut := first.cut.tensor (middle.cut.tensor last.cut)
  left := first.left.enclose leftHost middle.left last.left
  right := first.right.enclose rightHost middle.right last.right
  cube := by
    have tail := checkerboardSourceCube_successive _ _ _ _ _ _ _ middle.cube last.cube
    exact checkerboardSourceCube_successive _ _ _ _ _ _ _ first.cube tail

end NativeMarkedSourcePacket

namespace NativeEndpointVacuum

theorem emptyChart_isometry : J₀ᴴ * J₀ = (1 : Matrix Unit Unit ℂ) := by
  ext ⟨⟩ ⟨⟩
  simp [emptyPacketChart, Matrix.mul_apply]

omit [Fintype X] [DecidableEq X] [Fintype Y] [Fintype Z] [DecidableEq Z] in
theorem insert_scaled (α β : ℂ) (v : Matrix X Unit ℂ) (w : Matrix Z Unit ℂ) :
    checkerboardPacketInsert (Y := Y) (α • v) (β • w) = (α * β) • checkerboardPacketInsert v w := by
  unfold checkerboardPacketInsert
  rw [Matrix.kronecker_smul, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
  rfl

omit [Fintype X] [DecidableEq X] [Fintype Y] [Fintype Z] [DecidableEq Z] in
theorem project_scaled (α β : ℂ) (v : Matrix Unit X ℂ) (w : Matrix Unit Z ℂ) :
    checkerboardPacketProject (Y := Y) (α • v) (β • w) = (α * β) • checkerboardPacketProject v w := by
  unfold checkerboardPacketProject
  rw [Matrix.kronecker_smul, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
  rfl

omit [Fintype X] [DecidableEq X] [Fintype Y] [Fintype Z] [DecidableEq Z] in
/-- Evaluating both ends after an insertion is its genuine adjoint. -/
theorem insert_adjoint (v : Matrix X Unit ℂ) (w : Matrix Z Unit ℂ) :
    (checkerboardPacketInsert (Y := Y) v w)ᴴ = checkerboardPacketProject vᴴ wᴴ := by
  rw [checkerboardPacketInsert, checkerboardPacketProject, Matrix.conjTranspose_submatrix,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]

variable {one a b : U} {A : NativeMarkedSourcePacket source one a u p X}
  {B : NativeMarkedSourcePacket source b one w t Z}
  (first : NativeEndpointVacuum A) (middle : NativeMarkedSourcePacket source a b v q Y)
  (last : NativeEndpointVacuum B)

/-- The paid insertion keeps the original middle projector and both
vacua on their original cuts. -/
def encloseStatePay : middle.cut.PaidMap (A.cut.tensor (middle.cut.tensor B.cut))
    (checkerboardPacketInsert first.vacuum last.vacuum) := by
  let W := A.cut.tensor (middle.cut.tensor B.cut)
  let X₀ := middle.cut
  let T := checkerboardPacketState first.state X₀.projector last.state
  let l := first.stateScale
  let r := last.stateScale
  let d := X₀.projectorScale
  let α := (A.cut.gauge : ℂ)
  let β := (B.cut.gauge : ℂ)
  let s := d * (l * (d * r))
  let E := checkerboardPacketInsert (Y := Y) first.vacuum last.vacuum
  have gain : X₀.multiplier W s = embed (s : P.field.K) * (α * β) := by
    change embed (s : P.field.K) * (↑((A.cut.gauge * (X₀.gauge * B.cut.gauge)) / X₀.gauge) : ℂ) = _
    have order : A.cut.gauge * (X₀.gauge * B.cut.gauge) = (A.cut.gauge * B.cut.gauge) * X₀.gauge := by
      ac_rfl
    rw [order, mul_div_cancel_right]
    rfl
  have state_action {i : ℕ} {h : Fin i → Bool} {z : Fin i → R.PortCurrent} {K : Type}
      [Fintype K] [DecidableEq K] {a₀ b₀ : U}
      {Q : NativeMarkedSourcePacket source a₀ b₀ h z K} (v₀ : NativeEndpointVacuum Q) :
      v₀.state.table.map embed * J₀ = embed (v₀.stateScale : P.field.K) •
        (Q.cut.chart * ((Q.cut.gauge : ℂ) • v₀.vacuum)) := by
    rw [v₀.stateRead, Matrix.smul_mul, Matrix.mul_assoc, emptyChart_isometry, Matrix.mul_one,
      Matrix.mul_smul, smul_smul]
  have projAction : X₀.projector.table.map embed * X₀.chart = embed (d : P.field.K) •
      (X₀.chart * (1 : Matrix Y Y ℂ)) :=
    table_map_onChart_of_supported _ embed _ _ _ _ X₀.isometry (by simpa using X₀.projectorRead)
  have action := table_map_checkerboardPacketState first.state X₀.projector last.state
    A.cut.chart X₀.chart B.cut.chart embed (α • first.vacuum) (β • last.vacuum) l d r
    (state_action first) projAction (state_action last)
  have read := table_map_inputProjection X₀.projector T embed X₀.chart W.chart _ d
    ((l : P.field.K) * (d * (r : P.field.K))) X₀.projectorRead action
  refine ⟨X₀.projector.series T,s,?_⟩
  rw [gain]
  change (X₀.projector.series T).table.map embed = _ • (W.chart * E * X₀.chartᴴ)
  rw [read, insert_scaled, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  rfl

/-- The two original caps remove the inserted state and return to the
original charged cut. -/
def encloseCapPay : (A.cut.tensor (middle.cut.tensor B.cut)).PaidMap middle.cut
    (checkerboardPacketInsert first.vacuum last.vacuum)ᴴ := by
  let W := A.cut.tensor (middle.cut.tensor B.cut)
  let X₀ := middle.cut
  let T := checkerboardPacketAnchor first.cap X₀.projector last.cap
  let l := first.capScale
  let r := last.capScale
  let d := X₀.projectorScale
  let α : ℂ := ↑(A.cut.gauge⁻¹ : ℂˣ)
  let β : ℂ := ↑(B.cut.gauge⁻¹ : ℂˣ)
  let s := W.projectorScale * (l * (d * r))
  let E := checkerboardPacketInsert (Y := Y) first.vacuum last.vacuum
  have gain : W.multiplier X₀ s = embed (s : P.field.K) * ((α : ℂ) * (β : ℂ)) := by
    change embed (s : P.field.K) * (↑(X₀.gauge / (A.cut.gauge * (X₀.gauge * B.cut.gauge))) : ℂ) = _
    have order : A.cut.gauge * (X₀.gauge * B.cut.gauge) = (A.cut.gauge * B.cut.gauge) * X₀.gauge := by
      ac_rfl
    rw [order, div_eq_mul_inv, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul,
      mul_inv_rev, mul_comm B.cut.gauge⁻¹ A.cut.gauge⁻¹]
    rfl
  have capAction {i : ℕ} {h : Fin i → Bool} {z : Fin i → R.PortCurrent} {K : Type}
      [Fintype K] [DecidableEq K] {a₀ b₀ : U}
      {Q : NativeMarkedSourcePacket source a₀ b₀ h z K} (v₀ : NativeEndpointVacuum Q) :
      v₀.cap.table.map embed * Q.cut.chart = embed (v₀.capScale : P.field.K) •
        (J₀ * ((↑(Q.cut.gauge⁻¹ : ℂˣ) : ℂ) • v₀.vacuumᴴ)) := by
    rw [v₀.capRead, Matrix.smul_mul, Matrix.mul_assoc, Q.cut.isometry, Matrix.mul_one,
      Matrix.mul_smul, smul_smul]
  have projAction : X₀.projector.table.map embed * X₀.chart = embed (d : P.field.K) •
      (X₀.chart * (1 : Matrix Y Y ℂ)) :=
    table_map_onChart_of_supported _ embed _ _ _ _ X₀.isometry (by simpa using X₀.projectorRead)
  have action := table_map_checkerboardPacketAnchor first.cap X₀.projector last.cap
    A.cut.chart X₀.chart B.cut.chart embed (α • first.vacuumᴴ) (β • last.vacuumᴴ) l d r
    (capAction first) projAction (capAction last)
  have read := table_map_inputProjection W.projector T embed W.chart X₀.chart _ W.projectorScale
    ((l : P.field.K) * (d * (r : P.field.K))) W.projectorRead action
  refine ⟨W.projector.series T,s,?_⟩
  rw [gain]
  change (W.projector.series T).table.map embed = _ • (X₀.chart * Eᴴ * W.chartᴴ)
  rw [read, project_scaled, Matrix.mul_smul, Matrix.smul_mul, smul_smul, insert_adjoint]
  rfl

end NativeEndpointVacuum
end SymPlGH.TwoSorted
