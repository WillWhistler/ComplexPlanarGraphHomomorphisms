module

public import SymPlGH.Problem.NativePacket.NativePacketTracePair
public import SymPlGH.Problem.NativePacket.NativePacketOwnerPayment
public import SymPlGH.Problem.NativePacket.NativePacketPrefixCup
public import SymPlGH.Problem.NativeSource.NativeSourceOneFixedCoupons

/-!
# Feed the original paid vacuum sources into a completed owner

Each chosen bank has its own marked state and field factor. Feeding
both states into the completed rectangle restores the original filled
coupon, with a field identity on its exact physical boundary table.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeBankShoreData

open SymPlGH.CopyPartition Matrix
open SymPlGH.TwoSorted.MarkedRectangularOperator (emptyPacketChart)
open scoped Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {side : Bool} {colour : I ↪ Fin l ⊕ Fin r}
  {C : NativeUniformCodeModel R side colour embed} (D : NativeBankShoreData C)

local notation "Void" => NativePacketCut.empty R embed
local notation "Atom" => Fin C.split.blockCount

/-- The actual marked source of the selected vacuum at its own
occupied cut. Its unnormalized height is the cut gauge. -/
theorem exists_paidPacketVacuum (x : D.Label) :
    Nonempty ((Void).PaidMap (D.labelPacketCut x) D.packetVacuumColumn) := by
  obtain ⟨place,scale,read⟩ := C.exists_markedBankVacuum D.control D.typed D.line x.selected
  refine ⟨⟨place,scale,?_⟩⟩
  let a := C.codeAtomLength D.root
  have chart : C.unnormalizedPhysicalAtomChart x.selected.representative D.root =
      a • (D.labelPacketCut x).chart := by
    rw [D.labelPacketCut_chart]
    exact Matrix.mul_smul _ _ _
  have gauge : ((D.labelPacketCut x).gauge : ℂ) = a := rfl
  ext y x
  have emptyInput : x = Fin.elim0 := Subsingleton.elim _ _
  subst x
  rw [Matrix.map_apply,read,chart]
  change embed (scale : P.field.K) * (a * (D.labelPacketCut x).chart y D.root) =
    (Void).multiplier (D.labelPacketCut x) scale *
      ((D.labelPacketCut x).chart * D.packetVacuumColumn * emptyPacketChartᴴ) y Fin.elim0
  have column : ((D.labelPacketCut x).chart * D.packetVacuumColumn) y () =
      (D.labelPacketCut x).chart y D.root := by
    change ((D.labelPacketCut x).chart *ᵥ Pi.single D.root 1) y = _
    rw [Matrix.mulVec_single_one]
    rfl
  rw [Matrix.mul_apply,Fintype.sum_unique,column]
  change _ = (embed (scale : P.field.K) * ↑((D.labelPacketCut x).gauge / (1 : ℂˣ))) *
    ((D.labelPacketCut x).chart y D.root * star (1 : ℂ))
  rw [div_one,gauge,star_one,mul_one,mul_assoc]

/-- The bank entry fixes the actual vacuum source once. -/
def paidPacketVacuum (x : D.Label) : (Void).PaidMap (D.labelPacketCut x) D.packetVacuumColumn :=
  Classical.choice (D.exists_paidPacketVacuum x)

end SymPlGH.TwoSorted.NativeBankShoreData

namespace SymPlGH.TwoSorted.NativeSourceOneRoster.EntranceCompletion

open SymPlGH.CopyPartition Matrix
open scoped Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {source : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  {L : NativeUniformCodeModel R false lc embed} {Q : NativeUniformCodeModel R true rc embed}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData Q}
  {state : EntranceState source one} (J : EntranceCompletion DL DR state)

local notation "Void" => NativePacketCut.empty R embed
local notation "RVac" => DR.paidPacketVacuum J.rightLabel
local notation "LVac" => DL.paidPacketVacuum J.leftLabel
local notation "State" => Matrix.of (fun y (_ : Unit) => state.value y)

/-- Sew the two genuine paid states on their original input
cuts and retain both factors and the completed owner's factor. -/
def firedPayment : (Void).PaidMap state.packet.cut (State) := by
  let feed := ((RVac).tensor (LVac)).removeEmptyInputLeft
  let paid := feed.series J.owner
  refine ⟨paid.placed,paid.scale,paid.read.trans ?_⟩
  apply congrArg (fun f => (Void).multiplier state.packet.cut paid.scale •
    (state.packet.cut.chart * f * (Void).chartᴴ))
  ext y ⟨⟩
  change (J.matrix * (DR.packetVacuumColumn ⊗ₖ DL.packetVacuumColumn).submatrix id
      (Equiv.uniqueProd Unit Unit).symm) y () = state.value y
  rw [← J.restores]
  rfl

/-- The fired graph and the original filled coupon have the
same boundary table after crossing their exact field factors. -/
theorem firedPayment_table :
    (state.state.scale : P.field.K) • J.firedPayment.placed.table =
      (J.firedPayment.scale : P.field.K) • state.state.placed.table :=
  J.firedPayment.table_crossMul state.state rfl

end SymPlGH.TwoSorted.NativeSourceOneRoster.EntranceCompletion
