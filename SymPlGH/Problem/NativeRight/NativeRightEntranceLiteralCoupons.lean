module

public import SymPlGH.Problem.NativeRight.NativeRightEntranceClassCoupons
public import SymPlGH.Problem.NativeSource.NativeSourceOneRosterSocketWords

/-!
# The literal paid coupons on the original named right carriers

There is one packet at each original right grade and source
pair, and one ordered tensor word when the two adjacent sources
meet. The parent socket of a graded split is the actual bounded
grade of those same two joined sources.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeMarkedSourcePacket

open scoped Matrix

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I X U : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : U → PlacedCheckerboardSource R false true lc rc embed}
  {a a' b one : U} {u : Fin n → Bool} {p : Fin n → R.PortCurrent}
  (A : NativeMarkedSourcePacket sources a b u p X)

/-- Write the same packet at its equal original source label. -/
def retypeStart (same : a = a') : NativeMarkedSourcePacket sources a' b u p X := same ▸ A

/-- Retyping the start keeps the cut. -/
@[simp] theorem retypeStart_cut (same : a = a') : (A.retypeStart same).cut = A.cut := by
  cases same
  rfl

/-- The source-one encoding writes and reads at those same
original cut rows after changing the name of the equal source. -/
def retypeStartEncoding (same : a = a') (E : NativeSourceOneEncoding one A) :
    NativeSourceOneEncoding one (A.retypeStart same) := by
  cases same
  exact E

end SymPlGH.TwoSorted.NativeMarkedSourcePacket

namespace SymPlGH.TwoSorted.NativePacketCut.PaidMap

variable {l r n m : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {u : Fin n → Bool} {v : Fin m → Bool}
  {p p' : Fin n → R.PortCurrent} {q q' : Fin m → R.PortCurrent}
  {A : NativePacketCut R embed u p X} {B : NativePacketCut R embed v q Y}
  {f : Matrix Y X ℂ}

/-- Express the same actual payment at the original equal
signed current rows of both cuts. -/
def onOriginalCurrents (input : p = p') (output : q = q')
    (F : (A.retypeCurrents input).PaidMap (B.retypeCurrents output) f) : A.PaidMap B f := by
  cases input
  cases output
  exact F

end SymPlGH.TwoSorted.NativePacketCut.PaidMap

namespace SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers

open SymPlGH.CopyPartition SymPlGH.Envelope SymPlGH.TwoSorted.FieldReaderCycle
open scoped Matrix

variable {q period phasePeriod : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R}
  {rightControl : CheckerboardEncoderControl (P := D.presentation) D.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding}
  (C : D.RightEntranceCarriers rightControl period phasePeriod)
  (leftControl : CheckerboardEncoderControl (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
    D.presentation.field.complexEmbedding)

local notation "Fine" => FieldReaderClass (rightPowerConjugateRows (P := D.presentation) rightControl.conjugate 2)
local notation "site" => (fun _ : Fin 1 => true)
local notation "cur[" k "]" => (fun _ : Fin 1 => -((2*k : ℕ) : D.residuePalette.PortCurrent))

variable (s : RightCarryLabel.Adjacent period phasePeriod)

/-- Keep the two original packets in their original order and
sew their actual common intermediate source unit. -/
def pairPacketAt :
    NativeMarkedSourcePacket (C.source leftControl) s.val.1.start s.val.2.finish
      (Fin.append site site) (Fin.append cur[s.val.1.power.val] cur[s.val.2.power.val]) (Fine × Fine) :=
  (C.packetAt leftControl s.val.1).val.successive leftControl rightControl
    ((C.packetAt leftControl s.val.2).val.retypeStart s.property.symm)

/-- The cut of a pair packet is the tensor product of the cuts at the two powers. -/
theorem pairPacketAt_cut :
    (C.pairPacketAt leftControl s).cut = (C.cut s.val.1.power).tensor (C.cut s.val.2.power) := by
  change (C.packetAt leftControl s.val.1).val.cut.tensor
    ((C.packetAt leftControl s.val.2).val.retypeStart s.property.symm).cut = _
  rw [NativeMarkedSourcePacket.retypeStart_cut,(C.packetAt leftControl s.val.1).property,
    (C.packetAt leftControl s.val.2).property]

/-- The exact paid split uses the literal parent and both
literal source path labels of the original generator. -/
def splitAt :
    (C.packetAt leftControl (RightCarryLabel.joined s)).val.cut.PaidMap (C.pairPacketAt leftControl s).cut
      (coordinateCopy (C := Fine)) := by
  rw [(C.packetAt leftControl (RightCarryLabel.joined s)).property,C.pairPacketAt_cut leftControl s]
  exact NativePacketCut.PaidMap.onOriginalCurrents
    (funext fun _ => RightCarryLabel.joined_current C.leftDivides C.rightDivides s) rfl (C.joinedSplit s)

/-- The exact paid merge uses those very same original sockets
with the directed input and output intervals exchanged. -/
def mergeAt :
    (C.pairPacketAt leftControl s).cut.PaidMap (C.packetAt leftControl (RightCarryLabel.joined s)).val.cut
      (coordinateCopy (C := Fine))ᴴ := by
  rw [C.pairPacketAt_cut leftControl s,(C.packetAt leftControl (RightCarryLabel.joined s)).property]
  exact NativePacketCut.PaidMap.onOriginalCurrents rfl
    (funext fun _ => RightCarryLabel.joined_current C.leftDivides C.rightDivides s) (C.joinedMerge s)

end SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers
