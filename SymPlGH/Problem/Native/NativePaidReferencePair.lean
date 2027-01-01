module

public import SymPlGH.Problem.NativePacket.NativePacketInputAssociation
public import SymPlGH.Core.OpenReferenceCarrierWord

/-!
# Paid passage through a mixed charged word

The same original reference passes the first carrier and then
the second. The occupied identity of each spectator and both
passages retain their own field coefficients.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativePacketCut.PaidMap

open SymPlGH.CopyPartition
open scoped Matrix Kronecker

variable {l r a b c : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {U X Y : Type} [Fintype U] [DecidableEq U] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {u : Fin a → Bool} {v : Fin b → Bool} {w : Fin c → Bool}
  {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent} {s : Fin c → R.PortCurrent}
  {A : NativePacketCut R embed u p U} {B : NativePacketCut R embed v q X} {C : NativePacketCut R embed w s Y}
  {f : Matrix (X × U) (U × X) ℂ} {g : Matrix (Y × U) (U × Y) ℂ}

local notation "Id[" T "]" => (1 : Matrix T T ℂ)

/-- Pass the original frame through both occupied carriers at
their stated currents, without enlarging either carrier's support. -/
def referenceThroughPair (L : (A.tensor B).PaidMap (B.tensor A) f)
    (H : (A.tensor C).PaidMap (C.tensor A) g) :
    (A.tensor (B.tensor C)).PaidMap ((B.tensor C).tensor A) (successiveCarrierPassage f g) := by
  let first : (A.tensor (B.tensor C)).PaidMap (B.tensor (A.tensor C)) (referenceTrailingIdentity f Y) :=
    ((L.tensor (identity C)).associateInputRight).associateOutputRight
  let second : (B.tensor (A.tensor C)).PaidMap ((B.tensor C).tensor A)
      ((Id[X] ⊗ₖ g).submatrix (Equiv.prodAssoc X Y U) id) :=
    ((identity B).tensor H).associateOutputLeft
  let joined := first.series second
  refine ⟨joined.placed,joined.scale,?_⟩
  exact joined.read.trans (congrArg
    (fun M => ((A.tensor (B.tensor C)).multiplier ((B.tensor C).tensor A) joined.scale) •
      (((B.tensor C).tensor A).chart * M * (A.tensor (B.tensor C)).chartᴴ))
    (referenceCarrierWordPass_eq f g))

end SymPlGH.TwoSorted.NativePacketCut.PaidMap
