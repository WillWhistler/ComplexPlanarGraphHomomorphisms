module

public import SymPlGH.Problem.NativeSource.NativeSourceOneSocketRead
public import SymPlGH.Problem.NativePacket.NativePacketMate

/-!
# The projected cup of an original graded cut

Turn the original occupied projector once. Its two sockets are
the original cut followed by the genuine signed dual, with the
same equal-class coefficients in those occupied coordinates.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped Matrix

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {X : Type} [Fintype X] [DecidableEq X] {word : Fin n → Bool} {current : Fin n → R.PortCurrent}

namespace NativePacketCut

/-- The class cup is the literal bend of the original occupied
projector. It reads one exactly at equal original class labels. -/
def projectedCup (A : NativePacketCut R embed word current X) :
    (empty R embed).PaidMap (A.tensor A.dual)
      (Matrix.of fun (out,back) (_ : Unit) => (1 : Matrix X X ℂ) out back) :=
  (PaidMap.identity A).bend

/-- The scale of the projected cup of a packet cut is its projector scale. -/
@[simp] theorem projectedCup_scale (A : NativePacketCut R embed word current X) :
    A.projectedCup.scale = A.projectorScale := rfl

end NativePacketCut

namespace NativeSourceOneEncoding

variable {I U : Type} [Fintype I] [DecidableEq I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {source : U → PlacedCheckerboardSource R false true lc rc embed} {one a b : U}
  {A : NativeMarkedSourcePacket source a b word current X}
  (leftHost : CheckerboardEncoderControl R false lc embed)
  (rightHost : CheckerboardEncoderControl R true rc embed)
  (E : NativeSourceOneEncoding one A) (F : NativeSourceOneEncoding one A.dual)

end NativeSourceOneEncoding
end SymPlGH.TwoSorted
