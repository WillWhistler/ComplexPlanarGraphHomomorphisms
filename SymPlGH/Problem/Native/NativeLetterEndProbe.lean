module

public import SymPlGH.Problem.Native.NativePaidProbeMate
public import SymPlGH.Problem.Native.NativeTypedReferencePath
public import SymPlGH.Core.MixedProbeProjectedPoint

/-!
# The transparent identity on the native letter and its dual

The ordered pair uses the original signed word followed by its
genuine dual. Each crossing pays its own field scalar in that
occupied chart.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativePacketCut.PaidMap

open SymPlGH SymPlGH.NativeOwner CopyPartition Matrix
open SymPlGH.ChannelProjection (entries)
open scoped Matrix

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P} {emb : P.field.K →+* ℂ}
  {I X C : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] [Fintype C] [DecidableEq C]
  {side : Bool} {colour : I ↪ Fin l ⊕ Fin r} {u : Fin a → Bool} {v : Fin b → Bool}
  {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent}
  {Q : NativePacketCut R emb u p C} {A : NativePacketCut R emb v q X}
  {f : Matrix (X × C) (C × X) ℂ} (F : (Q.tensor A).PaidMap (A.tensor Q) f)
  (control : CheckerboardEncoderControl R side colour emb)

/-- The two physical passages act on the matrix coordinates of the
original letter, using its occupied dual as the second rail. -/
def letterEndProbe (blocks : CheckerboardBlockProjections f) :
    (Q.tensor (A.tensor A.dual)).PaidMap ((A.tensor A.dual).tensor Q) (mixedProbePassage f f) := by
  let G := F.typedReferenceThroughPair (F.genuineProbeMate control blocks.hermitian)
  exact ⟨G.placed,G.scale,G.read.trans (congrArg (fun m =>
    (Q.tensor (A.tensor A.dual)).multiplier ((A.tensor A.dual).tensor Q) G.scale •
      (((A.tensor A.dual).tensor Q).chart * m * (Q.tensor (A.tensor A.dual)).chartᴴ))
    (referenceCarrierWordPass_eq f (oppositeProbePassage f)))⟩

/-- On the paired chart the COPY block resolution still holds, and the
genuine cup of the signed letter passes with the original code label. -/
theorem letterEndProbe_laws (blocks : CheckerboardBlockProjections f) :
    CheckerboardBlockProjections (mixedProbePassage f f) ∧
      ∀ j i, passageBlock (mixedProbePassage f f) j i *ᵥ entries (1 : Matrix X X ℂ) =
        if j = i then entries (1 : Matrix X X ℂ) else 0 := by
  refine ⟨mixedProbePassage_blocks f f blocks blocks,?_⟩
  intro j i
  exact mixedProbePassage_intertwiningPoint f f 1 blocks (fun _ _ => by simp) j i

end SymPlGH.TwoSorted.NativePacketCut.PaidMap
