module

public import SymPlGH.Problem.NativeCheckerboard.NativeCheckerboardBodyPrivate
public import SymPlGH.Problem.NativeCheckerboard.NativeCheckerboardRightChart

/-!
# Local origins of a checkerboard body step

The split, the first head, and every old tail coupon have
their original local vertices at the new body addresses.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record.CheckerboardSiteCoupon

open SymPlGH.TwoSorted MarkedRectangularOperator SymPlGH.Record.CheckerboardBodyWire
open PlanarHom.MultiGraph

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}
    {grade leaf : R.PortCurrent} (D : CheckerboardSiteCouponMenu R side false grade leaf)

/-- The vertices of the split seam piece. -/
abbrev SplitVertex (n : ℕ) := (splitAtom D n).SeamPieceVertex (a := 2) (b := 4)
/-- The vertices of a step group. -/
abbrev GroupVertex (n : ℕ) := StepVertex n (splitAtom D n).PrivateVertex (RightPrivate D n)

/-- The step group vertices are the vertices of the next body. -/
def stepVertexNames (n : ℕ) : GroupVertex D n ≃ BodyVertex D (n+1) :=
  (Equiv.refl (CheckerboardBodyWire (n+1))).sumCongr (stepPrivate D n)

abbrev NativeCheckerboardBodyStepMaps.DStep (n : ℕ) :=
  stepPlacement n (splitAtom D n).PrivateVertex (RightPrivate D n)
open NativeCheckerboardBodyStepMaps

/-- The address of a split vertex in the next body. -/
def splitAddress (n : ℕ) (z : SplitVertex D n) : BodyVertex D (n+1) :=
  stepVertexNames D n ((DStep D n).left z)

/-- The address of a right vertex in the next body. -/
def rightAddress (n : ℕ) (z : RightVertex D n) : BodyVertex D (n+1) :=
  (stepVertexNames D n) (z.map (fun w => successor n (.inr w)) Sum.inr)

/-- The address of a head vertex in the next body. -/
def headAddress (n : ℕ) (z : HeadWire ⊕ HeadPrivate D) : BodyVertex D (n+1) :=
  rightAddress D n (z.map Sum.inl Sum.inl)

/-- The address of an old body vertex in the next body. -/
def tailAddress (n : ℕ) (z : BodyVertex D n) : BodyVertex D (n+1) :=
  rightAddress D n (z.map Sum.inr Sum.inr)

/-- The address of a local vertex of a coupon. -/
def localAddress (n : ℕ) (c : BodyCoupon n) (v : (bodyNative D n).Local c) : BodyVertex D n :=
  bodyVertices D n ((bodyNative D n).vertex c v)

/-- The split address of a split vertex is its local address, in the next body, at the split
    coupon. -/
theorem splitAddress_local (n : ℕ) (z : SplitVertex D n) :
    splitAddress D n z = localAddress D (n+1) (splitCoupon n)
      ((splitCopy D n).incidence.vertex ((splitAtom D n).seamPieceNumber z)) := by
  rcases z with i | (j | p)
  · have read := (splitAtom D n).seamPieceNumber_kept (a := 2) (b := 4) i
    rw [read,splitCopy_port,localAddress]
    refine Eq.trans ?_ ((congrArg (bodyVertices D (n+1))
      ((bodyNative D (n+1)).vertex_port (splitCoupon n) (show Port (.inr (splitCoupon n)) from Fin.castAdd 4 i))).symm)
    fin_cases i <;> rfl
  · have read := (splitAtom D n).seamPieceNumber_shared (a := 2) (b := 4) j
    rw [read,splitCopy_port,localAddress]
    refine Eq.trans ?_ ((congrArg (bodyVertices D (n+1))
      ((bodyNative D (n+1)).vertex_port (splitCoupon n) (show Port (.inr (splitCoupon n)) from Fin.natAdd 2 j))).symm)
    fin_cases j <;> rfl
  · have read := (splitAtom D n).seamPieceNumber_private (a := 2) (b := 4) p
    rw [read,localAddress]
    change splitAddress D n (.inr (.inr p)) =
      bodyVertices D (n+1) ((bodyNative D (n+1)).vertex (splitCoupon n) (splitPrivate D n p).val)
    rw [NativeSeamGraph.vertex_private]
    rfl

/-- The head address of a head vertex is its local address, in the next body, at the first head
    coupon. -/
theorem headAddress_local (n : ℕ) (v : (headAtom D).OldVertex) :
    headAddress D n (headAddresses D v) = localAddress D (n+1) (firstHeadCoupon n)
      ((firstHeadCopy D n).incidence.vertex v) := by
  obtain ⟨p|x,rfl⟩ := (orderedPortVertexEquiv (headAtom D).ports).surjective v
  · rw [orderedPortVertexEquiv_port,firstHeadCopy_port,localAddress]
    refine Eq.trans ?_ ((congrArg (bodyVertices D (n+1))
      ((bodyNative D (n+1)).vertex_port (firstHeadCoupon n) (show Port (.inr (firstHeadCoupon n)) from p))).symm)
    unfold headAddresses
    rw [Equiv.trans_apply,← orderedPortVertexEquiv_port,Equiv.symm_apply_apply]
    fin_cases p <;> rfl
  · rw [orderedPortVertexEquiv_private,localAddress]
    change headAddress D n (headAddresses D x.val) =
      bodyVertices D (n+1) ((bodyNative D (n+1)).vertex (firstHeadCoupon n) (firstHeadPrivate D n x).val)
    rw [NativeSeamGraph.vertex_private]
    unfold headAddresses
    rw [Equiv.trans_apply,← orderedPortVertexEquiv_private,Equiv.symm_apply_apply]
    rfl

private theorem advanced_role (n : ℕ) (c : BodyCoupon n) (p : Port (.inr c)) :
    bodyWireEquiv (n+1) (bodyRole (advanceCoupon c) (advancePort c p)) =
      advance (bodyWireEquiv n (bodyRole c p)) := by
  apply Option.some.inj
  refine (bodyWireEquiv_some _ _).trans ((advance_role c p).trans ?_)
  exact (congrArg (Option.map advance) (bodyWireEquiv_some n (bodyRole c p))).symm

/-- The tail address of a local vertex of a coupon is its local address, in the next body, at the
    advanced coupon. -/
theorem tailAddress_local (n : ℕ) (c : BodyCoupon n) (v : (bodyNative D n).Local c) :
    tailAddress D n (localAddress D n c v) = localAddress D (n+1) (advanceCoupon c)
      ((advanceLocalIncidence D c).incidence.vertex v) := by
  obtain ⟨p|x,rfl⟩ := (orderedPortVertexEquiv ((bodyNative D n).ports c)).surjective v
  · rw [orderedPortVertexEquiv_port,advanceLocalIncidence_port,localAddress,localAddress,
    NativeSeamGraph.vertex_port,NativeSeamGraph.vertex_port]
    exact congrArg Sum.inl (advanced_role n c p).symm
  · rw [orderedPortVertexEquiv_private,localAddress,NativeSeamGraph.vertex_private,localAddress]
    change tailAddress D n (bodyVertices D n (.inr ⟨c,x⟩)) =
      bodyVertices D (n+1) ((bodyNative D (n+1)).vertex (advanceCoupon c) (advancePrivate D n c x).val)
    rw [NativeSeamGraph.vertex_private]
    rfl

end SymPlGH.Record.CheckerboardSiteCoupon
