module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWFourLoopFactors

/-!
# Two parallel right links between quartic equality vertices

An ordered pair of right binary boxes is attached to EQ₄. Joining this
block to the preceding pair of output ports is a pair of planar adjacent
closures. On the two copy colours, the join multiplies ordinary matrices.
-/

@[expose] public section

namespace SymPlGH.Bridge.KowalczykQuartic

open SymPlGH.Statement SymPlGH.Diagram.HalfEdge
open SymPlGH.Encoding.FinRemoval
open scoped Matrix

variable {K : Type} [Field K] {palette : Palette K 2}

abbrev LeftPair (palette : Palette K 2) :=
  PaletteFormalBoundary palette (fun _ : Fin 4 => true)

abbrev RightBox (palette : Palette K 2) :=
  PaletteFormalBoundary palette (fun _ : Fin 2 => false)

abbrev BooleanCSPCaiFuGWQuarticParallelLinks.Link (palette : Palette K 2) :=
  PaletteFormalBoundary palette ![false, false, true, true]
open BooleanCSPCaiFuGWQuarticParallelLinks

/-- Relabelling colours keeps every boundary point ended at a vertex. -/
theorem relabelColour_vertexEnded {n : ℕ} {word newWord : Fin n → Bool}
    (boundary : PaletteFormalBoundary palette word) (same : word = newWord) :
    (boundary.relabelColour same).gadget.shape.BoundaryVertexEnded ↔
      boundary.gadget.shape.BoundaryVertexEnded := by
  subst newWord
  rfl

/-- The four-index tensor equal to `W x z` when `x = y` and `z = w`, and zero otherwise. -/
def pairedCopyTensor (W : Matrix (Fin 2) (Fin 2) K) (x y z w : Fin 2) : K :=
  if x = y ∧ z = w then W x z else 0

/-- Attaching a box at the last port of a quaternary boundary gives, at `![a, b, c, d]`, the sum
    over `i` of `host ![b, c, d, i] * box ![i, a]`. -/
theorem attachLast_four_value
    {word : Fin 4 → Bool} {boxWord : Fin 2 → Bool}
    (host : PaletteFormalBoundary palette word) (box : PaletteFormalBoundary palette boxWord)
    (opposite : word 3 ≠ boxWord 0) (a b c d : Fin 2) :
    (host.attachTwoPortAtLast box opposite).sourceValue ![a,b,c,d] =
      ∑ i : Fin 2, host.sourceValue ![b,c,d,i] * box.sourceValue ![i,a] := by
  rw [PaletteFormalBoundary.sourceValue_attachTwoPortAtLast]
  unfold PaletteFormalBoundary.twoPortLastContract
  apply Finset.sum_congr rfl
  intro i _
  have hostOrder : Fin.snoc (Fin.tail ![a,b,c,d]) i = ![b,c,d,i] := by
    funext j
    fin_cases j <;> rfl
  have ends : Fin.cons i (fun _ : Fin 1 => (![a,b,c,d] : Fin 4 → Fin 2) 0) = ![i,a] := by
    funext j
    fin_cases j <;> rfl
  rw [hostOrder, ends]

/-- Attaching a box at the first port of a quaternary boundary gives, at `![a, b, c, d]`, the sum
    over `i` of `host ![i, b, c, d] * box ![i, a]`. -/
theorem attachFirst_four_value
    {word : Fin 4 → Bool} {boxWord : Fin 2 → Bool}
    (host : PaletteFormalBoundary palette word) (box : PaletteFormalBoundary palette boxWord)
    (opposite : word 0 ≠ boxWord 0) (a b c d : Fin 2) :
    (host.attachTwoPortAtFirst box opposite).sourceValue ![a,b,c,d] =
      ∑ i : Fin 2, host.sourceValue ![i,b,c,d] * box.sourceValue ![i,a] := by
  rw [PaletteFormalBoundary.sourceValue_attachTwoPortAtFirst]
  apply Finset.sum_congr rfl
  intro i _
  have hostOrder : Fin.cons i (Fin.tail ![a,b,c,d]) = ![i,b,c,d] := by
    funext j
    fin_cases j <;> rfl
  have ends : Fin.cons i (fun _ : Fin 1 => (![a,b,c,d] : Fin 4 → Fin 2) 0) = ![i,a] := by
    funext j
    fin_cases j <;> rfl
  rw [hostOrder, ends]

variable (a b : K)

/-- Two parallel right links between quartic equality vertices. -/
def parallelLink (p q : RightBox (guoWilliamsF2Palette a b)) :
    Link (guoWilliamsF2Palette a b) :=
  (((guoWilliamsF2DegreeFourEq a b).attachTwoPortAtLast q (by decide)).attachTwoPortAtLast
    p (by decide)).relabelColour (by
      funext i
      fin_cases i <;> decide)

/-- The parallel link of two boxes is diagonal in its last two ports with the product of the box
    values. -/
theorem parallelLink_value (p q : RightBox (guoWilliamsF2Palette a b))
    (r s x y : Fin 2) :
    (parallelLink a b p q).sourceValue ![r,s,x,y] =
      if x = y then p.sourceValue ![x,r] * q.sourceValue ![x,s] else 0 := by
  rw [parallelLink, PaletteFormalBoundary.sourceValue_relabelColour, attachLast_four_value]
  simp_rw [attachLast_four_value, guoWilliamsF2DegreeFourEq_sourceValue]
  fin_cases x <;> fin_cases y <;>
    simp [Fin.sum_univ_two, caiFuCopySignature, funext_iff, Fin.forall_fin_succ, mul_comm]

/-- The parallel link gadget uses only allowed labels. -/
theorem parallelLink_usesLabels (p q : RightBox (guoWilliamsF2Palette a b))
    {allowed : Bool × ℕ → Prop} (eqFour : allowed (false, 4))
    (hp : p.UsesLabels allowed) (hq : q.UsesLabels allowed) :
    (parallelLink a b p q).UsesLabels allowed := by
  unfold parallelLink
  exact PaletteFormalBoundary.usesLabels_relabelColour _
    (PaletteFormalBoundary.usesLabels_attachTwoPortAtLast
      (PaletteFormalBoundary.usesLabels_attachTwoPortAtLast
        (guoWilliamsF2DegreeFourEq_usesLabels a b eqFour) hq (by decide)) hp (by decide))

/-- Every boundary point of the parallel link gadget ends at a vertex. -/
theorem parallelLink_boundaryVertexEnded (p q : RightBox (guoWilliamsF2Palette a b)) :
    (parallelLink a b p q).gadget.shape.BoundaryVertexEnded := by
  unfold parallelLink
  rw [relabelColour_vertexEnded]
  let host := guoWilliamsF2DegreeFourEq a b
  let first := host.attachTwoPortAtLast q (by decide)
  have firstEnded : first.gadget.shape.BoundaryVertexEnded :=
    attachLast_boundaryVertexEnded (guoWilliamsF2Palette a b) (n := 3) host q (by decide)
      host.uniform_boundaryVertexEnded q.uniform_boundaryVertexEnded
  exact attachLast_boundaryVertexEnded (guoWilliamsF2Palette a b) (n := 3) first p (by decide)
    firstEnded p.uniform_boundaryVertexEnded

/-- The parallel link gadget has as many closed circles as its two boxes together. -/
theorem parallelLink_circles (p q : RightBox (guoWilliamsF2Palette a b)) :
    (parallelLink a b p q).gadget.shape.circles =
      q.gadget.shape.circles + p.gadget.shape.circles := by
  have copyFree : (guoWilliamsF2DegreeFourEq a b).gadget.shape.circles = 0 :=
    PaletteFormalBoundary.paletteCorollaBoundaryAtArity_circles _ _ _ _
  unfold parallelLink
  rw [PaletteFormalBoundary.relabelColour_circles,
    attachLast_circles _ _ _ _ (attachLast_boundaryVertexEnded _ _ _ _
      (guoWilliamsF2DegreeFourEq a b).uniform_boundaryVertexEnded q.uniform_boundaryVertexEnded)
      p.uniform_boundaryVertexEnded,
    attachLast_circles _ _ _ _ (guoWilliamsF2DegreeFourEq a b).uniform_boundaryVertexEnded
      q.uniform_boundaryVertexEnded, copyFree, zero_add]

def joinFirst (host : LeftPair palette) (next : Link palette) :=
  (host.juxtapose next).closeAdjacentCanonical
    (3 : Fin 8) (4 : Fin 8) (2 : Fin 8)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Connect the two adjacent interface wires in the only
order compatible with their planar boundary order. -/
def joinParallelLink (host : LeftPair palette) (next : Link palette) : LeftPair palette :=
  ((joinFirst host next).closeAdjacentCanonical
    (2 : Fin 6) (3 : Fin 6) (1 : Fin 6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).relabelColour (by
      funext i
      fin_cases i <;> decide)

private theorem joinFirst_value (host : LeftPair palette) (next : Link palette)
    (x y u v z w : Fin 2) :
    (joinFirst host next).sourceValue ![x,y,u,v,z,w] =
      ∑ t : Fin 2, host.sourceValue ![x,y,u,t] * next.sourceValue ![t,v,z,w] := by
  rw [joinFirst, PaletteFormalBoundary.sourceValue_closeAdjacentCanonical]
  unfold contractBoundaryPair
  apply Finset.sum_congr rfl
  intro t _
  have assignment :
      extendBoundaryAssignment (3 : Fin 8) 4
        (![x,y,u,v,z,w] ∘ removeTwoEquivOfDistinct 3 4 (by decide)) t =
        ![x,y,u,t,t,v,z,w] := by
    funext i
    fin_cases i <;> rfl
  rw [assignment, PaletteFormalBoundary.sourceValue_juxtapose]
  unfold juxtaposeBoundaryTensor
  have hostOrder : (![x,y,u,t,t,v,z,w] ∘ Fin.castAdd 4 : Fin 4 → Fin 2) = ![x,y,u,t] := by
    funext j
    fin_cases j <;> rfl
  have nextOrder : (![x,y,u,t,t,v,z,w] ∘ Fin.natAdd 4 : Fin 4 → Fin 2) = ![t,v,z,w] := by
    funext j
    fin_cases j <;> rfl
  rw [hostOrder, nextOrder]

/-- Joining a link to a host contracts them on two shared ports. -/
theorem joinParallelLink_value (host : LeftPair palette) (next : Link palette)
    (x y z w : Fin 2) :
    (joinParallelLink host next).sourceValue ![x,y,z,w] =
      ∑ u : Fin 2, ∑ t : Fin 2, host.sourceValue ![x,y,u,t] * next.sourceValue ![t,u,z,w] := by
  rw [joinParallelLink, PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_closeAdjacentCanonical]
  unfold contractBoundaryPair
  apply Finset.sum_congr rfl
  intro u _
  have assignment :
      extendBoundaryAssignment (2 : Fin 6) 3
        (![x,y,z,w] ∘ removeTwoEquivOfDistinct 2 3 (by decide)) u =
        ![x,y,u,u,z,w] := by
    funext i
    fin_cases i <;> rfl
  rw [assignment, joinFirst_value]

/-- Joining a parallel link uses only allowed labels. -/
theorem joinParallelLink_usesLabels (host : LeftPair palette) (next : Link palette)
    {allowed : Bool × ℕ → Prop} (hh : host.UsesLabels allowed) (hn : next.UsesLabels allowed) :
    (joinParallelLink host next).UsesLabels allowed := by
  unfold joinParallelLink joinFirst
  apply PaletteFormalBoundary.usesLabels_relabelColour
  apply PaletteFormalBoundary.usesLabels_closeAdjacentCanonical
  apply PaletteFormalBoundary.usesLabels_closeAdjacentCanonical
  exact PaletteFormalBoundary.usesLabels_juxtapose hh hn

/-- For a boundary-vertex-ended link, joining it to a host adds the link's closed circles to the
    host's. -/
theorem joinParallelLink_circles (host : LeftPair palette) (next : Link palette)
    (ended : next.gadget.shape.BoundaryVertexEnded) :
    (joinParallelLink host next).gadget.shape.circles =
      host.gadget.shape.circles + next.gadget.shape.circles := by
  have bothEnded := host.juxtapose_boundaryVertexEnded next host.uniform_boundaryVertexEnded ended
  have firstEnded : (joinFirst host next).gadget.shape.BoundaryVertexEnded := by
    unfold joinFirst
    exact PaletteFormalBoundary.closeAdjacentCanonical_boundaryVertexEnded _ _ _ _ _ _ _ _ _ _ bothEnded
  unfold joinParallelLink
  rw [PaletteFormalBoundary.relabelColour_circles,
    PaletteFormalBoundary.closeAdjacentCanonical_circles_of_boundaryVertexEnded
      _ _ _ _ _ _ _ _ _ _ firstEnded]
  unfold joinFirst
  rw [PaletteFormalBoundary.closeAdjacentCanonical_circles_of_boundaryVertexEnded
    _ _ _ _ _ _ _ _ _ _ bothEnded, PaletteFormalBoundary.juxtapose_circles]

/-- The quaternary equality has the paired copy tensor as value. -/
theorem copyFour_pairedCopyTensor (x y z w : Fin 2) :
    (guoWilliamsF2DegreeFourEq a b).sourceValue ![x,y,z,w] =
      pairedCopyTensor (1 : Matrix (Fin 2) (Fin 2) K) x y z w := by
  rw [guoWilliamsF2DegreeFourEq_sourceValue]
  fin_cases x <;> fin_cases y <;> fin_cases z <;> fin_cases w <;>
    simp [caiFuCopySignature, pairedCopyTensor, funext_iff, Fin.forall_fin_succ]

/-- Joining a parallel link to a left pair gives the paired copy tensor of `W` times the entrywise
    product of the transposed tables of the two boxes. -/
theorem joinParallelLink_pairedCopyTensor
    (host : LeftPair (guoWilliamsF2Palette a b)) (p q : RightBox (guoWilliamsF2Palette a b))
    (W P Q : Matrix (Fin 2) (Fin 2) K)
    (hh : ∀ x y z w : Fin 2, host.sourceValue ![x,y,z,w] = pairedCopyTensor W x y z w)
    (hp : ∀ x y : Fin 2, p.sourceValue ![x,y] = P x y)
    (hq : ∀ x y : Fin 2, q.sourceValue ![x,y] = Q x y)
    (x y z w : Fin 2) :
    (joinParallelLink host (parallelLink a b p q)).sourceValue ![x,y,z,w] =
      pairedCopyTensor (W * Matrix.of (fun i j => P j i * Q j i)) x y z w := by
  rw [joinParallelLink_value]
  simp_rw [hh, parallelLink_value, hp, hq, pairedCopyTensor]
  fin_cases x <;> fin_cases y <;> fin_cases z <;> fin_cases w <;>
    simp [Fin.sum_univ_two, Matrix.mul_apply]

end SymPlGH.Bridge.KowalczykQuartic
