module

public import SymPlGH.Diagram.CodeDisjoint
public import SymPlGH.Source.GeneratedComponentSum
public import SymPlGH.Source.Permutation.PermutationCycleJoin
public import SymPlGH.Source.Substitution.Components

/-!
# Canonical rotation of shape-code disjoint union

Canonical `ShapeCode.disjointUnion` concatenates both ordered boundary
tables into one distinguished boundary cycle.  On the disjoint sum of the
old flag carriers:

* edge pairing is the plain sum;
* every internal vertex rotation is the plain sum; and
* when both boundary blocks are nonempty, the two predecessor cycles are
  joined by one cross-summand swap of their wrap targets.

This module proves only those exact permutation statements.  Count, Euler,
genus, and substitution consequences belong to later modules.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Diagram

namespace ShapeCode

/-- Boundary positions from two shapes, mapped to their flags while
retaining the summand tag. -/
def boundaryFlagSum
    (first second : ShapeCode) :
    Fin first.boundaryCount ⊕
        Fin second.boundaryCount →
      Fin first.flag_count ⊕
        Fin second.flag_count
  | Sum.inl boundary =>
      Sum.inl (first.boundaryFlag boundary)
  | Sum.inr boundary =>
      Sum.inr (second.boundaryFlag boundary)

/-- The tagged boundary-to-flag map is injective for two well-formed
shapes. -/
theorem boundaryFlagSum_injective
    (first second : ShapeCode)
    (hfirst : first.WellFormed)
    (hsecond : second.WellFormed) :
    Function.Injective
      (boundaryFlagSum first second) := by
  intro source target hequal
  cases source with
  | inl source =>
      cases target with
      | inl target =>
          apply congrArg Sum.inl
          have hattach :=
            congrArg first.attach
              (Sum.inl.inj hequal)
          rw [
            hfirst.attach_boundaryFlag,
            hfirst.attach_boundaryFlag
          ] at hattach
          exact Sum.inr.inj hattach
      | inr target =>
          exact (Sum.inl_ne_inr hequal).elim
  | inr source =>
      cases target with
      | inl target =>
          exact (Sum.inr_ne_inl hequal).elim
      | inr target =>
          apply congrArg Sum.inr
          have hattach :=
            congrArg second.attach
              (Sum.inr.inj hequal)
          rw [
            hsecond.attach_boundaryFlag,
            hsecond.attach_boundaryFlag
          ] at hattach
          exact Sum.inr.inj hattach

/-- Segment compression sends a tagged old boundary flag to the
corresponding concatenated boundary flag. -/
theorem disjointUnion_boundaryFlagSum
    (first second : ShapeCode)
    (position :
      Fin first.boundaryCount ⊕
        Fin second.boundaryCount) :
    (@finSumFinEquiv
      first.flag_count second.flag_count)
        (boundaryFlagSum
          first second position) =
      (first.disjointUnion second).boundaryFlag
        ((@finSumFinEquiv
          first.boundaryCount
          second.boundaryCount)
          position) := by
  cases position with
  | inl boundary =>
      exact
        (SymPlGH.Diagram.ShapeCode.disjointUnion_boundaryFlag_castAdd
          first second boundary).symm
  | inr boundary =>
      exact
        (SymPlGH.Diagram.ShapeCode.disjointUnion_boundaryFlag_natAdd
          first second boundary).symm

/-- The edge pairing of dependent-code disjoint union is the transported
plain sum of the old pairings. -/
theorem disjointUnion_pairing_intertwines
    (first second : ShapeCode)
    (hfirst : first.WellFormed)
    (hsecond : second.WellFormed)
    (point :
      Fin first.flag_count ⊕
        Fin second.flag_count) :
    (@finSumFinEquiv
      first.flag_count second.flag_count)
        ((Equiv.Perm.sumCongr
          (canonicalComponentSystem
            first hfirst).right
          (canonicalComponentSystem
            second hsecond).right)
          point) =
      (first.disjointUnion second).pairing
        ((@finSumFinEquiv
          first.flag_count second.flag_count)
          point) := by
  change
    (@finSumFinEquiv
      first.flag_count second.flag_count)
        ((Equiv.Perm.sumCongr
          (HalfEdge.pairingPermutation
            (first.structuralDiagram hfirst))
          (HalfEdge.pairingPermutation
            (second.structuralDiagram hsecond)))
          point) =
      (first.disjointUnion second).pairing
        ((@finSumFinEquiv
          first.flag_count second.flag_count)
          point)
  cases point with
  | inl point =>
      exact
        (SymPlGH.Diagram.ShapeCode.disjointUnion_pairing_castAdd
          first second point).symm
  | inr point =>
      exact
        (SymPlGH.Diagram.ShapeCode.disjointUnion_pairing_natAdd
          first second point).symm

/-- Tagged wrap flags whose target swap joins two nonempty boundary
predecessor cycles. -/
def disjointUnionBoundarySwap
    (first second : ShapeCode)
    (hfirstBoundary : 0 < first.boundaryCount)
    (hsecondBoundary : 0 < second.boundaryCount) :
    Equiv.Perm
      (Fin first.flag_count ⊕
        Fin second.flag_count) :=
  Equiv.swap
    (Sum.inl
      (first.boundaryFlag
        (Permutation.lastOfPositive
          hfirstBoundary)))
    (Sum.inr
      (second.boundaryFlag
        (Permutation.lastOfPositive
          hsecondBoundary)))

/-- The canonical rotation at an initial-segment internal port is the
transported old canonical rotation. -/
theorem disjointUnion_rotation_port_left
    (first second : ShapeCode)
    (hfirst : first.WellFormed)
    (hsecond : second.WellFormed)
    (vertex : Fin first.vertexCount)
    (port : Fin (first.arity vertex)) :
    (@finSumFinEquiv
      first.flag_count second.flag_count)
        (Sum.inl
          (canonicalRotation first hfirst
            (first.portFlag vertex port))) =
      canonicalRotation
        (first.disjointUnion second)
        (SymPlGH.Diagram.ShapeCode.disjointUnion_wellFormed
          hfirst hsecond)
        ((@finSumFinEquiv
          first.flag_count second.flag_count)
          (Sum.inl
            (first.portFlag vertex port))) := by
  rw [canonicalRotation_port]
  change
    Fin.castAdd second.flag_count
        (first.portFlag vertex
          ((finRotate
            (first.arity vertex)).symm port)) =
      canonicalRotation
        (first.disjointUnion second)
        (SymPlGH.Diagram.ShapeCode.disjointUnion_wellFormed
          hfirst hsecond)
        (Fin.castAdd second.flag_count
          (first.portFlag vertex port))
  have hinput :=
    SymPlGH.Diagram.ShapeCode.disjointUnion_portFlag_castAdd
      first second vertex
      (SymPlGH.Diagram.ShapeCode.leftPortIn
        first second vertex port)
  have houtput :=
    SymPlGH.Diagram.ShapeCode.disjointUnion_portFlag_castAdd
      first second vertex
      (SymPlGH.Diagram.ShapeCode.leftPortIn
        first second vertex
        ((finRotate
          (first.arity vertex)).symm port))
  have hinputClean :
      (first.disjointUnion second).portFlag
          (Fin.castAdd second.vertexCount vertex)
          (SymPlGH.Diagram.ShapeCode.leftPortIn
            first second vertex port) =
        Fin.castAdd second.flag_count
          (first.portFlag vertex port) := by
    simp [
      SymPlGH.Diagram.ShapeCode.disjointUnion,
      SymPlGH.Diagram.ShapeCode.leftPortIn,
      SymPlGH.Diagram.ShapeCode.leftPort,
      SymPlGH.Diagram.ShapeCode.unionArity
    ]
  have houtputClean :
      (first.disjointUnion second).portFlag
          (Fin.castAdd second.vertexCount vertex)
          (SymPlGH.Diagram.ShapeCode.leftPortIn
            first second vertex
              ((finRotate
                (first.arity vertex)).symm port)) =
        Fin.castAdd second.flag_count
          (first.portFlag vertex
            ((finRotate
              (first.arity vertex)).symm port)) := by
    simp [
      SymPlGH.Diagram.ShapeCode.disjointUnion,
      SymPlGH.Diagram.ShapeCode.leftPortIn,
      SymPlGH.Diagram.ShapeCode.leftPort,
      SymPlGH.Diagram.ShapeCode.unionArity
    ]
  have hpredecessor :
      (finRotate
        ((first.disjointUnion second).arity
          (Fin.castAdd
            second.vertexCount vertex))).symm
          (SymPlGH.Diagram.ShapeCode.leftPortIn
            first second vertex port) =
        SymPlGH.Diagram.ShapeCode.leftPortIn
          first second vertex
            ((finRotate
              (first.arity vertex)).symm port) := by
    simpa only [
      SymPlGH.Diagram.ShapeCode.leftPortIn
    ] using
      Permutation.finRotate_symm_cast
        (SymPlGH.Diagram.ShapeCode.disjointUnion_arity_castAdd
          first second vertex).symm
        port
  rw [← hinputClean, canonicalRotation_port,
    hpredecessor, houtputClean]

/-- The canonical rotation at a following-segment internal port is the
transported old canonical rotation. -/
theorem disjointUnion_rotation_port_right
    (first second : ShapeCode)
    (hfirst : first.WellFormed)
    (hsecond : second.WellFormed)
    (vertex : Fin second.vertexCount)
    (port : Fin (second.arity vertex)) :
    (@finSumFinEquiv
      first.flag_count second.flag_count)
        (Sum.inr
          (canonicalRotation second hsecond
            (second.portFlag vertex port))) =
      canonicalRotation
        (first.disjointUnion second)
        (SymPlGH.Diagram.ShapeCode.disjointUnion_wellFormed
          hfirst hsecond)
        ((@finSumFinEquiv
          first.flag_count second.flag_count)
          (Sum.inr
            (second.portFlag vertex port))) := by
  rw [canonicalRotation_port]
  change
    Fin.natAdd first.flag_count
        (second.portFlag vertex
          ((finRotate
            (second.arity vertex)).symm port)) =
      canonicalRotation
        (first.disjointUnion second)
        (SymPlGH.Diagram.ShapeCode.disjointUnion_wellFormed
          hfirst hsecond)
        (Fin.natAdd first.flag_count
          (second.portFlag vertex port))
  have hinput :=
    SymPlGH.Diagram.ShapeCode.disjointUnion_portFlag_natAdd
      first second vertex
      (SymPlGH.Diagram.ShapeCode.rightPortIn
        first second vertex port)
  have houtput :=
    SymPlGH.Diagram.ShapeCode.disjointUnion_portFlag_natAdd
      first second vertex
      (SymPlGH.Diagram.ShapeCode.rightPortIn
        first second vertex
        ((finRotate
          (second.arity vertex)).symm port))
  have hinputClean :
      (first.disjointUnion second).portFlag
          (Fin.natAdd first.vertexCount vertex)
          (SymPlGH.Diagram.ShapeCode.rightPortIn
            first second vertex port) =
        Fin.natAdd first.flag_count
          (second.portFlag vertex port) := by
    simp [
      SymPlGH.Diagram.ShapeCode.disjointUnion,
      SymPlGH.Diagram.ShapeCode.rightPortIn,
      SymPlGH.Diagram.ShapeCode.rightPort,
      SymPlGH.Diagram.ShapeCode.unionArity
    ]
  have houtputClean :
      (first.disjointUnion second).portFlag
          (Fin.natAdd first.vertexCount vertex)
          (SymPlGH.Diagram.ShapeCode.rightPortIn
            first second vertex
              ((finRotate
                (second.arity vertex)).symm port)) =
        Fin.natAdd first.flag_count
          (second.portFlag vertex
            ((finRotate
              (second.arity vertex)).symm port)) := by
    simp [
      SymPlGH.Diagram.ShapeCode.disjointUnion,
      SymPlGH.Diagram.ShapeCode.rightPortIn,
      SymPlGH.Diagram.ShapeCode.rightPort,
      SymPlGH.Diagram.ShapeCode.unionArity
    ]
  have hpredecessor :
      (finRotate
        ((first.disjointUnion second).arity
          (Fin.natAdd
            first.vertexCount vertex))).symm
          (SymPlGH.Diagram.ShapeCode.rightPortIn
            first second vertex port) =
        SymPlGH.Diagram.ShapeCode.rightPortIn
          first second vertex
            ((finRotate
              (second.arity vertex)).symm port) := by
    simpa only [
      SymPlGH.Diagram.ShapeCode.rightPortIn
    ] using
      Permutation.finRotate_symm_cast
        (SymPlGH.Diagram.ShapeCode.disjointUnion_arity_natAdd
          first second vertex).symm
        port
  rw [← hinputClean, canonicalRotation_port,
    hpredecessor, houtputClean]

/-- On the concatenated boundary, the wrap-target swap of the two old
boundary predecessor cycles is exactly the new canonical boundary
predecessor. -/
theorem disjointUnion_rotation_boundary_of_nonempty
    (first second : ShapeCode)
    (hfirst : first.WellFormed)
    (hsecond : second.WellFormed)
    (hfirstBoundary : 0 < first.boundaryCount)
    (hsecondBoundary : 0 < second.boundaryCount)
    (position :
      Fin first.boundaryCount ⊕
        Fin second.boundaryCount) :
    (@finSumFinEquiv
      first.flag_count second.flag_count)
        (disjointUnionBoundarySwap
          first second
          hfirstBoundary hsecondBoundary
          (boundaryFlagSum first second
            ((Equiv.Perm.sumCongr
              (finRotate
                first.boundaryCount).symm
              (finRotate
                second.boundaryCount).symm)
              position))) =
      canonicalRotation
        (first.disjointUnion second)
        (SymPlGH.Diagram.ShapeCode.disjointUnion_wellFormed
          hfirst hsecond)
        ((@finSumFinEquiv
          first.flag_count second.flag_count)
          (boundaryFlagSum
            first second position)) := by
  let firstLast :=
    Permutation.lastOfPositive
      hfirstBoundary
  let secondLast :=
    Permutation.lastOfPositive
      hsecondBoundary
  let oldPredecessor :=
    Equiv.Perm.sumCongr
      (finRotate first.boundaryCount).symm
      (finRotate second.boundaryCount).symm
  have hswap
      (point :
        Fin first.boundaryCount ⊕
          Fin second.boundaryCount) :
      disjointUnionBoundarySwap
          first second
          hfirstBoundary hsecondBoundary
          (boundaryFlagSum first second point) =
        boundaryFlagSum first second
          (Equiv.swap
            (Sum.inl firstLast)
            (Sum.inr secondLast)
            point) := by
    exact
      (boundaryFlagSum_injective
        first second hfirst hsecond).swap_apply
          (Sum.inl firstLast)
          (Sum.inr secondLast)
          point
  calc
    (@finSumFinEquiv
      first.flag_count second.flag_count)
        (disjointUnionBoundarySwap
          first second
          hfirstBoundary hsecondBoundary
          (boundaryFlagSum first second
            (oldPredecessor position))) =
        (@finSumFinEquiv
          first.flag_count second.flag_count)
          (boundaryFlagSum first second
            (Equiv.swap
              (Sum.inl firstLast)
              (Sum.inr secondLast)
              (oldPredecessor position))) := by
      rw [hswap]
    _ =
        (first.disjointUnion second).boundaryFlag
          ((@finSumFinEquiv
            first.boundaryCount
            second.boundaryCount)
            (Equiv.swap
              (Sum.inl firstLast)
              (Sum.inr secondLast)
              (oldPredecessor position))) := by
      exact disjointUnion_boundaryFlagSum
        first second _
    _ =
        (first.disjointUnion second).boundaryFlag
          ((finRotate
            (first.boundaryCount +
              second.boundaryCount)).symm
            ((@finSumFinEquiv
              first.boundaryCount
              second.boundaryCount)
              position)) := by
      congr 1
      simpa only [
        firstLast,
        secondLast,
        oldPredecessor,
        Equiv.Perm.mul_apply
      ] using
        Permutation.finSumFinEquiv_swap_sumPredecessor
          first.boundaryCount
          second.boundaryCount
          hfirstBoundary hsecondBoundary
          position
    _ =
        canonicalRotation
          (first.disjointUnion second)
          (SymPlGH.Diagram.ShapeCode.disjointUnion_wellFormed
            hfirst hsecond)
          ((first.disjointUnion second).boundaryFlag
            ((@finSumFinEquiv
              first.boundaryCount
              second.boundaryCount)
              position)) := by
      rw [canonicalRotation_boundary]
    _ =
        canonicalRotation
          (first.disjointUnion second)
          (SymPlGH.Diagram.ShapeCode.disjointUnion_wellFormed
            hfirst hsecond)
          ((@finSumFinEquiv
            first.flag_count second.flag_count)
            (boundaryFlagSum
              first second position)) := by
      rw [disjointUnion_boundaryFlagSum]

/-- When both boundary blocks are nonempty, the full canonical rotation of
dependent-code disjoint union is the transported sum rotation followed by
one cross-boundary wrap-target swap. -/
theorem disjointUnion_rotation_intertwines_of_nonempty
    (first second : ShapeCode)
    (hfirst : first.WellFormed)
    (hsecond : second.WellFormed)
    (hfirstBoundary : 0 < first.boundaryCount)
    (hsecondBoundary : 0 < second.boundaryCount)
    (point :
      Fin first.flag_count ⊕
        Fin second.flag_count) :
    (@finSumFinEquiv
      first.flag_count second.flag_count)
        ((disjointUnionBoundarySwap
            first second
            hfirstBoundary hsecondBoundary *
          Equiv.Perm.sumCongr
            (canonicalRotation first hfirst)
            (canonicalRotation second hsecond))
          point) =
      canonicalRotation
        (first.disjointUnion second)
        (SymPlGH.Diagram.ShapeCode.disjointUnion_wellFormed
          hfirst hsecond)
        ((@finSumFinEquiv
          first.flag_count second.flag_count)
          point) := by
  cases point with
  | inl point =>
      cases hattach : first.attach point with
      | inl vertex =>
          obtain ⟨port, hport⟩ :=
            hfirst.portFlag_complete
              vertex point hattach
          rw [← hport]
          change
            (@finSumFinEquiv
              first.flag_count second.flag_count)
                (disjointUnionBoundarySwap
                  first second
                  hfirstBoundary hsecondBoundary
                  (Sum.inl
                    (canonicalRotation first hfirst
                      (first.portFlag vertex port)))) =
              canonicalRotation
                (first.disjointUnion second)
                (SymPlGH.Diagram.ShapeCode.disjointUnion_wellFormed
                  hfirst hsecond)
                ((@finSumFinEquiv
                  first.flag_count second.flag_count)
                  (Sum.inl
                    (first.portFlag vertex port)))
          unfold disjointUnionBoundarySwap
          rw [
            Equiv.swap_apply_of_ne_of_ne
              (by
                intro hequal
                have hflag :=
                  Sum.inl.inj hequal
                have hattachment :=
                  congrArg first.attach hflag
                rw [
                  canonicalRotation_port,
                  hfirst.attach_portFlag,
                  hfirst.attach_boundaryFlag
                ] at hattachment
                exact Sum.inl_ne_inr hattachment)
              (by simp)
          ]
          exact
            disjointUnion_rotation_port_left
              first second hfirst hsecond
              vertex port
      | inr boundary =>
          have hflag :=
            hfirst.boundaryFlag_complete
              boundary point hattach
          subst point
          simp only [
            Equiv.Perm.mul_apply,
            Equiv.Perm.sumCongr_apply
          ]
          change
            (@finSumFinEquiv
              first.flag_count second.flag_count)
                (disjointUnionBoundarySwap
                  first second
                  hfirstBoundary hsecondBoundary
                  (Sum.inl
                    (canonicalRotation first hfirst
                      (first.boundaryFlag boundary)))) =
              canonicalRotation
                (first.disjointUnion second)
                (SymPlGH.Diagram.ShapeCode.disjointUnion_wellFormed
                  hfirst hsecond)
                ((@finSumFinEquiv
                  first.flag_count second.flag_count)
                  (Sum.inl
                    (first.boundaryFlag boundary)))
          rw [canonicalRotation_boundary]
          change
            (@finSumFinEquiv
              first.flag_count second.flag_count)
                (disjointUnionBoundarySwap
                  first second
                  hfirstBoundary hsecondBoundary
                  (boundaryFlagSum first second
                    ((Equiv.Perm.sumCongr
                      (finRotate
                        first.boundaryCount).symm
                      (finRotate
                        second.boundaryCount).symm)
                      (Sum.inl boundary)))) =
              canonicalRotation
                (first.disjointUnion second)
                (SymPlGH.Diagram.ShapeCode.disjointUnion_wellFormed
                  hfirst hsecond)
                ((@finSumFinEquiv
                  first.flag_count second.flag_count)
                  (boundaryFlagSum
                    first second
                    (Sum.inl boundary)))
          exact
            disjointUnion_rotation_boundary_of_nonempty
              first second hfirst hsecond
              hfirstBoundary hsecondBoundary
              (Sum.inl boundary)
  | inr point =>
      cases hattach : second.attach point with
      | inl vertex =>
          obtain ⟨port, hport⟩ :=
            hsecond.portFlag_complete
              vertex point hattach
          rw [← hport]
          change
            (@finSumFinEquiv
              first.flag_count second.flag_count)
                (disjointUnionBoundarySwap
                  first second
                  hfirstBoundary hsecondBoundary
                  (Sum.inr
                    (canonicalRotation second hsecond
                      (second.portFlag vertex port)))) =
              canonicalRotation
                (first.disjointUnion second)
                (SymPlGH.Diagram.ShapeCode.disjointUnion_wellFormed
                  hfirst hsecond)
                ((@finSumFinEquiv
                  first.flag_count second.flag_count)
                  (Sum.inr
                    (second.portFlag vertex port)))
          unfold disjointUnionBoundarySwap
          rw [
            Equiv.swap_apply_of_ne_of_ne
              (by simp)
              (by
                intro hequal
                have hflag :=
                  Sum.inr.inj hequal
                have hattachment :=
                  congrArg second.attach hflag
                rw [
                  canonicalRotation_port,
                  hsecond.attach_portFlag,
                  hsecond.attach_boundaryFlag
                ] at hattachment
                exact Sum.inl_ne_inr hattachment)
          ]
          exact
            disjointUnion_rotation_port_right
              first second hfirst hsecond
              vertex port
      | inr boundary =>
          have hflag :=
            hsecond.boundaryFlag_complete
              boundary point hattach
          subst point
          simp only [
            Equiv.Perm.mul_apply,
            Equiv.Perm.sumCongr_apply
          ]
          change
            (@finSumFinEquiv
              first.flag_count second.flag_count)
                (disjointUnionBoundarySwap
                  first second
                  hfirstBoundary hsecondBoundary
                  (Sum.inr
                    (canonicalRotation second hsecond
                      (second.boundaryFlag boundary)))) =
              canonicalRotation
                (first.disjointUnion second)
                (SymPlGH.Diagram.ShapeCode.disjointUnion_wellFormed
                  hfirst hsecond)
                ((@finSumFinEquiv
                  first.flag_count second.flag_count)
                  (Sum.inr
                    (second.boundaryFlag boundary)))
          rw [canonicalRotation_boundary]
          change
            (@finSumFinEquiv
              first.flag_count second.flag_count)
                (disjointUnionBoundarySwap
                  first second
                  hfirstBoundary hsecondBoundary
                  (boundaryFlagSum first second
                    ((Equiv.Perm.sumCongr
                      (finRotate
                        first.boundaryCount).symm
                      (finRotate
                        second.boundaryCount).symm)
                      (Sum.inr boundary)))) =
              canonicalRotation
                (first.disjointUnion second)
                (SymPlGH.Diagram.ShapeCode.disjointUnion_wellFormed
                  hfirst hsecond)
                ((@finSumFinEquiv
                  first.flag_count second.flag_count)
                  (boundaryFlagSum
                    first second
                    (Sum.inr boundary)))
          exact
            disjointUnion_rotation_boundary_of_nonempty
              first second hfirst hsecond
              hfirstBoundary hsecondBoundary
              (Sum.inr boundary)

/-- If the following boundary block is empty, concatenation does not join
two boundary cycles: the summed old boundary predecessor is already the
new boundary predecessor. -/
theorem disjointUnion_rotation_boundary_of_right_zero
    (first second : ShapeCode)
    (hfirst : first.WellFormed)
    (hsecond : second.WellFormed)
    (hsecondBoundary : second.boundaryCount = 0)
    (position :
      Fin first.boundaryCount ⊕
        Fin second.boundaryCount) :
    (@finSumFinEquiv
      first.flag_count second.flag_count)
        (boundaryFlagSum first second
          ((Equiv.Perm.sumCongr
            (finRotate
              first.boundaryCount).symm
            (finRotate
              second.boundaryCount).symm)
            position)) =
      canonicalRotation
        (first.disjointUnion second)
        (SymPlGH.Diagram.ShapeCode.disjointUnion_wellFormed
          hfirst hsecond)
        ((@finSumFinEquiv
          first.flag_count second.flag_count)
          (boundaryFlagSum
            first second position)) := by
  calc
    (@finSumFinEquiv
      first.flag_count second.flag_count)
        (boundaryFlagSum first second
          ((Equiv.Perm.sumCongr
            (finRotate
              first.boundaryCount).symm
            (finRotate
              second.boundaryCount).symm)
            position)) =
        (first.disjointUnion second).boundaryFlag
          ((@finSumFinEquiv
            first.boundaryCount
            second.boundaryCount)
            ((Equiv.Perm.sumCongr
              (finRotate
                first.boundaryCount).symm
              (finRotate
                second.boundaryCount).symm)
              position)) := by
      exact disjointUnion_boundaryFlagSum
        first second _
    _ =
        (first.disjointUnion second).boundaryFlag
          ((finRotate
            (first.boundaryCount +
              second.boundaryCount)).symm
            ((@finSumFinEquiv
              first.boundaryCount
              second.boundaryCount)
              position)) := by
      congr 1
      cases position with
      | inl position =>
          apply Fin.ext
          change
            ((finRotate
              first.boundaryCount).symm position).val =
              ((finRotate
                (first.boundaryCount +
                  second.boundaryCount)).symm
                (Fin.castAdd
                  second.boundaryCount position)).val
          have hfirstPositive :
              0 < first.boundaryCount :=
            Nat.zero_lt_of_lt position.isLt
          let firstZero : Fin first.boundaryCount :=
            ⟨0, hfirstPositive⟩
          by_cases hzero : position = firstZero
          · subst position
            letI : NeZero first.boundaryCount :=
              ⟨Nat.ne_of_gt
                hfirstPositive⟩
            letI :
                NeZero
                  (first.boundaryCount +
                    second.boundaryCount) :=
              ⟨by
                omega⟩
            have hfirstZero :
                firstZero =
                  (0 : Fin first.boundaryCount) :=
              Fin.ext rfl
            have hsumZero :
                Fin.castAdd
                    second.boundaryCount
                    (0 : Fin first.boundaryCount) =
                  (0 :
                    Fin
                      (first.boundaryCount +
                        second.boundaryCount)) :=
              Fin.ext rfl
            rw [
              hfirstZero,
              hsumZero,
              finRotate_symm_apply,
              finRotate_symm_apply,
              zero_sub,
              zero_sub
            ]
            rw [
              Permutation.finNegOne_val,
              Permutation.finNegOne_val
            ]
            omega
          · letI : NeZero first.boundaryCount :=
              ⟨Nat.ne_of_gt
                hfirstPositive⟩
            letI :
                NeZero
                  (first.boundaryCount +
                    second.boundaryCount) :=
              ⟨by
                have := position.isLt
                omega⟩
            have hzero' :
                position ≠
                  (0 : Fin first.boundaryCount) := by
              simpa [firstZero] using hzero
            have hsumNonzero :
                Fin.castAdd
                    second.boundaryCount position ≠
                  (0 :
                    Fin
                      (first.boundaryCount +
                        second.boundaryCount)) := by
              intro hequal
              apply hzero'
              apply Fin.ext
              have hvalue :=
                congrArg Fin.val hequal
              simpa using hvalue
            rw [
              coe_finRotate_symm_of_ne_zero
                hzero',
              coe_finRotate_symm_of_ne_zero
                hsumNonzero
            ]
            simp only [Fin.val_castAdd]
      | inr position =>
          exact
            Fin.elim0
              (Fin.cast hsecondBoundary position)
    _ =
        canonicalRotation
          (first.disjointUnion second)
          (SymPlGH.Diagram.ShapeCode.disjointUnion_wellFormed
            hfirst hsecond)
          ((first.disjointUnion second).boundaryFlag
            ((@finSumFinEquiv
              first.boundaryCount
              second.boundaryCount)
              position)) := by
      rw [canonicalRotation_boundary]
    _ =
        canonicalRotation
          (first.disjointUnion second)
          (SymPlGH.Diagram.ShapeCode.disjointUnion_wellFormed
            hfirst hsecond)
          ((@finSumFinEquiv
            first.flag_count second.flag_count)
            (boundaryFlagSum
              first second position)) := by
      rw [disjointUnion_boundaryFlagSum]

/-- If the following shape has empty boundary, the complete canonical
rotation of dependent-code disjoint union is the transported plain sum of
the old canonical rotations. -/
theorem disjointUnion_rotation_intertwines_of_right_zero
    (first second : ShapeCode)
    (hfirst : first.WellFormed)
    (hsecond : second.WellFormed)
    (hsecondBoundary : second.boundaryCount = 0)
    (point :
      Fin first.flag_count ⊕
        Fin second.flag_count) :
    (@finSumFinEquiv
      first.flag_count second.flag_count)
        ((Equiv.Perm.sumCongr
          (canonicalRotation first hfirst)
          (canonicalRotation second hsecond))
          point) =
      canonicalRotation
        (first.disjointUnion second)
        (SymPlGH.Diagram.ShapeCode.disjointUnion_wellFormed
          hfirst hsecond)
        ((@finSumFinEquiv
          first.flag_count second.flag_count)
          point) := by
  cases point with
  | inl point =>
      cases hattach : first.attach point with
      | inl vertex =>
          obtain ⟨port, hport⟩ :=
            hfirst.portFlag_complete
              vertex point hattach
          rw [← hport]
          exact
            disjointUnion_rotation_port_left
              first second hfirst hsecond
              vertex port
      | inr boundary =>
          have hflag :=
            hfirst.boundaryFlag_complete
              boundary point hattach
          subst point
          simp only [Equiv.Perm.sumCongr_apply]
          change
            (@finSumFinEquiv
              first.flag_count second.flag_count)
                (Sum.inl
                  (canonicalRotation first hfirst
                    (first.boundaryFlag boundary))) =
              canonicalRotation
                (first.disjointUnion second)
                (SymPlGH.Diagram.ShapeCode.disjointUnion_wellFormed
                  hfirst hsecond)
                ((@finSumFinEquiv
                  first.flag_count second.flag_count)
                  (Sum.inl
                    (first.boundaryFlag boundary)))
          rw [canonicalRotation_boundary]
          change
            (@finSumFinEquiv
              first.flag_count second.flag_count)
                (boundaryFlagSum first second
                  ((Equiv.Perm.sumCongr
                    (finRotate
                      first.boundaryCount).symm
                    (finRotate
                      second.boundaryCount).symm)
                    (Sum.inl boundary))) =
              canonicalRotation
                (first.disjointUnion second)
                (SymPlGH.Diagram.ShapeCode.disjointUnion_wellFormed
                  hfirst hsecond)
                ((@finSumFinEquiv
                  first.flag_count second.flag_count)
                  (boundaryFlagSum
                    first second
                    (Sum.inl boundary)))
          exact
            disjointUnion_rotation_boundary_of_right_zero
              first second hfirst hsecond
              hsecondBoundary (Sum.inl boundary)
  | inr point =>
      cases hattach : second.attach point with
      | inl vertex =>
          obtain ⟨port, hport⟩ :=
            hsecond.portFlag_complete
              vertex point hattach
          rw [← hport]
          exact
            disjointUnion_rotation_port_right
              first second hfirst hsecond
              vertex port
      | inr boundary =>
          exact
            Fin.elim0
              (Fin.cast hsecondBoundary boundary)

end ShapeCode

end SymPlGH.Source
