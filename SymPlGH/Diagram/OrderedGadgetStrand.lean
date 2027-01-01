module

public import SymPlGH.Diagram.OrderedGadgetPairGlue

/-!
# The two-port identity strand

This is the numeric-code presentation of one edge with two ordered
external ports and no internal vertex. It is the elementary wire used by
later cup, cap and bending operations.
-/

@[expose] public section

namespace SymPlGH.Diagram

namespace ShapeCode

/-- One edge whose two flags occupy the two external ports. -/
def strand : ShapeCode where
  flag_count := 2
  vertexCount := 0
  boundaryCount := 2
  attach := Sum.inr
  pairing := Fin.rev
  arity := Fin.elim0
  portFlag := fun vertex => Fin.elim0 vertex
  boundaryFlag := id
  circles := 0

/-- The two-port wire satisfies every numeric shape invariant. -/
theorem strand_wellFormed : strand.WellFormed := by decide

end ShapeCode

namespace OrderedGadget

universe u

/-- The typed two-port identity strand. -/
def strand (R : Type u) (domainCardinality : ℕ) :
    OrderedGadget R domainCardinality 2 where
  shape := ShapeCode.strand
  boundaryCount_eq := rfl
  wellFormed := ShapeCode.strand_wellFormed
  signature := fun vertex => Fin.elim0 vertex

/-- The strand gadget has four items. -/
@[simp]
theorem strand_itemCount (R : Type u) (domainCardinality : ℕ) :
    (strand R domainCardinality).itemCount = 4 := by
  rfl

/-- The one-edge strand has genus zero in the canonical boundary-closed map. -/
theorem strand_isComponentwiseOuterPlane
    (R : Type u) (domainCardinality : ℕ) :
    (strand R domainCardinality).IsComponentwiseOuterPlane := by
  let explicitMap : Source.MapCode :=
    { dartCount := 2
      rotation := (finRotate 2).symm
      pairing := Fin.rev }
  have hrotation :
      Source.canonicalRotation ShapeCode.strand
        ShapeCode.strand_wellFormed = (finRotate 2).symm := by
    apply Equiv.ext
    intro flag
    have h := Source.canonicalRotation_boundary ShapeCode.strand
      ShapeCode.strand_wellFormed flag
    change Source.canonicalRotation ShapeCode.strand
      ShapeCode.strand_wellFormed flag = (finRotate 2).symm flag at h
    exact h
  have hmap :
      Source.canonicalMap ShapeCode.strand
        ShapeCode.strand_wellFormed = explicitMap := by
    unfold Source.canonicalMap Source.canonicalEmbeddedShapeCode
      Source.EmbeddedShapeCode.toMapCode explicitMap
    rw [hrotation]
    rfl
  change (Source.canonicalMap ShapeCode.strand
    ShapeCode.strand_wellFormed).HasTotalGenus 0
  rw [hmap]
  decide

/-- The wire tensor is the Kronecker equality constraint on its two
external values. -/
theorem evaluate_strand
    {R : Type u} [CommSemiring R]
    (domainCardinality : ℕ)
    (assignment : Fin 2 → Domain domainCardinality) :
    (strand R domainCardinality).evaluate assignment =
      if assignment 0 = assignment 1 then 1 else 0 := by
  classical
  have hboundary :
      assignment ∘ (strand R domainCardinality).boundaryEquiv =
        assignment := by
    funext boundary
    apply congrArg assignment
    apply Fin.ext
    exact (strand R domainCardinality).boundaryEquiv_val boundary
  let wire :=
    (strand R domainCardinality).shape.denote
      (strand R domainCardinality).wellFormed
      (strand R domainCardinality).signature
  have hcompatible
      (flags : Fin 2 → Domain domainCardinality) :
      wire.Compatible flags assignment ↔
        flags = assignment ∧ assignment 0 = assignment 1 := by
    constructor
    · rintro ⟨hpair, houter⟩
      have hflags : flags = assignment := by
        funext boundary
        simpa [wire, strand, ShapeCode.strand] using
          houter boundary
      subst flags
      have hfirst : assignment 1 = assignment 0 := by
        simpa [wire, strand, ShapeCode.strand] using
          hpair (0 : Fin 2)
      exact ⟨rfl, hfirst.symm⟩
    · rintro ⟨hflags, hsame⟩
      subst flags
      constructor
      · change ∀ flag : Fin 2,
          assignment (Fin.rev flag) = assignment flag
        intro flag
        have hcases : flag = 0 ∨ flag = 1 := by
          have hbound := flag.isLt
          have hvalue : flag.val = 0 ∨ flag.val = 1 := by omega
          rcases hvalue with hzero | hone
          · exact Or.inl (Fin.ext hzero)
          · exact Or.inr (Fin.ext hone)
        rcases hcases with rfl | rfl <;>
          simp [hsame]
      · intro boundary
        rfl
  have hweight
      (flags : Fin 2 → Domain domainCardinality) :
      wire.assignmentWeight flags = (1 : R) := by
    change (∏ vertex : Fin 0,
      wire.signature vertex (wire.vertexAssignment flags vertex)) = 1
    simp
  unfold evaluate
  rw [hboundary]
  change wire.evaluate assignment = _
  unfold HalfEdge.evaluate
  have hcircle : wire.circles = 0 := rfl
  simp only [hcircle, pow_zero, one_mul]
  change
    (∑ flags : Fin 2 → Domain domainCardinality,
      if wire.Compatible flags assignment then
        wire.assignmentWeight flags else 0) = _
  calc
    _ = ∑ flags : Fin 2 → Domain domainCardinality,
          if flags = assignment ∧ assignment 0 = assignment 1 then
            (1 : R) else 0 := by
      apply Finset.sum_congr rfl
      intro flags _hflags
      rw [hcompatible flags, hweight flags]
      split_ifs <;> rfl
    _ = if assignment 0 = assignment 1 then 1 else 0 := by
      by_cases hsame : assignment 0 = assignment 1
      · simp [hsame]
      · simp [hsame]

end OrderedGadget

end SymPlGH.Diagram
