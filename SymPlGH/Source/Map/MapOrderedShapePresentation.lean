module

public import SymPlGH.Source.CanonicalRotation

/-!
# Present a closed rotation map as an ordered shape

Vertex excision and oriented substitution are expressed for ordered
`ShapeCode` ports, while official planar colouring inputs use `MapCode`.
An explicit enumeration of each vertex rotation cycle gives a lossless
conversion. Keeping the enumeration as data makes the required port
order visible; constructing it uniformly from an arbitrary numeric
rotation table is a separate algorithmic task.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Diagram

/-- Executable cyclic predecessor of one finite port number. -/
def cyclicPredecessorIndex {count : ℕ}
    (port : Fin count) : Fin count :=
  ⟨if port.val = 0 then count - 1 else port.val - 1, by
    split_ifs with h <;> have hlt := port.isLt <;> omega⟩

/-- The arithmetic predecessor is exactly the inverse finite
rotation used by embedded shape codes. -/
theorem finRotate_symm_eq_cyclicPredecessorIndex
    {count : ℕ} (port : Fin count) :
    (finRotate count).symm port = cyclicPredecessorIndex port := by
  apply (finRotate_symm_eq_iff_isCyclicPredecessor
    port (cyclicPredecessorIndex port)).mpr
  unfold IsCyclicPredecessor cyclicPredecessorIndex
  by_cases hzero : port.val = 0
  · left
    constructor
    · exact hzero
    · simp only [hzero, ↓reduceIte]
      have hlt := port.isLt
      omega
  · right
    simp only [ite_eq_right hzero]
    omega

/-- An ordered enumeration of all darts by vertex and local port. The
rotation equation fixes the orientation convention used by
`EmbeddedShapeCode`. -/
structure MapOrderedShapePresentation (code : MapCode) where
  vertexCount : ℕ
  arity : Fin vertexCount → ℕ
  flagEquiv : (Σ vertex : Fin vertexCount, Fin (arity vertex)) ≃
    Fin code.dartCount
  rotation_port : ∀ vertex port,
    code.rotation (flagEquiv ⟨vertex, port⟩) =
      flagEquiv ⟨vertex, (finRotate (arity vertex)).symm port⟩

namespace MapOrderedShapePresentation

variable {code : MapCode}

/-- The closed ordered shape has no boundary flags. Its pairing and
dart numbering are copied literally from the source map. -/
def toShapeCode (presentation : MapOrderedShapePresentation code) :
    ShapeCode where
  flag_count := code.dartCount
  vertexCount := presentation.vertexCount
  boundaryCount := 0
  attach := fun dart =>
    Sum.inl (presentation.flagEquiv.symm dart).1
  pairing := code.pairing
  arity := presentation.arity
  portFlag := fun vertex port =>
    presentation.flagEquiv ⟨vertex, port⟩
  boundaryFlag := Fin.elim0
  circles := 0

/-- The enumerated ports partition exactly all darts, with the
unchanged fixed-point-free edge pairing. -/
theorem toShapeCode_wellFormed
    (presentation : MapOrderedShapePresentation code)
    (hwell : code.WellFormed) :
    presentation.toShapeCode.WellFormed := by
  refine {
    pairing_involutive := hwell.2.1
    pairing_fixedPointFree := hwell.2.2
    attach_portFlag := ?_
    portFlag_injective := ?_
    portFlag_complete := ?_
    attach_boundaryFlag := ?_
    boundaryFlag_complete := ?_ }
  · intro vertex port
    simp [toShapeCode]
  · intro vertex first second heq
    have hslot := presentation.flagEquiv.injective heq
    cases hslot
    rfl
  · intro vertex flag hattach
    let slot := presentation.flagEquiv.symm flag
    have hvertex : slot.1 = vertex := by
      simpa [toShapeCode, slot] using Sum.inl.inj hattach
    subst vertex
    exact ⟨slot.2, presentation.flagEquiv.apply_symm_apply flag⟩
  · intro boundary
    exact boundary.elim0
  · intro boundary
    exact boundary.elim0

/-- The embedded shape uses the original rotation table, so closing
its empty boundary recovers the original map by reflexivity. -/
def toEmbeddedShapeCode
    (presentation : MapOrderedShapePresentation code) :
    EmbeddedShapeCode where
  shape := presentation.toShapeCode
  rotation := code.rotation

/-- The embedded shape code of an ordered presentation is well formed. -/
theorem toEmbeddedShapeCode_wellFormed
    (presentation : MapOrderedShapePresentation code)
    (hwell : code.WellFormed) :
    presentation.toEmbeddedShapeCode.WellFormed := by
  refine {
    shape_wellFormed := presentation.toShapeCode_wellFormed hwell
    rotation_bijective := hwell.1
    rotation_portFlag := ?_
    rotation_boundaryFlag := ?_ }
  · change ∀ (vertex : Fin presentation.vertexCount)
      (first second : Fin (presentation.arity vertex)),
        code.rotation
          (presentation.flagEquiv ⟨vertex, first⟩) =
          presentation.flagEquiv ⟨vertex, second⟩ ↔
            IsCyclicPredecessor first second
    intro vertex first second
    rw [presentation.rotation_port]
    constructor
    · intro heq
      have hslot := presentation.flagEquiv.injective heq
      have hport :
          (finRotate (presentation.arity vertex)).symm first =
            second := by
        cases hslot
        rfl
      exact (finRotate_symm_eq_iff_isCyclicPredecessor
        first second).mp hport
    · intro hpred
      rw [(finRotate_symm_eq_iff_isCyclicPredecessor
        first second).mpr hpred]
  · intro first
    exact first.elim0

/-- The map code of the embedded shape code of a presentation is the original map code. -/
@[simp] theorem toEmbeddedShapeCode_toMapCode
    (presentation : MapOrderedShapePresentation code) :
    presentation.toEmbeddedShapeCode.toMapCode = code := by
  rfl

end MapOrderedShapePresentation

end SymPlGH.Source
