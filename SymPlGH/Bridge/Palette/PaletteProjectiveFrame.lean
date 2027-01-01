module

public import SymPlGH.Bridge.Palette.PaletteOperatorFamily
public import SymPlGH.Core.ProjectiveFrame
public import SymPlGH.Diagram.OrderedGadgetProjectiveFrame

/-!
# Actual projective frames of a fixed planar palette

The boundary type records the number of input and output ports separately.
Only matrices of admitted, componentwise outer-plane fixed-palette gadgets
belong to the actual frame. Its projectivization uses the zero submodule as
the zero marker. The linear operator span and visible quotient remain
separate objects.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget

variable {F : Type} [Field F] {d : ℕ}

/-- Actual tensors supplied by planar gadgets with one specified ordered
word of bipartite boundary colours. -/
def actualBoundaryValues
    (palette : Palette F d) (ports : ℕ)
    (colour : Fin ports → Bool) :
    Set ((Fin ports → Domain d) → F) :=
  Set.range (fun gadget :
    {gadget : OrderedGadget F d ports //
      gadget.IsComponentwiseOuterPlane ∧
      ∃ cert : PaletteFlagGadget palette gadget,
        cert.typedColour = colour} =>
    gadget.val.evaluate)

/-- A tensor is an actual boundary value of a palette with a given colour word exactly when it is
    the evaluation of a componentwise outer-plane ordered gadget carrying a palette flag
    certificate with that typed colour word. -/
theorem mem_actualBoundaryValues_iff
    (palette : Palette F d) (ports : ℕ)
    (colour : Fin ports → Bool)
    (value : (Fin ports → Domain d) → F) :
    value ∈ actualBoundaryValues palette ports colour ↔
      ∃ gadget : OrderedGadget F d ports,
        gadget.IsComponentwiseOuterPlane ∧
        (∃ cert : PaletteFlagGadget palette gadget,
          cert.typedColour = colour) ∧
        gadget.evaluate = value := by
  constructor
  · rintro ⟨⟨gadget, hplanar, hcert⟩, rfl⟩
    exact ⟨gadget, hplanar, hcert, rfl⟩
  · rintro ⟨gadget, hplanar, hcert, rfl⟩
    exact ⟨⟨gadget, hplanar, hcert⟩, rfl⟩

/-- Projective rays of the actual tensors at one arbitrary ordered
bipartite boundary word. The bottom submodule marks the zero tensor. -/
def actualBoundaryProjectiveFrame
    (palette : Palette F d) (ports : ℕ)
    (colour : Fin ports → Bool) :
    Set (Submodule F ((Fin ports → Domain d) → F)) :=
  projectiveRay F '' actualBoundaryValues palette ports colour

/-- Finite planar type is finiteness of actual rays at every ordered
bipartite boundary word, including mixed words and the empty boundary. -/
def FinitePlanarType (palette : Palette F d) : Prop :=
  ∀ (ports : ℕ) (colour : Fin ports → Bool),
    (actualBoundaryProjectiveFrame palette ports colour).Finite

/-- A palette of finite planar type has a finite projective frame of actual values at every
    boundary type. -/
theorem FinitePlanarType.at_boundary
    {palette : Palette F d}
    (hfinite : FinitePlanarType palette)
    (ports : ℕ) (colour : Fin ports → Bool) :
    (actualBoundaryProjectiveFrame palette ports colour).Finite :=
  hfinite ports colour

/-- The colour word after one cyclic boundary rotation. -/
def rotateBoundaryColour
    {ports : ℕ} (colour : Fin ports → Bool) :
    Fin ports → Bool :=
  colour ∘ (finRotate ports).symm

/-- Cyclically reindex a boundary tensor. This is a linear map, so it
preserves rays and their zero marker. -/
def rotateBoundaryTensorLinear (ports : ℕ) :
    ((Fin ports → Domain d) → F) →ₗ[F]
      ((Fin ports → Domain d) → F) where
  toFun tensor assignment :=
    tensor (assignment ∘ finRotate ports)
  map_add' := by
    intro first second
    funext assignment
    rfl
  map_smul' := by
    intro scalar tensor
    funext assignment
    rfl

/-- One cyclic rotation of an actual typed-boundary value is again an
actual value at the correspondingly rotated boundary word. -/
theorem actualBoundaryValues_rotate_mem
    (palette : Palette F d) (ports : ℕ)
    (colour : Fin ports → Bool)
    {value : (Fin ports → Domain d) → F}
    (hvalue : value ∈
      actualBoundaryValues palette ports colour) :
    rotateBoundaryTensorLinear (F := F) (d := d) ports value ∈
      actualBoundaryValues palette ports
        (rotateBoundaryColour colour) := by
  obtain ⟨gadget, hplanar, ⟨cert, hcolour⟩, rfl⟩ :=
    (mem_actualBoundaryValues_iff
      palette ports colour value).1 hvalue
  apply (mem_actualBoundaryValues_iff
    palette ports (rotateBoundaryColour colour)
    (rotateBoundaryTensorLinear (F := F) (d := d)
      ports gadget.evaluate)).2
  refine ⟨gadget.rotateExternal,
    gadget.rotateExternal_isComponentwiseOuterPlane hplanar,
    ⟨cert.relabel (finRotate ports), ?_⟩, ?_⟩
  · change (cert.relabel (finRotate ports)).typedColour =
      rotateBoundaryColour colour
    calc
      (cert.relabel (finRotate ports)).typedColour =
          cert.typedColour ∘ (finRotate ports).symm :=
        cert.typedColour_relabel (finRotate ports)
      _ = rotateBoundaryColour colour := by
        rw [hcolour]
        rfl
  · funext assignment
    exact gadget.evaluate_rotateExternal assignment

/-- Iterated physical boundary rotation keeps the tensor actual at its
iterated boundary word. -/
theorem actualBoundaryValues_rotate_iterate_mem
    (palette : Palette F d) (ports : ℕ)
    (colour : Fin ports → Bool)
    {value : (Fin ports → Domain d) → F}
    (hvalue : value ∈ actualBoundaryValues palette ports colour)
    (iterations : ℕ) :
    ((fun tensor =>
        rotateBoundaryTensorLinear (F := F) (d := d) ports tensor)^[iterations])
      value ∈
        actualBoundaryValues palette ports
          ((rotateBoundaryColour^[iterations])
            colour) := by
  induction iterations with
  | zero => simpa using hvalue
  | succ n ih =>
      simpa only [Function.iterate_succ_apply'] using
        actualBoundaryValues_rotate_mem palette ports
          ((rotateBoundaryColour^[n]) colour) ih

/-- Actual rectangular matrices supplied by legal fixed-palette gadgets
with the specified ordered bipartite boundary sides. -/
def actualRectangularValues
    (palette : Palette F d) (input output : ℕ) :
    Set (Matrix (Fin output → Domain d)
      (Fin input → Domain d) F) :=
  Set.range (fun gadget :
    {gadget : OrderedGadget F d (input + output) //
      gadget ∈ (paletteRectangularGadgetClass palette).allowed
        input output} =>
    gadget.val.rectangularOperatorMatrix)

/-- A matrix is an actual rectangular value of a palette exactly when it is the rectangular
    operator matrix of an ordered gadget in the palette's rectangular gadget class. -/
theorem mem_actualRectangularValues_iff
    (palette : Palette F d) (input output : ℕ)
    (value : Matrix (Fin output → Domain d)
      (Fin input → Domain d) F) :
    value ∈ actualRectangularValues palette input output ↔
      ∃ gadget : OrderedGadget F d (input + output),
        gadget ∈
          (paletteRectangularGadgetClass palette).allowed
            input output ∧
        gadget.rectangularOperatorMatrix = value := by
  constructor
  · rintro ⟨⟨gadget, hallowed⟩, rfl⟩
    exact ⟨gadget, hallowed, rfl⟩
  · rintro ⟨gadget, hallowed, rfl⟩
    exact ⟨⟨gadget, hallowed⟩, rfl⟩

/-- Rebracket an ordered boundary tensor as a rectangular operator matrix.
The upper output block is reversed, matching the gadget matrix reading. -/
def rectangularizeLinear (input output : ℕ) :
    ((Fin (input + output) → Domain d) → F) →ₗ[F]
      Matrix (Fin output → Domain d)
        (Fin input → Domain d) F where
  toFun tensor row column :=
    tensor (rectangularOperatorAssignment
      input output row column)
  map_add' := by
    intro first second
    ext row column
    rfl
  map_smul' := by
    intro scalar tensor
    ext row column
    rfl

/-- The actual rectangular values lie in the rectangularized actual values. -/
theorem actualRectangularValues_subset_rectangularize
    (palette : Palette F d) (input output : ℕ) :
    actualRectangularValues palette input output ⊆
      rectangularizeLinear (F := F) (d := d) input output ''
        actualBoundaryValues palette (input + output)
          (PaletteFlagGadget.standardColour input output) := by
  intro value hvalue
  obtain ⟨gadget, hallowed, rfl⟩ :=
    (mem_actualRectangularValues_iff
      palette input output value).1 hvalue
  obtain ⟨hplanar, cert, hstandard⟩ := hallowed
  refine ⟨gadget.evaluate, ?_, ?_⟩
  · apply (mem_actualBoundaryValues_iff
      palette (input + output)
      (PaletteFlagGadget.standardColour input output)
      gadget.evaluate).2
    exact ⟨gadget, hplanar, ⟨cert, hstandard⟩, rfl⟩
  · rfl

/-- Legal actual square gadget values form a multiplicative submonoid.
The multiplication order is the rectangular gluing order: to realize
`X * Y`, glue a gadget for `Y` below a gadget for `X`. -/
def actualSquareSubmonoid
    (palette : Palette F d) (width : ℕ) :
    Submonoid
      (Matrix (Fin width → Domain d)
        (Fin width → Domain d) F) where
  carrier := actualRectangularValues palette width width
  one_mem' := by
    apply (mem_actualRectangularValues_iff palette width width _).2
    refine ⟨OrderedGadget.identity F d width,
      (paletteRectangularGadgetClass palette).identity_mem width, ?_⟩
    rw [rectangularOperatorMatrix_square,
      operatorMatrix_identity]
  mul_mem' := by
    intro X Y hX hY
    obtain ⟨first, hfirst, rfl⟩ :=
      (mem_actualRectangularValues_iff palette width width X).1 hX
    obtain ⟨second, hsecond, rfl⟩ :=
      (mem_actualRectangularValues_iff palette width width Y).1 hY
    apply (mem_actualRectangularValues_iff palette width width _).2
    refine ⟨second.rectangularVerticalCompose first,
      (paletteRectangularGadgetClass palette).compose_mem
        hsecond hfirst, ?_⟩
    exact rectangularOperatorMatrix_rectangularVerticalCompose
      second first

/-! Frame names for the typed tensors. -/

end SymPlGH.Bridge
