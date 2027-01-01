module

public import SymPlGH.Bridge.Palette.PaletteOperatorFamily

/-!
# The formal palette shape behind two interpretations

Two palettes with the same side lists of arities use exactly the same
finite labels and planar bipartite code certificates. The coefficients
may differ. This is the first concrete step toward comparing their
marked visible calculi: it transports actual labelled diagram syntax,
without identifying evaluated tensors or visible classes.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget

/-- The indexed left and right arities, with their palette order intact. -/
def SamePaletteArityProfile {K L : Type} {d : ℕ}
    (first : Palette K d) (second : Palette L d) : Prop :=
  ∀ side : Bool,
    (paletteSide first side).map Signature.arity =
      (paletteSide second side).map Signature.arity

/-- Having the same arity profile is symmetric. -/
theorem samePaletteArityProfile_symm {K L : Type} {d : ℕ}
    {first : Palette K d} {second : Palette L d}
    (h : SamePaletteArityProfile first second) :
    SamePaletteArityProfile second first := by
  intro side
  exact (h side).symm

/-- A label is valid exactly when the palette entry at it has the given arity. -/
theorem paletteLabelValid_iff_arityAt
    {K : Type} {d : ℕ} (palette : Palette K d)
    (arity : ℕ) (side : Bool) (index : ℕ) :
    PaletteLabelValid palette arity (side, index) ↔
      ((paletteSide palette side).map Signature.arity)[index]? =
        some arity := by
  constructor
  · rintro ⟨⟨i, hi⟩, hindex, harity⟩
    dsimp at hindex
    subst index
    rw [List.getElem?_map, List.getElem?_eq_getElem hi]
    exact congrArg some harity
  · intro h
    obtain ⟨hindex, harity⟩ := List.getElem?_eq_some_iff.mp h
    refine ⟨⟨index, by simpa using hindex⟩, rfl, ?_⟩
    simpa only [List.getElem_map, List.get_eq_getElem] using harity

/-- Palettes with the same arity profile have the same valid labels. -/
theorem paletteLabelValid_iff_of_sameArityProfile
    {K L : Type} {d : ℕ}
    (first : Palette K d) (second : Palette L d)
    (h : SamePaletteArityProfile first second)
    (arity : ℕ) (label : Bool × ℕ) :
    PaletteLabelValid first arity label ↔
      PaletteLabelValid second arity label := by
  rcases label with ⟨side, index⟩
  rw [paletteLabelValid_iff_arityAt,
    paletteLabelValid_iff_arityAt, h side]

/-- Palettes with the same arity profile support the same codes. -/
theorem paletteSupported_iff_of_sameArityProfile
    {K L : Type} {d : ℕ}
    (first : Palette K d) (second : Palette L d)
    (h : SamePaletteArityProfile first second)
    (code : LabelledCode (fun _ => Bool × ℕ)) :
    PaletteSupported first code ↔ PaletteSupported second code := by
  constructor
  · intro supported vertex
    exact (paletteLabelValid_iff_of_sameArityProfile
      first second h _ _).mp (supported vertex)
  · intro supported vertex
    exact (paletteLabelValid_iff_of_sameArityProfile
      first second h _ _).mpr (supported vertex)

/-- A closed input row is valid exactly when its numeric label selects
its stated arity in the ordered palette list. -/
theorem rowValid_iff_arityAt {K : Type} {d e : ℕ}
    (side : List (Statement.Signature K d)) (row : Row e) :
    row.Valid side ↔
      (side.map Signature.arity)[row.label]? = some row.ports.length := by
  constructor
  · rintro ⟨hlabel, harity⟩
    apply List.getElem?_eq_some_iff.mpr
    refine ⟨by simpa using hlabel, ?_⟩
    simpa only [List.getElem_map, List.get_eq_getElem] using harity.symm
  · intro h
    obtain ⟨hlabel, harity⟩ := List.getElem?_eq_some_iff.mp h
    refine ⟨by simpa using hlabel, ?_⟩
    simpa only [List.getElem_map, List.get_eq_getElem] using harity.symm

/-- The same encoded closed graphs are valid for both interpretations
of one indexed arity profile. The planar rotation test is unchanged. -/
theorem rawCodeWellFormed_iff_of_sameArityProfile
    {K L : Type} {d : ℕ}
    (first : Palette K d) (second : Palette L d)
    (h : SamePaletteArityProfile first second)
    (code : RawCode) :
    code.WellFormed first ↔ code.WellFormed second := by
  have hleft (row : Row code.edgeCount) :
      row.Valid first.left ↔ row.Valid second.left := by
    rw [rowValid_iff_arityAt, rowValid_iff_arityAt]
    have heq : (first.left.map Signature.arity)[row.label]? =
        (second.left.map Signature.arity)[row.label]? := by
      simpa [paletteSide] using
        congrArg (fun xs : List ℕ => xs[row.label]?) (h false)
    rw [heq]
  have hright (row : Row code.edgeCount) :
      row.Valid first.right ↔ row.Valid second.right := by
    rw [rowValid_iff_arityAt, rowValid_iff_arityAt]
    have heq : (first.right.map Signature.arity)[row.label]? =
        (second.right.map Signature.arity)[row.label]? := by
      simpa [paletteSide] using
        congrArg (fun xs : List ℕ => xs[row.label]?) (h true)
    rw [heq]
  constructor
  · intro hc
    exact ⟨fun row hr => (hleft row).mp (hc.1 row hr),
      fun row hr => (hright row).mp (hc.2.1 row hr),
      hc.2.2.1, hc.2.2.2⟩
  · intro hc
    exact ⟨fun row hr => (hleft row).mpr (hc.1 row hr),
      fun row hr => (hright row).mpr (hc.2.1 row hr),
      hc.2.2.1, hc.2.2.2⟩

/-- The official total input subtype has exactly the same raw code and
serialization under another presentation with the same arity profile. -/
def planeInputEquivOfSameArityProfile {d : ℕ}
    (first second : Presentation d)
    (h : SamePaletteArityProfile first.palette second.palette) :
    PlaneInput first ≃ PlaneInput second where
  toFun input := ⟨input.val,
    ⟨(rawCodeWellFormed_iff_of_sameArityProfile
      first.palette second.palette h input.val).mp input.property.1,
      input.property.2⟩⟩
  invFun input := ⟨input.val,
    ⟨(rawCodeWellFormed_iff_of_sameArityProfile
      first.palette second.palette h input.val).mpr input.property.1,
      input.property.2⟩⟩
  left_inv input := by
    apply Subtype.ext
    rfl
  right_inv input := by
    apply Subtype.ext
    rfl

/-- Reinterpreting a plane input along the same arity profile keeps its encoding. -/
@[simp] theorem encodePlaneInput_reinterpret {d : ℕ}
    (first second : Presentation d)
    (h : SamePaletteArityProfile first.palette second.palette)
    (input : PlaneInput first) :
    encodePlaneInput second
        (planeInputEquivOfSameArityProfile first second h input) =
      encodePlaneInput first input := rfl

variable {K L : Type} [Field K] [Field L] {d n : ℕ}
variable {first : Palette K d} {second : Palette L d}
variable {gadget : OrderedGadget K d n}

/-- Decode the same labelled shape under another palette with matching
indexed arities. The source certificate supplies the vertex labels; no
coefficient equation is assumed. -/
def PaletteFlagGadget.reinterpretedGadget
    (cert : PaletteFlagGadget first gadget)
    (second : Palette L d) : OrderedGadget L d n where
  shape := gadget.shape
  boundaryCount_eq := gadget.boundaryCount_eq
  wellFormed := gadget.wellFormed
  signature := fun vertex =>
    closedPaletteSignature second (gadget.shape.arity vertex)
      (cert.labels vertex)

/-- The bipartite flag certificate survives reinterpretation because
the arities, shape, labelled vertices and boundary colours are fixed. -/
def PaletteFlagGadget.reinterpret
    (cert : PaletteFlagGadget first gadget)
    (second : Palette L d)
    (hprofile : SamePaletteArityProfile first second) :
    PaletteFlagGadget second (cert.reinterpretedGadget second) where
  labels := cert.labels
  supported :=
    (paletteSupported_iff_of_sameArityProfile first second hprofile
      cert.labelledCode).mp cert.supported
  decoded := by
    intro vertex
    rfl
  flagColour := cert.flagColour
  boundaryColour := cert.boundaryColour
  alternating := cert.alternating
  vertexColour := cert.vertexColour
  boundaryColour_eq := cert.boundaryColour_eq

/-- Reinterpreting a gadget keeps its labelled code. -/
@[simp] theorem PaletteFlagGadget.reinterpret_labelledCode
    (cert : PaletteFlagGadget first gadget)
    (second : Palette L d)
    (hprofile : SamePaletteArityProfile first second) :
    (cert.reinterpret second hprofile).labelledCode = cert.labelledCode := rfl

/-- Reinterpreting a flag gadget in a palette with the same profile keeps its typed colours. -/
@[simp] theorem PaletteFlagGadget.reinterpret_typedColour
    (cert : PaletteFlagGadget first gadget)
    (second : Palette L d)
    (hprofile : SamePaletteArityProfile first second) :
    (cert.reinterpret second hprofile).typedColour = cert.typedColour := rfl

/-- Decoding the same labelled diagram twice returns its original
coefficient gadget, including its original port order. -/
theorem PaletteFlagGadget.reinterpret_roundtrip_gadget
    (cert : PaletteFlagGadget first gadget)
    (second : Palette L d)
    (hprofile : SamePaletteArityProfile first second) :
    (cert.reinterpret second hprofile).reinterpretedGadget first = gadget := by
  cases gadget with
  | mk shape hcount hwell signature =>
    unfold PaletteFlagGadget.reinterpret
      PaletteFlagGadget.reinterpretedGadget
    congr 1
    funext vertex
    exact (cert.decoded vertex).symm

/-- Reinterpreting a componentwise outer-plane gadget in a second palette keeps it componentwise
    outer-plane. -/
theorem PaletteFlagGadget.reinterpretedGadget_isComponentwiseOuterPlane
    (cert : PaletteFlagGadget first gadget)
    (second : Palette L d)
    (hplanar : gadget.IsComponentwiseOuterPlane) :
    (cert.reinterpretedGadget second).IsComponentwiseOuterPlane :=
  hplanar

end SymPlGH.Bridge
