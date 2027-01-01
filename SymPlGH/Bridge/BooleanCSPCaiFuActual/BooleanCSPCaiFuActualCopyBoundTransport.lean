module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuBoundedCopyLabelTransport
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuForwardCopyAtBound

/-!
# Widening the palette of an actual direct-copy boundary

A fixed physical gadget can be interpreted in a larger bounded-copy
palette without changing its ordered shape or boundary value.  This
allows a source-dependent planar host to use a bound covering both its
own degrees and the fixed gadget's copy rows.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

variable {F : Type} [Field F]

/-- The numeric label of a valid bounded direct-copy row is its arity. -/
theorem caiFuBoundedCopy_valid_left_label_eq_arity
    (right : List (Statement.Signature F 2))
    (bound arity index : ℕ)
    (hvalid : PaletteLabelValid
      (caiFuBoundedCopyPalette right bound) arity (false, index)) :
    index = arity := by
  obtain ⟨i, hi, hari⟩ := hvalid
  have higet :
      ((paletteSide (caiFuBoundedCopyPalette right bound) false).get i).arity =
        i.val := by
    change ((caiFuBoundedCopyPalette right bound).left.get i).arity = i.val
    rcases i with ⟨value, hvalue⟩
    simp [paletteSide, caiFuBoundedCopyPalette,
      List.get_eq_getElem, List.getElem_map, List.getElem_range,
      caiFuCopySignature]
  change
    ((paletteSide (caiFuBoundedCopyPalette right bound) false).get i).arity =
      arity at hari
  omega

/-- A valid left label in a bounded direct-copy palette has arity below
the palette's copy bound. -/
theorem caiFuBoundedCopy_valid_left_arity_lt
    (right : List (Statement.Signature F 2))
    (bound arity index : ℕ)
    (hvalid : PaletteLabelValid
      (caiFuBoundedCopyPalette right bound) arity (false, index)) :
    arity < bound + 2 := by
  have heq := caiFuBoundedCopy_valid_left_label_eq_arity
    right bound arity index hvalid
  obtain ⟨i, hi, _⟩ := hvalid
  have hibound : i.val < bound + 2 := by
    simpa [paletteSide, caiFuBoundedCopyPalette] using i.isLt
  omega

/-- Widen a fixed actual boundary into any larger direct-copy palette.
The physical gadget, planar embedding, boundary order, and colours are
retained by the underlying label transport. -/
def PaletteFormalBoundary.widenCaiFuCopyBound
    {right : List (Statement.Signature F 2)}
    {n : ℕ} {colour : Fin n → Bool}
    {small large : ℕ}
    (diagram : PaletteFormalBoundary
      (caiFuBoundedCopyPalette right small) colour)
    (hle : small ≤ large) :
    PaletteFormalBoundary (caiFuBoundedCopyPalette right large) colour :=
  diagram.toCaiFuBoundedCopy
    (caiFuBoundedCopyPalette_copyOnlyLeft right small)
    large (by
      intro vertex hleft
      have hvalid := diagram.cert.supported vertex
      change PaletteLabelValid (caiFuBoundedCopyPalette right small)
        (diagram.gadget.shape.arity vertex)
        (diagram.cert.labels vertex) at hvalid
      rw [show diagram.cert.labels vertex =
          (false, (diagram.cert.labels vertex).2) from
        Prod.ext hleft rfl] at hvalid
      have hsmall := caiFuBoundedCopy_valid_left_arity_lt
        right small (diagram.gadget.shape.arity vertex)
        (diagram.cert.labels vertex).2 hvalid
      omega)

/-- Exact boundary table preservation under copy-bound widening. -/
theorem PaletteFormalBoundary.widenCaiFuCopyBound_sourceValue
    {right : List (Statement.Signature F 2)}
    {n : ℕ} {colour : Fin n → Bool}
    {small large : ℕ}
    (diagram : PaletteFormalBoundary
      (caiFuBoundedCopyPalette right small) colour)
    (hle : small ≤ large) :
    (diagram.widenCaiFuCopyBound hle).sourceValue =
      diagram.sourceValue := rfl

/-- Widening preserves each actual gadget's numeric vertex label. -/
theorem PaletteFormalBoundary.widenCaiFuCopyBound_label
    {right : List (Statement.Signature F 2)}
    {n : ℕ} {colour : Fin n → Bool}
    {small large : ℕ}
    (diagram : PaletteFormalBoundary
      (caiFuBoundedCopyPalette right small) colour)
    (hle : small ≤ large)
    (vertex : Fin diagram.gadget.shape.vertexCount) :
    (diagram.widenCaiFuCopyBound hle).cert.labels vertex =
      diagram.cert.labels vertex := by
  change diagram.caiFuCopyLabel vertex = diagram.cert.labels vertex
  by_cases hside : (diagram.cert.labels vertex).1 = true
  · simp only [PaletteFormalBoundary.caiFuCopyLabel, hside, ite_true]
    exact Prod.ext hside.symm rfl
  · have hfalse : (diagram.cert.labels vertex).1 = false := by
      cases h : (diagram.cert.labels vertex).1 <;> simp_all
    have hvalid := diagram.cert.supported vertex
    change PaletteLabelValid (caiFuBoundedCopyPalette right small)
      (diagram.gadget.shape.arity vertex)
      (diagram.cert.labels vertex) at hvalid
    rw [show diagram.cert.labels vertex =
        (false, (diagram.cert.labels vertex).2) from
      Prod.ext hfalse rfl] at hvalid
    have heq := caiFuBoundedCopy_valid_left_label_eq_arity
      right small (diagram.gadget.shape.arity vertex)
      (diagram.cert.labels vertex).2 hvalid
    simp [PaletteFormalBoundary.caiFuCopyLabel, hfalse,
      Prod.ext_iff, heq]

/-- One temporary copy bound covering both the planar incidence source
and a fixed actual gadget. -/
def caiFuForwardCopySharedBound
    (P : Presentation 2)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (languageOfList P.palette.right))
    (gadgetBound : ℕ) : ℕ :=
  max ((caiFuForwardIncidenceSource P input).val.edgeCount + 2)
    gadgetBound

/-- The number of edges of the forward incidence source is at most the shared copy bound. -/
theorem caiFuForwardCopySharedBound_source_le
    (P : Presentation 2)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (languageOfList P.palette.right))
    (gadgetBound : ℕ) :
    (caiFuForwardIncidenceSource P input).val.edgeCount ≤
      caiFuForwardCopySharedBound P input gadgetBound := by
  unfold caiFuForwardCopySharedBound
  omega

/-- The shared copy bound of the forward reduction dominates the given gadget bound. -/
theorem caiFuForwardCopySharedBound_gadget_le
    (P : Presentation 2)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (languageOfList P.palette.right))
    (gadgetBound : ℕ) :
    gadgetBound ≤ caiFuForwardCopySharedBound P input gadgetBound := by
  exact le_max_right _ _

/-- The source-paid planar host at the common bound. Its raw code is
the same one used by the earlier ternary-capable host. -/
def caiFuForwardCopyPlaneInputWithGadgetBound
    (P : Presentation 2)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (languageOfList P.palette.right))
    (gadgetBound : ℕ) :
    PlaneInput
      (caiFuBoundedCopyPresentation P
        (caiFuForwardCopySharedBound P input gadgetBound)) :=
  caiFuForwardCopyPlaneInputAtBound P input
    (caiFuForwardCopySharedBound P input gadgetBound)
    (caiFuForwardCopySharedBound_source_le P input gadgetBound)

end SymPlGH.Bridge
