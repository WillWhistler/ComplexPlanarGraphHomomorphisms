module

public import SymPlGH.Bridge.Palette.PaletteFormalBoundaryLabelTransport
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuBoundedCopyReverseIncidence
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuTernaryActualSubstitution
/-!
# Relabel a finite copy-only palette into a bounded direct-copy palette

A fixed planar gadget may use only finitely many left copy rows, while
the planar CSP incidence host has a copy row at every input degree.
The physical gadget can be kept exactly if its left labels are
replaced by their arities and its right labels retain their indices.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

variable {F : Type} [Field F]

/-- Every left row in this palette is literally the direct Boolean
copy signature at its declared arity. -/
def CaiFuCopyOnlyLeft (palette : Palette F 2) : Prop :=
  ∀ label : Fin palette.left.length,
    palette.left.get label =
      caiFuCopySignature (palette.left.get label).arity

/-- Every bounded direct-copy palette satisfies the literal copy-row
condition, including its nullary row. -/
theorem caiFuBoundedCopyPalette_copyOnlyLeft
    (right : List (Statement.Signature F 2)) (maxArity : ℕ) :
    CaiFuCopyOnlyLeft (caiFuBoundedCopyPalette right maxArity) := by
  intro label
  have hget : (caiFuBoundedCopyPalette right maxArity).left.get label =
      caiFuCopySignature label.val := by
    rcases label with ⟨index, hindex⟩
    simp [caiFuBoundedCopyPalette,
      List.get_eq_getElem, List.getElem_map, List.getElem_range]
  rw [hget]
  rfl

private theorem caiFuCopyDecoder_relabel
    (palette : Palette F 2)
    (label : Fin palette.left.length)
    (hcopy : palette.left.get label =
      caiFuCopySignature (palette.left.get label).arity)
    (maxArity : ℕ)
    (hbound : (palette.left.get label).arity < maxArity + 2) :
    closedPaletteSignature
        (caiFuBoundedCopyPalette palette.right maxArity)
        (palette.left.get label).arity
        (false, (palette.left.get label).arity) =
      closedPaletteSignature palette
        (palette.left.get label).arity (false, label.val) := by
  let j : Fin
      (caiFuBoundedCopyPalette palette.right maxArity).left.length :=
    ⟨(palette.left.get label).arity, by
      simpa [caiFuBoundedCopyPalette] using hbound⟩
  have hget :
      (caiFuBoundedCopyPalette palette.right maxArity).left.get j =
        caiFuCopySignature (palette.left.get label).arity := by
    simp [j, caiFuBoundedCopyPalette, List.get_eq_getElem,
      List.getElem_map, List.getElem_range]
  funext input
  have htarget := closedPaletteSignature_valid_left
    (caiFuBoundedCopyPalette palette.right maxArity) j
  rw [hget] at htarget
  have hsource := closedPaletteSignature_valid_left palette label
  rw [hcopy] at hsource
  simpa [j, caiFuCopySignature] using
    (htarget input).trans (hsource input).symm

/-- Keep right indices; identify each left copy row by its arity. -/
def PaletteFormalBoundary.caiFuCopyLabel
    {palette : Palette F 2} {n : ℕ} {colour : Fin n → Bool}
    (diagram : PaletteFormalBoundary palette colour)
    (vertex : Fin diagram.gadget.shape.vertexCount) : Bool × ℕ :=
  if (diagram.cert.labels vertex).1 then
    (true, (diagram.cert.labels vertex).2)
  else
    (false, diagram.gadget.shape.arity vertex)

/-- The arity-labelled copy row and unchanged right row remain valid
in any bounded copy palette large enough for this one gadget. -/
theorem PaletteFormalBoundary.caiFuCopyLabel_valid
    {palette : Palette F 2} {n : ℕ} {colour : Fin n → Bool}
    (diagram : PaletteFormalBoundary palette colour)
    (maxArity : ℕ)
    (hbound : ∀ vertex : Fin diagram.gadget.shape.vertexCount,
      (diagram.cert.labels vertex).1 = false →
        diagram.gadget.shape.arity vertex < maxArity + 2)
    (vertex : Fin diagram.gadget.shape.vertexCount) :
    PaletteLabelValid
      (caiFuBoundedCopyPalette palette.right maxArity)
      (diagram.gadget.shape.arity vertex)
      (diagram.caiFuCopyLabel vertex) := by
  cases hlabel : diagram.cert.labels vertex with
  | mk side index =>
    cases side with
    | true =>
        have hsource := diagram.cert.supported vertex
        change PaletteLabelValid palette
          (diagram.gadget.shape.arity vertex)
          (diagram.cert.labels vertex) at hsource
        rw [hlabel] at hsource
        change PaletteLabelValid
          (caiFuBoundedCopyPalette palette.right maxArity)
          (diagram.gadget.shape.arity vertex)
          (if (diagram.cert.labels vertex).1 then
            (true, (diagram.cert.labels vertex).2)
          else (false, diagram.gadget.shape.arity vertex))
        rw [hlabel]
        simpa [PaletteLabelValid, paletteSide,
          caiFuBoundedCopyPalette] using hsource
    | false =>
        let arity := diagram.gadget.shape.arity vertex
        have hfalse : (diagram.cert.labels vertex).1 = false := by
          simp [hlabel]
        have hsmall : arity < maxArity + 2 := hbound vertex hfalse
        have htarget : PaletteLabelValid
            (caiFuBoundedCopyPalette palette.right maxArity)
            arity (false, arity) := by
          refine ⟨⟨arity, by
            simpa [paletteSide, caiFuBoundedCopyPalette]
              using hsmall⟩,
            rfl, ?_⟩
          simp [paletteSide, caiFuBoundedCopyPalette,
            List.get_eq_getElem, List.getElem_map,
            List.getElem_range, caiFuCopySignature]
        simpa [PaletteFormalBoundary.caiFuCopyLabel,
          hlabel] using htarget

/-- The remapping keeps the left/right shore of every vertex. -/
theorem PaletteFormalBoundary.caiFuCopyLabel_side
    {palette : Palette F 2} {n : ℕ} {colour : Fin n → Bool}
    (diagram : PaletteFormalBoundary palette colour)
    (vertex : Fin diagram.gadget.shape.vertexCount) :
    (diagram.caiFuCopyLabel vertex).1 =
      (diagram.cert.labels vertex).1 := by
  cases h : (diagram.cert.labels vertex).1 <;>
    simp [PaletteFormalBoundary.caiFuCopyLabel, h]

/-- The original and copy-arity labels decode to exactly the same
ordered local tensor, including the nullary copy row. -/
theorem PaletteFormalBoundary.caiFuCopyLabel_decoder
    {palette : Palette F 2} {n : ℕ} {colour : Fin n → Bool}
    (diagram : PaletteFormalBoundary palette colour)
    (hcopy : CaiFuCopyOnlyLeft palette)
    (maxArity : ℕ)
    (hbound : ∀ vertex : Fin diagram.gadget.shape.vertexCount,
      (diagram.cert.labels vertex).1 = false →
        diagram.gadget.shape.arity vertex < maxArity + 2)
    (vertex : Fin diagram.gadget.shape.vertexCount) :
    closedPaletteSignature
        (caiFuBoundedCopyPalette palette.right maxArity)
        (diagram.gadget.shape.arity vertex)
        (diagram.caiFuCopyLabel vertex) =
      closedPaletteSignature palette
        (diagram.gadget.shape.arity vertex)
        (diagram.cert.labels vertex) := by
  cases hlabel : diagram.cert.labels vertex with
  | mk side index =>
    cases side with
    | true =>
        have hnew : diagram.caiFuCopyLabel vertex =
            (true, index) := by
          simp [PaletteFormalBoundary.caiFuCopyLabel, hlabel]
        rw [hnew]
        rfl
    | false =>
        have hsource := diagram.cert.supported vertex
        change PaletteLabelValid palette
          (diagram.gadget.shape.arity vertex)
          (diagram.cert.labels vertex) at hsource
        rw [hlabel] at hsource
        simp only [PaletteLabelValid, paletteSide] at hsource
        obtain ⟨i, hi, hari⟩ := hsource
        change (palette.left.get i).arity =
          diagram.gadget.shape.arity vertex at hari
        have hfalse : (diagram.cert.labels vertex).1 = false := by
          simp [hlabel]
        have hsmall := hbound vertex hfalse
        have hcopyAt := caiFuCopyDecoder_relabel
          palette i (hcopy i) maxArity (hari.trans_lt hsmall)
        rw [hi] at hcopyAt
        rw [hari] at hcopyAt
        have hnew : diagram.caiFuCopyLabel vertex =
            (false, diagram.gadget.shape.arity vertex) := by
          simp [PaletteFormalBoundary.caiFuCopyLabel, hlabel]
        rw [hnew]
        exact hcopyAt

/-- A copy-only actual boundary is the same physical diagram and
table over the input-paid bounded copy palette. -/
def PaletteFormalBoundary.toCaiFuBoundedCopy
    {palette : Palette F 2} {n : ℕ} {colour : Fin n → Bool}
    (diagram : PaletteFormalBoundary palette colour)
    (hcopy : CaiFuCopyOnlyLeft palette)
    (maxArity : ℕ)
    (hbound : ∀ vertex : Fin diagram.gadget.shape.vertexCount,
      (diagram.cert.labels vertex).1 = false →
        diagram.gadget.shape.arity vertex < maxArity + 2) :
    PaletteFormalBoundary
      (caiFuBoundedCopyPalette palette.right maxArity) colour :=
  diagram.relabelPalette diagram.caiFuCopyLabel
    (diagram.caiFuCopyLabel_valid maxArity hbound)
    diagram.caiFuCopyLabel_side
    (diagram.caiFuCopyLabel_decoder hcopy maxArity hbound)

end SymPlGH.Bridge
