module

public import SymPlGH.Bridge.Palette.PaletteFlagGadgetBoundarySide
public import SymPlGH.Bridge.Palette.PaletteFormalBoundary
public import SymPlGH.Bridge.Gadget.GadgetSubstitutionFamily

/-!
# Actual planar gadget substitution

A certified labelled gadget supplies a replacement for an adjoined
signature. The value identity accounts for the reversal of physical
ports in the palette decoder.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Complexity.Structured

variable {K : Type} [Field K] {d n : ℕ}
variable {palette : Palette K d} {colour : Fin n → Bool}

private theorem finCongr_revPerm_local
    {firstCount secondCount : ℕ}
    (hcount : firstCount = secondCount)
    (index : Fin firstCount) :
    finCongr hcount (Fin.revPerm index) =
      Fin.revPerm (finCongr hcount index) := by
  cases hcount
  rfl

/-- The labelled-code denotation of a certified actual boundary is its
ordered source tensor after the canonical boundary-count cast. -/
theorem PaletteFormalBoundary.denote_sourceValue
    (diagram : PaletteFormalBoundary palette colour)
    (ports : Fin n → Fin d) :
    (diagram.cert.labelledCode.denote
      (diagram.cert.palette_plane_code diagram.planar).wellFormed
      (closedPaletteSignature palette)).evaluate
        (ports ∘ finCongr diagram.gadget.boundaryCount_eq) =
      diagram.sourceValue ports := by
  have hsignature :
      (fun vertex => closedPaletteSignature palette
        (diagram.gadget.shape.arity vertex)
        (diagram.cert.labels vertex)) =
        diagram.gadget.signature := by
    funext vertex
    exact (diagram.cert.decoded vertex).symm
  change (diagram.gadget.shape.denote diagram.gadget.wellFormed
      (fun vertex => closedPaletteSignature palette
        (diagram.gadget.shape.arity vertex)
        (diagram.cert.labels vertex))).evaluate
        (ports ∘ finCongr diagram.gadget.boundaryCount_eq) =
      (diagram.gadget.shape.denote diagram.gadget.wellFormed
        diagram.gadget.signature).evaluate
          (ports ∘ diagram.gadget.boundaryEquiv)
  rw [hsignature]
  have hequiv : finCongr diagram.gadget.boundaryCount_eq =
      diagram.gadget.boundaryEquiv := by
    ext boundary
    simp [OrderedGadget.boundaryEquiv_val]
  rw [hequiv]

/-- Insertion reverses the raw boundary. The resulting tensor is the
typed source value on the reversed physical word. -/
theorem PaletteFormalBoundary.denote_reversedSourceValue
    (diagram : PaletteFormalBoundary palette colour)
    (ports : Fin n → Fin d) :
    (diagram.cert.labelledCode.denote
      (diagram.cert.palette_plane_code diagram.planar).wellFormed
      (closedPaletteSignature palette)).evaluate
        ((ports ∘ finCongr diagram.gadget.boundaryCount_eq) ∘
          Fin.revPerm) =
      diagram.sourceValue (ports ∘ Fin.revPerm) := by
  have hassignment :
      (ports ∘ finCongr diagram.gadget.boundaryCount_eq) ∘
          Fin.revPerm =
        (ports ∘ Fin.revPerm) ∘
          finCongr diagram.gadget.boundaryCount_eq := by
    funext boundary
    simp only [Function.comp_apply, Fin.revPerm_apply]
    have hrev : finCongr diagram.gadget.boundaryCount_eq boundary.rev =
        (finCongr diagram.gadget.boundaryCount_eq boundary).rev :=
      finCongr_revPerm_local diagram.gadget.boundaryCount_eq boundary
    exact congrArg ports hrev
  calc
    _ = (diagram.cert.labelledCode.denote
        (diagram.cert.palette_plane_code diagram.planar).wellFormed
        (closedPaletteSignature palette)).evaluate
          ((ports ∘ Fin.revPerm) ∘
            finCongr diagram.gadget.boundaryCount_eq) := by
      exact congrArg _ hassignment
    _ = diagram.sourceValue (ports ∘ Fin.revPerm) :=
      diagram.denote_sourceValue (ports ∘ Fin.revPerm)

/-- A certified actual boundary with the exact extended-palette table
supplies the ordinary local insertion certificate. The physical
boundary reversal cancels the listed palette decoder's reversal, so
the scalar is one. -/
noncomputable def AdjoinedGadgetRealization.ofActualBoundary
    (Q : Presentation d)
    (newLeft newRight : List (Statement.Signature Q.K d))
    (arity : ℕ) (label : Bool × ℕ)
    (actual : PaletteFormalBoundary Q.palette
      (fun _ : Fin arity => !label.1))
    (htable : ∀ ports : Fin arity → Fin d,
      actual.sourceValue ports =
        closedPaletteSignature
          (Q.palette.extend newLeft newRight)
          arity label (ports ∘ Fin.revPerm)) :
    AdjoinedGadgetRealization Q newLeft newRight arity label where
  gadget := actual.cert.labelledCode
  plane := actual.cert.palette_plane_code actual.planar
  interfaceEq := actual.gadget.boundaryCount_eq
  boundary := by
    apply actual.cert.boundaryMeetsSide_of_uniformTypedColour label.1
    intro port
    exact congrFun actual.word port
  scalar := 1
  scalar_ne_zero := one_ne_zero
  realizes := by
    intro ports
    have hdouble : ((ports ∘ Fin.revPerm) ∘ Fin.revPerm) = ports := by
      funext port
      simp [Function.comp_def]
    calc
      _ = actual.sourceValue (ports ∘ Fin.revPerm) :=
        actual.denote_reversedSourceValue ports
      _ = closedPaletteSignature
          (Q.palette.extend newLeft newRight) arity label ports := by
        rw [show actual.sourceValue (ports ∘ Fin.revPerm) =
          closedPaletteSignature
            (Q.palette.extend newLeft newRight) arity label
              ((ports ∘ Fin.revPerm) ∘ Fin.revPerm) from
          htable (ports ∘ Fin.revPerm), hdouble]
      _ = 1 * closedPaletteSignature
          (Q.palette.extend newLeft newRight) arity label ports := by
        simp

/-- Transport an actual boundary along an equality of palettes.
The underlying diagram, ordered table and shore word are unchanged. -/
def PaletteFormalBoundary.castPalette
    {source target : Palette K d}
    (actual : PaletteFormalBoundary source colour)
    (h : source = target) :
    PaletteFormalBoundary target colour := by
  cases h
  exact actual

/-- Casting a boundary along an equality of palettes keeps its source value. -/
@[simp] theorem PaletteFormalBoundary.castPalette_sourceValue
    {source target : Palette K d}
    (actual : PaletteFormalBoundary source colour)
    (h : source = target) :
    (actual.castPalette h).sourceValue = actual.sourceValue := by
  cases h
  rfl

end SymPlGH.Bridge
