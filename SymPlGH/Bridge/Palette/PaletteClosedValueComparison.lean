module

public import SymPlGH.Bridge.Palette.PaletteReinterpretClosure

/-!
# Marked visible comparison from closed Holant values

Two palettes with the same indexed arities have the same labelled planar
syntax. If their Holant values agree on every common planar raw input,
then all actual reversed boundary closures agree. Consequently their
spans modulo the context radical are canonically equivalent, preserving
each individual labelled diagram mark. The theorem makes no claim that
an arbitrary span vector is itself a gadget.
-/

@[expose] public section

namespace SymPlGH.Bridge
open SymPlGH.Statement SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
variable {F : Type} [Field F] {d : ℕ}

/-- A closed certified gadget evaluates as its labelled code. -/
theorem closedCert_eval_eq_code
    (palette : Palette F d) (gadget : OrderedGadget F d (0+0))
    (cert : PaletteFlagGadget palette gadget) :
    let code := cert.labelledCode
    let hclosed : code.shape.boundaryCount = 0 := by
      change gadget.shape.boundaryCount = 0
      simpa using gadget.boundaryCount_eq
    gadget.evaluate Fin.elim0 =
      (code.denote gadget.wellFormed
        (closedPaletteSignature palette)).evaluate
          (fun boundary => Fin.elim0 (Fin.cast hclosed boundary)) := by
  dsimp
  have hsig : gadget.signature =
      fun vertex => closedPaletteSignature palette
        (gadget.shape.arity vertex) (cert.labels vertex) := by
    funext vertex
    exact cert.decoded vertex
  have hclosed : gadget.shape.boundaryCount = 0 := by
    have h := gadget.boundaryCount_eq
    omega
  have harg :
      (Fin.elim0 : Fin (0+0) → Domain d) ∘ gadget.boundaryEquiv =
        (fun boundary : Fin gadget.shape.boundaryCount =>
          Fin.elim0 (Fin.cast hclosed boundary)) := by
    funext boundary
    exact (Fin.cast hclosed boundary).elim0
  unfold OrderedGadget.evaluate
  rw [hsig, harg]
  rfl


/-- Equal Holant values on the common planar raw instances give equal
values for every certified closed labelled code. Free circles carry
the same domain factor on both sides. -/
theorem closedCode_eval_eq_of_holant_agreement
    (first second : Palette F d)
    (hraw : ∀ raw : RawCode, raw.WellFormed first → raw.IsPlane →
      holant first raw = holant second raw)
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hcode : PalettePlaneCode first code)
    (hclosed : code.shape.boundaryCount = 0) :
    (code.denote hcode.wellFormed
      (closedPaletteSignature first)).evaluate
        (fun boundary => Fin.elim0 (Fin.cast hclosed boundary)) =
    (code.denote hcode.wellFormed
      (closedPaletteSignature second)).evaluate
        (fun boundary => Fin.elim0 (Fin.cast hclosed boundary)) := by
  rw [recoveredRawCode_evaluate first code hcode.wellFormed
        hclosed hcode.colorConsistent.2,
      recoveredRawCode_evaluate second code hcode.wellFormed
        hclosed hcode.colorConsistent.2]
  congr 1
  exact hraw _
    (hcode.recoveredRawCode_wellFormed first code hclosed)
    (hcode.recoveredRawCode_isPlane first code hclosed)


/-- The same closed planar gadget, decoded under two palettes, has
equal values whenever their planar raw Holant values agree. -/
theorem closedCert_eval_eq_of_holant_agreement
    (first second : Palette F d)
    (hprofile : SamePaletteArityProfile first second)
    (hraw : ∀ raw : RawCode, raw.WellFormed first → raw.IsPlane →
      holant first raw = holant second raw)
    (gadget : OrderedGadget F d (0+0))
    (cert : PaletteFlagGadget first gadget)
    (hplanar : gadget.IsComponentwiseOuterPlane) :
    gadget.evaluate Fin.elim0 =
      (cert.reinterpretedGadget second).evaluate Fin.elim0 := by
  let code := cert.labelledCode
  have hclosed : code.shape.boundaryCount = 0 := by
    change gadget.shape.boundaryCount = 0
    simpa using gadget.boundaryCount_eq
  have hcode : PalettePlaneCode first code :=
    cert.palette_plane_code hplanar
  have hsource := closedCert_eval_eq_code first gadget cert
  have htarget := closedCert_eval_eq_code second
    (cert.reinterpretedGadget second) (cert.reinterpret second hprofile)
  have hcodeEq := closedCode_eval_eq_of_holant_agreement
    first second hraw code hcode hclosed
  calc
    gadget.evaluate Fin.elim0 =
      (code.denote hcode.wellFormed
        (closedPaletteSignature first)).evaluate
          (fun boundary => Fin.elim0 (Fin.cast hclosed boundary)) := by
        simpa [code] using hsource
    _ = (code.denote hcode.wellFormed
        (closedPaletteSignature second)).evaluate
          (fun boundary => Fin.elim0 (Fin.cast hclosed boundary)) := hcodeEq
    _ = (cert.reinterpretedGadget second).evaluate Fin.elim0 := by
        convert htarget.symm using 1; rfl


/-- Closed-value equality discharges the exact reversed-contraction
hypothesis for every pair of actual labelled boundary diagrams. -/
theorem formal_pairing_eq_of_holant_agreement
    (first second : Palette F d)
    (hprofile : SamePaletteArityProfile first second)
    (hraw : ∀ raw : RawCode, raw.WellFormed first → raw.IsPlane →
      holant first raw = holant second raw)
    {n : ℕ} (colour : Fin n → Bool)
    (source : PaletteFormalBoundary first colour)
    (context : PaletteFormalBoundary first
      (oppositeReversedWord colour)) :
    reversedBoundaryPairing n source.sourceValue context.sourceValue =
      reversedBoundaryPairing n (source.targetValue second)
        (context.targetValue second) := by
  let closed :=
    ((source.gadget.castPortCount (Nat.zero_add n).symm).rectangularVerticalCompose
      (context.gadget.castPortCount (Nat.add_zero n).symm))
  let cert := formalMixedClosedCert first colour source context
  have hplanar : closed.IsComponentwiseOuterPlane :=
    (formal_mixed_closed_mem first colour source context).1
  have hclosed := closedCert_eval_eq_of_holant_agreement
    first second hprofile hraw closed cert hplanar
  change reversedBoundaryPairing n source.gadget.evaluate context.gadget.evaluate =
    reversedBoundaryPairing n
      (source.cert.reinterpretedGadget second).evaluate
      (context.cert.reinterpretedGadget second).evaluate
  rw [reversedBoundaryPairing_eq_closedVerticalCompose
    source.gadget context.gadget]
  rw [reversedBoundaryPairing_eq_closedVerticalCompose
    (source.cert.reinterpretedGadget second)
    (context.cert.reinterpretedGadget second)]
  dsimp only [closed, cert] at hclosed
  rw [formalMixedClosedCert_reinterpretedGadget] at hclosed
  exact hclosed

/-- A comparison of the two ordinary palettes' marked visible spans,
constructed directly from agreement of all common planar Holant inputs. -/
noncomputable def paletteVisibleEquivOfHolantAgreement
    (first second : Palette F d)
    (hprofile : SamePaletteArityProfile first second)
    (hraw : ∀ raw : RawCode, raw.WellFormed first → raw.IsPlane →
      holant first raw = holant second raw)
    {n : ℕ} (colour : Fin n → Bool) :
    evaluatedVisible (formalSourceClosure first colour) ≃ₗ[F]
      evaluatedVisible (formalTargetClosure first second colour hprofile) :=
  paletteVisibleEquivOfPairingEq first second colour hprofile
    (formal_pairing_eq_of_holant_agreement first second hprofile hraw colour)

/-- The comparison carries each actual labelled planar diagram's mark
across the two interpretations. -/
@[simp] theorem paletteVisibleEquivOfHolantAgreement_mark
    (first second : Palette F d)
    (hprofile : SamePaletteArityProfile first second)
    (hraw : ∀ raw : RawCode, raw.WellFormed first → raw.IsPlane →
      holant first raw = holant second raw)
    {n : ℕ} (colour : Fin n → Bool)
    (source : PaletteFormalBoundary first colour) :
    paletteVisibleEquivOfHolantAgreement first second hprofile hraw colour
      (Submodule.Quotient.mk
        (formalSourceEval first colour (Finsupp.single source 1))) =
      Submodule.Quotient.mk
        (formalTargetEval first second colour hprofile
          (Finsupp.single source 1)) :=
  paletteVisibleEquivOfPairingEq_mark first second colour hprofile
    (formal_pairing_eq_of_holant_agreement first second hprofile hraw colour)
    source

end SymPlGH.Bridge

namespace SymPlGH.Bridge

open SymPlGH.Statement

variable {F : Type} [Field F] {d n : ℕ}

end SymPlGH.Bridge
