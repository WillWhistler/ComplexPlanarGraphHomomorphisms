module

public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedPhysicalSourceCounts
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualCopyBoundTransport

/-!
# Shared copy bound for the mixed physical substitution source

The actual fixed gadget may require a larger copy arity than the
forward host's source-dependent edge bound. The common bound is the
maximum of both. The physical raw input and its ordered right rows
remain literally the same; only the ambient copy palette grows.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP

/-- Repackage the shared-bound forward-copy host as an extension of
the base bounded-copy presentation. This is the exact type expected
by the physical foreign-label substitution family. -/
noncomputable def caiFuForwardCopyExtendedSourceWithGadgetBound
    (P : Presentation 2) (sig : Statement.Signature P.K 2)
    (input : FixedLanguageRawPlanarIncidenceSource
      (P.extend [] [sig])
      (languageOfList (P.extend [] [sig]).palette.right))
    (gadgetBound : ℕ) :
    PlaneInput
      ((caiFuBoundedCopyPresentation P
        (caiFuForwardCopySharedBound (P.extend [] [sig])
          input gadgetBound)).extend [] [sig]) := by
  let source := caiFuForwardCopyPlaneInputWithGadgetBound
    (P.extend [] [sig]) input gadgetBound
  refine ⟨source.val, ?_⟩
  rcases source.property with ⟨hwell, hplane⟩
  refine ⟨?_, hplane⟩
  have hpalette :
      (caiFuBoundedCopyPresentation (P.extend [] [sig])
        (caiFuForwardCopySharedBound (P.extend [] [sig])
          input gadgetBound)).palette =
      ((caiFuBoundedCopyPresentation P
        (caiFuForwardCopySharedBound (P.extend [] [sig])
          input gadgetBound)).extend [] [sig]).palette := by
    simp [caiFuBoundedCopyPresentation,
      caiFuBoundedCopyPalette, Presentation.extend, Palette.extend]
  exact (congrArg (fun palette => source.val.WellFormed palette)
    hpalette).mp hwell

/-- The public mixed source, with a copy bound large enough for
both the forward incidence and the actual fixed gadget. -/
noncomputable def caiFuMixedForwardCopySharedPlaneInput
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76MixedLanguage P table))
    (gadgetBound : ℕ) :
    PlaneInput
      ((caiFuBoundedCopyPresentation P
        (caiFuForwardCopySharedBound
          (P.extend [] [caiFuActualTernarySignature table])
          ((caiFuMixedExtendedSourceCastProgram P table).run input)
          gadgetBound)).extend []
            [caiFuActualTernarySignature table]) :=
  caiFuForwardCopyExtendedSourceWithGadgetBound P
    (caiFuActualTernarySignature table)
    ((caiFuMixedExtendedSourceCastProgram P table).run input)
    gadgetBound

/-- Widening the copy palette does not change any source raw byte. -/
theorem caiFuMixedForwardCopySharedPlaneInput_val
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76MixedLanguage P table))
    (gadgetBound : ℕ) :
    (caiFuMixedForwardCopySharedPlaneInput P table input
      gadgetBound).val =
      (caiFuMixedForwardCopyExtendedPlaneInput P table input).val := rfl

/-- The shared-bound mixed physical source has exactly the ordinary
right-row count printed by the checked mixed numeric writer. -/
theorem caiFuMixedForwardCopyShared_ordinaryCount
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76MixedLanguage P table))
    (gadgetBound : ℕ) :
    let bound := caiFuForwardCopySharedBound
      (P.extend [] [caiFuActualTernarySignature table])
      ((caiFuMixedExtendedSourceCastProgram P table).run input)
      gadgetBound
    let Q := caiFuBoundedCopyPresentation P bound
    let source := caiFuMixedForwardCopySharedPlaneInput P table
      input gadgetBound
    Fintype.card (CanonicalBaseRightIndex Q
      [caiFuActualTernarySignature table] source) =
        caiFuMixedOrdinaryRightCount P input.val.1 := by
  dsimp only
  let bound := caiFuForwardCopySharedBound
    (P.extend [] [caiFuActualTernarySignature table])
    ((caiFuMixedExtendedSourceCastProgram P table).run input)
    gadgetBound
  let Q := caiFuBoundedCopyPresentation P bound
  let source := caiFuMixedForwardCopySharedPlaneInput P table input
    gadgetBound
  apply caiFuMixedPhysical_ordinaryCount P Q table
    (caiFuActualTernarySignature table) input source
  · simpa only [source,
      caiFuMixedForwardCopySharedPlaneInput_val] using
        caiFuMixedForwardCopy_rightLabels P table input
  · rfl
  · exact caiFuMixed_constraint_label_lt_succ P table input

/-- The shared-bound physical elimination clock equals the actual
checked selected-code constraint count. -/
theorem caiFuMixedForwardCopyShared_selectedCount
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76MixedLanguage P table))
    (gadgetBound : ℕ) :
    let bound := caiFuForwardCopySharedBound
      (P.extend [] [caiFuActualTernarySignature table])
      ((caiFuMixedExtendedSourceCastProgram P table).run input)
      gadgetBound
    let Q := caiFuBoundedCopyPresentation P bound
    let source := caiFuMixedForwardCopySharedPlaneInput P table
      input gadgetBound
    foreignVertexCount Q.palette
      (canonicalExtendedHost Q []
        [caiFuActualTernarySignature table] source).code =
      (caiFuMixedRawSelectedCode P table
        ((caiFuMixedPlanarSourceCheckedProgram P table).run input)
        ).val.constraints.length := by
  dsimp only
  let bound := caiFuForwardCopySharedBound
    (P.extend [] [caiFuActualTernarySignature table])
    ((caiFuMixedExtendedSourceCastProgram P table).run input)
    gadgetBound
  let Q := caiFuBoundedCopyPresentation P bound
  let source := caiFuMixedForwardCopySharedPlaneInput P table input
    gadgetBound
  apply caiFuMixedPhysical_selectedCount P Q table
    (caiFuActualTernarySignature table) input source
  · simpa only [source,
      caiFuMixedForwardCopySharedPlaneInput_val] using
        caiFuMixedForwardCopy_rightLabels P table input
  · rfl

end SymPlGH.Bridge
