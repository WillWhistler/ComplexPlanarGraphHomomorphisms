module

public import SymPlGH.Problem.Native.NativeSaturatedNormalizer
public import SymPlGH.Problem.Native.NativeChannelConjugation
public import SymPlGH.Core.ConjugatedKrausSpan

/-!
# One physical current chart for the probe and the reader

The literal calibrated Choi projector fixes the conjugated
Kraus span. The conjugate of the same native saturation carries
that span as its probe-current input on the original field.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeUniformCodeModel

open SymPlGH SymPlGH.CopyPartition
open scoped Matrix Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I : Type} [Fintype I] [DecidableEq I] {side : Bool}
  {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  (C : NativeUniformCodeModel R side colour embed)

local notation "host" => MarkedRectangularOperator.neutralChannelWord side
local notation "pins" => physicalChannelNumbering colour

/-- The saturated current on its literal Choi chart is the
Kraus span of an actual conjugated anchored channel. -/
theorem exists_nativePhysicalSaturationSpan
    (complete : ∀ x, shoreSide x = side → x ∈ Set.range colour)
    (inhabited : Nonempty I)
    (finite : (ResidueBoundaryGadget.rays R (operatorContour host host)).Finite)
    {T : Matrix (I×I) (I×I) ℂ}
    (native : NativeAnchoredChannel R host pins embed T)
    (mate : NativeAnchoredChannel R host pins embed Tᴴ)
    (Q : Matrix (I×I) (I×I) ℂ) (projection : IsIdempotentElem Q)
    (c : ℂ) (live : c ≠ 0) (read : adjacentChoiOperator (T*C.expectation) = c • Q)
    (mirror : MarkedMirrorPlacement R) (conjugate : P.field.K →+* P.field.K)
    (compatible : ∀ z, embed (conjugate z) = star (embed z))
    (edge : ∀ x y, embed (P.block x y ^ (mirror.period-1)) = star (embed (P.block x y)))
    (left : ∀ m x, embed (P.leftFields.get (mirror.leftLabel m) x) = star (embed (P.leftFields.get m x)))
    (right : ∀ m x, embed (P.rightFields.get (mirror.rightLabel m) x) = star (embed (P.rightFields.get m x))) :
    ∃ (J : Type) (_ : Fintype J) (V : Matrix (I×I) J ℂ) (mass : ℕ),
      0 < mass ∧
      NativeAnchoredChannel R host pins embed (normalizedGramChannel V mass) ∧
      normalizedGramChannel V mass * C.expectation = normalizedGramChannel V mass ∧
      ∀ v : I×I → ℂ, Q *ᵥ v = v ↔ v ∈ krausColumnSpan V := by
  let E := C.expectation
  let S := T*E
  have source := (C.common_code_saturation complete inhabited finite native mate).1
  have sat : S*E=S := by rw [show S = T*E from rfl,Matrix.mul_assoc,C.member.2.2.eq]
  obtain ⟨J,_,U,mass,positive,readSource⟩ := source.kraus
  change S = normalizedGramChannel U mass at readSource
  let V := U.map (starRingEnd ℂ)
  have reflected := source.conjugate_coefficients mirror conjugate compatible edge left right
  change NativeAnchoredChannel R host pins embed (S.map (starRingEnd ℂ)) at reflected
  have reflection : S.map (starRingEnd ℂ) = normalizedGramChannel V mass := by
    rw [readSource,normalizedGramChannel_mapStar]
  have absorb := congrArg (fun M : Matrix (I×I) (I×I) ℂ => M.map (starRingEnd ℂ)) sat
  rw [Matrix.map_mul,show E.map (starRingEnd ℂ) = E from C.expectation_mapStar_eq,reflection] at absorb
  have calibrated : adjacentChoiOperator (normalizedGramChannel U mass) = c • Q :=
    (congrArg adjacentChoiOperator readSource).symm.trans read
  exact ⟨J,inferInstance,V,mass,positive,reflection ▸ reflected,absorb,
    fixed_iff_mem_conjugatedKrausSpan U positive Q projection c live calibrated⟩

end SymPlGH.TwoSorted.NativeUniformCodeModel
