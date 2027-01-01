module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuFivePowerOrbit
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuFiveProbeActualBinary

/-!
# Five actual unary powers and Cai–Fu Lemma 7.4

This joins the five-power orbit calculation to the physical five-probe
consequence. The hypothesis that every scaled unary power is an actual
positive boundary is an explicit hypothesis.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

/-- A projective unary power with the scalar paid by its realization. -/
def caiFuPowerUnary {K : Type} [Field K]
    (scalar weight : K) (index : Fin 5) : Fin 2 → K :=
  ![scalar, scalar * weight ^ index.val]

/-- Distinct normalized powers give a nonzero determinant after
arbitrary nonzero projective scalings. -/
theorem caiFuPowerUnary_det_ne_zero
    {K : Type} [Field K]
    (weight : K) (scalar : Fin 5 → K)
    (hscalar : ∀ index, scalar index ≠ 0)
    (hpower : Function.Injective
      (fun index : Fin 5 => weight ^ index.val))
    (first second : Fin 5) (hne : first ≠ second) :
    caiFuPowerUnary (scalar first) weight first 0 *
        caiFuPowerUnary (scalar second) weight second 1 -
      caiFuPowerUnary (scalar first) weight first 1 *
        caiFuPowerUnary (scalar second) weight second 0 ≠ 0 := by
  have hdistinct :
      weight ^ second.val - weight ^ first.val ≠ 0 := by
    apply sub_ne_zero.mpr
    intro heq
    exact hne (hpower heq.symm)
  have hfactor :
      caiFuPowerUnary (scalar first) weight first 0 *
          caiFuPowerUnary (scalar second) weight second 1 -
        caiFuPowerUnary (scalar first) weight first 1 *
          caiFuPowerUnary (scalar second) weight second 0 =
        scalar first * scalar second *
          (weight ^ second.val - weight ^ first.val) := by
    simp [caiFuPowerUnary]
    ring
  rw [hfactor]
  exact mul_ne_zero (mul_ne_zero (hscalar first) (hscalar second)) hdistinct

/-- Five distinct actual positive unary powers force an actual
non-product right binary, together with its costed one-symbol query. -/
theorem caiFuFivePowerActual_binaryQuery
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (weight : P.K) (scalar : Fin 5 → P.K)
    (hscalar : ∀ index, scalar index ≠ 0)
    (hpower : Function.Injective
      (fun index : Fin 5 => weight ^ index.val))
    (hsource : table ∈ actualBoundaryValues P.palette 3
      (fun _ : Fin 3 => false))
    (hactual : ∀ index,
      unaryBoundaryValue (caiFuPowerUnary (scalar index) weight index) ∈
        actualBoundaryValues P.palette 1 ![true])
    (hnot : ¬ FixedLanguageProductType P
      (caiFuOneTableLanguage table)) :
    CaiFuActualNonproductBinaryQuery P := by
  exact caiFuFiveActualProbes_binaryQuery P table
    (fun index => caiFuPowerUnary (scalar index) weight index)
    hsource hactual
    (caiFuPowerUnary_det_ne_zero weight scalar hscalar hpower)
    hnot

end SymPlGH.Bridge
