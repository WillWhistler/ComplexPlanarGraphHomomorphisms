module

public import SymPlGH.Bridge.BooleanCSPCaiFuTheorem55.BooleanCSPCaiFuTheorem55PowerReadoutProgram
public import SymPlGH.Reduction.StructuredFiniteQuery

/-!
# Finite-query equality-four elimination by actual four-port powers

In the infinite projective-order branch, all `m+1` physical transfer
samples and their original-field recovery are one structured finite
query from the virtual EQ₄ language to the original palette.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Reduction.Exact
open SymPlGH.Complexity.Structured
open scoped Matrix

noncomputable section

variable (P : Presentation 2)
variable (caps : ActualEqualityCaps P.palette)
variable (source : PaletteFormalBoundary P.palette (fun _ : Fin 4 => false))

private theorem fourQueryBatch_targetValues
    (input : PlaneInput (P.extend []
      [caiFuFourTableSignature caiFuRightEQFourTable])) :
    ((caiFuFourPowerSampleQueriesProgram P caps source).run input).map
      (planarHolantTarget P) =
      List.ofFn (fun i : Fin (caiFuFourMarkedDegree P input.val + 1) =>
        planarHolantTarget P
          ((caiFuFourPowerSampleQueryProgram P caps source).run
            (input, i.val))) := by
  rw [caiFuFourPowerSampleQueriesProgram_run]
  rw [List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]
  simp only [List.map_map, Function.comp_def]

theorem fourQueryBatch_correct
    (hsupport : CaiFuFourPairedOnly source.sourceValue)
    (hsource : source.gadget.shape.circles = 0)
    (hcap : (caps.cap false).gadget.shape.circles = 0)
    (hdet : (caiFuFourOuterBlock source.sourceValue).det ≠ 0)
    (noScalar : ∀ n : ℕ, 0 < n → ∀ scale : P.K,
      (caiFuFourOuterBlock source.sourceValue) ^ n ≠
        scale • (1 : Matrix (Fin 2) (Fin 2) P.K))
    (input : PlaneInput (P.extend []
      [caiFuFourTableSignature caiFuRightEQFourTable])) :
    (caiFuFourSourceReadoutProgram P
      (caiFuFourOuterBlock source.sourceValue)).run
        (input, ((caiFuFourPowerSampleQueriesProgram P caps source).run input).map
          (planarHolantTarget P)) =
      planarHolantTarget
        (P.extend [] [caiFuFourTableSignature caiFuRightEQFourTable])
        input := by
  rw [fourQueryBatch_targetValues P caps source input]
  exact caiFuFourSourceReadoutProgram_correct P caps source
    hsupport hsource hcap hdet noScalar input


/-- A fully costed finite-query reduction eliminating a virtual
right EQ₄ row using physical original-palette four-port powers.
Every source occurrence is handled by the same actual chain; no
interpolation samples are treated as primitive palette labels. -/
def caiFuFourVirtualEqualityStructuredFiniteQuery
    (hsupport : CaiFuFourPairedOnly source.sourceValue)
    (hsource : source.gadget.shape.circles = 0)
    (hcap : (caps.cap false).gadget.shape.circles = 0)
    (hdet : (caiFuFourOuterBlock source.sourceValue).det ≠ 0)
    (noScalar : ∀ n : ℕ, 0 < n → ∀ scale : P.K,
      (caiFuFourOuterBlock source.sourceValue) ^ n ≠
        scale • (1 : Matrix (Fin 2) (Fin 2) P.K)) :
    StructuredFiniteQuery
      (planeInputBitEncoding (P.extend []
        [caiFuFourTableSignature caiFuRightEQFourTable]))
      (planeInputBitEncoding P)
      (valueBitEncoding P) (valueBitEncoding P)
      (planarHolantTarget
        (P.extend [] [caiFuFourTableSignature caiFuRightEQFourTable]))
      (planarHolantTarget P) where
  queries := (caiFuFourPowerSampleQueriesProgram P caps source).run
  recover input answers :=
    (caiFuFourSourceReadoutProgram P
      (caiFuFourOuterBlock source.sourceValue)).run (input, answers)
  correct := fourQueryBatch_correct P caps source
    hsupport hsource hcap hdet noScalar
  queryProgram := caiFuFourPowerSampleQueriesProgram P caps source
  recoveryProgram := caiFuFourSourceReadoutProgram P
    (caiFuFourOuterBlock source.sourceValue)
  queryProgram_run _ := rfl
  recoveryProgram_run _ := rfl

end

end SymPlGH.Bridge
