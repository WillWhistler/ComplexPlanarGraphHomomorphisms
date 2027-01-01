module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuAffineSectionRootRatios
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuMatchgatePairSquareResources
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuParityHardness

/-!
# Minimum even sources with named left parity gates

The zero and paired-one caps realize both literal sections, up to a
toggle of the surviving bit. A minimum-arity even nonaffine source
therefore has affine literal sections. Fourth-root support descent
and adjacent chart compression then leave only the two full even
charts on three or four boundary ports.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core SymPlGH.Core.CaiFu
open SymPlGH.GHStatement (IsBinaryAffineSupport IsCFGWBinaryAffine)

/-- With the actual sign and paired-one resources, a minimum-arity even
nonaffine source with nonzero vacuum gives either a non-fourth-root
diagonal or a fourth-root chart with exactly one dependent coordinate. -/
theorem caiFuActualEvenLeftGates_diagonal_or_smallChart
    (P : Presentation 2) (n : ℕ) (positive : 0 < n)
    (source : PaletteFormalBoundary P.palette (fun _ : Fin (n + 2) => false))
    (pin : CaiFuZeroPinResource P.palette)
    (binary : CaiFuEvenParityGateResource P.palette 1)
    (ternary : CaiFuEvenParityGateResource P.palette 2)
    (wire : PaletteFormalBoundary P.palette (fun _ : Fin 2 => false))
    (wireValue : ∀ x y : Fin 2, wire.sourceValue ![x,y] = if x = y then 1 else 0)
    (sign : PaletteFormalBoundary P.palette (fun _ : Fin 2 => true))
    (signScale : P.K) (signScaleNZ : signScale ≠ 0)
    (signValue : ∀ x y : Fin 2, sign.sourceValue ![x,y] =
      if x = y then (if x = 0 then signScale else -signScale) else 0)
    (pairedOne : PaletteFormalBoundary P.palette (fun _ : Fin 2 => false))
    (pairScale : P.K) (pairScaleNZ : pairScale ≠ 0)
    (pairValue : pairedOne.sourceValue (fun _ => 1) = pairScale)
    (onlyOne : ∀ word, pairedOne.sourceValue word ≠ 0 → word = fun _ => 1)
    (vacuum : source.sourceValue (fun _ => 0) ≠ 0)
    (even : ∀ word, booleanHammingWeight word % 2 ≠ 0 → source.sourceValue word = 0)
    (outside : ¬ IsCFGWBinaryAffine Complex.I (caiFuComplexBoundarySignature P source))
    (smallerAffine : ∀ child : PaletteFormalBoundary P.palette (fun _ : Fin (n + 1) => false),
      (∀ word, booleanHammingWeight word % 2 ≠ 0 → child.sourceValue word = 0) →
      IsCFGWBinaryAffine Complex.I (caiFuComplexBoundarySignature P child)) :
    (∃ (cap : PaletteFormalBoundary P.palette (fun _ : Fin 2 => false)) (scale ratio : P.K),
      scale ≠ 0 ∧ ratio ≠ 0 ∧ ratio ^ 4 ≠ 1 ∧
      ∀ x y : Fin 2, cap.sourceValue ![x,y] =
        if x = y then (if x = 0 then scale else scale * ratio) else 0) ∨
    ∃ input : CaiFuSmallFourthRootSource P, input.chart.dimension + 1 = input.n + 2 := by
  let caps := binary.actualEqualityCaps wire wireValue
  let emb := presentationComplexEmbedding P
  have parityValue (output x y : Fin 2) : ternary.boundary.sourceValue ![output,x,y] =
      if (x.val + y.val + output.val) % 2 = 0 then 1 else 0 := by
    rw [ternary.actual_ternary_table]
    fin_cases output <;> fin_cases x <;> fin_cases y <;>
      simp [caiFuEvenParitySignature, booleanHammingWeight, Fin.sum_univ_three]
  have zeroAffine (slot : Fin (n + 2)) :
      IsCFGWBinaryAffine Complex.I
        (caiFuComplexBoundarySignature P (caiFuActualSelectedZeroCap n slot source pin.boundary)) :=
    smallerAffine _ (caiFuActualSelectedZeroCap_even n slot source pin.boundary pin.boundary_table even)
  have sections (slot : Fin (n + 2)) (bit : Fin 2) :
      IsCFGWBinaryAffine Complex.I (caiFuSelectedFibreSignature P n source slot bit) := by
    rcases (by decide : ∀ b : Fin 2, b = 0 ∨ b = 1) bit with rfl | rfl
    · rw [← caiFuActualSelectedZeroCap_complexSignature_eq P n slot source pin.boundary pin.boundary_table]
      exact zeroAffine slot
    · exact (caiFuActualSelectedOneCap_affine_iff P n positive slot source pin.boundary pairedOne ternary caps
        pin.boundary_table pairScale pairScaleNZ pairValue onlyOne).mp
        (smallerAffine _ (caiFuActualSelectedOneCap_even n positive slot source pin.boundary pairedOne ternary caps
          pin.boundary_table pairScale pairValue onlyOne even))
  rcases caiFuActualEvenAffineSections_roots_or_diagonal P n source binary vacuum even sections with roots | diagonal
  · right
    have affineSupport : IsBinaryAffineSupport (caiFuComplexBoundarySignature P source) := by
      by_contra notSupport
      have notSupportK : ¬ IsBinaryAffineSupport ⟨n + 2, source.sourceValue⟩ := by
        rintro ⟨rows, exactRows⟩
        exact notSupport ⟨rows, fun word => (map_ne_zero emb).trans (exactRows word)⟩
      obtain ⟨child, childOutside, childEven, _⟩ :=
        caiFuActualSignedSupportDescent_linearCombination_of_leftGates P n positive source wire
          pin.boundary ternary.boundary sign wireValue pin.boundary_table parityValue
          signScale signScaleNZ signValue vacuum
          (fun word present => caiFuFourthRoot_norm_one P _ (roots word present)) even notSupportK
      exact childOutside (smallerAffine child childEven)
    have cvac : (caiFuComplexBoundarySignature P source).table (fun _ => 0) ≠ 0 :=
      (map_ne_zero emb).mpr vacuum
    obtain ⟨chart⟩ := affineSupport.exists_coordinateChart _ cvac
    have atMostThree : chart.dimension < 4 := by
      by_contra! many
      obtain ⟨child, childOutside, childEven⟩ :=
        caiFuActualFourthRoot_descent_of_fourFree P n positive source pin.boundary pairedOne ternary caps
          pin.boundary_table pairScale pairScaleNZ pairValue onlyOne vacuum roots even affineSupport chart many outside
      exact childOutside (smallerAffine child childEven)
    have dimension : chart.dimension = 2 ∨ chart.dimension = 3 := by
      by_contra! other
      obtain ⟨exponent, zero, read⟩ :=
        caiFuActualChart_exists_fourthExponent P source chart vacuum roots
      obtain ⟨_, Q, values⟩ :=
        exists_booleanModFourQuadratic_of_atMostOneCoordinate (by omega) exponent zero
      apply outside
      refine chart.isCFGWBinaryAffine_of_fourthQuadratic Complex.I
        (emb (source.sourceValue (fun _ => 0))) affineSupport Q (fun x => ?_)
      rw [values]
      exact read x
    have nonconstant (slot : Fin (n + 2)) :
        ∃ word, source.sourceValue word ≠ 0 ∧ word slot = 1 := by
      by_contra! absent
      have constant (word : Fin (n + 2) → Fin 2) (present : source.sourceValue word ≠ 0) :
          word slot = 0 :=
        ((by decide : ∀ bit : Fin 2, bit = 0 ∨ bit = 1) (word slot)).resolve_right (absent word present)
      exact caiFuActualFourthRoot_zeroConstantPort_nonaffine P n slot source pin.boundary pin.boundary_table
        vacuum roots affineSupport chart constant outside (zeroAffine slot)
    let input : CaiFuSmallFourthRootSource P :=
      ⟨n, positive, source, vacuum, roots, even, outside, affineSupport, chart, dimension, nonconstant, sections⟩
    refine ⟨input, ?_⟩
    have below := caiFuActualEvenChart_dimension_lt_arity P (n + 2) (by omega) source chart even
    change chart.dimension + 1 = n + 2
    by_contra different
    have larger : input.chart.dimension + 1 < input.n + 2 := by
      change chart.dimension + 1 < n + 2
      omega
    obtain ⟨reselected, cut, away⟩ := input.exists_compressionCut larger
    have compressed := caiFuActualAdjacentDependentMerge_nonaffineEven_of_leftGate
      P n positive cut source wire ternary.boundary wireValue parityValue
      affineSupport reselected away outside even
    exact compressed.1 (smallerAffine _ compressed.2)
  · exact Or.inl diagonal

end SymPlGH.Bridge
