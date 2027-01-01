module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuFivePowerFixedCopies
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuThreeProbeCyclicActual
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuBinaryCoreSubstitution
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuFiveProbeActualBinary

/-!
# Cube-root ternary base from actual probes and weighted wires

The cube-root base uses named right unary labels for every
weight in `{1,ω,ω²}`. This interface separates the two physical
resources it consumes: positive unary probes for failed contractions
and positive weighted equality wires for the crossed two-copy case.
Neither resource is assumed to be a named palette row.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open scoped Classical

/-- A physically available positive unary for each cube-menu weight,
with its nonzero projective scale recorded. -/
def CaiFuActualCubeProbes
    (P : Presentation 2) (omega : P.K) : Prop :=
  ∀ weight : P.K,
    CaiFuCubeWeight omega weight →
      ∃ scalar : P.K, ∃ unary : Fin 2 → P.K,
        scalar ≠ 0 ∧
        unaryBoundaryValue unary ∈
          actualBoundaryValues P.palette 1 ![true] ∧
        ∀ state : Fin 2,
          unary state = scalar *
            (if state = 0 then 1 else weight)

/-- A physically available positive weighted equality wire for each
cube-menu weight, with its nonzero projective scale recorded. -/
def CaiFuActualCubeWires
    (P : Presentation 2) (omega : P.K) : Prop :=
  ∀ weight : P.K,
    CaiFuCubeWeight omega weight →
      ∃ scalar : P.K,
        scalar ≠ 0 ∧
        ∃ wire : PaletteFormalBoundary P.palette
          (fun _ : Fin 2 => true),
          ∀ a b : Fin 2,
            wire.sourceValue ![a, b] =
              if a = b then
                scalar * (if a = 0 then 1 else weight)
              else 0

private theorem caiFuScaledCubeRaw_first
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (unary : Fin 2 → P.K)
    (scalar weight : P.K)
    (htable : ∀ state : Fin 2,
      unary state = scalar *
        (if state = 0 then 1 else weight)) :
    caiFuTernaryFirstRawContraction table unary =
      fun bits => scalar *
        caiFuFirstUnaryContraction table weight bits := by
  funext bits
  have hbits : bits = ![bits 0, bits 1] := by
    funext port
    fin_cases port <;> rfl
  rw [hbits]
  simp [caiFuTernaryFirstRawContraction,
    caiFuFirstUnaryContraction, htable]
  ring

private theorem caiFuScaledCubeRaw_middle
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (unary : Fin 2 → P.K)
    (scalar weight : P.K)
    (htable : ∀ state : Fin 2,
      unary state = scalar *
        (if state = 0 then 1 else weight)) :
    caiFuTernaryMiddleRawContraction table unary =
      fun bits => scalar *
        caiFuTernaryMiddleContraction P table weight bits := by
  funext bits
  simp [caiFuTernaryMiddleRawContraction,
    caiFuTernaryMiddleContraction, htable]
  ring

private theorem caiFuScaledCubeRaw_last
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (unary : Fin 2 → P.K)
    (scalar weight : P.K)
    (htable : ∀ state : Fin 2,
      unary state = scalar *
        (if state = 0 then 1 else weight)) :
    caiFuTernaryLastRawContraction table unary =
      fun bits => scalar *
        caiFuTernaryLastContraction P table weight bits := by
  funext bits
  simp [caiFuTernaryLastRawContraction,
    caiFuTernaryLastContraction, htable]
  ring

/-- A failed first-port cube-menu contraction becomes a physical
non-product binary using only an actual positive unary probe. -/
theorem caiFuCubeFirstFailure_of_actualProbes
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (omega : P.K)
    (hprobes : CaiFuActualCubeProbes P omega)
    (hactual : table ∈ actualBoundaryValues P.palette 3
      (fun _ : Fin 3 => false))
    (index : Fin 3)
    (hnot : ¬ FixedLanguageProductType P
      (caiFuOneTableLanguage
        (caiFuFirstUnaryContraction table
          (caiFuThreeCubeWeightAt omega index)))) :
    CaiFuActualNonproductBinaryQuery P := by
  let weight := caiFuThreeCubeWeightAt omega index
  obtain ⟨scalar, unary, hscalar, hunary, htable⟩ :=
    hprobes weight (caiFuThreeCubeWeightAt_menu omega index)
  have hscaled := caiFuScaledCubeRaw_first
    P table unary scalar weight htable
  have hnotRaw :
      ¬ FixedLanguageProductType P
        (caiFuOneTableLanguage
          (caiFuTernaryFirstRawContraction table unary)) := by
    rw [hscaled]
    intro hproduct
    exact hnot ((caiFuOneTableProductType_scale_iff
      P (caiFuFirstUnaryContraction table weight)
      scalar hscalar).mp hproduct)
  exact caiFuFirstRawNonproduct_binaryQuery
    P table unary hactual hunary hnotRaw

/-- The middle-port failed contraction uses a physical two-turn
collar, including the checked transpose of the retained ports. -/
theorem caiFuCubeMiddleFailure_of_actualProbes
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (omega : P.K)
    (hprobes : CaiFuActualCubeProbes P omega)
    (hactual : table ∈ actualBoundaryValues P.palette 3
      (fun _ : Fin 3 => false))
    (index : Fin 3)
    (hnot : ¬ FixedLanguageProductType P
      (caiFuOneTableLanguage
        (caiFuTernaryMiddleContraction P table
          (caiFuThreeCubeWeightAt omega index)))) :
    CaiFuActualNonproductBinaryQuery P := by
  let weight := caiFuThreeCubeWeightAt omega index
  obtain ⟨scalar, unary, hscalar, hunary, htable⟩ :=
    hprobes weight (caiFuThreeCubeWeightAt_menu omega index)
  have hscaled := caiFuScaledCubeRaw_middle
    P table unary scalar weight htable
  have hnotRaw :
      ¬ FixedLanguageProductType P
        (caiFuOneTableLanguage
          (caiFuTernaryMiddleRawContraction table unary)) := by
    rw [hscaled]
    intro hproduct
    exact hnot ((caiFuOneTableProductType_scale_iff
      P (caiFuTernaryMiddleContraction P table weight)
      scalar hscalar).mp hproduct)
  exact caiFuMiddleRawNonproduct_binaryQuery
    P table unary hactual hunary hnotRaw

/-- The last-port failed contraction uses a physical one-turn
collar with the same scalar-aware product obstruction. -/
theorem caiFuCubeLastFailure_of_actualProbes
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (omega : P.K)
    (hprobes : CaiFuActualCubeProbes P omega)
    (hactual : table ∈ actualBoundaryValues P.palette 3
      (fun _ : Fin 3 => false))
    (index : Fin 3)
    (hnot : ¬ FixedLanguageProductType P
      (caiFuOneTableLanguage
        (caiFuTernaryLastContraction P table
          (caiFuThreeCubeWeightAt omega index)))) :
    CaiFuActualNonproductBinaryQuery P := by
  let weight := caiFuThreeCubeWeightAt omega index
  obtain ⟨scalar, unary, hscalar, hunary, htable⟩ :=
    hprobes weight (caiFuThreeCubeWeightAt_menu omega index)
  have hscaled := caiFuScaledCubeRaw_last
    P table unary scalar weight htable
  have hnotRaw :
      ¬ FixedLanguageProductType P
        (caiFuOneTableLanguage
          (caiFuTernaryLastRawContraction table unary)) := by
    rw [hscaled]
    intro hproduct
    exact hnot ((caiFuOneTableProductType_scale_iff
      P (caiFuTernaryLastContraction P table weight)
      scalar hscalar).mp hproduct)
  exact caiFuLastRawNonproduct_binaryQuery
    P table unary hactual hunary hnotRaw

/-- The all-nine-product Corollary 7.8 branch needs one actual
weighted equality wire at the selected cube-menu weight. -/
theorem caiFuCubeAllProducts_of_actualWires
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (omega : P.K)
    (H : CaiFuThreeProbeCubeHypotheses P table omega
      (caiFuThreeCubeWeightAt omega))
    (hactual : table ∈ actualBoundaryValues P.palette 3
      (fun _ : Fin 3 => false))
    (hwires : CaiFuActualCubeWires P omega) :
    CaiFuActualNonproductBinaryQuery P := by
  obtain ⟨turns, x, y, z, _hx, _hy, _hz,
    hweight, hnonproduct⟩ :=
    caiFuThreeProbe_cubeCor78_weightedBinary
      P table omega H
  let weight := y * z
  obtain ⟨scalar, hscalar, wire, hwire⟩ :=
    hwires weight hweight
  have hrotated :
      caiFuTernaryCyclicTurns turns table ∈
        actualBoundaryValues P.palette 3
          (fun _ : Fin 3 => false) :=
    caiFuTernaryCyclicTurns_actual P table hactual turns
  obtain ⟨gadget, hplane, ⟨cert, hword⟩,
    heval⟩ :=
    (mem_actualBoundaryValues_iff P.palette 3
      (fun _ : Fin 3 => false)
      (caiFuTernaryCyclicTurns turns table)).mp hrotated
  let source : PaletteFormalBoundary P.palette
      (fun _ : Fin 3 => false) :=
    ⟨gadget, hplane, cert, hword⟩
  have hsource :
      source.sourceValue =
        caiFuTernaryCyclicTurns turns table := heval
  let binary : (Fin 2 → Fin 2) → P.K :=
    fun bits => scalar ^ 2 *
      caiFuThreeProbeWeightedCrossedGram
        (caiFuTernaryCyclicTurns turns table)
        weight bits
  have hbinaryActual :
      binary ∈ actualBoundaryValues P.palette 2
        (fun _ : Fin 2 => false) := by
    have h :=
      (caiFuTwoCopyPhysical P.palette
        source source wire wire).sourceValue_mem
    simpa only [hsource,
      caiFuTwoCopyPhysical_weightedValue
        P source wire scalar weight hwire] using h
  have hbinaryNonproduct :
      ¬ FixedLanguageProductType P
        (caiFuOneTableLanguage binary) := by
    intro hproduct
    have hscale : scalar ^ 2 ≠ 0 :=
      pow_ne_zero 2 hscalar
    exact hnonproduct
      ((caiFuOneTableProductType_scale_iff
        P (caiFuThreeProbeWeightedCrossedGram
          (caiFuTernaryCyclicTurns turns table)
          weight) (scalar ^ 2) hscale).mp hproduct)
  refine ⟨binary, hbinaryActual,
    hbinaryNonproduct, ?_⟩
  exact ⟨caiFuBinaryCoreStructuredFiniteQueryOfMem
    P binary 1 (by norm_num)
      (by simpa only [one_mul] using hbinaryActual)⟩

/-- Complete cube-root ternary base under actual positive unary
probes and actual positive weighted equality wires. Named right
unary rows at the square weight are not required. -/
theorem caiFuCubeTernaryBase_of_actualMenu
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (omega : P.K)
    (hpoly : omega ^ 2 + omega + 1 = 0)
    (hactual : table ∈ actualBoundaryValues P.palette 3
      (fun _ : Fin 3 => false))
    (hnot : ¬ FixedLanguageProductType P
      (caiFuOneTableLanguage table))
    (hprobes : CaiFuActualCubeProbes P omega)
    (hwires : CaiFuActualCubeWires P omega) :
    CaiFuActualNonproductBinaryQuery P := by
  by_cases hfirst : ∀ index : Fin 3,
      FixedLanguageProductType P
        (caiFuOneTableLanguage
          (caiFuFirstUnaryContraction table
            (caiFuThreeCubeWeightAt omega index)))
  · by_cases hmiddle : ∀ index : Fin 3,
        FixedLanguageProductType P
          (caiFuOneTableLanguage
            (caiFuTernaryMiddleContraction P table
              (caiFuThreeCubeWeightAt omega index)))
    · by_cases hlast : ∀ index : Fin 3,
          FixedLanguageProductType P
            (caiFuOneTableLanguage
              (caiFuTernaryLastContraction P table
                (caiFuThreeCubeWeightAt omega index)))
      · have H :=
          CaiFuThreeProbeCubeHypotheses.of_three_weights
            P table omega hpoly hnot hfirst hmiddle hlast
        exact caiFuCubeAllProducts_of_actualWires
          P table omega H hactual hwires
      · obtain ⟨index, hfailed⟩ := not_forall.mp hlast
        exact caiFuCubeLastFailure_of_actualProbes
          P table omega hprobes hactual index hfailed
    · obtain ⟨index, hfailed⟩ := not_forall.mp hmiddle
      exact caiFuCubeMiddleFailure_of_actualProbes
        P table omega hprobes hactual index hfailed
  · obtain ⟨index, hfailed⟩ := not_forall.mp hfirst
    exact caiFuCubeFirstFailure_of_actualProbes
      P table omega hprobes hactual index hfailed

end SymPlGH.Bridge
