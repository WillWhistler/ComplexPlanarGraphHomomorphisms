module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualIndicatorDescent
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuLemma48SelectedFibreEquiv
public import SymPlGH.Problem.Binary.BinaryAffineChartFibre

/-!
# Signed readout in the explicit affine support coordinates

The ordered planar parity contraction has one term per supported
source word in the selected fibre. Dressing a selected subset of
the remaining free ports implements the claimed linear character.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core SymPlGH.Core.CaiFu
  SymPlGH.Diagram.OrderedGadget
open SymPlGH.GHStatement (BinaryAffineCoordinateChart)

noncomputable section
open scoped Classical

/-- The physical ports for a linear character on the free tail. -/
def caiFuSignedTailPorts
    {K : Type} [Field K] {f : SymPlGH.Statement.Signature K 2}
    (chart : BinaryAffineCoordinateChart f) (k : ℕ) (width : chart.dimension = k + 1)
    (weights : Fin k → ZMod 2) : List (Fin f.arity) :=
  (Finset.univ.filter fun i : Fin k => weights i = 1).toList.map
    (fun i => chart.ports (Fin.cast width.symm i.succ))

private theorem sign_as_selected_bit (P : Presentation 2) (value : ZMod 2) :
    presentationComplexEmbedding P (caiFuRightPortSign (if value = 0 then 0 else 1) : P.K) =
      booleanSign value := by
  by_cases zero : value = 0 <;>
    simp [zero, caiFuRightPortSign, booleanSign]

private theorem complexBooleanSign_prod {I : Type*} (indices : Finset I) (value : I → ZMod 2) :
    (∏ i ∈ indices, booleanSign (K := ℂ) (value i)) = booleanSign (∑ i ∈ indices, value i) := by
  classical
  induction indices using Finset.induction_on with
  | empty => simp [booleanSign]
  | @insert i rest fresh ih =>
    rw [Finset.prod_insert fresh, Finset.sum_insert fresh, booleanSign_add, ih]

/-- The source-field signed parity readout, after embedding its
answer for comparison, is the exact free-coordinate sign sum. -/
theorem caiFuActualSignedEvenVacuumAt_chart_value
    (P : Presentation 2) (n k : ℕ)
    (source : PaletteFormalBoundary P.palette (fun _ : Fin (n + 1) => false))
    (chart : BinaryAffineCoordinateChart (caiFuComplexBoundarySignature P source))
    (width : chart.dimension = k + 1)
    (resources : CaiFuActualLowParityResources P.palette)
    (rightSign : PaletteFormalBoundary P.palette (fun _ : Fin 2 => false))
    (caps : ActualEqualityCaps P.palette)
    (wire : PaletteFormalBoundary P.palette (fun _ : Fin 2 => false))
    (wireValue : ∀ a b : Fin 2, wire.sourceValue ![a,b] = if a = b then 1 else 0)
    (signScale : P.K)
    (signValue : ∀ a b : Fin 2, rightSign.sourceValue ![a,b] =
      if a = b then (if a = 0 then signScale else -signScale) else 0)
    (even : ∀ word, booleanHammingWeight word % 2 ≠ 0 → source.sourceValue word = 0)
    (exponent : (Fin chart.dimension → ZMod 2) → ZMod 2)
    (scale : ℂ)
    (signed : ∀ x, (caiFuComplexBoundarySignature P source).table (chart.word x) =
      scale * booleanSign (exponent x))
    (weights : Fin k → ZMod 2) (bit : Fin 2) :
    let ports := caiFuSignedTailPorts chart k width weights
    let cap := caiFuActualSignedEvenVacuumAt n (chart.ports (Fin.cast width.symm 0))
      source resources rightSign caps wire wireValue ports
    presentationComplexEmbedding P (cap.sourceValue ![bit,bit]) =
      (presentationComplexEmbedding P signScale) ^ ports.length * scale *
        ∑ x : Fin k → ZMod 2, booleanSign (K := ℂ)
          (exponent (fun i => @Fin.cons k (fun _ => ZMod 2)
            (if bit = 0 then 0 else 1) x (Fin.cast width i)) + ∑ i, weights i * x i) := by
  rcases chart with ⟨d, ports, lift, selected, support⟩
  dsimp at width
  subst d
  let chart : BinaryAffineCoordinateChart (caiFuComplexBoundarySignature P source) :=
    ⟨k + 1, ports, lift, selected, support⟩
  let slots := caiFuSignedTailPorts chart k rfl weights
  let b : ZMod 2 := if bit = 0 then 0 else 1
  let emb := presentationComplexEmbedding P
  let cap := caiFuActualSignedEvenVacuumAt n (ports 0) source resources rightSign caps wire wireValue slots
  change emb (cap.sourceValue ![bit,bit]) = (emb signScale) ^ slots.length * scale *
    ∑ x : Fin k → ZMod 2,
      booleanSign (K := ℂ) (exponent (Fin.cons b x) + ∑ i, weights i * x i)
  let weighted (word : Fin (n + 1) → Fin 2) : ℂ :=
    emb ((slots.map (fun port => caiFuRightPortSign (word port))).prod * source.sourceValue word)
  have exactSource := caiFuActualSignedEvenVacuumAt_diagonal_fibre n (ports 0) source resources
    rightSign caps wire wireValue signScale signValue slots even bit bit
  rw [ite_eq_left rfl] at exactSource
  change cap.sourceValue ![bit,bit] = _ at exactSource
  rw [exactSource, map_mul, map_pow, map_sum]
  change (emb signScale) ^ slots.length *
      (∑ word : {word : Fin (n + 1) → Fin 2 // word (ports 0) = bit}, weighted word.val) = _
  have off (word : Fin (n + 1) → Fin 2)
      (zero : (caiFuComplexBoundarySignature P source).table word = 0) : weighted word = 0 := by
    change emb (source.sourceValue word) = 0 at zero
    simp [weighted, map_mul, zero]
  have fibre := chart.sum_firstFibre k rfl bit weighted off
  change (∑ word : {word : Fin (n + 1) → Fin 2 // word (ports 0) = bit}, weighted word.val) =
    (∑ x : Fin k → ZMod 2, weighted (chart.word (Fin.cons b x))) at fibre
  rw [fibre, mul_assoc]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  let indices := Finset.univ.filter (fun j : Fin k => weights j = 1)
  have signProduct : emb ((slots.map (fun port =>
        caiFuRightPortSign (chart.word (Fin.cons b x) port))).prod) =
      booleanSign (∑ i, weights i * x i) := by
    have pointwise (i : Fin k) :
        emb (caiFuRightPortSign (chart.word (Fin.cons b x) (ports i.succ))) =
          booleanSign (K := ℂ) (x i) := by
      change emb (caiFuRightPortSign (chart.word (Fin.cons b x) (chart.ports i.succ))) = _
      rw [chart.word_apply_port, Fin.cons_succ]
      exact sign_as_selected_bit P (x i)
    have weightedSum : (∑ i ∈ indices, x i) = ∑ i, weights i * x i := by
      rw [show indices = Finset.univ.filter (fun i => weights i = 1) from rfl, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      have binary : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
      rcases binary (weights i) with h | h <;> simp [h]
    change emb (((indices.toList.map (fun i => ports i.succ)).map
      (fun port => caiFuRightPortSign (chart.word (Fin.cons b x) port))).prod) = _
    rw [List.map_map, map_list_prod, List.map_map, Finset.prod_map_toList]
    change (∏ i ∈ indices, emb (caiFuRightPortSign (chart.word (Fin.cons b x) (ports i.succ)))) = _
    simp only [pointwise, complexBooleanSign_prod, weightedSum]
  have sourceValue : emb (source.sourceValue (chart.word (Fin.cons b x))) =
      scale * booleanSign (exponent (Fin.cons b x)) := signed _
  change emb ((slots.map (fun port =>
    caiFuRightPortSign (chart.word (Fin.cons b x) port))).prod *
      source.sourceValue (chart.word (Fin.cons b x))) = _
  rw [map_mul, signProduct, sourceValue, booleanSign_add]
  ring

end

end SymPlGH.Bridge
