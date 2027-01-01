module

public import SymPlGH.Paper.Section15DualLegPlaceLaws
public import SymPlGH.Paper.Section15DualLegShoreCharts
public import SymPlGH.Paper.Section15StepsLiftsTraces
public import SymPlGH.Paper.Section15StepsLiftsCap
public import SymPlGH.Paper.Section15StepsShoreChartsBridge

/-!
# Lemma 15.17(a): the laws of the legs at a place hold for the shore and for the dual leg

The laws of the legs at a place (`LegPlaceLaws`) hold at the charts of the shore (`LegPlaceLaws.shore`) and at the
charts of the shore with the dual leg in the place of the leg (`LegPlaceLaws.dualLeg`, Lemma 15.17(a), `J′`;
Lemma 15.68). At the dual leg every place of a list is full because it is so on both legs of the shore; the cap
`ev` of the dual leg has `ev ev^* = m` by the traces of the blocks of the passages through the leg `V` of the shore;
the cap of `Vᵛ V` of the dual leg is the cap of `V Vᵛ` of the shore and conversely; and the strings of the dual leg
are realisable letter by letter.

* `placesFull_legM_trace`, `placesFull_legH_trace`: the traces of the legs against the basis, from the fullness of
  the places;
* `LegPlaceLaws.shore`, `LegPlaceLaws.dualLeg`.

Paper: Lemma 15.17(a); Lemma 15.40; Lemma 15.43(ii); Lemma 15.68.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Typed SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Traces

variable {l r : ℕ} {Pr : Presentation l r} {R : ResiduePalette Pr} {F : CodeFamily Bool} {q : ℕ}
  {K : KindCharts R F q} {N : ℕ} {sort : Fin N → Bool} {pc : F.Tup sort → ℂ} {m : ℂ}

/-- **The leg `M` against the right action**, when every place of a list is full: `Tr(l(p_c) r(e)) = m`. -/
theorem placesFull_legM_trace (h : placesFull_statement K sort pc m) (e : F.Tup sort) :
    (legMs (q := q) sort pc * adjRight F sort (K.strCarrier [true]) (Pi.single e 1)).trace = m := by
  rw [legMs, trace_single, (h true _).1, trace_listLeft_single, mul_one]

/-- **The leg `H` against the left action**, when every place of a list is full: `Tr(l(e) r(p_c)) = m`. -/
theorem placesFull_legH_trace (h : placesFull_statement K sort pc m) (e : F.Tup sort) :
    (adjLeft (Y := strType q [false]) F sort (Pi.single e 1) * legHs K sort pc).trace = m := by
  rw [legHs, Matrix.trace_mul_comm, trace_single', (h false _).2, trace_listLeft_single, mul_one]

end Traces

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) {N : ℕ} (sort : Fin (N + 1) → Bool)

include xfer roots conj keep positive in
/-- **The laws of the legs at a place hold at the charts of the shore.** -/
theorem LegPlaceLaws.shore {pc : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc) :
    LegPlaceLaws (shoreKindCharts M) sort pc := by
  have hpc' := hpc
  obtain ⟨lnum, rnum, hln, hrn, a, b, ha, hb, rfl⟩ := hpc'
  have fa := shore_flipsL M hln ha
  have fb := shore_flipsR M hrn hb
  have hfull := placesFull_shore M sort lnum rnum hln hrn a b ha hb
  have hcap := capRealisable (M := M) sort hl hr xfer positive (Nat.pos_of_ne_zero (NeZero.ne period)) conj keep
  refine
    { isPlace := hpc
      placesFull := hfull
      legCap_gram := ?_
      legMs_idem := adjLeft_place_idem sort fa fb
      legMs_herm := adjLeft_place_herm sort fa fb
      legHs_idem := adjRight_place_idem sort _ fa fb
      legHs_herm := adjRight_place_herm sort _ fa fb
      legM_trace := placesFull_legM_trace hfull
      legH_trace := placesFull_legH_trace hfull
      legCap_hom := Section15Steps.legCap_hom M
      legCap'_hom := Section15Steps.legCap'_hom M
      returning_realisable := kindList_returning_realisable M xfer roots conj keep sort positive hpc
      cap_realisable := hcap
      legMs_realisable := Section15Steps.legMs_realisable M xfer roots conj keep sort positive hpc
      legHs_realisable := Section15Steps.legHs_realisable M xfer roots conj keep sort positive hpc
      strConcat_realisable := kindList_strConcat_realisable M xfer roots conj keep sort positive
      concat_one_realisable := kindList_concat_one_realisable M xfer roots conj keep sort positive
      concat_realisable_one := kindList_concat_realisable_one M xfer roots conj keep sort positive
      strCarrier_pass_mem_side := Section15Steps.strCarrier_pass_mem_side M xfer C positive
      legString_wire := Section15Steps.legString_wire (M := M) C positive
      listChart_one_realisable := kindList_one_realisable M xfer sort
      unit_realisable := kindList_unit_realisable M xfer roots sort
      place_actions_realisable := fun Pc H hH pass =>
        kindList_place_actions_realisable M xfer roots sort conj keep hpc Pc H hH pass }
  rw [(legCap_gram_shore M sort lnum rnum hln hrn a b ha hb).1]
  push_cast
  rfl

include xfer roots conj keep positive in
/-- **The laws of the legs at a place hold at the charts of the shore with the dual leg in the place of the leg**
(Lemma 15.17(a), `J′`; Lemma 15.68). -/
theorem LegPlaceLaws.dualLeg {pc : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc) :
    LegPlaceLaws (dualLegCharts M) sort pc := by
  have hpc' := hpc
  obtain ⟨lnum, rnum, hln, hrn, a, b, ha, hb, rfl⟩ := hpc'
  have fa := shore_flipsL M hln ha
  have fb := shore_flipsR M hrn hb
  have hfull0 := placesFull_shore M sort lnum rnum hln hrn a b ha hb
  have hfull : placesFull_statement (dualLegCharts M) sort
      (place (shoreFamily M) sort lnum rnum a b)
      ((pair.rightSupport.card : ℂ) * pair.leftSupport.card * (q : ℂ)⁻¹) := fun c k => hfull0 (!c) k
  have hB := (shore_blockTraces M (sort lnum) (sort rnum) hln hrn a b ha hb true).2
  have hwire := Section15Steps.legString_wire (M := M) C positive
  have hmem := Section15Steps.strCarrier_pass_mem_side M xfer C positive
  refine
    { isPlace := hpc
      placesFull := hfull
      legCap_gram := Section15Steps.legCap_gram (K := dualLegCharts M) sort _ (adjRight_place_herm sort _ fa fb)
        (adjRight_place_idem sort _ fa fb) (adjLeft_place_herm sort fa fb) (adjLeft_place_idem sort fa fb)
        (place_central sort fa fb) _ (ptrR_adjRight_place sort _ lnum rnum a b _ hB)
      legMs_idem := adjLeft_place_idem sort fa fb
      legMs_herm := adjLeft_place_herm sort fa fb
      legHs_idem := adjRight_place_idem sort _ fa fb
      legHs_herm := adjRight_place_herm sort _ fa fb
      legM_trace := placesFull_legM_trace hfull
      legH_trace := placesFull_legH_trace hfull
      legCap_hom := Section15Steps.legCap'_hom M
      legCap'_hom := Section15Steps.legCap_hom M
      returning_realisable := kindList_returning_realisableK' M xfer roots conj keep sort positive hpc
      cap_realisable := capRealisableK' M sort hl hr xfer positive (Nat.pos_of_ne_zero (NeZero.ne period)) conj keep
      legMs_realisable :=
        (kindList_place_actions_realisable M xfer roots sort conj keep hpc ((shoreKindCharts M).strCarrier [false])
          ((shoreKindCharts M).legString [false]) (hwire [false]) (fun s => hmem s [false])).1
      legHs_realisable :=
        (kindList_place_actions_realisable M xfer roots sort conj keep hpc ((shoreKindCharts M).strCarrier [true])
          ((shoreKindCharts M).legString [true]) (hwire [true]) (fun s => hmem s [true])).2
      strConcat_realisable := kindList_strConcat_realisableK' M xfer roots conj keep sort positive
      concat_one_realisable := kindList_concat_one_realisableK' M xfer roots conj keep sort positive
      concat_realisable_one := kindList_concat_realisable_oneK' M xfer roots conj keep sort positive
      strCarrier_pass_mem_side := strCarrier_pass_mem_sideK' M xfer C positive
      legString_wire := legString_wireK' M C positive
      listChart_one_realisable := kindList_one_realisable M xfer sort
      unit_realisable := kindList_unit_realisable M xfer roots sort
      place_actions_realisable := fun Pc H hH pass =>
        kindList_place_actions_realisable M xfer roots sort conj keep hpc Pc H hH pass }

end SymPlGH.Paper.Section15Steps
