module

public import SymPlGH.Core.Checkerboard.CheckerboardEncoderConjugationSquare
public import SymPlGH.Core.DoubleHadamardNeutralPassage
public import SymPlGH.Problem.Marked.MarkedCheckerboardEncoder
public import SymPlGH.Problem.Marked.MarkedBendTail
public import SymPlGH.Problem.Marked.MarkedOutputSplice
public import SymPlGH.Problem.Marked.MarkedOperatorAssociator

/-!
# A complete encoder inside an original marked wrapper

Bend the carrier input of the actual passage. Then splice
the encoder into its singleton control output. The other
two intervals are the original carrier and its reversed
dual, with their original supported charts.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Classical Kronecker

variable {l r : ℕ} {P : Presentation l r} {I : Type} [Fintype I] [DecidableEq I]

local notation "Colour" => Fin l ⊕ Fin r
local notation "site[" s "]" => (fun _ : Fin 1 => s)
local notation "zeroSite" => (0 : Fin 1 → _)

/-- The chart, source cube and original one-shore passage of the
carrier enclosing an encoder. -/
structure MarkedCheckerboardWrapper (R : ResiduePalette P) (side : Bool)
    (colour : I ↪ Colour) (embed : P.field.K →+* ℂ) (H₀ H₁ : Matrix I I ℂ) where
  arity : ℕ
  word : Fin arity → Bool
  currents : Fin arity → R.PortCurrent
  States : Type
  [statesFinite : Fintype States]
  [statesDecidable : DecidableEq States]
  Pins : Type
  [pinsFinite : Fintype Pins]
  pins : Pins ↪ (Fin arity → Colour)
  completePins : ∀ t, (∀ i, shoreSide (t i) = word i) → t ∈ Set.range pins
  chart : Matrix Pins States ℂ
  isometry : chartᴴ * chart = 1
  own : Matrix (States × I) (I × States) ℂ
  opposite : Matrix (States × I) (I × States) ℂ
  ownBlocks : CheckerboardBlockProjections own
  oppositeBlocks : CheckerboardBlockProjections opposite
  cube : successiveCablePassage opposite own *
      (checkerboardSourceCrossing H₀ ⊗ₖ (1 : Matrix States States ℂ)) =
    ((1 : Matrix States States ℂ) ⊗ₖ checkerboardSourceCrossing H₁) *
      successiveCablePassage own opposite
  passage : MarkedRectangularOperator R (Fin.append site[side] word)
    (Fin.append word site[side]) (Fin.append zeroSite currents) (Fin.append currents zeroSite)
  passageScale : P.field.Kˣ
  passageRead : (passage.table.submatrix (returnAppendPins pins (singleHostNumbering colour))
      (returnAppendPins (singleHostNumbering colour) pins)).map embed =
    embed (passageScale : P.field.K) • transportCodePassage chart own

attribute [instance] MarkedCheckerboardWrapper.statesFinite MarkedCheckerboardWrapper.statesDecidable
  MarkedCheckerboardWrapper.pinsFinite

namespace MarkedCheckerboardWrapper

variable {R : ResiduePalette P} {side : Bool} {colour : I ↪ (Fin l ⊕ Fin r)}
    {embed : P.field.K →+* ℂ} {H₀ H₁ : Matrix I I ℂ}
    (W : MarkedCheckerboardWrapper R side colour embed H₀ H₁)
    (A : MarkedCheckerboardEncoder R side colour embed H₁)

local notation "pin" => singleHostNumbering colour

/-- The same packet assignments in the order of the bent interval. -/
def dualPins : W.Pins ↪ (Fin W.arity → Colour) where
  toFun p := W.pins p ∘ Fin.rev
  inj' p q same := W.pins.injective (funext fun j => by
    simpa only [Function.comp_apply,Fin.rev_rev] using congrFun same j.rev)

/-- Every pin assignment whose shores follow the reversed wrapper word is a dual pin of the
    wrapper. -/
theorem dualPins_complete (t : Fin W.arity → Colour)
    (typed : ∀ j, shoreSide (t j) = (W.word ∘ Fin.rev) j) :
    t ∈ Set.range W.dualPins := by
  obtain ⟨p,read⟩ := W.completePins (t ∘ Fin.rev) (fun j => by
    simpa only [Function.comp_apply,Fin.rev_rev] using typed j.rev)
  refine ⟨p,funext fun j => ?_⟩
  change W.pins p j.rev = t j
  simpa only [Function.comp_apply,Fin.rev_rev] using congrFun read j.rev

/-- The actual bend and single-site splice retain both outer words. -/
def wrapOperator : MarkedRectangularOperator R site[side]
    (Fin.append W.word (Fin.append A.word (W.word ∘ Fin.rev))) 0
    (Fin.append W.currents (Fin.append A.currents (fun j => -W.currents j.rev))) :=
  W.passage.bendTail.associateOutputRight.spliceOutput A.placed

private theorem table_wrapOperator (p u : W.Pins) (v : A.Pins) (i : I) :
    (W.wrapOperator A).table (Fin.append (W.pins p) (Fin.append (A.pins v) (W.dualPins u))) (pin i) =
      ∑ z : Colour,
        W.passage.table (Fin.append (W.pins p) (fun _ => z)) (Fin.append (pin i) (W.pins u)) *
          A.placed.table (A.pins v) (fun _ => z) := by
  rw [wrapOperator,table_spliceOutput]
  apply Finset.sum_congr rfl
  intro z _
  rw [table_associateOutputRight]
  change W.passage.bendTail.table
    (Fin.append (Fin.append (W.pins p) (fun _ => z)) (W.pins u ∘ Fin.rev)) (pin i) * _ = _
  rw [table_bendTail]

omit [DecidableEq I] in
private theorem wrap_chart_entry
    {X Y U V : Type} [Fintype X] [Fintype Y]
    (J : Matrix U X ℂ) (K : Matrix V Y ℂ) (L : Matrix (X × I) (I × X) ℂ) (E : Matrix Y I ℂ)
    (p u : U) (v : V) (i : I) :
    (∑ z, (J * passageBlock L z i * Jᴴ) p u * (K * E) v z) =
      ((J ⊗ₖ (K ⊗ₖ J.map (starRingEnd ℂ))) * checkerboardConjugatedEncoder L E) (p,v,u) i := by
  let term (z : I) (x : X) (y : Y) (k : X) :=
    J p x * K v y * star (J u k) * (passageBlock L z i x k * E y z)
  calc
    _ = ∑ z, ∑ k, ∑ y, ∑ x, term z x y k := by
      apply Finset.sum_congr rfl
      intro z _
      simp only [Matrix.mul_apply,Matrix.conjTranspose_apply]
      rw [Finset.sum_mul]
      simp only [Finset.sum_mul,Finset.mul_sum,term]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro y _
      exact Finset.sum_congr rfl (fun x _ => by ring)
    _ = ∑ z, ∑ x, ∑ y, ∑ k, term z x y k := by
      apply Finset.sum_congr rfl
      intro z _
      calc
        _ = ∑ k, ∑ x, ∑ y, term z x y k :=
          Finset.sum_congr rfl (fun k _ => Finset.sum_comm)
        _ = ∑ x, ∑ k, ∑ y, term z x y k := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl (fun x _ => Finset.sum_comm)
    _ = ∑ x, ∑ y, ∑ k, ∑ z, term z x y k := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun y _ => Finset.sum_comm)
    _ = _ := by
      simp only [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.kronecker_apply,Matrix.map_apply,
        starRingEnd_apply,checkerboardConjugatedEncoder,Matrix.of_apply,Finset.mul_sum,term]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun z _ => by ring

theorem table_map_wrapOperator
    (control : CheckerboardEncoderControl R side colour embed) :
    ((W.wrapOperator A).table.submatrix (returnAppendPins W.pins (returnAppendPins A.pins W.dualPins)) pin).map embed =
      embed ((W.passageScale : P.field.K) * (A.scale : P.field.K)) •
        ((W.chart ⊗ₖ (A.chart ⊗ₖ W.chart.map (starRingEnd ℂ))) * checkerboardConjugatedEncoder W.own A.map) := by
  ext ⟨p,v,u⟩ i
  change embed ((W.wrapOperator A).table
    (Fin.append (W.pins p) (Fin.append (A.pins v) (W.dualPins u))) (pin i)) = _
  rw [W.table_wrapOperator A]
  let term (z : Colour) :=
    W.passage.table (Fin.append (W.pins p) (fun _ => z)) (Fin.append (pin i) (W.pins u)) *
      A.placed.table (A.pins v) (fun _ => z)
  have restricted : (∑ z ∈ Finset.univ.map colour, term z) = ∑ z, term z := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro z _ absent
    have wrong : ¬ ∀ j, shoreSide ((Fin.append (W.pins p) (fun _ : Fin 1 => z)) j) =
        Fin.append W.word site[side] j := by
      intro typed
      have fit : shoreSide z = side := by
        simpa only [Fin.append_right] using typed (Fin.natAdd W.arity (0 : Fin 1))
      obtain ⟨k,rfl⟩ := control.complete z fit
      exact absent (Finset.mem_map.mpr ⟨k,Finset.mem_univ _,rfl⟩)
    simp only [term,W.passage.table_eq_zero_of_wrong_output _ _ wrong,zero_mul]
  have readPass (z : I) :
      embed (W.passage.table (Fin.append (W.pins p) (pin z)) (Fin.append (pin i) (W.pins u))) =
        embed (W.passageScale : P.field.K) * (W.chart * passageBlock W.own z i * W.chartᴴ) p u := by
    have read := congrFun (congrFun W.passageRead (p,z)) (i,u)
    change embed (W.passage.table (Fin.append (W.pins p) (pin z)) (Fin.append (pin i) (W.pins u))) =
      embed (W.passageScale : P.field.K) * passageBlock (transportCodePassage W.chart W.own) z i p u at read
    rwa [transportCodePassage_block] at read
  have readEncoder (z : I) : embed (A.placed.table (A.pins v) (pin z)) =
      embed (A.scale : P.field.K) * (A.chart * A.map) v z :=
    congrFun (congrFun A.read v) z
  change embed (∑ z, term z) = _
  rw [← restricted,Finset.sum_map,map_sum]
  calc
    _ = (embed (W.passageScale : P.field.K) * embed (A.scale : P.field.K)) *
        (∑ z, (W.chart * passageBlock W.own z i * W.chartᴴ) p u * (A.chart * A.map) v z) := by
      simp only [term,map_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      change embed (W.passage.table (Fin.append (W.pins p) (pin z)) (Fin.append (pin i) (W.pins u))) *
        embed (A.placed.table (A.pins v) (pin z)) = _
      rw [readPass,readEncoder]
      ring
    _ = _ := by
      rw [wrap_chart_entry,← map_mul]
      rfl

/-- Rebase the complete encoder by wrapping it with the actual
carrier and its genuine dual. -/
def wrap (control : CheckerboardEncoderControl R side colour embed) :
    MarkedCheckerboardEncoder R side colour embed H₀ where
  arity := W.arity + (A.arity + W.arity)
  word := Fin.append W.word (Fin.append A.word (W.word ∘ Fin.rev))
  currents := Fin.append W.currents (Fin.append A.currents (fun j => -W.currents j.rev))
  States := W.States × (A.States × W.States)
  statesFinite := inferInstance
  statesDecidable := inferInstance
  Pins := W.Pins × (A.Pins × W.Pins)
  pinsFinite := inferInstance
  pins := returnAppendPins W.pins (returnAppendPins A.pins W.dualPins)
  completePins := returnAppendPins_complete _ _ W.completePins
    (returnAppendPins_complete _ _ A.completePins W.dualPins_complete)
  chart := W.chart ⊗ₖ (A.chart ⊗ₖ W.chart.map (starRingEnd ℂ))
  isometry := by
    have dual : (W.chart.map (starRingEnd ℂ))ᴴ * W.chart.map (starRingEnd ℂ) = 1 := by
      rw [← Matrix.conjTranspose_map (starRingEnd ℂ) (fun _ => rfl),← Matrix.map_mul,
        W.isometry,Matrix.map_one]
      · exact map_zero (starRingEnd ℂ)
      · exact map_one (starRingEnd ℂ)
    simp only [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,W.isometry,A.isometry,dual,
      Matrix.one_kronecker_one]
  map := checkerboardConjugatedEncoder W.own A.map
  own := checkerboardConjugatedPassage W.own A.own
  opposite := checkerboardConjugatedPassage W.opposite A.opposite
  completeEncoder := A.completeEncoder.conjugated W.opposite W.own W.ownBlocks W.oppositeBlocks W.cube
  placed := W.wrapOperator A
  scale := W.passageScale * A.scale
  read := W.table_map_wrapOperator A control

end MarkedCheckerboardWrapper
end SymPlGH.TwoSorted
