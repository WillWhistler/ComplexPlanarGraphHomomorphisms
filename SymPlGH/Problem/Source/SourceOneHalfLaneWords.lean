module

public import SymPlGH.Problem.Mixed.MixedEntranceTargetWord
public import SymPlGH.Complexity.Structured.FixedFiniteValueTable

/-!
# Write the original signed half-lane shore words

A fixed source-one slot determines both ordered words. The measured
atlas uses those exact words at the two directed comparison ends.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.TwoSorted.NativeSourceOneRoster

open SymPlGH SymPlGH.Complexity.Structured
open PlanarHom MultiGraph PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing Kasteleyn SymPlGH.TwoSorted.NativeSourceOneRoster.EntranceCompletion SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {source : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  {L : NativeUniformCodeModel R false lc embed} {Q : NativeUniformCodeModel R true rc embed}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData Q}

variable {Kind Slot : Type} [Fintype Kind] [Fintype Slot] {original : Kind → NativeOriginalSegment source}
    {kind : Slot → Kind}
  (roster : NativeSourceOneRoster DL DR one original kind)
variable {n : ℕ} (number : Slot ≃ Fin n)

abbrev Word_sourceOneHalfLaneWords := listBitEncoding boolBitEncoding
abbrev Pair_sourceOneHalfLaneWords := prodBitEncoding Word_sourceOneHalfLaneWords Word_sourceOneHalfLaneWords

/-- The source and target half-lanes of the fixed self-comparison. -/
def sourceOneHalfLaneWords (label : Slot) : List Bool × List Bool :=
  (List.ofFn (roster.encoding label).word,List.ofFn (roster.comparison label label rfl).1.word)

def numberedHalfLaneWords (k : ℕ) : List Bool × List Bool :=
  if h : k < n then sourceOneHalfLaneWords roster (number.symm ⟨k,h⟩) else ([],[])

/-- Read both literal words from the existing fixed slot alphabet. -/
def sourceOneHalfLaneWordsProgram : Program ℕ (List Bool × List Bool) natBitEncoding Pair_sourceOneHalfLaneWords :=
  fixedFiniteValueTableProgram natBitEncoding Pair_sourceOneHalfLaneWords (List.range n) (numberedHalfLaneWords roster number) ([],[])

/-- The half-lane words program writes the half-lane words of each tag. -/
theorem sourceOneHalfLaneWordsProgram_at (tag : Slot) :
    (sourceOneHalfLaneWordsProgram roster number).run (number tag).val = sourceOneHalfLaneWords roster tag := by
  rw [sourceOneHalfLaneWordsProgram,fixedFiniteValueTableProgram_mem _ _ _ _ _ _
    (List.mem_range.mpr (number tag).isLt),numberedHalfLaneWords,dite_eq_left (number tag).isLt]
  rw [Fin.eta,Equiv.symm_apply_apply]

variable {V E H : Type} {G : MultiGraph V (E ⊕ H)} {D : PlaneDrawing G.subdivide}
  (A : ExactRibbonAtlas D)
  (row : ∀ e : E, NumberedRimCapMeasure (A.vertex (Sum.inr (Sum.inl e))).rayAligned.chart
    (outgoingRibbonCap A.strip (Sum.inr (Sum.inl e))))
  (slot : E → Slot) (J : ∀ e, EntranceCompletion DL DR (roster.comparisonState (slot e) (slot e) rfl))

local notation "W" => mixedSignedComparisonWidths roster slot slot (fun _ => rfl)
local notation
    "arity" => fun e : E => (rfl : (roster.comparisonState (slot e) (slot e) rfl).arity = (W) (e, true)+(W) (e, false))
local notation "side" => mixedEntranceRailShore A row (W) J (arity)

/-- The exact counted words are read along the original two directed
half-lanes. The positive measured cap reverses exactly the source's
bent lane order, so no geometric data enters the words. -/
theorem sourceOneHalfLaneWordsProgram_placed (e : E)
    (orient : (row e).reverseCap = (A.row (.inr (.inl e))).reverseCap) :
    let read := (sourceOneHalfLaneWordsProgram roster number).run (number (slot e)).val
    read.1.length = (W) (e,false) ∧ read.2.length = (W) (e,true) ∧
      (∀ i : Fin ((W) (e,false)), read.1[i.val]? = some ((side) (.inl (.inl ⟨(e,false),i⟩)))) ∧
      (∀ i : Fin ((W) (e,true)), read.2[i.val]? = some ((side) (.inl (.inl ⟨(e,true),i⟩)))) := by
  intro read
  dsimp only [read]
  rw [sourceOneHalfLaneWordsProgram_at]
  refine ⟨List.length_ofFn,List.length_ofFn,?_,?_⟩
  · intro i
    change (List.ofFn (roster.encoding (slot e)).word)[i.val]? = _
    have within : i.val < (roster.encoding (slot e)).arity := i.isLt
    rw [List.getElem?_ofFn,dite_eq_left within]
    exact congrArg some (mixedEntranceRailShore_signedSource A row roster slot slot (fun _ => rfl) J e orient i).symm
  · intro i
    change (List.ofFn (roster.comparison (slot e) (slot e) rfl).1.word)[i.val]? = _
    have within : i.val < (roster.comparison (slot e) (slot e) rfl).1.arity := i.isLt
    rw [List.getElem?_ofFn,dite_eq_left within]
    exact congrArg some (mixedEntranceRailShore_signedTarget A row roster slot slot (fun _ => rfl) J e orient i).symm

end SymPlGH.TwoSorted.NativeSourceOneRoster
