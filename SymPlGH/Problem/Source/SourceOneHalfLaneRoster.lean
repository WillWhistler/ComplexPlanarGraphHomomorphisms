module

public import SymPlGH.Problem.Source.SourceOneHalfLaneWords
public import SymPlGH.Problem.Entrance.EntranceHalfLaneNumbering

/-!
# Write the original shore words in directed comparison order

Both signed labels of an original edge are read once at their own
rank. The measured widths and shores certify exactly those columns.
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

abbrev N_sourceOneHalfLaneRoster := natBitEncoding
abbrev LabelPair := prodBitEncoding N_sourceOneHalfLaneRoster N_sourceOneHalfLaneRoster
abbrev SourceOneHalfLaneRoster.WordPair := entranceHalfLaneShorePairBits
open SourceOneHalfLaneRoster
abbrev WordPairs := listBitEncoding WordPair

def signedPairWordsProgram :
    Program (ℕ × ℕ) (List (List Bool × List Bool)) LabelPair WordPairs :=
  let select := sourceOneHalfLaneWordsProgram roster number
  listFixedPrograms LabelPair WordPair [select.comp (projectFirst N_sourceOneHalfLaneRoster N_sourceOneHalfLaneRoster),select.comp (projectSecond N_sourceOneHalfLaneRoster N_sourceOneHalfLaneRoster)]

/-- Each entered pair of original directed labels emits the two
fixed words of each comparison, in false-then-true order. -/
def sourceOneHalfLaneRosterProgram :
    Program (List (ℕ × ℕ)) (List (List Bool × List Bool)) (listBitEncoding LabelPair) WordPairs :=
  (flattenFramedList WordPair).comp (mapFramedList (signedPairWordsProgram roster number))

/-- The half-lane roster writes both shore words for each key. -/
theorem sourceOneHalfLaneRosterProgram_run (keys : List (ℕ × ℕ)) :
    (sourceOneHalfLaneRosterProgram roster number).run keys =
      (keys.map (fun k => [(sourceOneHalfLaneWordsProgram roster number).run k.1,
        (sourceOneHalfLaneWordsProgram roster number).run k.2])).flatten := by
  simp only [sourceOneHalfLaneRosterProgram,Program.comp_run,flattenFramedList_run,mapFramedList_run]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro k _
  simp only [signedPairWordsProgram,listFixedPrograms_run,List.map_cons,List.map_nil,Program.comp_run,
    projectFirst_run,projectSecond_run]

/-- The literal two directed entries of each square occupy
consecutive positions in the original comparison order. -/
theorem ofFn_originalDirectedPairs {S X : Type} {ns : ℕ}
    (square : Fin ns ≃ S) (f : S × Bool → X) :
    (List.ofFn (fun i => [f (square i,false),f (square i,true)])).flatten =
      List.ofFn (f ∘ (finProdFinEquiv.symm.trans (square.prodCongr finTwoEquiv))) := by
  rw [List.ofFn_mul]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  have atIndex (j : Fin 2) (fits : i.val*2+j.val < ns*2) :
      (f ∘ (finProdFinEquiv.symm.trans (square.prodCongr finTwoEquiv))) ⟨i.val*2+j.val,fits⟩ =
        f (square i,finTwoEquiv j) := by
    have atRow : (⟨i.val*2+j.val,fits⟩ : Fin (ns*2)) = finProdFinEquiv (i,j) := by
      apply Fin.ext
      rw [finProdFinEquiv_apply_val]
      change i.val*2+j.val = j.val+2*i.val
      omega
    rw [atRow]
    change f ((square.prodCongr finTwoEquiv) (finProdFinEquiv.symm (finProdFinEquiv (i,j)))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  simp only [atIndex]
  rfl

variable {V S H : Type} {G : MultiGraph V ((S × Bool) ⊕ H)} {D : PlaneDrawing G.subdivide}
  (A : ExactRibbonAtlas D)
  (row : ∀ e : S × Bool, NumberedRimCapMeasure (A.vertex (Sum.inr (Sum.inl e))).rayAligned.chart
    (outgoingRibbonCap A.strip (Sum.inr (Sum.inl e))))
  (slot : S × Bool → Slot) (J : ∀ e, EntranceCompletion DL DR (roster.comparisonState (slot e) (slot e) rfl))

local notation "W" => mixedSignedComparisonWidths roster slot slot (fun _ => rfl)
local notation "arity" => fun e : S × Bool => (rfl : (roster.comparisonState (slot e) (slot e) rfl).arity = (W) (e,true)+(W) (e,false))
local notation "side" => fun p : EntranceFineLane (W) => mixedEntranceRailShore A row (W) J (arity) (.inl (.inl p))

/-- The global costed word writer uses the actual directed atlas
columns, including each original lane and its physical shore. -/
theorem sourceOneHalfLaneRosterProgram_placed {ns : ℕ} (square : Fin ns ≃ S)
    (orient : ∀ e, (row e).reverseCap = (A.row (.inr (.inl e))).reverseCap) :
    (sourceOneHalfLaneRosterProgram roster number).run
        (List.ofFn (fun i => ((number (slot (square i,false))).val,(number (slot (square i,true))).val))) =
      entranceHalfLaneWordRows (finProdFinEquiv.symm.trans (square.prodCongr finTwoEquiv)) (side) := by
  rw [sourceOneHalfLaneRosterProgram_run,List.map_ofFn]
  let read (e : S × Bool) := (sourceOneHalfLaneWordsProgram roster number).run (number (slot e)).val
  change (List.ofFn (fun i => [read (square i,false),read (square i,true)])).flatten = _
  rw [ofFn_originalDirectedPairs]
  unfold entranceHalfLaneWordRows
  apply congrArg List.ofFn
  funext i
  let e := (finProdFinEquiv.symm.trans (square.prodCongr finTwoEquiv)) i
  have exact := sourceOneHalfLaneWordsProgram_placed roster number A row slot J e (orient e)
  change read e = (List.ofFn (fun j : Fin ((W) (e,false)) => (side) ⟨(e,false),j⟩),
    List.ofFn (fun j : Fin ((W) (e,true)) => (side) ⟨(e,true),j⟩))
  refine Prod.ext ?_ ?_
  · apply List.ext_getElem
    · rw [List.length_ofFn]
      exact exact.1
    · intro n l r
      let j : Fin ((W) (e,false)) := ⟨n,by simpa only [List.length_ofFn] using r⟩
      have value := exact.2.2.1 j
      change (read e).1[n]? = some ((side) ⟨(e,false),j⟩) at value
      rw [List.getElem?_eq_getElem l] at value
      simpa only [List.getElem_ofFn] using Option.some.inj value
  · apply List.ext_getElem
    · rw [List.length_ofFn]
      exact exact.2.1
    · intro n l r
      let j : Fin ((W) (e,true)) := ⟨n,by simpa only [List.length_ofFn] using r⟩
      have value := exact.2.2.2 j
      change (read e).2[n]? = some ((side) ⟨(e,true),j⟩) at value
      rw [List.getElem?_eq_getElem l] at value
      simpa only [List.getElem_ofFn] using Option.some.inj value

end SymPlGH.TwoSorted.NativeSourceOneRoster
