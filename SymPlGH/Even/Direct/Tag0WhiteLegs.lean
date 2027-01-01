module

public import SymPlGH.Even.Direct.Tag1WhiteLegs
public import SymPlGH.Even.Direct.Tag0AGrowth
public import SymPlGH.Even.Direct.Degree.DegreeTwoShapeC

/-!
# The white legs after the degree-two move

Lemmas 14.8 and 14.23. The white darts of the live map after a
vertex cut are white darts of the live map with their names, so the leg name of a white dart names no ribbon after a
move whose ribbons are ribbons before or `2 (mod 3)` (`LiveMap.CutStep.whiteLegs`). The moves of cases B and C write
subdrawings: every ribbon after the move is a ribbon before (`ReplayTable.tag0StateB_whiteLegs`,
`ReplayTable.tag0StateC_whiteLegs`). The move of case A writes the ribbons of the state, the end of the stem of `x'`
(a ribbon of the state) and slots `sweepName base k j`, which sit at `2 (mod 3)` above the base of the state
(`tag0WriteASwept_names_in`, `ReplayTable.tag0StateA_whiteLegs`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Source

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The leg name of a white dart names no ribbon after the move of case B** (for Lemma 14.13): the move writes a
subdrawing. -/
theorem tag0StateB_whiteLegs (M M' : LiveMap) (s : MacroState) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    {physical old : List MacroVertex} {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf}
    (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) {d : ℕ}
    (cut : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)
    (white : ∀ i < M.count, M.black i = false → legName (M.name i) ∉ s.1.ribbonNames) :
    ∀ i < M'.count, M'.black i = false →
      legName (M'.name i) ∉ (T.tag0StateB M hostIn root stem d s).1.ribbonNames :=
  cut.whiteLegs white fun e he => Or.inl (tag0WriteB_sub T M hostIn root stem d s.1 W.wf e he).1

/-- **The leg name of a white dart names no ribbon after the move of case C** (for Lemma 14.13): the move writes a
subdrawing, the corner of `x` taking the names of the corner of `x'`. -/
theorem tag0StateC_whiteLegs (M M' : LiveMap) (s : MacroState) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    {physical old : List MacroVertex} {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf}
    (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) {d : ℕ} (z : M.DegreeTwoAt d)
    (cut : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)
    (white : ∀ i < M.count, M.black i = false → legName (M.name i) ∉ s.1.ribbonNames) :
    ∀ i < M'.count, M'.black i = false →
      legName (M'.name i) ∉ (T.tag0StateC M hostIn root stem d s).1.ribbonNames := by
  have D := tagB_darts W.coloured z
  dsimp only at D
  obtain ⟨-, dxB, dx'B, -⟩ := D
  obtain ⟨-, shX', -⟩ := z.shores W.coloured W.shored
  have sub := tag0WriteC_sub T M hostIn root stem d s.1 W.wf (by rw [W.legWord T dxB, W.legWord T dx'B, shX'])
    (by rw [W.hostWord _ dxB, W.hostWord _ dx'B]) (by rw [← W.ends _ dx'B]; exact linkEnd_mem _ _)
    (W.names_of_black T dx'B).1 (W.names_of_black T dx'B).2
  exact cut.whiteLegs white fun e he => Or.inl (sub e he).1

/-- **The leg name of a white dart names no ribbon after the move of case A** (for Lemma 14.13): every ribbon
after the move is a ribbon of the state or a slot of the move, `2 (mod 3)`. -/
theorem tag0StateA_whiteLegs (M M' : LiveMap) (s : MacroState) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    {physical old : List MacroVertex} {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf}
    (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) {d : ℕ} (z : M.DegreeTwoAt d)
    (h₁ : (legs (M.vertex (M.pair (M.rot (M.degreeTwoBlack d))))).length ≠ 1)
    (h₂ : (legs (M.vertex (M.face (M.degreeTwoBlack d)))).length ≠ 1)
    (cut : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)
    (white : ∀ i < M.count, M.black i = false → legName (M.name i) ∉ s.1.ribbonNames) :
    ∀ i < M'.count, M'.black i = false →
      legName (M'.name i) ∉ (T.tag0StateA M hostIn legs root stem fringe d s).1.ribbonNames := by
  have D := tagB_darts W.coloured z
  dsimp only at D
  obtain ⟨-, dxB, dx'B, -⟩ := D
  have hb : ∀ e ∈ s.1.2.1.map Prod.fst, e < s.freshBase := fun _ he => s.drawingName_lt_freshBase he
  refine cut.whiteLegs white (tag0WriteASwept_names_in T M s.1 hostIn legs physical old root stem fringe W d z
    (W.rotateAt_tail_ne_nil dxB h₁) (W.rotateAt_tail_ne_nil dx'B h₂) s.freshBase hb
    (P := fun e => e ∈ s.1.ribbonNames ∨ e % 3 = 2) (fun e he => Or.inl he)
    (Or.inl (by rw [W.ends _ dx'B]; exact (W.names_of_black T dx'B).1)) (fun k _ j _ => Or.inr ?_))
  have := s.freshBase_mod
  unfold sweepName
  omega

end ReplayTable

end SymPlGH.Record.Direct
