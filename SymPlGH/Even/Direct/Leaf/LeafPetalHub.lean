module

public import SymPlGH.Even.Direct.Leaf.LeafPetalEvents

/-!
# The black leaf petal with a hub of degree at least three

See Section 14. The writer of the black leaf petal whose hub has degree at
least three reads the shores of the leaves of its interval: with a leaf of the shore of `v` there, the leaves of that
shore are grafted onto the COPY node of `v` and the closed face contributes the factor `q⁻¹` (`tag2Write`); without,
the endpoint of degree two is merged into the host identity and the loop left at the hub is deleted
(`tag2WriteBare`). The value is kept up to that factor, the drawing is well formed and every typing is kept
(`tag2WriteHub_value`); the events are a well-formed record above the base, and the state after the move keeps the
record clauses (`tag2StateHub`, `tag2StateHub_record`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The writer of the black leaf petal with a hub of degree at least three** (tag 2, Lemma 14.9): `tag2WriteBare` when
every leaf of the interval has the shore of the hub, `tag2Write` otherwise. -/
def tag2WriteHub (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (d b : ℕ) (m : Macro) : Macro :=
  if ∀ f ∈ tag1Interval M hostIn fringe d b, f.shore = M.shore (M.face d) then
    T.tag2WriteBare M hostIn legs root stem fringe d b m
  else T.tag2Write M hostIn legs root stem fringe d b m

/-- **The events of the black leaf petal with a hub of degree at least three** (tag 2, Lemma 14.23), in the order of the
steps of `tag2WriteHub`. -/
def tag2EventsHub (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (d b : ℕ) (m : Macro) : List WiringEvent :=
  if ∀ f ∈ tag1Interval M hostIn fringe d b, f.shore = M.shore (M.face d) then
    T.tag2EventsBare M hostIn legs root stem fringe d b m
  else T.tag2Events M hostIn legs root stem fringe d b m

set_option maxHeartbeats 400000 in
/-- **The writer of the black leaf petal with a hub of degree at least three** (tag 2, Lemma 14.9):
on a written state at
a black leaf petal, with a base above every name of the drawing, the written drawing has the value of the state up to
the factor `q⁻¹` of the closed face when a leaf of the shore of `v` is grafted, and is well formed, and every typing
of the route with physical labels of list `1` is kept. -/
theorem tag2WriteHub_value (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (b : ℕ)
    (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (hry : rotateAt (root (M.face d)) (legs (M.vertex (M.face d))) =
      root (M.face d) :: root (M.rot (M.rot (M.face d))) :: tag1OthersY M legs root d)
    (hq : (T.q : K) ≠ 0) :
    macroDenote T.alphabet m = (if ∀ f ∈ tag1Interval M hostIn fringe d b, f.shore = M.shore (M.face d) then 1
      else (T.q : K)⁻¹) * macroDenote T.alphabet (T.tag2WriteHub M hostIn legs root stem fringe d b m) ∧
      (T.tag2WriteHub M hostIn legs root stem fringe d b m).WellFormed ∧
      ∀ (R : RouteTyping), T.PhysicalOne R → TypedStep T R m (T.tag2WriteHub M hostIn legs root stem fringe d b m) := by
  unfold tag2WriteHub
  split_ifs with h
  · rw [one_mul]
    exact T.tag2WriteBare_value M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry hq h
  · push Not at h
    exact T.tag2Write_value M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry h

/-- **The outputs of the events of the black leaf petal are named above the base** (Section 14). -/
theorem tag2EventsHub_above (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d b : ℕ) (m : Macro) :
    ∀ ev ∈ T.tag2EventsHub M hostIn legs root stem fringe d b m, ∀ out ∈ ev.outputs, b ≤ out.1 := by
  unfold tag2EventsHub
  split_ifs
  · exact T.tag2EventsBare_above M hostIn legs root stem fringe d b m
  · exact T.tag2Events_above M hostIn legs root stem fringe d b m

/-- **The events of the black leaf petal are a well-formed record** (Section 14): given the old `Y`
ribbons of the stems of
`e` and of the bare corner `ay`, the distinct old ribbons of the fringe leaves of `d`, and the state of the sweep that
the preparation reaches. -/
theorem wiringWellFormed_tag2EventsHub (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d b : ℕ) (m : Macro)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (oldStem : ∀ j ∈ [M.face d,M.rot (M.rot (M.face d))], ∀ y ∈ chainYs (stem j), y < b)
    (oldLeaf : ∀ x ∈ (fringe d).flatMap leafOld, x < b) (ndLeaf : ((fringe d).flatMap leafOld).Nodup)
    (X : List MacroVertex)
    (St : T.SweepState2 (T.tag2Prepare M hostIn legs root stem fringe d b m) (M.shore (M.face d))
      (tag1SideY M legs root stem d b)
      (leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1)
      (hostIn (M.face d)) (hostName (M.name (M.face d))) (passIn (fringe d) (hostIn d) (hostName (M.name d)))
      (tag1Interval M hostIn fringe d b) b m.1.length 8 X) :
    WiringWellFormed (T.tag2EventsHub M hostIn legs root stem fringe d b m) := by
  unfold tag2EventsHub
  split_ifs with h
  · exact T.wiringWellFormed_tag2EventsBare M hostIn legs root stem fringe d b m mates oldStem oldLeaf ndLeaf X St
  · push Not at h
    exact T.wiringWellFormed_tag2Events M hostIn legs root stem fringe d b m mates oldStem oldLeaf ndLeaf h X St

/-- **The replay state after the black leaf petal** (tag 2, Lemmas 14.9 and 14.23), a hub of degree at least three: the
drawing of `tag2WriteHub`, the events of `tag2EventsHub`, the starts of `MacroState.afterMove`, names above the fresh
base of the state. -/
def tag2StateHub (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (d : ℕ) (s : MacroState) : MacroState :=
  s.afterMove (T.tag2WriteHub M hostIn legs root stem fringe d s.freshBase s.1)
    (T.tag2EventsHub M hostIn legs root stem fringe d s.freshBase s.1)

/-- **The record clauses after the black leaf petal** (Lemmas 14.23 and 14.34): the record well formed, the entrance
names kept. -/
theorem tag2StateHub_record (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d : ℕ) (s : MacroState)
    (wiring : WiringWellFormed s.wiring)
    (newWF : WiringWellFormed (T.tag2EventsHub M hostIn legs root stem fringe d s.freshBase s.1)) :
    WiringWellFormed (T.tag2StateHub M hostIn legs root stem fringe d s).wiring ∧
      ∀ e ∈ recordNames s.wiring, e ∈ recordNames (T.tag2StateHub M hostIn legs root stem fringe d s).wiring :=
  ⟨afterMove_wiring s _ _ wiring newWF fun ev hev out hout =>
      Or.inr (T.tag2EventsHub_above M hostIn legs root stem fringe d s.freshBase s.1 ev hev out hout),
    fun e he => afterMove_recordNames s _ _ e he⟩

end ReplayTable

end SymPlGH.Record.Direct
