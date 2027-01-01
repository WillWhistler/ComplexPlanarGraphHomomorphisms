module

public import SymPlGH.Even.Direct.Leaf.LeafDigonState
public import SymPlGH.Even.Direct.Core.CoreTag3Read

/-!
# The move of tag 2 at a state and a row

Lemmas 14.9, 14.11 and 14.34. The move of a black leaf
petal reads the live map and the drawing data only at its dart `d`, at `e = face d` and at the corner `ay = rot (rot e)`
after `e` at the hub, and at the vertex of `e` (`ReplayTable.tag2State_congr`), and so does its exponent
(`tag2Exp_congr`). At a state and a row of the schedule it is the move on the map and the table read off the row and
the drawing, and its ledger is multiplied by the ledger of `q` to the exponent read off them (`tag2Core`,
`tag2CoreExp`). On a written state at a row whose map is the live map these readers return the data of the state
(`tag2Core_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.UnitEquation SymPlGH.Source SymPlGH.Record.Direct.LiveMap

/-- **The exponent of the move of a black leaf petal reads the live map and the drawing data only at the petal**
(Lemmas 14.9 and 14.11): at the darts `d` and `face d`. -/
theorem tag2Exp_congr (M M' : LiveMap) (hostIn hostIn' : ℕ → ℕ) (fringe fringe' : ℕ → List FringeLeaf) (d b : ℕ)
    (hrot : M'.rot = M.rot) (hpair : M'.pair = M.pair) (hname : M'.name = M.name)
    (hse : M'.shore (M.face d) = M.shore (M.face d)) (hd : hostIn' d = hostIn d) (hfd : fringe' d = fringe d)
    (hfe : fringe' (M.face d) = fringe (M.face d)) :
    tag2Exp M' hostIn' fringe' d b = tag2Exp M hostIn fringe d b := by
  have hface : ∀ i, M'.face i = M.face i := fun i => by simp only [LiveMap.face, hrot, hpair]
  have hrot' : ∀ i, M'.rot i = M.rot i := fun i => by rw [hrot]
  have hname' : ∀ i, M'.name i = M.name i := fun i => by rw [hname]
  unfold tag2Exp tag2DigonExp ReplayTable.tag1Interval
  simp only [hface, hrot', hname', hse, hd, hfd, hfe]

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The move of a black leaf petal reads the live map and the drawing data only at the petal**
(Lemmas 14.9 and 14.11): at its darts `d` and `e = face d`, at the corner `ay = rot (rot e)` after
`e` at the hub, and at the vertex
of `e`. -/
theorem tag2State_congr (M M' : LiveMap) (hostIn hostIn' : ℕ → ℕ) (legs legs' : ℕ → List ℕ) (root root' : ℕ → ℕ)
    (stem stem' : ℕ → List StripLink) (fringe fringe' : ℕ → List FringeLeaf) (d : ℕ) (s : MacroState)
    (hcount : M'.count = M.count) (hrot : M'.rot = M.rot) (hpair : M'.pair = M.pair) (hname : M'.name = M.name)
    (hsd : M'.shore d = M.shore d) (hse : M'.shore (M.face d) = M.shore (M.face d))
    (hdata : ∀ i ∈ [d, M.face d, M.rot (M.rot (M.face d))],
      hostIn' i = hostIn i ∧ root' i = root i ∧ stem' i = stem i)
    (hfd : fringe' d = fringe d) (hfe : fringe' (M.face d) = fringe (M.face d))
    (hly : legs' (M.vertex (M.face d)) = legs (M.vertex (M.face d))) :
    T.tag2State M' hostIn' legs' root' stem' fringe' d s = T.tag2State M hostIn legs root stem fringe d s := by
  have hface : ∀ i, M'.face i = M.face i := fun i => by simp only [LiveMap.face, hrot, hpair]
  have hvertex : ∀ i, M'.vertex i = M.vertex i := fun i => by simp only [LiveMap.vertex, hcount, hrot]
  have hrot' : ∀ i, M'.rot i = M.rot i := fun i => by rw [hrot]
  have hname' : ∀ i, M'.name i = M.name i := fun i => by rw [hname]
  obtain ⟨⟨h₁, r₁, s₁⟩, ⟨h₂, r₂, s₂⟩, ⟨h₃, r₃, s₃⟩⟩ :
      (hostIn' d = hostIn d ∧ root' d = root d ∧ stem' d = stem d) ∧
      (hostIn' (M.face d) = hostIn (M.face d) ∧ root' (M.face d) = root (M.face d) ∧
        stem' (M.face d) = stem (M.face d)) ∧
      (hostIn' (M.rot (M.rot (M.face d))) = hostIn (M.rot (M.rot (M.face d))) ∧
        root' (M.rot (M.rot (M.face d))) = root (M.rot (M.rot (M.face d))) ∧
        stem' (M.rot (M.rot (M.face d))) = stem (M.rot (M.rot (M.face d)))) :=
    ⟨hdata _ (by simp), hdata _ (by simp), hdata _ (by simp)⟩
  unfold tag2State tag2StateDigon tag2StateHub tag2WriteDigon tag2EventsDigon tag2PrepareT tag2WriteHub tag2EventsHub
    tag2Write tag2WriteBare tag2Events tag2EventsBare tag2SweptEvents tag2PrepEvents tag2Prepare tag1SideY
    tag1Interval tag1OthersY
  simp only [hface, hvertex, hrot', hname', hsd, hse, h₁, h₂, h₃, r₁, r₂, r₃, s₁, s₂, s₃, hfd, hfe, hly]

end ReplayTable

namespace CoreProg

open SymPlGH.Record SymPlGH.Record.Direct

section Core

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) {G : Type} [CommGroup G] {k : ℕ}
  (lt : ScaleLedgers G k)

/-- **The exponent of the move of tag 2 at a state and a row** (Lemmas 14.9 and 14.11): the exponent of `q` of the move
read off the drawing and the row, at the dart of the row and the base of the state. -/
def tag2CoreExp (s : DirectState MacroState G k) (step : FieldedCheckerboardStep) : ℤ :=
  tag2Exp (readMap (ofTable T) s.1.1.2.2 step) (tabHostIn (readDataTab (ofTable T) s.1.1.2.2 step))
    (tabFringe (readDataTab (ofTable T) s.1.1.2.2 step)) (stepDart step) s.1.freshBase

/-- **The move of tag 2 at a state and a row of the schedule** (for Lemma 14.13): the move of a black
leaf petal on the map and the table read off the drawing and the row, at the dart of the row; the ledger is multiplied
by the ledger of `q` to the exponent of the move. -/
def tag2Core (s : DirectState MacroState G k) (step : FieldedCheckerboardStep) : DirectState MacroState G k :=
  (T.tag2State (readMap (ofTable T) s.1.1.2.2 step) (tabHostIn (readDataTab (ofTable T) s.1.1.2.2 step))
    (tabLegs (readDataTab (ofTable T) s.1.1.2.2 step)) (tabRoot (readDataTab (ofTable T) s.1.1.2.2 step))
    (tabStem (readDataTab (ofTable T) s.1.1.2.2 step)) (tabFringe (readDataTab (ofTable T) s.1.1.2.2 step))
    (stepDart step) s.1, s.2 * lt.q ^ tag2CoreExp T s step)

variable {T}

/-- **On a written state the move of tag 2 at a row whose map is the live map is the move of the
state** (for Lemma 14.13): the map read at the row has the rotation, the pairing and the names of the live map and its
shores at the black darts, and the table agrees with the drawing data of the state at the black darts and the
vertices; so does the exponent. -/
theorem tag2Core_eq {M : LiveMap} {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ} {physical old : List MacroVertex}
    {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf} {step : FieldedCheckerboardStep}
    {fb sb : ℕ → Bool} (s : DirectState MacroState G k) (hM : M = LiveMap.ofSchedule step.1.1 fb sb)
    (W : WrittenData T M s.1.1 hostIn legs physical old root stem fringe) (hcn : CornerNodes T M s.1.1 hostIn)
    (bl : M.BlackLeafAt (stepDart step)) :
    tag2Core T lt s step = (T.tag2State M hostIn legs root stem fringe (stepDart step) s.1,
      s.2 * lt.q ^ tag2Exp M hostIn fringe (stepDart step) s.1.freshBase) ∧
      tag2CoreExp T s step = tag2Exp M hostIn fringe (stepDart step) s.1.freshBase := by
  have col := W.coloured
  have sh := W.shored
  obtain ⟨-, elt, eb, -, -, -, -, -, -⟩ := bl.facts col sh
  have memB : ∀ i, i < M.count → M.black i = true → i ∈ M.blackDarts := fun i hi hb =>
    (M.mem_blackDarts i).mpr ⟨hi, hb⟩
  have r1 := col.rotLt _ elt
  have dB := memB _ bl.lt bl.black
  have eB := memB _ elt eb
  have ayB : M.rot (M.rot (M.face (stepDart step))) ∈ M.blackDarts := memB _ (col.rotLt _ r1) (by
    rw [col.black_rot _ r1, col.black_rot _ elt, eb]
    rfl)
  have vy := col.vertex_mem_reps _ elt
  have A := readDataTab_agree hM W hcn
  have hs : ∀ i ∈ M.blackDarts, (readMap (ofTable T) s.1.1.2.2 step).shore i = M.shore i := fun i hi => by
    show readShore (ofTable T) s.1.1.2.2 ((readMap (ofTable T) s.1.1.2.2 step).name i) = _
    rw [readMap_name hM]
    exact readShore_black hcn (corners_mem W) hi
  have hdata : ∀ i ∈ [stepDart step, M.face (stepDart step), M.rot (M.rot (M.face (stepDart step)))],
      tabHostIn (readDataTab (ofTable T) s.1.1.2.2 step) i = hostIn i ∧
        tabRoot (readDataTab (ofTable T) s.1.1.2.2 step) i = root i ∧
        tabStem (readDataTab (ofTable T) s.1.1.2.2 step) i = stem i := by
    intro i hi
    have hiB : i ∈ M.blackDarts := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl
      · exact dB
      · exact eB
      · exact ayB
    exact ⟨A.hostIn i hiB, A.root i hiB, A.stem i hiB⟩
  have eS := T.tag2State_congr M (readMap (ofTable T) s.1.1.2.2 step) hostIn _ legs _ root _ stem _ fringe _
    (stepDart step) s.1 (readMap_count hM _) (readMap_rot hM _) (readMap_pair hM _) (readMap_name hM _) (hs _ dB)
    (hs _ eB) hdata (A.fringe _ dB) (A.fringe _ eB) (A.legs _ vy)
  have eE := tag2Exp_congr M (readMap (ofTable T) s.1.1.2.2 step) hostIn _ fringe _ (stepDart step) s.1.freshBase
    (readMap_rot hM _) (readMap_pair hM _) (readMap_name hM _) (hs _ eB) (A.hostIn _ dB) (A.fringe _ dB)
    (A.fringe _ eB)
  unfold tag2Core tag2CoreExp
  rw [eS, eE]
  exact ⟨rfl, rfl⟩

end Core

end CoreProg

end SymPlGH.Record.Direct
