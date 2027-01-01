module

public import SymPlGH.Even.Direct.Core.CoreTag4Runs

/-!
# The move of tag 4 at a state and a row

Lemmas 14.11, 14.20 and 14.34. The move of a
white leaf petal reads the live map and the drawing data only at `a = pair d`, `dv = rot d` and `b = face dv`, at the
vertex of `b` and at the shore of `a` (`ReplayTable.tag4State_congr`, with its scalar and the fusion of its interior).
At a row the darts it reads are read off the live map read at the row (`t4CtxProgram`); at a written state they are those of
the live map (`t4Ctx_readMap`), and so is the black leaf petal at any black leaf dart (`tag2State_read`). The move of
tag 4 at a state and a row is one program (`tag4CP`, `tag4Core`): at a hub of degree two the black leaf petal at the
corner `rot d` of the leaf, the move of the white petal otherwise (`tag4Core_unfold`). On a written state at a row whose
map is the live map it is the move of the state, with the scalar `tag4CoreScale` (`tag4Core_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.UnitEquation SymPlGH.Source SymPlGH.Record.Direct.LiveMap

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The move of a white petal reads the live map and the drawing data only at the petal**
(Lemma 14.11): at `a = pair d`,
`dv = rot d` and `b = face dv`, at the vertex of `b` and at the shore of `a`; so do its scalar and the fusion of its
interior. -/
theorem tag4State_congr (X : T.FoldedExtraction) (M M' : LiveMap) (hostIn hostIn' : ℕ → ℕ) (legs legs' : ℕ → List ℕ)
    (root root' : ℕ → ℕ) (stem stem' : ℕ → List StripLink) (fringe fringe' : ℕ → List FringeLeaf) (d : ℕ)
    (s : MacroState) (hcount : M'.count = M.count) (hrot : M'.rot = M.rot) (hpair : M'.pair = M.pair)
    (hname : M'.name = M.name) (hsa : M'.shore (M.pair d) = M.shore (M.pair d))
    (hdata : ∀ i ∈ [M.pair d, M.rot d, M.face (M.rot d)],
      hostIn' i = hostIn i ∧ root' i = root i ∧ stem' i = stem i ∧ fringe' i = fringe i)
    (hly : legs' (M.vertex (M.face (M.rot d))) = legs (M.vertex (M.face (M.rot d)))) :
    T.tag4State X M' hostIn' legs' root' stem' fringe' d s = T.tag4State X M hostIn legs root stem fringe d s ∧
      T.tag4Scale X M' hostIn' legs' root' stem' fringe' d s.freshBase s.1 =
        T.tag4Scale X M hostIn legs root stem fringe d s.freshBase s.1 ∧
      (T.Tag4Fuses X M' hostIn' legs' root' stem' fringe' d s.freshBase s.1 ↔
        T.Tag4Fuses X M hostIn legs root stem fringe d s.freshBase s.1) := by
  have hface : ∀ i, M'.face i = M.face i := fun i => by simp only [LiveMap.face, hrot, hpair]
  have hvertex : ∀ i, M'.vertex i = M.vertex i := fun i => by simp only [LiveMap.vertex, hcount, hrot]
  have hrot' : ∀ i, M'.rot i = M.rot i := fun i => by rw [hrot]
  have hpair' : ∀ i, M'.pair i = M.pair i := fun i => by rw [hpair]
  have hname' : ∀ i, M'.name i = M.name i := fun i => by rw [hname]
  obtain ⟨⟨h₁, r₁, s₁, f₁⟩, ⟨h₂, r₂, s₂, f₂⟩, ⟨h₃, r₃, s₃, -⟩⟩ :
      (hostIn' (M.pair d) = hostIn (M.pair d) ∧ root' (M.pair d) = root (M.pair d) ∧
        stem' (M.pair d) = stem (M.pair d) ∧ fringe' (M.pair d) = fringe (M.pair d)) ∧
      (hostIn' (M.rot d) = hostIn (M.rot d) ∧ root' (M.rot d) = root (M.rot d) ∧ stem' (M.rot d) = stem (M.rot d) ∧
        fringe' (M.rot d) = fringe (M.rot d)) ∧
      (hostIn' (M.face (M.rot d)) = hostIn (M.face (M.rot d)) ∧ root' (M.face (M.rot d)) = root (M.face (M.rot d)) ∧
        stem' (M.face (M.rot d)) = stem (M.face (M.rot d)) ∧ fringe' (M.face (M.rot d)) = fringe (M.face (M.rot d))) :=
    ⟨hdata _ (by simp), hdata _ (by simp), hdata _ (by simp)⟩
  have hσ : tag4Rename M' fringe' d = tag4Rename M fringe d := by
    funext base e
    simp only [tag4Rename, tag4Olds, hpair', hrot', f₁, f₂]
  simp only [tag4State, tag4Scale, Tag4Fuses, tag4Write, tag4Events, tag4Born, tag4Factor, tag4Interior, tag4IO,
    tag4WriteSwept, tag4WriteFront, tag4WriteLoop, tag4WriteFold, tag4WriteClear, tag4Passed, tag4Merged, Tag4Bare,
    tag4Leaves, tag4Chain, tag4LoopLeg, tag4LoopLinks, tag4OtherLegs, tag4LoopIn, hσ, hface, hvertex, hrot', hpair',
    hname', hsa, h₁, h₂, h₃, r₁, r₂, r₃, s₁, s₂, s₃, f₁, f₂, hly]
  refine ⟨?_, ?_, ?_⟩ <;> first | exact trivial | exact rfl

end ReplayTable

namespace CoreProg

open SymPlGH.Record SymPlGH.Record.Direct SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run MSB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run)

/-! ## The darts and the drawing data read at the row -/

section Read

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} {M : LiveMap} {m : Macro} {hostIn : ℕ → ℕ}
  {legs : ℕ → List ℕ} {physical old : List MacroVertex} {root : ℕ → ℕ} {stem : ℕ → List StripLink}
  {fringe : ℕ → List FringeLeaf} {step : FieldedCheckerboardStep} {fb sb : ℕ → Bool}

/-- **The darts of the move of tag 4 read at the row are those of the live map**, at a white petal of a written state
at a row whose map is the live map. -/
theorem t4Ctx_readMap (hM : M = LiveMap.ofSchedule step.1.1 fb sb)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (hcn : CornerNodes T M m hostIn) {d : ℕ}
    (w : M.WhitePetalAt d) : t4Ctx (readMap (ofTable T) m.2.2 step) d = t4Ctx M d := by
  have col := W.coloured
  have sh := W.shored
  have hcorners := corners_mem W
  have hcount := readMap_count (T := T) hM m.2.2
  have hrot := readMap_rot (T := T) hM m.2.2
  have hpair := readMap_pair (T := T) hM m.2.2
  have hname := readMap_name (T := T) hM m.2.2
  have hshore : ∀ i ∈ M.blackDarts, (readMap (ofTable T) m.2.2 step).shore i = M.shore i := fun i hi => by
    show readShore (ofTable T) m.2.2 ((readMap (ofTable T) m.2.2 step).name i) = M.shore i
    rw [hname]
    exact readShore_black hcn hcorners hi
  have hface : ∀ i, (readMap (ofTable T) m.2.2 step).face i = M.face i := fun i => by
    simp only [LiveMap.face, hrot, hpair]
  have hvertex : ∀ i, (readMap (ofTable T) m.2.2 step).vertex i = M.vertex i := fun i => by
    simp only [LiveMap.vertex, hcount, hrot]
  have hrotB : ∀ i, (readMap (ofTable T) m.2.2 step).rotBefore i = M.rotBefore i := fun i => by
    simp only [LiveMap.rotBefore, hcount, hrot]
  have hctx : ∀ i ∈ M.blackDarts, dartCtx (readMap (ofTable T) m.2.2 step) i = dartCtx M i := fun i hi => by
    simp only [dartCtx, hface, hpair, hrotB, hshore i hi, hname, hvertex]
  obtain ⟨alt, dvlt, blt, ab, dvb, bb, -, -, -, -, -, -, -, -, -, -, -⟩ := w.facts col sh
  have aB : M.pair d ∈ M.blackDarts := (M.mem_blackDarts _).mpr ⟨alt, ab⟩
  have vB : M.rot d ∈ M.blackDarts := (M.mem_blackDarts _).mpr ⟨dvlt, dvb⟩
  have bB : M.face (M.rot d) ∈ M.blackDarts := (M.mem_blackDarts _).mpr ⟨blt, bb⟩
  unfold t4Ctx
  rw [hpair, hrot, hface, hctx _ aB, hctx _ vB, hctx _ bB]

/-- **The black leaf petal read at the row is the black leaf petal of the state** (for Lemma 14.13): at a
black leaf dart of a written state at a row whose map is the live map, the move and its exponent on the map and the
table read off the drawing and the row are those of the live map and the drawing data of the state. -/
theorem tag2State_read {s : MacroState} (hM : M = LiveMap.ofSchedule step.1.1 fb sb)
    (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) (hcn : CornerNodes T M s.1 hostIn) {d' : ℕ}
    (bl : M.BlackLeafAt d') :
    T.tag2State (readMap (ofTable T) s.1.2.2 step) (tabHostIn (readDataTab (ofTable T) s.1.2.2 step))
        (tabLegs (readDataTab (ofTable T) s.1.2.2 step)) (tabRoot (readDataTab (ofTable T) s.1.2.2 step))
        (tabStem (readDataTab (ofTable T) s.1.2.2 step)) (tabFringe (readDataTab (ofTable T) s.1.2.2 step)) d' s =
      T.tag2State M hostIn legs root stem fringe d' s ∧
    tag2Exp (readMap (ofTable T) s.1.2.2 step) (tabHostIn (readDataTab (ofTable T) s.1.2.2 step))
        (tabFringe (readDataTab (ofTable T) s.1.2.2 step)) d' s.freshBase = tag2Exp M hostIn fringe d' s.freshBase := by
  have col := W.coloured
  have sh := W.shored
  obtain ⟨-, elt, eb, -, -, -, -, -, -⟩ := bl.facts col sh
  have memB : ∀ i, i < M.count → M.black i = true → i ∈ M.blackDarts := fun i hi hb =>
    (M.mem_blackDarts i).mpr ⟨hi, hb⟩
  have r1 := col.rotLt _ elt
  have dB := memB _ bl.lt bl.black
  have eB := memB _ elt eb
  have ayB : M.rot (M.rot (M.face d')) ∈ M.blackDarts := memB _ (col.rotLt _ r1) (by
    rw [col.black_rot _ r1, col.black_rot _ elt, eb]
    rfl)
  have vy := col.vertex_mem_reps _ elt
  have A := readDataTab_agree hM W hcn
  have hs : ∀ i ∈ M.blackDarts, (readMap (ofTable T) s.1.2.2 step).shore i = M.shore i := fun i hi => by
    show readShore (ofTable T) s.1.2.2 ((readMap (ofTable T) s.1.2.2 step).name i) = _
    rw [readMap_name hM]
    exact readShore_black hcn (corners_mem W) hi
  have hdata : ∀ i ∈ [d', M.face d', M.rot (M.rot (M.face d'))],
      tabHostIn (readDataTab (ofTable T) s.1.2.2 step) i = hostIn i ∧
        tabRoot (readDataTab (ofTable T) s.1.2.2 step) i = root i ∧
        tabStem (readDataTab (ofTable T) s.1.2.2 step) i = stem i := by
    intro i hi
    have hiB : i ∈ M.blackDarts := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl
      · exact dB
      · exact eB
      · exact ayB
    exact ⟨A.hostIn i hiB, A.root i hiB, A.stem i hiB⟩
  exact ⟨T.tag2State_congr M (readMap (ofTable T) s.1.2.2 step) hostIn _ legs _ root _ stem _ fringe _ d' s
      (readMap_count hM _) (readMap_rot hM _) (readMap_pair hM _) (readMap_name hM _) (hs _ dB) (hs _ eB) hdata
      (A.fringe _ dB) (A.fringe _ eB) (A.legs _ vy),
    tag2Exp_congr M (readMap (ofTable T) s.1.2.2 step) hostIn _ fringe _ d' s.freshBase (readMap_rot hM _)
      (readMap_pair hM _) (readMap_name hM _) (hs _ eB) (A.hostIn _ dB) (A.fringe _ dB) (A.fringe _ eB)⟩

end Read

/-! ## The move at a state and a row -/

section Core

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

/-- **The darts the move of tag 4 reads at a row** (`t4Ctx` of the live map read at the row, at the dart of the row). -/
def t4CtxProgram (C : CoreLabels) : Program (CoreI G k) T1Ctx (coreIB G k) t1CB :=
  (cDartCtxProgram C (getDP cDart cPair 0)).fanout ((cDartCtxProgram C (getDP cDart cRot 0)).fanout
    ((cDartCtxProgram C (dFaceProgram cRot cPair (getDP cDart cRot 0))).fanout
      (cDartCtxProgram C (dFaceProgram cRot cPair (getDP cDart cRot 0)))))

/-- Running the program `t4CtxProgram C` on `(s, step)` returns `t4Ctx (readMap C s.1.1.2.2 step)
(stepDart step)`. -/
theorem t4CtxProgram_run (C : CoreLabels) (s : DirectState MacroState G k) (step : FieldedCheckerboardStep) :
    (t4CtxProgram C).run (s, step) = t4Ctx (readMap C s.1.1.2.2 step) (stepDart step) := by
  have ha : (getDP (cDart (G := G) (k := k)) cPair 0).run (s, step) =
      (readMap C s.1.1.2.2 step).pair (stepDart step) := by
    simp only [getDP_run, cPair_run, cDart_run]
    rfl
  have hv : (getDP (cDart (G := G) (k := k)) cRot 0).run (s, step) =
      (readMap C s.1.1.2.2 step).rot (stepDart step) := by
    simp only [getDP_run, cRot_run, cDart_run]
    rfl
  have hb : (dFaceProgram cRot cPair (getDP (cDart (G := G) (k := k)) cRot 0)).run (s, step) =
      (readMap C s.1.1.2.2 step).face ((readMap C s.1.1.2.2 step).rot (stepDart step)) := by
    simp only [dFaceProgram, getDP_run, cRot_run, cPair_run, cDart_run, LiveMap.face]
    rfl
  simp only [t4CtxProgram, Program.fanout_run, cDartCtxProgram_run C, ha, hv, hb, t4Ctx]

variable {K : Type} [Field K] [StarRing K]

/-- **The move of tag 4 at a state and a row, as one program**: at a hub of degree two the black leaf petal at the
corner `rot d` of the leaf; otherwise the program of the move of the white petal on the state, the table read off the
drawing and the row, and the darts of the move read at the row. -/
def tag4CP (tab : FuseTables) (lt : ScaleLedgers G k) (C : CoreLabels) (pl : List ℕ) :
    Program (CoreI G k) (DirectState MacroState G k) (coreIB G k) (directStateBits macroStateBits G k) :=
  ifProgram (eqP (getDP (getDP (getDP cDart cPair 0) cRot 0) cRot 0) (getDP cDart cPair 0))
    (tag2CPAt C lt (getDP cDart cRot 0))
    ((tag4HP tab lt C pl).comp (cState.fanout ((readDataTabProgram C).fanout (t4CtxProgram C))))

/-- **The move of tag 4 at a state and a row of the schedule** (for Lemma 14.13): the run of its program. -/
def tag4Core (T : ReplayTable K) (tab : FuseTables) (lt : ScaleLedgers G k) (s : DirectState MacroState G k)
    (step : FieldedCheckerboardStep) : DirectState MacroState G k :=
  (tag4CP tab lt (ofTable T) (CompileProg.physList T)).run (s, step)

/-- Running the program `tag4CP tab lt (ofTable T) (CompileProg.physList T)` on `(s, step)` returns
`tag4Core T tab lt s step`. -/
theorem tag4CP_run (T : ReplayTable K) (tab : FuseTables) (lt : ScaleLedgers G k) (s : DirectState MacroState G k)
    (step : FieldedCheckerboardStep) :
    (tag4CP tab lt (ofTable T) (CompileProg.physList T)).run (s, step) = tag4Core T tab lt s step := rfl

/-- **The move of tag 4 at a state and a row**: at a hub of degree two of the map read at the row, the black leaf petal
at the corner of the leaf with the ledger times `q` to the power of its exponent; otherwise the program of the white
petal on the darts read at the row. -/
theorem tag4Core_unfold (T : ReplayTable K) (tab : FuseTables) (lt : ScaleLedgers G k) (s : DirectState MacroState G k)
    (step : FieldedCheckerboardStep) :
    tag4Core T tab lt s step =
      if (readMap (ofTable T) s.1.1.2.2 step).rot ((readMap (ofTable T) s.1.1.2.2 step).rot
          ((readMap (ofTable T) s.1.1.2.2 step).pair (stepDart step))) =
          (readMap (ofTable T) s.1.1.2.2 step).pair (stepDart step) then
        (T.tag2State (readMap (ofTable T) s.1.1.2.2 step) (tabHostIn (readDataTab (ofTable T) s.1.1.2.2 step))
          (tabLegs (readDataTab (ofTable T) s.1.1.2.2 step)) (tabRoot (readDataTab (ofTable T) s.1.1.2.2 step))
          (tabStem (readDataTab (ofTable T) s.1.1.2.2 step)) (tabFringe (readDataTab (ofTable T) s.1.1.2.2 step))
          ((readMap (ofTable T) s.1.1.2.2 step).rot (stepDart step)) s.1,
        s.2 * lt.q ^ tag2Exp (readMap (ofTable T) s.1.1.2.2 step) (tabHostIn (readDataTab (ofTable T) s.1.1.2.2 step))
          (tabFringe (readDataTab (ofTable T) s.1.1.2.2 step))
          ((readMap (ofTable T) s.1.1.2.2 step).rot (stepDart step)) s.1.freshBase)
      else (tag4HP tab lt (ofTable T) (CompileProg.physList T)).run ((s.1, s.2),
        (readDataTab (ofTable T) s.1.1.2.2 step, t4Ctx (readMap (ofTable T) s.1.1.2.2 step) (stepDart step))) := by
  have ha : (getDP (cDart (G := G) (k := k)) cPair 0).run (s, step) =
      (readMap (ofTable T) s.1.1.2.2 step).pair (stepDart step) := by
    simp only [getDP_run, cPair_run, cDart_run]
    rfl
  have hv : (getDP (cDart (G := G) (k := k)) cRot 0).run (s, step) =
      (readMap (ofTable T) s.1.1.2.2 step).rot (stepDart step) := by
    simp only [getDP_run, cRot_run, cDart_run]
    rfl
  have hrr : (getDP (getDP (getDP (cDart (G := G) (k := k)) cPair 0) cRot 0) cRot 0).run (s, step) =
      (readMap (ofTable T) s.1.1.2.2 step).rot ((readMap (ofTable T) s.1.1.2.2 step).rot
        ((readMap (ofTable T) s.1.1.2.2 step).pair (stepDart step))) := by
    simp only [getDP_run, cRot_run, cPair_run, cDart_run]
    rfl
  unfold tag4Core tag4CP
  rw [ifProgram_run, eqP_run, hrr, ha]
  by_cases h : (readMap (ofTable T) s.1.1.2.2 step).rot ((readMap (ofTable T) s.1.1.2.2 step).rot
      ((readMap (ofTable T) s.1.1.2.2 step).pair (stepDart step))) =
      (readMap (ofTable T) s.1.1.2.2 step).pair (stepDart step)
  · rw [decide_eq_true h, ite_eq_left h, tag2CPAt_run, hv]
    rfl
  · rw [decide_eq_false h, ite_eq_right h]
    simp only [Bool.false_eq_true, ↓reduceIte, Program.comp_run, Program.fanout_run, readDataTabProgram_run, t4CtxProgram_run,
      cState, projectFirst_run]

/-- **On a written state the move of tag 4 at a row whose map is the live map is the move of the
state** (for Lemma 14.13): at a hub of degree at least four, when the fusion of the interior takes
its disk, with tables and
ledgers of the folded extraction, the state after the move of the white petal, and a ledger whose value is the value of
the ledger of the state times the scalar of the move; at a hub of degree two, the black leaf petal at the corner
`rot d` of the leaf with the ledger times `q` to the power of its exponent. -/
theorem tag4Core_eq {T : ReplayTable K} {tab : FuseTables} {lt : ScaleLedgers G k} (X : T.FoldedExtraction)
    (val : ScalarLedger G k →* K) (htab : tab.Correct T X) (hlt : lt.Correct X val) {M : LiveMap}
    {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ} {physical old : List MacroVertex} {root : ℕ → ℕ}
    {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf} {step : FieldedCheckerboardStep} {fb sb : ℕ → Bool}
    (s : DirectState MacroState G k) (hM : M = LiveMap.ofSchedule step.1.1 fb sb)
    (W : WrittenData T M s.1.1 hostIn legs physical old root stem fringe) (hcn : CornerNodes T M s.1.1 hostIn)
    (w : M.WhitePetalAt (stepDart step)) :
    (M.face (M.rot (stepDart step)) ≠ M.pair (stepDart step) →
      T.Tag4Fuses X M hostIn legs root stem fringe (stepDart step) s.1.freshBase s.1.1 →
      (tag4Core T tab lt s step).1 = T.tag4State X M hostIn legs root stem fringe (stepDart step) s.1 ∧
        val (tag4Core T tab lt s step).2 = val s.2 * tag4CoreScale T X s step ∧
        tag4CoreScale T X s step = T.tag4Scale X M hostIn legs root stem fringe (stepDart step) s.1.freshBase s.1.1) ∧
    (M.face (M.rot (stepDart step)) = M.pair (stepDart step) →
      tag4Core T tab lt s step = (T.tag2State M hostIn legs root stem fringe (M.rot (stepDart step)) s.1,
        s.2 * lt.q ^ tag2Exp M hostIn fringe (M.rot (stepDart step)) s.1.freshBase) ∧
        val (tag4Core T tab lt s step).2 = val s.2 * tag4CoreScale T X s step ∧
        tag4CoreScale T X s step = (T.q : K) ^ tag2Exp M hostIn fringe (M.rot (stepDart step)) s.1.freshBase) := by
  have col := W.coloured
  have sh := W.shored
  have hcount := readMap_count (T := T) hM s.1.1.2.2
  have hrot := readMap_rot (T := T) hM s.1.1.2.2
  have hpair := readMap_pair (T := T) hM s.1.1.2.2
  have hname := readMap_name (T := T) hM s.1.1.2.2
  have hshore : ∀ i ∈ M.blackDarts, (readMap (ofTable T) s.1.1.2.2 step).shore i = M.shore i := fun i hi => by
    show readShore (ofTable T) s.1.1.2.2 ((readMap (ofTable T) s.1.1.2.2 step).name i) = M.shore i
    rw [hname]
    exact readShore_black hcn (corners_mem W) hi
  obtain ⟨alt, dvlt, blt, ab, dvb, bb, -, -, -, -, -, -, -, -, -, -, -⟩ := w.facts col sh
  have aB : M.pair (stepDart step) ∈ M.blackDarts := (M.mem_blackDarts _).mpr ⟨alt, ab⟩
  have vB : M.rot (stepDart step) ∈ M.blackDarts := (M.mem_blackDarts _).mpr ⟨dvlt, dvb⟩
  have bB : M.face (M.rot (stepDart step)) ∈ M.blackDarts := (M.mem_blackDarts _).mpr ⟨blt, bb⟩
  have A := readDataTab_agree hM W hcn
  have hdata : ∀ i ∈ [M.pair (stepDart step), M.rot (stepDart step), M.face (M.rot (stepDart step))],
      tabHostIn (readDataTab (ofTable T) s.1.1.2.2 step) i = hostIn i ∧
        tabRoot (readDataTab (ofTable T) s.1.1.2.2 step) i = root i ∧
        tabStem (readDataTab (ofTable T) s.1.1.2.2 step) i = stem i ∧
        tabFringe (readDataTab (ofTable T) s.1.1.2.2 step) i = fringe i := by
    intro i hi
    have hiB : i ∈ M.blackDarts := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl
      · exact aB
      · exact vB
      · exact bB
    exact ⟨A.hostIn i hiB, A.root i hiB, A.stem i hiB, A.fringe i hiB⟩
  have hly := A.legs _ (col.vertex_mem_reps _ blt)
  have C₁ := T.tag4State_congr X M M hostIn _ legs _ root _ stem _ fringe _ (stepDart step) s.1 rfl rfl rfl rfl rfl
    hdata hly
  have C₂ := T.tag4State_congr X M (readMap (ofTable T) s.1.1.2.2 step) hostIn _ legs _ root _ stem _ fringe _
    (stepDart step) s.1 hcount hrot hpair hname (hshore _ aB) hdata hly
  have eterm : (readMap (ofTable T) s.1.1.2.2 step).rot ((readMap (ofTable T) s.1.1.2.2 step).rot
      ((readMap (ofTable T) s.1.1.2.2 step).pair (stepDart step))) =
      (readMap (ofTable T) s.1.1.2.2 step).pair (stepDart step) ↔
      M.face (M.rot (stepDart step)) = M.pair (stepDart step) := by
    rw [hrot, hpair]
    exact w.hub_two_iff.symm
  refine ⟨fun hub hF => ?_, fun hterm => ?_⟩
  · have nt := mt eterm.mp hub
    have hcs : tag4CoreScale T X s step =
        T.tag4Scale X M hostIn legs root stem fringe (stepDart step) s.1.freshBase s.1.1 := by
      unfold tag4CoreScale
      rw [ite_eq_right nt]
      exact C₂.2.1
    rw [tag4Core_unfold, ite_eq_right nt, t4Ctx_readMap hM W hcn w]
    obtain ⟨e₁, e₂⟩ := tag4HP_run T M (stepDart step) s.1 s.2 (readDataTab (ofTable T) s.1.1.2.2 step) tab lt X val
      htab hlt (C₁.2.2.mpr hF)
    refine ⟨e₁.trans C₁.1, ?_, hcs⟩
    rw [e₂, C₁.2.1, hcs]
  · have ht := eterm.mpr hterm
    have bl := w.blackLeafAt_rot col (w.hub_two_iff.mp hterm)
    obtain ⟨eS, eE⟩ := tag2State_read (s := s.1) hM W hcn bl
    have hrd : (readMap (ofTable T) s.1.1.2.2 step).rot (stepDart step) = M.rot (stepDart step) := by rw [hrot]
    have hcore : tag4Core T tab lt s step = (T.tag2State M hostIn legs root stem fringe (M.rot (stepDart step)) s.1,
        s.2 * lt.q ^ tag2Exp M hostIn fringe (M.rot (stepDart step)) s.1.freshBase) := by
      rw [tag4Core_unfold, ite_eq_left ht, hrd, eS, eE]
    have hcs : tag4CoreScale T X s step =
        (T.q : K) ^ tag2Exp M hostIn fringe (M.rot (stepDart step)) s.1.freshBase := by
      unfold tag4CoreScale
      rw [ite_eq_left ht, hrd, eE]
    refine ⟨hcore, ?_, hcs⟩
    rw [hcore, hcs, map_mul, map_zpow, ← hlt.q]

end Core

end CoreProg

end SymPlGH.Record.Direct
