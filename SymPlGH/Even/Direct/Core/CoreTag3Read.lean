module

public import SymPlGH.Even.Direct.Core.CoreFringeRead
public import SymPlGH.Even.Direct.Core.CoreTag3Shape

/-!
# The table and the darts of the move of tag 3, read off the state and the row

Theorem 14.10 and Lemmas 14.23 and 14.34: the program of the move of tag 3
(`tag3Program`) reads a table of the drawing data of the state and the darts of the move. Both are read off the drawing and
the row of the schedule: the table holds at every dart of the row the host ribbon, the legs, the root, the stem and the
fringe leaves read there (`readRec`, `readDataTab`), and the darts are those of the live map read at the row (`readMap`,
`t3Ctx`). So the move is a function of the state and the row (`tag3Core`).

On a written state at a row whose map is the live map, the table agrees with the drawing data of the state at the
black darts and the vertices (`readDataTab_agree`): the readers return them there (`read_black`, `legsAt_vertex`,
`fringeOf_black`). The darts of the move are those of the live map (`t3Ctx_readMap`): the map read at the row has the
rotation, the pairing and the names of the live map and its colours at the live darts and shores at the black ones,
and the darts of the move are black or read through these. So the move at the state and the row grows the state as
`MoveGrowth` asks and writes a route-typed shape of the live map after the cut (`tag3Core_moveGrowth`,
`tag3Core_next`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

/-! ## The darts of a face -/

/-- A dart of a run of a face is an iterate of the face successor from its start. -/
theorem LiveMap.mem_faceRun (M : LiveMap) (stop : ℕ) :
    ∀ (k start x : ℕ), x ∈ M.faceRun start stop k → ∃ j, x = M.face^[j] start
  | 0, _, _, h => by simp [LiveMap.faceRun] at h
  | k + 1, start, x, h => by
      unfold LiveMap.faceRun at h
      split_ifs at h with hs
      · simp at h
      · rcases List.mem_cons.mp h with rfl | h
        · exact ⟨0, rfl⟩
        · obtain ⟨j, rfl⟩ := LiveMap.mem_faceRun M stop k (M.face start) x h
          exact ⟨j + 1, (Function.iterate_succ_apply _ _ _).symm⟩

/-- The iterates of the face successor keep the black darts. -/
theorem LiveMap.Coloured.face_iterate_mem_blackDarts {M : LiveMap} (col : M.Coloured) {i : ℕ}
    (hi : i ∈ M.blackDarts) : ∀ j, M.face^[j] i ∈ M.blackDarts
  | 0 => hi
  | j + 1 => by
      rw [Function.iterate_succ_apply']
      exact col.face_mem_blackDarts (col.face_iterate_mem_blackDarts hi j)

namespace CoreProg

open SymPlGH SymPlGH.NativeOwner SymPlGH.UnitEquation SymPlGH.Source SymPlGH.Source.MapCode
open SymPlGH.Record SymPlGH.Record.Direct SymPlGH.Record.Direct.LiveMap

/-! ## The table read off the drawing and the row -/

section Read

variable (C : CoreLabels) (vs : List MacroVertex) (step : FieldedCheckerboardStep)

/-- **The drawing data read at a dart**: the host ribbon read by its corner, the COPY legs, the root and the stem of
its corner, and its fringe leaves. -/
def readRec (i : ℕ) : DartData :=
  (hostInOf C vs step i, legsAt C vs step i, rootOf C vs step i, stemOf C vs step i, fringeOf C vs step i)

/-- **The table of drawing data read off the drawing and the row**: the data read at every dart of the row. -/
def readDataTab : DataTab :=
  ((List.range (stepRot step).length).map fun i => (i, readRec C vs step i), readRec C vs step 0)

/-- The table entry at an index of the rotation is the record read there. -/
theorem tabAt_readDataTab {i : ℕ} (hi : i < (stepRot step).length) :
    tabAt (readDataTab C vs step) i = readRec C vs step i := by
  simp [tabAt, readDataTab, lookup_map_keys, hi]

end Read

/-! ## The written state at the row -/

section Written

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} {M : LiveMap} {m : Macro} {hostIn : ℕ → ℕ}
  {legs : ℕ → List ℕ} {physical old : List MacroVertex} {root : ℕ → ℕ} {stem : ℕ → List StripLink}
  {fringe : ℕ → List FringeLeaf} {step : FieldedCheckerboardStep} {fb sb : ℕ → Bool}

/-- **The table read off a written state at a row whose map is the live map agrees with its drawing data** at the
black darts and the vertices. -/
theorem readDataTab_agree (hM : M = LiveMap.ofSchedule step.1.1 fb sb)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (hcn : CornerNodes T M m hostIn) :
    M.DataAgree hostIn (tabHostIn (readDataTab (ofTable T) m.2.2 step)) legs
      (tabLegs (readDataTab (ofTable T) m.2.2 step)) root (tabRoot (readDataTab (ofTable T) m.2.2 step)) stem
      (tabStem (readDataTab (ofTable T) m.2.2 step)) fringe (tabFringe (readDataTab (ofTable T) m.2.2 step)) := by
  have col := W.coloured
  have hcount : (stepRot step).length = M.count := by subst hM; rfl
  have hB : ∀ i ∈ M.blackDarts, tabAt (readDataTab (ofTable T) m.2.2 step) i = readRec (ofTable T) m.2.2 step i :=
    fun i hi => tabAt_readDataTab _ _ _ (by rw [hcount]; exact ((M.mem_blackDarts i).mp hi).1)
  refine ⟨fun i hi => ?_, fun v hv => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · rw [tabHostIn, hB i hi]
    exact (read_black hM W hcn hi).1
  · simp only [LiveMap.vertexReps, LiveMap.darts, List.mem_filter, List.mem_range, decide_eq_true_eq] at hv
    obtain ⟨hvlt, hvv⟩ := hv
    have hj : (if M.black v then v else M.rot v) ∈ M.blackDarts := by
      cases hb : M.black v
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact (M.mem_blackDarts _).mpr ⟨col.rotLt v hvlt, by rw [col.black_rot v hvlt, hb]; rfl⟩
      · simp only [↓reduceIte]
        exact (M.mem_blackDarts _).mpr ⟨hvlt, hb⟩
    have hjv : M.vertex (if M.black v then v else M.rot v) = v := by
      split_ifs
      · exact hvv
      · rw [col.vertex_rot v hvlt, hvv]
    rw [tabLegs, tabAt_readDataTab _ _ _ (by rw [hcount]; exact hvlt)]
    have h := legsAt_vertex hM W hcn hj
    rw [hjv] at h
    exact h
  · rw [tabRoot, hB i hi]
    exact (read_black hM W hcn hi).2.1
  · rw [tabStem, hB i hi]
    exact (read_black hM W hcn hi).2.2
  · rw [tabFringe, hB i hi]
    exact fringeOf_black hM W hcn hi

/-- **The darts of the move of tag 3 read at the row are those of the live map**, at a white bigon of a written state
at a row whose map is the live map. -/
theorem t3Ctx_readMap (hM : M = LiveMap.ofSchedule step.1.1 fb sb)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (hcn : CornerNodes T M m hostIn) {d : ℕ}
    (bg : M.WhiteBigonAt d) : t3Ctx (readMap (ofTable T) m.2.2 step) d = t3Ctx M d := by
  have col := W.coloured
  have hcorners := corners_mem W
  have hcount := readMap_count (T := T) hM m.2.2
  have hrot := readMap_rot (T := T) hM m.2.2
  have hpair := readMap_pair (T := T) hM m.2.2
  have hname := readMap_name (T := T) hM m.2.2
  set M' := readMap (ofTable T) m.2.2 step with hM'
  have hblack : ∀ i < M.count, M'.black i = M.black i := fun i hi => readMap_black hM hcn hcorners hi
  have hshore : ∀ i ∈ M.blackDarts, M'.shore i = M.shore i := fun i hi => by
    show readShore (ofTable T) m.2.2 (M'.name i) = M.shore i
    rw [hname]
    exact readShore_black hcn hcorners hi
  have hface : ∀ i, M'.face i = M.face i := fun i => by simp only [LiveMap.face, hrot, hpair]
  have hvertex : ∀ i, M'.vertex i = M.vertex i := fun i => by simp only [LiveMap.vertex, hcount, hrot]
  have hrotB : ∀ i, M'.rotBefore i = M.rotBefore i := fun i => by simp only [LiveMap.rotBefore, hcount, hrot]
  have hdarts : M'.blackDarts = M.blackDarts := by
    simp only [LiveMap.blackDarts, LiveMap.darts, hcount]
    exact List.filter_congr fun i hi => by rw [hblack i (List.mem_range.mp hi)]
  have hafter : ∀ i, M'.vertexAfter i = M.vertexAfter i := fun i => by
    simp only [LiveMap.vertexAfter, hdarts, hvertex, hrot]
  have hctx : ∀ i ∈ M.blackDarts, dartCtx M' i = dartCtx M i := fun i hi => by
    simp only [dartCtx, hface, hpair, hrotB, hshore i hi, hname, hvertex]
  obtain ⟨-, -, -, pdlt, -, -, -, pdb, -, -, -, -, -⟩ := bg.facts col
  have hpd : M.pair d ∈ M.blackDarts := (M.mem_blackDarts _).mpr ⟨pdlt, pdb⟩
  have hP : M'.bigonP d = M.bigonP d := by simp only [LiveMap.bigonP, hshore _ hpd, hface, hpair]
  have hQ : M'.bigonQ d = M.bigonQ d := by simp only [LiveMap.bigonQ, hshore _ hpd, hface, hpair]
  obtain ⟨⟨pB, qB, fpB, fqB⟩, -, -, -⟩ := bg.byShore col W.shored
  have hrun : ∀ (k a b : ℕ), M'.faceRun a b k = M.faceRun a b k := by
    intro k
    induction k with
    | zero => intro a b; rfl
    | succ k ih => intro a b; simp only [LiveMap.faceRun, hface, ih]
  have hchord : M'.chordDarts d = M.chordDarts d := by
    simp only [LiveMap.chordDarts, LiveMap.chordRun, hQ, hface, hcount, hrun]
  have hchordB : ∀ o ∈ M.chordDarts d, o ∈ M.blackDarts := by
    intro o ho
    rcases List.mem_cons.mp ho with rfl | ho
    · exact fqB
    · obtain ⟨j, rfl⟩ := M.mem_faceRun _ _ _ _ ho
      exact col.face_iterate_mem_blackDarts (col.face_mem_blackDarts (col.face_mem_blackDarts qB)) j
  have hcc : chordCtx M' d = chordCtx M d := by
    unfold chordCtx
    rw [hchord, hP, hQ, hface, hface, hctx _ pB, hctx _ qB, hctx _ fpB, hctx _ fqB]
    congr 1
    exact List.map_congr_left fun o ho => by rw [hshore o (hchordB o ho), hname]
  unfold t3Ctx
  rw [hcc, hP, hQ, hface, hface, hafter, hafter, hctx _ pB, hctx _ qB, hctx _ fqB, hctx _ fpB]

end Written

/-! ## The move at a state and a row -/

section Core

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (tab : FuseTables) {G : Type} [CommGroup G]
  [Fintype (CommGroup.torsion G)] {k : ℕ} (lt : ScaleLedgers G k)

/-- **The move of tag 3 at a state and a row of the schedule**: the program of the move on the state, the table read
off its drawing and the row, and the darts of the move read off the live map of the row at the dart of the row. -/
def tag3Core (s : DirectState MacroState G k) (step : FieldedCheckerboardStep) : DirectState MacroState G k :=
  (tag3Program tab lt (ofTable T) (CompileProg.physList T)).run ((s.1, s.2), (readDataTab (ofTable T) s.1.1.2.2 step,
    t3Ctx (readMap (ofTable T) s.1.1.2.2 step) (stepDart step)))

variable {T}

open scoped Classical in
/-- **The move of tag 3 at a state and a row grows the state as `MoveGrowth` asks** (Lemma 14.23):
at a written route-typed
shape whose corner-labelled nodes on the live legs are the corners, at a row whose map is the live map and whose dart
is a white bigon, with tables and ledgers of the folded extraction. -/
theorem tag3Core_moveGrowth [CharZero K] (X : T.FoldedExtraction) (val : ScalarLedger G k →* K)
    (inj : Function.Injective val) (htab : tab.Correct T X) (hlt : lt.Correct X val) {C Cq : ℕ}
    (hX : X.FactorsRep val C) (hq : LedgerRep val Cq (T.q : K)) (entrance : MacroState) (M M' : LiveMap)
    (s : DirectState MacroState G k) (step : FieldedCheckerboardStep) {fb sb : ℕ → Bool}
    (hM : M = LiveMap.ofSchedule step.1.1 fb sb) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (shape : Shape T entrance M s.1 hostIn legs [] physical old)
    (hcn : CornerNodes T M s.1.1 hostIn) (col : M.Coloured)
    (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i)
    (bg : M.WhiteBigonAt (stepDart step)) (col' : M'.Coloured)
    (sh' : ∀ i < M'.count, M'.shore (M'.rot i) = M'.shore i ∧ M'.shore (M'.pair i) = !M'.shore i)
    (cut : M.CutStep M' (dartCrosswalk M.count (M.bigonErased (stepDart step)))
      (fun o => M.bigonSplice (stepDart step) (M.rot o)) M.pair)
    {R : RouteTyping} (P : T.PhysicalOne R) (FR : X.FuseRouteTyped R) (typed : s.1.RouteTyped T R)
    (vacOne : ∀ s', ∀ ω ∈ T.vacua s', R.listOne ω = false)
    (vacTypes : ∀ s', ∀ ω ∈ T.vacua s', ∀ t ∈ R.types ω, t = (([] : Word), [(X.vacLetter ω, true)]))
    (vacPorts : ∀ v ∈ old, T.VacuumNode v → ∃ ω r, v = (.inl ω, [(r, false)]))
    (cupsOld : ∀ v ∈ old, ∀ vb va J₀, v.1 = .inr (.comp (.tensor vb va) J₀) →
      (∀ w, vb = .cup w → MagicBlocks.OnWord T.oldLetters (s.1.1.1.word w)) ∧
        ∀ w, va = .cup w → MagicBlocks.OnWord T.oldLetters (s.1.1.1.word w))
    {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf} {rf : ℕ → ℕ}
    (W : WrittenData T M s.1.1 hostIn legs physical old root stem fringe)
    (F : StemFaces T M s.1.1 old stem fringe rf) {n : ℕ} (hn : M.count ≤ n) :
    MoveGrowth T (tag3GrowthConst X.vacLetters.length
      (∑ t : CommGroup.torsion G, (finiteTypeBitEncoding (CommGroup.torsion G)).size t) k C Cq) n s
      (tag3Core T tab lt s step) := by
  unfold tag3Core
  rw [t3Ctx_readMap hM W hcn bg]
  exact tag3P_moveGrowth tab lt X val inj htab hlt hX hq entrance M M' s hostIn legs physical old shape col sh bg col'
    sh' cut P FR typed vacOne vacTypes vacPorts cupsOld W F hn _ (readDataTab_agree hM W hcn)

/-- **The move of tag 3 at a state and a row writes the live map after the cut** (for Lemma 14.13): its
state has the value of the state up to `tag3Scale · q⁻¹` at the drawing data read off the state and the row, the scale
a unit, is a shape of the live map after the cut, and is route-typed. -/
theorem tag3Core_next [CharZero K] (X : T.FoldedExtraction) (val : ScalarLedger G k →* K)
    (htab : tab.Correct T X) (hlt : lt.Correct X val) (entrance : MacroState) (M M' : LiveMap)
    (s : DirectState MacroState G k) (step : FieldedCheckerboardStep) {fb sb : ℕ → Bool}
    (hM : M = LiveMap.ofSchedule step.1.1 fb sb) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (shape : Shape T entrance M s.1 hostIn legs [] physical old)
    (hcn : CornerNodes T M s.1.1 hostIn) (col : M.Coloured)
    (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i)
    (bg : M.WhiteBigonAt (stepDart step)) (col' : M'.Coloured)
    (sh' : ∀ i < M'.count, M'.shore (M'.rot i) = M'.shore i ∧ M'.shore (M'.pair i) = !M'.shore i)
    (cut : M.CutStep M' (dartCrosswalk M.count (M.bigonErased (stepDart step)))
      (fun o => M.bigonSplice (stepDart step) (M.rot o)) M.pair)
    {R : RouteTyping} (P : T.PhysicalOne R) (FR : X.FuseRouteTyped R) (typed : s.1.RouteTyped T R)
    (vacOne : ∀ s', ∀ ω ∈ T.vacua s', R.listOne ω = false)
    (vacTypes : ∀ s', ∀ ω ∈ T.vacua s', ∀ t ∈ R.types ω, t = (([] : Word), [(X.vacLetter ω, true)]))
    (vacPorts : ∀ v ∈ old, T.VacuumNode v → ∃ ω r, v = (.inl ω, [(r, false)]))
    (cupsOld : ∀ v ∈ old, ∀ vb va J₀, v.1 = .inr (.comp (.tensor vb va) J₀) →
      (∀ w, vb = .cup w → MagicBlocks.OnWord T.oldLetters (s.1.1.1.word w)) ∧
        ∀ w, va = .cup w → MagicBlocks.OnWord T.oldLetters (s.1.1.1.word w))
    {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf} {rf : ℕ → ℕ}
    (W : WrittenData T M s.1.1 hostIn legs physical old root stem fringe)
    (F : StemFaces T M s.1.1 old stem fringe rf) :
    ∃ (hostIn' : ℕ → ℕ) (legs' : ℕ → List ℕ) (physical' old' : List MacroVertex),
      macroDenote T.alphabet s.1.1 = T.tag3Scale X M (tabHostIn (readDataTab (ofTable T) s.1.1.2.2 step))
        (tabLegs (readDataTab (ofTable T) s.1.1.2.2 step)) (tabRoot (readDataTab (ofTable T) s.1.1.2.2 step))
        (tabStem (readDataTab (ofTable T) s.1.1.2.2 step)) (tabFringe (readDataTab (ofTable T) s.1.1.2.2 step))
        (stepDart step) s.1 * (T.q : K)⁻¹ * macroDenote T.alphabet (tag3Core T tab lt s step).1.1 ∧
      T.tag3Scale X M (tabHostIn (readDataTab (ofTable T) s.1.1.2.2 step))
        (tabLegs (readDataTab (ofTable T) s.1.1.2.2 step)) (tabRoot (readDataTab (ofTable T) s.1.1.2.2 step))
        (tabStem (readDataTab (ofTable T) s.1.1.2.2 step)) (tabFringe (readDataTab (ofTable T) s.1.1.2.2 step))
        (stepDart step) s.1 ≠ 0 ∧
      Shape T entrance M' (tag3Core T tab lt s step).1 hostIn' legs' [] physical' old' ∧
      (tag3Core T tab lt s step).1.RouteTyped T R := by
  unfold tag3Core
  rw [t3Ctx_readMap hM W hcn bg]
  exact tag3P_next tab lt X val htab hlt entrance M M' s hostIn legs physical old shape col sh bg col' sh' cut P FR
    typed vacOne vacTypes vacPorts cupsOld W F _ (readDataTab_agree hM W hcn)

/-- **The ledger after the move of tag 3 at a state and a row** (for Lemma 14.13): its value is the value
of the ledger of the state times the scale of the gather at the drawing data read off the state and the row and
`q⁻¹`. -/
theorem tag3Core_ledger (X : T.FoldedExtraction) (val : ScalarLedger G k →* K) (htab : tab.Correct T X)
    (hlt : lt.Correct X val) (entrance : MacroState) (M : LiveMap) (s : DirectState MacroState G k)
    (step : FieldedCheckerboardStep) {fb sb : ℕ → Bool} (hM : M = LiveMap.ofSchedule step.1.1 fb sb)
    (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex)
    (shape : Shape T entrance M s.1 hostIn legs [] physical old) (hcn : CornerNodes T M s.1.1 hostIn)
    (col : M.Coloured) (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i)
    (bg : M.WhiteBigonAt (stepDart step)) {R : RouteTyping} (P : T.PhysicalOne R) (typed : s.1.RouteTyped T R)
    (vacOne : ∀ s', ∀ ω ∈ T.vacua s', R.listOne ω = false)
    (vacTypes : ∀ s', ∀ ω ∈ T.vacua s', ∀ t ∈ R.types ω, t = (([] : Word), [(X.vacLetter ω, true)]))
    (vacPorts : ∀ v ∈ old, T.VacuumNode v → ∃ ω r, v = (.inl ω, [(r, false)]))
    (cupsOld : ∀ v ∈ old, ∀ vb va J₀, v.1 = .inr (.comp (.tensor vb va) J₀) →
      (∀ w, vb = .cup w → MagicBlocks.OnWord T.oldLetters (s.1.1.1.word w)) ∧
        ∀ w, va = .cup w → MagicBlocks.OnWord T.oldLetters (s.1.1.1.word w))
    {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf} {rf : ℕ → ℕ}
    (W : WrittenData T M s.1.1 hostIn legs physical old root stem fringe)
    (F : StemFaces T M s.1.1 old stem fringe rf) :
    val (tag3Core T tab lt s step).2 = val s.2 * T.tag3Scale X M (tabHostIn (readDataTab (ofTable T) s.1.1.2.2 step))
      (tabLegs (readDataTab (ofTable T) s.1.1.2.2 step)) (tabRoot (readDataTab (ofTable T) s.1.1.2.2 step))
      (tabStem (readDataTab (ofTable T) s.1.1.2.2 step)) (tabFringe (readDataTab (ofTable T) s.1.1.2.2 step))
      (stepDart step) s.1 * (T.q : K)⁻¹ := by
  unfold tag3Core
  rw [t3Ctx_readMap hM W hcn bg]
  exact (tag3P_shape_run tab lt X val htab hlt entrance M s hostIn legs physical old shape col sh bg P typed vacOne
    vacTypes vacPorts cupsOld W F _ (readDataTab_agree hM W hcn)).2

end Core

end CoreProg

end SymPlGH.Record.Direct
