module

public import SymPlGH.Even.Direct.Degree.DegreeTwoFacesA
public import SymPlGH.Even.Direct.Core.CoreTag3Read

/-!
# The move of tag 0 in the case A at a state and a row

Lemmas 14.8 and 14.34. The degree-two move of case A
reads the live map and the drawing data only at the darts `dz`, `dx` and `dx'` of the move and at the vertices `x` and
`x'` (`ReplayTable.tag0StateA_congr`). From a route-typed state it writes a route-typed state
(`ReplayTable.tag0StateA_routeTyped`). At a state and a row of the schedule it is the move on the map and the table read
off the row and the drawing (`tag0ACore`). On a written state at a row whose map is the live map these readers return
the data of the state (`tag0ACore_eq`), so the move at the state and the row has the value of the state, writes the
live map after the cut and is route-typed (`tag0ACore_next`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Record.Direct.LiveMap

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The degree-two move of case A reads the live map and the drawing data only at the move** (for Lemma 14.13): at
the darts `dz`, `dx` and `dx'`, at the fringe leaves of `dz` and `dx`, and at the COPY nodes of `x` and `x'`. -/
theorem tag0StateA_congr (M M' : LiveMap) (hostIn hostIn' : ℕ → ℕ) (legs legs' : ℕ → List ℕ) (root root' : ℕ → ℕ)
    (stem stem' : ℕ → List StripLink) (fringe fringe' : ℕ → List FringeLeaf) (d : ℕ) (s : MacroState)
    (hcount : M'.count = M.count) (hrot : M'.rot = M.rot) (hpair : M'.pair = M.pair) (hname : M'.name = M.name)
    (hb : M'.black d = M.black d)
    (hs : M'.shore (M.pair (M.rot (M.degreeTwoBlack d))) = M.shore (M.pair (M.rot (M.degreeTwoBlack d))))
    (hdata : ∀ i ∈ [M.degreeTwoBlack d,M.pair (M.rot (M.degreeTwoBlack d)),M.face (M.degreeTwoBlack d)],
      hostIn' i = hostIn i ∧ root' i = root i ∧ stem' i = stem i)
    (hfz : fringe' (M.degreeTwoBlack d) = fringe (M.degreeTwoBlack d))
    (hfx : fringe' (M.pair (M.rot (M.degreeTwoBlack d))) = fringe (M.pair (M.rot (M.degreeTwoBlack d))))
    (hlx : legs' (M.vertex (M.pair (M.rot (M.degreeTwoBlack d)))) =
      legs (M.vertex (M.pair (M.rot (M.degreeTwoBlack d)))))
    (hlx' : legs' (M.vertex (M.face (M.degreeTwoBlack d))) = legs (M.vertex (M.face (M.degreeTwoBlack d)))) :
    T.tag0StateA M' hostIn' legs' root' stem' fringe' d s = T.tag0StateA M hostIn legs root stem fringe d s := by
  have hdz : M'.degreeTwoBlack d = M.degreeTwoBlack d := by simp only [LiveMap.degreeTwoBlack,hb,hrot]
  have hface : ∀ i, M'.face i = M.face i := fun i => by simp only [LiveMap.face,hrot,hpair]
  have hvertex : ∀ i, M'.vertex i = M.vertex i := fun i => by simp only [LiveMap.vertex,hcount,hrot]
  have hrot' : ∀ i, M'.rot i = M.rot i := fun i => by rw [hrot]
  have hpair' : ∀ i, M'.pair i = M.pair i := fun i => by rw [hpair]
  have hname' : ∀ i, M'.name i = M.name i := fun i => by rw [hname]
  obtain ⟨⟨h₁,r₁,s₁⟩,⟨h₂,r₂,s₂⟩,⟨h₃,r₃,s₃⟩⟩ :
      (hostIn' (M.degreeTwoBlack d) = hostIn (M.degreeTwoBlack d) ∧
        root' (M.degreeTwoBlack d) = root (M.degreeTwoBlack d) ∧
        stem' (M.degreeTwoBlack d) = stem (M.degreeTwoBlack d)) ∧
      (hostIn' (M.pair (M.rot (M.degreeTwoBlack d))) = hostIn (M.pair (M.rot (M.degreeTwoBlack d))) ∧
        root' (M.pair (M.rot (M.degreeTwoBlack d))) = root (M.pair (M.rot (M.degreeTwoBlack d))) ∧
        stem' (M.pair (M.rot (M.degreeTwoBlack d))) = stem (M.pair (M.rot (M.degreeTwoBlack d)))) ∧
      (hostIn' (M.face (M.degreeTwoBlack d)) = hostIn (M.face (M.degreeTwoBlack d)) ∧
        root' (M.face (M.degreeTwoBlack d)) = root (M.face (M.degreeTwoBlack d)) ∧
        stem' (M.face (M.degreeTwoBlack d)) = stem (M.face (M.degreeTwoBlack d))) :=
    ⟨hdata _ (by simp),hdata _ (by simp),hdata _ (by simp)⟩
  unfold tag0StateA tag0WriteASwept tag0WriteA tag0EventsA tag0PassA tag0Rename tag0PathA
  simp only [hdz,hface,hvertex,hrot',hpair',hname',hs,h₁,h₂,h₃,r₁,r₂,r₃,s₁,s₂,s₃,hfz,hfx,hlx,hlx']

/-- **The replay state after the move of case A is route typed** (for Lemma 14.13): from a
route-typed written state, for every typing of the route whose physical labels are of list `1`. -/
theorem tag0StateA_routeTyped (R : RouteTyping) (P : T.PhysicalOne R) (M : LiveMap) (s : MacroState)
    (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) (d : ℕ) (z : M.DegreeTwoAt d)
    (h₁ : (legs (M.vertex (M.pair (M.rot (M.degreeTwoBlack d))))).length ≠ 1)
    (h₂ : (legs (M.vertex (M.face (M.degreeTwoBlack d)))).length ≠ 1)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) (h : s.RouteTyped T R) :
    (T.tag0StateA M hostIn legs root stem fringe d s).RouteTyped T R :=
  routeTyped_of_typedStep T R s _ h W.wf (T.tag0WriteASwept_typed R P M s.1 hostIn legs physical old root stem fringe W
    d z h₁ h₂ mates s.freshBase fun _ hx => s.drawingName_lt_freshBase hx)

end ReplayTable

namespace CoreProg

open SymPlGH.Record SymPlGH.Record.Direct

section Core

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) {G : Type} [CommGroup G] {k : ℕ}

/-- **The move of tag 0 in the case A at a state and a row of the schedule** (for Lemma 14.13): the
degree-two move on the map and the table read off the drawing and the row, at the dart of the row. -/
def tag0ACore (s : DirectState MacroState G k) (step : FieldedCheckerboardStep) : DirectState MacroState G k :=
  (T.tag0StateA (readMap (ofTable T) s.1.1.2.2 step) (tabHostIn (readDataTab (ofTable T) s.1.1.2.2 step))
    (tabLegs (readDataTab (ofTable T) s.1.1.2.2 step)) (tabRoot (readDataTab (ofTable T) s.1.1.2.2 step))
    (tabStem (readDataTab (ofTable T) s.1.1.2.2 step)) (tabFringe (readDataTab (ofTable T) s.1.1.2.2 step))
    (stepDart step) s.1,s.2)

variable {T}

/-- **On a written state the move at a row whose map is the live map is the degree-two move of case A of the state**
(for Lemma 14.13): the map read at the row has the rotation, the pairing and the names of the live map and its
shores and colours at the black darts, and the table agrees with the drawing data of the state at the black darts and
the vertices. -/
theorem tag0ACore_eq {M : LiveMap} {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ} {physical old : List MacroVertex}
    {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf} {step : FieldedCheckerboardStep}
    {fb sb : ℕ → Bool} (s : DirectState MacroState G k) (hM : M = LiveMap.ofSchedule step.1.1 fb sb)
    (W : WrittenData T M s.1.1 hostIn legs physical old root stem fringe) (hcn : CornerNodes T M s.1.1 hostIn)
    (z : M.DegreeTwoAt (stepDart step)) :
    tag0ACore T s step = (T.tag0StateA M hostIn legs root stem fringe (stepDart step) s.1,s.2) := by
  have col := W.coloured
  have D := tagB_darts col z
  dsimp only at D
  obtain ⟨dzB,dxB,dx'B,-⟩ := D
  have A := readDataTab_agree hM W hcn
  have hs : ∀ i ∈ M.blackDarts, (readMap (ofTable T) s.1.1.2.2 step).shore i = M.shore i := fun i hi => by
    show readShore (ofTable T) s.1.1.2.2 ((readMap (ofTable T) s.1.1.2.2 step).name i) = _
    rw [readMap_name hM]
    exact readShore_black hcn (corners_mem W) hi
  have inB : ∀ i ∈ [M.degreeTwoBlack (stepDart step),M.pair (M.rot (M.degreeTwoBlack (stepDart step))),
      M.face (M.degreeTwoBlack (stepDart step))], i ∈ M.blackDarts := by
    intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl | rfl | rfl
    · exact dzB
    · exact dxB
    · exact dx'B
  have vrep : ∀ i ∈ M.blackDarts, M.vertex i ∈ M.vertexReps := fun i hi =>
    col.vertex_mem_reps i ((M.mem_blackDarts i).mp hi).1
  unfold tag0ACore
  rw [ReplayTable.tag0StateA_congr T M (readMap (ofTable T) s.1.1.2.2 step) hostIn _ legs _ root _ stem _ fringe _
    (stepDart step) s.1 (readMap_count hM _) (readMap_rot hM _) (readMap_pair hM _) (readMap_name hM _)
    (readMap_black hM hcn (corners_mem W) z.lt) (hs _ dxB)
    (fun i hi => ⟨A.hostIn i (inB i hi),A.root i (inB i hi),A.stem i (inB i hi)⟩)
    (A.fringe _ dzB) (A.fringe _ dxB) (A.legs _ (vrep _ dxB)) (A.legs _ (vrep _ dx'B))]

/-- **The move of tag 0 in the case A at a state and a row writes the live map after the cut** (for
Lemma 14.13): its state has the value of the state and the same ledger, it is a shape of the live map
after the cut, and it is route-typed. -/
theorem tag0ACore_next (entrance : MacroState) (M M' : LiveMap) (s : DirectState MacroState G k)
    (step : FieldedCheckerboardStep) {fb sb : ℕ → Bool} (hM : M = LiveMap.ofSchedule step.1.1 fb sb)
    (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex)
    (shape : Shape T entrance M s.1 hostIn legs [] physical old) (hcn : CornerNodes T M s.1.1 hostIn)
    (z : M.DegreeTwoAt (stepDart step))
    (h₁ : (legs (M.vertex (M.pair (M.rot (M.degreeTwoBlack (stepDart step)))))).length ≠ 1)
    (h₂ : (legs (M.vertex (M.face (M.degreeTwoBlack (stepDart step))))).length ≠ 1) (col' : M'.Coloured)
    (sh' : ∀ i < M'.count, M'.shore (M'.rot i) = M'.shore i ∧ M'.shore (M'.pair i) = !M'.shore i)
    (cut : M.CutStep M' (dartCrosswalk M.count (M.vertexErased (stepDart step)))
      (fun o => M.vertexSplice (stepDart step) (M.rot o)) M.pair)
    {R : RouteTyping} (P : T.PhysicalOne R) (typed : s.1.RouteTyped T R)
    {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf} {rf : ℕ → ℕ}
    (W : WrittenData T M s.1.1 hostIn legs physical old root stem fringe) (F : StemFaces T M s.1.1 old stem fringe rf) :
    ∃ (hostIn' : ℕ → ℕ) (legs' : ℕ → List ℕ) (physical' old' : List MacroVertex),
      macroDenote T.alphabet s.1.1 = macroDenote T.alphabet (tag0ACore T s step).1.1 ∧
      (tag0ACore T s step).2 = s.2 ∧
      Shape T entrance M' (tag0ACore T s step).1 hostIn' legs' [] physical' old' ∧
      (tag0ACore T s step).1.RouteTyped T R := by
  rw [tag0ACore_eq s hM W hcn z]
  have hb : ∀ x ∈ s.1.1.2.1.map Prod.fst, x < s.1.freshBase := fun _ hx => s.1.drawingName_lt_freshBase hx
  refine ⟨_,_,_,_,(T.tag0WriteASwept_value M s.1.1 hostIn legs physical old root stem fringe W (stepDart step) z h₁ h₂
    T.matesOn_old s.1.freshBase hb).1,rfl,
    Shape.tag0StateA_next_of T entrance M M' s.1 hostIn legs physical old shape W F (stepDart step) z h₁ h₂ col' sh'
      cut,
    T.tag0StateA_routeTyped R P M s.1 hostIn legs physical old root stem fringe W (stepDart step) z h₁ h₂
      T.matesOn_old typed⟩

end Core

end CoreProg

end SymPlGH.Record.Direct
