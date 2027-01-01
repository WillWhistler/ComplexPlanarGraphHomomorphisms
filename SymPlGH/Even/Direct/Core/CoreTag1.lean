module

public import SymPlGH.Even.Direct.Bigon.BigonTag1Next
public import SymPlGH.Even.Direct.Core.CoreTag3Read

/-!
# The move of tag 1 at a state and a row

Lemmas 14.9 and 14.34. The black bigon move reads the live map
and the drawing data only at the four darts of the bigon and its bare corners and at the two vertices of the bigon
(`ReplayTable.tag1State_congr`). At a state and a row of the schedule it is the move on the map and the table read off
the row and the drawing, and its ledger is multiplied by the inverse of the ledger of `q` (`tag1Core`). On a written
state at a row whose map is the live map these readers return the data of the state (`tag1Core_eq`), so the move at the
state and the row has the value of the state up to `q⁻¹`, writes the live map after the cut and is route-typed
(`tag1Core_next`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.UnitEquation SymPlGH.Source SymPlGH.Record.Direct.LiveMap

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The black bigon move reads the live map and the drawing data only at the bigon** (Lemma 14.9): at its darts `d`
and `e = face d`, at the bare corners `bx` and `ay`, and at the vertices of `d` and `e`. -/
theorem tag1State_congr (M M' : LiveMap) (hostIn hostIn' : ℕ → ℕ) (legs legs' : ℕ → List ℕ) (root root' : ℕ → ℕ)
    (stem stem' : ℕ → List StripLink) (fringe fringe' : ℕ → List FringeLeaf) (d : ℕ) (s : MacroState)
    (hcount : M'.count = M.count) (hrot : M'.rot = M.rot) (hpair : M'.pair = M.pair) (hname : M'.name = M.name)
    (hsd : M'.shore d = M.shore d) (hse : M'.shore (M.face d) = M.shore (M.face d))
    (hdata : ∀ i ∈ [d,M.face d,M.rotBefore (M.pair (M.face d)),M.rot (M.rot (M.face d))],
      hostIn' i = hostIn i ∧ root' i = root i ∧ stem' i = stem i)
    (hfd : fringe' d = fringe d) (hfe : fringe' (M.face d) = fringe (M.face d))
    (hlx : legs' (M.vertex d) = legs (M.vertex d))
    (hly : legs' (M.vertex (M.face d)) = legs (M.vertex (M.face d))) :
    T.tag1State M' hostIn' legs' root' stem' fringe' d s = T.tag1State M hostIn legs root stem fringe d s := by
  have hface : ∀ i, M'.face i = M.face i := fun i => by simp only [LiveMap.face,hrot,hpair]
  have hvertex : ∀ i, M'.vertex i = M.vertex i := fun i => by simp only [LiveMap.vertex,hcount,hrot]
  have hrotB : ∀ i, M'.rotBefore i = M.rotBefore i := fun i => by simp only [LiveMap.rotBefore,hcount,hrot]
  have hrot' : ∀ i, M'.rot i = M.rot i := fun i => by rw [hrot]
  have hpair' : ∀ i, M'.pair i = M.pair i := fun i => by rw [hpair]
  have hname' : ∀ i, M'.name i = M.name i := fun i => by rw [hname]
  obtain ⟨⟨h₁,r₁,s₁⟩,⟨h₂,r₂,s₂⟩,⟨h₃,r₃,s₃⟩,⟨h₄,r₄,s₄⟩⟩ :
      (hostIn' d = hostIn d ∧ root' d = root d ∧ stem' d = stem d) ∧
      (hostIn' (M.face d) = hostIn (M.face d) ∧ root' (M.face d) = root (M.face d) ∧
        stem' (M.face d) = stem (M.face d)) ∧
      (hostIn' (M.rotBefore (M.pair (M.face d))) = hostIn (M.rotBefore (M.pair (M.face d))) ∧
        root' (M.rotBefore (M.pair (M.face d))) = root (M.rotBefore (M.pair (M.face d))) ∧
        stem' (M.rotBefore (M.pair (M.face d))) = stem (M.rotBefore (M.pair (M.face d)))) ∧
      (hostIn' (M.rot (M.rot (M.face d))) = hostIn (M.rot (M.rot (M.face d))) ∧
        root' (M.rot (M.rot (M.face d))) = root (M.rot (M.rot (M.face d))) ∧
        stem' (M.rot (M.rot (M.face d))) = stem (M.rot (M.rot (M.face d)))) :=
    ⟨hdata _ (by simp),hdata _ (by simp),hdata _ (by simp),hdata _ (by simp)⟩
  unfold tag1State tag1Write tag1Events tag1Prepare tag1SideX tag1SideY tag1Interval tag1OthersX tag1OthersY
  simp only [hface,hvertex,hrotB,hrot',hpair',hname',hsd,hse,h₁,h₂,h₃,h₄,r₁,r₂,r₃,r₄,s₁,s₂,s₃,s₄,hfd,hfe,hlx,hly]

end ReplayTable

namespace CoreProg

open SymPlGH.Record SymPlGH.Record.Direct

section Core

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) {G : Type} [CommGroup G] {k : ℕ}
  (lt : ScaleLedgers G k)

/-- **The move of tag 1 at a state and a row of the schedule** (for Lemma 14.13): the black bigon move on the map
and the table read off the drawing and the row, at the dart of the row; the ledger is multiplied by the inverse of the
ledger of `q`. -/
def tag1Core (s : DirectState MacroState G k) (step : FieldedCheckerboardStep) : DirectState MacroState G k :=
  (T.tag1State (readMap (ofTable T) s.1.1.2.2 step) (tabHostIn (readDataTab (ofTable T) s.1.1.2.2 step))
    (tabLegs (readDataTab (ofTable T) s.1.1.2.2 step)) (tabRoot (readDataTab (ofTable T) s.1.1.2.2 step))
    (tabStem (readDataTab (ofTable T) s.1.1.2.2 step)) (tabFringe (readDataTab (ofTable T) s.1.1.2.2 step))
    (stepDart step) s.1,s.2 * lt.q⁻¹)

variable {T}

/-- **On a written state the move at a row whose map is the live map is the black bigon move of the
state** (for Lemma 14.13): the map read at the row has the rotation, the pairing and the names of
the live map and its shores at the
black darts, and the table agrees with the drawing data of the state at the black darts and the vertices. -/
theorem tag1Core_eq {M : LiveMap} {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ} {physical old : List MacroVertex}
    {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf} {step : FieldedCheckerboardStep}
    {fb sb : ℕ → Bool} (s : DirectState MacroState G k) (hM : M = LiveMap.ofSchedule step.1.1 fb sb)
    (W : WrittenData T M s.1.1 hostIn legs physical old root stem fringe) (hcn : CornerNodes T M s.1.1 hostIn)
    (bb : M.BlackBigonAt (stepDart step)) :
    tag1Core T lt s step = (T.tag1State M hostIn legs root stem fringe (stepDart step) s.1,s.2 * lt.q⁻¹) := by
  obtain ⟨-,inB,-,-,-,-,-,-,-,vx,vy⟩ :=
    blackBigon_darts T s.1.1 hostIn legs physical old root stem fringe W (stepDart step) bb
  have A := readDataTab_agree hM W hcn
  have hs : ∀ i ∈ M.blackDarts, (readMap (ofTable T) s.1.1.2.2 step).shore i = M.shore i := fun i hi => by
    show readShore (ofTable T) s.1.1.2.2 ((readMap (ofTable T) s.1.1.2.2 step).name i) = _
    rw [readMap_name hM]
    exact readShore_black hcn (corners_mem W) hi
  unfold tag1Core
  rw [ReplayTable.tag1State_congr T M (readMap (ofTable T) s.1.1.2.2 step) hostIn _ legs _ root _ stem _ fringe _
    (stepDart step) s.1 (readMap_count hM _) (readMap_rot hM _) (readMap_pair hM _) (readMap_name hM _)
    (hs _ (inB _ (by simp))) (hs _ (inB _ (by simp)))
    (fun i hi => ⟨A.hostIn i (inB i hi),A.root i (inB i hi),A.stem i (inB i hi)⟩)
    (A.fringe _ (inB _ (by simp))) (A.fringe _ (inB _ (by simp))) (A.legs _ vx) (A.legs _ vy)]

end Core

end CoreProg

end SymPlGH.Record.Direct
