module

public import SymPlGH.Even.Direct.Core.CoreTag0AProg
public import SymPlGH.Even.Direct.Core.CoreSoundTag0
public import SymPlGH.Even.Direct.Degree.DegreeTwoFacesC

/-!
# The move of tag 0 at a state and a row

Lemmas 14.8 and 14.34. The move of tag 0 contracts the
degree-two vertex `z` of the row. Its case is read off the COPY nodes of the neighbours `x` and `x'` of `z` in the table
of the drawing (`tag0Core`): case B when the COPY node of `x` has one leg, case C when that of `x'` has one leg, case A
otherwise. It is one program (`tag0Program`, `tag0Program_run`). On a written state at a row whose map is the live map these are
the legs of the COPY nodes of the state (`tag0Core_eq_ite`). On a written shape there the move has the value of the
state and keeps its ledger, writes the live map after the cut and is route-typed (`tag0Core_next`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CoreProg

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record SymPlGH.Record.Direct SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)

section Core

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) {G : Type} [CommGroup G] {k : ℕ}

/-- **The move of tag 0 at a state and a row** (for Lemma 14.13): case B when the COPY node of `x`
read off the drawing has one
leg, case C when that of `x'` has one leg, case A otherwise. -/
def tag0Core (s : DirectState MacroState G k) (step : FieldedCheckerboardStep) : DirectState MacroState G k :=
  let M := readMap (ofTable T) s.1.1.2.2 step
  let dz := M.degreeTwoBlack (stepDart step)
  if (legsAt (ofTable T) s.1.1.2.2 step (M.vertex (M.pair (M.rot dz)))).length = 1 then tag0BCore T s step
  else if (legsAt (ofTable T) s.1.1.2.2 step (M.vertex (M.face dz))).length = 1 then tag0CCore T s step
  else tag0ACore T s step

/-- **The move of tag 0 as one program**: the program of case B, of case C or of case A after the legs of the COPY
nodes of `x` and `x'` read in the table. -/
def tag0Program [Fintype (CommGroup.torsion G)] (C : CoreLabels) :
    Program (CoreI G k) (DirectState MacroState G k) (coreIB G k) (directStateBits macroStateBits G k) :=
  ifProgram (eqP (lengthProgram (cLegsAt C (cVertex (cDx C)))) (natProgram 1)) (tag0BP C)
    (ifProgram (eqP (lengthProgram (cLegsAt C (cVertex (cDx' C)))) (natProgram 1)) (tag0CP C) (tag0ACP C))

/-- **The program of the move of tag 0 is the move** (`tag0Core`). -/
theorem tag0Program_run [Fintype (CommGroup.torsion G)] (s : DirectState MacroState G k) (step : FieldedCheckerboardStep) :
    (tag0Program (ofTable T)).run (s,step) = tag0Core T s step := by
  simp only [tag0Program,ifProgram_run,eqP_run,lengthProgram_run,natProgram_run,cLegsAt_run,cVertex_run (ofTable T),cDx_run,cDx'_run,
    tag0BP_run,tag0CP_run,tag0ACP_run,tag0Core,decide_eq_true_eq]

variable {T}

/-- **The case of the move of tag 0 on a written state** at a row whose map is the live map is read off the legs of the
COPY nodes of `x` and `x'`. -/
theorem tag0Core_eq_ite {M : LiveMap} {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ} {physical old : List MacroVertex}
    {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf} {step : FieldedCheckerboardStep}
    {fb sb : ℕ → Bool} (s : DirectState MacroState G k) (hM : M = LiveMap.ofSchedule step.1.1 fb sb)
    (W : WrittenData T M s.1.1 hostIn legs physical old root stem fringe) (hcn : CornerNodes T M s.1.1 hostIn)
    (z : M.DegreeTwoAt (stepDart step)) :
    tag0Core T s step = if (legs (M.vertex (M.pair (M.rot (M.degreeTwoBlack (stepDart step)))))).length = 1
      then tag0BCore T s step else if (legs (M.vertex (M.face (M.degreeTwoBlack (stepDart step))))).length = 1
      then tag0CCore T s step else tag0ACore T s step := by
  have D := tagB_darts W.coloured z
  dsimp only at D
  obtain ⟨-,dxB,dx'B,-⟩ := D
  -- the map read at the row at the darts of the move
  have hrot := readMap_rot (T := T) hM s.1.1.2.2
  have hpair := readMap_pair (T := T) hM s.1.1.2.2
  have hcount := readMap_count (T := T) hM s.1.1.2.2
  have hdz : (readMap (ofTable T) s.1.1.2.2 step).degreeTwoBlack (stepDart step) =
      M.degreeTwoBlack (stepDart step) := by
    simp only [LiveMap.degreeTwoBlack,readMap_black hM hcn (corners_mem W) z.lt,hrot]
  have hvertex : (readMap (ofTable T) s.1.1.2.2 step).vertex = M.vertex := by
    funext i; simp only [LiveMap.vertex,hcount,hrot]
  have hface : (readMap (ofTable T) s.1.1.2.2 step).face = M.face := by
    funext i; simp only [LiveMap.face,hrot,hpair]
  have hlx := legsAt_vertex hM W hcn dxB
  have hlx' := legsAt_vertex hM W hcn dx'B
  simp only [tag0Core,hdz,hvertex,hface,hrot,hpair,hlx,hlx']

/-- **The move of tag 0 at a state and a row writes the live map after the cut** (for Lemma 14.13): on a
written shape at a row whose map is the live map, its state has the value of the state and the same ledger, it is a
shape of the live map after the cut, and it is route-typed. -/
theorem tag0Core_next (entrance : MacroState) (M M' : LiveMap) (s : DirectState MacroState G k)
    (step : FieldedCheckerboardStep) {fb sb : ℕ → Bool} (hM : M = LiveMap.ofSchedule step.1.1 fb sb)
    (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex)
    (shape : Shape T entrance M s.1 hostIn legs [] physical old) (hcn : CornerNodes T M s.1.1 hostIn)
    (col : M.Coloured) (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i)
    (noPass : ∀ v ∈ physical, v.1 ≠ .inl T.hostPass) (z : M.DegreeTwoAt (stepDart step)) (col' : M'.Coloured)
    (sh' : ∀ i < M'.count, M'.shore (M'.rot i) = M'.shore i ∧ M'.shore (M'.pair i) = !M'.shore i)
    (cut : M.CutStep M' (dartCrosswalk M.count (M.vertexErased (stepDart step)))
      (fun o => M.vertexSplice (stepDart step) (M.rot o)) M.pair)
    {R : RouteTyping} (P : T.PhysicalOne R) (typed : s.1.RouteTyped T R) :
    ∃ (hostIn' : ℕ → ℕ) (legs' : ℕ → List ℕ) (physical' old' : List MacroVertex),
      macroDenote T.alphabet s.1.1 = macroDenote T.alphabet (tag0Core T s step).1.1 ∧
      (tag0Core T s step).2 = s.2 ∧
      Shape T entrance M' (tag0Core T s step).1 hostIn' legs' [] physical' old' ∧
      (tag0Core T s step).1.RouteTyped T R := by
  obtain ⟨root,stem,fringe,W,rf,f₁,f₂,f₃,f₄⟩ := shape.writtenFaces T col sh noPass
  rw [tag0Core_eq_ite s hM W hcn z]
  by_cases one : (legs (M.vertex (M.pair (M.rot (M.degreeTwoBlack (stepDart step)))))).length = 1
  · rw [ite_eq_left one]
    obtain ⟨root',stem',fringe',W',shape'⟩ := Shape.tag0StateB_next T entrance M M' s.1 hostIn legs physical old shape
      col sh noPass (stepDart step) z one col' sh' cut
    rw [tag0BCore_eq s hM W' hcn z]
    exact ⟨_,_,_,_,(T.tag0WriteB_value M s.1.1 hostIn legs physical old root' stem' fringe' W' (stepDart step) z
      one).1,rfl,shape',tag0WriteB_routeTyped T R M s.1 _ hostIn legs physical old root' stem' fringe' W'
      (stepDart step) z one rfl typed⟩
  · rw [ite_eq_right one]
    by_cases one' : (legs (M.vertex (M.face (M.degreeTwoBlack (stepDart step))))).length = 1
    · rw [ite_eq_left one']
      obtain ⟨root',stem',fringe',W',shape'⟩ := Shape.tag0StateC_next T entrance M M' s.1 hostIn legs physical old
        shape col sh noPass (stepDart step) z one' col' sh' cut
      rw [tag0CCore_eq s hM W' hcn z]
      exact ⟨_,_,_,_,(T.tag0WriteC_value M s.1.1 hostIn legs physical old root' stem' fringe' W' (stepDart step) z
        one').1,rfl,shape',tag0WriteC_routeTyped T R M s.1 _ hostIn legs physical old root' stem' fringe' W'
        (stepDart step) z one' rfl typed⟩
    · rw [ite_eq_right one']
      exact tag0ACore_next entrance M M' s step hM hostIn legs physical old shape hcn z one one' col' sh' cut P typed W
        ⟨f₁,f₂,f₃,f₄⟩

end Core

end SymPlGH.Record.Direct.CoreProg
