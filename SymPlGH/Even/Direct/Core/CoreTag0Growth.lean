module

public import SymPlGH.Even.Direct.Core.CoreTag0Move
public import SymPlGH.Even.Direct.Tag0AGrowth
public import SymPlGH.Even.Direct.Tag0BCGrowth

/-!
# The growth of the move of tag 0 at a state and a row

Lemmas 14.8 and 14.23 (: the count). On a written shape at a
row whose map is the live map, the move of tag 0 grows the state as `MoveGrowth` asks with the constant `25000`
(`tag0Core_moveGrowth`): its case is read off the legs of the COPY nodes of `x` and `x'` (`tag0Core_eq_ite`), and each
case grows so (`tag0B_moveGrowth`, `tag0C_moveGrowth`, `Shape.tag0A_moveGrowth`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CoreProg

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record SymPlGH.Record.Direct SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)]
  {k : ℕ}

/-- **The move of tag 0 at a state and a row grows the state as `MoveGrowth` asks** (Lemma 14.23):
on a written shape at a
row whose map is the live map, whose dart is a degree-two vertex, with a live map after the cut, for a live map with at
most `n` darts. -/
theorem tag0Core_moveGrowth (entrance : MacroState) (M M' : LiveMap) (s : DirectState MacroState G k)
    (step : FieldedCheckerboardStep) {fb sb : ℕ → Bool} (hM : M = LiveMap.ofSchedule step.1.1 fb sb)
    (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex)
    (shape : Shape T entrance M s.1 hostIn legs [] physical old) (hcn : CornerNodes T M s.1.1 hostIn)
    (z : M.DegreeTwoAt (stepDart step)) (col' : M'.Coloured)
    (sh' : ∀ i < M'.count, M'.shore (M'.rot i) = M'.shore i ∧ M'.shore (M'.pair i) = !M'.shore i)
    (cut : M.CutStep M' (dartCrosswalk M.count (M.vertexErased (stepDart step)))
      (fun o => M.vertexSplice (stepDart step) (M.rot o)) M.pair)
    {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf}
    (W : WrittenData T M s.1.1 hostIn legs physical old root stem fringe) {n : ℕ} (hn : M.count ≤ n) :
    MoveGrowth T 25000 n s (tag0Core T s step) := by
  have oldNP : ∀ v ∈ old, T.physNode v = false := fun v hv => T.physNode_of_recordNode (shape.oldNodes v hv)
  rw [tag0Core_eq_ite s hM W hcn z]
  by_cases one : (legs (M.vertex (M.pair (M.rot (M.degreeTwoBlack (stepDart step)))))).length = 1
  · rw [ite_eq_left one,tag0BCore_eq s hM W hcn z]
    exact T.tag0B_moveGrowth M M' s _ hostIn legs W oldNP z one col' sh' cut hn rfl rfl
  · rw [ite_eq_right one]
    by_cases one' : (legs (M.vertex (M.face (M.degreeTwoBlack (stepDart step))))).length = 1
    · rw [ite_eq_left one',tag0CCore_eq s hM W hcn z]
      exact T.tag0C_moveGrowth M M' s _ hostIn legs W oldNP z one' col' sh' cut hn rfl rfl
    · rw [ite_eq_right one',tag0ACore_eq s hM W hcn z]
      exact ReplayTable.Shape.tag0A_moveGrowth T entrance M M' s _ hostIn legs physical old shape z one one' col' sh'
        cut W hn rfl rfl

end SymPlGH.Record.Direct.CoreProg
