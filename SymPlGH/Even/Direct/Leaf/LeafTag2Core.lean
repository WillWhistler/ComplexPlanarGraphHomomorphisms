module

public import SymPlGH.Even.Direct.Leaf.LeafTag2Next
public import SymPlGH.Even.Direct.Core.CoreTag2

/-!
# The move of tag 2 at a state and a row writes the live map after the cut

See Section 14. On a written state at a
row whose map is the live map, the move of tag 2 at the row (`tag2Core`) is the move of the state (`tag2Core_eq`); its
state has the value of the state up to `q` to the exponent of the move, its ledger the value of the ledger times that
power, it writes the live map after the cut (`Shape.tag2State_next_of`: the empty live map at the digon, and at a hub of
degree at least three from the written data of the hub writer and its face assignment); it writes junctions on old words
only (`CoreProg.tag2Core_oldSteps`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.UnitEquation SymPlGH.Source SymPlGH.Record.Direct.LiveMap

namespace CoreProg

open SymPlGH.Record SymPlGH.Record.Direct

section Core

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} {G : Type} [CommGroup G] {k : ℕ}
  (lt : ScaleLedgers G k)

/-- **The move of tag 2 at a state and a row writes junctions on old words and new words of old and physical
letters** (Lemmas 14.9 and 14.23): old steps from the word program of the state to the drawing of the move, on a written
state at a row whose map is the live map. -/
theorem tag2Core_oldSteps (s : DirectState MacroState G k) (step : FieldedCheckerboardStep) {fb sb : ℕ → Bool}
    {M : LiveMap} (hM : M = LiveMap.ofSchedule step.1.1 fb sb) {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ}
    {physical old : List MacroVertex} {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf}
    (W : WrittenData T M s.1.1 hostIn legs physical old root stem fringe) (hcn : CornerNodes T M s.1.1 hostIn)
    (bl : M.BlackLeafAt (stepDart step)) :
    ∃ σ : ℕ → ℕ, T.OldSteps s.1.1.1 s.1.1.1.length σ s.1.1 (tag2Core T lt s step).1.1 := by
  rw [(tag2Core_eq lt s hM W hcn bl).1]
  exact T.tag2State_oldSteps M s.1 hostIn legs physical old root stem fringe W (stepDart step) bl T.matesOn_old

end Core

end CoreProg

end SymPlGH.Record.Direct
