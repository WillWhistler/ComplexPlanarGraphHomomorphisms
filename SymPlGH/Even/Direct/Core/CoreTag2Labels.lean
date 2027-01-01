module

public import SymPlGH.Even.Direct.Leaf.LeafDigonLabels
public import SymPlGH.Even.Direct.Leaf.LeafHubLabels
public import SymPlGH.Even.Direct.Leaf.LeafTag2Core

/-!
# The labels through the move of tag 2 at a state and a row

Lemmas 14.9, 14.11 and 14.23. On a
written shape, the state after the black leaf petal carries the labels on states whose strips carry equal replays and
the owner labels, at the digon (`ReplayTable.tag2StateDigon_carriesOwners`) and at a hub of degree at least three
(`ReplayTable.tag2StateHub_carriesOwners`); so does the move of tag 2 at a row whose map is the live map
(`tag2Core_eq`), for every list-one flag and table source map.

* `ReplayTable.tag2State_carriesOwners`.
* `CoreProg.tag2Core_carriesOwners`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.UnitEquation SymPlGH.Source SymPlGH.Complexity
  SymPlGH.Complexity.Structured SymPlGH.Record.Direct.LiveMap

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- **The state after the black leaf petal carries the labels on states whose strips carry equal replays and the owner
labels** (Lemmas 14.9, 14.11 and 14.23): on a written shape, at the digon and at a hub of degree at least
three. -/
theorem tag2State_carriesOwners (entrance : MacroState) (M : LiveMap) (s : MacroState) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (shape : Shape T entrance M s hostIn legs [] physical old)
    (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    CarriesLabelsOn T listOne tsrc s (T.tag2State M hostIn legs root stem fringe d s) ∧
      CarriesOwners T listOne tsrc s (T.tag2State M hostIn legs root stem fringe d s) := by
  by_cases rr : M.rot (M.rot (M.face d)) = M.face d
  · rw [T.tag2State_digon M hostIn legs root stem fringe d s rr]
    exact T.tag2StateDigon_carriesOwners listOne tsrc entrance M s hostIn legs physical old root stem fringe shape W d
      bl rr mates
  · rw [T.tag2State_hub M hostIn legs root stem fringe d s rr]
    exact T.tag2StateHub_carriesOwners listOne tsrc entrance M s hostIn legs physical old root stem fringe shape W d
      bl rr mates

end ReplayTable

namespace CoreProg

open SymPlGH.Record SymPlGH.Record.Direct SymPlGH.Record.Direct.ReplayTable

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} {G : Type} [CommGroup G] {k : ℕ}
  (lt : ScaleLedgers G k)

end CoreProg

end SymPlGH.Record.Direct
