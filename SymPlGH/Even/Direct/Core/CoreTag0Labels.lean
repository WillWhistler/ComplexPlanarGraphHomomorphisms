module

public import SymPlGH.Even.Direct.Core.CoreTag0Move
public import SymPlGH.Even.Direct.Tag0ALabels

/-!
# The labels through the move of tag 0 at a state and a row

Lemmas 14.8 and 14.23. On a written shape at a
row whose map is the live map, the move of tag 0 (`tag0Core`) carries the labels on states whose strips carry equal
replays, and the owner labels: its case is read off the legs of the COPY nodes of the neighbours of `z`
(`tag0Core_eq_ite`), and each case carries them (`tag0StateB_carriesOwners`, `tag0StateC_carriesOwners`,
`tag0StateA_carriesOwners`), for every list-one flag and table source map.

* `CoreProg.tag0Core_carriesOwners`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CoreProg

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record SymPlGH.Record.Direct SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} {G : Type} [CommGroup G] {k : ℕ}

/-- **The move of tag 0 carries the labels on states whose strips carry equal replays, and the owner labels**
(for Lemma 14.13): on a written shape at a row whose map is the live map, for every list-one flag and table
source map. -/
theorem tag0Core_carriesOwners (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) {entrance : MacroState}
    {M : LiveMap} {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ} {physical old : List MacroVertex} {root : ℕ → ℕ}
    {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf} {step : FieldedCheckerboardStep} {fb sb : ℕ → Bool}
    (s : DirectState MacroState G k) (hM : M = LiveMap.ofSchedule step.1.1 fb sb)
    (shape : Shape T entrance M s.1 hostIn legs [] physical old)
    (W : WrittenData T M s.1.1 hostIn legs physical old root stem fringe) (hcn : CornerNodes T M s.1.1 hostIn)
    (z : M.DegreeTwoAt (stepDart step)) :
    CarriesLabelsOn T listOne tsrc s.1 (tag0Core T s step).1 ∧
      CarriesOwners T listOne tsrc s.1 (tag0Core T s step).1 := by
  rw [tag0Core_eq_ite s hM W hcn z]
  by_cases one : (legs (M.vertex (M.pair (M.rot (M.degreeTwoBlack (stepDart step)))))).length = 1
  · rw [ite_eq_left one, tag0BCore_eq s hM W hcn z]
    exact T.tag0StateB_carriesOwners listOne tsrc entrance M s.1 hostIn legs physical old root stem fringe shape W
      (stepDart step) z one
  · rw [ite_eq_right one]
    by_cases one' : (legs (M.vertex (M.face (M.degreeTwoBlack (stepDart step))))).length = 1
    · rw [ite_eq_left one', tag0CCore_eq s hM W hcn z]
      exact T.tag0StateC_carriesOwners listOne tsrc entrance M s.1 hostIn legs physical old root stem fringe shape W
        (stepDart step) z one'
    · rw [ite_eq_right one', tag0ACore_eq s hM W hcn z]
      exact T.tag0StateA_carriesOwners listOne tsrc entrance M s.1 hostIn legs physical old root stem fringe shape W
        (stepDart step) z one one'

end SymPlGH.Record.Direct.CoreProg
