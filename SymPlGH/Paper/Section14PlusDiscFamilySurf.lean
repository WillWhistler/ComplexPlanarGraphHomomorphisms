module

public import SymPlGH.Paper.Section14PlusDiscFamilyInsAt
public import SymPlGH.Paper.Section14PlusDiscLetterMap

/-! # A target of a disc visible through the tensors added by cups at its ends -/

@[expose] public section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

variable {W A : Type} (K : Kinds W A)

def cupFrame (p : List W) (a b : Disc W A) : Disc W A :=
  .local p none (.disc a (.disc b .nil))

/-- A front letter at the local index j at path P has global index k. -/
inductive SurfAt : Disc W A → List Step → ℕ → ℕ → Prop
  | root (d : Disc W A) (j : ℕ) : j < (d.front K).length → SurfAt d [] j j
  | left {a : Disc W A} {P : List Step} {j k : ℕ} (p : List W) (b : Disc W A) :
      SurfAt a P j k → SurfAt (cupFrame p a b) (.tens_l :: P) j k
  | right {b : Disc W A} {P : List Step} {j k : ℕ} (p : List W) (a : Disc W A) :
      SurfAt b P j k → SurfAt (cupFrame p a b) (.tens_r :: .tens_l :: P) j ((a.front K).length + k)

variable {K} {d : Disc W A} {P : List Step} {j k : ℕ}

theorem SurfAt.bound (h : SurfAt K d P j k) : k < (d.front K).length := by
  induction h with
  | root _ _ h => exact h
  | left _ _ _ ih | right _ _ _ ih =>
    simp only [cupFrame, Disc.front, Body.front, List.length_append, List.length_nil]
    omega


end SymPlGH.Paper.Section14Composite
