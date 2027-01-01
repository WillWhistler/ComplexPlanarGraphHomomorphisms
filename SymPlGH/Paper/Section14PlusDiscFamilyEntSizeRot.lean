module

public import SymPlGH.Paper.Section14PlusDiscFamilyEntSizeBase

/-! # The number of wrap and bend entries in a rotation with seams -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

section Layers

variable {W A : Type}

private theorem strCount_rot_local (p : List W) (l : Term W A) (X : Disc W A) :
    strCount (Disc.local p (some l) (.disc X .nil)).family = strCount X.family := by
  simp [strCount, Disc.family, Body.family, List.countP_map, Function.comp_def, Disc.str]

private theorem strCount_rot_pair (X : Disc W A) (L Y R : List W) (pp : A) :
    strCount (Disc.pairing X L Y R pp).family = strCount X.family := by
  simp [strCount, Disc.family, List.countP_map, Function.comp_def, Disc.str]

private theorem strCount_rot_wrap (p Y : List W) (l : Term W A) (X : Disc W A) :
    strCount (Disc.wrap p Y l X).family = strCount X.family + 1 := by
  simp [strCount, Disc.family, List.countP_map, Function.comp_def, Disc.str]

end Layers

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

private theorem strCount_rot_seam (oR oL : Option (RotSide P))
    (s : Option (RotSide P) × Option (RotSide P)) (X : Disc Letter (Piece P)) :
    strCount (seamDisc Cat oR oL s X).family = strCount X.family := by
  rcases s with ⟨sR, sL⟩
  cases sR <;> cases sL <;>
    simp only [seamDisc, adjL, inclL, seamAdjR, seamInclR, strCount_rot_local]

/-- Every port contributes one wrap, irrespective of the seams between them. -/
theorem strCount_rotWraps' (oR oL : Option (RotSide P)) (ss : List (Option (RotSide P) × Option (RotSide P)))
    (D : List (ℕ × Bool)) (X : Disc Letter (Piece P)) :
    strCount (rotWraps' Cat ws oR oL ss D X).family = D.length + strCount X.family := by
  induction D generalizing ss with
  | nil => simp [rotWraps']
  | cons q D ih =>
    cases D with
    | nil => simp only [rotWraps', rotWrap, strCount_rot_wrap, List.length_singleton, Nat.add_comm]
    | cons p ps =>
      rw [rotWraps', rotWrap, strCount_rot_wrap, strCount_rot_seam, ih]
      simp only [List.length_cons]
      omega

theorem famSized_rotDisc' {oR oL : Option (RotSide P)} (ss : List (Option (RotSide P) × Option (RotSide P)))
    (c₁ c₂ : List Item) {dJ : Disc Letter (Piece P)} {es : List (List Step × Word × OccKey)}
    (h : FamSized dJ.family es) (base : ℕ) :
    FamSized (rotDisc' Cat ws oR oL ss c₁ c₂ dJ).family (rotMapE' Cat ws oR oL ss c₁ base es) := by
  unfold FamSized at h ⊢
  rw [rotDisc', strCount_rot_pair, rotMapE', List.length_append, List.length_map, List.length_range]
  cases oR <;> cases oL <;>
    simp only [inclR, inclL, adjR, adjL, strCount_rot_local, strCount_rotWraps', h, prefE, List.length_map]


end SymPlGH.Paper.Section14Composite
