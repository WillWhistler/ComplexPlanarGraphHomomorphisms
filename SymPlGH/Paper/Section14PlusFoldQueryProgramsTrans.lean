module

public import SymPlGH.Paper.Section14DecorationsWords

/-!
# The products of Lemma 14.47 read the lists of the leaves through the transitions only

The products along the paths (`RibbonDiagram.r`), at the first occurrences of the pieces (`AV`) and the factors of the
pieces (`CV`) read the lists of the leaves only through the transitions (`trV`); so two families of lists with the
same transitions give the same bijections of the slots (`RibbonDiagram.bSlot_congr`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Decorations

namespace RibbonDiagram

variable (D : RibbonDiagram) {M : Type*} [Group M] {lv lv' : ℕ → M} (htr : ∀ Y k, D.trV lv Y k = D.trV lv' Y k)
include htr

theorem r_congr_aux (m : ℕ) : ∀ Y, D.nNodes - Y = m → D.r lv Y = D.r lv' Y := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro Y hm
  have hP : D.rG lv Y = D.rG lv' Y := by
    funext P
    unfold rG
    split_ifs with h
    · exact ih (D.nNodes - P) (by omega) P rfl
    · rfl
  have hT : D.trV lv Y = D.trV lv' Y := funext (htr Y)
  rw [r_eq, r_eq]
  split_ifs
  · rfl
  · unfold EV AV IV
    rw [hP, hT]

theorem r_congr (Y : ℕ) : D.r lv Y = D.r lv' Y := D.r_congr_aux htr _ Y rfl

theorem rG_congr (Y : ℕ) : D.rG lv Y = D.rG lv' Y := by
  funext P
  unfold rG
  split_ifs
  · exact D.r_congr htr P
  · rfl

theorem CV_congr (Y k : ℕ) : D.CV lv Y k = D.CV lv' Y k := by
  unfold CV AV IV
  rw [D.rG_congr htr, show D.trV lv Y = D.trV lv' Y from funext (htr Y)]

/-- **Two families of lists with the same transitions give the same bijections of the slots.** -/
theorem bSlot_congr (Y c ch : ℕ) : D.bSlot lv Y c ch = D.bSlot lv' Y c ch := by
  unfold bSlot
  split_ifs
  · rfl
  · exact D.CV_congr htr _ _
  · rfl

end RibbonDiagram

end SymPlGH.Paper.Decorations
