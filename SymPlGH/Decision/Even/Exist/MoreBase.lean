module

public import SymPlGH.Decision.Even.Exist.MoreIds3
public import SymPlGH.Decision.Even.CertBase

/-!
# The identities of the dual cubes and the source-1 cubes from their laws

Theorem 42.1, test 2 (only the cube of Section 14 with both crossings `s_1` is checked),
read in the converse direction: the cubes of the dual letters (`BaseLaws.dualCube`) make the identities
`dualCubeIds` hold (`dualCubeIds_of_laws`), and the cubes of every letter in both orientations at the crossing of the
source one (`BaseLaws.cubeOne`) make the identities `oneCubeIds` hold (`oneCubeIds_of_laws`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Even.Cert Finset
open SymPlGH.Record.Direct

variable {s : Shape} {lay : EvenLayout} {A : ℕ → FM} {L : List ℝ} {R : EvenRoles}

/-- **The identities of the dual cubes from the cubes of the dual letters.** -/
theorem dualCubeIds_of_laws (hl : (evenAug s lay).Lits L A) (hok : rolesOK s lay R = true)
    (hdual : ∀ x < R.letters.length, LetterCube R.dim lay.P (passR s lay A R false) (passR s lay A R true) (x, true)
      (sigmaR s lay A R (letterPathOf (rolePath R) (x, true)).1)
      (sigmaR s lay A R (letterPathOf (rolePath R) (x, true)).2)) :
    ∀ e ∈ dualCubeIds s lay R, PairAt ((evenAug s lay).mat A) (evenAug s lay).rows (evenAug s lay).cols e := by
  have hro' := hok
  simp only [rolesOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hro'
  obtain ⟨⟨⟨⟨⟨hP, hlet⟩, -⟩, -⟩, -⟩, -⟩ := hro'
  have hu := fun a (ha : a < lay.P) => uq_unit (s := s) hl ha
  have hv := fun a (ha : a < lay.P * lay.P) => uqq_unit (s := s) hl ha
  intro e he
  obtain ⟨el, hel, he⟩ := List.mem_flatMap.1 he
  obtain ⟨x, hx, rfl⟩ := List.getElem_of_mem hel
  have hxe := letter_eq (R := R) hx
  have hd : R.dim x = (R.letters[x]).1 := by simp [EvenRoles.dim, hxe]
  obtain ⟨⟨⟨⟨⟨⟨-, h2⟩, -⟩, h4⟩, -⟩, hSa⟩, hSb⟩ := hlet _ hel
  refine cubeIds_of_laws hP hu hv (slotSize_aug h2) (slotSize_aug h4) (slotSize_aug hSb) (slotSize_aug hSa)
    (fun y x' k l i j hi hj => ?_) e he
  have := hdual x hx y x' k l i j (by rw [hd]; exact hi) (by rw [hd]; exact hj)
  simp only [hbOf, sigmaR, letterPathOf, rolePath, hxe, ↓reduceIte, Prod.fst_swap, Prod.snd_swap,
    EvenRoles.slot] at this
  rw [hd] at this
  exact this

/-- **The identities of the source-1 cubes from the cubes of the letters** (Theorem 42.1, test 2,
Theorem 14.1): the cube
of every letter in both orientations from the crossing at the source one to itself makes the identities
`oneCubeIds` hold. -/
theorem oneCubeIds_of_laws (hl : (evenAug s lay).Lits L A) (hok : rolesOK s lay R = true)
    (hone : ∀ a : Letter, a.1 < R.letters.length →
      LetterCube R.dim lay.P (passR s lay A R false) (passR s lay A R true) a (sigmaR s lay A R 1)
        (sigmaR s lay A R 1)) :
    ∀ e ∈ oneCubeIds s lay R, PairAt ((evenAug s lay).mat A) (evenAug s lay).rows (evenAug s lay).cols e := by
  have hro' := hok
  simp only [rolesOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hro'
  obtain ⟨⟨⟨⟨⟨hP, hlet⟩, -⟩, hC1⟩, -⟩, -⟩ := hro'
  have hu := fun a (ha : a < lay.P) => uq_unit (s := s) hl ha
  have hv := fun a (ha : a < lay.P * lay.P) => uqq_unit (s := s) hl ha
  intro e he
  obtain ⟨el, hel, he⟩ := List.mem_flatMap.1 he
  obtain ⟨x, hx, rfl⟩ := List.getElem_of_mem hel
  have hxe := letter_eq (R := R) hx
  have hd : R.dim x = (R.letters[x]).1 := by simp [EvenRoles.dim, hxe]
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, -⟩, -⟩, -⟩ := hlet _ hel
  rcases List.mem_append.1 he with he | he
  · refine cubeIds_of_laws hP hu hv (slotSize_aug h1) (slotSize_aug h3) (slotSize_aug hC1) (slotSize_aug hC1)
      (fun y x' k l i j hi hj => ?_) e he
    have := hone (x, false) hx y x' k l i j (by rw [hd]; exact hi) (by rw [hd]; exact hj)
    simp only [hbOf, sigmaR, hxe, EvenRoles.slot] at this
    rw [hd] at this
    exact this
  · refine cubeIds_of_laws hP hu hv (slotSize_aug h2) (slotSize_aug h4) (slotSize_aug hC1) (slotSize_aug hC1)
      (fun y x' k l i j hi hj => ?_) e he
    have := hone (x, true) hx y x' k l i j (by rw [hd]; exact hi) (by rw [hd]; exact hj)
    simp only [hbOf, sigmaR, hxe, EvenRoles.slot] at this
    rw [hd] at this
    exact this

end SymPlGH.Decision.Even.Exist
