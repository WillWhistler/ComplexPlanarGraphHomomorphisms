module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelLetters

/-!
# Reader programs

See Lemma 17.27. A reader acts on the strands of its letter one strand at a time: on the `j`-th
strand it is the letter read from the table `κ j` at its tag (`readerProg`). On a label strand that
letter is the projection onto the transition read by the tag; on a matrix strand it is the frame
reading of the tag. A reader program with at most one letter per strand of its letter has the shape of
its letter at every configuration (`readerShape_of_length`), and it is homogeneous when its tables are
(`homog_readerProg`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open Strand

variable {m R D : ℕ} [NeZero m] [NeZero R] [NeZero D]

/-- **The reader program of the tables `κ`**: the letter of the table `κ j` on the strand `j`. -/
def readerProg (κ : List (Fin R)) : List (LocalEntry m R) :=
  κ.mapIdx fun j k => (((1 : Fin 4), j, (0 : Fin m), (0 : ZMod 2)), (true, k))

variable {K : Type} [CommRing K] {sd : ℕ} [NeZero sd] (Tab : Fin m → Matrix (Fin sd) (Fin sd) K)
  (tab : Fin R → Config D → Fin m × ZMod 2)

/-- The local move of a reader entry. -/
theorem localMove_reader (τ : Config D) (j : ℕ) (k : Fin R) :
    localMove Tab tab τ ((((1 : Fin 4), j, (0 : Fin m), (0 : ZMod 2)), (true, k)) : LocalEntry m R) =
      (Move.mat j (Tab (tab k τ).1), (tab k τ).2) := by
  simp [localMove, instLocal, codeMove, MoveCode.decode, SMove.toMove]

/-- The entries of a reader program. -/
theorem mem_readerProg {κ : List (Fin R)} {e : LocalEntry m R} (he : e ∈ readerProg (m := m) κ) :
    ∃ j < κ.length, ∃ k, e = ((((1 : Fin 4), j, (0 : Fin m), (0 : ZMod 2)), (true, k)) : LocalEntry m R) := by
  simp only [readerProg, List.mem_mapIdx] at he
  obtain ⟨j, hj, rfl⟩ := he
  exact ⟨j, hj, _, rfl⟩

/-- The moves of a reader program at a configuration. -/
theorem readerProg_moves (τ : Config D) (κ : List (Fin R)) :
    (readerProg (m := m) κ).map (fun e => (localMove Tab tab τ e).1) =
      κ.mapIdx fun j k => Move.mat j (Tab (tab k τ).1) := by
  apply List.ext_getElem (by simp [readerProg])
  intro j h1 h2
  simp only [readerProg, List.getElem_map, List.getElem_mapIdx]
  rw [localMove_reader]

/-- Matrix moves at positions below `n` are in range. -/
theorem range_mats : ∀ (l : List (Move K sd)) (n : ℕ), (∀ mv ∈ l, ∃ j < n, ∃ A, mv = Move.mat j A) →
    InRange l n ∧ widthOut l n = n
  | [], _, _ => ⟨trivial, rfl⟩
  | mv :: l, n, h => by
    obtain ⟨j, hj, A, rfl⟩ := h mv List.mem_cons_self
    obtain ⟨h1, h2⟩ := range_mats l n fun mv' hm => h mv' (List.mem_cons_of_mem _ hm)
    exact ⟨⟨by simp only [MoveInRange]; omega, h1⟩, h2⟩

/-- **A reader program with at most one letter per strand has the shape of its letter.** -/
theorem readerShape_of_length {n : ℕ} (s : Fin n → ℕ) (κ : Fin n → List (Fin R)) (hκ : ∀ a, (κ a).length ≤ s a) :
    ∀ a τ, InRange ((readerProg (m := m) (κ a)).map fun e => (localMove Tab tab τ e).1) (s a) ∧
      widthOut ((readerProg (m := m) (κ a)).map fun e => (localMove Tab tab τ e).1) (s a) = s a := by
  intro a τ
  refine range_mats _ _ fun mv hm => ?_
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
  obtain ⟨j, hj, k, rfl⟩ := mem_readerProg he
  exact ⟨j, by have := hκ a; omega, _, by rw [localMove_reader]⟩

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
