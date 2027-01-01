module

public import SymPlGH.Decision.Compile.Bal.SlotModel

/-!
# Data of the word lemma read from passing map tests

Lemma 43.2, soundness direction. In a model of a shape in which every listed matrix
passes its map test (`Model.SlotsRead`), the maps with the listed matrices give data of the word
lemma (`Model.slotDt`): the passages, the maps `b` indexed by the listed entries, the blocks of the
decompositions, and the generators listed for words; these data are read from the shape
(`Model.slotDt_matches`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Compile

namespace Model

variable {s : Shape} {A : ℕ → FM} (M : Model s A)

/-- **The data read from the listed matrices.** -/
def slotDt : M.WData where
  P := ⟨fun a b => M.ofR (s.mat A (s.swapIdx a b)), fun a l => M.ofR (s.mat A (s.passIdx a l))⟩
  bs :=
    { idx := fun i j => {b : ℕ × ℕ × List ℕ × ℕ // b ∈ s.bmaps ∧ b.1 = s.ocode i ∧ b.2.1 = s.ocode j}
      word := fun x => s.canonS x.1.2.2.1
      map := fun x => M.ofR (s.mat A x.1.2.2.2) }
  E := ⟨fun i l => (s.eblk (s.ocode i) l.val).map fun e => ⟨s.odec e.1, s.canonS e.2.1, M.ofR (s.mat A e.2.2)⟩⟩
  gens U V := {f | ∃ e ∈ s.allSym, U = s.canonS e.1 ∧ V = s.canonS e.2.1 ∧ M.r.read f = s.mat A e.2.2}
  G X Y := {f | ∃ e ∈ s.catGens, X = s.canonG e.1 ∧ Y = s.canonG e.2.1 ∧ M.r.read f = s.mat A e.2.2}

variable {M}

/-- **The data read from passing map tests are read from the shape.** -/
theorem slotDt_matches (hS : M.SlotsRead) : M.slotDt.Matches where
  swap a b := M.read_ofR (hS.swap a b).2.2
  remPass a l := M.read_ofR (hS.remPass a l).2.2
  bs_to x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2, rfl, M.read_ofR (hS.bmap x.1 x.2.1 _ _ x.2.2.1 x.2.2.2).2.2⟩
  bs_from b hb i j h₁ h₂ := ⟨⟨b, hb, h₁, h₂⟩, rfl, M.read_ofR (hS.bmap b hb i j h₁ h₂).2.2⟩
  blocks i l := by
    show List.Forall₂ _ ((s.eblk (s.ocode i) l.val).map _) _
    rw [List.forall₂_map_left_iff]
    refine List.forall₂_same.2 fun e he => ⟨rfl, rfl, ?_⟩
    exact M.read_ofR (hS.block i l e he).2.2
  gens _ _ _ := Iff.rfl
  G _ _ _ := Iff.rfl

end Model

end SymPlGH.Decision.Compile.Bal
