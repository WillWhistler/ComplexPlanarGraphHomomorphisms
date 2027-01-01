module

public import SymPlGH.Paper.Section14PlusDiscFamilyRotMapToks
public import SymPlGH.Paper.Section14PlusDiscFamilyOcc
public import SymPlGH.Paper.Section14RecordPlusDecoProgramSides

/-!
# A side of a rotation from the references of the bent items (Lemma 14.36)

A side of the rotation of the disc of the map of a rotated form (`rotSidePieces`) reads the current carried past the
string `Y` of the ports of the first items `c₁` and back. Where those items are nodes of the program, the current is
the fold over their references (`trR`), so the side is computed from the references (`sideR`, `rotSidePieces_eq`). The
strings `uS`, `uT` of the side matter only when they have at most one letter; then each is the first letters of the
words of its items (`shortWord`, `sideS`, `sideS_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Section14Composite SymPlGH.Record.Direct
  SymPlGH.NativeOwner
open SymPlGH.Record.Direct.CoreProg (wordLens)

attribute [local instance] PlusCatalogue.bank_dec

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)

/-! ## The current from the references -/

open Classical in
/-- **A side of a rotation from the references `u` of the first items.** -/
noncomputable def sideR (K : RecordKit) (i ji ja : ℕ) (u : List (ℕ × Bool)) (uS uT : Word) : Option (Option (RotSide P)) :=
  match uS, uT with
  | [], [] => some none
  | [a], [b] =>
      match Cat.wl a with
      | [(N, true)] =>
          if (∃ w, a = K.wire w) ∧ (∃ w, b = K.wire w) ∧ Cat.bank (Cat.trR ws u N) ∧
              Cat.trR ws (dualPorts u) (Cat.trR ws u N) = N ∧ Cat.wl b = [(Cat.trR ws u N, true)] then
            (Cat.occAt ws leg i ji (Cat.inclusion (Cat.side a) a) (Cat.wl a) (colourPair Cat (Cat.side a))).bind fun x =>
              (Cat.occAt ws leg i ja (Cat.inclusionAdj (Cat.side a) b) (colourPair Cat (Cat.side a)) (Cat.wl b)).map
                fun y => some ⟨Cat.side a, ⟨.local, x, Cat.wl a, colourPair Cat (Cat.side a)⟩,
                  ⟨.local, y, colourPair Cat (Cat.side a), Cat.wl b⟩⟩
          else none
      | _ => none
  | _, _ => none

variable {Cat ws}

theorem trW_portsWord (CP : Cat.Programs) : ∀ (ps : List (ℕ × Bool)) (M : ℕ),
    Cat.trW (Cat.portsWord ws ps) M = Cat.trF ws ps M
  | [], M => CP.trW_nil M
  | a :: ps, M => by
      rw [PlusCatalogue.portsWord, List.flatMap_cons, CP.trW_append, ← PlusCatalogue.portsWord, trW_portsWord CP ps M]
      rfl

/-- **The side of a rotation is computed from the references of the first items**, where they are nodes. -/
theorem rotSidePieces_eq (CP : Cat.Programs) (K : RecordKit) (i ji ja : ℕ) (l : List Item)
    (hl : l.all (itemIsNode ws) = true) (uS uT : Word) :
    rotSidePieces Cat ws leg K i ji ja (WordNode.dualWord (Cat.pws ws (Cat.ports ws l))) uS uT =
      sideR Cat ws leg K i ji ja (l.map itemRef) uS uT := by
  have hv : ∀ a ∈ l.map itemRef, a.1 < ws.length := itemRef_lt ws l hl
  have hvD : ∀ a ∈ dualPorts (l.map itemRef), a.1 < ws.length := fun a ha => by
    obtain ⟨b, hb, he⟩ := mem_dualPorts ha
    rw [← he]; exact hv b hb
  have hpw : Cat.pws ws (Cat.ports ws l) = Cat.portsWord ws ((l.map itemRef).map (Cat.flatRef ws)) := by
    rw [ports_eq_flatRef Cat ws l hl]; rfl
  have h1 : ∀ N, Cat.trW (WordNode.dualWord (WordNode.dualWord (Cat.pws ws (Cat.ports ws l)))) N =
      Cat.trR ws (l.map itemRef) N := fun N => by
    rw [dualWord_dualWord, hpw, trW_portsWord CP, trF_flatRef Cat ws _ hv]
  have h2 : ∀ N, Cat.trW (WordNode.dualWord (Cat.pws ws (Cat.ports ws l))) N =
      Cat.trR ws (dualPorts (l.map itemRef)) N := fun N => by
    rw [hpw, trW_dual_portsWord Cat ws CP.trW_nil CP.trW_append _ hv]
  rcases uS with _ | ⟨a, _ | ⟨a', rS⟩⟩ <;> rcases uT with _ | ⟨b, _ | ⟨b', rT⟩⟩ <;>
    simp only [rotSidePieces, sideR]
  rcases Cat.wl a with _ | ⟨⟨N, _ | _⟩, _ | ⟨_, _⟩⟩ <;> simp only []
  split_ifs with hA hB hB
  · rfl
  · simp only [h1, h2] at hA; exact absurd hA hB
  · simp only [h1, h2] at hA; exact absurd hB hA
  · rfl

/-! ## Short strings -/

variable (ws) in
/-- The first letter of the word of an item, if any. -/
def itemTake1 (it : Item) : Word := (it.word ws).take 1

variable (ws) in
/-- **The first letters of the words of a list of items**: their word, where it has at most one letter. -/
def shortWord (l : List Item) : Word := l.flatMap (itemTake1 ws)

theorem shortWord_eq : ∀ (l : List Item), (itemsWord ws l).length ≤ 1 → shortWord ws l = itemsWord ws l
  | [], _ => rfl
  | it :: l, h => by
      simp only [itemsWord, List.flatMap_cons, List.length_append] at h
      have h1 : (it.word ws).length ≤ 1 := by omega
      have h2 : (itemsWord ws l).length ≤ 1 := by simp only [itemsWord]; omega
      simp only [shortWord, itemsWord, List.flatMap_cons] at *
      rw [← shortWord, ← itemsWord, shortWord_eq l h2, itemTake1, List.take_of_length_le h1]

variable (Cat ws) in
/-- **A side of a rotation from the lengths and the first letters of its strings.** -/
noncomputable def sideS (K : RecordKit) (i ji ja : ℕ) (u : List (ℕ × Bool)) (nS nT : ℕ) (sS sT : Word) :
    Option (Option (RotSide P)) :=
  if nS = 0 ∧ nT = 0 then some none
  else if nS = 1 ∧ nT = 1 then sideR Cat ws leg K i ji ja u sS sT
  else none

theorem sideS_eq (K : RecordKit) (i ji ja : ℕ) (u : List (ℕ × Bool)) (lS lT : List Item) :
    sideS Cat ws leg K i ji ja u (itemsWord ws lS).length (itemsWord ws lT).length (shortWord ws lS) (shortWord ws lT) =
      sideR Cat ws leg K i ji ja u (itemsWord ws lS) (itemsWord ws lT) := by
  unfold sideS
  by_cases h0 : (itemsWord ws lS).length = 0 ∧ (itemsWord ws lT).length = 0
  · rw [if_pos h0, List.length_eq_zero_iff.mp h0.1, List.length_eq_zero_iff.mp h0.2]
    rfl
  · rw [if_neg h0]
    by_cases h1 : (itemsWord ws lS).length = 1 ∧ (itemsWord ws lT).length = 1
    · rw [if_pos h1, shortWord_eq lS (by omega), shortWord_eq lT (by omega)]
    · rw [if_neg h1]
      unfold sideR
      rcases hS : itemsWord ws lS with _ | ⟨a, _ | ⟨a', rS⟩⟩ <;> rcases hT : itemsWord ws lT with _ | ⟨b, _ | ⟨b', rT⟩⟩ <;>
        simp_all

end SymPlGH.Paper.Section14Record
