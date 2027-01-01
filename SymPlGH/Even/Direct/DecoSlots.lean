module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenDecoSel

/-!
# The slots of a term in any group

See Section 14. A term over a
decorated word program is read position by position, in any group, as its slots (`DecoSel.slots`): an explicit
selected letter, or a decorated letter of a node with its letter, its entrance label and its accumulated member, the
member of the reference times the values of the decorations of the letter, outermost first (`SlotItem`). At the slot
permutations the selected word of a term is read off its slots (`DecoSel.den_eq_slots`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (DecoProgram DecoLetter Letter)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **The slot of a position of a term in any group** (Lemmas 14.34 and 14.37): an explicit selected
letter, or a decorated
letter of a node with its letter, its entrance label and its accumulated member. -/
abbrev SlotItem (R : RecordDatum L) (G : Type) := (Σ a : Fin R.letters, Fin (R.readerCount a)) ⊕ (Letter × (ℕ × ℕ) × G)

namespace SlotItem

variable {G : Type}

/-- The selected letter of a slot at a reading: the selected letter itself, or the selected letter of the letter
under its accumulated member. -/
def sel (D : DecoReading R) : SlotItem R R.Perms → Σ a : Fin R.letters, Fin (R.readerCount a)
  | .inl s => s
  | .inr x => D.selOf x.2.2 (x.1, x.2.1, [])

/-- The datum letter of a slot. -/
def letter (lo : Letter → Fin R.letters) : SlotItem R G → Fin R.letters
  | .inl s => s.1
  | .inr x => lo x.1

/-- The datum letter of a slot and, at a letter of a node, its entrance label with its accumulated member. -/
def mem (lo : Letter → Fin R.letters) : SlotItem R G → Fin R.letters × Option ((ℕ × ℕ) × G)
  | .inl s => (s.1, none)
  | .inr x => (lo x.1, some (x.2.1, x.2.2))

/-- The letter of a selected slot is the slot letter. -/
theorem sel_fst (D : DecoReading R) (x : SlotItem R R.Perms) : (x.sel D).1 = x.letter D.lo := by
  cases x <;> rfl

end SlotItem

namespace DecoSel

variable {G : Type}

/-- **The slots of a term over a program in any group**, position by position
(Lemmas 14.34 and 14.37): an explicit word its
selected letters; a node under the member `g` the decorated letters of its word, each under `g` times the values `dv`
of its decorations, outermost first; a duplication the selected letter `s` before every slot of its node read from the
right. -/
def slots [Group G] (P : DecoProgram) (dv : ℕ → G) : DecoSel R G → List (SlotItem R G)
  | .lit s => s.map Sum.inl
  | .ref i g b => (decoWordAt P i b).map fun t => .inr (t.1, t.2.1, g * (t.2.2.map dv).prod)
  | .cat x y => slots P dv x ++ slots P dv y
  | .dupRef s i g b =>
      ((decoWordAt P i b).map fun t => (.inr (t.1, t.2.1, g * (t.2.2.map dv).prod) : SlotItem R G)).reverse.flatMap
        fun m => [.inl s, m]

/-- A flat map over the reversed mapped list is the flat map over the reversed list of the
composite. -/
theorem flatMap_reverse_map {α β γ : Type} (f : α → β) (h : β → List γ) :
    ∀ l : List α, (l.map f).reverse.flatMap h = l.reverse.flatMap fun a => h (f a)
  | [] => rfl
  | a :: l => by simp [List.reverse_cons, List.flatMap_append, flatMap_reverse_map f h l]

/-- Selecting a decorated letter is selecting its undecorated form with the decorations multiplied
in. -/
theorem selOf_eq_slot (D : DecoReading R) (g : R.Perms) (t : DecoLetter) :
    D.selOf g t = D.selOf (g * (t.2.2.map D.decoVal).prod) (t.1, t.2.1, []) := by
  simp [DecoReading.selOf]

/-- **The selected word of a term is read off its slots** at the slot permutations. -/
theorem den_eq_slots (P : DecoProgram) (D : DecoReading R) :
    ∀ σ : DecoSel R R.Perms, den P D σ = (slots P D.decoVal σ).map (SlotItem.sel D)
  | .lit s => by
      simp only [den, slots, List.map_map]
      exact (List.map_id s).symm
  | .ref i g b => by
      simp only [den, slots, List.map_map]
      exact List.map_congr_left fun t _ => selOf_eq_slot D g t
  | .cat x y => by simp only [den, slots, List.map_append, den_eq_slots P D x, den_eq_slots P D y]
  | .dupRef s i g b => by
      simp only [den, slots]
      rw [dupPairs, flatMap_reverse_map, List.map_flatMap, flatMap_reverse_map]
      refine List.flatMap_congr fun t _ => ?_
      simp only [List.map_cons, List.map_nil, SlotItem.sel]
      rw [selOf_eq_slot]

end DecoSel

end SymPlGH.Evaluation.Odd.Record
