module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.RolesLine

/-!
# The tabled letters of the roles

See Lemma 17.19. Every letter of a guarded role and of a
reader is read from a table at its configuration. The tables are indexed by **slots** (`Slot`): the
role or reader, its parameters and the position of the letter in its program; the slots of one role share a key
(`SlotKey`, `Slot.key`), at which their transitions are read. The readers of the sort letters in the
programs of the plain roles are grade readers (`Slot.gradeReader`), read at the tag of the last reader of the wire
(Lemma 17.27: the input resolution is folded back through successive plain roles to the first reader).
At a configuration `τ`, read as transitions `(g, g₁, g₂)` of the slots of its role, a slot has an admissibility
condition and the transitions it moves (`slotOK`, `slotIO`); its letter is the graded letter between them with the
matrix-index part fixed by the frames, zero when inadmissible (`slotLetter`). The copy keeps the grade law of its
tags and the counit reads the unit transition; the other roles are admissible at all transitions. These letters carry
their transitions (`trLetter_slotLetter`) and are homogeneous when their matrix parts are
(`homogMat_slotLetter`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open Strand Matrix

/-- **The slots of tabled letters.** `L` is the number of letters and `C` the number of coupons of the
tables. A reader slot (`reader`) reads the class of a tag; a grade reader slot (`gradeReader`) reads the sort strand
of a plain role. -/
inductive Slot (N L C : ℕ) where
  | copyR | copyC | copyU
  | split (o : Bool) (j : Fin 5)
  | cup (o : Bool) (j : Fin 5)
  | cap (o : Bool) (j : Fin 4)
  | edge (o : Bool) (j : Fin 4)
  | even (r : Fin N) (j : Fin 3)
  | oddF (r : Fin N) (o : Bool) (j : Fin 4)
  | leaf (r : Fin N) (o : Bool) (j : Fin 3)
  | reader (a : Fin L) (j : Fin 4)
  | gradeReader (a : Fin L) (j : Fin 4)
  | rootU | counitU
  | exch (ℓ : LineLetter N) (o : Bool) (j : Fin 6)
  | swap (ℓ ℓ' : LineLetter N)
  | blockA (c : Fin C) (j : Fin 2)
  | lineCup (ℓ : LineLetter N)
  deriving DecidableEq, Fintype

namespace Slot

/-- The slots of configuration-free letters: their letters do not depend on the configuration. -/
def Plain {N L C : ℕ} : Slot N L C → Prop
  | rootU | swap _ _ | blockA _ _ | lineCup _ => True
  | _ => False

instance {N L C : ℕ} (s : Slot N L C) : Decidable s.Plain := by
  cases s <;> unfold Plain <;> infer_instance

/-- The slots of the readers and of the grade readers. -/
def IsReader {N L C : ℕ} : Slot N L C → Prop
  | reader _ _ | gradeReader _ _ => True
  | _ => False

instance {N L C : ℕ} (s : Slot N L C) : Decidable s.IsReader := by
  cases s <;> unfold IsReader <;> infer_instance

end Slot

/-- **The role of a slot**: the slots of one role are read at the transitions of one configuration. -/
inductive SlotKey (N : ℕ) where
  | copy
  | split (o : Bool)
  | cup (o : Bool)
  | cap (o : Bool)
  | edge (o : Bool)
  | even (r : Fin N)
  | oddF (r : Fin N) (o : Bool)
  | leaf (r : Fin N) (o : Bool)
  | exch (ℓ : LineLetter N) (o : Bool)
  | counit
  | other

/-- The role of a slot; the readers and the configuration-free slots have the role `other`. -/
abbrev Slot.key {N L C : ℕ} : Slot N L C → SlotKey N
  | .copyR | .copyC | .copyU => .copy
  | .split o _ => .split o
  | .cup o _ => .cup o
  | .cap o _ => .cap o
  | .edge o _ => .edge o
  | .even r _ => .even r
  | .oddF r o _ => .oddF r o
  | .leaf r o _ => .leaf r o
  | .exch ℓ o _ => .exch ℓ o
  | .counitU => .counit
  | _ => .other

variable {G : Type} [CommGroup G] [DecidableEq G] {N L C : ℕ}

/-- The admissibility of a slot at the transitions `(g, g₁, g₂)` of its configuration: the copy keeps the grade law
of its tags and the counit reads the unit transition Lemma 17.27. The other roles are admissible at all transitions:
a field line carries a permutation of the labels, an `X` is read at the transitions of its frame, which keep no law of
the tags, and the configured blocks keep only the components at the transitions read by the tags. -/
def slotOK : Slot N L C → G → G → G → Prop
  | .copyR, g, g₁, g₂ | .copyC, g, g₁, g₂ | .copyU, g, g₁, g₂ => g = g₂ * g₁
  | .counitU, g, _, _ => g = 1
  | _, _, _, _ => True

instance (s : Slot N L C) (g g₁ g₂ : G) : Decidable (slotOK s g g₁ g₂) := by
  cases s <;> unfold slotOK <;> infer_instance

/-- The transitions a slot moves: (to, from). A line exchange moves the strands of its `X` from the grade of its
first tag to that of its second and keeps its line at the unit transition; the counit pairs the strands of its `A` at
the unit transition. -/
def slotIO : Slot N L C → G → G → G → G × G
  | .copyR, g, g₁, _ => (g₁, g)
  | .copyC, g, _, g₂ => (g₂, g)
  | .copyU, _, g₁, g₂ => (g₂, g₁)
  | .split _ j, g, g₁, g₂ => if j.val < 3 then (g₁, g) else if j.val = 3 then (g₂, g) else (g₂, g₁)
  | .cup _ j, g, g₁, g₂ => if j.val = 0 then (g₁, g) else if j.val = 1 then (g₂, g) else (g₂, g₁)
  | .cap _ _, g₁, g₂, _ => (g₂, g₁)
  | .edge _ _, g, g', _ => (g', g)
  | .even _ j, g, g', _ => if j.val = 0 then (1, 1) else (g', g)
  | .oddF _ _ j, g, g', _ =>
      if j.val = 0 then (1, 1) else if j.val = 3 then (g', g') else (g', g)
  | .leaf _ _ j, g, _, _ => if j.val = 0 then (1, 1) else (g, g)
  | .exch _ _ j, g, g', _ => if j.val < 4 then (g', g) else (1, 1)
  | .reader _ _, g, _, _ => (g, g)
  | .counitU, _, _, _ => (1, 1)
  | _, g, _, _ => (g, g)

variable {n sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd) {K : Type} [Field K]

/-- **The letter of a slot** at the transitions `(g, g₁, g₂)`, with the matrix-index part `M`. -/
def slotLetter (s : Slot N L C) (g g₁ g₂ : G) (M : Matrix (Fin n) (Fin n) K) : Matrix (Fin sd) (Fin sd) K :=
  cfgL crd (slotOK s g g₁ g₂) (slotIO s g g₁ g₂).1 (slotIO s g g₁ g₂).2 M

/-- The slot letters are homogeneous. -/
theorem homogMat_slotLetter (par : Fin sd → ZMod 2) (parI : Fin n → ZMod 2) (hpar : ∀ g i, par (crd (g, i)) = parI i)
    (s : Slot N L C) (g g₁ g₂ : G) (M : Matrix (Fin n) (Fin n) K) (sh : ZMod 2) (hM : HomogMat parI M sh) :
    HomogMat par (slotLetter crd s g g₁ g₂ M) sh :=
  homogMat_cfgL crd par parI hpar _ _ _ M sh hM

/-- **The letter of a reader slot**: at every transition `h` of a coordinate the matrix `F h`, keeping the
transition (Lemma 17.27: on `A` the reader projects onto the grade of its tag; on a typed `X` the total
reader `E_k` acts at the transition of every coordinate of the frame). -/
def readerL (F : G → Matrix (Fin n) (Fin n) K) : Matrix (Fin sd) (Fin sd) K := gradedL crd (blockL id F)

/-- The reader letters are homogeneous. -/
theorem homogMat_readerL (par : Fin sd → ZMod 2) (parI : Fin n → ZMod 2) (hpar : ∀ g i, par (crd (g, i)) = parI i)
    (F : G → Matrix (Fin n) (Fin n) K) (sh : ZMod 2) (hF : ∀ h, HomogMat parI (F h) sh) :
    HomogMat par (readerL crd F) sh := by
  refine homogMat_gradedL crd par parI hpar _ sh fun h' h => ?_
  unfold blockL
  split_ifs
  · exact hF h
  · intro x y hxy; exact absurd rfl hxy

/-- **A reader letter supported at one transition** is the graded letter at that transition. -/
theorem readerL_eq_moveL (F : G → Matrix (Fin n) (Fin n) K) (g : G) (hF : ∀ h, h ≠ g → F h = 0) :
    readerL crd F = gradedL crd (moveL g g (F g)) := by
  unfold readerL
  congr 1
  funext h' h
  simp only [blockL, moveL, id]
  by_cases hh : h = g
  · subst hh
    by_cases hh' : h' = h
    · simp [hh']
    · simp [hh']
  · rw [hF h hh]
    simp [hh]

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
