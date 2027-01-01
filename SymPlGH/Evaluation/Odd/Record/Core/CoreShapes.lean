module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreReadings
public import SymPlGH.Evaluation.Odd.Record.BlockTablesExist

/-!
# The shapes of the readings of the nested fold of an island core

Lemma 14.36 (the readings of the nested fold of an island core), with
the quotient lemma of Lemma 12.4 (the fibres of a reading at its values).

Every reading of the nested fold has a shape (`CoreShape`): the input letter of the core, the codes of its closure, the
codes and the twist of a local composite, or the codes, the twist and the selected output word of a leaf, with the
number of codes and the length of the output word bounded. The values of a reading lie in one type (`CoreValue`: codes,
the code of a twist, a selected word), and those of a shape are listed by the shape alone (`shapeValues`): the codes of
a reading are the positions of its values in that list (`valueCode`), so the codes of the values of a shape are the
first `shapeCount` numbers (`shapeCodes`), whatever the context.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

/-! ## The number of the words of a length -/

/-! ## The shapes and their values -/

/-- **The shapes of the readings of the nested fold**: the input letter of the core, the codes of its closure, the codes
and the twist of a local composite, the codes, the twist and the selected output word of a leaf, with at most `Kmax`
codes and output words of length at most `Omax`. -/
inductive CoreShape (Kmax Omax : ℕ)
  | inLetter
  | closure (k : Fin (Kmax + 1))
  | local (k : Fin (Kmax + 1))
  | leaf (k : Fin (Kmax + 1)) (m : Fin (Omax + 1))
  deriving DecidableEq, Fintype

variable {n : ℕ} (readers : Fin n → ℕ) (d : ℕ)

/-- **The values of the readings**: codes, the code of a label, and a selected word of the letters with their readers
(at the lifts, of the untyped letters). -/
abbrev CoreValue : Type := List (Fin d) × ℕ × List (Σ a : Fin n, Fin (readers a))

/-- The selected letters: every letter with every index of its readers. -/
def readerSlotList : List (Σ a : Fin n, Fin (readers a)) :=
  (List.finRange n).flatMap fun a => (List.finRange (readers a)).map fun i => ⟨a, i⟩

/-- Every reader slot is in the list of reader slots. -/
theorem mem_readerSlotList (s : Σ a : Fin n, Fin (readers a)) : s ∈ readerSlotList readers := by
  simp only [readerSlotList, List.mem_flatMap, List.mem_finRange, List.mem_map, true_and]
  exact ⟨s.1, s.2, rfl⟩

variable {Kmax Omax : ℕ}

/-- **The values of a shape**: the input letters; the code words of the closure; the code words with the codes of the
twists of a local composite; those with the selected output words of a leaf. -/
def shapeValues : CoreShape Kmax Omax → List (CoreValue readers d)
  | .inLetter => (readerSlotList readers).map fun s => ([], 0, [s])
  | .closure k => (TreeFold.allWords (List.finRange d) k).map fun cs => (cs, 0, [])
  | .local k => (TreeFold.allWords (List.finRange d) k).flatMap fun cs => (List.range d).map fun t => (cs, t, [])
  | .leaf k m => (TreeFold.allWords (List.finRange d) k).flatMap fun cs => (List.range d).flatMap fun t =>
      (TreeFold.allWords (readerSlotList readers) m).map fun sw => (cs, t, sw)

/-- The number of the values of a shape. -/
def shapeCount (ξ : CoreShape Kmax Omax) : ℕ := (shapeValues readers d ξ).length

/-- **The code of a value of a shape**: its position in the values of the shape. -/
def valueCode (ξ : CoreShape Kmax Omax) (v : CoreValue readers d) : ℕ := (shapeValues readers d ξ).idxOf v

/-- The value codes are in range. -/
theorem valueCode_lt {ξ : CoreShape Kmax Omax} {v : CoreValue readers d} (hv : v ∈ shapeValues readers d ξ) :
    valueCode readers d ξ v < shapeCount readers d ξ :=
  List.idxOf_lt_length_iff.mpr hv

/-- The value codes are injective. -/
theorem valueCode_inj {ξ : CoreShape Kmax Omax} {v v' : CoreValue readers d} (hv : v ∈ shapeValues readers d ξ)
    (h : valueCode readers d ξ v = valueCode readers d ξ v') : v = v' :=
  (List.idxOf_inj hv).mp h

variable (r : ℕ)

/-- **The codes of the values of a shape** in `Fin r`: the first `shapeCount` numbers, when they are below `r`. -/
def shapeCodes (ξ : CoreShape Kmax Omax) : List (Fin r) :=
  ((List.range (shapeCount readers d ξ)).filterMap fun i => if h : i < r then some ⟨i, h⟩ else none)

end SymPlGH.Evaluation.Odd.Record
