module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexSpell
public import SymPlGH.Paper.Section14RecordPlusCloseNodes

/-!
# The letters of the cleared contour on the old runs (Theorem 14.10, Lemma 14.23, Lemma 14.39)

A letter of the datum spelled by an atom of a cleared contour lies on the run of a letter of an old item: an old
atom is the old item itself; a half of the cup of a stack lies on the run of the near side of the crossing of the
stack at that letter (the second half letter by letter, the first half reversed). `backL A m` is the old letter
(an old item with the passage of its crossing and the letter) of the letter `m` of the atoms `A`.

The near and the far side of a crossing below a stack spell atoms `L` and `R` that pair off (`StackCtx`): `L` goes back
letter by letter to the near sides `S` of the stack, and the letter `n - 1 - m` of `R` goes back to the far side of
the crossing of the letter `m` of `S`, or to that letter itself. A crossing below the stack adds its near side to `S`
and `L` and its far side to `R` (`StackCtx.cross`); at a gap between two chains the first half of the cup ends the first
chain and the second half starts the next one (`StackCtx.halfA`, `StackCtx.halfB`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

variable {Pd : PlusData} (Cat : PlusCatalogue Pd) (W : WordProgram)

theorem flatW_dualWord_length (w : Word) : (Cat.flatW (WordNode.dualWord w)).length = (Cat.flatW w).length := by
  rw [PlusCatalogue.flatW, Cat.flatMap_wl_dualWord]
  simp [PlusCatalogue.flatW, WordNode.dualWord]

/-- The number of letters of the datum of an atom. -/
def CAtom.flen (a : CAtom) : ℕ := (Cat.flatW (a.word W)).length

/-- The number of letters of the datum of a list of atoms. -/
def atomsFlen (A : List CAtom) : ℕ := (Cat.flatW (atomsWord W A)).length

theorem atomsFlen_nil : atomsFlen Cat W [] = 0 := by simp [atomsFlen, atomsWord, PlusCatalogue.flatW]

theorem atomsFlen_cons (a : CAtom) (A : List CAtom) :
    atomsFlen Cat W (a :: A) = a.flen Cat W + atomsFlen Cat W A := by
  simp [atomsFlen, CAtom.flen, atomsWord, Cat.flatW_append]

theorem atomsFlen_append (A B : List CAtom) : atomsFlen Cat W (A ++ B) = atomsFlen Cat W A + atomsFlen Cat W B := by
  simp [atomsFlen, atomsWord_append, Cat.flatW_append]

/-- **The old letter at the letter `m` of a list of atoms**: an old item with the passage of its crossing and the
letter of its string; none at the letters of other atoms. -/
def locateA : List CAtom → ℕ → Option (RItem × Bool × ℕ)
  | [], _ => none
  | a :: A, m =>
    if m < a.flen Cat W then (match a with | .old it inv => some (it, inv, m) | _ => none)
    else locateA A (m - a.flen Cat W)

theorem locateA_append (A B : List CAtom) (m : ℕ) :
    locateA Cat W (A ++ B) m =
      if m < atomsFlen Cat W A then locateA Cat W A m else locateA Cat W B (m - atomsFlen Cat W A) := by
  induction A generalizing m with
  | nil => simp [locateA, atomsFlen_nil]
  | cons a A ih =>
    simp only [List.cons_append, locateA, atomsFlen_cons]
    by_cases h : m < a.flen Cat W
    · simp [h, show m < a.flen Cat W + atomsFlen Cat W A by omega]
    · simp only [h, ↓reduceIte, ih]
      by_cases h' : m - a.flen Cat W < atomsFlen Cat W A
      · simp [h', show m < a.flen Cat W + atomsFlen Cat W A by omega]
      · simp [h', show ¬ m < a.flen Cat W + atomsFlen Cat W A by omega, Nat.sub_sub]

/-- The number of letters of the datum of an atom with a stack. -/
def PAtom.flen (a : PAtom) : ℕ := a.erase.flen Cat W

/-- **The old letter at the letter `o` of an atom with a stack**: an old item itself; for the second half of a cup,
the letter `o` of the near sides of its stack; for the first half, the letter `n - 1 - o`. -/
def PAtom.back : PAtom → ℕ → Option (RItem × Bool × ℕ)
  | .old it inv, o => some (it, inv, o)
  | .cupA P S, o => locateA Cat W S ((Cat.flatW (W.word P)).length - 1 - o)
  | .cupB _ S, o => locateA Cat W S o
  | _, _ => none

/-- **The old letter at the letter `m` of a list of atoms with stacks.** -/
def backL : List PAtom → ℕ → Option (RItem × Bool × ℕ)
  | [], _ => none
  | a :: A, m => if m < a.flen Cat W then a.back Cat W m else backL A (m - a.flen Cat W)

/-- The number of letters of the datum of a list of atoms with stacks. -/
def patomsFlen (A : List PAtom) : ℕ := (Cat.flatW (patomsWord W A)).length

theorem patomsFlen_nil : patomsFlen Cat W [] = 0 := by simp [patomsFlen, atomsWord, PlusCatalogue.flatW]

theorem patomsFlen_cons (a : PAtom) (A : List PAtom) :
    patomsFlen Cat W (a :: A) = a.flen Cat W + patomsFlen Cat W A := by
  simp [patomsFlen, PAtom.flen, CAtom.flen, atomsWord, Cat.flatW_append]

theorem patomsFlen_append (A B : List PAtom) :
    patomsFlen Cat W (A ++ B) = patomsFlen Cat W A + patomsFlen Cat W B := by
  simp [patomsFlen, patomsWord_append, Cat.flatW_append]

theorem backL_append (A B : List PAtom) (m : ℕ) :
    backL Cat W (A ++ B) m =
      if m < patomsFlen Cat W A then backL Cat W A m else backL Cat W B (m - patomsFlen Cat W A) := by
  induction A generalizing m with
  | nil => simp [backL, patomsFlen_nil]
  | cons a A ih =>
    simp only [List.cons_append, backL, patomsFlen_cons]
    by_cases h : m < a.flen Cat W
    · simp [h, show m < a.flen Cat W + patomsFlen Cat W A by omega]
    · simp only [h, ↓reduceIte, ih]
      by_cases h' : m - a.flen Cat W < patomsFlen Cat W A
      · simp [h', show m < a.flen Cat W + patomsFlen Cat W A by omega]
      · simp [h', show ¬ m < a.flen Cat W + patomsFlen Cat W A by omega, Nat.sub_sub]

theorem backL_single (a : PAtom) {m : ℕ} (hm : m < a.flen Cat W) : backL Cat W [a] m = a.back Cat W m := by
  simp [backL, hm]

/-- The near and the far side of an old crossing have as many letters as the string of its node. -/
theorem flen_old_side (key p : ℕ) (b inv : Bool) :
    (CAtom.old ⟨key, some b, p⟩ inv).flen Cat W = (Cat.flatW (W.word p)).length := by
  cases b <;> cases inv <;>
    simp [CAtom.flen, CAtom.word, itemWordS, crossWord, flatW_dualWord_length]

/-- **Two old letters on one run by a crossing**: the same letter, or the letter `o` of the near side and the
letter `n - 1 - o` of the far side of one crossing. -/
def OldRel (a b : RItem × Bool × ℕ) : Prop :=
  a = b ∨ (a.1.side = some false ∧ b.1 = ⟨a.1.key, some true, a.1.node⟩ ∧ b.2.1 = a.2.1 ∧
    b.2.2 + a.2.2 + 1 = (Cat.flatW (W.word a.1.node)).length)

/-- **The two sides of a crossing below a stack pair off** (see the head of the file). -/
def StackCtx (S : List CAtom) (L R : List PAtom) : Prop :=
  patomsFlen Cat W L = atomsFlen Cat W S ∧ patomsFlen Cat W R = atomsFlen Cat W S ∧
    (∀ m < atomsFlen Cat W S, backL Cat W L m = locateA Cat W S m) ∧
    (∀ m < atomsFlen Cat W S, ∃ a b, locateA Cat W S m = some a ∧
      backL Cat W R (atomsFlen Cat W S - 1 - m) = some b ∧ OldRel Cat W a b)

theorem StackCtx.nil : StackCtx Cat W [] [] [] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [patomsFlen_nil, atomsFlen_nil]

variable {Cat W}

/-- **A crossing below the stack** adds its near side to the stack and to `L`, its far side to `R`. -/
theorem StackCtx.cross {S : List CAtom} {L R : List PAtom} (h : StackCtx Cat W S L R) (key p : ℕ) (inv : Bool) :
    StackCtx Cat W (S ++ [.old ⟨key, some false, p⟩ inv]) (L ++ [.old ⟨key, some false, p⟩ inv])
      ([.old ⟨key, some true, p⟩ inv] ++ R) := by
  obtain ⟨hL, hR, hLb, hRb⟩ := h
  set n := atomsFlen Cat W S
  set c := (Cat.flatW (W.word p)).length
  have hc₀ : (CAtom.old ⟨key, some false, p⟩ inv).flen Cat W = c := flen_old_side Cat W key p false inv
  have hc₁ : (CAtom.old ⟨key, some true, p⟩ inv).flen Cat W = c := flen_old_side Cat W key p true inv
  have hS' : atomsFlen Cat W (S ++ [.old ⟨key, some false, p⟩ inv]) = n + c := by
    rw [atomsFlen_append, atomsFlen_cons, atomsFlen_nil, hc₀]; rfl
  have pf₀ : (PAtom.old ⟨key, some false, p⟩ inv).flen Cat W = c := hc₀
  have pf₁ : (PAtom.old ⟨key, some true, p⟩ inv).flen Cat W = c := hc₁
  have hloc : ∀ m, locateA Cat W (S ++ [.old ⟨key, some false, p⟩ inv]) m =
      if m < n then locateA Cat W S m else
        (if m - n < c then some (⟨key, some false, p⟩, inv, m - n) else none) := by
    intro m
    rw [locateA_append]
    by_cases hm : m < n
    · simp [hm, n]
    · simp only [hm, ↓reduceIte, n, locateA, hc₀]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [patomsFlen_append, patomsFlen_cons, patomsFlen_nil, hS', hL, pf₀]; rfl
  · rw [patomsFlen_append, patomsFlen_cons, patomsFlen_nil, hS', hR, pf₁]; omega
  · intro m hm
    rw [hS'] at hm
    rw [backL_append, hloc, hL]
    by_cases hmn : m < n
    · simp [hmn, hLb m hmn]
    · simp only [hmn, ↓reduceIte, show m - n < c by omega]
      rw [backL_single Cat W _ (by rw [pf₀]; omega)]
      rfl
  · intro m hm
    rw [hS'] at hm ⊢
    rw [hloc]
    by_cases hmn : m < n
    · obtain ⟨a, b, ha, hb, hab⟩ := hRb m hmn
      refine ⟨a, b, by simp [hmn, ha], ?_, hab⟩
      rw [backL_append, patomsFlen_cons, patomsFlen_nil, pf₁]
      simp only [show ¬ n + c - 1 - m < c + 0 by omega, ↓reduceIte]
      rw [show n + c - 1 - m - (c + 0) = n - 1 - m by omega]
      exact hb
    · refine ⟨(⟨key, some false, p⟩, inv, m - n), (⟨key, some true, p⟩, inv, n + c - 1 - m), by simp [hmn, show m - n < c by omega], ?_, ?_⟩
      · rw [backL_append, patomsFlen_cons, patomsFlen_nil, pf₁]
        simp only [show n + c - 1 - m < c + 0 by omega, ↓reduceIte]
        rw [backL_single Cat W _ (by rw [pf₁]; omega)]
        rfl
      · exact .inr ⟨rfl, rfl, rfl, by simp only; omega⟩

/-- **The first half of the cup ends the first chain**: it pairs with `L`. -/
theorem StackCtx.halfA {S : List CAtom} {L R : List PAtom} (h : StackCtx Cat W S L R) {P : ℕ}
    (hP : atomsWord W S = WordNode.dualWord (W.word P)) : StackCtx Cat W S L [.cupA P S] := by
  obtain ⟨hL, -, hLb, hRb⟩ := h
  have hn : atomsFlen Cat W S = (Cat.flatW (W.word P)).length := by
    rw [atomsFlen, hP, flatW_dualWord_length]
  have pf : (PAtom.cupA P S).flen Cat W = (Cat.flatW (W.word P)).length := by
    simp [PAtom.flen, CAtom.flen, PAtom.erase, CAtom.word]
  refine ⟨hL, ?_, hLb, ?_⟩
  · rw [patomsFlen_cons, patomsFlen_nil, pf, hn]; rfl
  · intro m hm
    obtain ⟨a, -, ha, -⟩ := hRb m hm
    refine ⟨a, a, ha, ?_, .inl rfl⟩
    rw [backL_single Cat W _ (by rw [pf]; omega)]
    simp only [PAtom.back]
    rw [show (Cat.flatW (W.word P)).length - 1 - (atomsFlen Cat W S - 1 - m) = m by omega]
    exact ha

/-- **The second half of the cup starts the next chain**: it goes back to the stack letter by letter. -/
theorem StackCtx.halfB {S : List CAtom} {L R : List PAtom} (h : StackCtx Cat W S L R) {P : ℕ}
    (hP : atomsWord W S = WordNode.dualWord (W.word P)) : StackCtx Cat W S [.cupB P S] R := by
  obtain ⟨-, hR, -, hRb⟩ := h
  have hn : atomsFlen Cat W S = (Cat.flatW (W.word P)).length := by
    rw [atomsFlen, hP, flatW_dualWord_length]
  have pf : (PAtom.cupB P S).flen Cat W = (Cat.flatW (W.word P)).length := by
    simp [PAtom.flen, CAtom.flen, PAtom.erase, CAtom.word, flatW_dualWord_length]
  refine ⟨?_, hR, ?_, hRb⟩
  · rw [patomsFlen_cons, patomsFlen_nil, pf, hn]; rfl
  · intro m hm
    rw [backL_single Cat W _ (by rw [pf]; omega)]
    rfl

end SymPlGH.Paper.Section14Record
