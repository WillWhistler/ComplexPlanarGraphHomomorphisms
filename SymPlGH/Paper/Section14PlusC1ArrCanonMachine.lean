module

public import SymPlGH.Paper.Section14PlusC1ArrProgram
public import SymPlGH.Paper.Section14PlusC1ArrCanon
public import SymPlGH.Paper.Section14PlusDiscFamilyROffPerm

/-!
# The shortened code of the arrangement of a body read off its tokens, as a program (proof of Lemma 14.36)

The machine of `arrTopP` carries the front of a disc or of a body as a word cut at `N` letters; a front is a string of
factors of any length (Section 14.10, 'A port is bounded'), and the key reads it only through its permutation. The
machine here carries the permutation of the front instead (`ArrValC`), read from the permutations of the strings of
the tokens (`arrFTokC`), and puts at every hole a shortest word with the permutation of the front of its disc
(`holeItemC`). Over the tokens of a body it leaves the items of the arrangement of the body with its fronts shortened,
cut at bounded words (`arrFoldC_body`, `arrItemsPC_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Section14Composite SymPlGH.Record.Direct
  SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct.CompileProg (WInfo wIsB windowsOf PB RB oWB BB)

attribute [local instance] Classical.propDecidable

/-! ## The stack machine with the permutations of the fronts -/

section Machine

variable (n N Dn : ℕ) (H : Type) [Group H] [Fintype H] [DecidableEq H] (σ : Fin n → H)

/-- **A stack letter**: a disc with its port cut and the permutation of its front, or a body with its items and the
permutation of its front. -/
abbrev ArrValC : Type := (ArrBW n N × H) ⊕ (ArrBItems n N Dn × H)

/-- **A token read by the machine**: its tag, its first string spelled and cut, and the permutations of its first
string, its second string, the dual of its second string and its fourth string. -/
abbrev ArrFTokC : Type := Fin 13 × ArrBW n N × H × H × H × H

variable {n N Dn H}

/-- The permutation of the front of a stack letter. -/
def ArrValC.front : ArrValC n N Dn H → H
  | .inl p => p.2
  | .inr p => p.2

/-- The port of a stack letter of a disc. -/
def ArrValC.port : ArrValC n N Dn H → ArrBW n N
  | .inl p => p.1
  | .inr _ => none

/-- The items of a stack letter of a body. -/
def ArrValC.items : ArrValC n N Dn H → ArrBItems n N Dn
  | .inl _ => none
  | .inr p => p.1

/-- **The hole of a disc** with a cut port and a shortest word with the permutation of its front. -/
def holeItemC : ArrBW n N → H → Option (ArrBItem n N)
  | some u, g => itemClip (.hole u.1 (canonWord σ g) [] [])
  | none, _ => none

theorem holeItemC_clip (u v : List (Fin n)) :
    holeItemC σ (arrClip (N := N) u) (wordPerm σ v) = itemClip (arrItemCanon σ (.hole u v [] [])) := by
  by_cases hu : u.length ≤ N
  · simp only [arrClip, hu, dite_true, holeItemC, arrItemCanon, frontCanon]
  · have hb : ¬ (arrItemCanon σ (ArrItem.hole u v [] [])).Bnd N := fun h => hu h.1
    simp only [arrClip, hu, dite_false, holeItemC, itemClip, hb]

variable (n N Dn H) in
/-- The stack letter read where the stack is too short. -/
def arrDfltC : ArrValC n N Dn H := .inl (none, 1)

variable (n N Dn H) in
/-- **The step of the machine** at a token and the two top letters: the number of letters popped and the letter
pushed (the front of `u ++ v` has the permutation `s(v) s(u)`). -/
def arrDeltaC (t : ArrFTokC n N H × (ArrValC n N Dn H × ArrValC n N Dn H)) : Fin 3 × Option (ArrValC n N Dn H) :=
  let k := t.1.1.val
  let f0 := t.1.2.1
  let g0 := t.1.2.2.1
  let g1 := t.1.2.2.2.1
  let g1d := t.1.2.2.2.2.1
  let g3 := t.1.2.2.2.2.2
  let a := t.2.1
  let b := t.2.2
  if k = 0 ∨ k = 1 then (1, some (.inl (f0, a.front)))
  else if k = 2 then (1, some (.inl (f0, g1d * a.front * g1)))
  else if k = 3 then (0, some (.inl (arrClip [], g1d * g1)))
  else if k = 4 then (1, some (.inl (a.port, g3 * g1)))
  else if k = 5 then (1, some (.inl (f0, g1d * a.front)))
  else if k = 6 then (0, some (.inr (some ⟨[], Nat.zero_le _⟩, 1)))
  else if k = 7 then (2, some (.inr (itemsCons (holeItemC σ a.port a.front) b.items, b.front * a.front)))
  else if k = 8 then (1, some (.inr (itemsCons (legItem f0) a.items, a.front * g0)))
  else (0, none)

variable (n N Dn H) in
/-- One step of the machine on a stack. -/
abbrev arrStepC : List (ArrValC n N Dn H) → ArrFTokC n N H → List (ArrValC n N Dn H) :=
  finStackStep (arrDfltC n N Dn H) (arrDeltaC n N Dn H σ)

end Machine

/-! ## The machine over the tokens of a symbolic body -/

section Tokens

set_option linter.unusedSectionVars false

variable {n N Dn : ℕ} {H : Type} [Group H] [Fintype H] [DecidableEq H] (σ : Fin n → H)
  {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) (lo : Letter → Fin n)

/-- The permutation of the string `i` of a token, spelled and read in the letters. -/
def arrPerm (t : DTok P) (i : ℕ) : H := wordPerm σ ((spellW Cat ws (t.2.1.getD i [])).map lo)

/-- The permutation of the dual of the string `i` of a token, spelled and read in the letters. -/
def arrDualPerm (t : DTok P) (i : ℕ) : H :=
  wordPerm σ ((dualStr (plusKinds Cat ws) (spellW Cat ws (t.2.1.getD i []))).map lo)

/-- **The token read by the machine** of a token. -/
def arrFTokC (t : DTok P) : ArrFTokC n N H :=
  (⟨min t.1 12, by omega⟩, arrStr Cat ws lo t 0, arrPerm σ Cat ws lo t 0, arrPerm σ Cat ws lo t 1,
    arrDualPerm σ Cat ws lo t 1, arrPerm σ Cat ws lo t 3)

/-- **The items of the arrangement of a body with its fronts shortened.** -/
def arrBodyItemsC (b : Body Letter (Section14Composite.Piece P)) : List (ArrItem n) :=
  (arrBodyItems Cat ws lo b).map (arrItemCanon σ)

/-- The stack letter of a disc. -/
def arrDiscValC (d : Disc Letter (Section14Composite.Piece P)) : ArrValC n N Dn H :=
  .inl (arrClip (d.port.map lo), wordPerm σ ((Disc.front (plusKinds Cat ws) d).map lo))

/-- The stack letter of a body. -/
def arrBodyValC (b : Body Letter (Section14Composite.Piece P)) : ArrValC n N Dn H :=
  .inr (itemsClip (arrBodyItemsC σ Cat ws lo b), wordPerm σ ((Body.front (plusKinds Cat ws) b).map lo))

private theorem arrC_fold_cons (a : DTok P) (ts : List (DTok P)) (s : List (ArrValC n N Dn H)) :
    ((a :: ts).map (arrFTokC (N := N) σ Cat ws lo)).reverse.foldl (arrStepC n N Dn H σ) s =
      arrStepC n N Dn H σ (((ts.map (arrFTokC σ Cat ws lo)).reverse.foldl (arrStepC n N Dn H σ) s))
        (arrFTokC σ Cat ws lo a) := by
  rw [List.map_cons, List.reverse_cons, List.foldl_append]
  rfl

private theorem arrC_fold_append (ts us : List (DTok P)) (s : List (ArrValC n N Dn H)) :
    ((ts ++ us).map (arrFTokC (N := N) σ Cat ws lo)).reverse.foldl (arrStepC n N Dn H σ) s =
      (ts.map (arrFTokC σ Cat ws lo)).reverse.foldl (arrStepC n N Dn H σ)
        ((us.map (arrFTokC σ Cat ws lo)).reverse.foldl (arrStepC n N Dn H σ) s) := by
  rw [List.map_append, List.reverse_append, List.foldl_append]

/-- A composite leaves the stack unchanged. -/
theorem arrFoldC_term : ∀ (t : STerm P) (s : List (ArrValC n N Dn H)),
    ((Term.stoks t).map (arrFTokC (N := N) σ Cat ws lo)).reverse.foldl (arrStepC n N Dn H σ) s = s
  | .atom _, s => by
      simp [Term.stoks, arrStepC, finStackStep, arrDeltaC, arrFTokC, pushOf]
  | .ident _, s => by
      simp [Term.stoks, arrStepC, finStackStep, arrDeltaC, arrFTokC, pushOf]
  | .comp f g, s => by
      rw [Term.stoks, arrC_fold_cons, arrC_fold_append, arrFoldC_term g, arrFoldC_term f]
      simp [arrStepC, finStackStep, arrDeltaC, arrFTokC, pushOf]
  | .tensor f g, s => by
      rw [Term.stoks, arrC_fold_cons, arrC_fold_append, arrFoldC_term g, arrFoldC_term f]
      simp [arrStepC, finStackStep, arrDeltaC, arrFTokC, pushOf]

mutual
/-- **A disc leaves its port and the permutation of its front on the stack.** -/
theorem arrFoldC_disc : ∀ (d : SDisc P) (d' : Disc Letter (Section14Composite.Piece P)), DRel Cat ws d d' →
    ∀ s : List (ArrValC n N Dn H),
    ((Disc.stoks Cat ws d).map (arrFTokC (N := N) σ Cat ws lo)).reverse.foldl (arrStepC n N Dn H σ) s =
      arrDiscValC σ Cat ws lo d' :: s
  | .local p none b, .local p' none b', h, s => by
      rw [Disc.stoks, arrC_fold_cons, arrFoldC_body b b' h.2]
      simp [arrStepC, finStackStep, arrDeltaC, arrFTokC, arrStr, pushOf, arrBodyValC, arrDiscValC, ArrValC.front,
        h.1, Disc.port, Disc.front]
  | .local p (some l) b, .local p' (some l') b', h, s => by
      rw [Disc.stoks, arrC_fold_cons, arrC_fold_append, arrFoldC_term, arrFoldC_body b b' h.2.2]
      simp [arrStepC, finStackStep, arrDeltaC, arrFTokC, arrStr, pushOf, arrBodyValC, arrDiscValC, ArrValC.front,
        h.1, Disc.port, Disc.front]
  | .wrap p X chi d, .wrap p' X' chi' d', h, s => by
      rw [Disc.stoks, arrC_fold_cons, arrC_fold_append, arrFoldC_term, arrFoldC_disc d d' h.2.2.2]
      simp [arrStepC, finStackStep, arrDeltaC, arrFTokC, arrStr, arrPerm, arrDualPerm, pushOf, arrDiscValC,
        ArrValC.front, h.1, h.2.1, Disc.port, Disc.front, wordPerm_append, mul_assoc]
  | .bend X, .bend X', h, s => by
      have h' : spellW Cat ws X = X' := h
      rw [Disc.stoks]
      simp [arrStepC, finStackStep, arrDeltaC, arrFTokC, arrStr, arrPerm, arrDualPerm, pushOf, arrDiscValC, h',
        Disc.port, Disc.front, wordPerm_append]
  | .pairing d L Y R a, .pairing d' L' Y' R' a', h, s => by
      rw [Disc.stoks, arrC_fold_cons, arrFoldC_disc d d' h.1]
      simp [arrStepC, finStackStep, arrDeltaC, arrFTokC, arrStr, arrPerm, pushOf, arrDiscValC, ArrValC.port,
        h.2.1, h.2.2.2.1, Disc.port, Disc.front, wordPerm_append]
  | .bendFront p d X, .bendFront p' d' X', h, s => by
      rw [Disc.stoks, arrC_fold_cons, arrFoldC_disc d d' h.2.1]
      simp [arrStepC, finStackStep, arrDeltaC, arrFTokC, arrStr, arrPerm, arrDualPerm, pushOf, arrDiscValC,
        ArrValC.front, h.1, h.2.2, Disc.port, Disc.front, wordPerm_append]
  | .local _ none _, .local _ (some _) _, h, _ => h.elim
  | .local _ (some _) _, .local _ none _, h, _ => h.elim
  | .local _ _ _, .wrap _ _ _ _, h, _ => by cases ‹Option _› <;> exact h.elim
  | .local _ _ _, .bend _, h, _ => by cases ‹Option _› <;> exact h.elim
  | .local _ _ _, .pairing _ _ _ _ _, h, _ => by cases ‹Option _› <;> exact h.elim
  | .local _ _ _, .bendFront _ _ _, h, _ => by cases ‹Option _› <;> exact h.elim
  | .wrap _ _ _ _, .local _ _ _, h, _ => by cases h
  | .wrap _ _ _ _, .bend _, h, _ => h.elim
  | .wrap _ _ _ _, .pairing _ _ _ _ _, h, _ => h.elim
  | .wrap _ _ _ _, .bendFront _ _ _, h, _ => h.elim
  | .bend _, .local _ _ _, h, _ => by cases h
  | .bend _, .wrap _ _ _ _, h, _ => h.elim
  | .bend _, .pairing _ _ _ _ _, h, _ => h.elim
  | .bend _, .bendFront _ _ _, h, _ => h.elim
  | .pairing _ _ _ _ _, .local _ _ _, h, _ => by cases h
  | .pairing _ _ _ _ _, .wrap _ _ _ _, h, _ => h.elim
  | .pairing _ _ _ _ _, .bend _, h, _ => h.elim
  | .pairing _ _ _ _ _, .bendFront _ _ _, h, _ => h.elim
  | .bendFront _ _ _, .local _ _ _, h, _ => by cases h
  | .bendFront _ _ _, .wrap _ _ _ _, h, _ => h.elim
  | .bendFront _ _ _, .bend _, h, _ => h.elim
  | .bendFront _ _ _, .pairing _ _ _ _ _, h, _ => h.elim

/-- **A body leaves its items with the fronts shortened and the permutation of its front on the stack.** -/
theorem arrFoldC_body : ∀ (b : SBody P) (b' : Body Letter (Section14Composite.Piece P)),
    BodyRel (spellW Cat ws) (PieceRep Cat ws) (LocalRep Cat ws) b b' → ∀ s : List (ArrValC n N Dn H),
    ((Body.stoks Cat ws b).map (arrFTokC (N := N) σ Cat ws lo)).reverse.foldl (arrStepC n N Dn H σ) s =
      arrBodyValC σ Cat ws lo b' :: s
  | .nil, .nil, _, s => by
      rw [Body.stoks]
      simp [arrStepC, finStackStep, arrDeltaC, arrFTokC, pushOf, arrBodyValC, arrBodyItemsC, arrBodyItems,
        itemsClip, Body.front]
  | .disc d r, .disc d' r', h, s => by
      rw [Body.stoks, arrC_fold_cons, arrC_fold_append, arrFoldC_body r r' h.2, arrFoldC_disc d d' h.1]
      simp [arrStepC, finStackStep, arrDeltaC, arrFTokC, pushOf, arrBodyValC, arrDiscValC, arrBodyItemsC,
        arrBodyItems, itemsClip, ArrValC.front, ArrValC.port, ArrValC.items, Body.front, holeItemC_clip,
        wordPerm_append]
  | .leg w r, .leg w' r', h, s => by
      rw [Body.stoks, arrC_fold_cons, arrFoldC_body r r' h.2]
      simp [arrStepC, finStackStep, arrDeltaC, arrFTokC, arrStr, arrPerm, pushOf, arrBodyValC, arrBodyItemsC,
        arrBodyItems, itemsClip, ArrValC.front, ArrValC.items, Body.front, legItem_clip, arrItemCanon,
        wordPerm_append, h.1]
  | .nil, .disc _ _, h, _ => h.elim
  | .nil, .leg _ _, h, _ => h.elim
  | .disc _ _, .nil, h, _ => h.elim
  | .disc _ _, .leg _ _, h, _ => h.elim
  | .leg _ _, .nil, h, _ => h.elim
  | .leg _ _, .disc _ _, h, _ => h.elim
end

end Tokens

end SymPlGH.Paper.Section14Record
