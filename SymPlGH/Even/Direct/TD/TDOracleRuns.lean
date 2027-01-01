module

public import SymPlGH.Even.Direct.Route.RouteSlotKinds

/-!
# The typed oracle on the running lifts of its letters

Lemma 14.37, at the typed datum (Lemmas 14.24, 14.34 and 14.37). A selected word typed at the running
lifts of its letters from a lift is the selected word typed from that lift (`selWordL_runLifts`). So a term typed at
the running lifts of its letters is the term typed from the lift, its references without letters at `1`
(`typedSelL_eq_typedSelZ`): this is the typed value at a word node whose turn coordinates read one run of the letters of
its value. The tokens of that typed term come from one pass over the tokens of the term, every token typed at the lift
after the letters of the tokens before it (`typedToksZ_tokens`), and the typed oracle table of these passes holds them
at every offset (`otAt_tdOTabZ`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (DecoTok Tok)
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Selected words on running lifts -/

section Sel

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  (readers : Fin n → ℕ) (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)

/-- The selected word at running lifts of a list headed by `x` starts with the retyped `x`. -/
theorem selWordL_cons (x : Σ a : Fin n, Fin (readers a)) (tw : TSel readers) (l : H) (ls : List H) :
    T.selWordL readers hreaders (x :: tw) (l :: ls) =
      ⟨T.lo l x.1, finCongr (hreaders l x.1).symm x.2⟩ :: T.selWordL readers hreaders tw ls := by
  simp only [LiftedLetters.selWordL, List.mapIdx_cons]
  rfl

/-- **A selected word typed at the running lifts of its letters from a lift is the selected word typed from the
lift.** -/
theorem selWordL_runLifts : ∀ (tw : TSel readers) (ls : List H) (l : H),
    ls.take tw.length = runLifts l ((tw.map Sigma.fst).map T.σ) →
      T.selWordL readers hreaders tw ls = T.selWord readers hreaders tw l
  | [], _, _, _ => by simp [LiftedLetters.selWordL, LiftedLetters.selWord]
  | ⟨a, i⟩ :: tw, ls, l, h => by
      cases ls with
      | nil => simp [runLifts] at h
      | cons l' ls =>
          simp only [List.length_cons, List.take_succ_cons, List.map_cons, runLifts, List.cons.injEq] at h
          obtain ⟨rfl, h⟩ := h
          rw [selWordL_cons, selWordL_runLifts tw ls _ h]
          rfl

end Sel

/-! ## Terms on running lifts -/

section Runs

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a) (P : DecoProgram)

omit [Fintype H] in
/-- **The lift of a reference read from a left lift**: the lift, `1` at a reference without letters. -/
def refLiftZ (j : ℕ) (b : Bool) (l : H) : H := if (decoWordAt P j b).length = 0 then 1 else l

/-- **The typed term of a term read from a left lift with its references without letters at `1`** (Lemma 13.25 on
the decorated program): an explicit word by its typed selected word, a reference by the reference to the typed port of
its node at the lift (at `1` when it has no letter), with its member, and a concatenation by its parts, the second read
from the lift after the letters of the first. -/
def typedSelZ : DecoSel R₀ RT.Perms → H → DecoSel RT RT.Perms
  | .lit s, l => .lit (T.selWord R₀.readerCount hreaders s l)
  | .ref j g b, l =>
      .ref (typedDecoPort T lo P (j, b) (refLiftZ P j b l)).1 g (typedDecoPort T lo P (j, b) (refLiftZ P j b l)).2
  | .cat x y, l => .cat (typedSelZ x l) (typedSelZ y (wordPerm T.σ (decoSelLetters lo P x) * l))
  | .dupRef _ _ _ _, _ => .lit []

/-- **A term typed at the running lifts of its letters from a lift is the term typed from the lift**, its references
without letters at `1` (Lemma 13.25). -/
theorem typedSelL_eq_typedSelZ : ∀ (σs : DecoSel R₀ RT.Perms) (ls : List H) (l : H),
    ls.take (decoSelLetters lo P σs).length = runLifts l ((decoSelLetters lo P σs).map T.σ) →
      typedSelL T lo hreaders P σs ls = typedSelZ T lo hreaders P σs l
  | .lit s, ls, l, h => by
      simp only [decoSelLetters, List.length_map] at h
      simp only [typedSelL, typedSelZ]
      rw [selWordL_runLifts T R₀.readerCount hreaders s ls l h]
  | .ref j g b, ls, l, h => by
      have hl : refLiftL P j b ls = refLiftZ P j b l := by
        unfold refLiftL refLiftZ
        by_cases he : (decoWordAt P j b).length = 0
        · rw [ite_eq_left he, ite_eq_left he]
        · rw [ite_eq_right he, ite_eq_right he]
          simp only [decoSelLetters, List.length_map] at h
          rcases hw : decoWordAt P j b with _ | ⟨t, w⟩
          · exact (he (by rw [hw]; rfl)).elim
          · rw [hw] at h
            cases ls with
            | nil => simp [runLifts] at h
            | cons x ls' =>
                simp only [List.length_cons, List.take_succ_cons, List.map_cons, runLifts, List.cons.injEq] at h
                simp [h.1]
      simp only [typedSelL, typedSelZ, hl]
  | .cat x y, ls, l, h => by
      rw [decoSelLetters, List.length_append, runLifts_map_append] at h
      have hx : ls.take (decoSelLetters lo P x).length = runLifts l ((decoSelLetters lo P x).map T.σ) := by
        have h' := congrArg (List.take (decoSelLetters lo P x).length) h
        rwa [List.take_take, Nat.min_eq_left (by omega),
          List.take_left' (by rw [length_runLifts, List.length_map])] at h'
      have hy : (ls.drop (decoSelLetters lo P x).length).take (decoSelLetters lo P y).length =
          runLifts (wordPerm T.σ (decoSelLetters lo P x) * l) ((decoSelLetters lo P y).map T.σ) := by
        have h' := congrArg (List.drop (decoSelLetters lo P x).length) h
        rwa [List.drop_take, Nat.add_sub_cancel_left,
          List.drop_left' (by rw [length_runLifts, List.length_map])] at h'
      simp only [typedSelL, typedSelZ]
      rw [typedSelL_eq_typedSelZ x ls l hx, typedSelL_eq_typedSelZ y _ _ hy]
  | .dupRef _ _ _ _, _, _, _ => rfl

/-- **The typed token of a token read from a left lift with the references without letters at `1`.** -/
def oracleTokZ (l : H) (t : DecoTok R₀ RT.Perms) : Tok RT :=
  oracleTok T lo hreaders P (if t.1 = 1 then refLiftZ P t.2.2.1 t.2.2.2.2 l else l) t

/-- **The typed tokens from a lift with the references without letters at `1`**: every token typed at the lift after
the letters of the tokens before it. -/
def typedToksZ : H → List (DecoTok R₀ RT.Perms) → List (Tok RT)
  | _, [] => []
  | l, t :: ts => oracleTokZ T lo hreaders P l t :: typedToksZ (tokPerm T lo P t * l) ts

/-- **The pass over the tokens of a term followed by other tokens** gives the tokens of the typed term, then the other
tokens typed from the lift after the letters of the term. -/
theorem typedToksZ_append_tokens : ∀ (σs : DecoSel R₀ RT.Perms) (l : H) (rest : List (DecoTok R₀ RT.Perms)),
    typedToksZ T lo hreaders P l (σs.tokens ++ rest) = (typedSelZ T lo hreaders P σs l).tokens ++
      typedToksZ T lo hreaders P (wordPerm T.σ (decoSelLetters lo P σs) * l) rest
  | .lit s, l, rest => by
      simp [DecoSel.tokens, typedToksZ, oracleTokZ, oracleTok, tokPerm, typedSelZ, decoSelLetters, EvenProg.litTok]
  | .ref j g b, l, rest => by
      simp [DecoSel.tokens, typedToksZ, oracleTokZ, oracleTok, tokPerm, typedSelZ, decoSelLetters, EvenProg.refTok]
  | .cat x y, l, rest => by
      simp only [DecoSel.tokens, List.append_assoc, typedToksZ_append_tokens x l,
        typedToksZ_append_tokens y _, typedSelZ, decoSelLetters, wordPerm_append, List.cons_append, List.nil_append,
        typedToksZ, oracleTokZ, oracleTok, tokPerm, mul_assoc]
      simp
  | .dupRef t j g b, l, rest => by
      simp [DecoSel.tokens, typedToksZ, oracleTokZ, oracleTok, tokPerm, typedSelZ, decoSelLetters, EvenProg.litTok]

/-- **The pass over the tokens of a term gives the tokens of the typed term.** -/
theorem typedToksZ_tokens (σs : DecoSel R₀ RT.Perms) (l : H) :
    typedToksZ T lo hreaders P l σs.tokens = (typedSelZ T lo hreaders P σs l).tokens := by
  simpa [typedToksZ] using typedToksZ_append_tokens T lo hreaders P σs l []

end Runs

end SymPlGH.Record.Direct
