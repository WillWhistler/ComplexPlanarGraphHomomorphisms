module

public import SymPlGH.Even.Direct.NodeRunFlow
public import SymPlGH.Even.Direct.MemberReading

/-!
# Segment lists through a reading of the members

Lemmas 14.24, 14.34 and 14.37. Through a
reading of the members (`MemberReading`), the decorated words of segment lists split at their segments and their
concatenations (`den_segSel_cons`, `den_segSel_append_reading`), have the lengths of their decorated words
(`length_den_segSel_reading`), and depend on the members by value only (`den_segSel_congr_reading`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation}

/-! ## Segment lists through a reading -/

namespace MemberReading

variable {R₀ RT : RecordDatum L} (rd : MemberReading R₀ RT) (P : DecoProgram)

/-- **The selected word of a segment list read from a lift**: the words of its segments, each under its member, each
from the lift after the letters of the segments before it. -/
theorem den_segSel_cons (l : rd.Lift) (s : ℕ × Bool × Bool × ℕ) (ls : List (ℕ × Bool × Bool × ℕ)) (m : AccTerm)
    (ms : List AccTerm) (ev : AccTerm → rd.M) :
    rd.den P l ((segSel (R := R₀) (s :: ls) (m :: ms)).map ev) =
      rd.readWord l (ev m) (decoWordAt P s.1 s.2.1) ++
        rd.den P (rd.after l (((decoWordAt P s.1 s.2.1).map Prod.fst).map rd.lo)) ((segSel ls ms).map ev) := by
  simp only [segSel, List.zipWith_cons_cons, catSels, DecoSel.map]
  rfl

/-- The denotation of a segment selection has the length of the segment word. -/
theorem length_den_segSel_reading : ∀ (l : rd.Lift) (ls : List (ℕ × Bool × Bool × ℕ)) (ms : List AccTerm)
    (ev : AccTerm → rd.M), ls.length = ms.length →
      (rd.den P l ((segSel (R := R₀) ls ms).map ev)).length = (segDecoWord P ls).length
  | _, [], [], _, _ => rfl
  | l, s :: ls, m :: ms, ev, h => by
      rw [den_segSel_cons, List.length_append, length_readWord,
        length_den_segSel_reading _ ls ms ev (by simpa using h)]
      simp [segDecoWord]
  | _, [], _ :: _, _, h => by simp at h
  | _, _ :: _, [], _, h => by simp at h

/-- The letters of a segment selection headed by `s` start with the letters of the word of `s`. -/
theorem termLetters_segSel_cons {G : Type} (s : ℕ × Bool × Bool × ℕ) (ls : List (ℕ × Bool × Bool × ℕ)) (m : G)
    (ms : List G) :
    rd.termLetters P (segSel (R := R₀) (s :: ls) (m :: ms)) =
      ((decoWordAt P s.1 s.2.1).map Prod.fst).map rd.lo ++ rd.termLetters P (segSel (R := R₀) ls ms) := by
  simp only [segSel, List.zipWith_cons_cons, catSels]
  rfl

/-- **The selected word of the concatenation of two segment lists read from a lift**: the first list from the lift,
the second from the lift after the letters of the first. -/
theorem den_segSel_append_reading : ∀ (l : rd.Lift) (ls ls' : List (ℕ × Bool × Bool × ℕ)) (ms ms' : List AccTerm)
    (ev : AccTerm → rd.M), ls.length = ms.length →
      rd.den P l ((segSel (R := R₀) (ls ++ ls') (ms ++ ms')).map ev) =
        rd.den P l ((segSel (R := R₀) ls ms).map ev) ++
          rd.den P (rd.after l (rd.termLetters P (segSel (R := R₀) ls ms))) ((segSel (R := R₀) ls' ms').map ev)
  | l, [], ls', [], ms', ev, _ => by
      show _ = [] ++ _
      rw [List.nil_append]
      rfl
  | l, s :: ls, ls', m :: ms, ms', ev, h => by
      rw [List.cons_append, List.cons_append, den_segSel_cons, den_segSel_cons,
        den_segSel_append_reading _ ls ls' ms ms' ev (by simpa using h), termLetters_segSel_cons, after_append,
        List.append_assoc]
  | _, [], _, _ :: _, _, _, h => by simp at h
  | _, _ :: _, _, [], _, _, h => by simp at h

end MemberReading

end SymPlGH.Record.Direct
