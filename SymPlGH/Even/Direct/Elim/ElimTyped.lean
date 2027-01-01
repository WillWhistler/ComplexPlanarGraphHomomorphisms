module

public import SymPlGH.Even.Direct.Elim.ElimTwists
public import SymPlGH.Even.Direct.TD.TDKappa

/-!
# Typed selections with their members read at the lifts

Lemmas 13.25 and 14.37 (at a letter the sorts are compared, at a concatenation the two children are checked with their
forced lifts, and at a turn the order is reversed and the change of type inverted), on the oracle values of Lemma 14.37.

A selection whose members are already read as twists is typed at a lift (`TypedSelH`): a reference at the lift `l`
with member `m` types its port at `l * m`, and a concatenation reads its second part at the lift after the letters of
the first.

For the selections of runs (`refsSel`, the decorated words of the segments of a port under their members):

* multiplying every member on the left by `c` is reading at the lift times `c` (`typedSelH_refsSel_mul`);
* a concatenation of runs is typed exactly when both parts are, the second after the letters of the first
  (`typedSelH_refsSel_append`);
* the genuine dual of a run (reversed, every segment in the other orientation) read at the right lift of the run is
  typed exactly when the run is (`typedSelH_refsSel_dual`): a segment read backwards at the lift after its letters
  types its node exactly when it types it forward (`typesPort_flip`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section TypedH

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (st : ℕ × ℕ → H × Fin R₀.letters)
  (tw : ℕ → H) (P : DecoProgram)

/-- **A selection with its members read as twists is typed at a lift** Lemma 14.37: every reference typing
its port at the lift times its member, the second part of a concatenation read at the lift after the letters of the
first; an explicit word has no member and no start. -/
def TypedSelH : DecoSel R₀ H → H → Prop
  | .lit _, _ => True
  | .ref j m b, l => TypesPort T lo st tw P (j, b) (l * m)
  | .cat x y, l => TypedSelH x l ∧ TypedSelH y (wordPerm T.σ (decoSelLetters lo P x) * l)
  | .dupRef _ _ _ _, _ => True

/-- A selection read through two maps is read through their composite. -/
alias DecoSel.map_map' := SymPlGH.Record.Direct.decoSel_map_map

/-! ## The selections of runs -/

/-- **The selection of runs**: the references to the segments, each under its member, concatenated. -/
def refsSel (rs : List ((ℕ × Bool) × H)) : DecoSel R₀ H :=
  catSels (rs.map fun r => .ref r.1.1 r.2 r.1.2)

/-- The letters of a segment in its orientation. -/
abbrev segLetters (s : ℕ × Bool) : List (Fin R₀.letters) := ((decoWordAt P s.1 s.2).map Prod.fst).map lo

/-- The letters of a list of segments. -/
def segsLetters (ss : List (ℕ × Bool)) : List (Fin R₀.letters) := ss.flatMap (segLetters lo P)

/-- **A run selection is typed when each segment types its node at its left lift times its member**: the left lift of
a segment is the lift advanced past the letters of the segments before it. -/
theorem typedSelH_refsSel_cons (r : (ℕ × Bool) × H) (rs : List ((ℕ × Bool) × H)) (l : H) :
    TypedSelH T lo st tw P (refsSel (r :: rs)) l ↔
      TypesPort T lo st tw P r.1 (l * r.2) ∧
        TypedSelH T lo st tw P (refsSel rs) (wordPerm T.σ (segLetters lo P r.1) * l) := by
  simp only [refsSel, List.map_cons, catSels, TypedSelH, decoSelLetters]

/-- The empty reference selection is typed. -/
theorem typedSelH_refsSel_nil (l : H) : TypedSelH T lo st tw P (refsSel (R₀ := R₀) []) l := by
  simp [refsSel, catSels, TypedSelH]

/-- **A concatenation of runs is typed exactly when both parts are, the second after the letters of the first.** -/
theorem typedSelH_refsSel_append : ∀ (rs rs' : List ((ℕ × Bool) × H)) (l : H),
    TypedSelH T lo st tw P (refsSel (rs ++ rs')) l ↔
      TypedSelH T lo st tw P (refsSel rs) l ∧
        TypedSelH T lo st tw P (refsSel rs') (wordPerm T.σ (segsLetters lo P (rs.map Prod.fst)) * l)
  | [], rs', l => by
      simp only [List.nil_append, List.map_nil, segsLetters, List.flatMap_nil, wordPerm_nil, one_mul]
      exact ⟨fun h => ⟨typedSelH_refsSel_nil _ _ _ _ _ _, h⟩, fun h => h.2⟩
  | r :: rs, rs', l => by
      rw [List.cons_append, typedSelH_refsSel_cons, typedSelH_refsSel_cons, typedSelH_refsSel_append rs rs']
      simp only [List.map_cons, segsLetters, List.flatMap_cons, wordPerm_append, mul_assoc]
      exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩

/-! ## The genuine dual of a run -/

variable (hmate : ∀ x : Letter, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)

include hmate in
/-- The letters of a segment read backwards are the genuine dual of its letters: their permutation is the inverse. -/
theorem wordPerm_segLetters_flip (s : ℕ × Bool) :
    wordPerm T.σ (segLetters lo P (s.1, !s.2)) = (wordPerm T.σ (segLetters lo P s))⁻¹ := by
  have key : ∀ w : DecoWord, wordPerm T.σ (((w.reverse.map DecoLetter.dual).map Prod.fst).map lo) =
      (wordPerm T.σ ((w.map Prod.fst).map lo))⁻¹ := by
    intro w
    induction w with
    | nil => simp
    | cons a w ih =>
        simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, wordPerm_append, wordPerm_cons,
          wordPerm_nil, one_mul, ih, mul_inv_rev]
        have h := hmate a.1
        simp only [DecoLetter.dual, dualLetter] at h ⊢
        rw [h]
  obtain ⟨j, b⟩ := s
  cases b
  · simp only [segLetters, decoWordAt, Bool.not_false, ↓reduceIte, Bool.false_eq_true]
    rw [key, inv_inv]
  · simp only [segLetters, decoWordAt, Bool.not_true, ↓reduceIte, Bool.false_eq_true]
    exact key _

include hmate in
/-- **A segment read backwards at the lift after its letters types its node exactly when it types it forward.** -/
theorem typesPort_flip (s : ℕ × Bool) (u : H) :
    TypesPort T lo st tw P (s.1, !s.2) (wordPerm T.σ (segLetters lo P s) * u) ↔ TypesPort T lo st tw P s u := by
  obtain ⟨j, b⟩ := s
  cases b
  · have h' : wordPerm T.σ (((P.word j).map Prod.fst).map lo) = (wordPerm T.σ (segLetters lo P (j, false)))⁻¹ :=
      wordPerm_segLetters_flip T lo P hmate (j, false)
    simp only [TypesPort, Bool.not_false, ↓reduceIte, Bool.false_eq_true]
    rw [h', inv_inv]
  · simp only [TypesPort, Bool.not_true, ↓reduceIte, Bool.false_eq_true, segLetters, decoWordAt]
    rw [inv_mul_cancel_left]

/-- Every segment of a list read backwards, in the reversed order. -/
def flipSegs (rs : List ((ℕ × Bool) × H)) : List ((ℕ × Bool) × H) :=
  (rs.map fun r => ((r.1.1, !r.1.2), r.2)).reverse

include hmate in
/-- The permutation of the letters of flipped segments is the inverse permutation. -/
theorem wordPerm_segsLetters_flip : ∀ rs : List ((ℕ × Bool) × H),
    wordPerm T.σ (segsLetters lo P ((flipSegs rs).map Prod.fst)) =
      (wordPerm T.σ (segsLetters lo P (rs.map Prod.fst)))⁻¹
  | [] => by simp [flipSegs, segsLetters]
  | r :: rs => by
      have hsplit : (flipSegs (r :: rs)).map Prod.fst = (flipSegs rs).map Prod.fst ++ [(r.1.1, !r.1.2)] := by
        simp [flipSegs]
      have e1 : segsLetters lo P ((flipSegs (r :: rs)).map Prod.fst) =
          segsLetters lo P ((flipSegs rs).map Prod.fst) ++ segLetters lo P (r.1.1, !r.1.2) := by
        rw [hsplit]
        simp only [segsLetters, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      have e2 : segsLetters lo P ((r :: rs).map Prod.fst) =
          segLetters lo P r.1 ++ segsLetters lo P (rs.map Prod.fst) := by
        simp only [segsLetters, List.map_cons, List.flatMap_cons]
      rw [e1, e2, wordPerm_append, wordPerm_append, wordPerm_segsLetters_flip rs,
        wordPerm_segLetters_flip T lo P hmate r.1, mul_inv_rev]

include hmate in
/-- **The genuine dual of a run read at the right lift of the run is typed exactly when the run is** (Lemma 14.37: at a
turn the order is reversed and the change of type inverted). -/
theorem typedSelH_refsSel_dual : ∀ (rs : List ((ℕ × Bool) × H)) (l : H),
    TypedSelH T lo st tw P (refsSel (flipSegs rs)) (wordPerm T.σ (segsLetters lo P (rs.map Prod.fst)) * l) ↔
      TypedSelH T lo st tw P (refsSel rs) l
  | [], l => by
      simp only [flipSegs, List.map_nil, List.reverse_nil]
      exact ⟨fun _ => typedSelH_refsSel_nil _ _ _ _ _ _, fun _ => typedSelH_refsSel_nil _ _ _ _ _ _⟩
  | r :: rs, l => by
      have hsplit : flipSegs (r :: rs) = flipSegs rs ++ [((r.1.1, !r.1.2), r.2)] := by
        simp [flipSegs]
      rw [hsplit, typedSelH_refsSel_append, typedSelH_refsSel_cons, typedSelH_refsSel_cons]
      have hl : wordPerm T.σ (segsLetters lo P ((r :: rs).map Prod.fst)) * l =
          wordPerm T.σ (segsLetters lo P (rs.map Prod.fst)) * (wordPerm T.σ (segLetters lo P r.1) * l) := by
        simp only [List.map_cons, segsLetters, List.flatMap_cons, wordPerm_append, mul_assoc]
      rw [hl, typedSelH_refsSel_dual rs, wordPerm_segsLetters_flip T lo P hmate rs, ← mul_assoc, ← mul_assoc,
        inv_mul_cancel, one_mul]
      rw [show (r.1.1, !r.1.2) = ((r.1.1, !r.1.2) : ℕ × Bool) from rfl]
      have hflip := typesPort_flip T lo st tw P hmate r.1 (l * r.2)
      rw [← mul_assoc] at hflip
      constructor
      · rintro ⟨h1, h2, -⟩
        exact ⟨hflip.mp h2, h1⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h2, hflip.mpr h1, typedSelH_refsSel_nil _ _ _ _ _ _⟩

end TypedH

end SymPlGH.Record.Direct
