module

public import SymPlGH.Paper.Section14PlusDiscFamilyWrapFrontKinds
public import SymPlGH.Paper.Section14PlusDiscRuleShapesC2Bands

/-! # Lifts and front coordinates at an arbitrary letter of a band -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.StepsDiscs
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {RD : RecordDatum L} {n : ℕ} {H : Type} [Group H]
    {ι : Type} {S : CouponSignature n} {u v : List (Fin n)} {E : Expr S u v}
    {TL : LiftedLetters RD n H} {r₀ ρ : H} {fa fb : ι → Fin n}
    {Xs : List ι} {i : ℕ} {x : ι} {vd : List (Fin n)} {fr : List ℕ}

/-- The typed letter at a band position uses the lift past the suffix including that letter. -/
theorem band_word_get (TL : LiftedLetters RD n H) (fa : ι → Fin n) (Xs : List ι) (ρ : H)
    (hx : Xs[i]? = some x) :
    (TL.word (Xs.map fa) (leftLift TL.σ (Xs.map fa) ρ))[i]? =
      some (TL.lo (leftLift TL.σ ((Xs.drop i).map fa) ρ) (fa x)) := by
  induction Xs generalizing i with
  | nil => simp at hx
  | cons y ys ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
      subst y
      rfl
    | succ i =>
      have hs : TL.σ (fa y) * leftLift TL.σ (fa y :: ys.map fa) ρ = leftLift TL.σ (ys.map fa) ρ := by
        simpa only [wordPerm_cons, wordPerm_nil, one_mul, List.cons_append, List.nil_append] using
          wordPerm_mul_leftLift_append TL.σ [fa y] (ys.map fa) ρ
      rw [List.map_cons, LiftedLetters.word, List.getElem?_cons_succ, hs, List.drop_succ_cons]
      exact ih hx

/-- At every position of a front, the specified coordinate is an actual reader
at the suffix lift. -/
theorem FrontKinds.band_letter {w : List (Fin n)} {a : Fin n}
    (hfr : FrontKinds TL E r₀ ρ w fr) (ha : w[i]? = some a) :
    fr.getD i 0 < Expr.arity E ∧
    TL.kindAt r₀ E (fr.getD i 0) = .reader (TL.lo (leftLift TL.σ (w.drop i) ρ) a) := by
  induction w generalizing i fr with
  | nil => simp at ha
  | cons b w ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
      subst b
      refine ⟨hfr.1, ?_⟩
      simpa only [List.drop_zero, ← leftLift_append, List.cons_append, List.nil_append] using hfr.2.1
    | succ i =>
      simpa only [List.drop_succ_cons, List.getD_eq_getElem?_getD, List.getElem?_tail] using
        ih (i := i) hfr.2.2 ha

/-- The two readers associated to the same letter of the band. The right
coordinate is counted from the far end of the reversed strip. -/
theorem FrontKinds.band_ends_map
    (hfr : FrontKinds TL E r₀ ρ (Xs.map fa ++ (vd ++ (Xs.map fb).reverse)) fr)
    (hx : Xs[i]? = some x) :
    (∃ l₃, TL.kindAt r₀ E (fr.getD i 0) = .reader (TL.lo l₃ (fa x))) ∧
    (∃ l₄, TL.kindAt r₀ E (fr.getD (Xs.length + vd.length + (Xs.length - 1 - i)) 0) =
      .reader (TL.lo l₄ (fb x))) := by
  have hi := (List.getElem?_eq_some_iff.mp hx).1
  have ha : (Xs.map fa ++ (vd ++ (Xs.map fb).reverse))[i]? = some (fa x) := by
    rw [List.getElem?_append_left (by simpa using hi), List.getElem?_map, hx]
    rfl
  have hb : (Xs.map fa ++ (vd ++ (Xs.map fb).reverse))[Xs.length + vd.length + (Xs.length - 1 - i)]? =
      some (fb x) := by
    rw [← List.append_assoc, List.getElem?_append_right (by simp), List.length_append, List.length_map,
      Nat.add_sub_cancel_left, List.getElem?_reverse (by rw [List.length_map]; omega), List.length_map,
      show Xs.length - 1 - (Xs.length - 1 - i) = i by omega, List.getElem?_map, hx]
    rfl
  exact ⟨⟨_, (hfr.band_letter ha).2⟩, ⟨_, (hfr.band_letter hb).2⟩⟩

theorem FrontKinds.band_ends
    (hfr : FrontKinds TL E r₀ ρ (bandLeftW fa Xs ++ (vd ++ bandRightW fb Xs)) fr)
    (hx : Xs[i]? = some x) :
    (∃ l₃, TL.kindAt r₀ E (fr.getD i 0) = .reader (TL.lo l₃ (fa x))) ∧
    (∃ l₄, TL.kindAt r₀ E (fr.getD (Xs.length + vd.length + (Xs.length - 1 - i)) 0) =
      .reader (TL.lo l₄ (fb x))) := by
  rw [bandLeftW, bandRightW_eq_reverse] at hfr
  exact hfr.band_ends_map hx


end SymPlGH.Paper.Section14Record
