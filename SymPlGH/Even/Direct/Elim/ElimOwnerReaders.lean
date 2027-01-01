module

public import SymPlGH.Even.Direct.Elim.ElimOwnerTyped

/-!
# The readers of the pieces of a table

Lemma 14.34 (every strand has a start with a variable of the text) and
Lemma 14.34, at the typed datum (Lemma 14.37: the start reader of a label reads its start letter at
its lift).

Expressions side by side read the variables of each at the left lift of the outputs of those after it
(`varLifts_tensorList`). A fresh piece of the target of a table is its identity followed by the reader of its letter,
which reads at the left lift of the letter (`varLifts_freshPiece`). So the reader of a fresh piece of one letter reads
its letter at the lift before its place in the target of the table (`getElem?_liftsAlong_fresh`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

section Pieces

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)

omit [Group H] in
/-- **The output of expressions side by side** is the output of each, in order. -/
theorem outLettersC_tensorList : ∀ (cs : List (CExpr R₀.signature)) (e : CExpr R₀.signature),
    tensorList cs = some e → outLettersC X ws e = cs.flatMap (outLettersC X ws)
  | [], _, h => by simp [tensorList] at h
  | [c], e, h => by
      simp only [tensorList, Option.some.injEq] at h
      subst h
      simp
  | c :: c' :: cs, e, h => by
      simp only [tensorList] at h
      obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.mp h
      rw [show outLettersC X ws (.tensor c e') = outLettersC X ws c ++ outLettersC X ws e' from rfl,
        outLettersC_tensorList (c' :: cs) e' he']
      simp only [List.flatMap_cons]

/-- **The variables of expressions side by side**, each read at the left lift of the outputs of those after it. -/
def liftsAlong (ρ : H) : List (CExpr R₀.signature) → List (Option (Fin R₀.letters) × H)
  | [] => []
  | c :: cs => varLifts T X ws c (leftLift T.σ (cs.flatMap (outLettersC X ws)) ρ) ++ liftsAlong ρ cs

/-- **The variables of expressions side by side are read along them**: each at the left lift of the outputs of the
expressions after it. -/
theorem varLifts_tensorList (ρ : H) : ∀ (cs : List (CExpr R₀.signature)) (e : CExpr R₀.signature),
    tensorList cs = some e → varLifts T X ws e ρ = liftsAlong T X ws ρ cs
  | [], _, h => by simp [tensorList] at h
  | [c], e, h => by
      simp only [tensorList, Option.some.injEq] at h
      subst h
      simp [liftsAlong, leftLift]
  | c :: c' :: cs, e, h => by
      simp only [tensorList] at h
      obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.mp h
      rw [varLifts_tensor, varLifts_tensorList ρ (c' :: cs) e' he', outLettersC_tensorList X ws (c' :: cs) e' he']
      rfl

/-- **A fresh piece reads its letter at the left lift of the letter**, a piece that is not fresh reads nothing. -/
theorem varLifts_freshPiece (rl : Letter → Fin R₀.letters) (b : Bool) (c : ℕ) (ρ : H) :
    varLifts T X ws (freshPiece (S := R₀.signature) rl ws b c) ρ =
      if b then [(some (rl ((ws.word c).headD (0, false))), leftLift T.σ [rl ((ws.word c).headD (0, false))] ρ)]
      else [] := by
  cases b
  · rfl
  · simp [freshPiece, varLifts, CExpr.liftOffsets, leftLift, wordPerm]

omit [Group H] in
/-- The output of the pieces of a table, of one letter where they are read, is the word of its pieces. -/
theorem flatMap_outLettersC_freshPieces (rl : Letter → Fin R₀.letters) (hrl : ∀ a, rl a = X.letterOf a) :
    ∀ (fl : List Bool) (cs : List ℕ), fl.length = cs.length →
      (∀ p ∈ fl.zip cs, p.1 = true → (ws.word p.2).length = 1) →
      (List.zipWith (freshPiece (S := R₀.signature) rl ws) fl cs).flatMap (outLettersC X ws) =
        cs.flatMap fun c => (ws.word c).map X.letterOf
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | b :: fl, c :: cs, h, hone => by
      simp only [List.zipWith_cons_cons, List.flatMap_cons]
      rw [outLettersC_freshPiece X ws rl hrl b c (hone (b, c) List.mem_cons_self),
        flatMap_outLettersC_freshPieces rl hrl fl cs (by simpa using h)
          (fun p hp => hone p (List.mem_cons_of_mem _ hp))]

/-- **The reader of the fresh piece `k` of a table, its read pieces of one letter,** reads its letter at the left lift
of the letters of the pieces from `k` on: it is the variable after the readers of the fresh pieces before it. -/
theorem getElem?_liftsAlong_fresh (rl : Letter → Fin R₀.letters) (hrl : ∀ a, rl a = X.letterOf a) (ρ : H) :
    ∀ (fl : List Bool) (cs : List ℕ), fl.length = cs.length →
      (∀ p ∈ fl.zip cs, p.1 = true → (ws.word p.2).length = 1) →
      ∀ k (hk : k < cs.length), fl.getD k false = true →
        (liftsAlong T X ws ρ (List.zipWith (freshPiece rl ws) fl cs))[(fl.take k).count true]? =
          some (some (X.letterOf ((ws.word cs[k]).headD (0, false))),
            leftLift T.σ ((cs.drop k).flatMap fun c => (ws.word c).map X.letterOf) ρ)
  | [], [], _, _, k, hk, _ => absurd hk (by simp)
  | [], _ :: _, h, _, _, _, _ => by simp at h
  | _ :: _, [], h, _, _, _, _ => by simp at h
  | b :: fl, c :: cs, hl, hone, k, hk, hb => by
      have hrest := flatMap_outLettersC_freshPieces X ws rl hrl fl cs (by simpa using hl)
        (fun p hp => hone p (List.mem_cons_of_mem _ hp))
      cases k with
      | zero =>
          simp only [List.getD_cons_zero] at hb
          subst hb
          obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp (hone (true, c) List.mem_cons_self rfl)
          simp only [List.zipWith_cons_cons, liftsAlong, List.take_zero, List.count_nil, List.drop_zero,
            List.getElem_cons_zero, List.flatMap_cons]
          rw [varLifts_freshPiece T X ws rl true c, hrest]
          simp [ha, hrl]
          exact (leftLift_append T.σ [X.letterOf a] _ ρ).symm
      | succ k =>
          simp only [List.getD_cons_succ] at hb
          have ih := getElem?_liftsAlong_fresh rl hrl ρ fl cs (by simpa using hl)
            (fun p hp => hone p (List.mem_cons_of_mem _ hp)) k (by simpa using hk) hb
          simp only [List.zipWith_cons_cons, liftsAlong, List.take_succ_cons, List.drop_succ_cons,
            List.getElem_cons_succ]
          rw [varLifts_freshPiece T X ws rl b c]
          cases b
          · simpa [List.count_cons] using ih
          · simpa [List.count_cons] using ih

/-- **The variables of a table coupon** are those of the readers of its read inputs, then those of the readers of its
fresh outputs, all at the right lift of the coupon: a table has no variable. -/
theorem varLifts_couponExpr_listOne (NT : NodeTables R₀.signature) {l : ℕ} (hl : NT.listOne l = true) (a b : ℕ)
    (ρ : H) :
    varLifts T X ws (couponExpr NT ws l a b) ρ =
      ((inReadOf NT ws l a b).map fun ri => varLifts T X ws ri ρ).getD [] ++
        ((freshReadOf NT ws l a b).map fun r => varLifts T X ws r ρ).getD [] := by
  have htab : varLifts T X ws (tableExpr NT ws l a b) ρ =
      ((freshReadOf NT ws l a b).map fun r => varLifts T X ws r ρ).getD [] := by
    unfold tableExpr
    cases freshReadOf NT ws l a b with
    | none => rfl
    | some r =>
        rw [varLifts_comp]
        rfl
  cases hi : inReadOf NT ws l a b with
  | none => rw [couponExpr_of_noIn hl hi, htab]; rfl
  | some ri => rw [couponExpr_of_in hl hi, varLifts_comp, htab]; rfl

end Pieces

end SymPlGH.Record.Direct
