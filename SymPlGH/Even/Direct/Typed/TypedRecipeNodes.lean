module

public import SymPlGH.Even.Direct.Typed.TypedRecipeCoupons
public import SymPlGH.Even.Direct.OwnerCuts
public import SymPlGH.Even.Direct.OwnerJunction
public import SymPlGH.Evaluation.Odd.Record.Even.EvenIslandLiftedP

/-!
# The typed node of a recipe

Lemmas 13.25, 14.34 and 14.37. Every coupon and every cap of a recipe typed by
segments is typed by segments (`wordsOK_coupon_of_mem`, `wordsOK_cap_of_mem`). Over a plain program whose occurrences
join words of good letters that are not both empty, the typed node of a recipe typed by segments is the recipe of its
typed recipe over the typed node tables, the typed word program, the typed addresses of its words and the typed cuts
(`typedCExpr_recipeC`); typing keeps the word nodes and the root terms (`wordCount_typedCExpr`,
`rootTerm_typedCExpr`). The output and input letters of a recipe typed by segments are the letters of its target and
source segments (`outLettersC_recipeC`, `inLettersC_recipeC`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

/-! ## The atoms of a recipe typed by segments -/

section Atoms

variable {L : ExactFieldPresentation} {R : RecordDatum L} {NT : NodeTables R.signature} {ws : WordProgram}
  {ra : ℕ → ℕ} {cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ)} {segs : ℕ → List (ℕ × Bool × Bool × ℕ)} {P : DecoProgram}
  {X : CompressedExpansion R.signature} {carries : Fin R.signature.coupons → Bool}

end Atoms

/-! ## The typed node of a recipe -/

section RecipeNodes

variable {L : ExactFieldPresentation} {R₀ R : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters R R₀.letters H) (lo : Letter → Fin R₀.letters) (lo' : Letter → Fin R.letters)
  (tl : Letter → H → Letter)
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (I : T.CouponImage mat) (dec : Letter → Letter × H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (NT : NodeTables R₀.signature) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))

/-- The right lift after the output of a recipe. -/
abbrev recipeOutR (g : Recipe) : H := EvenProg.outPC T X ws (recipeC NT ws ra cutsAt g)

end RecipeNodes

/-! ## The letters of a recipe typed by segments -/

section RecipeLetters

variable {L : ExactFieldPresentation} {R : RecordDatum L} (NT : NodeTables R.signature) (ws : WordProgram)
  (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ)) (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (P : DecoProgram)
  (X : CompressedExpansion R.signature) (carries : Fin R.signature.coupons → Bool)

/-- The letters of the dual of a decorated word are the dual word of its letters. -/
theorem map_fst_dualDeco (w : DecoWord) : (w.reverse.map DecoLetter.dual).map Prod.fst =
    WordNode.dualWord (w.map Prod.fst) := by
  simp [WordNode.dualWord, DecoLetter.dual, List.map_reverse, Function.comp_def]

/-- Capping cuts has no output letters. -/
theorem outLettersC_cutCap (letter : ℕ × Bool → Fin R.letters) (A : ℕ) :
    ∀ ts : List (ℕ × ℕ × ℕ), outLettersC X ws (cutCap (S := R.signature) letter A ts) = []
  | [] => rfl
  | _ :: ts => by simp only [cutCap, outLettersC, outLettersC_cutCap letter A ts]

/-- **The output letters of a recipe typed by segments are the letters of its target segments.** -/
theorem outLettersC_recipeC (hws : ∀ a, (P.word a).map Prod.fst = ws.word a)
    (hrl : ∀ a, NT.readLetter a = X.letterOf a) :
    ∀ r : Recipe, WordsOK NT ws ra cutsAt segs P X carries r →
      outLettersC X ws (recipeC NT ws ra cutsAt r) = ((segDecoWord P (r.segTgt segs ra)).map Prod.fst).map X.letterOf
  | .coupon l s t, hW => by
      obtain ⟨-, ht, hocc, hfa⟩ := hW
      simp only [recipeC, translateRecipeCut, Expr.segTgt]
      rw [ht, hws]
      cases hL : NT.listOne l
      · obtain ⟨k, hk, -, hout, -, -⟩ := hocc hL
        cases hd : decoderLeg NT ws l (ra t) k with
        | none =>
            simp [couponExpr, hL, hk, hd, occExpr, outLettersC, hout]
        | some r =>
            simp only [couponExpr, hL, hk, hd, Bool.false_eq_true, ↓reduceIte, decoderExpr, outLettersC]
            rw [dropLast_append_decoderLeg hd X.letterOf hout, hout]
      · have htab : outLettersC X ws (tableExpr NT ws l (ra s) (ra t)) = (ws.word (ra t)).map X.letterOf := by
          cases hf : freshReadOf NT ws l (ra s) (ra t) with
          | none =>
              rw [tableExpr_of_none hf]
              rfl
          | some e =>
              rw [tableExpr_of_some hf]
              simp only [outLettersC]
              unfold freshReadOf at hf
              split_ifs at hf
              rw [outLettersC_tensorFresh X ws NT.readLetter hrl _ _ (hfa hL).flags (hfa hL).piece e hf,
                flatMap_spinePieces]
        cases hi : inReadOf NT ws l (ra s) (ra t) with
        | none => rw [couponExpr_of_noIn hL hi]; exact htab
        | some ri =>
            rw [couponExpr_of_in hL hi]
            exact htab
  | .identity w, hW => by
      simp only [recipeC, translateRecipeCut, Expr.segTgt, outLettersC, portWordAt, Bool.false_eq_true, ↓reduceIte]
      rw [hW, hws]
  | .cup w, hW => by
      simp only [recipeC, translateRecipeCut, Expr.segTgt, outLettersC, portWordAt, Bool.false_eq_true, ↓reduceIte]
      rw [segDecoWord_append, segDecoWord_dualSegs, hW]
      simp only [List.map_append, map_fst_dualDeco, hws]
  | .cap w, _ => by
      simp only [recipeC, translateRecipeCut, Expr.segTgt, outLettersC_cutCap]
      rfl
  | .comp f g, hW => by
      simp only [recipeC, translateRecipeCut, Expr.segTgt, outLettersC]
      exact outLettersC_recipeC hws hrl g hW.2.1
  | .tensor f g, hW => by
      simp only [recipeC, translateRecipeCut, Expr.segTgt, outLettersC, segDecoWord_append, List.map_append]
      rw [outLettersC_recipeC hws hrl f hW.1, outLettersC_recipeC hws hrl g hW.2]

/-- **The input letters of a recipe typed by segments are the letters of its source segments.** -/
theorem inLettersC_recipeC (hws : ∀ a, (P.word a).map Prod.fst = ws.word a) :
    ∀ r : Recipe, WordsOK NT ws ra cutsAt segs P X carries r →
      inLettersC X ws (recipeC NT ws ra cutsAt r) = ((segDecoWord P (r.segSrc segs ra)).map Prod.fst).map X.letterOf
  | .coupon l s t, hW => by
      obtain ⟨hs, -, hocc, -⟩ := hW
      simp only [recipeC, translateRecipeCut, Expr.segSrc]
      rw [hs, hws]
      cases hL : NT.listOne l
      · obtain ⟨k, hk, hin, -, -, -⟩ := hocc hL
        cases hd : decoderLeg NT ws l (ra t) k with
        | none => simp [couponExpr, hL, hk, hd, occExpr, inLettersC, hin]
        | some r => simp [couponExpr, hL, hk, hd, decoderExpr, inLettersC, hin]
      · have htab : inLettersC X ws (tableExpr NT ws l (ra s) (ra t)) = (ws.word (ra s)).map X.letterOf := by
          cases hf : freshReadOf NT ws l (ra s) (ra t) with
          | none =>
              rw [tableExpr_of_none hf]
              rfl
          | some e =>
              rw [tableExpr_of_some hf]
              rfl
        cases hi : inReadOf NT ws l (ra s) (ra t) with
        | none => rw [couponExpr_of_noIn hL hi]; exact htab
        | some ri =>
            rw [couponExpr_of_in hL hi]
            show inLettersC X ws ri = _
            have hi' := hi
            unfold inReadOf at hi'
            split at hi'
            · exact absurd hi' (by simp)
            · split_ifs at hi'
              rw [inLettersC_tensorFresh X ws NT.readLetter _ _ (by simp [pieceInFlags]) ri hi', flatMap_spinePieces]
  | .identity w, hW => by
      simp only [recipeC, translateRecipeCut, Expr.segSrc, inLettersC, portWordAt, Bool.false_eq_true, ↓reduceIte]
      rw [hW, hws]
  | .cup w, _ => rfl
  | .cap w, hW => by
      obtain ⟨hWw, hcuts⟩ := hW
      simp only [recipeC, translateRecipeCut, Expr.segSrc]
      rw [inLettersC_cutCap (X := X) (ws := ws) _ _ _ fun t ht => ?_, segDecoWord_append, segDecoWord_dualSegs, hWw]
      · simp only [List.map_append, map_fst_dualDeco, hws]
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ht
      obtain ⟨hk, h1, h2, h3, h4⟩ := hcuts c hc
      exact cut_words ws P hws hWw hk h1 h2 h3 h4
  | .comp f g, hW => by
      simp only [recipeC, translateRecipeCut, Expr.segSrc, inLettersC]
      exact inLettersC_recipeC hws f hW.1
  | .tensor f g, hW => by
      simp only [recipeC, translateRecipeCut, Expr.segSrc, inLettersC, segDecoWord_append, List.map_append]
      rw [inLettersC_recipeC hws f hW.1, inLettersC_recipeC hws g hW.2]

end RecipeLetters

end SymPlGH.Record.Direct
