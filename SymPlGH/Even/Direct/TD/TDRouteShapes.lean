module

public import SymPlGH.Even.Direct.TD.TDTableLifts
public import SymPlGH.Even.Direct.Typed.TypedRecipeNodes
public import SymPlGH.Even.Direct.IslandShape
public import SymPlGH.Even.Direct.Typed.TypedStrandGraph
public import SymPlGH.Even.Direct.RouteCore.RouteCoreStrips

/-!
# The typed words of the recipes of the route

Section 14, “Offsets and names”. Here is the rule of the offsets at the typed datum. The typed recipe at a right lift `ρ` types every word of an atom at the lift before it (`typedRecipe`):
both words of a coupon and of an identity end at `ρ`, a read cup starts at `ρ`, a composite keeps `ρ` and in a tensor
product the first arm ends at the lift before the output of the second. When the output of every second arm of a tensor
product has the permutation of its target words and of its source words (`TypedOutLifts`), the words of the target of
the typed recipe are the typed word of the words of its target from the lift before them, and so are those of its source
(`tgtWord_typedRecipe`, `srcWord_typedRecipe`). At a composite the target words of the first arm are the source words of
the second (`tgtWord_eq_srcWord`), so the two sides of every composite of the typed recipe have the same typed letters
(`typedJunctions_typedRecipe`), the outputs of the recipe of the route having these permutations
(`typedOutLifts_recipeOutR`).

The typed words of a table of the typed program follow from its untyped words: at an enlarged leaf the typed target word
is the middle of the typed source word, the last letter of the source being a rail of permutation one
(`typedProgram_leafShape`, `typedProgram_dlShape`), and at a transport the travelling word is typed alike in the source
and in the target, the current of the source having permutation one (`typedProgram_transportShape`). At a read gate
whose inner port is a leg port the gates keep the port, so the inner port is the port, with its length and its summed
letters (`innerPort_portNext_leg`, `length_innerPort_portNext_leg`, `summed_innerPort_portNext_leg`), and the lift
after the middle of the target, letters of permutation one, is the lift before it (`tdAfter_eq_self`, `tdRetM`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

/-! ## The words of the source and the target of a recipe -/

section Words

/-- **The words of the target of a recipe**, port by port. -/
def recipeTgtWord (ws : WordProgram) (ra : ℕ → ℕ) (r : Recipe) : Word := (tgtPorts ra r).flatMap (portWordAt ws)

/-- **The words of the source of a recipe**, port by port. -/
def recipeSrcWord (ws : WordProgram) (ra : ℕ → ℕ) (r : Recipe) : Word := (srcPorts ra r).flatMap (portWordAt ws)

variable {L : ExactFieldPresentation} {R : RecordDatum L} (NT : NodeTables R.signature) (ws : WordProgram)
  (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ)) (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (P : DecoProgram)
  (X : CompressedExpansion R.signature) (carries : Fin R.signature.coupons → Bool)

/-- The words of the source and the target of a recipe typed by segments are the decorated words of their segments. -/
theorem wordsOK_ports : ∀ r : Recipe, WordsOK NT ws ra cutsAt segs P X carries r →
    (∀ q ∈ srcPorts ra r, segDecoWord P (segs q.1) = P.word q.1) ∧
      (∀ q ∈ tgtPorts ra r, segDecoWord P (segs q.1) = P.word q.1)
  | .coupon _ _ _, h => ⟨fun q hq => by
        simp only [srcPorts, List.mem_singleton] at hq
        subst hq
        exact h.1, fun q hq => by
        simp only [tgtPorts, List.mem_singleton] at hq
        subst hq
        exact h.2.1⟩
  | .identity _, h => ⟨fun q hq => by
        simp only [srcPorts, List.mem_singleton] at hq
        subst hq
        exact h, fun q hq => by
        simp only [tgtPorts, List.mem_singleton] at hq
        subst hq
        exact h⟩
  | .cup _, h => ⟨fun q hq => by simp only [srcPorts, List.not_mem_nil] at hq, fun q hq => by
        simp only [tgtPorts, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> exact h⟩
  | .cap _, h => ⟨fun q hq => by
        simp only [srcPorts, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> exact h.1, fun q hq => by simp only [tgtPorts, List.not_mem_nil] at hq⟩
  | .comp f g, h => ⟨(wordsOK_ports f h.1).1, (wordsOK_ports g h.2.1).2⟩
  | .tensor f g, h => ⟨fun q hq => by
        rw [srcPorts, List.mem_append] at hq
        rcases hq with hq | hq
        · exact (wordsOK_ports f h.1).1 q hq
        · exact (wordsOK_ports g h.2).1 q hq, fun q hq => by
        rw [tgtPorts, List.mem_append] at hq
        rcases hq with hq | hq
        · exact (wordsOK_ports f h.1).2 q hq
        · exact (wordsOK_ports g h.2).2 q hq⟩

/-- The words of a list of ports whose words are the decorated words of their segments are the letters of the decorated
words of their segments. -/
theorem flatMap_portWordAt (hws : ∀ a, (P.word a).map Prod.fst = ws.word a) :
    ∀ qs : List (ℕ × Bool), (∀ q ∈ qs, segDecoWord P (segs q.1) = P.word q.1) →
      qs.flatMap (portWordAt ws) = (segDecoWord P (qs.flatMap (portSegsAt segs id))).map Prod.fst
  | [], _ => rfl
  | (a, b) :: qs, h => by
      rw [List.flatMap_cons, List.flatMap_cons, segDecoWord_append, List.map_append,
        flatMap_portWordAt hws qs fun q hq => h q (List.mem_cons_of_mem _ hq)]
      have hl := h (a, b) List.mem_cons_self
      congr 1
      cases b
      · show ws.word a = (segDecoWord P (segs a)).map Prod.fst
        rw [hl, hws]
      · show WordNode.dualWord (ws.word a) = (segDecoWord P (dualSegs (segs a))).map Prod.fst
        rw [segDecoWord_dualSegs, hl, map_fst_dualDeco, hws]

/-- **At a composite the words of the target of the first arm are the words of the source of the second.** -/
theorem tgtWord_eq_srcWord (hws : ∀ a, (P.word a).map Prod.fst = ws.word a) {f g : Recipe}
    (h : WordsOK NT ws ra cutsAt segs P X carries (.comp f g)) : recipeTgtWord ws ra f = recipeSrcWord ws ra g := by
  have hk := h.2.2
  rw [segTgt_eq_flatMap, segSrc_eq_flatMap] at hk
  unfold recipeTgtWord recipeSrcWord
  rw [flatMap_portWordAt ws segs P hws _ (wordsOK_ports NT ws ra cutsAt segs P X carries f h.1).2,
    flatMap_portWordAt ws segs P hws _ (wordsOK_ports NT ws ra cutsAt segs P X carries g h.2.1).1,
    segDecoWord_congr_key P hk]

end Words

/-! ## The typed recipes -/

section TypedRecipes

variable {L : ExactFieldPresentation} {R₀ R : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters R R₀.letters H} {lo : Letter → Fin R₀.letters} {tl : Letter → H → Letter}
  (ws : WordProgram) (ra : ℕ → ℕ) (outR : Recipe → H)

variable (T lo) in
/-- **The outputs of the second arms of the tensor products of a recipe** have the permutations of their target words
and of their source words. -/
def TypedOutLifts : Recipe → Prop
  | .comp f g => TypedOutLifts f ∧ TypedOutLifts g
  | .tensor f g => TypedOutLifts f ∧ TypedOutLifts g ∧ outR g = wordPerm T.σ ((recipeTgtWord ws ra g).map lo) ∧
      outR g = wordPerm T.σ ((recipeSrcWord ws ra g).map lo)
  | _ => True

theorem portWordAt_typedAddr (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l)) (a : ℕ) (b : Bool) (l : H) :
    portWordAt (typedProgram T lo tl ws) (typedAddr a l, b) =
      if b then typedWordAt T lo tl (WordNode.dualWord (ws.word a)) (wordPerm T.σ ((ws.word a).map lo) * l)
      else typedWordAt T lo tl (ws.word a) l := by
  cases b
  · exact word_typedProgram hmate hdual ws a l
  · show WordNode.dualWord ((typedProgram T lo tl ws).word (typedAddr a l)) = _
    rw [word_typedProgram hmate hdual ws a l, dualWord_typedWordAt hmate hdual]
    rfl

/-- **The words of the target of a typed recipe** (the rule of the offsets): the typed word of the words of the target of the
recipe, from the lift before them. -/
theorem tgtWord_typedRecipe (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l)) :
    ∀ (r : Recipe) (ρ : H), TypedOutLifts T lo ws ra outR r →
      recipeTgtWord (typedProgram T lo tl ws) (typedAddrMap H ra) (typedRecipe T lo ws ra outR ρ r) =
        typedWordAt T lo tl (recipeTgtWord ws ra r) (leftLift T.σ ((recipeTgtWord ws ra r).map lo) ρ)
  | .coupon l s t, ρ, _ => by
      simp only [recipeTgtWord, typedRecipe, tgtPorts, recipeAddrT, typedAddrMap_typedAddr, List.flatMap_cons,
        List.flatMap_nil, List.append_nil]
      rw [portWordAt_typedAddr ws hmate hdual]
      rfl
  | .identity w, ρ, _ => by
      simp only [recipeTgtWord, typedRecipe, tgtPorts, recipeAddrT, typedAddrMap_typedAddr, List.flatMap_cons,
        List.flatMap_nil, List.append_nil]
      rw [portWordAt_typedAddr ws hmate hdual]
      rfl
  | .cup w, ρ, _ => by
      simp only [recipeTgtWord, typedRecipe, tgtPorts, typedAddrMap_typedAddr, List.flatMap_cons,
        List.flatMap_nil, List.append_nil]
      rw [portWordAt_typedAddr ws hmate hdual, portWordAt_typedAddr ws hmate hdual]
      simp only [Bool.false_eq_true, ↓reduceIte, portWordAt]
      rw [← typedWordAt_append, List.map_append, leftLift_append, leftLift, leftLift, wordPerm_dualWord hmate]
      congr 1
      group
  | .cap w, ρ, _ => by
      simp only [recipeTgtWord, typedRecipe, tgtPorts, List.flatMap_nil, typedWordAt_nil]
  | .comp f g, ρ, h => by
      simp only [recipeTgtWord, typedRecipe, tgtPorts] at h ⊢
      exact tgtWord_typedRecipe hmate hdual g ρ h.2
  | .tensor f g, ρ, h => by
      have hf := tgtWord_typedRecipe hmate hdual f ((outR g)⁻¹ * ρ) h.1
      have hg := tgtWord_typedRecipe hmate hdual g ρ h.2.1
      simp only [recipeTgtWord, typedRecipe, tgtPorts, List.flatMap_append] at hf hg ⊢
      rw [hf, hg, typedWordAt_append, List.map_append, leftLift_append, wordPerm_mul_leftLift]
      congr 2
      rw [h.2.2.1]
      rfl

/-- **The words of the source of a typed recipe** (the rule of the offsets): the typed word of the words of the source of the
recipe, from the lift before them, the outputs of the second arms of its tensor products having the permutations of
their source words. -/
theorem srcWord_typedRecipe (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l)) :
    ∀ (r : Recipe) (ρ : H), TypedOutLifts T lo ws ra outR r →
      recipeSrcWord (typedProgram T lo tl ws) (typedAddrMap H ra) (typedRecipe T lo ws ra outR ρ r) =
        typedWordAt T lo tl (recipeSrcWord ws ra r) (leftLift T.σ ((recipeSrcWord ws ra r).map lo) ρ)
  | .coupon l s t, ρ, _ => by
      simp only [recipeSrcWord, typedRecipe, srcPorts, recipeAddrT, typedAddrMap_typedAddr, List.flatMap_cons,
        List.flatMap_nil, List.append_nil]
      rw [portWordAt_typedAddr ws hmate hdual]
      rfl
  | .identity w, ρ, _ => by
      simp only [recipeSrcWord, typedRecipe, srcPorts, recipeAddrT, typedAddrMap_typedAddr, List.flatMap_cons,
        List.flatMap_nil, List.append_nil]
      rw [portWordAt_typedAddr ws hmate hdual]
      rfl
  | .cup w, ρ, _ => by
      simp only [recipeSrcWord, typedRecipe, srcPorts, List.flatMap_nil, typedWordAt_nil]
  | .cap w, ρ, _ => by
      simp only [recipeSrcWord, typedRecipe, srcPorts, recipeAddrT, typedAddrMap_typedAddr, List.flatMap_cons,
        List.flatMap_nil, List.append_nil]
      rw [portWordAt_typedAddr ws hmate hdual, portWordAt_typedAddr ws hmate hdual]
      simp only [Bool.false_eq_true, ↓reduceIte, portWordAt]
      rw [typedWordAt_append, List.map_append, leftLift_append, wordPerm_mul_leftLift, wordPerm_mul_leftLift]
      congr 2
      rw [leftLift, wordPerm_dualWord hmate, leftLift]
      group
  | .comp f g, ρ, h => by
      simp only [recipeSrcWord, typedRecipe, srcPorts] at h ⊢
      exact srcWord_typedRecipe hmate hdual f ρ h.1
  | .tensor f g, ρ, h => by
      have hf := srcWord_typedRecipe hmate hdual f ((outR g)⁻¹ * ρ) h.1
      have hg := srcWord_typedRecipe hmate hdual g ρ h.2.1
      simp only [recipeSrcWord, typedRecipe, srcPorts, List.flatMap_append] at hf hg ⊢
      rw [hf, hg, typedWordAt_append, List.map_append, leftLift_append, wordPerm_mul_leftLift]
      congr 2
      rw [h.2.2.2]
      rfl

end TypedRecipes

/-! ## The typed junctions of the recipes of the route -/

section Junctions

variable {L : ExactFieldPresentation} {R₀ R : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters R R₀.letters H} {lo : Letter → Fin R₀.letters} {tl : Letter → H → Letter}
  (NT : NodeTables R₀.signature) (ws : WordProgram) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (P : DecoProgram) (X : CompressedExpansion R₀.signature)
  (carries : Fin R₀.signature.coupons → Bool) (outR : Recipe → H)

/-- **The typed recipe has typed junctions** (the common right offset of a composite): at every
composite the two arms sit at one right lift and the words of the target of the first arm are the words of the source
of the second, so the typed words of the two sides agree, under every expansion of the typed datum. -/
theorem typedJunctions_typedRecipe (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
    (hws : ∀ a, (P.word a).map Prod.fst = ws.word a) {RT : RecordDatum L} (XT : CompressedExpansion RT.signature) :
    ∀ (r : Recipe) (ρ : H), WordsOK NT ws ra cutsAt segs P X carries r → TypedOutLifts T lo ws ra outR r →
      TypedJunctions (typedAddrMap H ra) (typedProgram T lo tl ws) XT (typedRecipe T lo ws ra outR ρ r)
  | .coupon _ _ _, _, _, _ => trivial
  | .identity _, _, _, _ => trivial
  | .cup _, _, _, _ => trivial
  | .cap _, _, _, _ => trivial
  | .comp f g, ρ, hW, hO => by
      refine ⟨typedJunctions_typedRecipe hmate hdual hws XT f ρ hW.1 hO.1,
        typedJunctions_typedRecipe hmate hdual hws XT g ρ hW.2.1 hO.2, ?_⟩
      have hf := tgtWord_typedRecipe ws ra outR hmate hdual f ρ hO.1
      have hg := srcWord_typedRecipe ws ra outR hmate hdual g ρ hO.2
      have e := tgtWord_eq_srcWord NT ws ra cutsAt segs P X carries hws hW
      unfold recipeTgtWord at hf
      unfold recipeSrcWord at hg
      rw [hf, hg]
      unfold recipeTgtWord recipeSrcWord at e
      rw [e]
  | .tensor f g, ρ, hW, hO =>
      ⟨typedJunctions_typedRecipe hmate hdual hws XT f _ hW.1 hO.1,
        typedJunctions_typedRecipe hmate hdual hws XT g ρ hW.2 hO.2.1⟩

omit [Fintype H] in
/-- **The outputs of the recipes of the route have the permutations of their words**: over a
plain program whose letters are the datum letters, the output of every second arm of a tensor product of a recipe
typed by segments with untwisted second arms has the permutation of its target words and of its source words. -/
theorem typedOutLifts_recipeOutR (hX : X.letterOf = lo) (hws : ∀ a, (P.word a).map Prod.fst = ws.word a)
    (hrl : ∀ a, NT.readLetter a = X.letterOf a) :
    ∀ r : Recipe, WordsOK NT ws ra cutsAt segs P X carries r →
      CExpr.TensorUntwistedT T.σ X ws (recipeC NT ws ra cutsAt r) →
      TypedOutLifts T lo ws ra (recipeOutR T X ws NT ra cutsAt) r
  | .coupon _ _ _, _, _ => trivial
  | .identity _, _, _ => trivial
  | .cup _, _, _ => trivial
  | .cap _, _, _ => trivial
  | .comp f g, hW, hU => ⟨typedOutLifts_recipeOutR hX hws hrl f hW.1 hU.1,
      typedOutLifts_recipeOutR hX hws hrl g hW.2.1 hU.2⟩
  | .tensor f g, hW, hU => by
      refine ⟨typedOutLifts_recipeOutR hX hws hrl f hW.1 hU.1, typedOutLifts_recipeOutR hX hws hrl g hW.2 hU.2.1,
        ?_, ?_⟩
      · show wordPerm T.σ (outLettersC X ws (recipeC NT ws ra cutsAt g)) = _
        rw [outLettersC_recipeC NT ws ra cutsAt segs P X carries hws hrl g hW.2, hX, recipeTgtWord,
          flatMap_portWordAt ws segs P hws _ (wordsOK_ports NT ws ra cutsAt segs P X carries g hW.2).2,
          segTgt_eq_flatMap]
      · show wordPerm T.σ (outLettersC X ws (recipeC NT ws ra cutsAt g)) = _
        rw [← hU.2.2, inLettersC_recipeC NT ws ra cutsAt segs P X carries hws g hW.2, hX, recipeSrcWord,
          flatMap_portWordAt ws segs P hws _ (wordsOK_ports NT ws ra cutsAt segs P X carries g hW.2).1,
          segSrc_eq_flatMap]

end Junctions

/-! ## The typed words of the tables -/

section Tables

variable {L : ExactFieldPresentation} {R₀ R : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters R R₀.letters H} {lo : Letter → Fin R₀.letters} {tl : Letter → H → Letter} (ws : WordProgram)

/-- **The typed words of an enlarged leaf** (a physical rail has permutation one): when the
source word of a table is a letter, its target word and a last letter of permutation one, the typed source word at the
lift before it is a letter, the typed target word at the lift before it and a letter. -/
theorem typedProgram_leafShape (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l)) {A B : ℕ} {x₀ x₁ : Letter}
    (hA : ws.word A = x₀ :: (ws.word B ++ [x₁])) (h₁ : T.σ (lo x₁) = 1) (ρ : H) :
    ∃ y y', (typedProgram T lo tl ws).word (typedAddr A (leftLift T.σ ((ws.word A).map lo) ρ)) =
      y :: ((typedProgram T lo tl ws).word (typedAddr B (leftLift T.σ ((ws.word B).map lo) ρ)) ++ [y']) := by
  rw [word_typedProgram hmate hdual, word_typedProgram hmate hdual, hA, typedWordAt_cons, typedWordAt_append]
  have hmid : T.σ (lo x₀) * leftLift T.σ ((x₀ :: (ws.word B ++ [x₁])).map lo) ρ =
      leftLift T.σ ((ws.word B).map lo) ρ := by
    rw [List.map_cons, List.map_append, leftLift, leftLift, wordPerm_cons, wordPerm_append, List.map_singleton,
      wordPerm_cons, wordPerm_nil, h₁]
    group
  rw [hmid]
  exact ⟨_, _, rfl⟩

/-- **The typed words of an enlarged leaf of the island shapes**: its source word `[Aᵛ] ++ Z ++ [A]` and its
target word `Z`, the strand letter `A` having permutation one. -/
theorem typedProgram_dlShape (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l)) {A B a : ℕ} {Z : Word}
    (hA : ws.word A = (IslandShape.dl a Z).source) (hB : ws.word B = (IslandShape.dl a Z).target)
    (h₁ : T.σ (lo (a, false)) = 1) (ρ : H) :
    ∃ y y', (typedProgram T lo tl ws).word (typedAddr A (leftLift T.σ ((ws.word A).map lo) ρ)) =
      y :: ((typedProgram T lo tl ws).word (typedAddr B (leftLift T.σ ((ws.word B).map lo) ρ)) ++ [y']) :=
  typedProgram_leafShape ws hmate hdual (x₀ := (a, true)) (x₁ := (a, false)) (by rw [hA, hB]; rfl) h₁ ρ

/-- **The typed words of a transport** (a current has permutation one): when the source word
of a table is the travelling word and a letter of permutation one and its target word a letter and the travelling word,
the typed source word at the lift before it is the typed travelling word and a letter, and the typed target word at the
lift before it a letter and the same typed travelling word. -/
theorem typedProgram_transportShape (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l)) {A B : ℕ} {Y : Word} {x x' : Letter}
    (hA : ws.word A = Y ++ [x]) (hB : ws.word B = x' :: Y) (hx : T.σ (lo x) = 1) (ρ : H) :
    (typedProgram T lo tl ws).word (typedAddr A (leftLift T.σ ((ws.word A).map lo) ρ)) =
        typedWordAt T lo tl Y (leftLift T.σ (Y.map lo) ρ) ++ [tl x ρ] ∧
      (typedProgram T lo tl ws).word (typedAddr B (leftLift T.σ ((ws.word B).map lo) ρ)) =
        tl x' (leftLift T.σ ((x' :: Y).map lo) ρ) :: typedWordAt T lo tl Y (leftLift T.σ (Y.map lo) ρ) := by
  have hl : leftLift T.σ ([lo x] : List (Fin R₀.letters)) ρ = ρ := by
    rw [leftLift, wordPerm_cons, wordPerm_nil, hx]
    group
  refine ⟨?_, ?_⟩
  · rw [word_typedProgram hmate hdual, hA, typedWordAt_append, List.map_append, leftLift_append, List.map_singleton,
      hl, wordPerm_mul_leftLift, typedWordAt_cons, typedWordAt_nil]
  · rw [word_typedProgram hmate hdual, hB, typedWordAt_cons]
    congr 2
    rw [List.map_cons, leftLift, leftLift, wordPerm_cons]
    group

end Tables

/-! ## The read gates -/

section ReadGates

/-- **A port kept by every gate is the inner port.** -/
theorem innerPort_portNext_leg {L : ExactFieldPresentation} (R : RecordDatum L) (line : Fin R.letters → Bool)
    (ℓ₀ : Fin R.letters) (legs : List (List (Fin R.letters))) {Q : List (Fin R.letters)} (hQ : Q ∈ legs) :
    ∀ W : List (Fin R.letters), innerPort (portNext R line ℓ₀ legs) W Q = Q
  | [] => rfl
  | a :: W => by
      show innerPort (portNext R line ℓ₀ legs) W (portNext R line ℓ₀ legs a Q) = Q
      rw [portNext_leg R line ℓ₀ legs hQ a]
      exact innerPort_portNext_leg R line ℓ₀ legs hQ W

/-- **The inner port at a leg port has the length of the port** (the length obligation of the read gate). -/
theorem length_innerPort_portNext_leg {L : ExactFieldPresentation} (R : RecordDatum L) (line : Fin R.letters → Bool)
    (ℓ₀ : Fin R.letters) (legs : List (List (Fin R.letters))) {Q : List (Fin R.letters)} (hQ : Q ∈ legs)
    (W : List (Fin R.letters)) : (innerPort (portNext R line ℓ₀ legs) W Q).length = Q.length := by
  rw [innerPort_portNext_leg R line ℓ₀ legs hQ W]

/-- **The inner port at a leg port of summed letters has summed letters** (the summed middle of the read gate). -/
theorem summed_innerPort_portNext_leg {L : ExactFieldPresentation} (R : RecordDatum L) (line : Fin R.letters → Bool)
    (ℓ₀ : Fin R.letters) (legs : List (List (Fin R.letters))) {Q : List (Fin R.letters)} (hQ : Q ∈ legs)
    {sm : Fin R.letters → Bool} (hs : ∀ y ∈ Q, sm y = true) (W : List (Fin R.letters)) :
    ∀ y ∈ innerPort (portNext R line ℓ₀ legs) W Q, sm y = true := by
  rw [innerPort_portNext_leg R line ℓ₀ legs hQ W]
  exact hs

/-- A port of constant length under every gate keeps its length through the gates. -/
theorem length_innerPort_eq {α β : Type} (nextPort : α → List β → List β)
    (hport : ∀ a Q, (nextPort a Q).length = Q.length) :
    ∀ (W : List α) (Q : List β), (innerPort nextPort W Q).length = Q.length
  | [], _ => rfl
  | a :: W, Q => (length_innerPort_eq nextPort hport W (nextPort a Q)).trans (hport a Q)

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a) (DT : DecoReading RT)
  {act : H → RT.Perms → RT.Perms} {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))}
  (hact : ∀ t g, τ t * RT.slotSigma g = RT.slotSigma (act t g) * τ t) (hmul : ∀ t u, τ (t * u) = τ t * τ u)
  (pv : ℕ → RT.Perms ⋊[actHom hact hmul] H)

/-- **Letters of permutation one do not move the lift** at the typed datum. -/
theorem tdAfter_eq_self {w : List (Fin R₀.letters)} (hσ : ∀ c ∈ w, T.σ c = 1) (l : H) :
    (tdMemberReading T lo tl hreaders DT hact hmul pv).after l w = l :=
  (tdAfter_eq_wordPerm T lo tl hreaders DT hact hmul pv l w).trans (by rw [wordPerm_eq_one hσ, one_mul])

/-- **The middle of the target of a read gate returns to its lift** (the middle is read at its lift in the
target, its letters rails of permutation one): after the far segments and the middle segments, read from the lift of
the target, the lift after the far segments. -/
theorem tdRetM (P : DecoProgram) (PW : ℕ → DecoWord) (Λ : ℕ → H) (b : ℕ) (F M : List (ℕ × Bool × Bool × ℕ))
    (hM : ∀ x ∈ (segDecoWord P M).map Prod.fst, T.σ (lo x) = 1) :
    (tdMemberReading T lo tl hreaders DT hact hmul pv).after
        ((tdMemberReading T lo tl hreaders DT hact hmul pv).after
          ((tdMemberReading T lo tl hreaders DT hact hmul pv).liftOfPort PW Λ (b, false))
          (((segDecoWord P F).map Prod.fst).map (tdMemberReading T lo tl hreaders DT hact hmul pv).lo))
        (((segDecoWord P M).map Prod.fst).map (tdMemberReading T lo tl hreaders DT hact hmul pv).lo) =
      (tdMemberReading T lo tl hreaders DT hact hmul pv).after
        ((tdMemberReading T lo tl hreaders DT hact hmul pv).liftOfPort PW Λ (b, false))
        (((segDecoWord P F).map Prod.fst).map (tdMemberReading T lo tl hreaders DT hact hmul pv).lo) :=
  tdAfter_eq_self T lo tl hreaders DT hact hmul pv (w := ((segDecoWord P M).map Prod.fst).map lo)
    (fun c hc => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
      exact hM x hx) _

end ReadGates

end SymPlGH.Record.Direct
