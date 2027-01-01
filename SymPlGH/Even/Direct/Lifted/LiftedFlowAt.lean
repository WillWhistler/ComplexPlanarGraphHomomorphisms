module

public import SymPlGH.Even.Direct.Lifted.LiftedRecipeBase

/-!
# The flow through a node at the lifts

Lemmas 14.34 and 14.37, read at the lifts.

A node at a right lift carries a selected word agreeing off the summed letters with a typed word `A` at its input to a
word agreeing with `B` at its output (`FlowAtL`), compatibly with the strands. A composite carries the input through its
first arm and the result through its second, both at the right lift (`flowAtL_comp`). A tensor product carries the
first part of its input through its first arm at the left lift of the output of the second arm, after moving it by
the top label of the second arm at the lifts (`flowAtL_tensor`): the first part of the input is read at the left lift of
the input of the second arm, the first arm at the left lift of its output, and the move relates the two (Lemma 14.34).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section FlowAt

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms)
  (inProgram outP : CExpr R₀.signature → H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (carries : Fin R₀.signature.coupons → Bool)
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)
  (sm : Fin R₀.letters → Bool)

/-- **A node carries its input to its output at a right lift** (Lemma 14.34 at the lifts): every selected word with the
letters `u` agreeing with `A` off the summed letters is compatible with the strands, and the node carries it to a word
with the letters `v` agreeing with `B` off the summed letters. -/
def FlowAtL (ρ : H) (c : CExpr R₀.signature) (y t : List (Fin d)) (u v : List (Fin R₀.letters))
    (A B : SelWord RT) : Prop :=
  ∀ σ : TSel R₀.readerCount, SelAgreeL sm u σ A →
    T.StrandCompatibleCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ c y t σ ∧
      SelAgreeL sm v (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c y t σ) B

variable {T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF sm}

/-- **A composite carries its input through its arms** at the right lift. -/
theorem flowAtL_comp {ρ : H} {f g : CExpr R₀.signature} {yf yg tf tg : List (Fin d)}
    {u w v : List (Fin R₀.letters)} {A B C : SelWord RT} (hyf : yf.length = nVars f)
    (htf : tf.length = nTurns X ws letterCup f)
    (hf : FlowAtL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF sm ρ f yf tf u w A B)
    (hg : FlowAtL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF sm ρ g yg tg w v B C) :
    FlowAtL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF sm ρ (.comp f g)
      (yf ++ yg) (tf ++ tg) u v A C := by
  intro σ hσ
  obtain ⟨cf, af⟩ := hf σ hσ
  obtain ⟨cg, ag⟩ := hg _ af
  have ey1 : (yf ++ yg).take (nVars f) = yf := by rw [← hyf, List.take_left' rfl]
  have ey2 : (yf ++ yg).drop (nVars f) = yg := by rw [← hyf, List.drop_left' rfl]
  have et1 : (tf ++ tg).take (nTurns X ws letterCup f) = tf := by rw [← htf, List.take_left' rfl]
  have et2 : (tf ++ tg).drop (nTurns X ws letterCup f) = tg := by rw [← htf, List.drop_left' rfl]
  refine ⟨?_, ?_⟩
  · simp only [LiftedLetters.StrandCompatibleCL]
    split_ifs
    · rw [ey1, ey2, et1, et2]
      exact ⟨cf, cg⟩
  · simp only [LiftedLetters.flowCL]
    rw [ey1, ey2, et1, et2]
    exact ag

/-- **An identity carries its input** when its two sides agree. -/
theorem flowAtL_identity {ρ : H} (q : ℕ × Bool) (y t : List (Fin d)) {u : List (Fin R₀.letters)}
    {A : SelWord RT} :
    FlowAtL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF sm ρ (.identity q) y t u u A A :=
  fun _ hσ => ⟨trivial, hσ⟩

end FlowAt

end SymPlGH.Record.Direct
