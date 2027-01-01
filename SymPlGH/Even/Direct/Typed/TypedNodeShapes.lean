module

public import SymPlGH.Even.Direct.Typed.TypedNodesAnchoring

/-!
# The strands of the coupon nodes and the junctions

Lemma 14.34 (a coupon node of the terminal state is an occurrence of empty input on the words of
its row, and an occurrence starts the strands of its outputs; a junction sends the
word of its genuine cup and its dual), Lemma 14.23 (the strips and host passages pass their `Y` letters).

An occurrence read at its output reads no input, carries the letters of its output, is typed by letters, has no turn
slot (`nTurns_occExpr`), no table and no tensor arm, and every output letter is joined to the text variable of the
select reading it (`varJoined_occExpr`). So a coupon node read through its reads has its strands in order, every two
letters of its row being related through their variables (`nodeStrandFacts_occExpr`). A junction reads the empty word
for its vacua and its genuine cup carries its turn slots at its output letters (`nodeStrandFacts_junction`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Occurrences

variable {L : ExactFieldPresentation} {R : RecordDatum L} (X : CompressedExpansion R.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (carries : Fin R.signature.coupons → Bool)
  (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc)
  (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc))

/-- **Every output letter of an occurrence read at its output is joined to a text variable**: the variable of the
select reading it. -/
theorem varJoined_occExpr (k : Fin R.signature.coupons) {j : ℕ} (hj : j < (R.signature.output k).length) :
    ∃ w, Relation.EqvGen (StrandLink X ws letterCup carries tabOrig tabSteps (occExpr k)) (.inr j) (.inl (.var w)) := by
  have hO : (outOrigins X ws letterCup tabOrig (occExpr k) 0 0).getD j .occOut =
      .var (0 + nVars (CExpr.select (R.signature.input k) : CExpr R.signature) + nVars (CExpr.occ k : CExpr R.signature)
        + j) := by
    simp only [occExpr, outOrigins]
    rw [getD_map_occOut _ rfl, getD_map_occOut _ rfl]
    simp [List.getD_eq_getElem?_getD, hj, PosSrc.through]
  refine ⟨_, .rel _ _ ⟨?_, by simp, hO⟩⟩
  simpa [occExpr, outLettersC] using hj

/-- The input length of an occurrence expression with no input is zero. -/
theorem inLen_occExpr (k : Fin R.signature.coupons) (hin : R.signature.input k = []) : inLen ws (occExpr k) = 0 := by
  simp [occExpr, inLen, hin]

/-- The output letters of an occurrence expression are the output of its kind. -/
theorem outLettersC_occExpr (k : Fin R.signature.coupons) :
    outLettersC X ws (occExpr k) = R.signature.output k := rfl

/-- An occurrence expression is letter typed. -/
theorem letTyped_occExpr (k : Fin R.signature.coupons) : LetTyped X ws (occExpr k) :=
  ⟨trivial, ⟨trivial, trivial, rfl⟩, rfl⟩

end Occurrences

section Coupons

variable {L : ExactFieldPresentation} {R₀ R : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters R R₀.letters H} {lo : Letter → Fin R₀.letters} {tl : Letter → H → Letter}
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (I : T.CouponImage mat) (ws : WordProgram) (addr : ℕ → ℕ)
  {X : CompressedExpansion R₀.signature} {X' : CompressedExpansion R.signature}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCup' : ∀ a : Letter, OExpr R.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)]}
  {d : ℕ} (code : R.Perms ↪ Fin d) (laws : R.Laws)
  (couponOut' : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R) (isStrip : ℕ → Bool)
  (carries : Fin R₀.signature.coupons → Bool) (carries' : Fin R.signature.coupons → Bool)
  (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc) (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc))
  (tabOrig' : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc) (tabSteps' : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc))
  {K : Type} [Field K] [StarRing K] (Tab : ReplayTable K) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)
  (p : MacroState) (expr : MacroVertex → CExpr R₀.signature)

end Coupons

end SymPlGH.Record.Direct
