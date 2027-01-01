module

public import SymPlGH.Evaluation.Odd.Record.LiftedStrandCompat

/-!
# The live labelling of a closed expansion at the lifts

Section 12 (every strand, circles included, has a start reader with
a variable of the text), Sections 12 and 14, read in the labelled frame of Section 14: the
closed expansion over the untyped datum is read at a right lift, its labels in the slot lists of the typed datum.

Two labellings consistent at a lift that agree at the variables of the text and at the turn slots are equal
(`LiftedLetters.labels_eq_of_agreesL`): the other labels are fixed by consistency, those of the read cups, read caps and
tables by their slots. When the turn slots are anchored at the lift (`LiftedLetters.AnchoredCL`: at a tuple of the text
and of the internal slots, at most one tuple of turn slots reads every strand at its carried position), at most one
labelling consistent at the lift with a given tuple of the text has a nonzero lifted record
(`LiftedLetters.liveUnique_of_anchoredL`), and every such labelling reads a turn tuple that reads every strand at its
carried position (`LiftedLetters.hlive_of_anchoredL`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.NativeOwner
open SymPlGH.Record.Direct (CExpr CompressedExpansion WordProgram OExpr Letter Word readsSlots wordCup readCup
  wordCapAt dualLetter portWordAt castSource)

/-! ## The tuple of the turn slots of a labelling -/

section Turns

variable {n : ℕ} {S : CouponSignature n} {G : Type} [One G] {readers : Fin n → ℕ} {d : ℕ} (code : G ↪ Fin d)
  (hr : ∀ a, readers a ≤ d)

/-- **The tuple of the turn slots of a labelling**: its code at the given coordinates. -/
def turnTupleG {e : OExpr S [] []} (ℓ : Expr.Labels G readers e) (coords : List ℕ) : List (Fin d) :=
  coords.map fun p => (Expr.encode code hr e ℓ).getD p (code 1)

/-- The turn tuple of a labelling at coordinates within the arity agrees with the labelling there. -/
theorem agrees_turnTupleG {e : OExpr S [] []} (ℓ : Expr.Labels G readers e) (coords : List ℕ)
    (hb : ∀ p ∈ coords, p < Expr.arity e) : Agrees code hr e ℓ coords (turnTupleG code hr ℓ coords) := by
  unfold Agrees turnTupleG
  rw [List.forall₂_map_right_iff]
  refine List.forall₂_same.mpr fun p hp => ?_
  have hp' : p < (Expr.encode code hr e ℓ).length := by rw [Expr.length_encode]; exact hb p hp
  rw [List.getElem?_eq_getElem hp', List.getD_eq_getElem _ _ hp']

end Turns

namespace LiftedLetters

/-! ## Labels fixed by the text and the turn slots -/

section Labels

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {laws : RT.Laws} {sm : Fin R₀.letters → Bool}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount}
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCap : ∀ a : Letter, OExpr R₀.signature [X.letterOf (dualLetter a), X.letterOf a] []}
  {rail : Letter → Bool} {d : ℕ} {code : RT.Perms ↪ Fin d} {hr : ∀ a, R₀.readerCount a ≤ d}
  {carries : Fin R₀.signature.coupons → Bool} {isStrip : ℕ → Bool} {inProgram outP : CExpr R₀.signature → H}
  {tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop}
  {tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount}

end Labels

/-! ## Anchored turn slots and the live labelling -/

section Anchored

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms) (inProgram outP : CExpr R₀.signature → H)
  (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (carries : Fin R₀.signature.coupons → Bool)
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)

/-- **The turn slots are anchored at a right lift** (Lemma 14.34: every strand, circles included, has a start reader
with a variable of the text): at a tuple of the text and of the internal slots, at most one tuple of turn slots reads
every strand at its carried position at the lift. -/
def AnchoredCL (intl : ℕ → Word → Word → List ℕ) (ρ : H) (c : CExpr R₀.signature) : Prop :=
  ∀ y t t' : List (Fin d), t.length = (wordCoords ws X (turnCoords X letterCup ws) c).length →
    t'.length = (wordCoords ws X (turnCoords X letterCup ws) c).length → ReadsRange c y →
    T.StrandCompatibleCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ c y t [] →
    T.StrandCompatibleCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ c y t' [] →
    (∀ k ∈ internalIdx X ws letterCup intl c, t[k]? = t'[k]?) → t = t'

end Anchored

section Live

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {laws : RT.Laws} {sm : Fin R₀.letters → Bool}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount}
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCap : ∀ a : Letter, OExpr R₀.signature [X.letterOf (dualLetter a), X.letterOf a] []}
  {rail : Letter → Bool} {d : ℕ} {code : RT.Perms ↪ Fin d} {hr : ∀ a, R₀.readerCount a ≤ d}
  {carries : Fin R₀.signature.coupons → Bool} {isStrip : ℕ → Bool} {inProgram outP : CExpr R₀.signature → H}
  {tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop}
  {tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount}

/-- **Every live labelling at a lift reads the oracle turn tuple** (Section 12 in the labelled frame), when the
turn slots are anchored at the lift, the oracle turn tuple has the right length and reads every strand at its carried
position, and the internal slots of every live labelling are those of the oracle. -/
theorem hlive_of_anchoredL
    (I : T.LiftedStrandInputs laws sm hreaders couponOutL mat A act X ws letterCup letterCap rail code hr carries
      isStrip inProgram outP tabC tabF)
    (hA : TwistLaws RT A act) (hT : TwistsLetters A T laws) (hR : TwistsReaders A T R₀.readerCount hreaders)
    (hact1 : ∀ t, act t 1 = 1)
    (hcupX : ∀ w, X.cup w = some (readCup X.letterOf letterCup w))
    (hcapX : ∀ w, X.cap w = some (wordCapAt X.letterOf letterCap rail w))
    (hcupT : ∀ w, readSlots (readCup X.letterOf letterCup w) =
      (readsSlots ((w ++ WordNode.dualWord w).map X.letterOf)).map
        (· + (1 + Expr.arity (wordCup X.letterOf letterCup w))))
    (hcapS : ∀ a, readSlots (letterCap a) = [])
    (hinP : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → inProgram c = wordPerm T.σ E.1)
    (houtP : ∀ (c : CExpr R₀.signature) {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ},
      CExpr.expandVars X ws c = some (E, ps) → outP c = wordPerm T.σ E.2.1)
    {c : CExpr R₀.signature} (ho : CExpr.OccReadS carries c) (hbl : CExpr.SumBlindC X ws carries isStrip sm c)
    {e : OExpr R₀.signature [] []} {ps : List ℕ} (h : CExpr.expandVars X ws c = some (⟨[], [], e⟩, ps))
    {intl : ℕ → Word → Word → List ℕ} (ρ : H)
    (hanch : T.AnchoredCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF intl ρ c)
    (y : List (Fin d)) (hyr : ReadsRange c y) (t : List (Fin d))
    (ht : t.length = (wordCoords ws X (turnCoords X letterCup ws) c).length)
    (hcompat : T.StrandCompatibleCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ c y t [])
    (hint : ∀ ℓ : Expr.Labels RT.Perms R₀.readerCount e,
      RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act R₀.readerCount ρ e ℓ →
      Agrees code hr e ℓ ps y →
      Expr.readRoot RT.comul RT.root RT.reading
        (Expr.liftTerm (RT.regAlgebra laws) T.dim T.σ (T.passage laws) mat (twistedResolution RT A) R₀.readerCount
          (T.liftedReader R₀.readerCount hreaders) ρ e ℓ) ≠ 0 →
      ∀ k ∈ internalIdx X ws letterCup intl c,
        (turnTupleG code hr ℓ (wordCoords ws X (turnCoords X letterCup ws) c))[k]? = t[k]?) :
    ∀ ℓ : Expr.Labels RT.Perms R₀.readerCount e,
      RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act R₀.readerCount ρ e ℓ →
      Agrees code hr e ℓ ps y →
      Expr.readRoot RT.comul RT.root RT.reading
        (Expr.liftTerm (RT.regAlgebra laws) T.dim T.σ (T.passage laws) mat (twistedResolution RT A) R₀.readerCount
          (T.liftedReader R₀.readerCount hreaders) ρ e ℓ) ≠ 0 →
      Agrees code hr e ℓ (wordCoords ws X (turnCoords X letterCup ws) c) t := by
  intro ℓ hc hy hne
  have hb := wordCoords_lt ws (turnCoords_lt (ws := ws) (letterCup := letterCup) hcupX) c h
  have hw := agrees_turnTupleG code hr ℓ _ hb
  have k := compatible_of_liftRecord I hA hT hR hact1 hcupX hcapX hcupT hcapS hinP houtP ho hbl h ρ ℓ _ _ hc hy hw
    hne
  have heq := hanch _ _ _ (by simp [turnTupleG]) ht hyr k hcompat (hint ℓ hc hy hne)
  rw [← heq]
  exact hw

end Live

end LiftedLetters

end SymPlGH.Evaluation.Odd.Record
