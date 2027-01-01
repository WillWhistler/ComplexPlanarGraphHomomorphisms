module

public import SymPlGH.Evaluation.Odd.Record.LiftedLiveZ
public import SymPlGH.Even.Direct.AnchoredCLMapAddr

/-!
# The live labellings of the record in the labelled frame at the expression of a route entry

Sections 12 and 14, read in the labelled frame of
Section 13.

The expression of a route entry is the compiled expression of the replay with its ports moved to the compressed word
program (Section 14: the compilation reads the words only at the ports). Its turn slots are anchored at the lift `1`
when those of the compiled expression are (`anchoredCL_mapAddr`). So every labelling consistent at the lift `1`, with
the readers of the untyped letters, reading the text `y` with a nonzero record in the labelled frame, reads a turn
tuple with the property `P` of the turn tuple `t`, when `t` is compatible with `y` on the domain `Z_*`
(`liveAgrees_twRecord_mapAddr`); this is the record side of `hlive` at the route.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section RouteLive

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {laws : RT.Laws} {sm : Fin R₀.letters → Bool}
  {couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount}
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {X : CompressedExpansion R₀.signature} {ws wsR : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCap : ∀ a : Letter, OExpr R₀.signature [X.letterOf (dualLetter a), X.letterOf a] []}
  {rail : Letter → Bool} {d : ℕ} {code : RT.Perms ↪ Fin d}
  {carries : Fin R₀.signature.coupons → Bool} {isStrip : ℕ → Bool} {inProgram outP inPR outPR : CExpr R₀.signature → H}
  {tabC tabCR : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop}
  {tabF tabFR : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount}

/-- **Every live labelling of the record in the labelled frame at an expression with moved ports reads the turn tuple
compatible on `Z_*`** (Sections 13 and 14): the expression `cR` of the replay has anchored turn slots at the lift `1`
with no internal slots over the word program `wsR`; its ports are moved by `f` to ports of `ws` carrying the same
words, the tables are read through the moved ports and the permutations of the words of the nodes
are unchanged. Then every labelling consistent at the lift `1`, with readers `readers` equal to those of
the untyped letters, reading `y` with a nonzero record in the labelled frame, reads at the turn coordinates of the moved
expression a tuple with the property `P`, when the turn tuple `t` has the property `P` and is compatible with `y`
whenever `y` lies in `Z_*`. -/
theorem liveAgrees_twRecord_mapAddr (readers : Fin R₀.letters → ℕ) (hrd : readers = R₀.readerCount)
    (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a) (hr : ∀ a, readers a ≤ d)
    (I : T.LiftedStrandInputs laws sm (hrd ▸ hreaders) couponOutL mat A act X ws letterCup letterCap rail code
      (hrd ▸ hr) carries isStrip inProgram outP tabC tabF)
    (hA : TwistLaws RT A act) (hT : TwistsLetters A T laws)
    (hR : TwistsReaders A T R₀.readerCount (hrd ▸ hreaders)) (hact1 : ∀ t, act t 1 = 1)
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
    (f : ℕ × Bool → ℕ × Bool) (cR : CExpr R₀.signature) (hc : cR.PortsMoved wsR ws f)
    (htabC : ∀ l s t, (CExpr.table (S := R₀.signature) l s t).PortsMoved wsR ws f → tabC l (f s) (f t) = tabCR l s t)
    (htabF : ∀ l s t, (CExpr.table (S := R₀.signature) l s t).PortsMoved wsR ws f → tabF l (f s) (f t) = tabFR l s t)
    (hin : ∀ g : CExpr R₀.signature, g.PortsMoved wsR ws f → inProgram (g.mapAddr f) = inPR g)
    (hout : ∀ g : CExpr R₀.signature, g.PortsMoved wsR ws f → outP (g.mapAddr f) = outPR g)
    (hanchR : T.AnchoredCL (hrd ▸ hreaders) code act inPR outPR X wsR letterCup couponOutL carries tabCR tabFR
      (fun _ _ _ => []) 1 cR)
    (ho : CExpr.OccReadS carries (cR.mapAddr f)) (hbl : CExpr.SumBlindC X ws carries isStrip sm (cR.mapAddr f))
    {e : OExpr R₀.signature [] []} {ps : List ℕ} (h : CExpr.expandVars X ws (cR.mapAddr f) = some (⟨[], [], e⟩, ps))
    (y t : List (Fin d)) (ht : t.length = (wordCoords ws X (turnCoords X letterCup ws) (cR.mapAddr f)).length)
    (hcompatZ : T.ZStarCL (hrd ▸ hreaders) code act inProgram outP X ws letterCup couponOutL carries tabC tabF 1
        (cR.mapAddr f) y →
      T.StrandCompatibleCL (hrd ▸ hreaders) code act inProgram outP X ws letterCup couponOutL carries tabC tabF 1
        (cR.mapAddr f) y t [])
    (P : List (Fin d) → Prop) (hP : P t) :
    ∀ ℓ : Expr.Labels RT.Perms readers e,
      RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers 1 e ℓ →
      Agrees code hr e ℓ ps y →
      twRecord RT laws T mat A readers (T.liftedReader readers hreaders) e ℓ ≠ 0 →
      ∃ t', Agrees code hr e ℓ (wordCoords ws X (turnCoords X letterCup ws) (cR.mapAddr f)) t' ∧ P t' := by
  subst hrd
  have hanch := (anchoredCL_mapAddr T hreaders code act X letterCup couponOutL carries f htabC htabF hin hout
    (fun _ _ _ => []) 1 cR hc).mpr hanchR
  exact LiftedLetters.liveAgrees_of_anchoredL I hA hT hR hact1 hcupX hcapX hcupT hcapS hinP houtP ho hbl h 1 hanch
    y t ht hcompatZ P hP

end RouteLive

end SymPlGH.Record.Direct
