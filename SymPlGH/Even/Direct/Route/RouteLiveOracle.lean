module

public import SymPlGH.Even.Direct.Route.RouteLiveAnchoredL

/-!
# The live labellings at an expression with moved ports read the turn tuple compatible on `Z_*`

Sections 12 and 14, read in the labelled frame of
Section 13: `liveAgrees_twRecord_mapAddr` at the property of being the turn tuple itself, so
every labelling consistent at the lift `1` reading `y` with a nonzero record in the labelled frame reads at the turn
coordinates the turn tuple compatible with `y` on `Z_*` (`liveAgrees_oracle_mapAddr`); this is the hypothesis `hlive` of
the root of a walk at the tuple.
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
compatible on `Z_*`** (Sections 13 and 14): `liveAgrees_twRecord_mapAddr` at
the property of being the turn tuple `t`. -/
theorem liveAgrees_oracle_mapAddr (readers : Fin R₀.letters → ℕ) (hrd : readers = R₀.readerCount)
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
        (cR.mapAddr f) y t []) :
    ∀ ℓ : Expr.Labels RT.Perms readers e,
      RT.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers 1 e ℓ →
      Agrees code hr e ℓ ps y →
      twRecord RT laws T mat A readers (T.liftedReader readers hreaders) e ℓ ≠ 0 →
      Agrees code hr e ℓ (wordCoords ws X (turnCoords X letterCup ws) (cR.mapAddr f)) t := by
  intro ℓ hcons hag hz
  obtain ⟨t', ht', rfl⟩ := liveAgrees_twRecord_mapAddr readers hrd hreaders hr I hA hT hR hact1 hcupX hcapX hcupT
    hcapS hinP houtP f cR hc htabC htabF hin hout hanchR ho hbl h y t ht hcompatZ (fun t' => t' = t) rfl ℓ hcons hag
    hz
  exact ht'

end RouteLive

end SymPlGH.Record.Direct
