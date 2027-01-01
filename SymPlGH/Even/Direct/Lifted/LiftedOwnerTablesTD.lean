module

public import SymPlGH.Even.Direct.Lifted.LiftedOwnerCapsTD

/-!
# The tables of list `1` of an owner recipe flow at the typed datum

Lemmas 14.34 and 14.37, read at the lifts.

The oracle reads the table of a coupon of list `1` at its value at its lift (`oracle_table_rdTD`) and nothing at the
readers of its read inputs and fresh outputs (`oracle_tableReaders_rdTD`). So a coupon of list `1` whose table fits
(`TableFitL`) and flows (`TableFlowAtL`) at its lift, its readers reading their letters at the positions of its source
and target, carries its source to its target (`recipeFlowsFL_tableCoupon_td`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

/-! ## The oracle at a table -/

section Oracle

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (outP : CExpr R₀.signature → H) (ws : WordProgram) (NT : NodeTables R₀.signature) (ra : ℕ → ℕ)
  (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ)) (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (cw cv : ℕ → List AccTerm)
  (tabV : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R₀ AccTerm)) (rail : Letter → Bool)
  (mr : MemberReading R₀ RT) (wv : H → CExpr R₀.signature → DecoSel R₀ mr.M → SelWord RT) (ev : AccTerm → mr.M)
  (O : ℕ → SelWord RT)

/-- **The oracle reads the table of a coupon of list `1` at its value at its lift.** -/
theorem oracle_table_rdTD {ρ : H} {l s t offW offV : ℕ} {ms : List AccTerm} (hL : NT.listOne l = true)
    (hO : RecipeOracleL outP ws NT ra cutsAt segs cw cv tabV rail wv ev O ρ (.coupon l s t) offW offV ms) :
    O (offW + inWords NT ws l (ra s) (ra t)) = tableValL (mr := mr) (ws := ws) (NT := NT) (ra := ra) (cw := cw)
      (tabV := tabV) (wv := wv) (ev := ev) ρ l s t offW ms := by
  have hc : recipeC NT ws ra cutsAt (.coupon l s t) = couponExpr NT ws l (ra s) (ra t) := rfl
  have hwc := wordCount_couponExpr_listOne (NT := NT) (ws := ws) (l := l) (s := ra s) (t := ra t) hL
  have hwT := one_le_wordCount_tableExpr (NT := NT) (ws := ws) (l := l) (s := ra s) (t := ra t)
  rw [hO _ (by omega) (by rw [hc]; omega), hc, Nat.add_sub_cancel_left,
    wordLiftAtL_couponExpr_table outP ws NT wv ρ l (ra s) (ra t) hL]
  have hv : ((passTurns NT ws ra cutsAt segs cw cv tabV rail (.coupon l s t) offW offV ms).lookup
      (offW + inWords NT ws l (ra s) (ra t))).getD (.lit []) =
      (tabV l (ra s) (ra t) ms (cw (offW + inWords NT ws l (ra s) (ra t)))).getD (.lit []) := by
    simp only [passTurns, hL, ite_true]
    cases tabV l (ra s) (ra t) ms (cw (offW + inWords NT ws l (ra s) (ra t))) <;> simp
  rw [hv]
  rfl

/-- **The oracle reads nothing at the readers of a coupon of list `1`.** -/
theorem oracle_tableReaders_rdTD (hw0 : ∀ lam J, wv lam J (.lit []) = []) {ρ : H} {l s t offW offV : ℕ}
    {ms : List AccTerm} (hL : NT.listOne l = true)
    (hO : RecipeOracleL outP ws NT ra cutsAt segs cw cv tabV rail wv ev O ρ (.coupon l s t) offW offV ms) :
    ∀ k, offW ≤ k → k < offW + wordCount (couponExpr NT ws l (ra s) (ra t)) →
      k ≠ offW + inWords NT ws l (ra s) (ra t) → O k = [] := by
  intro k h1 h2 h3
  rw [hO k h1 h2]
  have hk : (k == offW + inWords NT ws l (ra s) (ra t)) = false := by simpa using h3
  simp only [passTurns, hL, ite_true]
  cases tabV l (ra s) (ra t) ms (cw (offW + inWords NT ws l (ra s) (ra t))) <;>
    simp only [Option.map_none, Option.map_some, Option.toList_none, Option.toList_some, List.lookup, hk] <;>
    exact wordLiftAtL_lit_nil outP wv ev hw0 ρ _ _

end Oracle

section TD

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (D₀ : DecoReading R₀)
  (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
  (P : DecoProgram) (κ : ℕ → H)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (hr : ∀ a, RT.readerCount a ≤ d)
  (inProgram outP : CExpr R₀.signature → H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (carries : Fin R₀.signature.coupons → Bool)
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)
  (sm : Fin R₀.letters → Bool) (free : List ℕ)
  (NT : NodeTables R₀.signature) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (cw cv : ℕ → List AccTerm)
  (tabV : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R₀ AccTerm)) (rail : Letter → Bool)
  (TableOK : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R₀ AccTerm) → Prop)
  (wv : H → CExpr R₀.signature → DecoSel R₀ (RT.Perms ⋊[actHom hτ.act hτ.mul] H) → SelWord RT)
  (ev : AccTerm → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (y : List (Fin d)) (O : ℕ → SelWord RT)

local notation "𝓡" => rdTD T lo tl loT hτ pv D₀ untyped hcount P κ
local notation "𝓅𝓁" => fun (lam : H) (q : ℕ × Bool) => (permLift (outP (CExpr.identity q)) lam : H)

/-- **A coupon of list `1` of an owner recipe carries its source to its target at the typed datum**
(Lemmas 14.34 and 14.37): its table fits and flows at its lift, and the readers of its read inputs and of its fresh
outputs read their letters at the positions of its source and of its target. -/
theorem recipeFlowsFL_tableCoupon_td (hact1 : ∀ t, act t 1 = 1) (hw0 : ∀ lam J, wv lam J (.lit []) = [])
    {ρ : H} {l s t offW offV offT : ℕ} {ms : List AccTerm} (hL : NT.listOne l = true)
    (hO : RecipeOracleL outP ws NT ra cutsAt segs cw cv tabV rail wv ev O ρ (.coupon l s t) offW offV ms)
    (hfit : TableFitL (mr := 𝓡) (X := X) (ws := ws) (letterCup := letterCup) (NT := NT) (ra := ra) (cw := cw)
      (tabV := tabV) (wv := wv) (ev := ev) ρ (.coupon l s t) offW offV ms)
    (hflow : TableFlowAtL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF sm NT ra cutsAt
      segs cw cv tabV 𝓡 P 𝓅𝓁 wv ev ρ (.coupon l s t) offW offV ms)
    (yi yf : List (Fin d))
    (hy : (y.drop offV).take (nVars (recipeC NT ws ra cutsAt (.coupon l s t))) = yi ++ yf)
    (hri : ∀ ri, inReadOf NT ws l (ra s) (ra t) = some ri → yi.length = nVars ri ∧
      ReadsAtL ws sm ri yi (sideLetters X ws (srcPorts ra (.coupon l s t)))
        (sideDenL 𝓡 P outP 𝓅𝓁 segs ρ (srcPorts ra (.coupon l s t)) ms ev))
    (hi0 : inReadOf NT ws l (ra s) (ra t) = none → yi = [])
    (hfr : ∀ r, freshReadOf NT ws l (ra s) (ra t) = some r → yf.length = nVars r ∧
      ReadsAtL ws sm r yf (sideLetters X ws (tgtPorts ra (.coupon l s t)))
        (sideDenL 𝓡 P outP 𝓅𝓁 segs ρ (tgtPorts ra (.coupon l s t))
          (memOut NT ws ra cutsAt segs cw cv (.coupon l s t) offW offV ms) ev))
    (hf0 : freshReadOf NT ws l (ra s) (ra t) = none → yf = []) :
    RecipeFlowsFL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF sm free NT ra cutsAt segs
      cw cv 𝓡 P 𝓅𝓁 ev y O ρ (.coupon l s t) offW offV offT ms := by
  have hval := oracle_table_rdTD outP ws NT ra cutsAt segs cw cv tabV rail 𝓡 wv ev O hL hO
  have hturns : oracleTurns hr (SelAlg.explicit RT) O
      (CExpr.table (S := R₀.signature) l (ra s, false) (ra t, false)) (offW + inWords NT ws l (ra s) (ra t)) =
      selTurns hr (tableValL (mr := 𝓡) (ws := ws) (NT := NT) (ra := ra) (cw := cw) (tabV := tabV) (wv := wv)
        (ev := ev) ρ l s t offW ms) := by
    show selTurns hr (O _) = _
    rw [hval]
  refine recipeFlowsFL_of_recipeFlowsL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF sm
    free NT ra cutsAt segs cw cv 𝓡 P 𝓅𝓁 ev y O ρ (.coupon l s t) (fun _ _ h => by cases h) (fun _ _ h => by cases h)
    offW offV offT ms ?_
  refine recipeFlowsL_tableCoupon T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF sm NT ra
    cutsAt segs cw cv 𝓡 P 𝓅𝓁 ev y O hact1 l s t offW offV ms hL yi yf hy
    (oracle_tableReaders_rdTD outP ws NT ra cutsAt segs cw cv tabV rail 𝓡 wv ev O hw0 hL hO) ?_ hri hi0 hfr hf0 ?_
  · rw [hturns, length_selTurns, hfit l s t rfl hL]
    rfl
  · rw [hturns]
    exact hflow l s t rfl hL

end TD

end SymPlGH.Record.Direct
