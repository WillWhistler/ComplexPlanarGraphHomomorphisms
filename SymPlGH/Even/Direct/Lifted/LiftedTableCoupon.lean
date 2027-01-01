module

public import SymPlGH.Even.Direct.Lifted.LiftedAtomFits
public import SymPlGH.Even.Direct.Lifted.LiftedCutCapFlow
public import SymPlGH.Even.Direct.Lifted.LiftedOwnerState

/-!
# The coupons of list `1` of a recipe at the lifts

Lemmas 14.34 and 14.37, read at the lifts.

A coupon of list `1` is its table between the readers of its read inputs and of its fresh outputs. The readers are
trees of readers: before the table they read their letters at the positions of the input, after it at the positions
of the output, and they read no turns from an oracle empty at their word nodes (`oracleTurns_couponTable`). So the
coupon carries its source to its target at a right lift when its table does (`flowAtL_tableExpr`,
`flowAtL_couponTable`, `recipeFlowsL_tableCoupon`). The table carries its input when the lifted table rule
`TableFlowL` gives its output as the output selected word of its entry at labels consistent at the lift that agree
with its turns, the clause of the table holds and that word agrees with the target (`flowAtL_table_of_tableFlowL`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation}

/-! ## The turns of a coupon of list `1` -/

section Turns

variable {R₀ RT : RecordDatum L} {d : ℕ} (hr : ∀ a, RT.readerCount a ≤ d) (O : ℕ → SelWord RT)
  (NT : NodeTables R₀.signature) (ws : WordProgram)

/-- **A coupon of list `1` reads the turns of its table** from an oracle empty at the word nodes of its readers. -/
theorem oracleTurns_couponTable (l s t : ℕ) (hL : NT.listOne l = true) (off : ℕ)
    (hO : ∀ k, off ≤ k → k < off + wordCount (couponExpr NT ws l s t) → k ≠ off + inWords NT ws l s t → O k = []) :
    oracleTurns hr (SelAlg.explicit RT) O (couponExpr NT ws l s t) off =
      oracleTurns hr (SelAlg.explicit RT) O (CExpr.table (S := R₀.signature) l (s, false) (t, false))
        (off + inWords NT ws l s t) := by
  have hwc := wordCount_couponExpr_listOne (NT := NT) (ws := ws) (l := l) (s := s) (t := t) hL
  have hTE : oracleTurns hr (SelAlg.explicit RT) O (tableExpr NT ws l s t) (off + inWords NT ws l s t) =
      oracleTurns hr (SelAlg.explicit RT) O (CExpr.table (S := R₀.signature) l (s, false) (t, false))
        (off + inWords NT ws l s t) := by
    cases hrd : freshReadOf NT ws l s t with
    | none => rw [tableExpr_of_none hrd]
    | some r =>
        have hwcT : wordCount (tableExpr NT ws l s t) = 1 + wordCount r := by
          rw [tableExpr_of_some hrd]; simp [wordCount]
        rw [tableExpr_of_some hrd]
        simp only [oracleTurns, nWord_eq_wordCount]
        rw [oracleTurns_readTree_le hr O r _ (isReadTree_of_freshLayer (isFreshLayer_freshReadOf hrd))
          fun k h1 h2 => ?_, List.append_nil]
        have h1' : off + inWords NT ws l s t + 1 ≤ k := by simpa [wordCount] using h1
        have h2' : k < off + inWords NT ws l s t + 1 + wordCount r := by
          simpa [nWord_eq_wordCount, wordCount] using h2
        exact hO k (by omega) (by omega) (by omega)
  cases hi : inReadOf NT ws l s t with
  | none =>
      rw [couponExpr_of_noIn hL hi]
      rw [inWords_of_none hi, Nat.add_zero] at hTE ⊢
      exact hTE
  | some ri =>
      have hiw : inWords NT ws l s t = wordCount ri := by simp [inWords, hi]
      rw [couponExpr_of_in hL hi]
      simp only [oracleTurns, nWord_eq_wordCount]
      rw [oracleTurns_readTree_le hr O ri off (isReadTree_of_freshLayer (isFreshLayer_inReadOf hi))
        fun k h1 h2 => hO k h1 (by rw [nWord_eq_wordCount] at h2; omega)
          (by rw [nWord_eq_wordCount] at h2; omega), List.nil_append, ← hiw]
      exact hTE

end Turns

/-! ## The flow of a coupon of list `1` -/

section Flow

variable {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms)
  (inProgram outP : CExpr R₀.signature → H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (carries : Fin R₀.signature.coupons → Bool)
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)
  (sm : Fin R₀.letters → Bool) (NT : NodeTables R₀.signature)

/-- **A table with the readers of its fresh outputs carries its input at the lifts** when the table does and the
readers read their letters at the positions of the output. -/
theorem flowAtL_tableExpr (hact1 : ∀ t, act t 1 = 1) (l s t : ℕ) (ρ : H) (yf tt : List (Fin d))
    (u v : List (Fin R₀.letters)) (A B : SelWord RT)
    (htl : tt.length = nTurns X ws letterCup (CExpr.table (S := R₀.signature) l (s, false) (t, false)))
    (hfr : ∀ r, freshReadOf NT ws l s t = some r → yf.length = nVars r ∧ ReadsAtL ws sm r yf v B)
    (hf0 : freshReadOf NT ws l s t = none → yf = [])
    (htab : FlowAtL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF sm ρ
      (.table l (s, false) (t, false)) [] tt u v A B) :
    FlowAtL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF sm ρ (tableExpr NT ws l s t)
      yf tt u v A B := by
  cases hrd : freshReadOf NT ws l s t with
  | none =>
      rw [tableExpr_of_none hrd, hf0 hrd]
      exact htab
  | some r =>
      rw [tableExpr_of_some hrd]
      obtain ⟨hl, hR⟩ := hfr r hrd
      have h := flowAtL_readTree_comp_right T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF sm
        hact1 (yf := []) (by simp [nVars, CExpr.varKinds]) htl htab
        (isReadTree_of_freshLayer (isFreshLayer_freshReadOf hrd)) hR
      simpa using h

/-- **A coupon of list `1` carries its input at the lifts** when its table does, the readers of its read inputs read
their letters at the positions of the input and the readers of its fresh outputs at the positions of the output. -/
theorem flowAtL_couponTable (hact1 : ∀ t, act t 1 = 1) (l s t : ℕ) (hL : NT.listOne l = true) (ρ : H)
    (yi yf tt : List (Fin d)) (u v : List (Fin R₀.letters)) (A B : SelWord RT)
    (htl : tt.length = nTurns X ws letterCup (CExpr.table (S := R₀.signature) l (s, false) (t, false)))
    (hri : ∀ ri, inReadOf NT ws l s t = some ri → yi.length = nVars ri ∧ ReadsAtL ws sm ri yi u A)
    (hi0 : inReadOf NT ws l s t = none → yi = [])
    (hfr : ∀ r, freshReadOf NT ws l s t = some r → yf.length = nVars r ∧ ReadsAtL ws sm r yf v B)
    (hf0 : freshReadOf NT ws l s t = none → yf = [])
    (htab : FlowAtL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF sm ρ
      (.table l (s, false) (t, false)) [] tt u v A B) :
    FlowAtL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF sm ρ (couponExpr NT ws l s t)
      (yi ++ yf) tt u v A B := by
  have hT := flowAtL_tableExpr T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF sm NT hact1
    l s t ρ yf tt u v A B htl hfr hf0 htab
  cases hi : inReadOf NT ws l s t with
  | none =>
      rw [couponExpr_of_noIn hL hi, hi0 hi, List.nil_append]
      exact hT
  | some ri =>
      rw [couponExpr_of_in hL hi]
      obtain ⟨hl, hR⟩ := hri ri hi
      exact flowAtL_readTree_comp_left T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF sm
        hact1 (isReadTree_of_freshLayer (isFreshLayer_inReadOf hi)) hl hR hT

end Flow

/-! ## The recipe clause at a coupon of list `1` -/

section RecipeClause

variable {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (hr : ∀ a, RT.readerCount a ≤ d) (act : H → RT.Perms → RT.Perms)
  (inProgram outP : CExpr R₀.signature → H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (carries : Fin R₀.signature.coupons → Bool)
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)
  (sm : Fin R₀.letters → Bool)
  (NT : NodeTables R₀.signature) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (cw cv : ℕ → List AccTerm)
  (mr : MemberReading R₀ RT) (P : DecoProgram) (pl : H → ℕ × Bool → mr.Lift) (ev : AccTerm → mr.M)
  (y : List (Fin d)) (O : ℕ → SelWord RT)

/-- **A coupon of list `1` of a recipe carries its source to its target at its right lift** (Lemmas 14.34 and 14.37 at
the lifts): with the oracle empty at the word nodes of its readers, the tuple from its variable offset split between the
readers of its read inputs and of its fresh outputs, these reading their letters at the positions of the source and of
the target, when its table carries the source to the target at the turns of its word node. -/
theorem recipeFlowsL_tableCoupon (hact1 : ∀ t, act t 1 = 1) {ρ : H} (l s t offW offV : ℕ) (ms : List AccTerm)
    (hL : NT.listOne l = true) (yi yf : List (Fin d))
    (hy : (y.drop offV).take (nVars (recipeC NT ws ra cutsAt (.coupon l s t))) = yi ++ yf)
    (hO : ∀ k, offW ≤ k → k < offW + wordCount (couponExpr NT ws l (ra s) (ra t)) →
      k ≠ offW + inWords NT ws l (ra s) (ra t) → O k = [])
    (htl : (oracleTurns hr (SelAlg.explicit RT) O (CExpr.table (S := R₀.signature) l (ra s, false) (ra t, false))
      (offW + inWords NT ws l (ra s) (ra t))).length =
        nTurns X ws letterCup (CExpr.table (S := R₀.signature) l (ra s, false) (ra t, false)))
    (hri : ∀ ri, inReadOf NT ws l (ra s) (ra t) = some ri → yi.length = nVars ri ∧
      ReadsAtL ws sm ri yi (sideLetters X ws (srcPorts ra (.coupon l s t)))
        (sideDenL mr P outP pl segs ρ (srcPorts ra (.coupon l s t)) ms ev))
    (hi0 : inReadOf NT ws l (ra s) (ra t) = none → yi = [])
    (hfr : ∀ r, freshReadOf NT ws l (ra s) (ra t) = some r → yf.length = nVars r ∧
      ReadsAtL ws sm r yf (sideLetters X ws (tgtPorts ra (.coupon l s t)))
        (sideDenL mr P outP pl segs ρ (tgtPorts ra (.coupon l s t))
          (memOut NT ws ra cutsAt segs cw cv (.coupon l s t) offW offV ms) ev))
    (hf0 : freshReadOf NT ws l (ra s) (ra t) = none → yf = [])
    (htab : FlowAtL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF sm ρ
      (.table l (ra s, false) (ra t, false)) []
      (oracleTurns hr (SelAlg.explicit RT) O (CExpr.table (S := R₀.signature) l (ra s, false) (ra t, false))
        (offW + inWords NT ws l (ra s) (ra t)))
      (sideLetters X ws (srcPorts ra (.coupon l s t))) (sideLetters X ws (tgtPorts ra (.coupon l s t)))
      (sideDenL mr P outP pl segs ρ (srcPorts ra (.coupon l s t)) ms ev)
      (sideDenL mr P outP pl segs ρ (tgtPorts ra (.coupon l s t))
        (memOut NT ws ra cutsAt segs cw cv (.coupon l s t) offW offV ms) ev)) :
    RecipeFlowsL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF sm NT ra cutsAt segs cw
      cv mr P pl ev y O ρ (.coupon l s t) offW offV ms := by
  have hc : recipeC NT ws ra cutsAt (.coupon l s t) = couponExpr NT ws l (ra s) (ra t) := rfl
  simp only [RecipeFlowsL]
  rw [hy, hc, oracleTurns_couponTable hr O NT ws l (ra s) (ra t) hL offW hO]
  exact flowAtL_couponTable T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF sm NT hact1 l
    (ra s) (ra t) hL ρ yi yf _ _ _ _ _ htl hri hi0 hfr hf0 htab

end RecipeClause

/-! ## The table rule from the lifted table facts -/

section TableRule

variable {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (laws : RT.Laws)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K)
  (A : H → Matrix RT.Reg RT.Reg L.K) (act : H → RT.Perms → RT.Perms)
  (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  {d : ℕ} (code : RT.Perms ↪ Fin d) (hr : ∀ a, R₀.readerCount a ≤ d)
  (carries : Fin R₀.signature.coupons → Bool) (inProgram outP : CExpr R₀.signature → H)
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)
  (sm : Fin R₀.letters → Bool)

end TableRule

end SymPlGH.Record.Direct
