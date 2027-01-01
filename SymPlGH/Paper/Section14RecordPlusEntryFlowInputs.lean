module

public import SymPlGH.Paper.Section14RecordPlusEntryFlowLetterHyps
public import SymPlGH.Evaluation.Odd.Record.LiftedFlowInputs
public import SymPlGH.Evaluation.Odd.Record.ProbePairKernel
public import SymPlGH.Paper.Section14RecordPlusEntryDecoTurns

/-!
# The inputs of the transports from the positions at the letters (Section 14.10, Lemma 14.46;
Lemma 14.37)

At a reading compatible at a right lift (`FlowHypsL`) of an expression typed by letters whose tables have their values,
the input carried into every transport node is the selected word `inp` at its word offset (`FlowInputsL`) as soon as
`inp` has, at every transport node, the letters of the source of the node, and its positions are the positions at the
letters of the source in a list of positions at letters carrying one position at every letter
(`flowInputsL_of_letterVals`): the actual input carries its source letters and its positions at the source letters
among the positions at the letters of the expression (`mem_leafVals_src`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms} {inProgram outP : CExpr R₀.signature → H}
  {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount}
  {carries : Fin R₀.signature.coupons → Bool}
  {tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop}
  {tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount}
  {tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc}
  {tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc)}
  {occVal : ℕ → Fin d}

/-- The positions of the actual input of a table at its source letters lie among the positions at its letters. -/
theorem mem_leafVals_table_src (ρ : H) (l : ℕ) (s t' : ℕ × Bool) (vb tb o : ℕ) (y t : List (Fin d))
    (σ : TSel R₀.readerCount) (k : ℕ) (hk : k < (portWordAt ws s).length) :
    ((o, k), σ.pos k) ∈ letterVals T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ (.table l s t') vb tb
      o y t σ := by
  have hk' : k < (runSrc ws (CExpr.table (S := R₀.signature) l s t') o).length := by
    simp [runSrc, lettersAt, hk]
  have hm := mem_leafVals_src (T := T) (hreaders := hreaders) (code := code) (act := act) (inProgram := inProgram) (outP := outP)
    (X := X) (letterCup := letterCup) (couponOutL := couponOutL) (tabF := tabF) ρ (.table l s t') vb tb o y t σ k hk'
  have e : ((runSrc ws (CExpr.table (S := R₀.signature) l s t') o).getD k letDflt).1 = (o, k) := by
    simp [runSrc, lettersAt, List.getD_eq_getElem?_getD, hk]
  rw [e] at hm
  exact hm

/-- **The inputs of the transports from the positions at the letters** (Lemma 14.46): at a
reading compatible at a right lift of an expression typed by letters whose tables have their values, whose word nodes
lie in `W` and whose positions at the letters lie in a list `U` carrying one position at every letter, the input carried
into every transport node is `inp` at its word offset, when `inp` has at every transport node of `W` the letters of its
source and the positions of `U` at them. -/
theorem flowInputsL_of_letterVals (couponLettersL : ∀ (ρ : H) k (g : RT.Perms) (tu : TSel R₀.readerCount),
      tu.letters = R₀.signature.input k → (couponOutL ρ k g tu).letters = R₀.signature.output k)
    (trLabel : ℕ) (inp : ℕ → TSel R₀.readerCount) (y t : List (Fin d)) (U : List ((ℕ × ℕ) × ℕ))
    (W : List (ℕ × ℕ × CExpr R₀.signature))
    (hU : ∀ (x : ℕ × ℕ) (v v' : ℕ), (x, v) ∈ U → (x, v') ∈ U → v = v')
    (hI : ∀ u o l s t', (u, o, CExpr.table l s t') ∈ W → l = trLabel →
      TSel.letters (inp u) = (portWordAt ws s).map X.letterOf ∧
        ∀ k < (portWordAt ws s).length, ((o, k), (inp u).pos k) ∈ U) :
    ∀ (c : CExpr R₀.signature) (ρ : H) (vb tb u o : ℕ) (σ : TSel R₀.readerCount), LetTyped X ws c →
      TablesValL X ws letterCup tabC tabF tabOrig tabSteps c →
      T.FlowHypsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal ρ c vb tb y t σ →
      (∀ e ∈ wordNodesFrom c u o, e ∈ W) →
      (∀ p ∈ letterVals T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c vb tb o y t σ, p ∈ U) →
      T.FlowInputsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabF trLabel inp ρ c
        ((y.drop vb).take (nVars c)) ((t.drop tb).take (nTurns X ws letterCup c)) u σ
  | .occ _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | .read _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | .select _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | .identity _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | .cup _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | .cap _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | .table l s t', ρ, vb, tb, u, o, σ, _, _, h, hW, hV => by
      intro hl
      obtain ⟨hlet, hpos⟩ := hI u o l s t' (hW _ (by simp [wordNodesFrom])) hl
      have hσ : TSel.letters σ = (portWordAt ws s).map X.letterOf := h.1
      refine TSel.eq_of_letters_pos (hσ.trans hlet.symm) fun k hk => ?_
      have hk' : k < (portWordAt ws s).length := by
        have := congrArg List.length hσ
        simp only [TSel.letters, List.length_map] at this
        omega
      exact hU _ _ _ (hV _ (mem_leafVals_table_src ρ l s t' vb tb o y t σ k hk')) (hpos k hk')
  | .comp f g, ρ, vb, tb, u, o, σ, htyp, hV, h, hW, hU' => by
      obtain ⟨htf, htg, hfg⟩ := htyp
      have hnv := nVars_comp f g
      have hnt := nTurns_comp X ws letterCup f g
      by_cases hor : occReadNode carries f g = true
      · show (if occReadNode carries f g then True else _)
        rw [if_pos hor]
        trivial
      · have hor' : occReadNode carries f g = false := by simpa using hor
        show (if occReadNode carries f g then True else _)
        rw [if_neg (by rw [hor']; exact Bool.false_ne_true)]
        rw [loc_take y vb f g _ hnv, loc_drop y vb f g _ hnv, hnt, take_loc, drop_loc]
        by_cases hleg : occReadLeg carries f g = true
        · obtain ⟨k, ls, w, rfl, rfl, -⟩ := eq_of_occReadLeg hleg
          exact ⟨trivial, trivial, trivial⟩
        · have hleg' : occReadLeg carries f g = false := by simpa using hleg
          have hor2 : (occReadNode carries f g || occReadLeg carries f g) = false := by rw [hor', hleg']; rfl
          obtain ⟨hf, hg⟩ := flowHypsL_comp_split ρ f g hor2 vb tb y t σ h
          have V := flowValL_of_hyps couponLettersL y t f ρ vb tb σ htf hV.1 hf
          have hlet := V.1.trans hfg
          refine ⟨flowInputsL_of_letterVals couponLettersL trLabel inp y t U W hU hI f ρ vb tb u o σ htf hV.1 hf
              (fun e he => hW e (List.mem_append_left _ he))
              (fun p hp => hU' p (List.mem_append_left _ hp)), ?_⟩
          exact flowInputsL_of_letterVals couponLettersL trLabel inp y t U W hU hI g ρ _ _ _ _ _ htg hV.2 (hg hlet)
            (fun e he => hW e (List.mem_append_right _ he)) (fun p hp => hU' p (List.mem_append_right _ hp))
  | .tensor f g, ρ, vb, tb, u, o, σ, htyp, hV, h, hW, hU' => by
      have hnv := nVars_tensor f g
      have hnt := nTurns_tensor X ws letterCup f g
      obtain ⟨hf, hg⟩ := flowHypsL_tensor_split ρ f g vb tb y t σ h
      show T.FlowInputsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabF trLabel inp _ f _ _ u _ ∧
        T.FlowInputsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabF trLabel inp ρ g _ _ _ _
      rw [loc_take y vb f g _ hnv, loc_drop y vb f g _ hnv, hnt, take_loc, drop_loc]
      exact ⟨flowInputsL_of_letterVals couponLettersL trLabel inp y t U W hU hI f _ vb tb u o _ htyp.1 hV.1 hf
          (fun e he => hW e (List.mem_append_left _ he)) (fun p hp => hU' p (List.mem_append_left _ hp)),
        flowInputsL_of_letterVals couponLettersL trLabel inp y t U W hU hI g ρ _ _ _ _ _ htyp.2 hV.2 hg
          (fun e he => hW e (List.mem_append_right _ he)) (fun p hp => hU' p (List.mem_append_right _ hp))⟩

variable {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)}

/-- **The inputs of the transports at the root** (Lemma 14.46): at a reading of a whole expression
compatible at a right lift, typed by letters, whose tables have their values and pass their letters and whose caps read
their slots, the input carried into every transport node is `inp` at its word offset, when `inp` has at every transport
node the letters of its source and the positions at the letters of the expression at them. -/
theorem flowInputsL_root (couponLettersL : ∀ (ρ : H) k (g : RT.Perms) (tu : TSel R₀.readerCount),
      tu.letters = R₀.signature.input k → (couponOutL ρ k g tu).letters = R₀.signature.output k)
    (trLabel : ℕ) (inp : ℕ → TSel R₀.readerCount) (c : CExpr R₀.signature) (htyp : LetTyped X ws c)
    (hV : TablesValL X ws letterCup tabC tabF tabOrig tabSteps c)
    (hP : TablesPassL X ws letterCup tabC tabF passes tabTurns c) (hC : CapsReadC X ws letterCup c) (ρ : H)
    (y t : List (Fin d)) (hyl : y.length = nVars c) (htl : t.length = nTurns X ws letterCup c)
    (hH : T.FlowHypsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal ρ c 0 0 y t [])
    (hI : ∀ u o l s t', (u, o, CExpr.table l s t') ∈ wordNodesFrom c 0 0 → l = trLabel →
      TSel.letters (inp u) = (portWordAt ws s).map X.letterOf ∧
        ∀ k < (portWordAt ws s).length, ((o, k), (inp u).pos k) ∈
          letterVals T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c 0 0 0 y t []) :
    T.FlowInputsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabF trLabel inp ρ c y t 0 [] := by
  have hL := lettersOK_of_hyps (passes := passes) (tabTurns := tabTurns) couponLettersL y t c ρ 0 0 0 [] htyp hV hP hC hH
  have hyl' : (y.drop 0).take (nVars c) = y := by rw [List.drop_zero, ← hyl, List.take_length]
  have htl' : (t.drop 0).take (nTurns X ws letterCup c) = t := by rw [List.drop_zero, ← htl, List.take_length]
  have := flowInputsL_of_letterVals couponLettersL trLabel inp y t _ _
    (letterVal_unique ρ c 0 0 0 y t [] hL) hI c ρ 0 0 0 0 [] htyp hV hH (fun e he => he) (fun p hp => hp)
  rwa [hyl', htl'] at this

end SymPlGH.Paper.Section14Record
