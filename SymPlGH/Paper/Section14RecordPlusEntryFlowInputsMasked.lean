module

public import SymPlGH.Paper.Section14RecordPlusEntryFlowInputs
public import SymPlGH.Evaluation.Odd.Record.LiftedStrandLinks

/-!
# The inputs of the transports at the root, with caps not reading their slots (Section 14.10,
Lemma 14.46; Lemma 14.37)

As `flowInputsL_root`, without asking the caps to read their slots. The input of a transport is read at the letters
of its own leaf, so only the letters of the table leaves need one position each: at a compatible reading of an
expression typed by letters whose tables have their values and pass their letters, the table leaves have their facts
(`tabFacts_of_hyps`), so every letter of a table leaf carries one position (`letterVal_unique_tab`), and the input
carried into every transport node is the given input (`flowInputsL_root_tab`, `flowInputsL_root_of_compatT`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-- **The leaves of the tables** of a compressed expression whose first leaf is `o`. -/
def tabOffs {n : ℕ} {S : CouponSignature n} : CExpr S → ℕ → List ℕ
  | .comp f g, o => tabOffs f o ++ tabOffs g (o + leafCount f)
  | .tensor f g, o => tabOffs f o ++ tabOffs g (o + leafCount f)
  | .table _ _ _, o => [o]
  | _, _ => []

theorem tabOffs_range {n : ℕ} {S : CouponSignature n} : ∀ (c : CExpr S) (o x : ℕ), x ∈ tabOffs c o →
    o ≤ x ∧ x < o + leafCount c
  | .comp f g, o, x, h => by
      simp only [tabOffs, List.mem_append] at h
      simp only [leafCount]
      rcases h with h | h
      · have := tabOffs_range f o x h; omega
      · have := tabOffs_range g _ x h; omega
  | .tensor f g, o, x, h => by
      simp only [tabOffs, List.mem_append] at h
      simp only [leafCount]
      rcases h with h | h
      · have := tabOffs_range f o x h; omega
      · have := tabOffs_range g _ x h; omega
  | .table _ _ _, o, x, h => by
      simp only [tabOffs, List.mem_singleton] at h
      subst h
      simp [leafCount]
  | .occ _, _, _, h | .read _, _, _, h | .select _, _, _, h | .identity _, _, _, h | .cup _, _, _, h
  | .cap _, _, _, h => by simp [tabOffs] at h

/-- **The leaf of a table node is a table leaf.** -/
theorem mem_tabOffs_of_wordNodesFrom {n : ℕ} {S : CouponSignature n} :
    ∀ (c : CExpr S) (off o u o' : ℕ) (l : ℕ) (s t : ℕ × Bool),
      (u, o', CExpr.table l s t) ∈ wordNodesFrom c off o → o' ∈ tabOffs c o
  | .comp f g, off, o, u, o', l, s, t, h => by
      simp only [wordNodesFrom, List.mem_append] at h
      simp only [tabOffs, List.mem_append]
      rcases h with h | h
      · exact Or.inl (mem_tabOffs_of_wordNodesFrom f _ _ u o' l s t h)
      · exact Or.inr (mem_tabOffs_of_wordNodesFrom g _ _ u o' l s t h)
  | .tensor f g, off, o, u, o', l, s, t, h => by
      simp only [wordNodesFrom, List.mem_append] at h
      simp only [tabOffs, List.mem_append]
      rcases h with h | h
      · exact Or.inl (mem_tabOffs_of_wordNodesFrom f _ _ u o' l s t h)
      · exact Or.inr (mem_tabOffs_of_wordNodesFrom g _ _ u o' l s t h)
  | .table _ _ _, off, o, u, o', l, s, t, h => by
      simp only [wordNodesFrom, List.mem_singleton, Prod.mk.injEq] at h
      simp [tabOffs, h.2.1]
  | .identity _, _, _, _, _, _, _, _, h | .cup _, _, _, _, _, _, _, _, h | .cap _, _, _, _, _, _, _, _, h => by
      simp [wordNodesFrom] at h
  | .occ _, _, _, _, _, _, _, _, h | .read _, _, _, _, _, _, _, _, h | .select _, _, _, _, _, _, _, _, h => by
      simp [wordNodesFrom] at h

section Facts

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms) (inProgram outP : CExpr R₀.signature → H)
  (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)
  (passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop) (tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ))

/-- **The facts of the table leaves of an expression at a reading**: every table passes the letters it continues and
carries its turn slots at its read letters (`LeafFacts` at the tables). -/
def TabFacts : H → CExpr R₀.signature → ℕ → ℕ → List (Fin d) → List (Fin d) → TSel R₀.readerCount → Prop
  | ρ, .comp f g, vb, tb, y, t, σ =>
      TabFacts ρ f vb tb y t σ ∧
      TabFacts ρ g (vb + nVars f) (tb + nTurns X ws letterCup f) y t
        (flowAt T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ f vb tb y t σ)
  | ρ, .tensor f g, vb, tb, y, t, σ =>
      TabFacts (permLift (outP g) ρ) f vb tb y t
          (T.moveSel R₀.readerCount hreaders (topCL code act inProgram outP g ((y.drop (vb + nVars f)).take (nVars g)) ρ)
            (permLift (inProgram f) (permLift (outP g) ρ)) (σ.take (inLen ws f))) ∧
      TabFacts ρ g (vb + nVars f) (tb + nTurns X ws letterCup f) y t (σ.drop (inLen ws f))
  | ρ, .table l s t', vb, tb, y, t, σ =>
      LeafFacts T hreaders code act inProgram outP X ws letterCup couponOutL tabF passes tabTurns ρ (.table l s t') vb tb y t σ
  | _, _, _, _, _, _, _ => True

end Facts

section Unique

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
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)}
  {occVal : ℕ → Fin d}

/-- **At a reading compatible at a right lift the table leaves have their facts**, whatever the caps read. -/
theorem tabFacts_of_hyps (couponLettersL : ∀ (ρ : H) k (g : RT.Perms) (tu : TSel R₀.readerCount),
      tu.letters = R₀.signature.input k → (couponOutL ρ k g tu).letters = R₀.signature.output k)
    (y t : List (Fin d)) :
    ∀ (c : CExpr R₀.signature) (ρ : H) (vb tb : ℕ) (σ : TSel R₀.readerCount), LetTyped X ws c →
      TablesValL X ws letterCup tabC tabF tabOrig tabSteps c →
      TablesPassL X ws letterCup tabC tabF passes tabTurns c →
      T.FlowHypsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal ρ c vb tb y t σ →
      TabFacts T hreaders code act inProgram outP X ws letterCup couponOutL tabF passes tabTurns ρ c vb tb y t σ
  | .occ _, _, _, _, _, _, _, _, _ => trivial
  | .read _, _, _, _, _, _, _, _, _ => trivial
  | .select _, _, _, _, _, _, _, _, _ => trivial
  | .identity _, _, _, _, _, _, _, _, _ => trivial
  | .cup _, _, _, _, _, _, _, _, _ => trivial
  | .cap _, _, _, _, _, _, _, _, _ => trivial
  | .table l s t₀, ρ, vb, tb, σ, _, _, hP, h => leafFacts_table ρ l s t₀ hP vb tb y t σ h
  | .comp f g, ρ, vb, tb, σ, htyp, hV, hP, h => by
      obtain ⟨htf, htg, hfg⟩ := htyp
      by_cases hor : occReadNode carries f g = true
      · obtain ⟨k, ls, rfl, rfl, -⟩ := eq_of_occReadNode hor
        exact ⟨trivial, trivial⟩
      · have hor' : occReadNode carries f g = false := by simpa using hor
        by_cases hleg : occReadLeg carries f g = true
        · obtain ⟨k, ls, w, rfl, rfl, -⟩ := eq_of_occReadLeg hleg
          exact ⟨trivial, trivial, trivial⟩
        · have hleg' : occReadLeg carries f g = false := by simpa using hleg
          have hor2 : (occReadNode carries f g || occReadLeg carries f g) = false := by rw [hor', hleg']; rfl
          obtain ⟨hf, hg⟩ := flowHypsL_comp_split ρ f g hor2 vb tb y t σ h
          have V := flowValL_of_hyps couponLettersL y t f ρ vb tb σ htf hV.1 hf
          have hlet := V.1.trans hfg
          exact ⟨tabFacts_of_hyps couponLettersL y t f ρ vb tb σ htf hV.1 hP.1 hf,
            tabFacts_of_hyps couponLettersL y t g ρ _ _ _ htg hV.2 hP.2 (hg hlet)⟩
  | .tensor f g, ρ, vb, tb, σ, htyp, hV, hP, h => by
      obtain ⟨hf, hg⟩ := flowHypsL_tensor_split ρ f g vb tb y t σ h
      exact ⟨tabFacts_of_hyps couponLettersL y t f _ vb tb _ htyp.1 hV.1 hP.1 hf,
        tabFacts_of_hyps couponLettersL y t g ρ _ _ _ htyp.2 hV.2 hP.2 hg⟩

/-- **Every letter of a table leaf carries one position** at a reading whose table leaves have their facts. -/
theorem letterVal_unique_tab : ∀ (ρ : H) (c : CExpr R₀.signature) (vb tb o : ℕ) (y t : List (Fin d))
    (σ : TSel R₀.readerCount),
    TabFacts T hreaders code act inProgram outP X ws letterCup couponOutL tabF passes tabTurns ρ c vb tb y t σ →
    ∀ (x : ℕ × ℕ) (v v' : ℕ), x.1 ∈ tabOffs c o →
    (x, v) ∈ letterVals T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c vb tb o y t σ →
    (x, v') ∈ letterVals T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c vb tb o y t σ → v = v'
  | ρ, .comp f g, vb, tb, o, y, t, σ, h, x, v, v', hx, h1, h2 => by
      simp only [letterVals, List.mem_append] at h1 h2
      simp only [tabOffs, List.mem_append] at hx
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · have r := letterVals_range ρ f vb tb o y t σ x v h1
        refine letterVal_unique_tab ρ f vb tb o y t σ h.1 x v v' (hx.resolve_right fun hg => ?_) h1 h2
        have := tabOffs_range g _ _ hg
        omega
      · have := letterVals_range ρ f vb tb o y t σ x v h1
        have := letterVals_range ρ g _ _ _ y t _ x v' h2
        omega
      · have := letterVals_range ρ f vb tb o y t σ x v' h2
        have := letterVals_range ρ g _ _ _ y t _ x v h1
        omega
      · have r := letterVals_range ρ g _ _ _ y t _ x v h1
        refine letterVal_unique_tab ρ g _ _ _ y t _ h.2 x v v' (hx.resolve_left fun hf => ?_) h1 h2
        have := tabOffs_range f _ _ hf
        omega
  | ρ, .tensor f g, vb, tb, o, y, t, σ, h, x, v, v', hx, h1, h2 => by
      simp only [letterVals, List.mem_append] at h1 h2
      simp only [tabOffs, List.mem_append] at hx
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · have r := letterVals_range _ f vb tb o y t _ x v h1
        refine letterVal_unique_tab _ f vb tb o y t _ h.1 x v v' (hx.resolve_right fun hg => ?_) h1 h2
        have := tabOffs_range g _ _ hg
        omega
      · have := letterVals_range _ f vb tb o y t _ x v h1
        have := letterVals_range ρ g _ _ _ y t _ x v' h2
        omega
      · have := letterVals_range _ f vb tb o y t _ x v' h2
        have := letterVals_range ρ g _ _ _ y t _ x v h1
        omega
      · have r := letterVals_range ρ g _ _ _ y t _ x v h1
        refine letterVal_unique_tab ρ g _ _ _ y t _ h.2 x v v' (hx.resolve_left fun hf => ?_) h1 h2
        have := tabOffs_range f _ _ hf
        omega
  | ρ, .table l s t', vb, tb, o, y, t, σ, h, x, v, v', _, h1, h2 =>
      leafVals_unique ρ (.table l s t') (by simp) (by simp) vb tb o y t σ h h1 h2
  | _, .occ _, _, _, _, _, _, _, _, _, _, _, hx, _, _ | _, .read _, _, _, _, _, _, _, _, _, _, _, hx, _, _
  | _, .select _, _, _, _, _, _, _, _, _, _, _, hx, _, _ | _, .identity _, _, _, _, _, _, _, _, _, _, _, hx, _, _
  | _, .cup _, _, _, _, _, _, _, _, _, _, _, hx, _, _ | _, .cap _, _, _, _, _, _, _, _, _, _, _, hx, _, _ => by
      simp [tabOffs] at hx

/-- **The inputs of the transports from the positions at the letters, one at every transport letter**: as
`flowInputsL_of_letterVals`, asking one position in `U` only at the source letters of the transport nodes of `W`. -/
theorem flowInputsL_of_letterVals_tab (couponLettersL : ∀ (ρ : H) k (g : RT.Perms) (tu : TSel R₀.readerCount),
      tu.letters = R₀.signature.input k → (couponOutL ρ k g tu).letters = R₀.signature.output k)
    (trLabel : ℕ) (inp : ℕ → TSel R₀.readerCount) (y t : List (Fin d)) (U : List ((ℕ × ℕ) × ℕ))
    (W : List (ℕ × ℕ × CExpr R₀.signature))
    (hU : ∀ u o l s t', (u, o, CExpr.table l s t') ∈ W → l = trLabel → ∀ (k v v' : ℕ), ((o, k), v) ∈ U →
      ((o, k), v') ∈ U → v = v')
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
      have hmem : (u, o, CExpr.table l s t') ∈ W := hW _ (by simp [wordNodesFrom])
      obtain ⟨hlet, hpos⟩ := hI u o l s t' hmem hl
      have hσ : TSel.letters σ = (portWordAt ws s).map X.letterOf := h.1
      refine TSel.eq_of_letters_pos (hσ.trans hlet.symm) fun k hk => ?_
      have hk' : k < (portWordAt ws s).length := by
        have := congrArg List.length hσ
        simp only [TSel.letters, List.length_map] at this
        omega
      exact hU u o l s t' hmem hl k _ _ (hV _ (mem_leafVals_table_src ρ l s t' vb tb o y t σ k hk')) (hpos k hk')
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
          refine ⟨flowInputsL_of_letterVals_tab couponLettersL trLabel inp y t U W hU hI f ρ vb tb u o σ htf hV.1 hf
              (fun e he => hW e (List.mem_append_left _ he))
              (fun p hp => hU' p (List.mem_append_left _ hp)), ?_⟩
          exact flowInputsL_of_letterVals_tab couponLettersL trLabel inp y t U W hU hI g ρ _ _ _ _ _ htg hV.2
            (hg hlet) (fun e he => hW e (List.mem_append_right _ he)) (fun p hp => hU' p (List.mem_append_right _ hp))
  | .tensor f g, ρ, vb, tb, u, o, σ, htyp, hV, h, hW, hU' => by
      have hnv := nVars_tensor f g
      have hnt := nTurns_tensor X ws letterCup f g
      obtain ⟨hf, hg⟩ := flowHypsL_tensor_split ρ f g vb tb y t σ h
      show T.FlowInputsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabF trLabel inp _ f _ _ u _ ∧
        T.FlowInputsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabF trLabel inp ρ g _ _ _ _
      rw [loc_take y vb f g _ hnv, loc_drop y vb f g _ hnv, hnt, take_loc, drop_loc]
      exact ⟨flowInputsL_of_letterVals_tab couponLettersL trLabel inp y t U W hU hI f _ vb tb u o _ htyp.1 hV.1 hf
          (fun e he => hW e (List.mem_append_left _ he)) (fun p hp => hU' p (List.mem_append_left _ hp)),
        flowInputsL_of_letterVals_tab couponLettersL trLabel inp y t U W hU hI g ρ _ _ _ _ _ htyp.2 hV.2 hg
          (fun e he => hW e (List.mem_append_right _ he)) (fun p hp => hU' p (List.mem_append_right _ hp))⟩

/-- **The inputs of the transports at the root, whatever the caps read** (Lemma 14.46): as
`flowInputsL_root`, without asking the caps to read their slots. -/
theorem flowInputsL_root_tab (couponLettersL : ∀ (ρ : H) k (g : RT.Perms) (tu : TSel R₀.readerCount),
      tu.letters = R₀.signature.input k → (couponOutL ρ k g tu).letters = R₀.signature.output k)
    (trLabel : ℕ) (inp : ℕ → TSel R₀.readerCount) (c : CExpr R₀.signature) (htyp : LetTyped X ws c)
    (hV : TablesValL X ws letterCup tabC tabF tabOrig tabSteps c)
    (hP : TablesPassL X ws letterCup tabC tabF passes tabTurns c) (ρ : H)
    (y t : List (Fin d)) (hyl : y.length = nVars c) (htl : t.length = nTurns X ws letterCup c)
    (hH : T.FlowHypsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occVal ρ c 0 0 y t [])
    (hI : ∀ u o l s t', (u, o, CExpr.table l s t') ∈ wordNodesFrom c 0 0 → l = trLabel →
      TSel.letters (inp u) = (portWordAt ws s).map X.letterOf ∧
        ∀ k < (portWordAt ws s).length, ((o, k), (inp u).pos k) ∈
          letterVals T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c 0 0 0 y t []) :
    T.FlowInputsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabF trLabel inp ρ c y t 0 [] := by
  have hL := tabFacts_of_hyps (passes := passes) (tabTurns := tabTurns) couponLettersL y t c ρ 0 0 [] htyp hV hP hH
  have hyl' : (y.drop 0).take (nVars c) = y := by rw [List.drop_zero, ← hyl, List.take_length]
  have htl' : (t.drop 0).take (nTurns X ws letterCup c) = t := by rw [List.drop_zero, ← htl, List.take_length]
  have := flowInputsL_of_letterVals_tab couponLettersL trLabel inp y t _ _
    (fun u o l s t' hm _ k v v' h1 h2 => letterVal_unique_tab ρ c 0 0 0 y t [] hL (o, k) v v'
      (mem_tabOffs_of_wordNodesFrom c 0 0 u o l s t' hm) h1 h2) hI c ρ 0 0 0 0 [] htyp hV hH
    (fun e he => he) (fun p hp => hp)
  rwa [hyl', htl'] at this

/-- **A compatible reading of a whole expression reading no input carries the given inputs into its transports,
whatever the caps read** (Lemma 14.46): `flowInputsL_root_tab` at the hypotheses of a compatible
reading (`flowHypsL_self`). -/
theorem flowInputsL_root_of_compatT (couponLettersL : ∀ (ρ : H) k (g : RT.Perms) (tu : TSel R₀.readerCount),
      tu.letters = R₀.signature.input k → (couponOutL ρ k g tu).letters = R₀.signature.output k) (trLabel : ℕ) (inp : ℕ → TSel R₀.readerCount) (c : CExpr R₀.signature)
    (htyp : LetTyped X ws c) (hV : TablesValL X ws letterCup tabC tabF tabOrig tabSteps c)
    (hP : TablesPassL X ws letterCup tabC tabF passes tabTurns c) (ρ : H)
    (y t : List (Fin d)) (hin : inLen ws c = 0) (hR : ReadsRange c y) (ht : t.length = nTurns X ws letterCup c)
    (hc : T.StrandCompatibleCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ c y t [])
    (hI : ∀ u o l s t', (u, o, CExpr.table l s t') ∈ wordNodesFrom c 0 0 → l = trLabel →
      TSel.letters (inp u) = (portWordAt ws s).map X.letterOf ∧
        ∀ k < (portWordAt ws s).length, ((o, k), (inp u).pos k) ∈
          letterVals T hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c 0 0 0 y t []) :
    T.FlowInputsL hreaders code act inProgram outP X ws letterCup couponOutL carries tabF trLabel inp ρ c y t 0 [] :=
  flowInputsL_root_tab couponLettersL trLabel inp c htyp hV hP ρ y t hR.1 ht
    (LiftedLetters.flowHypsL_self ρ c hin hR ht hc) hI

end Unique

end SymPlGH.Paper.Section14Record
