module

public import SymPlGH.Even.Direct.Lifted.LiftedStrandCompatCuts
public import SymPlGH.Even.Direct.Lifted.LiftedRecipeFlow
public import SymPlGH.Even.Direct.Lifted.LiftedCutCapFlow

/-!
# The flow of a recipe at the lifts off the cut pairs

Lemmas 14.34 and 14.37, read at the lifts.

As `FlowAtL`, a node carries its input to its output at a right lift (`FlowAtFL`), but compatibly only off the pairs
`free` of its read caps (`StrandCompatibleCFL`), its turn slots counted from `tb`. A node carrying its input at a lift
does so off any pairs (`flowAtFL_of_flowAtL`); composites and tensor products carry it through their arms
(`flowAtFL_comp`, `flowAtFL_tensor`). The flow of a recipe off the pairs is that of its atoms (`RecipeFlowsFL`,
`pass_flow_fl`); an atom flowing at its lift flows off any pairs (`recipeFlowsFL_of_recipeFlowsL`), and a cap of a recipe
compiled with the read layers of its cuts carries its source when its read layers read their letters and the cap
carries the source off the pairs (`flowAtFL_cutCap`, `recipeFlowsFL_cutCap`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

section FlowAtF

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms)
  (inProgram outP : CExpr R₀.signature → H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (carries : Fin R₀.signature.coupons → Bool)
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)
  (sm : Fin R₀.letters → Bool) (free : List ℕ)

/-- **A node carries its input to its output at a right lift off the pairs `free`** (as `FlowAtL`; Lemma 14.34):
every selected word with the letters `u` agreeing with `A` off the summed letters is compatible with the strands off
the pairs, its turn slots counted from `tb`, and the node carries it to a word with the letters `v` agreeing with
`B`. -/
def FlowAtFL (ρ : H) (c : CExpr R₀.signature) (tb : ℕ) (y t : List (Fin d)) (u v : List (Fin R₀.letters))
    (A B : SelWord RT) : Prop :=
  ∀ σ : TSel R₀.readerCount, SelAgreeL sm u σ A →
    T.StrandCompatibleCFL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF free ρ c tb y t σ ∧
      SelAgreeL sm v (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c y t σ) B

/-- **A node carrying its input at a lift carries it off any pairs.** -/
theorem flowAtFL_of_flowAtL {ρ : H} {c : CExpr R₀.signature} (tb : ℕ) {y t : List (Fin d)}
    {u v : List (Fin R₀.letters)} {A B : SelWord RT}
    (h : FlowAtL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF sm ρ c y t u v A B) :
    FlowAtFL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF sm free ρ c tb y t u v A B :=
  fun σ hσ => ⟨LiftedLetters.strandCompatibleCFL_of T hreaders code act inProgram outP X ws letterCup couponOutL carries
    tabC tabF free ρ c tb y t σ (h σ hσ).1, (h σ hσ).2⟩

variable {T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF sm free}

/-- **A composite carries its input through its arms off the pairs**, the turn slots of the second arm after those
of the first. -/
theorem flowAtFL_comp {ρ : H} {f g : CExpr R₀.signature} {tb : ℕ} {yf yg tf tg : List (Fin d)}
    {u w v : List (Fin R₀.letters)} {A B C : SelWord RT} (hyf : yf.length = nVars f)
    (htf : tf.length = nTurns X ws letterCup f)
    (hf : FlowAtFL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF sm free ρ f tb yf tf u w A
      B)
    (hg : FlowAtFL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF sm free ρ g
      (tb + nTurns X ws letterCup f) yg tg w v B C) :
    FlowAtFL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF sm free ρ (.comp f g) tb
      (yf ++ yg) (tf ++ tg) u v A C := by
  intro σ hσ
  obtain ⟨cf, af⟩ := hf σ hσ
  obtain ⟨cg, ag⟩ := hg _ af
  have ey1 : (yf ++ yg).take (nVars f) = yf := by rw [← hyf, List.take_left' rfl]
  have ey2 : (yf ++ yg).drop (nVars f) = yg := by rw [← hyf, List.drop_left' rfl]
  have et1 : (tf ++ tg).take (nTurns X ws letterCup f) = tf := by rw [← htf, List.take_left' rfl]
  have et2 : (tf ++ tg).drop (nTurns X ws letterCup f) = tg := by rw [← htf, List.drop_left' rfl]
  refine ⟨?_, ?_⟩
  · simp only [LiftedLetters.StrandCompatibleCFL]
    split_ifs
    · rw [ey1, ey2, et1, et2]
      exact ⟨cf, cg⟩
  · simp only [LiftedLetters.flowCL]
    rw [ey1, ey2, et1, et2]
    exact ag

/-- **A tensor product carries its input through its arms off the pairs** (as `flowAtL_tensor`), the turn slots of
the second arm after those of the first. -/
theorem flowAtFL_tensor {ρ : H} {f g : CExpr R₀.signature} {tb : ℕ} {yf yg tf tg : List (Fin d)}
    {u v u' v' : List (Fin R₀.letters)} {Ab Af Ag B C : SelWord RT} (hyf : yf.length = nVars f)
    (htf : tf.length = nTurns X ws letterCup f) (hin : inLen ws f = u.length) (hAb : Ab.length = u.length)
    (hmove : ∀ τ : TSel R₀.readerCount, SelAgreeL sm u τ Ab →
      SelAgreeL sm u (T.moveSel R₀.readerCount hreaders (topCL code act inProgram outP g yg ρ)
        (permLift (inProgram f) (permLift (outP g) ρ)) τ) Af)
    (hf : FlowAtFL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF sm free
      (permLift (outP g) ρ) f tb yf tf u v Af B)
    (hg : FlowAtFL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF sm free ρ g
      (tb + nTurns X ws letterCup f) yg tg u' v' Ag C) :
    FlowAtFL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF sm free ρ (.tensor f g) tb
      (yf ++ yg) (tf ++ tg) (u ++ u') (v ++ v') (Ab ++ Ag) (B ++ C) := by
  intro σ hσ
  obtain ⟨h1, h2⟩ := SelAgreeL.split sm hσ
  rw [List.take_left' hAb] at h1
  rw [List.drop_left' hAb] at h2
  obtain ⟨cf, af⟩ := hf _ (hmove _ h1)
  obtain ⟨cg, ag⟩ := hg _ h2
  have ey1 : (yf ++ yg).take (nVars f) = yf := by rw [← hyf, List.take_left' rfl]
  have ey2 : (yf ++ yg).drop (nVars f) = yg := by rw [← hyf, List.drop_left' rfl]
  have et1 : (tf ++ tg).take (nTurns X ws letterCup f) = tf := by rw [← htf, List.take_left' rfl]
  have et2 : (tf ++ tg).drop (nTurns X ws letterCup f) = tg := by rw [← htf, List.drop_left' rfl]
  refine ⟨?_, ?_⟩
  · simp only [LiftedLetters.StrandCompatibleCFL]
    rw [ey1, ey2, et1, et2, hin]
    exact ⟨cf, cg⟩
  · simp only [LiftedLetters.flowCL]
    rw [ey1, ey2, et1, et2, hin]
    exact SelAgreeL.append sm af ag

variable (T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF sm free) in
/-- **A read cap reads its input at the slots of its oracle value off the pairs** (as `flowAtL_cap_read`): its
oracle value is diagonal at the pairs off `free`, its turn slots counted from `tb`. -/
theorem flowAtFL_cap_read (hr : ∀ a, RT.readerCount a ≤ d) {ρ : H} (q : ℕ × Bool)
    (tb : ℕ) (y : List (Fin d)) (l : H) (S A : SelWord RT)
    (hun : ∀ a ∈ (WordNode.dualWord (portWordAt ws q) ++ portWordAt ws q).map X.letterOf, sm a = false)
    (hS : SelWord.letters S = T.word ((WordNode.dualWord (portWordAt ws q) ++ portWordAt ws q).map X.letterOf) l)
    (hpos : ∀ i < (WordNode.dualWord (portWordAt ws q) ++ portWordAt ws q).length, RT.posOf S i = RT.posOf A i)
    (hdiag : TurnDiagF (portWordAt ws q).length tb free (RT.posOf S)) :
    FlowAtFL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF sm free ρ (.cap q) tb y
      (selTurns hr S) ((WordNode.dualWord (portWordAt ws q) ++ portWordAt ws q).map X.letterOf) [] A [] := by
  intro σ hσ
  obtain ⟨tw, htw, hl, hp⟩ := readsSel_selTurns_word T hreaders hr _ l S hS
  have hlen : ((WordNode.dualWord (portWordAt ws q) ++ portWordAt ws q).map X.letterOf).length =
      (portWordAt ws q).length + (portWordAt ws q).length := by
    simp [length_dualWord]
  refine ⟨?_, ⟨rfl, rfl, fun i a hi _ => absurd hi (by simp)⟩⟩
  simp only [LiftedLetters.StrandCompatibleCFL]
  split_ifs
  rw [htw]
  refine ⟨fun k hk => ?_, fun k hk hf => ?_⟩
  · have hk' : k < ((WordNode.dualWord (portWordAt ws q) ++ portWordAt ws q).map X.letterOf).length := hk
    rw [hσ.2.2 k _ (List.getElem?_eq_getElem hk') (hun _ (List.getElem_mem hk')), hp k hk',
      hpos k (by simpa using hk')]
  · rw [hp k (by rw [hlen]; omega), hp _ (by rw [hlen]; omega)]
    exact hdiag k hk hf

end FlowAtF

section RecipeFlowF

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (hr : ∀ a, RT.readerCount a ≤ d) (act : H → RT.Perms → RT.Perms)
  (inProgram outP : CExpr R₀.signature → H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (carries : Fin R₀.signature.coupons → Bool)
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)
  (sm : Fin R₀.letters → Bool) (free : List ℕ)
  (NT : NodeTables R₀.signature) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (cw cv : ℕ → List AccTerm)
  (mr : MemberReading R₀ RT) (P : DecoProgram) (pl : H → ℕ × Bool → mr.Lift) (ev : AccTerm → mr.M)
  (y : List (Fin d)) (O : ℕ → SelWord RT)

/-- **The flow of a recipe at a right lift off the pairs `free`** (as `RecipeFlowsL`; Lemma 14.34): every atom
carries its source to its target at its right lift, compatibly off the pairs, its turn slots counted from `offT`. -/
def RecipeFlowsFL : H → Recipe → ℕ → ℕ → ℕ → List AccTerm → Prop
  | ρ, .comp f g, offW, offV, offT, ms =>
      RecipeFlowsFL ρ f offW offV offT ms ∧
        RecipeFlowsFL ρ g (offW + wordCount (recipeC NT ws ra cutsAt f)) (offV + nVars (recipeC NT ws ra cutsAt f))
          (offT + nTurns X ws letterCup (recipeC NT ws ra cutsAt f))
          (memOut NT ws ra cutsAt segs cw cv f offW offV ms) ∧
        (oracleTurns hr (SelAlg.explicit RT) O (recipeC NT ws ra cutsAt f) offW).length =
          nTurns X ws letterCup (recipeC NT ws ra cutsAt f) ∧
        sideLetters X ws (tgtPorts ra f) = sideLetters X ws (srcPorts ra g) ∧
        sideDenL mr P outP pl segs ρ (tgtPorts ra f) (memOut NT ws ra cutsAt segs cw cv f offW offV ms) ev =
          sideDenL mr P outP pl segs ρ (srcPorts ra g) (memOut NT ws ra cutsAt segs cw cv f offW offV ms) ev
  | ρ, .tensor f g, offW, offV, offT, ms =>
      RecipeFlowsFL (permLift (outP (recipeC NT ws ra cutsAt g)) ρ) f offW offV offT
          (armIn NT ws ra cutsAt segs f g offV ms) ∧
        RecipeFlowsFL ρ g (offW + wordCount (recipeC NT ws ra cutsAt f)) (offV + nVars (recipeC NT ws ra cutsAt f))
          (offT + nTurns X ws letterCup (recipeC NT ws ra cutsAt f)) (ms.drop (f.segSrc segs ra).length) ∧
        (oracleTurns hr (SelAlg.explicit RT) O (recipeC NT ws ra cutsAt f) offW).length =
          nTurns X ws letterCup (recipeC NT ws ra cutsAt f) ∧
        rowPermL outP id (tgtPorts ra g) = outP (recipeC NT ws ra cutsAt g) ∧
        inLen ws (recipeC NT ws ra cutsAt f) = (sideLetters X ws (srcPorts ra f)).length ∧
        (memOut NT ws ra cutsAt segs cw cv f offW offV (armIn NT ws ra cutsAt segs f g offV ms)).length =
          ((tgtPorts ra f).flatMap (portSegsAt segs id)).length ∧
        (sideDenL mr P outP pl segs (permLift (rowPermL outP id (srcPorts ra g)) ρ) (srcPorts ra f)
          (ms.take (f.segSrc segs ra).length) ev).length = (sideLetters X ws (srcPorts ra f)).length ∧
        ∀ τ : TSel R₀.readerCount, SelAgreeL sm (sideLetters X ws (srcPorts ra f)) τ
            (sideDenL mr P outP pl segs (permLift (rowPermL outP id (srcPorts ra g)) ρ) (srcPorts ra f)
              (ms.take (f.segSrc segs ra).length) ev) →
          SelAgreeL sm (sideLetters X ws (srcPorts ra f))
            (T.moveSel R₀.readerCount hreaders
              (topCL code act inProgram outP (recipeC NT ws ra cutsAt g)
                ((y.drop (offV + nVars (recipeC NT ws ra cutsAt f))).take (nVars (recipeC NT ws ra cutsAt g))) ρ)
              (permLift (inProgram (recipeC NT ws ra cutsAt f)) (permLift (outP (recipeC NT ws ra cutsAt g)) ρ)) τ)
            (sideDenL mr P outP pl segs (permLift (outP (recipeC NT ws ra cutsAt g)) ρ) (srcPorts ra f)
              (armIn NT ws ra cutsAt segs f g offV ms) ev)
  | ρ, r, offW, offV, offT, ms =>
      FlowAtFL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF sm free ρ
        (recipeC NT ws ra cutsAt r) offT
        ((y.drop offV).take (nVars (recipeC NT ws ra cutsAt r)))
        (oracleTurns hr (SelAlg.explicit RT) O (recipeC NT ws ra cutsAt r) offW)
        (sideLetters X ws (srcPorts ra r)) (sideLetters X ws (tgtPorts ra r))
        (sideDenL mr P outP pl segs ρ (srcPorts ra r) ms ev)
        (sideDenL mr P outP pl segs ρ (tgtPorts ra r) (memOut NT ws ra cutsAt segs cw cv r offW offV ms) ev)


/-- **An atom of a recipe flowing at its right lift flows there off any pairs.** -/
theorem recipeFlowsFL_of_recipeFlowsL (ρ : H) (r : Recipe) (hr0 : ∀ f g, r ≠ .comp f g) (hr1 : ∀ f g, r ≠ .tensor f g)
    (offW offV offT : ℕ) (ms : List AccTerm)
    (h : RecipeFlowsL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF sm NT ra cutsAt segs
      cw cv mr P pl ev y O ρ r offW offV ms) :
    RecipeFlowsFL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF sm free NT ra cutsAt segs
      cw cv mr P pl ev y O ρ r offW offV offT ms := by
  cases r with
  | comp f g => exact absurd rfl (hr0 f g)
  | tensor f g => exact absurd rfl (hr1 f g)
  | coupon l s t =>
      exact flowAtFL_of_flowAtL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF sm free
        offT h
  | identity w =>
      exact flowAtFL_of_flowAtL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF sm free
        offT h
  | cup w =>
      exact flowAtFL_of_flowAtL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF sm free
        offT h
  | cap w =>
      exact flowAtFL_of_flowAtL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF sm free
        offT h

/-- **A recipe carries its source to its target at a right lift off the pairs `free`** (as `passFlowL`). -/
theorem pass_flow_fl : ∀ (ρ : H) (r : Recipe) (offW offV offT : ℕ) (ms : List AccTerm),
    offV + nVars (recipeC NT ws ra cutsAt r) ≤ y.length →
    RecipeFlowsFL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF sm free NT ra cutsAt
      segs cw cv mr P pl ev y O ρ r offW offV offT ms →
    FlowAtFL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF sm free ρ
      (recipeC NT ws ra cutsAt r) offT
      ((y.drop offV).take (nVars (recipeC NT ws ra cutsAt r)))
      (oracleTurns hr (SelAlg.explicit RT) O (recipeC NT ws ra cutsAt r) offW)
      (sideLetters X ws (srcPorts ra r)) (sideLetters X ws (tgtPorts ra r))
      (sideDenL mr P outP pl segs ρ (srcPorts ra r) ms ev)
      (sideDenL mr P outP pl segs ρ (tgtPorts ra r) (memOut NT ws ra cutsAt segs cw cv r offW offV ms) ev)
  | ρ, .comp f g, offW, offV, offT, ms, hy, ⟨hf, hg, htl, hlet, hJ⟩ => by
      have hc : recipeC NT ws ra cutsAt (.comp f g) =
          .comp (recipeC NT ws ra cutsAt f) (recipeC NT ws ra cutsAt g) := rfl
      rw [hc, nVars_comp_eq] at hy ⊢
      have IHf := pass_flow_fl ρ f offW offV offT ms (by omega) hf
      have IHg := pass_flow_fl ρ g _ _ _ _ (by omega) hg
      rw [← hlet, ← hJ] at IHg
      have hyl : ((y.drop offV).take (nVars (recipeC NT ws ra cutsAt f))).length =
          nVars (recipeC NT ws ra cutsAt f) := by
        rw [List.length_take, List.length_drop]; omega
      have ey : (y.drop offV).take (nVars (recipeC NT ws ra cutsAt f) + nVars (recipeC NT ws ra cutsAt g)) =
          (y.drop offV).take (nVars (recipeC NT ws ra cutsAt f)) ++
            (y.drop (offV + nVars (recipeC NT ws ra cutsAt f))).take (nVars (recipeC NT ws ra cutsAt g)) := by
        rw [List.take_add, List.drop_drop]
      have et : oracleTurns hr (SelAlg.explicit RT) O
          (.comp (recipeC NT ws ra cutsAt f) (recipeC NT ws ra cutsAt g)) offW =
          oracleTurns hr (SelAlg.explicit RT) O (recipeC NT ws ra cutsAt f) offW ++
            oracleTurns hr (SelAlg.explicit RT) O (recipeC NT ws ra cutsAt g)
              (offW + wordCount (recipeC NT ws ra cutsAt f)) := by
        simp only [oracleTurns, nWord_eq_wordCount]
      rw [ey, et]
      exact flowAtFL_comp hyl htl IHf IHg
  | ρ, .tensor f g, offW, offV, offT, ms, hy, ⟨hf, hg, htl, hperm, hin, hmo, hAb, hmove⟩ => by
      have hc : recipeC NT ws ra cutsAt (.tensor f g) =
          .tensor (recipeC NT ws ra cutsAt f) (recipeC NT ws ra cutsAt g) := rfl
      rw [hc, nVars_tensor_eq] at hy ⊢
      have IHf := pass_flow_fl _ f offW offV offT _ (by omega) hf
      have IHg := pass_flow_fl ρ g _ _ _ _ (by omega) hg
      have hyl : ((y.drop offV).take (nVars (recipeC NT ws ra cutsAt f))).length =
          nVars (recipeC NT ws ra cutsAt f) := by
        rw [List.length_take, List.length_drop]; omega
      have ey : (y.drop offV).take (nVars (recipeC NT ws ra cutsAt f) + nVars (recipeC NT ws ra cutsAt g)) =
          (y.drop offV).take (nVars (recipeC NT ws ra cutsAt f)) ++
            (y.drop (offV + nVars (recipeC NT ws ra cutsAt f))).take (nVars (recipeC NT ws ra cutsAt g)) := by
        rw [List.take_add, List.drop_drop]
      have et : oracleTurns hr (SelAlg.explicit RT) O
          (.tensor (recipeC NT ws ra cutsAt f) (recipeC NT ws ra cutsAt g)) offW =
          oracleTurns hr (SelAlg.explicit RT) O (recipeC NT ws ra cutsAt f) offW ++
            oracleTurns hr (SelAlg.explicit RT) O (recipeC NT ws ra cutsAt g)
              (offW + wordCount (recipeC NT ws ra cutsAt f)) := by
        simp only [oracleTurns, nWord_eq_wordCount]
      have hsrc : sideDenL mr P outP pl segs ρ (srcPorts ra (.tensor f g)) ms ev =
          sideDenL mr P outP pl segs (permLift (rowPermL outP id (srcPorts ra g)) ρ) (srcPorts ra f)
              (ms.take (f.segSrc segs ra).length) ev ++
            sideDenL mr P outP pl segs ρ (srcPorts ra g) (ms.drop (f.segSrc segs ra).length) ev := by
        rw [show srcPorts ra (.tensor f g) = srcPorts ra f ++ srcPorts ra g from rfl, sideDenL_append,
          ← segSrc_eq_flatMap]
      have htgt : sideDenL mr P outP pl segs ρ (tgtPorts ra (.tensor f g))
          (memOut NT ws ra cutsAt segs cw cv (.tensor f g) offW offV ms) ev =
          sideDenL mr P outP pl segs (permLift (outP (recipeC NT ws ra cutsAt g)) ρ) (tgtPorts ra f)
              (memOut NT ws ra cutsAt segs cw cv f offW offV (armIn NT ws ra cutsAt segs f g offV ms)) ev ++
            sideDenL mr P outP pl segs ρ (tgtPorts ra g)
              (memOut NT ws ra cutsAt segs cw cv g (offW + wordCount (recipeC NT ws ra cutsAt f))
                (offV + nVars (recipeC NT ws ra cutsAt f)) (ms.drop (f.segSrc segs ra).length)) ev := by
        rw [show tgtPorts ra (.tensor f g) = tgtPorts ra f ++ tgtPorts ra g from rfl, sideDenL_append, hperm,
          show memOut NT ws ra cutsAt segs cw cv (.tensor f g) offW offV ms =
            memOut NT ws ra cutsAt segs cw cv f offW offV (armIn NT ws ra cutsAt segs f g offV ms) ++
              memOut NT ws ra cutsAt segs cw cv g (offW + wordCount (recipeC NT ws ra cutsAt f))
                (offV + nVars (recipeC NT ws ra cutsAt f)) (ms.drop (f.segSrc segs ra).length) from rfl,
          ← hmo, List.take_left' rfl, List.drop_left' rfl]
      rw [ey, et, hsrc, htgt, show srcPorts ra (.tensor f g) = srcPorts ra f ++ srcPorts ra g from rfl,
        show tgtPorts ra (.tensor f g) = tgtPorts ra f ++ tgtPorts ra g from rfl, sideLetters_append,
        sideLetters_append]
      exact flowAtFL_tensor hyl htl hin hAb hmove IHf IHg
  | ρ, .coupon l s t, offW, offV, offT, ms, _, h => h
  | ρ, .identity w, offW, offV, offT, ms, _, h => h
  | ρ, .cup w, offW, offV, offT, ms, _, h => h
  | ρ, .cap w, offW, offV, offT, ms, _, h => h

end RecipeFlowF

end SymPlGH.Record.Direct
