module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandTopCLTree
public import SymPlGH.Paper.Section14RecordPlusEntryDecoderLeaf
public import SymPlGH.Paper.Section14RecordPlusEntryIslandKitRoot

/-!
# The crossing node and the leaf of the top-label relation (Section 14.10; proof of Lemma 14.23)

* **The crossing node** (`topRel_strip`): the crossing of the colour wire with the string `Y` after the cup `Y Yᵛ`,
  followed by a tree between the identities of `Y` and `Yᵛ`, and the enlarged strip on `Y` followed by the enlarged
  tree between the identities of the same words, have the same top labels when the trees do: the cup and the crossing
  carry no occurrence, and both trees are read at the left lift of `Yᵛ`.
* **The leaf** (`topRel_leaf`): a listed readout and the enlarged leaf of its decoder have the same top labels: both
  are the label of their one occurrence (the legs and the tables carry none, and every node around the occurrence keeps
  the permutation, the colour letters having permutation `1`), and the decoder takes its variable from the readout.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

/-! ## Expressions with no variable -/

section NoVars

variable {n : ℕ} {S : CouponSignature n}

theorem occFree_of_cexprNoVars : ∀ c : CExpr S, cexprNoVars c = true → OccFree c = true
  | .identity _, _ | .cup _, _ | .cap _, _ | .table _ _ _, _ => rfl
  | .comp f g, h => by
      simp only [cexprNoVars, Bool.and_eq_true] at h
      simp [OccFree, occFree_of_cexprNoVars f h.1, occFree_of_cexprNoVars g h.2]
  | .tensor f g, h => by
      simp only [cexprNoVars, Bool.and_eq_true] at h
      simp [OccFree, occFree_of_cexprNoVars f h.1, occFree_of_cexprNoVars g h.2]
  | .occ _, h | .read _, h | .select _, h => by simp [cexprNoVars] at h

theorem nVars_of_cexprNoVars : ∀ c : CExpr S, cexprNoVars c = true → nVars c = 0
  | .identity _, _ | .cup _, _ | .cap _, _ | .table _ _ _, _ => rfl
  | .comp f g, h => by
      simp only [cexprNoVars, Bool.and_eq_true] at h
      rw [EvenProg.nVars_comp, nVars_of_cexprNoVars f h.1, nVars_of_cexprNoVars g h.2]
  | .tensor f g, h => by
      simp only [cexprNoVars, Bool.and_eq_true] at h
      rw [EvenProg.nVars_tensor, nVars_of_cexprNoVars f h.1, nVars_of_cexprNoVars g h.2]
  | .occ _, h | .read _, h | .select _, h => by simp [cexprNoVars] at h

theorem wrapUnits_noVars : ∀ c : CExpr S, cexprNoVars c = true → wrapUnits c = []
  | .identity _, _ | .cup _, _ | .cap _, _ | .table _ _ _, _ => rfl
  | .comp f g, h => by
      simp only [cexprNoVars, Bool.and_eq_true] at h
      have hf := wrapUnits_noVars f h.1
      have hg := wrapUnits_noVars g h.2
      unfold wrapUnits
      split
      · rename_i k g' _
        simp only [cexprNoVars, Bool.and_eq_true] at h
        exact absurd h.2.1 (by simp [cexprNoVars])
      · rw [hf, hg]; rfl
  | .tensor f g, h => by
      simp only [cexprNoVars, Bool.and_eq_true] at h
      simp only [wrapUnits, wrapUnits_noVars f h.1, wrapUnits_noVars g h.2, List.append_nil]
  | .occ _, h | .read _, h | .select _, h => by simp [cexprNoVars] at h

theorem occFree_of_legPiece : ∀ c : CExpr S, legPiece c = true → OccFree c = true
  | .read _, _ | .select _, _ | .identity _, _ => rfl
  | .occ _, h | .cup _, h | .cap _, h | .table _ _ _, h | .comp _ _, h | .tensor _ _, h => by simp [legPiece] at h

theorem occFree_legChain (lg : ℕ → Letter → CExpr S) (p : ℕ × Bool) :
    ∀ (o : ℕ) (w : Word), (∀ o' a, a ∈ w → legPiece (lg o' a) = true) →
      OccFree (legChain lg (.identity p) o w) = true
  | _, [], _ => rfl
  | o, a :: rest, h => by
      simp only [legChain, OccFree, occFree_of_legPiece _ (h o a List.mem_cons_self), Bool.true_and]
      exact occFree_legChain lg p (o + 1) rest fun o' a' ha => h o' a' (List.mem_cons_of_mem _ ha)

theorem flagSources_bound : ∀ (fl : List Bool), ∀ s ∈ flagSources fl, ∀ i ∈ s, i < fl.count true
  | [], s, hs, _, _ => by simp [flagSources] at hs
  | b :: fl, s, hs, i, hi => by
      cases b with
      | true =>
          simp only [flagSources, if_true, shiftSrc, List.mem_cons, List.mem_map] at hs
          rcases hs with rfl | ⟨s₀, hs₀, rfl⟩
          · simp only [Option.mem_def, Option.some.injEq] at hi; subst hi; simp
          · obtain ⟨i₀, hi₀, rfl⟩ := Option.mem_map.mp hi
            have := flagSources_bound fl s₀ hs₀ i₀ hi₀
            simp [List.count_cons]; omega
      | false =>
          simp only [flagSources, Bool.false_eq_true, if_false, List.mem_cons] at hs
          rcases hs with rfl | hs
          · simp at hi
          · have := flagSources_bound fl s hs i hi
            simp [List.count_cons]; omega

end NoVars

section Nodes

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {X X' : CompressedExpansion R₀.signature} {ws ws' : WordProgram} {fc : Fin R₀.signature.coupons → Bool}
  {c₁ : Fin d}

variable (hact1 : ∀ g, act 1 g = g) (hactOne : ∀ t, act t 1 = 1)

/-! ## The crossing node -/

include hact1 hactOne in
/-- **The crossing node**: the crossing of the colour wire with the string `Y` after the cup of `Y`, followed by a
tree between the identities of `Y` and `Yd`, and the enlarged strip followed by an enlarged tree between the
identities of the words `w₀` and `w₁` of the same letters, have the same top labels when the trees do. -/
theorem topRel_strip {cj e : CExpr R₀.signature} (CR : CExpr R₀.signature) (hCR : cexprNoVars CR = true)
    (cA Y Yd : ℕ × Bool) (l : ℕ) (pl w₂ w₀ w₁ : ℕ × Bool)
    (hinP : inPC T X ws (.tensor (.identity cA) (.cup Y)) = 1) (hinQ : inPC T X' ws' (.table l pl w₂) = 1)
    (hw₀ : (portWordAt ws' w₀).map X'.letterOf = (portWordAt ws Y).map X.letterOf)
    (hw₁ : (portWordAt ws' w₁).map X'.letterOf = (portWordAt ws Yd).map X.letterOf)
    (h : TopRel T code act X X' ws ws' fc c₁ cj e) :
    TopRel T code act X X' ws ws' fc c₁
      (.comp (.tensor (.identity cA) (.cup Y)) (.comp (.tensor CR (.identity Yd))
        (.tensor (.identity Y) (.tensor cj (.identity Yd)))))
      (.comp (.table l pl w₂) (.tensor (.identity w₀) (.tensor e (.identity w₁)))) := by
  obtain ⟨hi, hi', ho, hls, hlf, hbd, hrd, H₀⟩ := h
  have hW : wrapUnits (CExpr.comp (.tensor (.identity cA) (.cup Y)) (.comp (.tensor CR (.identity Yd))
      (.tensor (.identity Y) (.tensor cj (.identity Yd))))) = wrapUnits cj := by
    simp [wrapUnits, wrapUnits_noVars CR hCR]
  have hD : decoderUnits (CExpr.comp (.table l pl w₂) (.tensor (.identity w₀) (.tensor e (.identity w₁)))) =
      decoderUnits e := by
    simp [decoderUnits]
  have hS : islandSites fc c₁ (CExpr.comp (.tensor (.identity cA) (.cup Y)) (.comp (.tensor CR (.identity Yd))
      (.tensor (.identity Y) (.tensor cj (.identity Yd)))))
      (CExpr.comp (.table l pl w₂) (.tensor (.identity w₀) (.tensor e (.identity w₁)))) = islandSites fc c₁ cj e := by
    rw [islandSites_eq_U, islandSites_eq_U, hW, hD]
  have nP : nVars (CExpr.comp (.tensor (.identity cA) (.cup Y)) (.comp (.tensor CR (.identity Yd))
      (.tensor (.identity Y) (.tensor cj (.identity Yd))))) = nVars cj := by
    simp [EvenProg.nVars_comp, EvenProg.nVars_tensor, nVars_of_cexprNoVars CR hCR, nVars, CExpr.varKinds]
  have nQ : nVars (CExpr.comp (.table l pl w₂) (.tensor (.identity w₀) (.tensor e (.identity w₁)))) = nVars e := by
    simp [EvenProg.nVars_comp, EvenProg.nVars_tensor, nVars, CExpr.varKinds]
  unfold TopRel
  rw [hS, nP, nQ]
  refine ⟨hinP, hinQ, ?_, hls, hlf, hbd, by rw [hW, hD]; exact hrd, ?_⟩
  · simp only [outLettersC, ho, hw₀, hw₁]
  intro y y' hy hy' hok hsrc ρ
  have hcr := occFree_of_cexprNoVars CR hCR
  have hout₁ : outPC T X' ws' (.identity w₁) = outPC T X ws (.identity Yd) := by
    simp only [outPC, outLettersC, hw₁]
  rw [topCL_comp_free_left code act _ _ hactOne _ _ (by simp [OccFree, hcr]),
    topCL_comp_free_left code act _ _ hactOne _ _ (by simp [OccFree, hcr]),
    topCL_comp_free_left code act _ _ hactOne _ _ (by simp [OccFree, hcr])]
  rw [topCL_tensor_free_left code act (inPC T X ws) (outPC T X ws) hact1 hactOne _ _ rfl rfl,
    topCL_tensor_free_left code act (inPC T X' ws') (outPC T X' ws') hact1 hactOne _ _ rfl rfl,
    topCL_tensor_free_right code act (inPC T X ws) (outPC T X ws) hactOne _ _ rfl,
    topCL_tensor_free_right code act (inPC T X' ws') (outPC T X' ws') hactOne _ _ rfl, hout₁]
  have z1 : nVars (CExpr.tensor (S := R₀.signature) (.identity cA) (.cup Y)) = 0 := by
    simp [nVars, CExpr.varKinds]
  have z2 : nVars (CExpr.tensor (S := R₀.signature) CR (.identity Yd)) = 0 := by
    rw [EvenProg.nVars_tensor, nVars_of_cexprNoVars CR hCR]; simp [nVars, CExpr.varKinds]
  have z3 : nVars (CExpr.identity (S := R₀.signature) Y) = 0 := by simp [nVars, CExpr.varKinds]
  have z4 : nVars (CExpr.identity (S := R₀.signature) w₀) = 0 := by simp [nVars, CExpr.varKinds]
  simp only [z1, z2, z3, z4, nVars_table, List.drop_zero]
  rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
  exact H₀ y y' hy hy' hok hsrc _

/-! ## The leaf -/

omit hact1 hactOne in
theorem outLettersC_legChain (lg : ℕ → Letter → CExpr R₀.signature) (pE : ℕ × Bool)
    (hpE : (portWordAt ws pE).map X.letterOf = []) :
    ∀ (o : ℕ) (w : Word), (∀ o' a', a' ∈ w → outLettersC X ws (lg o' a') = [X.letterOf a']) →
      outLettersC X ws (legChain lg (.identity pE) o w) = w.map X.letterOf
  | _, [], _ => by simpa [legChain, outLettersC] using hpE
  | o, a :: rest, h => by
      simp only [legChain, outLettersC, h o a List.mem_cons_self, List.map_cons, List.singleton_append]
      rw [outLettersC_legChain lg pE hpE (o + 1) rest fun o' a' ha => h o' a' (List.mem_cons_of_mem _ ha)]

omit hact1 hactOne in
theorem nVars_legChain (lg : ℕ → Letter → CExpr R₀.signature) (pE : ℕ × Bool) :
    ∀ (o : ℕ) (w : Word), (∀ o' a', a' ∈ w → nVars (lg o' a') = if isReadLeg (lg o' a') then 1 else 0) →
      nVars (legChain lg (.identity pE) o w) = (chainFlags (legChain lg (.identity pE) o w)).count true
  | _, [], _ => rfl
  | o, a :: rest, h => by
      simp only [legChain, chainFlags, EvenProg.nVars_tensor, h o a List.mem_cons_self, List.count_cons]
      rw [nVars_legChain lg pE (o + 1) rest fun o' a' ha => h o' a' (List.mem_cons_of_mem _ ha)]
      cases isReadLeg (lg o a) <;> simp <;> omega

include hact1 hactOne in
/-- **The leaf**: a listed readout with no absorbed crossing and the enlarged leaf of its decoder have the same top
labels: both are the label of their one occurrence, and the decoder takes its variable from the readout. -/
theorem topRel_leaf (lg : ℕ → Letter → CExpr R₀.signature) (Zw : Word) (kr kd : Fin R₀.signature.coupons)
    (pA pE pV pw pe p₁ p₀ : ℕ × Bool) (pa l : ℕ) (aV a : Fin R₀.letters) (hσv : T.σ aV = 1) (hσa : T.σ a = 1)
    (hpA : (portWordAt ws pA).map X.letterOf = [a]) (hpE : (portWordAt ws pE).map X.letterOf = [])
    (hpiece : ∀ o a', a' ∈ Zw → legPiece (lg o a') = true)
    (hlgL : ∀ o a', a' ∈ Zw → outLettersC X ws (lg o a') = [X.letterOf a'])
    (hlgN : ∀ o a', a' ∈ Zw → nVars (lg o a') = if isReadLeg (lg o a') then 1 else 0)
    (hkro : R₀.signature.output kr = Zw.map X.letterOf) (hfr : fc kr = false)
    (hpV : (portWordAt ws' pV).map X'.letterOf = [aV]) (hpa : (portWordAt ws' (pa, false)).map X'.letterOf = [a])
    (hpw : (portWordAt ws' pw).map X'.letterOf = Zw.map X.letterOf)
    (hpe : (portWordAt ws' pe).map X'.letterOf = [])
    (hkdi : R₀.signature.input kd = []) (hkdo : R₀.signature.output kd = Zw.map X.letterOf ++ [a])
    (hp₀ : (portWordAt ws' p₀).map X'.letterOf = Zw.map X.letterOf) :
    TopRel T code act X X' ws ws' fc c₁ (readoutLeafC pA pE kr lg Zw) (decoderLeafC kd pV pw pe pa l p₁ p₀) := by
  have hZs : ((R₀.signature.output kd).dropLast).length = Zw.length := by rw [hkdo]; simp
  have hS := islandSites_leaf fc c₁ pA pE kr kd lg Zw pV pw pe pa l p₁ p₀ hpiece hfr hZs
  have hfl := chainFlags_legChain lg pE 1 Zw
  have nLC := nVars_legChain lg pE 1 Zw hlgN
  have hoLC := outLettersC_legChain lg pE hpE 1 Zw hlgL
  have nF : nVars (readoutLeafC pA pE kr lg Zw) = 1 + (chainFlags (legChain lg (.identity pE) 1 Zw)).count true := by
    simp only [readoutLeafC, EvenProg.nVars_comp, EvenProg.nVars_tensor, nLC]
    simp [nVars, CExpr.varKinds]
  have nE : nVars (decoderLeafC (S := R₀.signature) kd pV pw pe pa l p₁ p₀) = 1 + Zw.length := by
    simp only [decoderLeafC, decoderExpr, EvenProg.nVars_comp, EvenProg.nVars_tensor]
    simp [nVars, CExpr.varKinds, hkdi, hkdo]
  have hro : (readoutUnits fc 0 (wrapUnits (readoutLeafC pA pE kr lg Zw))).length =
      (decoderUnits (decoderLeafC (S := R₀.signature) kd pV pw pe pa l p₁ p₀)).length := by
    rw [wrapUnits_readoutLeafC pA pE kr lg Zw hpiece, decoderUnits_decoderLeafC]
    simp [readoutUnits, hfr]
  unfold TopRel
  rw [hS, nF, nE]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hro, ?_⟩
  · simp only [readoutLeafC, inPC, inLettersC, hpA, hpE, List.append_nil, wordPerm_cons, wordPerm_nil, hσa, one_mul]
  · simp only [decoderLeafC, decoderExpr, inPC, inLettersC, hpV, hpa, hkdi, List.nil_append, wordPerm_append,
      wordPerm_cons, wordPerm_nil, hσv, hσa, one_mul]
  · simp only [decoderLeafC, readoutLeafC, outLettersC, hp₀, hoLC]
  · simp only [List.length_cons, shiftSrc, List.length_map, chainSrc_eq_flagSources, length_flagSources, hfl]; omega
  · simp [List.length_replicate]; omega
  · intro s hs i hi
    simp only [List.mem_cons, shiftSrc, List.mem_map] at hs
    rcases hs with rfl | ⟨s₀, hs₀, rfl⟩
    · simp only [Option.mem_def, Option.some.injEq] at hi; omega
    · obtain ⟨i₀, hi₀, rfl⟩ := Option.mem_map.mp hi
      rw [chainSrc_eq_flagSources] at hs₀
      have := flagSources_bound _ s₀ hs₀ i₀ hi₀
      omega
  intro y y' hy hy' _ hsrc ρ
  have h0 := hsrc 0 0 rfl
  -- the public leaf
  have hpub : topCL code act (inPC T X ws) (outPC T X ws) (readoutLeafC pA pE kr lg Zw) y ρ =
      ((y.head?).bind (Expr.decodePerm code)).getD 1 := by
    unfold readoutLeafC
    rw [topCL_comp_free_left code act _ _ hactOne _ _ rfl,
      topCL_comp_free_right code act (inPC T X ws) (outPC T X ws) hact1 hactOne _ _
        (occFree_legChain lg pE 1 Zw hpiece) (by simp only [outPC, outLettersC, hkro, hoLC])]
    rw [EvenProg.topCL_take code act _ _ (.occ kr) _ _ ρ (le_refl _)]
    simp [topCL, nVars, CExpr.varKinds]
  -- the private leaf
  have hpriv : topCL code act (inPC T X' ws') (outPC T X' ws') (decoderLeafC kd pV pw pe pa l p₁ p₀) y' ρ =
      ((y'.head?).bind (Expr.decodePerm code)).getD 1 := by
    unfold decoderLeafC decoderExpr
    rw [topCL_comp_free_right code act (inPC T X' ws') (outPC T X' ws') hact1 hactOne _ _ rfl (by
        simp only [outPC, outLettersC, hpV, hpa, hpw, hpe, hp₀, hkdo, List.dropLast_concat, wordPerm_append,
          wordPerm_cons, wordPerm_nil, hσv, hσa, one_mul, mul_one, List.append_nil]),
      EvenProg.topCL_take code act _ _ _ _ _ ρ (le_refl _),
      topCL_tensor_free_left code act (inPC T X' ws') (outPC T X' ws') hact1 hactOne _ _ rfl rfl,
      topCL_tensor_free_right code act (inPC T X' ws') (outPC T X' ws') hactOne _ _ rfl,
      EvenProg.topCL_take code act _ _ _ _ _ _ (le_refl _),
      topCL_comp_free_right code act (inPC T X' ws') (outPC T X' ws') hact1 hactOne _ _ rfl (by
        simp only [outPC, outLettersC, hpV, hpa, hpw, hpe, hkdo, List.dropLast_concat, wordPerm_append,
          wordPerm_cons, wordPerm_nil, hσv, hσa, one_mul, mul_one, List.append_nil]),
      EvenProg.topCL_take code act _ _ _ _ _ _ (le_refl _),
      topCL_tensor_free_right code act (inPC T X' ws') (outPC T X' ws') hactOne _ _ rfl,
      EvenProg.topCL_take code act _ _ _ _ _ _ (le_refl _),
      topCL_comp_free_left code act _ _ hactOne _ _ rfl,
      topCL_comp_free_right code act (inPC T X' ws') (outPC T X' ws') hact1 hactOne _ _ rfl (by
        simp only [outPC, outLettersC, hpa, hkdo, List.dropLast_concat]),
      EvenProg.topCL_take code act _ _ (.occ kd) _ _ _ (le_refl _)]
    have z : nVars (CExpr.select (S := R₀.signature) (R₀.signature.input kd)) = 0 := by
      simp [nVars, CExpr.varKinds, hkdi]
    have z2 : nVars (CExpr.identity (S := R₀.signature) pV) = 0 := by simp [nVars, CExpr.varKinds]
    rw [z, z2, List.drop_zero, List.drop_zero]
    simp [topCL]
  rw [hpub, hpriv, List.head?_eq_getElem?, List.head?_eq_getElem?, h0]

end Nodes

end SymPlGH.Paper.Section14Record
