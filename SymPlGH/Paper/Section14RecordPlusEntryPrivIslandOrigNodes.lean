module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandOrigTree
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandTopCLNodes

/-!
# The origins at the crossing node and at the leaf (Section 14.10; proof of Lemma 14.23)

* **The crossing node** (`origRel_strip`): at the crossing of the colour wire with the string `Y` after the cup of `Y`
  and at the enlarged strip, the letters of `Y` have turn slots as origins (a turn slot of the crossing, a slot of the
  strip table), framed by the move of the identity of `Y` by the top label of the tree beside it, which is the same on
  both sides; the letters of `Yᵛ` have the slots of the cup and of the strip table, unframed; the letters of the trees
  keep their corresponding origins.
* **The leaf** (`origRel_leaf`): at a listed readout and the enlarged leaf of its decoder, a letter read by a leg of the
  readout has its variable as origin, and the same letter of the leaf has the variable of the decoder reading it, whose
  source is that variable; both unframed.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

namespace FOrig

@[simp] theorem getD_map_throughF (A l : List FOrig) (k : ℕ) :
    (l.map (through A)).getD k dflt = through A (l.getD k dflt) := getD_map' _ (through_dflt A) l k

@[simp] theorem getD_map_move (M : ℕ → Equiv.Perm ℕ) (l : List FOrig) (k : ℕ) :
    (l.map (move M)).getD k dflt = move M (l.getD k dflt) := getD_map' _ (move_dflt M) l k

@[simp] theorem getD_map_shiftInpF (n : ℕ) (l : List FOrig) (k : ℕ) :
    (l.map (shiftInp n)).getD k dflt = shiftInp n (l.getD k dflt) := getD_map' _ (shiftInp_dflt n) l k

theorem getD_map_plain_inp (n k : ℕ) (hk : k < n) :
    ((List.range n).map fun j => plain (.inp j)).getD k dflt = (.inp k, 1) := by
  simp [List.getD_eq_getElem?_getD, hk, plain]

theorem getD_map_plain_turn (n tb k : ℕ) (hk : k < n) :
    ((List.range n).map fun i => plain (.turn (tb + i))).getD k dflt = (.turn (tb + k), 1) := by
  simp [List.getD_eq_getElem?_getD, hk, plain]

theorem getD_map_plain_var (n vb k : ℕ) (hk : k < n) :
    ((List.range n).map fun j => plain (.var (vb + j))).getD k dflt = (.var (vb + k), 1) := by
  simp [List.getD_eq_getElem?_getD, hk, plain]

theorem through_inpF (A : List FOrig) (j : ℕ) (π : Equiv.Perm ℕ) (x : FOrig) (h : A.getD j dflt = x) :
    through A (.inp j, π) = (x.1, π * x.2) := by
  subst h; rfl

theorem getD_table (tabO : List PosSrc) (tb k : ℕ) :
    (tabO.map fun o => plain (PosSrc.shiftTurn tb o)).getD k dflt =
      plain (PosSrc.shiftTurn tb (tabO.getD k .occOut)) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases tabO[k]? <;> rfl

end FOrig

section Corr

variable {d : ℕ}

theorem OCorr.notInp_left {y y' : List (Fin d)} {o o' : FOrig} (h : OCorr y y' o o') : FOrig.NotInpO o := by
  rcases h with ⟨h, -⟩ | ⟨_, _, _, h, -⟩ | ⟨_, _, h, -⟩ <;> intro j hj <;> rw [hj] at h <;> cases h

theorem OCorr.of_turn {y y' : List (Fin d)} {o o' : FOrig} {i i' : ℕ} {π : Equiv.Perm ℕ}
    (h : o = (.turn i, π)) (h' : o' = (.turn i', π)) : OCorr y y' o o' := by
  subst h h'
  exact Or.inr (Or.inr ⟨i, i', rfl, rfl, rfl⟩)

theorem OCorr.through_left {y y' : List (Fin d)} {o o' : FOrig} (h : OCorr y y' o o') (A : List FOrig) :
    OCorr y y' (FOrig.through A o) o' := by
  rw [FOrig.through_notInpO h.notInp_left]; exact h

end Corr

section Nodes

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {X X' : CompressedExpansion R₀.signature} {ws ws' : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCup' : ∀ a : Letter, OExpr R₀.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)]}
  {tabOrig tabOrig' : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc}
  {tabSteps tabSteps' : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc)}
  {fc : Fin R₀.signature.coupons → Bool} {c₁ : Fin d}

variable (hact1 : ∀ g, act 1 g = g) (hactOne : ∀ t, act t 1 = 1)

theorem nVars_identity' (q : ℕ × Bool) : nVars (CExpr.identity (S := R₀.signature) q) = 0 := by
  simp [nVars, CExpr.varKinds]

theorem nVars_cup' (q : ℕ × Bool) : nVars (CExpr.cup (S := R₀.signature) q) = 0 := by
  simp [nVars, CExpr.varKinds]

include hact1 hactOne in
/-- **The crossing node**: the crossing of the colour wire with the string `Y` after the cup of `Y`, followed by a
tree between the identities of `Y` and `Yd`, and the enlarged strip followed by an enlarged tree between the
identities of the words `w₀` and `w₁` of the same letters, have corresponding origins when the trees have, the
letters of `Y` of the crossing having turn slots as origins and the far letters of the strip table too. -/
theorem origRel_strip (hTV : ∀ l s t, ∀ o ∈ tabOrig l s t, ∀ i, o ≠ .var i)
    (hTV' : ∀ l s t, ∀ o ∈ tabOrig' l s t, ∀ i, o ≠ .var i) {cj e : CExpr R₀.signature} (CR : CExpr R₀.signature) (hCR : cexprNoVars CR = true)
    (cA Y Yd : ℕ × Bool) (l : ℕ) (pl w₂ w₀ w₁ : ℕ × Bool)
    (hinP : inPC T X ws (.tensor (.identity cA) (.cup Y)) = 1) (hinQ : inPC T X' ws' (.table l pl w₂) = 1)
    (hw₀ : (portWordAt ws' w₀).map X'.letterOf = (portWordAt ws Y).map X.letterOf)
    (hw₁ : (portWordAt ws' w₁).map X'.letterOf = (portWordAt ws Yd).map X.letterOf)
    (hYd : (portWordAt ws Yd).length = (portWordAt ws Y).length)
    (hCRo : ∀ (ρ : H) (vb tb : ℕ) (y : List (Fin d)), ∀ k < (portWordAt ws Y).length, ∃ i,
      (outFlowL T code act (inPC T X ws) (outPC T X ws) X ws letterCup tabOrig ρ CR vb tb y).getD k FOrig.dflt =
        (.turn i, 1))
    (hCRl : (outLettersC X ws CR).length = (portWordAt ws Y).length + inLen ws cj)
    (hCRi : inLen ws CR = (portWordAt ws cA).length + (portWordAt ws Y).length)
    (hQt : (∃ en, X'.table l (portWordAt ws' pl) (portWordAt ws' w₂) = some en) →
      ∀ k < (portWordAt ws' w₀).length, ∃ i, (tabOrig' l pl w₂).getD k .occOut = .turn i)
    (hQt' : (∃ en, X'.table l (portWordAt ws' pl) (portWordAt ws' w₂) = some en) →
      ∀ j < (portWordAt ws' w₁).length, ∃ i,
      (tabOrig' l pl w₂).getD (j + inLen ws' e + (portWordAt ws' w₀).length) .occOut = .turn i)
    (h : OrigRel T code act X X' ws ws' letterCup letterCup' tabOrig tabOrig' tabSteps tabSteps' fc c₁ cj e) :
    OrigRel T code act X X' ws ws' letterCup letterCup' tabOrig tabOrig' tabSteps tabSteps' fc c₁
      (.comp (.tensor (.identity cA) (.cup Y)) (.comp (.tensor CR (.identity Yd))
        (.tensor (.identity Y) (.tensor cj (.identity Yd)))))
      (.comp (.table l pl w₂) (.tensor (.identity w₀) (.tensor e (.identity w₁)))) := by
  refine ⟨topRel_strip hact1 hactOne CR hCR cA Y Yd l pl w₂ w₀ w₁ hinP hinQ hw₀ hw₁ h.1, ?_⟩
  obtain ⟨⟨hi, hi', ho, hls, hlf, hbd, hrd, H₀⟩, HO⟩ := h
  intro hTS hTS' hTE y y' hy hy' hok hsrc ρ k hk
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
  have nCR := nVars_of_cexprNoVars CR hCR
  have nP : nVars (CExpr.comp (.tensor (.identity cA) (.cup Y)) (.comp (.tensor CR (.identity Yd))
      (.tensor (.identity Y) (.tensor cj (.identity Yd))))) = nVars cj := by
    simp [EvenProg.nVars_comp, EvenProg.nVars_tensor, nCR, nVars, CExpr.varKinds]
  have nQ : nVars (CExpr.comp (.table l pl w₂) (.tensor (.identity w₀) (.tensor e (.identity w₁)))) = nVars e := by
    simp [EvenProg.nVars_comp, EvenProg.nVars_tensor, nVars, CExpr.varKinds]
  rw [hS] at hok hsrc
  rw [nP] at hy
  rw [nQ] at hy'
  have hTj := hTS.2.2.2.1
  have hTe := hTS'.2.2.1
  have hTCR := hTS.2.1.1
  have lw₀ : (portWordAt ws' w₀).length = (portWordAt ws Y).length := by
    have := congrArg List.length hw₀; simpa using this
  have lw₁ : (portWordAt ws' w₁).length = (portWordAt ws Yd).length := by
    have := congrArg List.length hw₁; simpa using this
  have lcj : ∀ (ρ' : H) (vb tb : ℕ), (outFlowL T code act (inPC T X ws) (outPC T X ws) X ws letterCup tabOrig ρ' cj
      vb tb y).length = (outLettersC X ws cj).length := fun ρ' vb tb => length_outFlowL ρ' cj vb tb y hTj
  have le : ∀ (ρ' : H) (vb tb : ℕ), (outFlowL T code act (inPC T X' ws') (outPC T X' ws') X' ws' letterCup' tabOrig'
      ρ' e vb tb y').length = (outLettersC X' ws' e).length := fun ρ' vb tb => length_outFlowL ρ' e vb tb y' hTe
  have lCR : ∀ (ρ' : H) (vb tb : ℕ), (outFlowL T code act (inPC T X ws) (outPC T X ws) X ws letterCup tabOrig ρ' CR
      vb tb y).length = (outLettersC X ws CR).length := fun ρ' vb tb => length_outFlowL ρ' CR vb tb y hTCR
  simp only [outLettersC, List.length_append, List.length_map] at hk
  simp only [outFlowL, FOrig.getD_map_throughF]
  by_cases hkY : k < (portWordAt ws Y).length
  · -- a letter of `Y`
    rw [FOrig.getD_appendO_left _ _ (by simpa using hkY), FOrig.getD_appendO_left _ _ (by simpa [lw₀] using hkY),
      FOrig.getD_map_move, FOrig.getD_map_move, FOrig.getD_map_plain_inp _ _ hkY,
      FOrig.getD_map_plain_inp _ _ (by omega)]
    simp only [FOrig.move, FOrig.through]
    rw [FOrig.getD_appendO_left _ _ (by rw [List.length_map, lCR, hCRl]; omega), FOrig.getD_map_move, FOrig.getD_table]
    obtain ⟨i, hci⟩ := hCRo (permLift (outPC T X ws (.identity Yd)) ρ) _ _ y k hkY
    obtain ⟨i', hti⟩ := hQt hTE.1 k (by omega)
    rw [hci, hti]
    refine Or.inr (Or.inr ⟨i, _, rfl, rfl, ?_⟩)
    simp only [FOrig.move, FOrig.plain, PosSrc.shiftTurn, FOrig.through, one_mul, mul_one]
    -- the moves of the identities of `Y` and `w₀`
    simp only [armMove, nVars_identity', nVars_table, nVars_cup', EvenProg.nVars_tensor, nCR, Nat.add_zero,
      Nat.zero_add, List.drop_zero]
    have htop : topCL code act (inPC T X' ws') (outPC T X' ws') (.tensor e (.identity w₁)) (y'.take (nVars e))
        ρ = topCL code act (inPC T X ws) (outPC T X ws) (.tensor cj (.identity Yd)) (y.take (nVars cj)) ρ := by
      rw [topCL_tensor_free_right code act (inPC T X ws) (outPC T X ws) hactOne _ _ rfl,
        topCL_tensor_free_right code act (inPC T X' ws') (outPC T X' ws') hactOne _ _ rfl,
        List.take_take, List.take_take, Nat.min_self, Nat.min_self, List.take_of_length_le (by omega),
        List.take_of_length_le (by omega)]
      have e1 : outPC T X' ws' (.identity w₁) = outPC T X ws (.identity Yd) := by
        simp only [outPC, outLettersC, hw₁]
      rw [e1]
      exact H₀ y y' hy hy' hok hsrc _
    have hin : inLettersC X' ws' (.identity w₀) = inLettersC X ws (.identity Y) := by
      simp only [inLettersC, hw₀]
    have hinp : inPC T X' ws' (.identity w₀) = inPC T X ws (.identity Y) := by simp only [inPC, hin]
    have hout : outPC T X' ws' (.tensor e (.identity w₁)) = outPC T X ws (.tensor cj (.identity Yd)) := by
      simp only [outPC, outLettersC, ho, hw₁]
    rw [htop, hin, hinp, hout]
  by_cases hkC : k < (portWordAt ws Y).length + (outLettersC X ws cj).length
  · -- a letter of the tree
    rw [FOrig.getD_appendO_right _ _ (by simpa using hkY), FOrig.getD_appendO_right _ _ (by simpa [lw₀] using hkY)]
    simp only [List.length_map, List.length_range, FOrig.getD_map_shiftInpF]
    rw [lw₀, FOrig.getD_appendO_left _ _ (by rw [List.length_map, lcj]; omega),
      FOrig.getD_appendO_left _ _ (by rw [List.length_map, le, ho]; omega), FOrig.getD_map_move,
      FOrig.getD_map_move]
    refine OCorr.through_left (OCorr.through (OCorr.shiftInp (OCorr.move ?_ _ _) _ _) _ _) _
    simp only [nVars_identity', nVars_cup', EvenProg.nVars_tensor, nCR, nVars_table, Nat.add_zero, Nat.zero_add]
    have e1 : outPC T X' ws' (.identity w₁) = outPC T X ws (.identity Yd) := by
      simp only [outPC, outLettersC, hw₁]
    rw [outFlowL_getD_norm hTV cj _ 0 _ y y (by rw [List.drop_zero, List.take_of_length_le (by omega)]),
      outFlowL_getD_norm hTV' e _ 0 _ y' y' (by rw [List.drop_zero, List.take_of_length_le (by omega)]), e1]
    exact OCorr.shiftVT (HO hTj hTe hTE.2.2.1 y y' hy hy' hok hsrc _ _ (by omega)) _ _ _ _
      (fun i v h => by rwa [Nat.zero_add]) (fun i v h => by rwa [Nat.zero_add])
  · -- a letter of `Yᵛ`
    have hj : k - ((portWordAt ws Y).length + (outLettersC X ws cj).length) < (portWordAt ws Yd).length := by omega
    rw [FOrig.getD_appendO_right _ _ (by simpa using hkY), FOrig.getD_appendO_right _ _ (by simpa [lw₀] using hkY)]
    simp only [List.length_map, List.length_range, FOrig.getD_map_shiftInpF]
    rw [lw₀, FOrig.getD_appendO_right _ _ (by rw [List.length_map, lcj]; omega),
      FOrig.getD_appendO_right _ _ (by rw [List.length_map, le, ho]; omega), FOrig.getD_map_shiftInpF,
      FOrig.getD_map_shiftInpF, List.length_map, List.length_map, lcj, le, ho, Nat.sub_sub,
      FOrig.getD_map_plain_inp _ _ hj, FOrig.getD_map_plain_inp _ _ (by omega)]
    simp only [FOrig.shiftInp, PosSrc.shiftInp]
    obtain ⟨i', hti⟩ := hQt' hTE.1 _ (by rw [lw₁]; exact hj)
    rw [lw₀] at hti
    refine OCorr.of_turn (π := 1) (i := 0 + nTurns X ws letterCup (.identity cA) +
      (k - ((portWordAt ws Y).length + (outLettersC X ws cj).length) + (portWordAt ws Y).length)) (i' := 0 + i') ?_ ?_
    · rw [FOrig.through_inpF _ _ _ (.inp
        (k - ((portWordAt ws Y).length + (outLettersC X ws cj).length) + inLen ws CR), 1) (by
          rw [show inLen ws (CExpr.identity Y) = (portWordAt ws Y).length from rfl,
            FOrig.getD_appendO_right _ _ (by rw [List.length_map, lCR, hCRl]; omega), FOrig.getD_map_shiftInpF,
            List.length_map, lCR, hCRl, show k - ((portWordAt ws Y).length + (outLettersC X ws cj).length) +
              inLen ws cj + (portWordAt ws Y).length - ((portWordAt ws Y).length + inLen ws cj) =
              k - ((portWordAt ws Y).length + (outLettersC X ws cj).length) by omega,
            FOrig.getD_map_plain_inp _ _ hj]
          rfl)]
      rw [FOrig.through_inpF _ _ _ (.turn (0 + nTurns X ws letterCup (.identity cA) +
        (k - ((portWordAt ws Y).length + (outLettersC X ws cj).length) + (portWordAt ws Y).length)), 1) (by
          rw [FOrig.getD_appendO_right _ _ (by simp [hCRi]; omega), FOrig.getD_map_shiftInpF, List.length_map,
            List.length_map, List.length_range, hCRi, show k - ((portWordAt ws Y).length +
              (outLettersC X ws cj).length) + ((portWordAt ws cA).length + (portWordAt ws Y).length) -
              (portWordAt ws cA).length =
              k - ((portWordAt ws Y).length + (outLettersC X ws cj).length) + (portWordAt ws Y).length by omega,
            FOrig.getD_map_plain_turn _ _ _ (by omega)]
          rfl)]
      simp
    · rw [show inLen ws' (CExpr.identity w₀) = (portWordAt ws Y).length from lw₀,
        FOrig.through_inpF _ _ _ _ (by rw [FOrig.getD_table, hti])]
      simp [FOrig.plain, PosSrc.shiftTurn]

/-- **The framed origins of a chain of legs**: the letter `k` read by a leg has the variable of the leg, its source in
the chain, unframed; a letter on an identity leg has an input letter as origin. -/
theorem outFlowL_legChain (lg : ℕ → Letter → CExpr R₀.signature) (pE : ℕ × Bool) (ρ : H) (z : List (Fin d)) :
    ∀ (w : Word), (∀ o a', a' ∈ w → legPiece (lg o a') = true) →
      (∀ o a', a' ∈ w → (outLettersC X ws (lg o a')).length = 1) →
      (∀ o a', a' ∈ w → nVars (lg o a') = if isReadLeg (lg o a') then 1 else 0) → ∀ (o vb tb k : ℕ), k < w.length →
      ((chainFlags (legChain lg (.identity pE) o w)).getD k false = true → ∃ c,
        (chainSrc (legChain lg (.identity pE) o w))[k]? = some (some c) ∧
        (outFlowL T code act (inPC T X ws) (outPC T X ws) X ws letterCup tabOrig ρ (legChain lg (.identity pE) o w)
          vb tb z).getD k FOrig.dflt = (.var (vb + c), 1)) ∧
      ((chainFlags (legChain lg (.identity pE) o w)).getD k false = false → ∃ (j : ℕ) (π : Equiv.Perm ℕ),
        (outFlowL T code act (inPC T X ws) (outPC T X ws) X ws letterCup tabOrig ρ (legChain lg (.identity pE) o w)
          vb tb z).getD k FOrig.dflt = (.inp j, π))
  | [], _, _, _, _, _, _, _, hk => absurd hk (by simp)
  | a :: rest, hpiece, hlgL, hlgN, o, vb, tb, k, hk => by
      have hl := hlgL o a List.mem_cons_self
      have hn := hlgN o a List.mem_cons_self
      have hp := hpiece o a List.mem_cons_self
      have hl1 : (outFlowL T code act (inPC T X ws) (outPC T X ws) X ws letterCup tabOrig
          (permLift (outPC T X ws (legChain lg (.identity pE) (o + 1) rest)) ρ) (lg o a) vb tb z).length = 1 := by
        revert hl hp
        cases lg o a <;> simp [legPiece, outFlowL, outLettersC]
      cases k with
      | zero =>
          simp only [legChain, outFlowL, chainFlags, chainSrc, List.getD_cons_zero]
          rw [FOrig.getD_appendO_left _ _ (by rw [List.length_map, hl1]; omega), FOrig.getD_map_move]
          revert hl hn hp
          cases hc : lg o a with
          | read b =>
              intro _ _ _
              refine ⟨fun _ => ⟨0, by simp [isReadLeg], ?_⟩, fun h => by simp [isReadLeg] at h⟩
              simp [outFlowL, FOrig.plain, FOrig.move]
          | select ls =>
              intro hl _ _
              refine ⟨fun _ => ⟨0, by simp [isReadLeg], ?_⟩, fun h => by simp [isReadLeg] at h⟩
              simp only [outLettersC] at hl
              simp [outFlowL, FOrig.plain, FOrig.move, List.getD_eq_getElem?_getD, hl]
          | identity q =>
              intro hl _ _
              refine ⟨fun h => by simp [isReadLeg] at h, fun _ => ?_⟩
              simp only [outLettersC, List.length_map] at hl
              simp [outFlowL, FOrig.plain, FOrig.move, List.getD_eq_getElem?_getD, hl]
          | _ => intro _ _ hp; simp [legPiece] at hp
      | succ k =>
          have ih := outFlowL_legChain lg pE ρ z rest (fun o a' h => hpiece o a' (List.mem_cons_of_mem _ h))
            (fun o a' h => hlgL o a' (List.mem_cons_of_mem _ h)) (fun o a' h => hlgN o a' (List.mem_cons_of_mem _ h))
            (o + 1) (vb + nVars (lg o a))
            (tb + nTurns X ws letterCup (lg o a)) k (by simp at hk; omega)
          simp only [legChain, outFlowL, chainFlags, chainSrc, List.getD_cons_succ]
          rw [FOrig.getD_appendO_right _ _ (by rw [List.length_map, hl1]; omega), FOrig.getD_map_shiftInpF,
            List.length_map, hl1, show k + 1 - 1 = k by omega]
          obtain ⟨ih1, ih2⟩ := ih
          refine ⟨fun h => ?_, fun h => ?_⟩
          · obtain ⟨c, hc, hx⟩ := ih1 h
            rw [hx]
            by_cases hr : isReadLeg (lg o a) = true
            · refine ⟨c + 1, by simp [hr, shiftSrc, hc], ?_⟩
              rw [hn, if_pos hr]
              simp [FOrig.shiftInp, PosSrc.shiftInp]; omega
            · refine ⟨c, by simp [hr, hc], ?_⟩
              rw [hn, if_neg hr]
              simp [FOrig.shiftInp, PosSrc.shiftInp]
          · obtain ⟨j, π, hx⟩ := ih2 h
            rw [hx]
            exact ⟨_, _, rfl⟩

include hact1 hactOne in
/-- **The leaf**: a listed readout with no absorbed crossing and the enlarged leaf of its decoder have corresponding
origins: a letter read by a leg has its variable, and the decoder reads it at the variable whose source that is; a
letter on an identity leg is an output of the readout, and the decoder reads it at an unframed variable. -/
theorem origRel_leaf (lg : ℕ → Letter → CExpr R₀.signature) (Zw : Word) (kr kd : Fin R₀.signature.coupons)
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
    (hp₀ : (portWordAt ws' p₀).map X'.letterOf = Zw.map X.letterOf)
    (hQl : (∃ en, X'.table l (portWordAt ws' p₁) (portWordAt ws' p₀) = some en) →
      ∀ k < Zw.length, (tabOrig' l p₁ p₀).getD k .occOut = .inp (k + 1)) :
    OrigRel T code act X X' ws ws' letterCup letterCup' tabOrig tabOrig' tabSteps tabSteps' fc c₁
      (readoutLeafC pA pE kr lg Zw) (decoderLeafC kd pV pw pe pa l p₁ p₀) := by
  refine ⟨topRel_leaf hact1 hactOne lg Zw kr kd pA pE pV pw pe p₁ p₀ pa l aV a hσv hσa hpA hpE hpiece hlgL hlgN hkro
    hfr hpV hpa hpw hpe hkdi hkdo hp₀, ?_⟩
  intro hTS hTS' hTE y y' hy hy' hok hsrc ρ k hk
  have hZs : ((R₀.signature.output kd).dropLast).length = Zw.length := by rw [hkdo]; simp
  have hS := islandSites_leaf fc c₁ pA pE kr kd lg Zw pV pw pe pa l p₁ p₀ hpiece hfr hZs
  have nLC := nVars_legChain lg pE 1 Zw hlgN
  have hoLC := outLettersC_legChain lg pE hpE 1 Zw hlgL
  have nF : nVars (readoutLeafC pA pE kr lg Zw) = 1 + (chainFlags (legChain lg (.identity pE) 1 Zw)).count true := by
    simp only [readoutLeafC, EvenProg.nVars_comp, EvenProg.nVars_tensor, nLC]
    simp [nVars, CExpr.varKinds]
  have nE : nVars (decoderLeafC (S := R₀.signature) kd pV pw pe pa l p₁ p₀) = 1 + Zw.length := by
    simp only [decoderLeafC, decoderExpr, EvenProg.nVars_comp, EvenProg.nVars_tensor]
    simp [nVars, CExpr.varKinds, hkdi, hkdo]
  rw [hS] at hsrc
  rw [nF] at hy
  rw [nE] at hy'
  have hkZ : k < Zw.length := by
    simp only [readoutLeafC, outLettersC, hoLC, List.length_map] at hk; exact hk
  have lpV : (portWordAt ws' pV).length = 1 := by simpa using congrArg List.length hpV
  have lpw : (portWordAt ws' pw).length = Zw.length := by simpa using congrArg List.length hpw
  have lpe : (portWordAt ws' pe).length = 0 := by simpa using congrArg List.length hpe
  have lpa : (portWordAt ws' (pa, false)).length = 1 := by simpa using congrArg List.length hpa
  -- the private origin: the variable of the decoder reading the letter
  have hpriv : (outFlowL T code act (inPC T X' ws') (outPC T X' ws') X' ws' letterCup' tabOrig' ρ
      (decoderLeafC kd pV pw pe pa l p₁ p₀) 0 0 y').getD k FOrig.dflt = (.var (1 + k), 1) := by
    simp only [decoderLeafC, decoderExpr, outFlowL, FOrig.getD_map_throughF, FOrig.getD_table, hQl hTE.2 k hkZ]
    rw [show ∀ tb, FOrig.plain (PosSrc.shiftTurn tb (.inp (k + 1))) = (.inp (k + 1), 1) from fun _ => rfl]
    rw [FOrig.through_inpF _ _ _ (.var (1 + k), 1) ?_]
    · simp
    rw [FOrig.getD_appendO_right _ _ (by simp [lpV])]
    simp only [List.length_map, List.length_range, lpV, FOrig.getD_map_shiftInpF, Nat.add_sub_cancel]
    rw [FOrig.getD_appendO_left _ _ (by simp [lpw, lpe]; omega)]
    simp only [FOrig.getD_map_move, FOrig.getD_map_throughF]
    rw [FOrig.getD_appendO_left _ _ (by simp [lpw]; omega), FOrig.getD_map_move,
      FOrig.getD_map_plain_inp _ _ (by omega)]
    simp only [FOrig.move]
    rw [FOrig.through_inpF _ _ _ (.var (1 + k), 1) ?_]
    · rw [armMove_occFree T code act _ _ X' ws' hactOne _ _ rfl]
      simp [FOrig.shiftInp, PosSrc.shiftInp]
    rw [FOrig.getD_appendO_left _ _ (by simp [hZs, lpa]; omega)]
    simp only [FOrig.getD_map_move, FOrig.getD_map_throughF]
    rw [FOrig.getD_appendO_left _ _ (by simp [hZs]; omega), FOrig.getD_map_move,
      FOrig.getD_map_plain_var _ _ _ (by omega)]
    simp [FOrig.move, FOrig.through, nVars, CExpr.varKinds, hkdi, Nat.add_comm]
  rw [hpriv]
  -- the public origin: the variable of the leg, or an output of the readout
  have L := outFlowL_legChain (T := T) (code := code) (act := act) (letterCup := letterCup) (tabOrig := tabOrig)
    lg pE ρ y Zw hpiece
    (fun o a' h => by rw [hlgL o a' h]; rfl) hlgN 1
    (0 + nVars (CExpr.tensor (S := R₀.signature) (.identity pA) (.identity pE)) + nVars (CExpr.occ (S := R₀.signature) kr))
    (0 + nTurns X ws letterCup (.tensor (.identity pA) (.identity pE)) + nTurns X ws letterCup (.occ kr)) k hkZ
  simp only [readoutLeafC, outFlowL, FOrig.getD_map_throughF]
  cases hf : (chainFlags (legChain lg (.identity pE) 1 Zw)).getD k false with
  | true =>
      obtain ⟨c, hc, hx⟩ := L.1 hf
      rw [hx]
      have hcl : c < (chainFlags (legChain lg (.identity pE) 1 Zw)).count true := by
        rw [chainSrc_eq_flagSources] at hc
        exact flagSources_bound _ _ (List.mem_of_getElem? hc) c rfl
      have h1 := hsrc (k + 1) (c + 1) (by
        simp only [List.getElem?_cons_succ, shiftSrc, List.getElem?_map, hc]; rfl)
      obtain ⟨v, hv⟩ : ∃ v, y[c + 1]? = some v := ⟨y[c + 1]'(by omega), List.getElem?_eq_getElem _⟩
      refine Or.inr (Or.inl ⟨c + 1, 1 + k, v, ?_, rfl, hv, by rw [Nat.add_comm, h1, hv], rfl⟩)
      simp [FOrig.through, nVars, CExpr.varKinds, Nat.add_comm]
  | false =>
      obtain ⟨j, π, hx⟩ := L.2 hf
      rw [hx]
      have h0 := fst_through_inp_occ (List.replicate (R₀.signature.output kr).length FOrig.dflt)
        (fun o ho => by rw [(List.mem_replicate.mp ho).2]; rfl) j π
      refine Or.inl ⟨?_, 1 + k, rfl⟩
      rw [FOrig.through_notInpO (fun j' hj' => by rw [h0] at hj'; cases hj')]
      exact h0


end Nodes

end SymPlGH.Paper.Section14Record
