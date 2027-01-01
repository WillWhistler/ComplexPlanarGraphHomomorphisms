module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandOrigTurnAlg

/-!
# The origins of a tree and of its enlarged tree with their turn slots (Section 14.10; proof of Lemma 14.23)

A tree of a detached tree in `D⁺` and an enlarged tree of its island core **have corresponding origins with their turn
slots** (`OrigRelT`) under an agreement `TA` of their turn tuples when they have the same top labels and, at every
pair of tuples matched on the island sites and every pair of turn tuples in agreement, the framed origin of every
output letter of the tree corresponds to that of the enlarged tree, corresponding turn slots carrying one value
(`OCorrR` at `TurnEq`). The relation passes through the product node, the agreement of the product being that of its
two arms on their turn slots (`origRelT_prod`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

section Bound

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr R₀.signature → H} {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc} {tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc)}

/-- **A turn origin of a node is a turn slot of the node**, when its tables have their shape. -/
theorem outFlowL_turn_bound :
    ∀ (c : CExpr R₀.signature) (ρ : H) (vb tb : ℕ) (y : List (Fin d)), TablesShape X ws letterCup tabOrig tabSteps c →
      ∀ o ∈ outFlowL T code act inProgram outP X ws letterCup tabOrig ρ c vb tb y, ∀ i, o.1 = .turn i →
        tb ≤ i ∧ i < tb + nTurns X ws letterCup c
  | .occ k, _, _, _, _, _, o, ho, i, hi => by
      simp only [outFlowL, List.mem_replicate] at ho
      rw [ho.2] at hi; cases hi
  | .read _, _, _, _, _, _, o, ho, i, hi => by
      simp only [outFlowL, List.mem_singleton] at ho
      subst ho; cases hi
  | .select ls, _, vb, _, _, _, o, ho, i, hi => by
      simp only [outFlowL, List.mem_map, List.mem_range] at ho
      obtain ⟨j, hj, rfl⟩ := ho
      cases hi
  | .identity _, _, _, _, _, _, o, ho, i, hi => by
      simp only [outFlowL, List.mem_map, List.mem_range] at ho
      obtain ⟨j, -, rfl⟩ := ho
      cases hi
  | .cup q, _, _, tb, _, _, o, ho, i, hi => by
      simp only [outFlowL, List.mem_map, List.mem_range] at ho
      obtain ⟨j, hj, rfl⟩ := ho
      simp only [FOrig.plain, PosSrc.turn.injEq] at hi
      subst hi
      rw [SymPlGH.Evaluation.Odd.Record.nTurns_cup]
      omega
  | .cap _, _, _, _, _, _, o, ho, _, _ => by simp [outFlowL] at ho
  | .table l s t, _, _, tb, _, hT, o, ho, i, hi => by
      simp only [outFlowL, List.mem_map] at ho
      obtain ⟨o₀, ho₀, rfl⟩ := ho
      have hok := hT.2.1 o₀ ho₀
      cases o₀ with
      | turn i₀ =>
          simp only [FOrig.plain, PosSrc.shiftTurn, PosSrc.turn.injEq] at hi
          subst hi
          simp only [TabSrcOK] at hok
          omega
      | var _ => cases hi
      | inp _ => cases hi
      | occOut => cases hi
  | .comp f g, ρ, vb, tb, y, hT, o, ho, i, hi => by
      simp only [outFlowL, List.mem_map] at ho
      obtain ⟨o₀, ho₀, rfl⟩ := ho
      rw [SymPlGH.Evaluation.Odd.Record.nTurns_comp]
      obtain ⟨o₀, π⟩ := o₀
      cases o₀ with
      | inp j =>
          simp only [FOrig.through] at hi
          by_cases hj : j < (outFlowL T code act inProgram outP X ws letterCup tabOrig ρ f vb tb y).length
          · rw [List.getD_eq_getElem _ _ hj] at hi
            have := outFlowL_turn_bound f ρ vb tb y hT.1 _ (List.getElem_mem hj) i hi
            omega
          · rw [List.getD_eq_default _ _ (by omega)] at hi; cases hi
      | turn i₀ =>
          simp only [FOrig.through] at hi
          have := outFlowL_turn_bound g ρ _ _ y hT.2 _ ho₀ i hi
          omega
      | var _ => cases hi
      | occOut => cases hi
  | .tensor f g, ρ, vb, tb, y, hT, o, ho, i, hi => by
      simp only [outFlowL, List.mem_append, List.mem_map] at ho
      rw [SymPlGH.Evaluation.Odd.Record.nTurns_tensor]
      rcases ho with ⟨o₀, ho₀, rfl⟩ | ⟨o₀, ho₀, rfl⟩
      · rw [FOrig.fst_move] at hi
        have := outFlowL_turn_bound f _ vb tb y hT.1 _ ho₀ i hi
        omega
      · obtain ⟨o₀, π⟩ := o₀
        cases o₀ with
        | turn i₀ =>
            have := outFlowL_turn_bound g ρ _ _ y hT.2 _ ho₀ i hi
            omega
        | inp _ => cases hi
        | var _ => cases hi
        | occOut => cases hi

/-- **A turn origin of a node read from `0` is a slot of a turn tuple of the node.** -/
theorem outFlowL_getD_turn (c : CExpr R₀.signature) (hT : TablesShape X ws letterCup tabOrig tabSteps c) (ρ : H)
    (vb : ℕ) (z t : List (Fin d)) (ht : t.length = nTurns X ws letterCup c) (k i : ℕ)
    (h : ((outFlowL T code act inProgram outP X ws letterCup tabOrig ρ c vb 0 z).getD k FOrig.dflt).1 = .turn i) :
    ∃ v, t[i]? = some v := by
  by_cases hk : k < (outFlowL T code act inProgram outP X ws letterCup tabOrig ρ c vb 0 z).length
  · rw [List.getD_eq_getElem _ _ hk] at h
    have := outFlowL_turn_bound c ρ vb 0 z hT _ (List.getElem_mem hk) i h
    exact ⟨t[i]'(by omega), List.getElem?_eq_getElem _⟩
  · rw [List.getD_eq_default _ _ (by omega)] at h; cases h

end Bound

section Agree

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} {d : ℕ}

/-- **The agreement of a product** of two pairs with the agreements `TAa`, `TAb`: each on its slices of the turn
tuples, after the `nD`, `nL` slots of the nodes before the arms. -/
def prodTA (nD nL nA nA' nB nB' : ℕ) (TAa TAb : List (Fin d) → List (Fin d) → Prop) (t t' : List (Fin d)) : Prop :=
  TAa ((t.drop nD).take nA) ((t'.drop nL).take nA') ∧ TAb ((t.drop (nD + nA)).take nB) ((t'.drop (nL + nA')).take nB')

variable (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (X' : CompressedExpansion R₀.signature) (ws' : WordProgram)
  (letterCup' : ∀ a : Letter, OExpr R₀.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)])
  (dupC dp : CExpr R₀.signature)

/-- **The accumulated agreement** of the pairs of an accumulated forest: every further pair split off in front of the
accumulated one, the agreement of the product at each step. -/
def accTA : List (CExpr R₀.signature × CExpr R₀.signature × (List (Fin d) → List (Fin d) → Prop)) →
    CExpr R₀.signature → CExpr R₀.signature → (List (Fin d) → List (Fin d) → Prop) →
    List (Fin d) → List (Fin d) → Prop
  | [], _, _, A => A
  | p :: rest, Facc, eacc, A => accTA rest (.comp dupC (.tensor p.1 Facc)) (.comp dp (.tensor p.2.1 eacc))
      (prodTA (nTurns X ws letterCup dupC) (nTurns X' ws' letterCup' dp) (nTurns X ws letterCup p.1)
        (nTurns X' ws' letterCup' p.2.1) (nTurns X ws letterCup Facc) (nTurns X' ws' letterCup' eacc) p.2.2 A)

end Agree

section Rel

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms)
  (X X' : CompressedExpansion R₀.signature) (ws ws' : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (letterCup' : ∀ a : Letter, OExpr R₀.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)])
  (tabOrig tabOrig' : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc)
  (tabSteps tabSteps' : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc))
  (fc : Fin R₀.signature.coupons → Bool) (c₁ : Fin d)

/-- **A tree and an enlarged tree have corresponding origins with their turn slots** under an agreement `TA` of their
turn tuples. -/
def OrigRelT (F e : CExpr R₀.signature) (TA : List (Fin d) → List (Fin d) → Prop) : Prop :=
  TopRel T code act X X' ws ws' fc c₁ F e ∧
  (TablesShape X ws letterCup tabOrig tabSteps F → TablesShape X' ws' letterCup' tabOrig' tabSteps' e →
    TabEntries X' ws' e → ∀ (y y' t t' : List (Fin d)), y.length = nVars F → y'.length = nVars e →
      t.length = nTurns X ws letterCup F → t'.length = nTurns X' ws' letterCup' e →
      ForcedOK (islandSites fc c₁ F e).2 y → SrcMatch (islandSites fc c₁ F e).1 y y' → TA t t' → ∀ ρ : H,
      ∀ k < (outLettersC X ws F).length,
        OCorrR y y' (TurnEq t t')
          ((outFlowL T code act (inPC T X ws) (outPC T X ws) X ws letterCup tabOrig ρ F 0 0 y).getD k FOrig.dflt)
          ((outFlowL T code act (inPC T X' ws') (outPC T X' ws') X' ws' letterCup' tabOrig' ρ e 0 0 y').getD k
            FOrig.dflt))

/-- **Corresponding origins with their turn slots give corresponding origins.** -/
theorem OrigRelT.origRel {F e : CExpr R₀.signature} {TA : List (Fin d) → List (Fin d) → Prop}
    (h : OrigRelT T code act X X' ws ws' letterCup letterCup' tabOrig tabOrig' tabSteps tabSteps' fc c₁ F e TA)
    (hTA : ∀ y y' : List (Fin d), y.length = nVars F → y'.length = nVars e → ∃ t t' : List (Fin d), t.length = nTurns X ws letterCup F ∧
      t'.length = nTurns X' ws' letterCup' e ∧ TA t t') :
    OrigRel T code act X X' ws ws' letterCup letterCup' tabOrig tabOrig' tabSteps tabSteps' fc c₁ F e := by
  refine ⟨h.1, fun hTS hTS' hTE y y' hy hy' hok hsrc ρ k hk => ?_⟩
  obtain ⟨t, t', ht, ht', hta⟩ := hTA y y' hy hy'
  exact (h.2 hTS hTS' hTE y y' t t' hy hy' ht ht' hok hsrc hta ρ k hk).oCorr

variable {T code act X X' ws ws' letterCup letterCup' tabOrig tabOrig' tabSteps tabSteps' fc c₁}

variable (hTV : ∀ l s t, ∀ o ∈ tabOrig l s t, ∀ i, o ≠ .var i)
  (hTV' : ∀ l s t, ∀ o ∈ tabOrig' l s t, ∀ i, o ≠ .var i)

include hTV hTV' in
/-- **The product node**: the equality tensor of three legs after two trees side by side, and the split of the
enlarged COPY after the two enlarged trees side by side, have corresponding origins when the two pairs have. -/
theorem origRelT_prod (hactOne : ∀ t, act t 1 = 1) {Fa Fb ea eb : CExpr R₀.signature} (dupC : CExpr R₀.signature)
    (ud : WrapUnit R₀.signature)
    (hdupU : wrapUnits dupC = [ud]) (hfd : fc ud.1 = true) (hnd : ud.nVars = 1) (hdupN : nVars dupC = 1)
    (hdupIn : inPC T X ws dupC = 1)
    (hdupTop : ∀ ρ : H, topCL code act (inPC T X ws) (outPC T X ws) dupC [c₁] ρ = 1)
    (l : ℕ) (pl ql : ℕ × Bool) (hdpIn : inPC T X' ws' (.table l pl ql) = 1)
    {TAa TAb : List (Fin d) → List (Fin d) → Prop}
    (hA : OrigRelT T code act X X' ws ws' letterCup letterCup' tabOrig tabOrig' tabSteps tabSteps' fc c₁ Fa ea TAa)
    (hB : OrigRelT T code act X X' ws ws' letterCup letterCup' tabOrig tabOrig' tabSteps tabSteps' fc c₁ Fb eb TAb) :
    OrigRelT T code act X X' ws ws' letterCup letterCup' tabOrig tabOrig' tabSteps tabSteps' fc c₁
      (.comp dupC (.tensor Fa Fb)) (.comp (.table l pl ql) (.tensor ea eb))
      (fun t t' => TAa ((t.drop (nTurns X ws letterCup dupC)).take (nTurns X ws letterCup Fa))
          ((t'.drop (nTurns X' ws' letterCup' (.table l pl ql))).take (nTurns X' ws' letterCup' ea)) ∧
        TAb ((t.drop (nTurns X ws letterCup dupC + nTurns X ws letterCup Fa)).take (nTurns X ws letterCup Fb))
          ((t'.drop (nTurns X' ws' letterCup' (.table l pl ql) + nTurns X' ws' letterCup' ea)).take
            (nTurns X' ws' letterCup' eb))) := by
  refine ⟨topRel_prod hactOne dupC ud hdupU hfd hnd hdupN hdupIn hdupTop l pl ql hdpIn hA.1 hB.1, ?_⟩
  obtain ⟨⟨hiA, hiA', hoA, hlsa, hlfa, hbda, hrda, -⟩, HA⟩ := hA
  obtain ⟨⟨hiB, hiB', hoB, hlsb, hlfb, hbdb, hrdb, -⟩, HB⟩ := hB
  intro hTS hTS' hTE y y' tt tt' hy hy' htt htt' hok hsrc hTA ρ k hk
  have hW : wrapUnits (CExpr.comp dupC (.tensor Fa Fb)) = [ud] ++ (wrapUnits Fa ++ wrapUnits Fb) := by
    simp [wrapUnits, hdupU]
  have hD : decoderUnits (CExpr.comp (.table l pl ql) (.tensor ea eb)) = [] ++ (decoderUnits ea ++ decoderUnits eb) := by
    simp [decoderUnits]
  have hR1 : (readoutUnits fc 0 [ud]).length = ([] : List (Fin R₀.signature.coupons × ℕ)).length := by
    simp [readoutUnits, hfd]
  have hU1 : islandSitesU fc c₁ [ud] [] = ([], [some c₁]) := by
    have h0 : ud.2.1.count true = 0 ∧ ud.2.2.count true = 0 := by
      simp only [WrapUnit.nVars] at hnd; omega
    simp [islandSitesU, unitsForced, hfd, h0.1, h0.2]
  have hS : islandSites fc c₁ (CExpr.comp dupC (.tensor Fa Fb)) (CExpr.comp (.table l pl ql) (.tensor ea eb)) =
      catSites ([], [some c₁]) (catSites (islandSites fc c₁ Fa ea) (islandSites fc c₁ Fb eb)) := by
    rw [islandSites_eq_U, hW, hD, islandSitesU_append _ _ _ _ _ _ hR1, hU1,
      islandSitesU_append _ _ _ _ _ _ hrda]
    rfl
  have nP : nVars (CExpr.comp dupC (.tensor Fa Fb)) = 1 + nVars Fa + nVars Fb := by
    rw [EvenProg.nVars_comp, EvenProg.nVars_tensor, hdupN]; omega
  have nQ : nVars (CExpr.comp (.table l pl ql) (.tensor ea eb)) = nVars ea + nVars eb := by
    rw [EvenProg.nVars_comp, EvenProg.nVars_tensor, nVars_table]; omega
  rw [hS] at hok hsrc
  rw [nP] at hy
  rw [nQ] at hy'
  generalize islandSites fc c₁ Fa ea = sA at hlsa hlfa hbda HA hok hsrc
  generalize islandSites fc c₁ Fb eb = sB at hlsb hlfb hbdb HB hok hsrc
  obtain ⟨sa, fa⟩ := sA
  obtain ⟨sb, fb⟩ := sB
  simp only at hlsa hlfa hbda HA hlsb hlfb hbdb HB
  obtain ⟨t, y₀, rfl⟩ : ∃ t y₀, y = t :: y₀ := by
    cases y with
    | nil => exact absurd hy (by simp; omega)
    | cons t y₀ => exact ⟨t, y₀, rfl⟩
  obtain ⟨ya, yb, rfl, hya⟩ : ∃ ya yb, y₀ = ya ++ yb ∧ ya.length = nVars Fa :=
    ⟨y₀.take (nVars Fa), y₀.drop (nVars Fa), (List.take_append_drop _ _).symm, by
      simp only [List.length_take]; simp only [List.length_cons] at hy; omega⟩
  have hyb : yb.length = nVars Fb := by simp only [List.length_cons, List.length_append] at hy; omega
  obtain ⟨ya', yb', rfl, hya'⟩ : ∃ ya' yb', y' = ya' ++ yb' ∧ ya'.length = nVars ea :=
    ⟨y'.take (nVars ea), y'.drop (nVars ea), (List.take_append_drop _ _).symm, by
      simp only [List.length_take]; omega⟩
  have hyb' : yb'.length = nVars eb := by simp only [List.length_append] at hy'; omega
  simp only [catSites, List.nil_append] at hok
  rw [forcedOK_forced_cons_iff, forcedOK_append_iff (by omega)] at hok
  obtain ⟨-, hokA, hokB⟩ := hok
  rw [srcMatch_forced_cons_iff] at hsrc
  rw [srcMatch_catSites_iff (sa, fa) (sb, fb) (by simp only; omega) (by simp only; omega)
    (fun s hs i hi => by have := hbda s hs i hi; omega)] at hsrc
  obtain ⟨hsA, hsB⟩ := hsrc
  -- the lengths of the framed origins
  have lA := length_outFlowL (code := code) (act := act) (inProgram := inPC T X ws) (outP := outPC T X ws) (T := T)
    (permLift (outPC T X ws Fb) ρ) Fa 1 (0 + nTurns X ws letterCup dupC) (t :: (ya ++ yb)) hTS.2.1
  have lA' := length_outFlowL (code := code) (act := act) (inProgram := inPC T X' ws') (outP := outPC T X' ws') (T := T)
    (permLift (outPC T X' ws' eb) ρ) ea 0 (0 + nTurns X' ws' letterCup' (.table l pl ql)) (ya' ++ yb') hTS'.2.1
  have eρ : permLift (outPC T X' ws' eb) ρ = permLift (outPC T X ws Fb) ρ := by rw [outPC_eq_of_letters hoB]
  have hsubA : ((t :: (ya ++ yb)).drop 1).take (nVars Fa) = ya := by
    rw [List.drop_one, List.tail_cons, ← hya, List.take_left]
  have hsubB : ((t :: (ya ++ yb)).drop (1 + nVars Fa)).take (nVars Fb) = yb := by
    rw [Nat.add_comm, List.drop_succ_cons, ← hya, List.drop_left, ← hyb, List.take_length]
  have hsubA' : ((ya' ++ yb').drop 0).take (nVars ea) = ya' := by rw [List.drop_zero, ← hya', List.take_left]
  have hsubB' : ((ya' ++ yb').drop (0 + nVars ea)).take (nVars eb) = yb' := by
    rw [Nat.zero_add, ← hya', ← hyb', List.drop_left, List.take_length]
  simp only [outFlowL, hdupN, nVars_table]
  rw [FOrig.getD_map' _ (FOrig.through_dflt _), FOrig.getD_map' _ (FOrig.through_dflt _)]
  refine OCorrR.through ?_ _ _
  simp only [outLettersC, List.length_append] at hk
  by_cases hkA : k < (outLettersC X ws Fa).length
  · rw [FOrig.getD_appendO_left _ _ (by rw [List.length_map, lA]; exact hkA),
      FOrig.getD_appendO_left _ _ (by rw [List.length_map, lA', hoA]; exact hkA),
      FOrig.getD_map' _ (FOrig.move_dflt _), FOrig.getD_map' _ (FOrig.move_dflt _)]
    refine OCorrR.move ?_ _ _
    rw [outFlowL_sub hTV Fa _ 1 _ _ ya hsubA, outFlowL_sub hTV' ea _ 0 _ _ ya' hsubA', eρ]
    refine OCorrR.shiftVT (HA hTS.2.1 hTS'.2.1 hTE.2.1 ya ya' _ _ hya hya' (by rw [List.length_take, List.length_drop, htt, SymPlGH.Evaluation.Odd.Record.nTurns_comp, SymPlGH.Evaluation.Odd.Record.nTurns_tensor]; omega)
      (by rw [List.length_take, List.length_drop, htt', SymPlGH.Evaluation.Odd.Record.nTurns_comp, SymPlGH.Evaluation.Odd.Record.nTurns_tensor]; omega)
      hokA hsA hTA.1 _ k hkA) _ _ _ _ (fun i v h => ?_) (fun i v h => ?_)
      (turnEq_shift (fun i v h => by rw [Nat.zero_add]; exact getElem?_slice_turn _ _ _ i v h)
        (fun i v h => by rw [Nat.zero_add]; exact getElem?_slice_turn _ _ _ i v h))
    · rw [Nat.add_comm, List.getElem?_cons_succ]; exact getElem?_append_of_left h
    · rw [Nat.zero_add]; exact getElem?_append_of_left h
  · have hkB : k - (outLettersC X ws Fa).length < (outLettersC X ws Fb).length := by omega
    rw [FOrig.getD_appendO_right _ _ (by rw [List.length_map, lA]; omega),
      FOrig.getD_appendO_right _ _ (by rw [List.length_map, lA', hoA]; omega),
      FOrig.getD_map' _ (FOrig.shiftInp_dflt _), FOrig.getD_map' _ (FOrig.shiftInp_dflt _),
      List.length_map, List.length_map, lA, lA', hoA]
    refine OCorrR.shiftInp ?_ _ _
    rw [outFlowL_sub hTV Fb _ (1 + nVars Fa) _ _ yb hsubB, outFlowL_sub hTV' eb _ (0 + nVars ea) _ _ yb' hsubB']
    refine OCorrR.shiftVT (HB hTS.2.2 hTS'.2.2 hTE.2.2 yb yb' _ _ hyb hyb' (by rw [List.length_take, List.length_drop, htt, SymPlGH.Evaluation.Odd.Record.nTurns_comp, SymPlGH.Evaluation.Odd.Record.nTurns_tensor]; omega)
      (by rw [List.length_take, List.length_drop, htt', SymPlGH.Evaluation.Odd.Record.nTurns_comp, SymPlGH.Evaluation.Odd.Record.nTurns_tensor]; omega)
      hokB hsB hTA.2 ρ _ hkB) _ _ _ _ (fun i v h => ?_) (fun i v h => ?_)
      (turnEq_shift (fun i v h => by rw [Nat.zero_add]; exact getElem?_slice_turn _ _ _ i v h)
        (fun i v h => by rw [Nat.zero_add]; exact getElem?_slice_turn _ _ _ i v h))
    · rw [Nat.add_assoc, Nat.add_comm 1, List.getElem?_cons_succ, ← hya]
      exact getElem?_append_of_right h
    · rw [Nat.zero_add, ← hya']
      exact getElem?_append_of_right h

omit hTV' in
include hTV in
/-- **The bracketing of a forest**: a forest of three trees nested on the right with corresponding origins to an
enlarged tree, nested on the left has corresponding origins to it (the variables and turn slots of the three trees are
those of the trees, shifted). -/
theorem origRelT_reassoc (hactOne : ∀ t, act t 1 = 1) (hactMul : ∀ t g h, act t (g * h) = act t g * act t h)
    (hactComp : ∀ s t g, act (s * t) g = act s (act t g))
    {FA FB FC e : CExpr R₀.signature} (dupC : CExpr R₀.signature) (ud : WrapUnit R₀.signature)
    (hdupU : wrapUnits dupC = [ud]) (hfd : fc ud.1 = true) (hnd : ud.nVars = 1) (hdupN : nVars dupC = 1)
    (hdupIn : inPC T X ws dupC = 1)
    (hdupTop : ∀ ρ : H, topCL code act (inPC T X ws) (outPC T X ws) dupC [c₁] ρ = 1)
    (hdupO : ∀ (ρ : H) (vb tb : ℕ) (y : List (Fin d)), ∀ o ∈ outFlowL T code act (inPC T X ws) (outPC T X ws) X ws
      letterCup tabOrig ρ dupC vb tb y, o.1 = .occOut)
    (hvA : TreeVars T X ws FA) (hvB : TreeVars T X ws FB) (hvC : TreeVars T X ws FC)
    (hdupT : nTurns X ws letterCup dupC = 0) {TA : List (Fin d) → List (Fin d) → Prop}
    (h : OrigRelT T code act X X' ws ws' letterCup letterCup' tabOrig tabOrig' tabSteps tabSteps' fc c₁
      (.comp dupC (.tensor FA (.comp dupC (.tensor FB FC)))) e TA) :
    OrigRelT T code act X X' ws ws' letterCup letterCup' tabOrig tabOrig' tabSteps tabSteps' fc c₁
      (.comp dupC (.tensor (.comp dupC (.tensor FA FB)) FC)) e TA := by
  refine ⟨topRel_reassoc hactOne hactMul hactComp dupC ud hdupU hfd hnd hdupN hdupIn hdupTop hvA hvB hvC h.1, ?_⟩
  obtain ⟨⟨-, hie, hoR, hlsR, hlfR, hbdR, hrdR, HR⟩, HO⟩ := h
  obtain ⟨hsa, hiFA⟩ := hvA
  obtain ⟨hsb, hiFB⟩ := hvB
  obtain ⟨hsc, hiFC⟩ := hvC
  have hR0 : (readoutUnits fc 0 [ud]).length = ([] : List (Fin R₀.signature.coupons × ℕ)).length := by
    simp [readoutUnits, hfd]
  have hU1 : islandSitesU fc c₁ [ud] [] = ([], [some c₁]) := by
    have h0 : ud.2.1.count true = 0 ∧ ud.2.2.count true = 0 := by
      simp only [WrapUnit.nVars] at hnd; omega
    simp [islandSitesU, unitsForced, hfd, h0.1, h0.2]
  have hWL : wrapUnits (CExpr.comp dupC (.tensor (.comp dupC (.tensor FA FB)) FC)) =
      [ud] ++ (([ud] ++ (wrapUnits FA ++ wrapUnits FB)) ++ wrapUnits FC) := by simp [wrapUnits, hdupU]
  have hWR : wrapUnits (CExpr.comp dupC (.tensor FA (.comp dupC (.tensor FB FC)))) =
      [ud] ++ (wrapUnits FA ++ ([ud] ++ (wrapUnits FB ++ wrapUnits FC))) := by simp [wrapUnits, hdupU]
  set rA := (readoutUnits fc 0 (wrapUnits FA)).length with hrA
  set rB := (readoutUnits fc 0 (wrapUnits FB)).length with hrB
  set rC := (readoutUnits fc 0 (wrapUnits FC)).length with hrC
  have hRL : (readoutUnits fc 0 (wrapUnits (CExpr.comp dupC (.tensor (.comp dupC (.tensor FA FB)) FC)))).length =
      rA + rB + rC := by
    rw [hWL]
    simp only [readoutUnits_append, List.length_append, length_readoutUnits_off fc _ (wrapUnits FA),
      length_readoutUnits_off fc _ (wrapUnits FB), length_readoutUnits_off fc _ (wrapUnits FC)]
    simp [readoutUnits, hfd]
    omega
  have hRR : (readoutUnits fc 0 (wrapUnits (CExpr.comp dupC (.tensor FA (.comp dupC (.tensor FB FC)))))).length =
      rA + rB + rC := by
    rw [hWR]
    simp only [readoutUnits_append, List.length_append, length_readoutUnits_off fc _ (wrapUnits FA),
      length_readoutUnits_off fc _ (wrapUnits FB), length_readoutUnits_off fc _ (wrapUnits FC)]
    simp [readoutUnits, hfd]
    omega
  set D := decoderUnits e with hDdef
  have hlD : D.length = rA + rB + rC := by rw [← hrdR, hRR]
  set DA := D.take rA with hDA
  set DB := (D.drop rA).take rB with hDB
  set DC := (D.drop rA).drop rB with hDC
  have hlA : DA.length = rA := by simp [hDA]; omega
  have hlB : DB.length = rB := by simp [hDB]; omega
  have hDsp : D = DA ++ (DB ++ DC) := by simp [hDA, hDB, hDC]
  set sA := islandSitesU fc c₁ (wrapUnits FA) DA with hsA
  set sB := islandSitesU fc c₁ (wrapUnits FB) DB with hsB
  set sC := islandSitesU fc c₁ (wrapUnits FC) DC with hsC
  have hSL : islandSites fc c₁ (.comp dupC (.tensor (.comp dupC (.tensor FA FB)) FC)) e =
      catSites ([], [some c₁]) (catSites (catSites ([], [some c₁]) (catSites sA sB)) sC) := by
    rw [islandSites_eq_U, hWL, ← hDdef, show D = [] ++ (([] ++ (DA ++ DB)) ++ DC) by simp [hDsp]]
    rw [islandSitesU_append _ _ _ _ _ _ hR0, hU1, islandSitesU_append _ _ _ _ _ _ (by
      simp only [readoutUnits_append, List.length_append, length_readoutUnits_off fc _ (wrapUnits FA),
        length_readoutUnits_off fc _ (wrapUnits FB), List.length_nil]
      simp [readoutUnits, hfd, hlA, hlB, hrA, hrB]),
      islandSitesU_append _ _ _ _ _ _ hR0, hU1, islandSitesU_append _ _ _ _ _ _ hlA.symm]
  have hSR : islandSites fc c₁ (.comp dupC (.tensor FA (.comp dupC (.tensor FB FC)))) e =
      catSites ([], [some c₁]) (catSites sA (catSites ([], [some c₁]) (catSites sB sC))) := by
    rw [islandSites_eq_U, hWR, ← hDdef, show D = [] ++ (DA ++ ([] ++ (DB ++ DC))) by simp [hDsp]]
    rw [islandSitesU_append _ _ _ _ _ _ hR0, hU1, islandSitesU_append _ _ _ _ _ _ hlA.symm,
      islandSitesU_append _ _ _ _ _ _ hR0, hU1, islandSitesU_append _ _ _ _ _ _ hlB.symm]
  rw [hSR] at hlsR hlfR hbdR HR HO
  have nL : nVars (CExpr.comp dupC (.tensor (.comp dupC (.tensor FA FB)) FC)) =
      1 + (1 + nVars FA + nVars FB) + nVars FC := by
    simp only [EvenProg.nVars_comp, EvenProg.nVars_tensor, hdupN]; omega
  have nR : nVars (CExpr.comp dupC (.tensor FA (.comp dupC (.tensor FB FC)))) =
      1 + nVars FA + (1 + nVars FB + nVars FC) := by
    simp only [EvenProg.nVars_comp, EvenProg.nVars_tensor, hdupN]; omega
  rw [nR] at hlfR hbdR HR HO
  rw [hSL, nL]
  have hfa : sA.2.length = nVars FA := by rw [hsA]; simp only [islandSitesU]; rw [length_unitsForced_eq, hsa]
  have hfb : sB.2.length = nVars FB := by rw [hsB]; simp only [islandSitesU]; rw [length_unitsForced_eq, hsb]
  have hfc : sC.2.length = nVars FC := by rw [hsC]; simp only [islandSitesU]; rw [length_unitsForced_eq, hsc]
  have hba : ∀ s ∈ sA.1, ∀ i ∈ s, i < nVars FA := fun s hs i hi => by
    have := islandSitesU_src_bound fc c₁ _ _ s hs i hi; rwa [hsa] at this
  have hbb : ∀ s ∈ sB.1, ∀ i ∈ s, i < nVars FB := fun s hs i hi => by
    have := islandSitesU_src_bound fc c₁ _ _ s hs i hi; rwa [hsb] at this
  have hbc : ∀ s ∈ sC.1, ∀ i ∈ s, i < nVars FC := fun s hs i hi => by
    have := islandSitesU_src_bound fc c₁ _ _ s hs i hi; rwa [hsc] at this
  clear_value sA sB sC
  obtain ⟨sa, fa⟩ := sA
  obtain ⟨sb, fb⟩ := sB
  obtain ⟨sc, fc'⟩ := sC
  simp only at hfa hfb hfc hba hbb hbc
  intro hTS hTS' hTE y y' tt tt' hy hy' htt htt' hok hsrc hAgr ρ k hk
  rcases y with _ | ⟨t₁, y₁⟩
  · exact absurd hy (by simp; omega)
  obtain ⟨y₂, yC, rfl, hy₂⟩ : ∃ y₂ yC, y₁ = y₂ ++ yC ∧ y₂.length = 1 + nVars FA + nVars FB :=
    ⟨y₁.take (1 + nVars FA + nVars FB), y₁.drop (1 + nVars FA + nVars FB), (List.take_append_drop _ _).symm,
      by simp at hy ⊢; omega⟩
  rcases y₂ with _ | ⟨t₂, y₃⟩
  · exact absurd hy₂ (by simp; omega)
  obtain ⟨yA, yB, rfl, hyA⟩ : ∃ yA yB, y₃ = yA ++ yB ∧ yA.length = nVars FA :=
    ⟨y₃.take (nVars FA), y₃.drop (nVars FA), (List.take_append_drop _ _).symm, by simp at hy₂ ⊢; omega⟩
  have hyB : yB.length = nVars FB := by simp at hy₂; omega
  have hyC : yC.length = nVars FC := by simp at hy hy₂; omega
  have hls : sa.length + sb.length + sc.length = nVars e := by
    rw [← hlsR]; simp [catSites, shiftSrc]; omega
  obtain ⟨yA', y₄, rfl, hyA'⟩ : ∃ yA' y₄, y' = yA' ++ y₄ ∧ yA'.length = sa.length :=
    ⟨y'.take sa.length, y'.drop sa.length, (List.take_append_drop _ _).symm, by simp; omega⟩
  obtain ⟨yB', yC', rfl, hyB'⟩ : ∃ yB' yC', y₄ = yB' ++ yC' ∧ yB'.length = sb.length :=
    ⟨y₄.take sb.length, y₄.drop sb.length, (List.take_append_drop _ _).symm, by simp at hy' ⊢; omega⟩
  have hyC' : yC'.length = sc.length := by simp at hy'; omega
  -- the forced labels
  simp only [catSites, List.nil_append, List.append_assoc, List.cons_append] at hok
  rw [forcedOK_cons_iff, forcedOK_cons_iff, forcedOK_append_iff (show fa.length = yA.length by omega),
    forcedOK_append_iff (show fb.length = yB.length by omega)] at hok
  obtain ⟨ht₁, ht₂, hokA, hokB, hokC⟩ := hok
  subst t₁ t₂
  -- the sources
  have hsrcL := hsrc
  rw [← List.append_assoc yA' yB' yC'] at hsrcL
  rw [srcMatch_forced_cons_iff,
    srcMatch_catSites_iff (catSites ([], [some c₁]) (catSites (sa, fa) (sb, fb))) (sc, fc')
      (y₁ := c₁ :: (yA ++ yB)) (y₁' := yA' ++ yB') (by simp [catSites, shiftSrc]; omega)
      (by simp [catSites]; omega) (by
        intro s hs i hi
        simp only [catSites, shiftSrc, List.nil_append, List.map_append, List.map_map, List.mem_append,
          List.mem_map, Function.comp] at hs
        rcases hs with ⟨s₀, hs₀, rfl⟩ | ⟨s₀, hs₀, rfl⟩
        · obtain ⟨i₀, hi₀, rfl⟩ := Option.mem_map.mp hi
          have := hba s₀ hs₀ i₀ hi₀; simp; omega
        · obtain ⟨i₀, hi₀, rfl⟩ := Option.mem_map.mp hi
          obtain ⟨i₁, hi₁, rfl⟩ := Option.mem_map.mp hi₀
          have := hbb s₀ hs₀ i₁ hi₁; simp; omega),
    srcMatch_forced_cons_iff,
    srcMatch_catSites_iff (sa, fa) (sb, fb) (by simp only; omega) (by simp only; omega)
      (fun s hs i hi => by have := hba s hs i hi; omega)] at hsrcL
  obtain ⟨⟨hsA, hsB⟩, hsC⟩ := hsrcL
  -- the bracketing on the right
  have hO := HO ⟨hTS.1, hTS.2.1.2.1, hTS.1, hTS.2.1.2.2, hTS.2.2⟩ hTS' hTE (c₁ :: (yA ++ (c₁ :: (yB ++ yC))))
    (yA' ++ (yB' ++ yC')) tt tt' (by simp; omega) (by simp; omega)
    (by rw [htt]; simp only [SymPlGH.Evaluation.Odd.Record.nTurns_comp, SymPlGH.Evaluation.Odd.Record.nTurns_tensor,
      hdupT]; omega) htt'
    (by
      simp only [catSites, List.nil_append]
      rw [forcedOK_forced_cons_iff, forcedOK_append_iff (by omega), forcedOK_forced_cons_iff,
        forcedOK_append_iff (by omega)]
      exact ⟨rfl, hokA, rfl, hokB, hokC⟩)
    (by
      rw [srcMatch_forced_cons_iff,
        srcMatch_catSites_iff (sa, fa) (catSites ([], [some c₁]) (catSites (sb, fb) (sc, fc'))) (by simp only; omega)
          (by simp only; omega) (fun s hs i hi => by have := hba s hs i hi; omega),
        srcMatch_forced_cons_iff,
        srcMatch_catSites_iff (sb, fb) (sc, fc') (by simp only; omega) (by simp only; omega)
          (fun s hs i hi => by have := hbb s hs i hi; omega)]
      exact ⟨hsA, hsB, hsC⟩) hAgr ρ k (by simp only [outLettersC, List.length_append] at hk ⊢; omega)
  refine OCorrR.of_pSameR turnEq_trans ?_ hO
  clear hO HO HR
  have hTA := hTS.2.1.2.1
  have hTB := hTS.2.1.2.2
  have hTC := hTS.2.2
  have nAB : nVars (CExpr.comp dupC (.tensor FA FB)) = 1 + nVars FA + nVars FB := by
    simp only [EvenProg.nVars_comp, EvenProg.nVars_tensor, hdupN]; omega
  have nBC : nVars (CExpr.comp dupC (.tensor FB FC)) = 1 + nVars FB + nVars FC := by
    simp only [EvenProg.nVars_comp, EvenProg.nVars_tensor, hdupN]; omega
  have eAB : ((c₁ :: (c₁ :: (yA ++ yB) ++ yC)).drop (0 + 1)).take (nVars (CExpr.comp dupC (.tensor FA FB))) =
      c₁ :: (yA ++ yB) := by
    rw [Nat.zero_add, List.drop_one, List.tail_cons, nAB, List.take_left' (by simp; omega)]
  have eC : ((c₁ :: (c₁ :: (yA ++ yB) ++ yC)).drop (0 + 1 + nVars (CExpr.comp dupC (.tensor FA FB)))).take
      (nVars FC) = yC := by
    rw [nAB, show 0 + 1 + (1 + nVars FA + nVars FB) = (c₁ :: (yA ++ yB)).length + 1 by simp; omega,
      List.drop_succ_cons, List.drop_left, List.take_of_length_le (by omega)]
  have eA : ((c₁ :: (yA ++ yB)).drop (0 + 1)).take (nVars FA) = yA := by
    rw [Nat.zero_add, List.drop_one, List.tail_cons, List.take_left' hyA]
  have eB : ((c₁ :: (yA ++ yB)).drop (0 + 1 + nVars FA)).take (nVars FB) = yB := by
    rw [show 0 + 1 + nVars FA = yA.length + 1 by omega, List.drop_succ_cons, List.drop_left,
      List.take_of_length_le (by omega)]
  have eA' : ((c₁ :: (yA ++ (c₁ :: (yB ++ yC)))).drop (0 + 1)).take (nVars FA) = yA := by
    rw [Nat.zero_add, List.drop_one, List.tail_cons, List.take_left' hyA]
  have eBC : ((c₁ :: (yA ++ (c₁ :: (yB ++ yC)))).drop (0 + 1 + nVars FA)).take
      (nVars (CExpr.comp dupC (.tensor FB FC))) = c₁ :: (yB ++ yC) := by
    rw [show 0 + 1 + nVars FA = yA.length + 1 by omega, List.drop_succ_cons, List.drop_left,
      List.take_of_length_le (by simp; omega)]
  have eB' : ((c₁ :: (yB ++ yC)).drop (0 + 1)).take (nVars FB) = yB := by
    rw [Nat.zero_add, List.drop_one, List.tail_cons, List.take_left' hyB]
  have eC' : ((c₁ :: (yB ++ yC)).drop (0 + 1 + nVars FB)).take (nVars FC) = yC := by
    rw [show 0 + 1 + nVars FB = yB.length + 1 by omega, List.drop_succ_cons, List.drop_left,
      List.take_of_length_le (by omega)]
  have eρ : permLift (outPC T X ws FB) (permLift (outPC T X ws FC) ρ) =
      permLift (outPC T X ws (.comp dupC (.tensor FB FC))) ρ := by
    rw [permLift_mul, outPC_comp, outPC_tensor]
  have L1 := fRes_dupNode hTV dupC (.comp dupC (.tensor FA FB)) FC hdupN hdupO hTS.2.1 ρ 0 0
    (c₁ :: (c₁ :: (yA ++ yB) ++ yC)) k
  have R1 := fRes_dupNode hTV dupC FA (.comp dupC (.tensor FB FC)) hdupN hdupO hTA ρ 0 0
    (c₁ :: (yA ++ (c₁ :: (yB ++ yC)))) k
  rw [eAB, eC] at L1
  rw [eA', eBC] at R1
  have hoAB : (outLettersC X ws (CExpr.comp dupC (.tensor FA FB))).length =
      (outLettersC X ws FA).length + (outLettersC X ws FB).length := by
    simp only [outLettersC, List.length_append]
  simp only [outLettersC, List.length_append] at hk
  by_cases hkA : k < (outLettersC X ws FA).length
  · have L2 := (fRes_dupNode hTV dupC FA FB hdupN hdupO hTA (permLift (outPC T X ws FC) ρ) 0 0
      (c₁ :: (yA ++ yB)) k).1 hkA
    rw [eA, eρ] at L2
    exact PSameR.of_fRes (s := (tt.drop 0).take (nTurns X ws letterCup FA)) ((L1.1 (by omega)).trans L2) (R1.1 hkA)
      (fun i h => outFlowL_getD_var hTV FA _ 0 yA hyA k i h)
      (fun i h => outFlowL_getD_turn FA hTA _ 0 yA _ (by
        rw [List.length_take, List.length_drop, htt]; simp only [SymPlGH.Evaluation.Odd.Record.nTurns_comp,
          SymPlGH.Evaluation.Odd.Record.nTurns_tensor, hdupT]; omega) k i h)
      (fun i v h => getElem?_of_eq_mid (p := [c₁, c₁]) (q := yB ++ yC) (by simp) (by simp) h)
      (fun i v h => getElem?_of_eq_mid (p := [c₁]) (q := c₁ :: (yB ++ yC)) (by simp) (by simp) h)
      (fun i v h => by have := getElem?_slice_turn tt 0 _ i v h; simpa [hdupT] using this)
      (fun i v h => by have := getElem?_slice_turn tt 0 _ i v h; simpa [hdupT] using this)
  by_cases hkB : k < (outLettersC X ws FA).length + (outLettersC X ws FB).length
  · have L2 := (fRes_dupNode hTV dupC FA FB hdupN hdupO hTA (permLift (outPC T X ws FC) ρ) 0 0
      (c₁ :: (yA ++ yB)) k).2 (by omega)
    rw [eB] at L2
    have R2 := (fRes_dupNode hTV dupC FB FC hdupN hdupO hTB ρ 0 0 (c₁ :: (yB ++ yC))
      (k - (outLettersC X ws FA).length)).1 (by omega)
    rw [eB'] at R2
    exact PSameR.of_fRes (s := (tt.drop (nTurns X ws letterCup FA)).take (nTurns X ws letterCup FB))
      ((L1.1 (by omega)).trans L2) ((R1.2 (by omega)).trans R2)
      (fun i h => outFlowL_getD_var hTV FB _ 0 yB hyB _ i h)
      (fun i h => outFlowL_getD_turn FB hTB _ 0 yB _ (by
        rw [List.length_take, List.length_drop, htt]; simp only [SymPlGH.Evaluation.Odd.Record.nTurns_comp,
          SymPlGH.Evaluation.Odd.Record.nTurns_tensor, hdupT]; omega) _ i h)
      (fun i v h => getElem?_of_eq_mid (p := [c₁, c₁] ++ yA) (q := yC) (by simp) (by simp; omega) h)
      (fun i v h => getElem?_of_eq_mid (p := [c₁] ++ yA ++ [c₁]) (q := yC) (by simp) (by simp; omega) h)
      (fun i v h => by
        have := getElem?_slice_turn tt _ _ i v h; simpa [hdupT, Nat.add_comm, Nat.add_left_comm] using this)
      (fun i v h => by
        have := getElem?_slice_turn tt _ _ i v h; simpa [hdupT, Nat.add_comm, Nat.add_left_comm] using this)
  · have R2 := (fRes_dupNode hTV dupC FB FC hdupN hdupO hTB ρ 0 0 (c₁ :: (yB ++ yC))
      (k - (outLettersC X ws FA).length)).2 (by omega)
    rw [eC', Nat.sub_sub] at R2
    have L2 := L1.2 (by omega)
    rw [hoAB] at L2
    exact PSameR.of_fRes (s := (tt.drop (nTurns X ws letterCup FA + nTurns X ws letterCup FB)).take
        (nTurns X ws letterCup FC)) L2 ((R1.2 (by omega)).trans R2)
      (fun i h => outFlowL_getD_var hTV FC _ 0 yC hyC _ i h)
      (fun i h => outFlowL_getD_turn FC hTC _ 0 yC _ (by
        rw [List.length_take, List.length_drop, htt]; simp only [SymPlGH.Evaluation.Odd.Record.nTurns_comp,
          SymPlGH.Evaluation.Odd.Record.nTurns_tensor, hdupT]; omega) _ i h)
      (fun i v h => getElem?_of_eq_mid (p := [c₁, c₁] ++ yA ++ yB) (q := []) (by simp) (by simp; omega) h)
      (fun i v h => getElem?_of_eq_mid (p := [c₁] ++ yA ++ [c₁] ++ yB) (q := []) (by simp) (by simp; omega) h)
      (fun i v h => by
        have := getElem?_slice_turn tt _ _ i v h
        simpa [SymPlGH.Evaluation.Odd.Record.nTurns_comp, SymPlGH.Evaluation.Odd.Record.nTurns_tensor, hdupT,
          Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using this)
      (fun i v h => by
        have := getElem?_slice_turn tt _ _ i v h
        simpa [SymPlGH.Evaluation.Odd.Record.nTurns_comp, SymPlGH.Evaluation.Odd.Record.nTurns_tensor, hdupT,
          Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using this)


omit hTV hTV' in
/-- **Accumulated forests have corresponding origins with their turn slots**, under the accumulated agreement, when
every pair of trees has and the product and bracketing steps hold. -/
theorem origRelT_pubAcc (dupC dp : CExpr R₀.signature)
    (hprod : ∀ {Fa Fb ea eb : CExpr R₀.signature} {TAa TAb : List (Fin d) → List (Fin d) → Prop},
      OrigRelT T code act X X' ws ws' letterCup letterCup' tabOrig tabOrig' tabSteps tabSteps' fc c₁ Fa ea TAa →
      OrigRelT T code act X X' ws ws' letterCup letterCup' tabOrig tabOrig' tabSteps tabSteps' fc c₁ Fb eb TAb →
      OrigRelT T code act X X' ws ws' letterCup letterCup' tabOrig tabOrig' tabSteps tabSteps' fc c₁
        (.comp dupC (.tensor Fa Fb)) (.comp dp (.tensor ea eb))
        (prodTA (nTurns X ws letterCup dupC) (nTurns X' ws' letterCup' dp) (nTurns X ws letterCup Fa)
          (nTurns X' ws' letterCup' ea) (nTurns X ws letterCup Fb) (nTurns X' ws' letterCup' eb) TAa TAb))
    (hassoc : ∀ {FA FB FC e : CExpr R₀.signature} {TA : List (Fin d) → List (Fin d) → Prop},
      TreeVars T X ws FA → TreeVars T X ws FB → TreeVars T X ws FC →
      OrigRelT T code act X X' ws ws' letterCup letterCup' tabOrig tabOrig' tabSteps tabSteps' fc c₁
        (.comp dupC (.tensor FA (.comp dupC (.tensor FB FC)))) e TA →
      OrigRelT T code act X X' ws ws' letterCup letterCup' tabOrig tabOrig' tabSteps tabSteps' fc c₁
        (.comp dupC (.tensor (.comp dupC (.tensor FA FB)) FC)) e TA)
    (hvacc : ∀ {FA FB : CExpr R₀.signature}, TreeVars T X ws FA → TreeVars T X ws FB →
      TreeVars T X ws (.comp dupC (.tensor FA FB))) :
    ∀ (Ls : List (CExpr R₀.signature × CExpr R₀.signature × (List (Fin d) → List (Fin d) → Prop)))
      (Facc eacc : CExpr R₀.signature) (TAacc : List (Fin d) → List (Fin d) → Prop),
      (∀ p ∈ Ls, OrigRelT T code act X X' ws ws' letterCup letterCup' tabOrig tabOrig' tabSteps tabSteps' fc c₁
        p.1 p.2.1 p.2.2) →
      OrigRelT T code act X X' ws ws' letterCup letterCup' tabOrig tabOrig' tabSteps tabSteps' fc c₁ Facc eacc TAacc →
      OrigRelT T code act X X' ws ws' letterCup letterCup' tabOrig tabOrig' tabSteps tabSteps' fc c₁
        (pubAcc dupC Facc (Ls.map Prod.fst)) (privAcc dp eacc (Ls.map fun p => p.2.1))
        (accTA X ws letterCup X' ws' letterCup' dupC dp Ls Facc eacc TAacc)
  | [], Facc, eacc, TAacc, _, hT => hT
  | (Ft, et, TAt) :: rest, Facc, eacc, TAacc, hL, hT => by
      have hTt := hL (Ft, et, TAt) List.mem_cons_self
      have hL' : ∀ p ∈ rest, OrigRelT T code act X X' ws ws' letterCup letterCup' tabOrig tabOrig' tabSteps tabSteps'
          fc c₁ p.1 p.2.1 p.2.2 := fun p hp => hL p (List.mem_cons_of_mem _ hp)
      have ih := origRelT_pubAcc dupC dp hprod hassoc hvacc rest (.comp dupC (.tensor Ft Facc))
        (.comp dp (.tensor et eacc)) _ hL' (hprod hTt hT)
      simp only [List.map_cons, privAcc, accTA]
      cases rest with
      | nil => exact ih
      | cons q rest' =>
          simp only [List.map_cons, pubAcc] at ih ⊢
          have hVr : TreeVars T X ws (pubForest dupC q.1 (rest'.map Prod.fst)) :=
            treeVars_pubForest dupC hvacc q.1 _ (treeVars_of_topRel (hL' q List.mem_cons_self).1) fun G hG => by
              obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hG
              exact treeVars_of_topRel (hL' p (List.mem_cons_of_mem _ hp)).1
          exact hassoc hVr (treeVars_of_topRel hTt.1) (treeVars_of_topRel hT.1) ih

omit hTV hTV' in
/-- **Forests have corresponding origins with their turn slots**: the forest nested on the left and the enlarged
forest nested on the right, under the accumulated agreement, when every pair of trees has. -/
theorem origRelT_forest (dupC dp : CExpr R₀.signature)
    (hprod : ∀ {Fa Fb ea eb : CExpr R₀.signature} {TAa TAb : List (Fin d) → List (Fin d) → Prop},
      OrigRelT T code act X X' ws ws' letterCup letterCup' tabOrig tabOrig' tabSteps tabSteps' fc c₁ Fa ea TAa →
      OrigRelT T code act X X' ws ws' letterCup letterCup' tabOrig tabOrig' tabSteps tabSteps' fc c₁ Fb eb TAb →
      OrigRelT T code act X X' ws ws' letterCup letterCup' tabOrig tabOrig' tabSteps tabSteps' fc c₁
        (.comp dupC (.tensor Fa Fb)) (.comp dp (.tensor ea eb))
        (prodTA (nTurns X ws letterCup dupC) (nTurns X' ws' letterCup' dp) (nTurns X ws letterCup Fa)
          (nTurns X' ws' letterCup' ea) (nTurns X ws letterCup Fb) (nTurns X' ws' letterCup' eb) TAa TAb))
    (hassoc : ∀ {FA FB FC e : CExpr R₀.signature} {TA : List (Fin d) → List (Fin d) → Prop},
      TreeVars T X ws FA → TreeVars T X ws FB → TreeVars T X ws FC →
      OrigRelT T code act X X' ws ws' letterCup letterCup' tabOrig tabOrig' tabSteps tabSteps' fc c₁
        (.comp dupC (.tensor FA (.comp dupC (.tensor FB FC)))) e TA →
      OrigRelT T code act X X' ws ws' letterCup letterCup' tabOrig tabOrig' tabSteps tabSteps' fc c₁
        (.comp dupC (.tensor (.comp dupC (.tensor FA FB)) FC)) e TA)
    (hvacc : ∀ {FA FB : CExpr R₀.signature}, TreeVars T X ws FA → TreeVars T X ws FB →
      TreeVars T X ws (.comp dupC (.tensor FA FB)))
    (F₁ e₁ : CExpr R₀.signature) (TA₁ : List (Fin d) → List (Fin d) → Prop)
    (Ls : List (CExpr R₀.signature × CExpr R₀.signature × (List (Fin d) → List (Fin d) → Prop)))
    (h₁ : OrigRelT T code act X X' ws ws' letterCup letterCup' tabOrig tabOrig' tabSteps tabSteps' fc c₁ F₁ e₁ TA₁)
    (hL : ∀ p ∈ Ls, OrigRelT T code act X X' ws ws' letterCup letterCup' tabOrig tabOrig' tabSteps tabSteps' fc c₁
      p.1 p.2.1 p.2.2) :
    OrigRelT T code act X X' ws ws' letterCup letterCup' tabOrig tabOrig' tabSteps tabSteps' fc c₁
      (pubForest dupC F₁ (Ls.map Prod.fst)) (privAcc dp e₁ (Ls.map fun p => p.2.1))
      (accTA X ws letterCup X' ws' letterCup' dupC dp Ls F₁ e₁ TA₁) := by
  rw [pubForest_eq_pubAcc]
  exact origRelT_pubAcc dupC dp hprod hassoc hvacc Ls F₁ e₁ TA₁ hL h₁

end Rel

end SymPlGH.Paper.Section14Record
