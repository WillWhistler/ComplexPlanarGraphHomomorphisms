module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandOrigRoot
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandOrigTurnNodes

/-!
# The origins of a detached tree and of its island core with their turn slots (Section 14.10; proof of Lemma 14.23)

At tuples matched on the island sites with the bank start, and at turn tuples of the detached tree and of its
evaluation on whose slices of the tree and of the enlarged tree an agreement holds under which the two trees have
corresponding origins with their turn slots, the framed origin of every output letter of the expansion of the detached
tree corresponds to that of its evaluation, corresponding turn slots carrying one value (`oCorrR_detached_root`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

section CorrR

variable {d : ℕ}

theorem OCorrR.notInp_right {y y' : List (Fin d)} {Rt : ℕ → ℕ → Prop} {o o' : FOrig} (h : OCorrR y y' Rt o o') :
    FOrig.NotInpO o' := by
  rcases h with ⟨-, i', rfl⟩ | ⟨_, _, _, -, h, -⟩ | ⟨_, _, -, h, -⟩ <;> intro j hj
  · cases hj
  · rw [hj] at h; cases h
  · rw [hj] at h; cases h

theorem OCorrR.through_inp_one {y y' : List (Fin d)} {Rt : ℕ → ℕ → Prop} {o' : FOrig} (A : List FOrig) (j : ℕ)
    (h : OCorrR y y' Rt (A.getD j FOrig.dflt) o') : OCorrR y y' Rt (FOrig.through A (.inp j, 1)) o' := by
  rw [FOrig.through_inpF _ _ _ _ rfl, one_mul]
  exact h

end CorrR

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

variable {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H} {d : ℕ}
  {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {X X' : CompressedExpansion P.R.signature} {ws₁ ws' : WordProgram} {fc : Fin P.R.signature.coupons → Bool}
  {c₁ : Fin d}
  {letterCup : ∀ a : Letter, OExpr P.R.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCup' : ∀ a : Letter, OExpr P.R.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)]}
  {tabOrig tabOrig' : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc}
  {tabSteps tabSteps' : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc)}

set_option maxHeartbeats 2000000 in
/-- **The origins of a detached tree and of its island core with their turn slots** at tuples matched on the island
sites with the bank start and at turn tuples whose slices of the trees are in agreement: when the tree `tm` and the enlarged tree `body` have corresponding origins and the rail passes the letters of
the tree to the output unframed, the framed origins of the detached tree `.comp incl rest` and of its evaluation
correspond at every output letter and every right lift. -/
theorem oCorrR_detached_root (hTV : ∀ l s t, ∀ o ∈ tabOrig l s t, ∀ i, o ≠ .var i)
    (hTV' : ∀ l s t, ∀ o ∈ tabOrig' l s t, ∀ i, o ≠ .var i)
    (lg : ℕ → Letter → CExpr P.R.signature) (hlg : ∀ o a, legPiece (lg o a) = true)
    (k : Fin P.R.signature.coupons) (hk : fc k = true) (x cT cF : Letter) (hx : IsBankLeg (lg 0 x))
    (hT : ∃ p, lg 1 cT = .identity p) (hF : ∃ p, lg 2 cF = .identity p)
    {one tm RL RR body : CExpr P.R.signature} (pCv pC : ℕ × Bool)
    (uo ut : WrapUnit P.R.signature) (hfo : fc uo.1 = true) (hno : uo.nVars = 1) (hft : fc ut.1 = true)
    (hnt : ut.nVars = 1)
    (hWU : wrapUnits (.comp (.tensor (.identity pCv) (.tensor (.comp one tm) (.identity pC))) (.comp RL RR)) =
      [uo] ++ (wrapUnits tm ++ [ut]))
    (hoN : nVars one = 1) (hRL : cexprNoVars RL = true) (hRRN : nVars RR = 1)
    (hpC : outPC T X ws₁ (.identity pC) = 1) (hpCv : (portWordAt ws₁ pCv).length = 1)
    (hrail : ∀ (ρ : H) (vb tb vb' tb' : ℕ) (y : List (Fin d)), ∀ j < (outLettersC X ws₁ tm).length,
      FOrig.through (outFlowL T code act (inPC T X ws₁) (outPC T X ws₁) X ws₁ letterCup tabOrig ρ RL vb tb y)
        ((outFlowL T code act (inPC T X ws₁) (outPC T X ws₁) X ws₁ letterCup tabOrig ρ RR vb' tb' y).getD j
          FOrig.dflt) = (.inp (j + 1), 1))
    (hRRo : (outLettersC X ws₁ RR).length = (outLettersC X ws₁ tm).length)
    (e : ℕ × Bool) (he : (portWordAt ws' e).length = 0) (l : ℕ) (pN root : ℕ × Bool) (lcu : ℕ) (pr pl : ℕ × Bool)
    {TA : List (Fin d) → List (Fin d) → Prop}
    (hTR : OrigRelT T code act X X' ws₁ ws' letterCup letterCup' tabOrig tabOrig' tabSteps tabSteps' fc c₁ tm body TA)
    (y y' ts ts' : List (Fin d))
    (hy : y.length = nVars (.comp (Cat.wrapOcc ws lg k [x] [cT, cF])
      (.comp (.tensor (.identity pCv) (.tensor (.comp one tm) (.identity pC))) (.comp RL RR))))
    (hy' : y'.length = nVars (.tensor (.identity e) (.comp (Cat.readsAt ws lg 0 [x])
      (.comp (.table l pN root) (.comp (.table lcu pr pl) body)))))
    (hok : ForcedOK (islandSitesB fc c₁ (.comp (Cat.wrapOcc ws lg k [x] [cT, cF])
      (.comp (.tensor (.identity pCv) (.tensor (.comp one tm) (.identity pC))) (.comp RL RR)))
      (.tensor (.identity e) (.comp (Cat.readsAt ws lg 0 [x])
        (.comp (.table l pN root) (.comp (.table lcu pr pl) body))))).2 y)
    (hsrc : SrcMatch (islandSitesB fc c₁ (.comp (Cat.wrapOcc ws lg k [x] [cT, cF])
      (.comp (.tensor (.identity pCv) (.tensor (.comp one tm) (.identity pC))) (.comp RL RR)))
      (.tensor (.identity e) (.comp (Cat.readsAt ws lg 0 [x])
        (.comp (.table l pN root) (.comp (.table lcu pr pl) body))))).1 y y')
    (hTS : TablesShape X ws₁ letterCup tabOrig tabSteps tm)
    (hTS' : TablesShape X' ws' letterCup' tabOrig' tabSteps' body) (hTE : TabEntries X' ws' body)
    (hts : ts.length = nTurns X ws₁ letterCup (.comp (Cat.wrapOcc ws lg k [x] [cT, cF])
      (.comp (.tensor (.identity pCv) (.tensor (.comp one tm) (.identity pC))) (.comp RL RR))))
    (hts' : ts'.length = nTurns X' ws' letterCup' (.tensor (.identity e) (.comp (Cat.readsAt ws lg 0 [x])
      (.comp (.table l pN root) (.comp (.table lcu pr pl) body)))))
    (hTA : TA ((ts.drop (nTurns X ws₁ letterCup (Cat.wrapOcc ws lg k [x] [cT, cF]) + nTurns X ws₁ letterCup one)).take
        (nTurns X ws₁ letterCup tm))
      ((ts'.drop (nTurns X' ws' letterCup' (.tensor (.identity e) (.comp (Cat.readsAt ws lg 0 [x])
        (.comp (.table l pN root) (.comp (.table lcu pr pl) body)))) - nTurns X' ws' letterCup' body)).take
        (nTurns X' ws' letterCup' body)))
    (ρ : H) (kk : ℕ) (hkk : kk < (outLettersC X ws₁ tm).length) :
    OCorrR y y' (TurnEq ts ts')
      ((outFlowL T code act (inPC T X ws₁) (outPC T X ws₁) X ws₁ letterCup tabOrig ρ
        (.comp (Cat.wrapOcc ws lg k [x] [cT, cF])
          (.comp (.tensor (.identity pCv) (.tensor (.comp one tm) (.identity pC))) (.comp RL RR))) 0 0 y).getD kk
        FOrig.dflt)
      ((outFlowL T code act (inPC T X' ws') (outPC T X' ws') X' ws' letterCup' tabOrig' ρ
        (.tensor (.identity e) (.comp (Cat.readsAt ws lg 0 [x])
          (.comp (.table l pN root) (.comp (.table lcu pr pl) body)))) 0 0 y').getD kk FOrig.dflt) := by
  obtain ⟨⟨-, -, -, hls, hlf, hbd, hrd, -⟩, HO⟩ := hTR
  -- the sites
  rw [islandSitesB_detached Cat ws X ws₁ fc c₁ lg hlg k hk x cT cF hx hT hF _ _ _ e l pN root] at hok hsrc
  have hD : decoderUnits (CExpr.comp (.table lcu pr pl) body) = [] ++ (decoderUnits body ++ []) := by
    simp [decoderUnits]
  have hRo : (readoutUnits fc 0 [uo]).length = ([] : List (Fin P.R.signature.coupons × ℕ)).length := by
    simp [readoutUnits, hfo]
  have hS : islandSites fc c₁ (.comp (.tensor (.identity pCv) (.tensor (.comp one tm) (.identity pC))) (.comp RL RR))
      (.comp (.table lcu pr pl) body) =
      catSites ([], [some c₁]) (catSites (islandSites fc c₁ tm body) ([], [some c₁])) := by
    rw [islandSites_eq_U, hWU, hD, islandSitesU_append _ _ _ _ _ _ hRo, islandSitesU_append _ _ _ _ _ _ hrd]
    simp [islandSitesU, unitsForced_forced_single fc c₁ uo hfo hno, unitsForced_forced_single fc c₁ ut hft hnt]
    rfl
  rw [hS] at hok hsrc
  generalize islandSites fc c₁ tm body = sT at hls hlf hbd HO hok hsrc
  obtain ⟨sb, fb⟩ := sT
  simp only at hls hlf hbd HO
  -- the bank leg
  have hbank := reflSites_bankLeg (d := d) X ws₁ hx (Cat.emptyAddr ws, false)
  have hr : Cat.readsAt ws lg 0 [x] = .tensor (lg 0 x) (.identity (Cat.emptyAddr ws, false)) := rfl
  rw [← hr] at hbank
  set bS := reflSrc X ws₁ (Cat.readsAt ws lg 0 [x]) with hbS
  set bF := (reflForced (d := d) X ws₁ (Cat.readsAt ws lg 0 [x])) with hbF
  have hbN : nVars (Cat.readsAt ws lg 0 [x]) = bF.length ∧ bS.length = bF.length ∧ ∀ s ∈ bS, ∀ i ∈ s, i < bF.length := by
    have h1 := congrArg Prod.fst hbank
    have h2 := congrArg Prod.snd hbank
    simp only at h1 h2
    rcases hx with ⟨a, ha⟩ | ⟨p, hp⟩
    · have hread : isReadLeg (lg 0 x) = true := by rw [ha]; rfl
      rw [hread] at h1 h2
      simp only [if_true] at h1 h2
      rw [h1, h2, hr, ha]
      refine ⟨by simp [nVars, CExpr.varKinds], rfl, ?_⟩
      intro s hs i hi
      simp only [List.mem_singleton] at hs
      subst hs
      simp only [Option.mem_def, Option.some.injEq] at hi
      subst hi
      simp
    · have hread : isReadLeg (lg 0 x) = false := by rw [hp]; rfl
      rw [hread] at h1 h2
      simp only [Bool.false_eq_true, if_false] at h1 h2
      rw [h1, h2, hr, hp]
      refine ⟨by simp [nVars, CExpr.varKinds], rfl, ?_⟩
      intro s hs
      simp at hs
  obtain ⟨hbN, hbSl, hbSb⟩ := hbN
  clear_value bS bF
  -- the variables
  have nIncl : nVars (Cat.wrapOcc ws lg k [x] [cT, cF]) = bF.length + 1 := by
    obtain ⟨pT, hpT⟩ := hT
    obtain ⟨pF, hpF⟩ := hF
    simp only [PlusCatalogue.wrapOcc, EvenProg.nVars_comp, hbN]
    simp [PlusCatalogue.readsAt, hpT, hpF, EvenProg.nVars_tensor, nVars, CExpr.varKinds]
  have nRest : nVars (CExpr.comp (.tensor (.identity pCv) (.tensor (.comp one tm) (.identity pC))) (.comp RL RR)) =
      1 + nVars tm + 1 := by
    simp only [EvenProg.nVars_comp, EvenProg.nVars_tensor, hoN, hRRN, nVars_of_cexprNoVars RL hRL]
    simp [nVars, CExpr.varKinds]; try omega
  rw [EvenProg.nVars_comp, nIncl, nRest] at hy
  have nPriv : nVars (CExpr.tensor (.identity e) (.comp (Cat.readsAt ws lg 0 [x])
      (.comp (.table l pN root) (.comp (.table lcu pr pl) body)))) = bS.length + nVars body := by
    simp only [EvenProg.nVars_comp, EvenProg.nVars_tensor, hbN, hbSl]
    simp [nVars, CExpr.varKinds]
  rw [nPriv] at hy'
  obtain ⟨yb, y₁, rfl, hyb⟩ : ∃ yb y₁, y = yb ++ y₁ ∧ yb.length = bF.length :=
    ⟨y.take bF.length, y.drop bF.length, (List.take_append_drop _ _).symm, by simp; omega⟩
  obtain ⟨yb', z', rfl, hyb'⟩ : ∃ yb' z', y' = yb' ++ z' ∧ yb'.length = bS.length :=
    ⟨y'.take bS.length, y'.drop bS.length, (List.take_append_drop _ _).symm, by simp; omega⟩
  have hz' : z'.length = nVars body := by simp at hy'; omega
  rcases y₁ with _ | ⟨t₀, y₂⟩
  · simp at hy; omega
  rcases y₂ with _ | ⟨t₁, y₃⟩
  · simp at hy; omega
  rcases List.eq_nil_or_concat y₃ with rfl | ⟨ytm, t₂, rfl⟩
  · simp at hy; omega
  rw [List.concat_eq_append] at hy hok hsrc ⊢
  have hytm : ytm.length = nVars tm := by simp at hy; omega
  -- the forced labels and the sources
  have hok' : ForcedOK (catSites (bS, bF) (catSites ([], [some c₁])
      (catSites ([], [some c₁]) (catSites (sb, fb) ([], [some c₁]))))).2 (yb ++ t₀ :: t₁ :: (ytm ++ [t₂])) := hok
  have hsrc' : SrcMatch (catSites (bS, bF) (catSites ([], [some c₁])
      (catSites ([], [some c₁]) (catSites (sb, fb) ([], [some c₁]))))).1 (yb ++ t₀ :: t₁ :: (ytm ++ [t₂]))
      (yb' ++ z') := hsrc
  clear hok hsrc
  simp only [catSites, List.nil_append] at hok'
  rw [forcedOK_append_iff (by omega), forcedOK_forced_cons_iff, forcedOK_forced_cons_iff,
    forcedOK_append_iff (by omega)] at hok'
  obtain ⟨-, ht₀, ht₁, hokT, hlast⟩ := hok'
  rw [forcedOK_single_iff] at hlast
  subst t₀ t₁ t₂
  rw [srcMatch_catSites_iff (bS, bF) _ (by simp only; omega) (by simp only; omega) (by simpa [hyb] using hbSb),
    srcMatch_forced_cons_iff, srcMatch_forced_cons_iff, ← List.append_nil z',
    srcMatch_catSites_iff (sb, fb) ([], [some c₁]) (by simp only; omega) (by simp only; omega)
      (fun s hs i hi => by have := hbd s hs i hi; omega)] at hsrc'
  obtain ⟨-, hsT, -⟩ := hsrc'
  have hO := HO hTS hTS' hTE ytm z' _ _ hytm hz'
    (by rw [List.length_take, List.length_drop, hts]
        simp only [SymPlGH.Evaluation.Odd.Record.nTurns_comp, SymPlGH.Evaluation.Odd.Record.nTurns_tensor,
          SymPlGH.Evaluation.Odd.Record.nTurns_identity]; omega)
    (by rw [List.length_take, List.length_drop, hts']
        simp only [SymPlGH.Evaluation.Odd.Record.nTurns_comp, SymPlGH.Evaluation.Odd.Record.nTurns_tensor,
          SymPlGH.Evaluation.Odd.Record.nTurns_identity]; omega)
    hokT hsT hTA ρ kk hkk
  -- the public side: the rail passes the letter `kk` of the tree
  have lone : ∀ (ρ' : H) (vb tb : ℕ), (outFlowL T code act (inPC T X ws₁) (outPC T X ws₁) X ws₁ letterCup tabOrig ρ'
      (.comp one tm) vb tb (yb ++ c₁ :: c₁ :: (ytm ++ [c₁]))).length = (outLettersC X ws₁ tm).length := by
    intro ρ' vb tb
    simp only [outFlowL, List.length_map]
    exact length_outFlowL ρ' tm _ _ _ hTS
  have hpv : (outFlowL T code act (inPC T X ws₁) (outPC T X ws₁) X ws₁ letterCup tabOrig ρ (.identity pCv) 0 0
      (yb ++ c₁ :: c₁ :: (ytm ++ [c₁]))).length = 1 := by simp [outFlowL, hpCv]
  have hρ : permLift (outPC T X ws₁ (.identity pC)) ρ = ρ := by rw [hpC]; simp [permLift]
  simp only [outFlowL, FOrig.getD_map_throughF]
  rw [hrail ρ _ _ _ _ _ kk hkk]
  have hni := OCorrR.notInp_left hO
  have hni' := OCorrR.notInp_right hO
  have nI : nVars (CExpr.identity (S := P.R.signature) pCv) = 0 := by simp [nVars, CExpr.varKinds]
  have nE : nVars (CExpr.identity (S := P.R.signature) e) = 0 := by simp [nVars, CExpr.varKinds]
  refine OCorrR.through_left (OCorrR.through_inp_one _ _ ?_) _
  rw [FOrig.getD_appendO_right _ _ (by simp [hpCv])]
  simp only [List.length_map, List.length_range, hpCv, Nat.add_sub_cancel, FOrig.getD_map_shiftInpF]
  rw [FOrig.getD_appendO_left _ _ (by rw [List.length_map, List.length_map, length_outFlowL _ tm _ _ _ hTS]; exact hkk),
    FOrig.getD_map_move, FOrig.getD_map_throughF, hρ,
    outFlowL_getD_norm hTV tm ρ _ _ _ ytm (by
      rw [nIncl, nI, hoN, show 0 + (bF.length + 1) + 0 + 1 = (yb ++ [c₁, c₁]).length by simp [hyb],
        show yb ++ c₁ :: c₁ :: (ytm ++ [c₁]) = (yb ++ [c₁, c₁]) ++ (ytm ++ [c₁]) by simp, List.drop_left,
        ← hytm, List.take_left])]
  rw [FOrig.getD_appendO_right _ _ (by simp [he]), FOrig.getD_map_shiftInpF]
  simp only [List.length_map, List.length_range, he, Nat.sub_zero, FOrig.getD_map_throughF]
  rw [outFlowL_getD_norm hTV' body ρ _ _ _ z' (by
      rw [nE, hbN, nVars_table, nVars_table, show 0 + 0 + bF.length + 0 + 0 = yb'.length by omega, List.drop_left,
        ← hz', List.take_length])]
  rw [FOrig.through_notInpO (FOrig.notInp_shiftVT hni _ _), FOrig.move_notInp (FOrig.notInp_shiftVT hni _ _),
    FOrig.shiftInp_notInpO (FOrig.notInp_shiftVT hni _ _), FOrig.through_notInpO (FOrig.notInp_shiftVT hni' _ _),
    FOrig.through_notInpO (FOrig.notInp_shiftVT hni' _ _), FOrig.through_notInpO (FOrig.notInp_shiftVT hni' _ _),
    FOrig.shiftInp_notInpO (FOrig.notInp_shiftVT hni' _ _)]
  refine OCorrR.shiftVT hO _ _ _ _ (fun i v h => ?_) (fun i v h => ?_) (turnEq_shift (fun i v h => ?_) (fun i v h => ?_))
  · exact getElem?_of_eq_mid (p := yb ++ [c₁, c₁]) (q := [c₁]) (by simp) (by simp; omega) h
  · exact getElem?_of_eq_mid (p := yb') (q := []) (by simp) (by simp only [nE, hbN, nVars_table]; omega) h
  · have := getElem?_slice_turn ts _ _ i v h
    convert this using 3
    simp only [SymPlGH.Evaluation.Odd.Record.nTurns_identity]
    omega
  · have := getElem?_slice_turn ts' _ _ i v h
    convert this using 3
    simp only [SymPlGH.Evaluation.Odd.Record.nTurns_comp, SymPlGH.Evaluation.Odd.Record.nTurns_tensor,
      SymPlGH.Evaluation.Odd.Record.nTurns_identity]
    omega

end SymPlGH.Paper.Section14Record
