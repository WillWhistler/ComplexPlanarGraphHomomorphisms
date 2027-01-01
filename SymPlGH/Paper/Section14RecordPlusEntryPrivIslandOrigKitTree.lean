module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandTopCLKitTree
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandOrigKitPieces
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandOrigKitTables

/-!
# The tree of a detached tree and its enlarged tree at the kit have corresponding origins (Section 14.10; Lemma 14.37)

At the kit of the route the steps of the origin relation hold for the tree of a detached tree of `D⁺` and the enlarged
recursion of its tree of the strand in the island core (`kit_origRel_tree`), the tables of `D⁺` read with their origins
(`plusTabOrig`) and the tables of the private expression with the origins read at the leaves and the strips first
(`privIslandTabOrigL`): the equality tensor of three legs has only outputs of its occurrence as origins, every crossing
node faces the enlarged strip (the slots of its cup against the slots of the strip table), and every listed readout
leaf faces the enlarged leaf of its decoder (the variables of its legs against the variables of the decoder).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Paper.Section14RecordKit
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Forests for a relation -/

section Forest

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  (Rel : CExpr R₀.signature → CExpr R₀.signature → Prop)

/-- **Accumulated forests are related**, when every pair of trees is, the related trees have their variables, and the
product and bracketing steps hold. -/
theorem rel_pubAccG (dupC dp : CExpr R₀.signature) (hTV : ∀ {F e : CExpr R₀.signature}, Rel F e → TreeVars T X ws F)
    (hprod : ∀ {Fa Fb ea eb : CExpr R₀.signature}, Rel Fa ea → Rel Fb eb →
      Rel (.comp dupC (.tensor Fa Fb)) (.comp dp (.tensor ea eb)))
    (hassoc : ∀ {FA FB FC e : CExpr R₀.signature}, TreeVars T X ws FA → TreeVars T X ws FB → TreeVars T X ws FC →
      Rel (.comp dupC (.tensor FA (.comp dupC (.tensor FB FC)))) e →
      Rel (.comp dupC (.tensor (.comp dupC (.tensor FA FB)) FC)) e)
    (hvacc : ∀ {FA FB : CExpr R₀.signature}, TreeVars T X ws FA → TreeVars T X ws FB →
      TreeVars T X ws (.comp dupC (.tensor FA FB))) :
    ∀ (Ls : List (CExpr R₀.signature × CExpr R₀.signature)) (Facc eacc : CExpr R₀.signature),
      (∀ p ∈ Ls, Rel p.1 p.2) → Rel Facc eacc →
      Rel (pubAcc dupC Facc (Ls.map Prod.fst)) (privAcc dp eacc (Ls.map Prod.snd))
  | [], Facc, eacc, _, hT => hT
  | (Ft, et) :: rest, Facc, eacc, hL, hT => by
      have hTt := hL (Ft, et) List.mem_cons_self
      have hL' : ∀ p ∈ rest, Rel p.1 p.2 := fun p hp => hL p (List.mem_cons_of_mem _ hp)
      have ih := rel_pubAccG dupC dp hTV hprod hassoc hvacc rest (.comp dupC (.tensor Ft Facc))
        (.comp dp (.tensor et eacc)) hL' (hprod hTt hT)
      simp only [List.map_cons, privAcc]
      cases rest with
      | nil => exact ih
      | cons q rest' =>
          simp only [List.map_cons, pubAcc] at ih ⊢
          have hVr : TreeVars T X ws (pubForest dupC q.1 (rest'.map Prod.fst)) :=
            treeVars_pubForest dupC hvacc q.1 _ (hTV (hL' q List.mem_cons_self)) fun G hG => by
              obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hG
              exact hTV (hL' p (List.mem_cons_of_mem _ hp))
          show Rel (.comp dupC (.tensor (pubForest dupC Ft (q.1 :: rest'.map Prod.fst)) Facc)) _
          exact hassoc hVr (hTV hTt) (hTV hT) ih

/-- **Forests are related**: the forest nested on the left and the enlarged forest nested on the right, when every pair
of trees is. -/
theorem rel_forestG (dupC dp : CExpr R₀.signature) (hTV : ∀ {F e : CExpr R₀.signature}, Rel F e → TreeVars T X ws F)
    (hprod : ∀ {Fa Fb ea eb : CExpr R₀.signature}, Rel Fa ea → Rel Fb eb →
      Rel (.comp dupC (.tensor Fa Fb)) (.comp dp (.tensor ea eb)))
    (hassoc : ∀ {FA FB FC e : CExpr R₀.signature}, TreeVars T X ws FA → TreeVars T X ws FB → TreeVars T X ws FC →
      Rel (.comp dupC (.tensor FA (.comp dupC (.tensor FB FC)))) e →
      Rel (.comp dupC (.tensor (.comp dupC (.tensor FA FB)) FC)) e)
    (hvacc : ∀ {FA FB : CExpr R₀.signature}, TreeVars T X ws FA → TreeVars T X ws FB →
      TreeVars T X ws (.comp dupC (.tensor FA FB)))
    (F₁ e₁ : CExpr R₀.signature) (Ls : List (CExpr R₀.signature × CExpr R₀.signature))
    (h₁ : Rel F₁ e₁) (hL : ∀ p ∈ Ls, Rel p.1 p.2) :
    Rel (pubForest dupC F₁ (Ls.map Prod.fst)) (privAcc dp e₁ (Ls.map Prod.snd)) := by
  rw [pubForest_eq_pubAcc]
  exact rel_pubAccG Rel dupC dp hTV hprod hassoc hvacc Ls F₁ e₁ hL h₁

end Forest

section Kit

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option hygiene false in
local notation "𝕋" => routeTable X (routeTyping X)
set_option hygiene false in
local notation "𝐁" => routeBlocks X
set_option hygiene false in
local notation "𝐕" => routeBanks X
set_option hygiene false in
local notation "𝐱" => kitExtra X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐂" => plusCatalogue X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐐" => plusDataKit X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐄" => kitEvalData X (routeBlocks X) (routeBanks X)

set_option hygiene false in
local notation "𝐑" => routeTyping X
set_option hygiene false in
local notation "𝐤" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel
set_option hygiene false in
local notation "𝐗" => datumExpansionAt (plusLo X (𝐑) (𝐱)) ((plusCore X (𝐑) (𝐱)).lo_dual_datum
  (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)) rail (plusIslandTableI X 𝐁 𝐕)

theorem coreStripL_labSl (s : Bool) : coreStripL (𝐤) (coreLabel (𝕋) (𝕋).islandLabel (.sl s)) = true := by
  unfold coreStripL
  rw [routeCoreOf_coreLabel (routeCoreNodup X (𝐑)) (by cases s <;> simp [coreKinds])]

theorem coreLeafL_labDl (s : Bool) : coreLeafL (𝐤) (coreLabel (𝕋) (𝕋).islandLabel (.dl s)) = true := by
  unfold coreLeafL
  rw [routeCoreOf_coreLabel (routeCoreNodup X (𝐑)) (by cases s <;> simp [coreKinds])]

theorem length_crossWord_cat (W : ℕ → Word) (a b : List (ℕ × Bool)) :
    (SymPlGH.Record.Direct.crossWord W (a ++ b)).length =
      (SymPlGH.Record.Direct.crossWord W a).length + (SymPlGH.Record.Direct.crossWord W b).length := by
  simp [SymPlGH.Record.Direct.crossWord, List.flatMap_append]

theorem plusTabOrig_not_var (ws : WordProgram) (l : ℕ) (s t : ℕ × Bool) :
    ∀ o ∈ plusTabOrig ws l s t, ∀ i, o ≠ .var i := by
  intro o ho i
  simp only [plusTabOrig, List.mem_cons, List.mem_map, List.mem_range] at ho
  rcases ho with rfl | ⟨j, -, rfl⟩ <;> exact PosSrc.noConfusion

variable {RT : RecordDatum 𝐐.L} {H : Type} [Group H] (TL : LiftedLetters RT 𝐐.R.letters H) {d : ℕ}
  (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms) (rail : Letter → Bool)
  (hlo : (𝐗).letterOf = 𝐐.X.letterOf) (c₁ : Fin d) (hc₁ : Expr.decodePerm code c₁ = some 1)
  (hact1 : ∀ g, act 1 g = g) (hactOne : ∀ t, act t 1 = 1) (hactMul : ∀ t g h, act t (g * h) = act t g * act t h)
  (hactComp : ∀ s t g, act (s * t) g = act s (act t g))
  (hσ : ∀ s c, TL.σ (𝐐.X.letterOf ((𝐂).colourLetter s c)) = 1)

include hlo hc₁ hact1 hactOne hactMul hactComp hσ in
set_option maxHeartbeats 8000000 in
/-- **The tree of a detached tree and the enlarged recursion of its tree of the strand have corresponding origins** at
the kit, for every list of starts at auxiliary legs; the tree reads the colour wire and the enlarged tree the enlarged
leg. -/
theorem kit_origRel_tree (K : RecordKit) (r : Record) (hb : Backward r.program) (starts : ℕ → ℕ → ℕ → Bool)
    (hS : StartsAux (𝐂) K r starts) {i : ℕ} {t : RTree} {w : ℕ} (hi : r.exprs.getD i (.cup 0) = .detached t w)
    {m : Letter} (hm : (K.detached t r.program w).src = [m]) (ws₂ : WordProgram)
    (hws₂ : ∀ p : ℕ × Bool, p.1 < ((𝐂).plusProgram r.program).length →
      portWordAt ws₂ p = portWordAt ((𝐂).plusProgram r.program) p)
    (W : ℕ → Word) (hW : ∀ j < ((𝐂).plusProgram r.program).length, W j = ((𝐂).plusProgram r.program).word j)
    (I : IslandPorts 𝐐.R.signature) (base lCl lCu lDp : ℕ)
    (hI : I = islandPortsAt (𝐄.leafP r.program) ((𝐂).colourLetter ((𝐂).side m) false) (𝐄.decZ ((𝐂).side m))
      base ((𝐂).detachedP r.program t) ((𝐂).emptyAddr r.program, false) lCl lCu lDp (𝐄.labSl ((𝐂).side m))
      (𝐄.labDl ((𝐂).side m)) (𝐄.decs ((𝐂).side m)))
    (letterCup : ∀ a : Letter, OExpr 𝐐.R.signature [] [𝐐.X.letterOf a, 𝐐.X.letterOf (dualLetter a)])
    (letterCup' : ∀ a : Letter, OExpr 𝐐.R.signature [] [(𝐗).letterOf a, (𝐗).letterOf (dualLetter a)])
    (tabSteps tabSteps' : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc))
    (hlegC : portWordAt ws₂ I.leg = SymPlGH.Record.Direct.crossWord W
      (legPorts (𝐄.leafP r.program) ((𝐂).colourLetter ((𝐂).side m) false)))
    (hleg : ∀ a ∈ portWordAt ws₂ I.leg, TL.σ ((𝐗).letterOf a) = 1)
    (hpl : IslandPlaced I ws₂ W (𝐄.leafP r.program) ((𝐂).colourLetter ((𝐂).side m) false) (𝐄.decZ ((𝐂).side m)) 0
      ((𝐂).detachedP r.program t))
    (hcov : (𝐂).TreeCovered r.program ((𝐂).side m) t) {tm : CExpr 𝐐.R.signature} {j' : ℕ}
    (htm : (𝐂).treeMap r.program ((𝐂).stdLegS r.program (Record.fwdOut (𝐂) K r) starts) i ((𝐂).side m) t 2 =
      some (tm, j')) :
    ∃ e, islandBody I (((𝐂).detachedP r.program t).toG ((𝐂).plusProgram r.program).word (𝐄.decL ((𝐂).side m))
        (𝐄.decZ ((𝐂).side m))) 0 = some e ∧
      OrigRel TL code act 𝐐.X (𝐗) ((𝐂).plusProgram r.program) ws₂ letterCup letterCup'
        (plusTabOrig ((𝐂).plusProgram r.program)) (privIslandTabOrigL X 𝐁 𝐕 rail ws₂) tabSteps tabSteps'
        (kitForced X 𝐁 𝐕) c₁ tm e ∧
      inLen ((𝐂).plusProgram r.program) tm = 1 ∧ inLen ws₂ e = (portWordAt ws₂ I.leg).length := by
  set s := (𝐂).side m with hs
  set lg := (𝐂).stdLegS r.program (Record.fwdOut (𝐂) K r) starts with hlg
  have hpiece : ∀ i j o a, legPiece (lg i j o a) = true := fun i j o a =>
    legPiece_stdLegS (𝐂) r.program _ _ i j o a
  have hAmem := leaf_colourLetter_mem (𝐂) s false
  have hVmem := leaf_colourLetter_mem (𝐂) s true
  have hct := kitCatalogue_colourLetter X 𝐁 𝐕 s true
  have hcf := kitCatalogue_colourLetter X 𝐁 𝐕 s false
  have hAbar : (((𝐂).colourLetter s false).1, !((𝐂).colourLetter s false).2) = (𝐂).colourLetter s true := by
    rw [hct, hcf]; rfl
  have hlt : ∀ a, ((𝐂).leafAddr r.program a, false).1 < ((𝐂).plusProgram r.program).length := fun a =>
    leafAddr_lt_plusProgram (𝐂) r.program a
  -- the equality tensor of three legs
  have hwire : ∀ k, (𝐂).wl ((𝐂).readoutWire s k) ≠ [(𝐂).colourLetter s false, (𝐂).colourLetter s false] :=
    fun k => plusCatalogue_readoutWire_ne_colours X 𝐁 𝐕 s k
  obtain ⟨kd₃, hkd₃⟩ := Option.isSome_iff_exists.mp (plusCatalogue_eqDup_isSome X 𝐁 𝐕 s)
  set dupC := (𝐂).wrapOcc r.program ((𝐂).idLegs r.program) kd₃ [(𝐂).colourLetter s false]
    [(𝐂).colourLetter s false, (𝐂).colourLetter s false] with hdupC
  have hdup : ∀ (j : ℕ) (c : CExpr 𝐐.R.signature),
      (j, [(𝐂).colourLetter s false], [(𝐂).colourLetter s false, (𝐂).colourLetter s false]) ∈
        (RTree.localWords (𝐂) s t 2).1 →
      (𝐂).occAt r.program lg i j ((𝐂).eqDup s) [(𝐂).colourLetter s false]
        [(𝐂).colourLetter s false, (𝐂).colourLetter s false] = some c → c = dupC := by
    intro j c hj hc
    rw [occAt_eqDup_detached (𝐂) K r hS hi hm hwire hj c hc, hkd₃]
    rfl
  have hdupU := wrapUnits_wrapOcc_idLegs (𝐂) r.program kd₃ [(𝐂).colourLetter s false]
    [(𝐂).colourLetter s false, (𝐂).colourLetter s false]
  have hfd : kitForced X 𝐁 𝐕 kd₃ = true := kitForced_eqDup X 𝐁 𝐕 s hkd₃
  have hnd := wrapUnit_idLegs_nVars (P := 𝐐) kd₃ [(𝐂).colourLetter s false]
    [(𝐂).colourLetter s false, (𝐂).colourLetter s false]
  have hdupN := nVars_wrapOcc_idLegs (𝐂) r.program kd₃ [(𝐂).colourLetter s false]
    [(𝐂).colourLetter s false, (𝐂).colourLetter s false]
  have hdupIn : inPC TL 𝐐.X ((𝐂).plusProgram r.program) dupC = 1 := by
    rw [hdupC, inPC_wrapOcc_idLegs (𝐂) r.program TL kd₃ _ _ (by simpa using hAmem)]
    simp [hσ]
  have hdupTop : ∀ ρ : H, topCL code act (inPC TL 𝐐.X ((𝐂).plusProgram r.program))
      (outPC TL 𝐐.X ((𝐂).plusProgram r.program)) dupC [c₁] ρ = 1 := fun ρ =>
    topCL_wrapOcc_idLegs (𝐂) r.program code act _ _ hactOne hc₁ kd₃ _ _ ρ
  have hdpIn : inPC TL (𝐗) ws₂ (.table I.labDp I.leg I.leg2) = 1 := by
    simp only [inPC, inLettersC]
    exact wordPerm_eq_one_of _ _ fun a ha => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      exact hleg b hb
  have hTV := plusTabOrig_not_var ((𝐂).plusProgram r.program)
  have hTV' := privIslandTabOrigL_not_var X 𝐁 𝐕 rail ws₂
  have hdupO : ∀ (ρ : H) (vb tb : ℕ) (y : List (Fin d)), ∀ o ∈ outFlowL TL code act
      (inPC TL 𝐐.X ((𝐂).plusProgram r.program)) (outPC TL 𝐐.X ((𝐂).plusProgram r.program)) 𝐐.X
      ((𝐂).plusProgram r.program) letterCup (plusTabOrig ((𝐂).plusProgram r.program)) ρ dupC vb tb y,
      o.1 = .occOut := fun ρ vb tb y => outFlowL_wrapOcc_idLegs (𝐂) r.program kd₃ _ _ ρ vb tb y
  have hdupLen : inLen ((𝐂).plusProgram r.program) dupC = 1 := by
    simp [hdupC, PlusCatalogue.wrapOcc, PlusCatalogue.readsAt, PlusCatalogue.idLegs, inLen, portWordAt,
      (𝐂).word_leafAddr r.program _ hAmem, (𝐂).word_emptyAddr r.program]
  have hWleaf : ∀ a ∈ (𝐂).letters, W ((𝐂).leafAddr r.program a) = [a] := fun a ha => by
    rw [hW _ (leafAddr_lt_plusProgram (𝐂) r.program _), (𝐂).word_leafAddr r.program _ ha]
  have hcw1 : ∀ a ∈ (𝐂).letters, SymPlGH.Record.Direct.portWord W (𝐄.leafP r.program a) = [a] :=
    fun a ha => by unfold SymPlGH.Record.Direct.portWord; exact hWleaf a ha
  have hlegL : (portWordAt ws₂ I.leg).length = 3 := by
    rw [hlegC]
    simp only [legPorts, SymPlGH.Record.Direct.crossWord, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.length_append]
    rw [hAbar, hcw1 _ hVmem, hcw1 _ hAmem]
    rfl
  -- the crossing nodes
  have hstrip : ∀ (p : ℕ) (b : Bool) (c : GPTree) (kk : ℕ) (cj e : CExpr 𝐐.R.signature), p < r.program.length →
      IslandPlaced I ws₂ W (𝐄.leafP r.program) ((𝐂).colourLetter s false) (𝐄.decZ s) kk
        (.strip ((𝐂).nodePort r.program p b) c) →
      (OrigRel TL code act 𝐐.X (𝐗) ((𝐂).plusProgram r.program) ws₂ letterCup letterCup'
        (plusTabOrig ((𝐂).plusProgram r.program)) (privIslandTabOrigL X 𝐁 𝐕 rail ws₂) tabSteps tabSteps'
        (kitForced X 𝐁 𝐕) c₁ cj e ∧ inLen ((𝐂).plusProgram r.program) cj = 1 ∧
        inLen ws₂ e = (portWordAt ws₂ I.leg).length) →
      (OrigRel TL code act 𝐐.X (𝐗) ((𝐂).plusProgram r.program) ws₂ letterCup letterCup'
        (plusTabOrig ((𝐂).plusProgram r.program)) (privIslandTabOrigL X 𝐁 𝐕 rail ws₂) tabSteps tabSteps'
        (kitForced X 𝐁 𝐕) c₁ ((𝐂).crossNodeC r.program s ((𝐂).flatAddr r.program p, b) ((𝐂).flatAddr r.program p, !b) cj) (stripNodeC I (SymPlGH.Record.Direct.portWord ((𝐂).plusProgram r.program).word ((𝐂).nodePort r.program p b)) kk e) ∧ inLen ((𝐂).plusProgram r.program) ((𝐂).crossNodeC r.program s ((𝐂).flatAddr r.program p, b) ((𝐂).flatAddr r.program p, !b) cj) = 1 ∧
        inLen ws₂ (stripNodeC I (SymPlGH.Record.Direct.portWord ((𝐂).plusProgram r.program).word ((𝐂).nodePort r.program p b)) kk e) = (portWordAt ws₂ I.leg).length) := by
    intro p b c kk cj e hp hpl' hT
    have hnp : (𝐂).nodePort r.program p b = ((𝐂).flatAddr r.program p, b) := by
      unfold PlusCatalogue.nodePort; rw [if_pos hp]
    rw [hnp] at hpl'
    obtain ⟨-, hw0, hw1, hw2⟩ := islandPlaced_strip hpl'
    have hfl : (𝐂).flatAddr r.program p < ((𝐂).plusProgram r.program).length := by
      have := (𝐂).nodePort_lt r.program p b; rwa [hnp] at this
    have hWp : ∀ b', SymPlGH.Record.Direct.crossWord W [((𝐂).flatAddr r.program p, b')] =
        portWordAt ((𝐂).plusProgram r.program) ((𝐂).flatAddr r.program p, b') := by
      intro b'
      simp only [SymPlGH.Record.Direct.crossWord, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        SymPlGH.Record.Direct.portWord, portWordAt, hW _ hfl]
    have hYd : (portWordAt ((𝐂).plusProgram r.program) ((𝐂).flatAddr r.program p, !b)).length =
        (portWordAt ((𝐂).plusProgram r.program) ((𝐂).flatAddr r.program p, b)).length := by
      cases b <;> simp [portWordAt, WordNode.dualWord]
    have lw0 : (portWordAt ws₂ (I.wp kk)).length =
        (portWordAt ((𝐂).plusProgram r.program) ((𝐂).flatAddr r.program p, b)).length := by rw [hw0, hWp]
    have lw1 : (portWordAt ws₂ (I.wp (kk + 1))).length =
        (portWordAt ((𝐂).plusProgram r.program) ((𝐂).flatAddr r.program p, b)).length := by rw [hw1, hWp, hYd]
    have lw2 : (portWordAt ws₂ (I.wp (kk + 2))).length =
        (portWordAt ((𝐂).plusProgram r.program) ((𝐂).flatAddr r.program p, b)).length + 3 +
          (portWordAt ((𝐂).plusProgram r.program) ((𝐂).flatAddr r.program p, b)).length := by
      rw [hw2, length_crossWord_cat, length_crossWord_cat, ← hlegC, hlegL, ← hw0, ← hw1, lw0, lw1]
      omega
    have hlabS : ∀ Y', I.labSl Y' = coreLabel (𝕋) (𝕋).islandLabel (.sl s) := by intro Y'; rw [hI]; rfl
    have hsl := hlabS (SymPlGH.Record.Direct.portWord ((𝐂).plusProgram r.program).word ((𝐂).flatAddr r.program p, b))
    have hsl' : coreStripL (𝐤) (I.labSl (SymPlGH.Record.Direct.portWord ((𝐂).plusProgram r.program).word
        ((𝐂).flatAddr r.program p, b))) = true := by rw [hsl]; exact coreStripL_labSl X s
    have hO : ∀ k, (privIslandTabOrigL X 𝐁 𝐕 rail ws₂ (I.labSl (SymPlGH.Record.Direct.portWord
        ((𝐂).plusProgram r.program).word ((𝐂).flatAddr r.program p, b))) I.leg (I.wp (kk + 2))).getD k .occOut =
        (stripOrig ws₂ I.leg (I.wp (kk + 2))).getD k .occOut := by
      intro k
      simp [privIslandTabOrigL, hsl', coreStrip_leaf_false hsl']
    have hpC : (portWordAt ((𝐂).plusProgram r.program) ((𝐂).colourPort r.program s false)).length = 1 := by
      simp [PlusCatalogue.colourPort, portWordAt, (𝐂).word_leafAddr r.program _ hAmem]
    rw [hnp]
    unfold PlusCatalogue.crossNodeC stripNodeC
    refine ⟨origRel_strip hact1 hactOne hTV hTV' _ (cexprNoVars_crossRight (𝐂) r.program s false _) _ _ _ _ _ _ _ _
      ?_ ?_ ?_ ?_ hYd (fun ρ vb tb y k hk => outFlowL_crossRight_single (𝐂) r.program hactOne s false _ ρ vb tb y k hk)
      ?_ ?_ ?_ ?_ hT.1, ?_, rfl⟩
    · simp only [inPC, inLettersC, PlusCatalogue.colourPort, portWordAt, Bool.false_eq_true, ↓reduceIte,
        (𝐂).word_leafAddr r.program _ hAmem, List.map_cons, List.map_nil, List.append_nil, wordPerm_cons,
        wordPerm_nil, hσ, one_mul]
    · simp only [inPC, inLettersC]
      exact wordPerm_eq_one_of _ _ fun a ha => by
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
        exact hleg b hb
    · rw [hw0, hWp]; exact congrArg (fun f => List.map f _) hlo
    · rw [hw1, hWp]; exact congrArg (fun f => List.map f _) hlo
    · rw [hT.2.1]
      simp [PlusCatalogue.crossRight, outLettersC, PlusCatalogue.colourPort, portWordAt,
        (𝐂).word_leafAddr r.program _ hAmem]
    · rw [hpC]
      simp [PlusCatalogue.crossRight, PlusCatalogue.crossRight1, PlusCatalogue.crossPinv, PlusCatalogue.idPorts,
        inLen, PlusCatalogue.colourPort, portWordAt, (𝐂).word_leafAddr r.program _ hAmem,
        (𝐂).word_emptyAddr r.program]
    · intro _ k hk
      refine ⟨k, ?_⟩
      rw [hO]
      simp only [stripOrig, List.getD_eq_getElem?_getD, List.getElem?_map]
      rw [List.getElem?_range (by omega)]
      simp only [Option.map_some, Option.getD_some]
      rw [if_pos (by omega)]
    · intro _ j hj
      have he3 := hT.2.2
      refine ⟨j + inLen ws₂ e + (portWordAt ws₂ (I.wp kk)).length - (portWordAt ws₂ I.leg).length, ?_⟩
      rw [hO]
      simp only [stripOrig, List.getD_eq_getElem?_getD, List.getElem?_map]
      rw [List.getElem?_range (by omega)]
      simp only [Option.map_some, Option.getD_some]
      rw [if_neg (by omega), if_pos (by omega)]
    · simp [inLen, PlusCatalogue.colourPort, portWordAt, (𝐂).word_leafAddr r.program _ hAmem]
  -- the leaves
  have hleaf : ∀ (k p j kk : ℕ) (F : CExpr 𝐐.R.signature),
      (j, [(𝐂).colourLetter s false], (𝐂).wl ((𝐂).readoutWire s k)) ∈ (RTree.localWords (𝐂) s t 2).1 →
      (𝐂).readoutMap r.program lg i s k 0 p j = some F → (𝐂).ReadoutCovered r.program s k 0 p →
      IslandPlaced I ws₂ W (𝐄.leafP r.program) ((𝐂).colourLetter s false) (𝐄.decZ s) kk (.dec k) →
      ∃ e, islandBody I (.dec (𝐄.decL s k) (𝐄.decZ s k)) kk = some e ∧
        (OrigRel TL code act 𝐐.X (𝐗) ((𝐂).plusProgram r.program) ws₂ letterCup letterCup'
        (plusTabOrig ((𝐂).plusProgram r.program)) (privIslandTabOrigL X 𝐁 𝐕 rail ws₂) tabSteps tabSteps'
        (kitForced X 𝐁 𝐕) c₁ F e ∧ inLen ((𝐂).plusProgram r.program) F = 1 ∧
        inLen ws₂ e = (portWordAt ws₂ I.leg).length) := by
    intro k p j kk F hmem hF _ hpl'
    have hw := legWords_of_mem_localWords (𝐂) K r hi hm hmem
    rw [PlusCatalogue.readoutMap] at hF
    unfold PlusCatalogue.occSelAt PlusCatalogue.occAt at hF
    obtain ⟨kr, hkr, rfl⟩ := Option.map_eq_some_iff.mp hF
    have hsel : Record.fwdOut (𝐂) K r i j 0 = false := by
      unfold Record.fwdOut; rw [hw]; simp [fwdOutLeg]
    have hbwd : Record.bwdOut (𝐂) K r i j 0 = false := by
      unfold Record.bwdOut; rw [hw]; simp
    have h0 : lg i j 0 ((𝐂).colourLetter s false) =
        .identity ((𝐂).leafAddr r.program ((𝐂).colourLetter s false), false) :=
      stdLegS_colour_of_legWords (𝐂) K r hS hw rfl hsel hbwd
    rw [wrapOcc_readoutLeafC_top (𝐂) r.program (lg i j) kr _ _ _ h0]
    obtain ⟨kd, hkd⟩ := Option.isSome_iff_exists.mp (kitDec_isSome X 𝐁 𝐕 _ k (by rw [hkr]; rfl))
    have hkdi := kitDec_input_nil X hkd
    have hkdo := kitDec_output_of_readout X _ hkr hkd
    have hdecI : I.dec (𝐄.decL s k) = some kd := by rw [hI]; exact hkd
    refine ⟨_, islandBody_dec _ _ kk _ hdecI, ?_⟩
    have hZl : ∀ a ∈ 𝐁.wl (𝐁.block s k), a ∈ (𝐂).letters := fun a ha =>
      (𝐂).wl_listed ((𝐂).readoutWire s k) a ha
    have hcross : SymPlGH.Record.Direct.crossWord W (wordPorts (𝐄.leafP r.program) (𝐁.wl (𝐁.block s k))) =
        𝐁.wl (𝐁.block s k) := crossWord_wordPorts_top _ fun a ha => hcw1 a (hZl a ha)
    have hI' := hI
    obtain ⟨hpw0, hpw1⟩ := islandPlaced_dec hpl'
    have hpw : portWordAt ws₂ (I.wp kk) = 𝐁.wl (𝐁.block s k) := hpw0.trans hcross
    have hpV : portWordAt ws₂ I.aV = [(𝐂).colourLetter s true] := by
      rw [hI]
      show portWordAt ws₂ ((𝐂).leafAddr r.program
        (((𝐂).colourLetter s false).1, !((𝐂).colourLetter s false).2), false) = _
      rw [hAbar, hws₂ _ (hlt _)]
      simp only [portWordAt, Bool.false_eq_true, ↓reduceIte, (𝐂).word_leafAddr r.program _ hVmem]
    have hpa : portWordAt ws₂ (I.a, false) = [(𝐂).colourLetter s false] := by
      rw [hI]
      show portWordAt ws₂ ((𝐂).leafAddr r.program ((𝐂).colourLetter s false), false) = _
      rw [hws₂ _ (hlt _)]
      simp only [portWordAt, Bool.false_eq_true, ↓reduceIte, (𝐂).word_leafAddr r.program _ hAmem]
    have hrw := (𝐂).readout_words s k kr hkr
    have lp₁ : (portWordAt ws₂ (I.wp (kk + 1))).length = (𝐁.wl (𝐁.block s k)).length + 2 := by
      rw [hpw1, length_crossWord_cat, length_crossWord_cat, show 𝐄.decZ s k = 𝐁.wl (𝐁.block s k) from rfl, hcross]
      simp only [SymPlGH.Record.Direct.crossWord, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [hAbar, hcw1 _ hVmem, hcw1 _ hAmem]
      simp; omega
    have hlabD : ∀ Z', I.labDl Z' = coreLabel (𝕋) (𝕋).islandLabel (.dl s) := by intro Z'; rw [hI]; rfl
    refine ⟨origRel_leaf hact1 hactOne (lg i j) (𝐁.wl (𝐁.block s k)) kr kd _ _ I.aV (I.wp kk) I.empty
      (I.wp (kk + 1)) (I.wp kk) I.a (I.labDl (𝐄.decZ s k)) (𝐐.X.letterOf ((𝐂).colourLetter s true))
      (𝐐.X.letterOf ((𝐂).colourLetter s false)) (hσ s true) (hσ s false) ?_ ?_
      (fun o a' _ => hpiece i j o a')
      (fun o a' ha => outLettersC_stdLegS (𝐂) r.program _ _ i j o a' (hZl a' ha))
      (fun o a' _ => nVars_stdLegS (𝐂) r.program _ _ i j o a') hrw.2
      (kit_readout_not_forced X 𝐁 𝐕 _ k kr hkr) ?_ ?_ ?_
      ?_ hkdi ?_ ?_ ?_, ?_, ?_⟩
    · simp only [portWordAt, Bool.false_eq_true, ↓reduceIte, (𝐂).word_leafAddr r.program _ hAmem, List.map_cons,
        List.map_nil]
    · simp only [portWordAt, Bool.false_eq_true, ↓reduceIte, (𝐂).word_emptyAddr r.program, List.map_nil]
    · rw [hpV]; exact congrArg (fun f => [f ((𝐂).colourLetter s true)]) hlo
    · rw [hpa]; exact congrArg (fun f => [f ((𝐂).colourLetter s false)]) hlo
    · rw [hpw]; exact congrArg (fun f => List.map f _) hlo
    · rw [hI]
      show (portWordAt ws₂ ((𝐂).emptyAddr r.program, false)).map (𝐗).letterOf = []
      rw [hws₂ _ (emptyAddr_lt_plusProgram (𝐂) r.program)]
      simp only [portWordAt, Bool.false_eq_true, ↓reduceIte, (𝐂).word_emptyAddr r.program, List.map_nil]
    · refine hkdo.trans ?_
      rw [List.map_append, hcf]; rfl
    · rw [hpw]; exact congrArg (fun f => List.map f _) hlo
    · intro _ k' hk'
      have hlf : coreLeafL (𝐤) (I.labDl (𝐄.decZ s k)) = true := by rw [hlabD]; exact coreLeafL_labDl X s
      simp only [privIslandTabOrigL, hlf, ↓reduceIte, leafOrig, List.getD_eq_getElem?_getD, List.getElem?_map]
      rw [List.getElem?_range (by rw [hpw]; exact hk')]
      simp only [Option.map_some, Option.getD_some]
      rw [if_pos (by rw [lp₁]; omega)]
    · simp [readoutLeafC, inLen, portWordAt, (𝐂).word_leafAddr r.program _ hAmem, (𝐂).word_emptyAddr r.program]
    · rw [hlegL]
      simp [decoderLeafC, decoderExpr, inLen, hpV, hpa, hkdi]
  -- the induction
  obtain ⟨e, he, hrel⟩ := rel_treeMap (𝐂) r.program lg i s I ((𝐂).plusProgram r.program).word (𝐄.decL s) (𝐄.decZ s)
    (𝐄.leafP r.program) W (fun F e => (OrigRel TL code act 𝐐.X (𝐗) ((𝐂).plusProgram r.program) ws₂ letterCup letterCup'
        (plusTabOrig ((𝐂).plusProgram r.program)) (privIslandTabOrigL X 𝐁 𝐕 rail ws₂) tabSteps tabSteps'
        (kitForced X 𝐁 𝐕) c₁ F e ∧ inLen ((𝐂).plusProgram r.program) F = 1 ∧
        inLen ws₂ e = (portWordAt ws₂ I.leg).length)) hb
    (RTree.localWords (𝐂) s t 2).1 dupC hdup
    (fun F₁ e₁ Ls h₁ hL => rel_forestG (fun F e => (OrigRel TL code act 𝐐.X (𝐗) ((𝐂).plusProgram r.program) ws₂ letterCup letterCup'
        (plusTabOrig ((𝐂).plusProgram r.program)) (privIslandTabOrigL X 𝐁 𝐕 rail ws₂) tabSteps tabSteps'
        (kitForced X 𝐁 𝐕) c₁ F e ∧ inLen ((𝐂).plusProgram r.program) F = 1 ∧
        inLen ws₂ e = (portWordAt ws₂ I.leg).length)) dupC _ (fun h => treeVars_of_topRel h.1.1)
      (fun hA hB => ⟨origRel_prod hTV hTV' hactOne dupC _ hdupU hfd hnd hdupN hdupIn hdupTop _ _ _ hdpIn hA.1 hB.1,
        hdupLen, rfl⟩)
      (fun hvA hvB hvC h => ⟨origRel_reassoc hTV hactOne hactMul hactComp dupC _ hdupU hfd hnd hdupN hdupIn hdupTop
        hdupO hvA hvB hvC h.1, hdupLen, h.2.2⟩)
      (fun hvA hvB => treeVars_dup dupC _ hdupU hnd hdupN hdupIn hvA hvB) F₁ e₁ Ls h₁ hL)
    hstrip hleaf t 2 0 tm j' htm (fun x hx => hx) hcov hpl
  exact ⟨e, he, hrel⟩

end Kit

end SymPlGH.Paper.Section14Record
