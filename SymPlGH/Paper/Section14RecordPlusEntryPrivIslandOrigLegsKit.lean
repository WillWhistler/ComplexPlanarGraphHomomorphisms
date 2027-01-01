module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandOrigLegs
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandOrigKit

/-!
# The outputs of occurrences of the tree of a detached tree at the kit (Section 14.10; proof of Lemma 14.23)

At the kit, every output letter of the tree of a covered detached tree whose origin is the output of an occurrence is
the letter of an identity leg of a listed readout (`kit_legOut_tree`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Paper.Section14RecordKit
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open PlanarCounting.Statement (ExactFieldPresentation)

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

variable {RT : RecordDatum 𝐐.L} {H : Type} [Group H] (TL : LiftedLetters RT 𝐐.R.letters H) {d : ℕ}
  (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms) (rail : Letter → Bool)
  (hlo : (𝐗).letterOf = 𝐐.X.letterOf) (c₁ : Fin d) (hc₁ : Expr.decodePerm code c₁ = some 1)
  (hact1 : ∀ g, act 1 g = g) (hactOne : ∀ t, act t 1 = 1) (hactMul : ∀ t g h, act t (g * h) = act t g * act t h)
  (hactComp : ∀ s t g, act (s * t) g = act s (act t g))
  (hσ : ∀ s c, TL.σ (𝐐.X.letterOf ((𝐂).colourLetter s c)) = 1)

include hlo hc₁ hact1 hactOne hactMul hactComp hσ in
set_option maxHeartbeats 8000000 in
/-- **The outputs of occurrences of the tree of a detached tree are written by identity legs** at the kit. -/
theorem kit_legOut_tree (K : RecordKit) (r : Record) (hb : Backward r.program) (starts : ℕ → ℕ → ℕ → Bool)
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
      LegOut 𝐐.X ((𝐂).plusProgram r.program) letterCup (plusTabOrig ((𝐂).plusProgram r.program)) tabSteps tm := by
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
  have hdupO' : ∀ (vb tb : ℕ), ∀ x ∈ outOrigins 𝐐.X ((𝐂).plusProgram r.program) letterCup
      (plusTabOrig ((𝐂).plusProgram r.program)) dupC vb tb, x = .occOut := by
    intro vb tb x hx
    rw [← fst_outFlowL TL code act (inPC TL 𝐐.X ((𝐂).plusProgram r.program))
      (outPC TL 𝐐.X ((𝐂).plusProgram r.program)) 𝐐.X ((𝐂).plusProgram r.program) letterCup
      (plusTabOrig ((𝐂).plusProgram r.program)) 1 dupC vb tb []] at hx
    obtain ⟨x', hx', rfl⟩ := List.mem_map.mp hx
    exact hdupO 1 vb tb [] x' hx'
  -- the crossing nodes
  have hstrip : ∀ (p : ℕ) (b : Bool) (c : GPTree) (kk : ℕ) (cj e : CExpr 𝐐.R.signature), p < r.program.length →
      IslandPlaced I ws₂ W (𝐄.leafP r.program) ((𝐂).colourLetter s false) (𝐄.decZ s) kk
        (.strip ((𝐂).nodePort r.program p b) c) → (LegOut 𝐐.X ((𝐂).plusProgram r.program) letterCup (plusTabOrig ((𝐂).plusProgram r.program)) tabSteps cj ∧ inLen ((𝐂).plusProgram r.program) cj = 1) → (LegOut 𝐐.X ((𝐂).plusProgram r.program) letterCup (plusTabOrig ((𝐂).plusProgram r.program)) tabSteps ((𝐂).crossNodeC r.program s ((𝐂).flatAddr r.program p, b) ((𝐂).flatAddr r.program p, !b) cj) ∧ inLen ((𝐂).plusProgram r.program) ((𝐂).crossNodeC r.program s ((𝐂).flatAddr r.program p, b) ((𝐂).flatAddr r.program p, !b) cj) = 1) := by
    intro p b c kk cj e hp _ hT
    have hnp : (𝐂).nodePort r.program p b = ((𝐂).flatAddr r.program p, b) := by
      unfold PlusCatalogue.nodePort; rw [if_pos hp]
    have hYd : (portWordAt ((𝐂).plusProgram r.program) ((𝐂).flatAddr r.program p, !b)).length =
        (portWordAt ((𝐂).plusProgram r.program) ((𝐂).flatAddr r.program p, b)).length := by
      cases b <;> simp [portWordAt, WordNode.dualWord]
    have hpC : (portWordAt ((𝐂).plusProgram r.program) ((𝐂).colourPort r.program s false)).length = 1 := by
      simp [PlusCatalogue.colourPort, portWordAt, (𝐂).word_leafAddr r.program _ hAmem]
    unfold PlusCatalogue.crossNodeC
    refine ⟨legOut_strip _ _ _ _ hYd (fun vb tb k hk => ?_) ?_ ?_ hT.1, ?_⟩
    · obtain ⟨i, hi⟩ := outFlowL_crossRight_single (𝐂) r.program (T := TL) (code := code) (act := act)
        (inProgram := inPC TL 𝐐.X ((𝐂).plusProgram r.program)) (outP := outPC TL 𝐐.X ((𝐂).plusProgram r.program))
        (X := 𝐐.X) (letterCup := letterCup) (tabOrig := plusTabOrig ((𝐂).plusProgram r.program)) hactOne s false _
        1 vb tb [] k hk
      exact ⟨i, by rw [← fst_getD_outFlowL (T := TL) (code := code) (act := act)
        (inProgram := inPC TL 𝐐.X ((𝐂).plusProgram r.program)) (outP := outPC TL 𝐐.X ((𝐂).plusProgram r.program)) 1 _ vb tb
        [] k, hi]⟩
    · rw [hT.2]
      simp [PlusCatalogue.crossRight, outLettersC, PlusCatalogue.colourPort, portWordAt,
        (𝐂).word_leafAddr r.program _ hAmem]
    · rw [hpC]
      simp [PlusCatalogue.crossRight, PlusCatalogue.crossRight1, PlusCatalogue.crossPinv, PlusCatalogue.idPorts,
        inLen, PlusCatalogue.colourPort, portWordAt, (𝐂).word_leafAddr r.program _ hAmem,
        (𝐂).word_emptyAddr r.program]
    · simp [inLen, PlusCatalogue.colourPort, portWordAt, (𝐂).word_leafAddr r.program _ hAmem]
  -- the leaves
  have hleaf : ∀ (k p j kk : ℕ) (F : CExpr 𝐐.R.signature),
      (j, [(𝐂).colourLetter s false], (𝐂).wl ((𝐂).readoutWire s k)) ∈ (RTree.localWords (𝐂) s t 2).1 →
      (𝐂).readoutMap r.program lg i s k 0 p j = some F → (𝐂).ReadoutCovered r.program s k 0 p →
      IslandPlaced I ws₂ W (𝐄.leafP r.program) ((𝐂).colourLetter s false) (𝐄.decZ s) kk (.dec k) →
      ∃ e, islandBody I (.dec (𝐄.decL s k) (𝐄.decZ s k)) kk = some e ∧ (LegOut 𝐐.X ((𝐂).plusProgram r.program) letterCup (plusTabOrig ((𝐂).plusProgram r.program)) tabSteps F ∧ inLen ((𝐂).plusProgram r.program) F = 1) := by
    intro k p j kk F hmem hF _ _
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
    have hdecI : I.dec (𝐄.decL s k) = some kd := by rw [hI]; exact hkd
    refine ⟨_, islandBody_dec _ _ kk _ hdecI, ?_⟩
    have hZl : ∀ a ∈ 𝐁.wl (𝐁.block s k), a ∈ (𝐂).letters := fun a ha =>
      (𝐂).wl_listed ((𝐂).readoutWire s k) a ha
    have hlgL : ∀ o a', a' ∈ 𝐁.wl (𝐁.block s k) → (outLettersC 𝐐.X ((𝐂).plusProgram r.program) (lg i j o a')).length = 1 :=
      fun o a' ha => by rw [outLettersC_stdLegS (𝐂) r.program _ _ i j o a' (hZl a' ha)]; rfl
    have hoLC := outLettersC_legChain (lg i j) ((𝐂).emptyAddr r.program, false)
      (by simp only [portWordAt, Bool.false_eq_true, ↓reduceIte, (𝐂).word_emptyAddr r.program, List.map_nil]) 1
      (𝐁.wl (𝐁.block s k)) (fun o a' ha => outLettersC_stdLegS (𝐂) r.program _ _ i j o a' (hZl a' ha))
    refine ⟨legOut_leaf (lg i j) (𝐁.wl (𝐁.block s k)) kr _ _ (fun o a' _ => hpiece i j o a') hlgL
      (by rw [hoLC, List.length_map]), ?_⟩
    simp [readoutLeafC, inLen, portWordAt, (𝐂).word_leafAddr r.program _ hAmem, (𝐂).word_emptyAddr r.program]
  -- the induction
  have hforestL : ∀ (F₁ : CExpr 𝐐.R.signature) (Ls : List (CExpr 𝐐.R.signature)), (LegOut 𝐐.X ((𝐂).plusProgram r.program) letterCup (plusTabOrig ((𝐂).plusProgram r.program)) tabSteps F₁ ∧ inLen ((𝐂).plusProgram r.program) F₁ = 1) →
      (∀ G ∈ Ls, (LegOut 𝐐.X ((𝐂).plusProgram r.program) letterCup (plusTabOrig ((𝐂).plusProgram r.program)) tabSteps G ∧ inLen ((𝐂).plusProgram r.program) G = 1)) → (LegOut 𝐐.X ((𝐂).plusProgram r.program) letterCup (plusTabOrig ((𝐂).plusProgram r.program)) tabSteps (pubForest dupC F₁ Ls) ∧ inLen ((𝐂).plusProgram r.program) (pubForest dupC F₁ Ls) = 1) := by
    intro F₁ Ls h₁ hL
    refine ⟨legOut_pubForest dupC hdupO' F₁ Ls h₁.1 fun G hG => (hL G hG).1, ?_⟩
    cases Ls with
    | nil => exact h₁.2
    | cons G rest => exact hdupLen
  obtain ⟨e, he, hrel⟩ := rel_treeMap (𝐂) r.program lg i s I ((𝐂).plusProgram r.program).word (𝐄.decL s) (𝐄.decZ s)
    (𝐄.leafP r.program) W (fun F _ => (LegOut 𝐐.X ((𝐂).plusProgram r.program) letterCup (plusTabOrig ((𝐂).plusProgram r.program)) tabSteps F ∧ inLen ((𝐂).plusProgram r.program) F = 1)) hb
    (RTree.localWords (𝐂) s t 2).1 dupC hdup
    (fun F₁ e₁ Ls h₁ hL => hforestL F₁ (Ls.map Prod.fst) h₁ (fun G hG => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hG
      exact hL q hq))
    hstrip hleaf t 2 0 tm j' htm (fun x hx => hx) hcov hpl
  exact ⟨e, he, hrel.1⟩

end Kit

end SymPlGH.Paper.Section14Record
