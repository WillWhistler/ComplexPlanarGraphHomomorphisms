module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandOrigTurnKitTree
public import SymPlGH.Paper.Section14RecordPlusEntryIslandKitTreeTA2
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandOrigTurnCupSlices
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandStripTurnsKit

/-!
# The agreement of the turn tuples of an island tree from the agreement of its second cups (Section 14.10; proof of
Lemma 14.23)

At the kit, at a public tuple where the links between the turn slots of the tree of a detached tree hold, the
agreement of the second cups of the tree (`islandCupTA`) on the slice of the tree gives the agreement of its turn tuples
(`islandTA`, `kit_islandTA_of_cupTA`): at every crossing node the first and the second cup carry one value at the dual
letters (the cap of the inverse crossing joins them), so the turn slots at the crossing agree with those of the strip
table (`stripTurnsAgree_plus`); the links hold at every subtree on its slice, through the crossing nodes and the forests.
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

set_option maxHeartbeats 8000000 in
/-- **The agreement of the second cups gives the agreement of the turn tuples** of the tree of a detached tree and of the
enlarged recursion of its tree of the strand at the kit: at a public tuple where the links between the turn slots of
the tree hold, on the slice of the tree, at every crossing node the turn slots agree with those of the strip table
when the cup of the inverse crossing does. -/
theorem kit_islandTA_of_cupTA
    {RT : RecordDatum 𝐐.L} {H : Type} [Group H] (TL : LiftedLetters RT 𝐐.R.letters H) {d : ℕ}
    (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms) (rail : Letter → Bool)
    (hlo : (𝐗).letterOf = 𝐐.X.letterOf) (c₁ : Fin d) (hc₁ : Expr.decodePerm code c₁ = some 1)
    (hact1 : ∀ g, act 1 g = g) (hactOne : ∀ t, act t 1 = 1) (hactMul : ∀ t g h, act t (g * h) = act t g * act t h)
    (hactComp : ∀ s t g, act (s * t) g = act s (act t g))
    (hσ : ∀ s c, TL.σ (𝐐.X.letterOf ((𝐂).colourLetter s c)) = 1)
    (K : RecordKit) (r : Record) (hb : Backward r.program) (starts : ℕ → ℕ → ℕ → Bool)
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
    (carries : Fin 𝐐.R.signature.coupons → Bool) (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc))
    (hlegC : portWordAt ws₂ I.leg = SymPlGH.Record.Direct.crossWord W
      (legPorts (𝐄.leafP r.program) ((𝐂).colourLetter ((𝐂).side m) false)))
    (hleg : ∀ a ∈ portWordAt ws₂ I.leg, TL.σ ((𝐗).letterOf a) = 1)
    (hpl : IslandPlaced I ws₂ W (𝐄.leafP r.program) ((𝐂).colourLetter ((𝐂).side m) false) (𝐄.decZ ((𝐂).side m)) 0
      ((𝐂).detachedP r.program t))
    (hcov : (𝐂).TreeCovered r.program ((𝐂).side m) t) {tm : CExpr 𝐐.R.signature} {j' : ℕ}
    (htm : (𝐂).treeMap r.program ((𝐂).stdLegS r.program (Record.fwdOut (𝐂) K r) starts) i ((𝐂).side m) t 2 =
      some (tm, j')) :
    ∀ (ρ : H) (vb tb : ℕ) (y tR t' : List (Fin d)),
      ClosedTurns TL code act (inPC TL 𝐐.X ((𝐂).plusProgram r.program)) (outPC TL 𝐐.X ((𝐂).plusProgram r.program))
        𝐐.X ((𝐂).plusProgram r.program) letterCup carries (plusTabOrig ((𝐂).plusProgram r.program)) tabSteps ρ tm vb tb y tR →
      islandCupTA (𝐂) 𝐐.X (𝐗) r.program ((𝐂).plusProgram r.program) ws₂ letterCup letterCup' ((𝐂).side m) I
        ((𝐂).plusProgram r.program).word ((𝐂).stdLegS r.program (Record.fwdOut (𝐂) K r) starts) i
        (𝐄.decL ((𝐂).side m)) (𝐄.decZ ((𝐂).side m)) t 2 0
        ((tR.drop tb).take (nTurns 𝐐.X ((𝐂).plusProgram r.program) letterCup tm)) t' →
      islandTA (𝐂) 𝐐.X (𝐗) r.program ((𝐂).plusProgram r.program) ws₂ letterCup letterCup' ((𝐂).side m) I
        ((𝐂).plusProgram r.program).word ((𝐂).stdLegS r.program (Record.fwdOut (𝐂) K r) starts) i
        (𝐄.decL ((𝐂).side m)) (𝐄.decZ ((𝐂).side m)) t 2 0
        ((tR.drop tb).take (nTurns 𝐐.X ((𝐂).plusProgram r.program) letterCup tm)) t' := by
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
  have hdupT : nTurns 𝐐.X ((𝐂).plusProgram r.program) letterCup dupC = 0 :=
    nTurns_wrapOcc_idLegs (𝐂) r.program kd₃ _ _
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
  have hstrip : ∀ (p : ℕ) (b : Bool) (c : GPTree) (kk : ℕ) (cj e : CExpr 𝐐.R.signature)
      (TA TB : List (Fin d) → List (Fin d) → Prop), p < r.program.length →
      IslandPlaced I ws₂ W (𝐄.leafP r.program) ((𝐂).colourLetter s false) (𝐄.decZ s) kk
        (.strip ((𝐂).nodePort r.program p b) c) →
      (inLen ws₂ e = (portWordAt ws₂ I.leg).length ∧ ∀ (ρ : H) (vb tb : ℕ) (y tR t' : List (Fin d)),
        ClosedTurns TL code act (inPC TL 𝐐.X ((𝐂).plusProgram r.program)) (outPC TL 𝐐.X ((𝐂).plusProgram r.program))
        𝐐.X ((𝐂).plusProgram r.program) letterCup carries (plusTabOrig ((𝐂).plusProgram r.program)) tabSteps ρ cj vb tb y tR →
        TB ((tR.drop tb).take (nTurns 𝐐.X ((𝐂).plusProgram r.program) letterCup cj)) t' →
        TA ((tR.drop tb).take (nTurns 𝐐.X ((𝐂).plusProgram r.program) letterCup cj)) t') →
      (inLen ws₂ (stripNodeC I (SymPlGH.Record.Direct.portWord ((𝐂).plusProgram r.program).word ((𝐂).nodePort r.program p b)) kk e) = (portWordAt ws₂ I.leg).length ∧ ∀ (ρ : H) (vb tb : ℕ) (y tR t' : List (Fin d)),
        ClosedTurns TL code act (inPC TL 𝐐.X ((𝐂).plusProgram r.program)) (outPC TL 𝐐.X ((𝐂).plusProgram r.program))
        𝐐.X ((𝐂).plusProgram r.program) letterCup carries (plusTabOrig ((𝐂).plusProgram r.program)) tabSteps ρ ((𝐂).crossNodeC r.program s ((𝐂).flatAddr r.program p, b) ((𝐂).flatAddr r.program p, !b) cj) vb tb y tR →
        (islandCupStripTA (𝐂) 𝐐.X (𝐗) r.program ((𝐂).plusProgram r.program) ws₂ letterCup letterCup' s I
          ((𝐂).plusProgram r.program).word p b kk cj e TB) ((tR.drop tb).take (nTurns 𝐐.X ((𝐂).plusProgram r.program) letterCup ((𝐂).crossNodeC r.program s ((𝐂).flatAddr r.program p, b) ((𝐂).flatAddr r.program p, !b) cj))) t' →
        (islandStripTA (𝐂) 𝐐.X (𝐗) r.program ((𝐂).plusProgram r.program) ws₂ letterCup letterCup' s I
          ((𝐂).plusProgram r.program).word p b kk cj e TA) ((tR.drop tb).take (nTurns 𝐐.X ((𝐂).plusProgram r.program) letterCup ((𝐂).crossNodeC r.program s ((𝐂).flatAddr r.program p, b) ((𝐂).flatAddr r.program p, !b) cj))) t') := by
    intro p b c kk cj e TA TB hp hpl' hT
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
    have hnN : nTurns 𝐐.X ((𝐂).plusProgram r.program) letterCup
        ((𝐂).crossNodeC r.program s ((𝐂).flatAddr r.program p, b) ((𝐂).flatAddr r.program p, !b) cj) =
        nTurns 𝐐.X ((𝐂).plusProgram r.program) letterCup
          (.tensor (.identity ((𝐂).colourPort r.program s false)) (.cup ((𝐂).flatAddr r.program p, b))) +
        nTurns 𝐐.X ((𝐂).plusProgram r.program) letterCup
          ((𝐂).crossRight r.program s false [((𝐂).flatAddr r.program p, b)]) +
        nTurns 𝐐.X ((𝐂).plusProgram r.program) letterCup cj := by
      unfold PlusCatalogue.crossNodeC
      simp only [SymPlGH.Evaluation.Odd.Record.nTurns_comp, SymPlGH.Evaluation.Odd.Record.nTurns_tensor,
        SymPlGH.Evaluation.Odd.Record.nTurns_identity]
      omega
    refine ⟨rfl, ?_⟩
    intro ρ vb tb y tR t' hC hTB
    unfold islandCupStripTA at hTB
    obtain ⟨h2, hTB⟩ := hTB
    unfold islandStripTA
    refine ⟨stripTurnsAgree_plus (𝐂) r.program hactOne s ((𝐂).flatAddr r.program p, b) (flatAddr_lt_n1 (𝐂) hp)
      (plusCapsReadC _ _ _ _ _ _) cj ρ vb tb tR hC _ I.leg (I.wp (kk + 2)) (I.wp kk) e (portWordAt ws₂ I.leg).length t'
      hT.1 lw0 h2, ?_⟩
    have hC₁ := hC
    unfold PlusCatalogue.crossNodeC at hC₁
    have hC' := closedTurns_tensor_left (closedTurns_tensor_right (closedTurns_comp_right (closedTurns_comp_right hC₁)))
    have ho : tb + nTurns 𝐐.X ((𝐂).plusProgram r.program) letterCup
          (.tensor (.identity ((𝐂).colourPort r.program s false)) (.cup ((𝐂).flatAddr r.program p, b))) +
        nTurns 𝐐.X ((𝐂).plusProgram r.program) letterCup
          (.tensor ((𝐂).crossRight r.program s false [((𝐂).flatAddr r.program p, b)])
            (.identity ((𝐂).flatAddr r.program p, !b))) +
        nTurns 𝐐.X ((𝐂).plusProgram r.program) letterCup (.identity ((𝐂).flatAddr r.program p, b)) =
        tb + (nTurns 𝐐.X ((𝐂).plusProgram r.program) letterCup
          (.tensor (.identity ((𝐂).colourPort r.program s false)) (.cup ((𝐂).flatAddr r.program p, b))) +
        nTurns 𝐐.X ((𝐂).plusProgram r.program) letterCup
          ((𝐂).crossRight r.program s false [((𝐂).flatAddr r.program p, b)])) := by
      simp only [SymPlGH.Evaluation.Odd.Record.nTurns_tensor, SymPlGH.Evaluation.Odd.Record.nTurns_identity]
      omega
    rw [ho] at hC'
    have hss := slice_slice tR tb (nTurns 𝐐.X ((𝐂).plusProgram r.program) letterCup
        ((𝐂).crossNodeC r.program s ((𝐂).flatAddr r.program p, b) ((𝐂).flatAddr r.program p, !b) cj))
      (nTurns 𝐐.X ((𝐂).plusProgram r.program) letterCup
          (.tensor (.identity ((𝐂).colourPort r.program s false)) (.cup ((𝐂).flatAddr r.program p, b))) +
        nTurns 𝐐.X ((𝐂).plusProgram r.program) letterCup
          ((𝐂).crossRight r.program s false [((𝐂).flatAddr r.program p, b)]))
      (nTurns 𝐐.X ((𝐂).plusProgram r.program) letterCup cj) (by rw [hnN])
    rw [hss] at hTB ⊢
    exact hT.2 _ _ _ y tR _ hC' hTB
  -- the leaves
  have hleaf : ∀ (k p j kk : ℕ) (F : CExpr 𝐐.R.signature),
      (j, [(𝐂).colourLetter s false], (𝐂).wl ((𝐂).readoutWire s k)) ∈ (RTree.localWords (𝐂) s t 2).1 →
      (𝐂).readoutMap r.program lg i s k 0 p j = some F → (𝐂).ReadoutCovered r.program s k 0 p →
      IslandPlaced I ws₂ W (𝐄.leafP r.program) ((𝐂).colourLetter s false) (𝐄.decZ s) kk (.dec k) →
      ∃ e, islandBody I (.dec (𝐄.decL s k) (𝐄.decZ s k)) kk = some e ∧
        (inLen ws₂ e = (portWordAt ws₂ I.leg).length ∧ ∀ (ρ : H) (vb tb : ℕ) (y tR t' : List (Fin d)),
        ClosedTurns TL code act (inPC TL 𝐐.X ((𝐂).plusProgram r.program)) (outPC TL 𝐐.X ((𝐂).plusProgram r.program))
        𝐐.X ((𝐂).plusProgram r.program) letterCup carries (plusTabOrig ((𝐂).plusProgram r.program)) tabSteps ρ F vb tb y tR →
        (fun _ _ => True) ((tR.drop tb).take (nTurns 𝐐.X ((𝐂).plusProgram r.program) letterCup F)) t' →
        (fun _ _ => True) ((tR.drop tb).take (nTurns 𝐐.X ((𝐂).plusProgram r.program) letterCup F)) t') := by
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
    refine ⟨_, islandBody_dec _ _ kk _ hdecI, ?_, fun _ _ _ _ _ _ _ h => h⟩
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
    rw [hlegL]
    simp [decoderLeafC, decoderExpr, inLen, hpV, hpa, hkdi]
  -- the forests
  have hpacc : ∀ (Ls : List (CExpr 𝐐.R.signature)) (x : CExpr 𝐐.R.signature),
      inLen ws₂ x = (portWordAt ws₂ I.leg).length →
      inLen ws₂ (privAcc (.table I.labDp I.leg I.leg2) x Ls) = (portWordAt ws₂ I.leg).length := by
    intro Ls
    induction Ls with
    | nil => exact fun x h => h
    | cons e Ls ih => exact fun x _ => ih _ rfl
  have hforest : ∀ (F₁ e₁ : CExpr 𝐐.R.signature) (TA₁ TB₁ : (List (Fin d) → List (Fin d) → Prop))
      (Ls Ls₂ : List (CExpr 𝐐.R.signature × CExpr 𝐐.R.signature × (List (Fin d) → List (Fin d) → Prop))),
      (Ls₂.map fun q => (q.1, q.2.1)) = (Ls.map fun q => (q.1, q.2.1)) →
      List.Forall₂ (fun q q₂ => (inLen ws₂ q.2.1 = (portWordAt ws₂ I.leg).length ∧ ∀ (ρ : H) (vb tb : ℕ) (y tR t' : List (Fin d)),
        ClosedTurns TL code act (inPC TL 𝐐.X ((𝐂).plusProgram r.program)) (outPC TL 𝐐.X ((𝐂).plusProgram r.program))
        𝐐.X ((𝐂).plusProgram r.program) letterCup carries (plusTabOrig ((𝐂).plusProgram r.program)) tabSteps ρ q.1 vb tb y tR →
        q₂.2.2 ((tR.drop tb).take (nTurns 𝐐.X ((𝐂).plusProgram r.program) letterCup q.1)) t' →
        q.2.2 ((tR.drop tb).take (nTurns 𝐐.X ((𝐂).plusProgram r.program) letterCup q.1)) t')) Ls Ls₂ →
      (inLen ws₂ e₁ = (portWordAt ws₂ I.leg).length ∧ ∀ (ρ : H) (vb tb : ℕ) (y tR t' : List (Fin d)),
        ClosedTurns TL code act (inPC TL 𝐐.X ((𝐂).plusProgram r.program)) (outPC TL 𝐐.X ((𝐂).plusProgram r.program))
        𝐐.X ((𝐂).plusProgram r.program) letterCup carries (plusTabOrig ((𝐂).plusProgram r.program)) tabSteps ρ F₁ vb tb y tR →
        TB₁ ((tR.drop tb).take (nTurns 𝐐.X ((𝐂).plusProgram r.program) letterCup F₁)) t' →
        TA₁ ((tR.drop tb).take (nTurns 𝐐.X ((𝐂).plusProgram r.program) letterCup F₁)) t') →
      (inLen ws₂ (privAcc (.table I.labDp I.leg I.leg2) e₁ (Ls.map fun q => q.2.1)) = (portWordAt ws₂ I.leg).length ∧ ∀ (ρ : H) (vb tb : ℕ) (y tR t' : List (Fin d)),
        ClosedTurns TL code act (inPC TL 𝐐.X ((𝐂).plusProgram r.program)) (outPC TL 𝐐.X ((𝐂).plusProgram r.program))
        𝐐.X ((𝐂).plusProgram r.program) letterCup carries (plusTabOrig ((𝐂).plusProgram r.program)) tabSteps ρ (pubForest dupC F₁ (Ls.map Prod.fst)) vb tb y tR →
        (accTA 𝐐.X ((𝐂).plusProgram r.program) letterCup (𝐗) ws₂ letterCup' (.identity (0, false))
          (.table I.labDp I.leg I.leg2) Ls₂ F₁ e₁ TB₁) ((tR.drop tb).take (nTurns 𝐐.X ((𝐂).plusProgram r.program) letterCup (pubForest dupC F₁ (Ls.map Prod.fst)))) t' →
        (accTA 𝐐.X ((𝐂).plusProgram r.program) letterCup (𝐗) ws₂ letterCup' (.identity (0, false))
          (.table I.labDp I.leg I.leg2) Ls F₁ e₁ TA₁) ((tR.drop tb).take (nTurns 𝐐.X ((𝐂).plusProgram r.program) letterCup (pubForest dupC F₁ (Ls.map Prod.fst)))) t') := by
    intro F₁ e₁ TA₁ TB₁ Ls Ls₂ hm hL h₁
    refine ⟨hpacc _ _ h₁.1, ?_⟩
    intro ρ vb tb y tR t' hC hacc
    have hcl := closedTurns_pubForest dupC hdupT tR (Ls.map Prod.fst) F₁ ρ vb tb hC
    have hN : nTurns 𝐐.X ((𝐂).plusProgram r.program) letterCup (pubForest dupC F₁ (Ls.map Prod.fst)) =
        sumTurnsL 𝐐.X ((𝐂).plusProgram r.program) letterCup Ls + nTurns 𝐐.X ((𝐂).plusProgram r.program) letterCup F₁ := by
      rw [nTurns_pubForest dupC hdupT, sumTurnsL, List.map_map]
      rfl
    rw [hN] at hacc ⊢
    refine accTA_transfer 𝐐.X ((𝐂).plusProgram r.program) letterCup (𝐗) ws₂ letterCup' _ tR tb Ls Ls₂ F₁ e₁ TA₁ TB₁ hm
      ?_ ?_ t' hacc
    · intro u hu
      obtain ⟨ρ', vb', hc⟩ := hcl.1
      have e0 : tb + ((Ls.map Prod.fst).map (nTurns 𝐐.X ((𝐂).plusProgram r.program) letterCup)).sum =
          tb + sumTurnsL 𝐐.X ((𝐂).plusProgram r.program) letterCup Ls := by
        rw [sumTurnsL, List.map_map]; rfl
      rw [e0] at hc
      exact h₁.2 ρ' vb' _ y tR u hc hu
    · intro i hi hi₂ u hu
      obtain ⟨ρ', vb', hc⟩ := hcl.2 i (by simpa using hi)
      have e0 : tb + (((Ls.map Prod.fst).drop (i + 1)).map (nTurns 𝐐.X ((𝐂).plusProgram r.program) letterCup)).sum =
          tb + sumTurnsL 𝐐.X ((𝐂).plusProgram r.program) letterCup (Ls.drop (i + 1)) := by
        rw [sumTurnsL, ← List.map_drop, List.map_map]; rfl
      rw [e0, List.getElem_map] at hc
      have hq := hL.get hi hi₂
      simp only [List.get_eq_getElem] at hq
      exact hq.2 ρ' vb' _ y tR u hc hu
  -- the induction
  obtain ⟨e, -, hrel⟩ := rel_treeMapT2 (𝐂) r.program lg i s I ((𝐂).plusProgram r.program).word (𝐄.decL s) (𝐄.decZ s)
    (𝐄.leafP r.program) W
    (islandStripTA (𝐂) 𝐐.X (𝐗) r.program ((𝐂).plusProgram r.program) ws₂ letterCup letterCup' s I
      ((𝐂).plusProgram r.program).word)
    (fun F₁ e₁ TA₁ L => accTA 𝐐.X ((𝐂).plusProgram r.program) letterCup (𝐗) ws₂ letterCup' (.identity (0, false))
      (.table I.labDp I.leg I.leg2) L F₁ e₁ TA₁)
    (islandCupStripTA (𝐂) 𝐐.X (𝐗) r.program ((𝐂).plusProgram r.program) ws₂ letterCup letterCup' s I
      ((𝐂).plusProgram r.program).word)
    (fun F₁ e₁ TA₁ L => accTA 𝐐.X ((𝐂).plusProgram r.program) letterCup (𝐗) ws₂ letterCup' (.identity (0, false))
      (.table I.labDp I.leg I.leg2) L F₁ e₁ TA₁)
    (fun F e TA TB => (inLen ws₂ e = (portWordAt ws₂ I.leg).length ∧ ∀ (ρ : H) (vb tb : ℕ) (y tR t' : List (Fin d)),
        ClosedTurns TL code act (inPC TL 𝐐.X ((𝐂).plusProgram r.program)) (outPC TL 𝐐.X ((𝐂).plusProgram r.program))
        𝐐.X ((𝐂).plusProgram r.program) letterCup carries (plusTabOrig ((𝐂).plusProgram r.program)) tabSteps ρ F vb tb y tR →
        TB ((tR.drop tb).take (nTurns 𝐐.X ((𝐂).plusProgram r.program) letterCup F)) t' →
        TA ((tR.drop tb).take (nTurns 𝐐.X ((𝐂).plusProgram r.program) letterCup F)) t')) hb
    (RTree.localWords (𝐂) s t 2).1 dupC hdup hforest hstrip hleaf t 2 0 tm j' htm (fun x hx => hx) hcov hpl
  exact hrel.2

end Kit

end SymPlGH.Paper.Section14Record
