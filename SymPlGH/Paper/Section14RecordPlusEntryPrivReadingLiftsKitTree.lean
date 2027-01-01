module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingLiftsForest
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandTopCLKitTree

/-!
# The tree of a detached tree and its enlarged tree at the kit keep the start data of the readers (Section 14.10;
Lemma 14.37)

At the kit of the route the island sites keep the start data of the readers (`LiftRel`) between the tree of a
detached tree of `D⁺` and the enlarged recursion of its tree of the strand in the island core (`kit_liftRel_tree`):
the equality tensor of three legs is one forced local tensor with identity legs and one variable of no kind, every
crossing node faces the enlarged strip on the same words, and every listed readout leaf (its colour leg without
reader) faces the enlarged leaf of its decoder, the colour letters twisting trivially.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Paper.Section14RecordKit
open SymPlGH.Evaluation.Odd.Record.EvenProg (outPC)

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

variable {RT : RecordDatum 𝐐.L} {H : Type} [Group H] (TL : LiftedLetters RT 𝐐.R.letters H) {d : ℕ} (c₁ : Fin d)
  (hσ : ∀ s c, TL.σ (𝐐.X.letterOf ((𝐂).colourLetter s c)) = 1)

/-- **The equality tensor of three legs with identity legs has one variable, of no kind.** -/
theorem varKinds_wrapOcc_idLegs (r : Record) (k : Fin 𝐐.R.signature.coupons) (u v : Word) :
    CExpr.varKinds ((𝐂).wrapOcc r.program ((𝐂).idLegs r.program) k u v) = [none] := by
  have hk0 : ∀ o w, CExpr.varKinds ((𝐂).readsAt r.program ((𝐂).idLegs r.program) o w) = [] := fun o w =>
    List.eq_nil_of_length_eq_zero (nVars_readsAt_idLegs (𝐂) r.program o w)
  simp [PlusCatalogue.wrapOcc, CExpr.varKinds, hk0]

include hσ in
set_option maxHeartbeats 4000000 in
/-- **The tree of a detached tree and the enlarged recursion of its tree of the strand keep the start data of the
readers** at the kit, for every list of starts at auxiliary legs. -/
theorem kit_liftRel_tree (K : RecordKit) (r : Record) (hb : Backward r.program) (starts : ℕ → ℕ → ℕ → Bool)
    (hS : StartsAux (𝐂) K r starts) {i : ℕ} {t : RTree} {w : ℕ} (hi : r.exprs.getD i (.cup 0) = .detached t w)
    {m : Letter} (hm : (K.detached t r.program w).src = [m]) (ws₂ : WordProgram)
    (hws₂ : ∀ p : ℕ × Bool, p.1 < ((𝐂).plusProgram r.program).length →
      portWordAt ws₂ p = portWordAt ((𝐂).plusProgram r.program) p)
    (W : ℕ → Word) (hW : ∀ j < ((𝐂).plusProgram r.program).length, W j = ((𝐂).plusProgram r.program).word j)
    (I : IslandPorts 𝐐.R.signature) (base lCl lCu lDp lSl : ℕ)
    (hI : I = islandPortsAt (𝐄.leafP r.program) ((𝐂).colourLetter ((𝐂).side m) false) (𝐄.decZ ((𝐂).side m))
      base ((𝐂).detachedP r.program t) ((𝐂).emptyAddr r.program, false) lCl lCu lDp lSl (𝐄.labDl ((𝐂).side m))
      (𝐄.decs ((𝐂).side m)))
    (hpl : IslandPlaced I ws₂ W (𝐄.leafP r.program) ((𝐂).colourLetter ((𝐂).side m) false) (𝐄.decZ ((𝐂).side m)) 0
      ((𝐂).detachedP r.program t))
    (hcov : (𝐂).TreeCovered r.program ((𝐂).side m) t) {tm : CExpr 𝐐.R.signature} {j' : ℕ}
    (htm : (𝐂).treeMap r.program ((𝐂).stdLegS r.program (Record.fwdOut (𝐂) K r) starts) i ((𝐂).side m) t 2 =
      some (tm, j')) :
    ∃ e, islandBody I (((𝐂).detachedP r.program t).toG ((𝐂).plusProgram r.program).word (𝐄.decL ((𝐂).side m))
        (𝐄.decZ ((𝐂).side m))) 0 = some e ∧
      LiftRel TL 𝐐.X ((𝐂).plusProgram r.program) ws₂ (kitForced X 𝐁 𝐕) c₁ tm e := by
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
  have hdupK : CExpr.varKinds dupC = [none] := varKinds_wrapOcc_idLegs X r kd₃ _ _
  -- the crossing nodes
  have hstrip : ∀ (p : ℕ) (b : Bool) (c : GPTree) (kk : ℕ) (cj e : CExpr 𝐐.R.signature), p < r.program.length →
      IslandPlaced I ws₂ W (𝐄.leafP r.program) ((𝐂).colourLetter s false) (𝐄.decZ s) kk
        (.strip ((𝐂).nodePort r.program p b) c) →
      LiftRel TL 𝐐.X ((𝐂).plusProgram r.program) ws₂ (kitForced X 𝐁 𝐕) c₁ cj e →
      LiftRel TL 𝐐.X ((𝐂).plusProgram r.program) ws₂ (kitForced X 𝐁 𝐕) c₁
        ((𝐂).crossNodeC r.program s ((𝐂).flatAddr r.program p, b) ((𝐂).flatAddr r.program p, !b) cj)
        (stripNodeC I (SymPlGH.Record.Direct.portWord ((𝐂).plusProgram r.program).word ((𝐂).nodePort r.program p b))
          kk e) := by
    intro p b c kk cj e hp hpl' hT
    have hnp : (𝐂).nodePort r.program p b = ((𝐂).flatAddr r.program p, b) := by
      unfold PlusCatalogue.nodePort; rw [if_pos hp]
    rw [hnp] at hpl'
    obtain ⟨-, hw0, hw1, -⟩ := islandPlaced_strip hpl'
    have hfl : (𝐂).flatAddr r.program p < ((𝐂).plusProgram r.program).length := by
      have := (𝐂).nodePort_lt r.program p b; rwa [hnp] at this
    have hWp : ∀ b', SymPlGH.Record.Direct.crossWord W [((𝐂).flatAddr r.program p, b')] =
        portWordAt ((𝐂).plusProgram r.program) ((𝐂).flatAddr r.program p, b') := by
      intro b'
      simp only [SymPlGH.Record.Direct.crossWord, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        SymPlGH.Record.Direct.portWord, portWordAt, hW _ hfl]
    unfold PlusCatalogue.crossNodeC stripNodeC
    exact liftRel_strip _ (cexprNoVars_crossRight (𝐂) r.program s false _) _ _ _ _ _ _ _ _
      (by rw [hw0, hWp]) (by rw [hw1, hWp]) hT
  -- the leaves
  have hleaf : ∀ (k p j kk : ℕ) (F : CExpr 𝐐.R.signature),
      (j, [(𝐂).colourLetter s false], (𝐂).wl ((𝐂).readoutWire s k)) ∈ (RTree.localWords (𝐂) s t 2).1 →
      (𝐂).readoutMap r.program lg i s k 0 p j = some F → (𝐂).ReadoutCovered r.program s k 0 p →
      IslandPlaced I ws₂ W (𝐄.leafP r.program) ((𝐂).colourLetter s false) (𝐄.decZ s) kk (.dec k) →
      ∃ e, islandBody I (.dec (𝐄.decL s k) (𝐄.decZ s k)) kk = some e ∧
        LiftRel TL 𝐐.X ((𝐂).plusProgram r.program) ws₂ (kitForced X 𝐁 𝐕) c₁ F e := by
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
    have hWleaf : ∀ a ∈ (𝐂).letters, W ((𝐂).leafAddr r.program a) = [a] := fun a ha => by
      rw [hW _ (leafAddr_lt_plusProgram (𝐂) r.program _), (𝐂).word_leafAddr r.program _ ha]
    have hcw1 : ∀ a ∈ (𝐂).letters, SymPlGH.Record.Direct.portWord W (𝐄.leafP r.program a) = [a] :=
      fun a ha => by unfold SymPlGH.Record.Direct.portWord; exact hWleaf a ha
    have hcross : SymPlGH.Record.Direct.crossWord W (wordPorts (𝐄.leafP r.program) (𝐁.wl (𝐁.block s k))) =
        𝐁.wl (𝐁.block s k) := crossWord_wordPorts_top _ fun a ha => hcw1 a (hZl a ha)
    have hI' := hI
    obtain ⟨hpw0, -⟩ := islandPlaced_dec hpl'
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
    refine liftRel_leaf TL ((𝐂).plusProgram r.program) ws₂ (kitForced X 𝐁 𝐕) c₁ (lg i j) (𝐁.wl (𝐁.block s k)) kr kd
      _ _ I.aV (I.wp kk) I.empty (I.wp (kk + 1)) (I.wp kk) I.a (𝐄.labDl s)
      (𝐐.X.letterOf ((𝐂).colourLetter s true)) (𝐐.X.letterOf ((𝐂).colourLetter s false)) (hσ s true) (hσ s false) ?_
      (fun o a' ha => ⟨⟨hpiece i j o a', nVars_stdLegS (𝐂) r.program _ _ i j o a'⟩,
        outLettersC_stdLegS (𝐂) r.program _ _ i j o a' (hZl a' ha)⟩)
      (kit_readout_not_forced X 𝐁 𝐕 _ k kr hkr) (by rw [hpV]; rfl) (by rw [hpa]; rfl) hkdi ?_ (by rw [hpw])
    · simp only [portWordAt, Bool.false_eq_true, ↓reduceIte, (𝐂).word_emptyAddr r.program]
    · refine hkdo.trans ?_
      rw [List.map_append, hcf]; rfl
  -- the induction
  obtain ⟨e, he, hrel⟩ := rel_treeMap (𝐂) r.program lg i s I ((𝐂).plusProgram r.program).word (𝐄.decL s) (𝐄.decZ s)
    (𝐄.leafP r.program) W (LiftRel TL 𝐐.X ((𝐂).plusProgram r.program) ws₂ (kitForced X 𝐁 𝐕) c₁) hb
    (RTree.localWords (𝐂) s t 2).1 dupC hdup
    (fun F₁ e₁ Ls h₁ hL => liftRel_forest dupC _
      (fun hA hB => liftRel_prod dupC _ hdupU hfd hnd hdupK _ _ _ hA hB)
      (fun hvA hvB hvC h => liftRel_reassoc dupC _ hdupU hfd hnd hdupK hvA hvB hvC h)
      (fun hvA hvB => treeVarsL_dup dupC _ hdupU hnd hdupK hvA hvB) F₁ e₁ Ls h₁ hL)
    hstrip hleaf t 2 0 tm j' htm (fun x hx => hx) hcov hpl
  exact ⟨e, he, hrel⟩

end Kit

end SymPlGH.Paper.Section14Record
