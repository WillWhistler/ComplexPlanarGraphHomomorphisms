module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandStripWords
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandTopCLKitTree

/-!
# The strips of the enlarged tree of a detached tree read the words of its cups at the kit (Section 14.10, Step
'decorations'; Lemma 14.37)

At the kit of the route the tree of a detached tree of `D⁺` and the enlarged recursion of its tree of the strand read
matching words (`kit_stripW_tree`): the strip on the port `y` of a crossing node writes `Y [Aᵛ, Aᵛ, A] Yᵛ` with `Y` the
word of `y`, the port of both cups of the crossing node; the equality tensor of three legs and the listed readout leaves
have no cup, the split of the enlarged COPY and the enlarged leaves no strip.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Paper.Section14RecordKit
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

section Kit

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (B : KitBlocks X) (V : KitBanks B)

set_option hygiene false in
local notation "𝕋" => routeTable X (routeTyping X)
set_option hygiene false in
local notation "𝐱" => kitExtra X B V
set_option hygiene false in
local notation "𝐂" => plusCatalogue X B V
set_option hygiene false in
local notation "𝐐" => plusDataKit X B V
set_option hygiene false in
local notation "𝐄" => kitEvalData X B V

theorem stripWord_three (A B C : Word) (hB : B.length = 3) (hC : C.length = A.length) :
    stripWord (A ++ B ++ C) = A := by
  unfold stripWord
  rw [show (A ++ B ++ C).length = A.length + 3 + A.length by simp [hB, hC]; omega,
    show (A.length + 3 + A.length - 3) / 2 = A.length by omega, List.append_assoc, List.take_left' rfl]

set_option maxHeartbeats 4000000 in
/-- **The tree of a detached tree and the enlarged recursion of its tree of the strand read matching words** at the
kit, for every list of starts at auxiliary legs. -/
theorem kit_stripW_tree (K : RecordKit) (r : Record) (hb : Backward r.program) (starts : ℕ → ℕ → ℕ → Bool)
    (hS : StartsAux (𝐂) K r starts) {i : ℕ} {t : RTree} {w : ℕ} (hi : r.exprs.getD i (.cup 0) = .detached t w)
    {m : Letter} (hm : (K.detached t r.program w).src = [m]) (ws₂ : WordProgram)
    (W : ℕ → Word) (hW : ∀ j < ((𝐂).plusProgram r.program).length, W j = ((𝐂).plusProgram r.program).word j)
    (I : IslandPorts 𝐐.R.signature) (base lCl lCu lDp lSl : ℕ)
    (hI : I = islandPortsAt (𝐄.leafP r.program) ((𝐂).colourLetter ((𝐂).side m) false) (𝐄.decZ ((𝐂).side m))
      base ((𝐂).detachedP r.program t) ((𝐂).emptyAddr r.program, false) lCl lCu lDp lSl (𝐄.labDl ((𝐂).side m))
      (𝐄.decs ((𝐂).side m)))
    (hpl : IslandPlaced I ws₂ W (𝐄.leafP r.program) ((𝐂).colourLetter ((𝐂).side m) false) (𝐄.decZ ((𝐂).side m)) 0
      ((𝐂).detachedP r.program t))
    (stripL : ℕ → Bool) (hSl : stripL lSl = true) (hDp : stripL lDp = false)
    (hDl : stripL (𝐄.labDl ((𝐂).side m)) = false)
    (hcov : (𝐂).TreeCovered r.program ((𝐂).side m) t) {tm : CExpr 𝐐.R.signature} {j' : ℕ}
    (htm : (𝐂).treeMap r.program ((𝐂).stdLegS r.program (Record.fwdOut (𝐂) K r) starts) i ((𝐂).side m) t 2 =
      some (tm, j')) :
    ∃ e, islandBody I (((𝐂).detachedP r.program t).toG ((𝐂).plusProgram r.program).word (𝐄.decL ((𝐂).side m))
        (𝐄.decZ ((𝐂).side m))) 0 = some e ∧
      StripW ((𝐂).plusProgram r.program) ws₂ stripL tm e := by
  set s := (𝐂).side m with hs
  set lg := (𝐂).stdLegS r.program (Record.fwdOut (𝐂) K r) starts with hlg
  have hpiece : ∀ i j o a, legPiece (lg i j o a) = true := fun i j o a =>
    legPiece_stdLegS (𝐂) r.program _ _ i j o a
  have hAmem := leaf_colourLetter_mem (𝐂) s false
  have hVmem := leaf_colourLetter_mem (𝐂) s true
  have hct := kitCatalogue_colourLetter X B V s true
  have hcf := kitCatalogue_colourLetter X B V s false
  have hAbar : (((𝐂).colourLetter s false).1, !((𝐂).colourLetter s false).2) = (𝐂).colourLetter s true := by
    rw [hct, hcf]; rfl
  -- the equality tensor of three legs
  have hwire : ∀ k, (𝐂).wl ((𝐂).readoutWire s k) ≠ [(𝐂).colourLetter s false, (𝐂).colourLetter s false] :=
    fun k => plusCatalogue_readoutWire_ne_colours X B V s k
  obtain ⟨kd₃, hkd₃⟩ := Option.isSome_iff_exists.mp (plusCatalogue_eqDup_isSome X B V s)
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
  have hWleaf : ∀ a ∈ (𝐂).letters, W ((𝐂).leafAddr r.program a) = [a] := fun a ha => by
    rw [hW _ (leafAddr_lt_plusProgram (𝐂) r.program _), (𝐂).word_leafAddr r.program _ ha]
  have hcw1 : ∀ a ∈ (𝐂).letters, SymPlGH.Record.Direct.portWord W (𝐄.leafP r.program a) = [a] :=
    fun a ha => by unfold SymPlGH.Record.Direct.portWord; exact hWleaf a ha
  have hlegL : (SymPlGH.Record.Direct.crossWord W (legPorts (𝐄.leafP r.program) ((𝐂).colourLetter s false))).length =
      3 := by
    simp only [legPorts, SymPlGH.Record.Direct.crossWord, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.length_append]
    rw [hAbar, hcw1 _ hVmem, hcw1 _ hAmem]
    rfl
  -- the crossing nodes
  have hstrip : ∀ (p : ℕ) (b : Bool) (c : GPTree) (kk : ℕ) (cj e : CExpr 𝐐.R.signature), p < r.program.length →
      IslandPlaced I ws₂ W (𝐄.leafP r.program) ((𝐂).colourLetter s false) (𝐄.decZ s) kk
        (.strip ((𝐂).nodePort r.program p b) c) →
      StripW ((𝐂).plusProgram r.program) ws₂ stripL cj e →
      StripW ((𝐂).plusProgram r.program) ws₂ stripL
        ((𝐂).crossNodeC r.program s ((𝐂).flatAddr r.program p, b) ((𝐂).flatAddr r.program p, !b) cj)
        (stripNodeC I (SymPlGH.Record.Direct.portWord ((𝐂).plusProgram r.program).word ((𝐂).nodePort r.program p b))
          kk e) := by
    intro p b c kk cj e hp hpl' hT
    have hnp : (𝐂).nodePort r.program p b = ((𝐂).flatAddr r.program p, b) := by
      unfold PlusCatalogue.nodePort; rw [if_pos hp]
    rw [hnp] at hpl'
    obtain ⟨-, -, -, hw2⟩ := islandPlaced_strip hpl'
    have hfl : (𝐂).flatAddr r.program p < ((𝐂).plusProgram r.program).length := by
      have := (𝐂).nodePort_lt r.program p b; rwa [hnp] at this
    have hWp : ∀ b', SymPlGH.Record.Direct.crossWord W [((𝐂).flatAddr r.program p, b')] =
        portWordAt ((𝐂).plusProgram r.program) ((𝐂).flatAddr r.program p, b') := by
      intro b'
      simp only [SymPlGH.Record.Direct.crossWord, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        SymPlGH.Record.Direct.portWord, portWordAt, hW _ hfl]
    have hw : portWordAt ((𝐂).plusProgram r.program) ((𝐂).flatAddr r.program p, b) =
        stripWord (portWordAt ws₂ (I.wp (kk + 2))) := by
      rw [hw2]
      have e3 : SymPlGH.Record.Direct.crossWord W ([((𝐂).flatAddr r.program p, b)] ++
          (legPorts (𝐄.leafP r.program) ((𝐂).colourLetter s false) ++ [((𝐂).flatAddr r.program p, !b)])) =
          SymPlGH.Record.Direct.crossWord W [((𝐂).flatAddr r.program p, b)] ++
            SymPlGH.Record.Direct.crossWord W (legPorts (𝐄.leafP r.program) ((𝐂).colourLetter s false)) ++
            SymPlGH.Record.Direct.crossWord W [((𝐂).flatAddr r.program p, !b)] := by
        simp [SymPlGH.Record.Direct.crossWord, List.flatMap_append]
      rw [e3, stripWord_three _ _ _ hlegL, hWp]
      rw [hWp, hWp]
      cases b <;> simp [portWordAt, WordNode.dualWord]
    have hl : stripL (I.labSl (SymPlGH.Record.Direct.portWord ((𝐂).plusProgram r.program).word
        ((𝐂).nodePort r.program p b))) = true := by rw [hI]; exact hSl
    exact stripW_strip (𝐂) r.program s I stripL _ _ _ kk hl hfl hw hT
  -- the leaves
  have hleaf : ∀ (k p j kk : ℕ) (F : CExpr 𝐐.R.signature),
      (j, [(𝐂).colourLetter s false], (𝐂).wl ((𝐂).readoutWire s k)) ∈ (RTree.localWords (𝐂) s t 2).1 →
      (𝐂).readoutMap r.program lg i s k 0 p j = some F → (𝐂).ReadoutCovered r.program s k 0 p →
      IslandPlaced I ws₂ W (𝐄.leafP r.program) ((𝐂).colourLetter s false) (𝐄.decZ s) kk (.dec k) →
      ∃ e, islandBody I (.dec (𝐄.decL s k) (𝐄.decZ s k)) kk = some e ∧
        StripW ((𝐂).plusProgram r.program) ws₂ stripL F e := by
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
    obtain ⟨kd, hkd⟩ := Option.isSome_iff_exists.mp (kitDec_isSome X B V _ k (by rw [hkr]; rfl))
    have hdecI : I.dec (𝐄.decL s k) = some kd := by rw [hI]; exact hkd
    refine ⟨_, islandBody_dec _ _ kk _ hdecI, ?_⟩
    have hc : ∀ c : CExpr 𝐐.R.signature, cupOffs c 0 = [] → cupQs c = [] := fun c h => by
      rw [← List.length_eq_zero_iff, ← length_cupOffs, h]; rfl
    show StripGood _ _ _ _
    have hDl0 : stripL (I.labDl (𝐄.decZ s k)) = false := by rw [hI]; exact hDl
    rw [hc _ (cupOffs_readoutLeafC _ _ _ _ (fun o a' => hpiece i j o a') _)]
    simp only [decoderLeafC, decoderExpr, stripTs, hDl0, Bool.false_eq_true, ↓reduceIte, List.append_nil,
      List.nil_append]
    exact stripGood_nil
  -- the induction
  have hdupc : cupQs dupC = [] := by
    have := cupOffs_wrapOcc_idLegs (𝐂) r.program kd₃ [(𝐂).colourLetter s false]
      [(𝐂).colourLetter s false, (𝐂).colourLetter s false]
    rw [← List.length_eq_zero_iff, length_cupOffs, List.length_eq_zero_iff] at this
    exact this
  have hDp0 : stripL I.labDp = false := by rw [hI]; exact hDp
  have hDp' : stripTs stripL (CExpr.table (S := 𝐐.R.signature) I.labDp I.leg I.leg2) = [] := by
    simp [stripTs, hDp0]
  obtain ⟨e, he, hrel⟩ := rel_treeMap (𝐂) r.program lg i s I ((𝐂).plusProgram r.program).word (𝐄.decL s) (𝐄.decZ s)
    (𝐄.leafP r.program) W (StripW ((𝐂).plusProgram r.program) ws₂ stripL) hb
    (RTree.localWords (𝐂) s t 2).1 dupC hdup
    (fun F₁ e₁ Ls h₁ hL => stripW_forest stripL dupC _ hdupc hDp' F₁ e₁ Ls h₁ hL)
    hstrip hleaf t 2 0 tm j' htm (fun x hx => hx) hcov hpl
  exact ⟨e, he, hrel⟩

end Kit

end SymPlGH.Paper.Section14Record
