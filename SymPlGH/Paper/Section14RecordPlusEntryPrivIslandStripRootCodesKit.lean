module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandOrigTurnKitClosed
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandStripCupRec
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandStripTreeKit
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxStripPremLabels

/-!
# The agreement of the second cups of a covered detached node from the codes at its strips (Section 14.10; proof
of Lemma 14.23)

At the kit, the agreement of the second cups of a covered detached node (`kitIslandCupTA`) holds on two turn tuples as
soon as, on the slice of its tree at the first turn slot and on the slice of its enlarged tree at the last turn slots of
the island core, every slot of the cup `2n + 1` of the tree carries the value of the slot at its place of the strip `n`
of the enlarged tree (`kitIslandCupTA_of_codes`): the recursion on the tree (`islandCupTA_of_codes`) with the equality
tensor of three legs without cup or turn slot, the strip labels of the kit (`kitStripL_labels`) and the listed readouts
without cup and without strip.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Paper.Section14RecordKit
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open PlanarCounting.Statement (ExactFieldPresentation)

theorem cupTurnsL_nil_of_cupOffs {L : ExactFieldPresentation} {R₀ : RecordDatum L}
    (X : CompressedExpansion R₀.signature) (ws : WordProgram)
    (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
    (c : CExpr R₀.signature) (h : cupOffs c 0 = []) (o : ℕ) : cupTurnsL X ws letterCup c o = [] := by
  have := length_cupTurnsL X ws letterCup c o
  rw [h] at this
  exact List.eq_nil_of_length_eq_zero this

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
local notation "𝐗" => datumExpansionAt (plusLo X (𝐑) (𝐱)) ((plusCore X (𝐑) (𝐱)).lo_dual_datum
  (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)) rail (plusIslandTableI X 𝐁 𝐕)

set_option maxHeartbeats 8000000 in
/-- **The agreement of the second cups of a covered detached node from the codes at its strips** (at the kit): when on
the slice of the tree at the first turn slot of one turn tuple and on the slice of the enlarged tree at the last turn
slots of the island core `dE` in another every slot of the cup `2n + 1` of the tree carries the value of the slot at
its place of the strip `n` of the enlarged tree (`CodesOK` at the strip labels of the kit), the agreement of the second
cups of the node holds on the two tuples. -/
theorem kitIslandCupTA_of_codes (rail : Letter → Bool)
    (letterCup : ∀ a : Letter, OExpr 𝐐.R.signature [] [𝐐.X.letterOf a, 𝐐.X.letterOf (dualLetter a)])
    (letterCup' : ∀ a : Letter, OExpr 𝐐.R.signature [] [(𝐗).letterOf a, (𝐗).letterOf (dualLetter a)])
    (K : RecordKit) (r : Record) (hb : Backward r.program) (env : ℕ → Option (CExpr 𝐐.R.signature))
    {i : ℕ} {t : RTree} {w : ℕ} (hi : r.exprs.getD i (.cup 0) = .detached t w)
    (hcov : (𝐂).NodeCovered r.program K (.detached t w)) {dP : CExpr 𝐐.R.signature}
    (hdP : (𝐂).nodePlus r.program ((𝐂).stdLegS r.program (Record.fwdOut (𝐂) K r) (Record.runStarts (𝐂) K r)) K
      (r.exprLegs K) env i (.detached t w) = some dP)
    (dE : CExpr 𝐐.R.signature) {d : ℕ} (ts ts' : List (Fin d))
    (hC : ∀ m : Letter, (K.detached t r.program w).src = [m] →
      CodesOK 𝐐.X (𝐗) ((𝐂).plusProgram r.program) (Record.evalProgram (𝐂) 𝐄 K r) letterCup letterCup'
        (kitStripL X 𝐁 𝐕) ts ts'
        (treeMapE (𝐂) r.program ((𝐂).stdLegS r.program (Record.fwdOut (𝐂) K r) (Record.runStarts (𝐂) K r)) i
          ((𝐂).side m) t 2)
        (islandBodyE
          (islandPortsAt (𝐄.leafP r.program) ((𝐂).colourLetter ((𝐂).side m) false) (𝐄.decZ ((𝐂).side m))
            (evalBase (𝐂) 𝐄 K r i) ((𝐂).detachedP r.program t) ((𝐂).emptyAddr r.program, false)
            (𝐄.labCl ((𝐂).side m) m.1) (𝐄.labCu ((𝐂).side m)) (𝐄.labDp ((𝐂).side m)) (𝐄.labSl ((𝐂).side m))
            (𝐄.labDl ((𝐂).side m)) (𝐄.decs ((𝐂).side m)))
          ((𝐂).plusProgram r.program).word (𝐄.decL ((𝐂).side m)) (𝐄.decZ ((𝐂).side m)) ((𝐂).detachedP r.program t) 0)
        0 (nTurns (R := 𝐐.R) (𝐗) (Record.evalProgram (𝐂) 𝐄 K r) letterCup' dE -
          nTurns (R := 𝐐.R) (𝐗) (Record.evalProgram (𝐂) 𝐄 K r) letterCup' (islandBodyE
            (islandPortsAt (𝐄.leafP r.program) ((𝐂).colourLetter ((𝐂).side m) false) (𝐄.decZ ((𝐂).side m))
              (evalBase (𝐂) 𝐄 K r i) ((𝐂).detachedP r.program t) ((𝐂).emptyAddr r.program, false)
              (𝐄.labCl ((𝐂).side m) m.1) (𝐄.labCu ((𝐂).side m)) (𝐄.labDp ((𝐂).side m)) (𝐄.labSl ((𝐂).side m))
              (𝐄.labDl ((𝐂).side m)) (𝐄.decs ((𝐂).side m)))
            ((𝐂).plusProgram r.program).word (𝐄.decL ((𝐂).side m)) (𝐄.decZ ((𝐂).side m)) ((𝐂).detachedP r.program t)
            0))) :
    kitIslandCupTA X rail letterCup letterCup' K r i t w dE ts ts' := by
  intro m hm
  have hC := hC m hm
  set lg := (𝐂).stdLegS r.program (Record.fwdOut (𝐂) K r) (Record.runStarts (𝐂) K r) with hlg
  have hpiece : ∀ i j o a, legPiece (lg i j o a) = true := fun i j o a =>
    legPiece_stdLegS (𝐂) r.program _ _ i j o a
  obtain ⟨m₀, hm₀, -, -, -, htree⟩ := hcov
  obtain rfl : m = m₀ := by rw [hm] at hm₀; exact (List.cons.inj hm₀).1
  set s := (𝐂).side m with hs
  -- the tree of the node
  have hdP' := hdP
  simp only [PlusCatalogue.nodePlus, hm, Option.bind_eq_some_iff, Option.map_eq_some_iff,
    PlusCatalogue.occAt] at hdP'
  obtain ⟨-, -, -, -, tm, htm, -⟩ := hdP'
  have htmE : treeMapE (𝐂) r.program lg i s t 2 = tm.1 := by
    unfold treeMapE
    rw [htm]
    rfl
  -- the ports of the island core
  set I := islandPortsAt (𝐄.leafP r.program) ((𝐂).colourLetter s false) (𝐄.decZ s) (evalBase (𝐂) 𝐄 K r i)
    ((𝐂).detachedP r.program t) ((𝐂).emptyAddr r.program, false) (𝐄.labCl s m.1) (𝐄.labCu s) (𝐄.labDp s)
    (𝐄.labSl s) (𝐄.labDl s) (𝐄.decs s) with hI
  have hlt : i < r.exprs.length := by
    by_contra h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hi
    cases hi
  have hdet : evalDetached (𝐂) 𝐄 K r.program t w = some (s, m.1, (𝐂).detachedP r.program t) := by
    simp only [evalDetached, hm]
    rfl
  obtain ⟨m', hm'⟩ := evalWords_prefix (𝐂) 𝐄 K r.program ((𝐂).plusProgram r.program) (r.exprs.take i)
  have good : ∀ ξ ∈ islandPortLists (𝐄.leafP r.program) ((𝐂).colourLetter s false) (𝐄.decZ s)
      ((𝐂).detachedP r.program t), ∀ e ∈ ξ.map Prod.fst, e < evalBase (𝐂) 𝐄 K r i := by
    intro ξ hξ e he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    have hlt : p.1 < ((𝐂).plusProgram r.program).length := by
      rcases mem_islandPortLists (𝐂) r.program _ _ _ ξ hξ p hp with ⟨a, rfl⟩ | ⟨y, hy, he⟩
      · exact leafAddr_lt_plusProgram (𝐂) r.program a
      · rw [he]; exact (𝐂).detachedP_ports_lt r.program t y hy
    unfold evalBase
    rw [hm', List.length_append]
    omega
  have hpl := islandPlaced_evalIsland (𝐂) 𝐄 K r hlt hi hdet good ((𝐂).emptyAddr r.program, false)
    (𝐄.labCl s m.1) (𝐄.labCu s) (𝐄.labDp s) (𝐄.labSl s) (𝐄.labDl s) (𝐄.decs s)
  -- the labels
  obtain ⟨hSl₀, hDp₀, hDl₀, -, -⟩ := kitStripL_labels X 𝐁 𝐕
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
    rw [occAt_eqDup_detached (𝐂) K r (startsAux_runStarts (𝐂) K r) hi hm hwire hj c hc, hkd₃]
    rfl
  have hdupc : ∀ o, cupTurnsL 𝐐.X ((𝐂).plusProgram r.program) letterCup dupC o = [] :=
    cupTurnsL_nil_of_cupOffs 𝐐.X _ letterCup dupC (cupOffs_wrapOcc_idLegs (𝐂) r.program _ _ _)
  have hdupn : nTurns 𝐐.X ((𝐂).plusProgram r.program) letterCup dupC = 0 :=
    nTurns_wrapOcc_idLegs (𝐂) r.program (X := 𝐐.X) (ws₁ := (𝐂).plusProgram r.program) (letterCup := letterCup) _ _ _
  -- the listed readouts
  have hleaf : ∀ (k p j kk : ℕ) (F : CExpr 𝐐.R.signature),
      (j, [(𝐂).colourLetter s false], (𝐂).wl ((𝐂).readoutWire s k)) ∈ (RTree.localWords (𝐂) s t 2).1 →
      (𝐂).readoutMap r.program lg i s k 0 p j = some F → (𝐂).ReadoutCovered r.program s k 0 p →
      IslandPlaced I (Record.evalProgram (𝐂) 𝐄 K r)
        (evalWords (𝐂) 𝐄 K r.program ((𝐂).plusProgram r.program) (r.exprs.take i)).word (𝐄.leafP r.program)
        ((𝐂).colourLetter s false) (𝐄.decZ s) kk (.dec k) →
      ∃ e, islandBody I (.dec (𝐄.decL s k) (𝐄.decZ s k)) kk = some e ∧
        (cupOffs F 0).length = 2 * (stripOffs (kitStripL X 𝐁 𝐕) e 0).length := by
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
      stdLegS_colour_of_legWords (𝐂) K r (startsAux_runStarts (𝐂) K r) hw rfl hsel hbwd
    rw [wrapOcc_readoutLeafC_top (𝐂) r.program (lg i j) kr _ _ _ h0]
    obtain ⟨kd, hkd⟩ := Option.isSome_iff_exists.mp (kitDec_isSome X 𝐁 𝐕 _ k (by rw [hkr]; rfl))
    have hdecI : I.dec (𝐄.decL s k) = some kd := by rw [hI]; exact hkd
    refine ⟨_, islandBody_dec _ _ kk _ hdecI, ?_⟩
    rw [cupOffs_readoutLeafC _ _ _ _ (fun o a' => hpiece i j o a') _]
    have hDlI : kitStripL X 𝐁 𝐕 (I.labDl (𝐄.decZ s k)) = false := hDl₀ s
    simp only [kitStripL] at hDlI
    simp [decoderLeafC, decoderExpr, stripOffs, leavesFrom]
    intro hne
    simpa [hne] using hDlI
  obtain ⟨e, he, -, hR⟩ := islandCupTA_of_codes (𝐂) 𝐐.X (𝐗) r.program ((𝐂).plusProgram r.program)
    (Record.evalProgram (𝐂) 𝐄 K r) letterCup letterCup' (kitStripL X 𝐁 𝐕) ts ts' lg i s I
    ((𝐂).plusProgram r.program).word (𝐄.decL s) (𝐄.decZ s) (𝐄.leafP r.program)
    (evalWords (𝐂) 𝐄 K r.program ((𝐂).plusProgram r.program) (r.exprs.take i)).word hb
    (RTree.localWords (𝐂) s t 2).1 dupC hdup hdupc hdupn (by rw [hI]; exact hDp₀ s)
    (fun p b => by rw [hI]; exact hSl₀ s) hleaf t 2 0 tm.1 tm.2 htm (fun x hx => hx) htree hpl
  have heE : islandBodyE I ((𝐂).plusProgram r.program).word (𝐄.decL s) (𝐄.decZ s) ((𝐂).detachedP r.program t) 0 =
      e := by
    unfold islandBodyE
    rw [he]
    rfl
  rw [heE, htmE] at hC
  have hR' := hR 0 _ hC
  rw [List.drop_zero] at hR'
  rw [htmE, heE]
  exact hR'

end Kit

end SymPlGH.Paper.Section14Record
