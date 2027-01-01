module

public import SymPlGH.Paper.Section14PlusKeyFrontWit
public import SymPlGH.Paper.Section14PlusWrapFamilyCrossHst
public import SymPlGH.Paper.Section14PlusWrapRightTrans
public import SymPlGH.Paper.Section14PlusWrapCrossInner
public import SymPlGH.Paper.Section14PlusWrapCrossCupLetter

/-! # Transport at a crossing by the actual letter of its occurrence -/


@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames
  SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.StepsDiscs
open SymPlGH.Record.Direct.CompileProg (NB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐗" => plusX X (routeTyping X) (concExtra X)
local notation "𝐂" => concreteCat X
local notation "𝐊𝐫" r₀ => plusKinds (concreteCat X) (Record.program r₀)
local notation "𝔻" => Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))

variable {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W)
  [Nonempty (Fin (plusML X (routeTyping X) (concExtra X)).blocks)]
  (words : List GroupWordNode) (s₁ : Fin (𝐓𝐃).slotWidth)
  (dflt : (r : Record) → (t : PlusClosedText X Cp r) →
    (s : Fin (plusLayout (le_refl _) (𝐗) (runWs X Cp r) t.hE words).starts) →
      Fin (((𝐓𝐃).sortFrame (le_refl _) Finset.univ).size
        ((plusLayout (le_refl _) (𝐗) (runWs X Cp r) t.hE words).code s)))
local notation "rd" => plusRootRunOf X H.concrete (rotT := (fun r => rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod)))) (rotD := (fun r => rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r) (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI)) (s₁ := s₁) (hS := (fun _ _ _ h => plusDiscText_starts H h))
/-- The list of the discs of the root with seams. -/
local notation "𝐋'" x => plusRunList' X H.concrete (plusSeamCands X) x
local notation "𝐁𝐨" => Record.occOf (concreteCat X) (recordKit X Cp.tagPeriod) r o
local notation "𝐭𝐰𝐬" => Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r
local notation "𝐰𝐜𝐓" => wordCoords (runWs X Cp r) (plusX X (routeTyping X) (concExtra X))
  (plusWp X (routeTyping X) (concExtra X) (runWs X Cp r)) (runText X Cp r)
/-- The letters carrying the turn coordinates of the text of the expansion. -/
local notation "𝐓𝐬𝐓" => turnLetters (𝐗) (runWs X Cp r) (letterCupOf (R := plusRD X (routeTyping X) (concExtra X))
  (plusLo X (routeTyping X) (concExtra X))
  ((plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K))) plusTabTurns (runText X Cp r) 0 0

include dflt in
set_option maxHeartbeats 64000000 in
/-- At a crossing wrap the seam and closed text agree at every right letter.
The occurrence already supplies the letter needed at its carrying turn. -/
theorem plusWrapCrossRightTrans_of_cup (htlW : PlusWrapCrossCupLetter X H) :
    PlusWrapCrossRightTrans X H words s₁ := by
  intro x r root h t ht port Xs chi da hk hs Yn o hen tT hT zT hzT fv hcar ℓT hl zD hzD
  have hrel := plusRootRunOf_rel X H.concrete
    (rotT := fun r => rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod)))
    (rotD := fun r => rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r)
      (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI)
    (s₁ := s₁) (hS := fun _ _ _ h => plusDiscText_starts H h) words
    (fun _ _ t _ root _ tD hroot _ => keyedPair_root (plusSeamCands X) root t tD hroot)
    (fun _ _ t _ _ h tD hroot _ => kindBlocks_one_root H h t tD hroot s₁) hT zT ℓT hzT hl
  have hz : plusLab (runWs X Cp r) (rd x r tT).tD.hE zD =
      plusLab (runWs X Cp r) (rd x r tT).tD.hE ((rd x r tT).B.tuple zT) := hzD.trans hrel.symm
  clear hzD hrel
  obtain ⟨tD, hroot, hone, hrd⟩ := plusRootRunOf_eq X H.concrete
    (fun r => rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod)))
    (fun r => rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r)
      (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI) s₁
    (fun _ _ _ h => plusDiscText_starts H h) h tT
  revert zD hz
  rw [hrd]
  intro zD hz
  have hmem : (𝐋' x)[t] ∈ (𝐋' x) := List.getElem_mem ht
  let p := ((𝐋' x)[t]).2.1
  have hfam : (Disc.wrap port Xs chi da, p) ∈ discPrunedFamily (plusRunLeaf X) tD.Δ := by
    rw [← hk, ← plusRunDisc'_eq X H.concrete (plusSeamCands X) h hroot]
    exact (mem_plusDiscList.mp hmem).1
  obtain ⟨dimE, hP, hv, hfront, hden, hpp, -, -⟩ := plusDiscText_root_facts X H h tD hroot
  have hold := plusWrapEntry_string_old X H h ht hk
  obtain ⟨hsub, hv'⟩ := Disc.family_sub (𝐊𝐫 r) tD.Δ hv _ (mem_family_of_mem_discPruned (plusRunLeaf X) tD.Δ _ hfam)
  change (tD.Δ.term (𝐊𝐫 r)).sub p = some ((Disc.wrap port Xs chi da).term (𝐊𝐫 r)) at hsub
  have hsub' : (tD.Δ.term (𝐊𝐫 r)).sub (p ++ wrapSteps) = some (da.term (𝐊𝐫 r)) := by
    rw [sub_path hsub]
    simp [Disc.term, Term.sub, wrapSteps]
  have hva : da.Valid (𝐊𝐫 r) := hv'.1
  obtain ⟨_, _, he⟩ := expandVars_at_disc hP (partsDen_at_sub hden hsub') hva
  refine frontOfNums_congr _ (fun i hi => ?_)
  rw [List.length_map] at hi
  obtain ⟨mT, hmT, hfv, hc⟩ := hcar i hi
  funext c
  show _ = plusPresNum (runWs X Cp r) tT.hE (plusRouteHid X r tT) zT (fv.getD _ 0) c
  rw [hfv]
  have hj : (if (𝐁𝐨).rev then Xs.length - 1 - i else i) < Xs.length := by split_ifs <;> omega
  have hlet := htlW h tD hroot ht hk hs hen hj
  have hii : (if (𝐁𝐨).rev then Xs.length - 1 - (if (𝐁𝐨).rev then Xs.length - 1 - i else i)
      else (if (𝐁𝐨).rev then Xs.length - 1 - i else i)) = i := by
    split_ifs <;> omega
  rw [hii] at hlet
  rw [List.getElem?_eq_getElem hi] at hlet
  obtain ⟨w, b, j, mD, hmD, hleaf, hw, -, -, hword, hcol, hturnD, hnames, -, -⟩ :=
    plusWrapCrossFront_wit X H h tT tD hroot (plusInv (le_refl _) (𝐗) (runWs X Cp r) tT.hE words)
      (fun _ _ _ _ _ => none) (fun _ _ _ _ _ => none) (fun _ _ _ _ _ => none)
      (blockLetter (𝐭𝐰𝐬) Yn (𝐁𝐨) (if (𝐁𝐨).rev then Xs.length - 1 - i else i)) hfam hold he hi
      hlet
  have hlen : ((da.front (𝐊𝐫 r)).map (plusDataKit X (routeBlocks X) (routeBanks X)).X.letterOf).length =
      (da.front (𝐊𝐫 r)).length := List.length_map _
  erw [hlen] at hnames
  obtain ⟨hlab, hrch⟩ := c1TurnCup_lab_reach X H.concrete h hleaf hw hword hcol
  have hwit : PlusTurnWitOnN X tT tD (plusInv (le_refl _) (𝐗) (runWs X Cp r) tT.hE words)
      (Record.letterMapD' (concreteCat X) (recordKit X Cp.tagPeriod) r
        (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r) (plusSeamCands X)
        (Record.c1Ext (concreteCat X) (recordKit X Cp.tagPeriod) r
          (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r) (plusSeamCands X))
        (extMapAll (fun _ _ _ _ _ => none) (fun _ _ _ _ _ => none) (fun _ _ _ _ _ => none))
        (flatten (concreteCat X) r.program (Disc.term (plusKinds (concreteCat X) r.program) tD.Δ)))
      _ mT :=
    ⟨mD, hmD, rfl, _, hlab, hmT, hc, hturnD, fun zT _ => hrch _⟩
  have hvr := plusKeyFrontVars_reader_on X r tD.toOn hP (plusRunLeaf X) hv hfront hden hpp rfl hfam
    (m := Xs.length + (da.front (𝐊𝐫 r)).length + (Xs.length - 1 - i))
    (by simp only [Disc.front, dualStr, List.length_append, List.length_reverse, List.length_map]; omega)
  have hvps := plusWrapSlot_off_vars_on X tD.toOn (hnames zD).1
  have hsd : plusSeamRootDisc X (Cp := Cp) r = tD.Δ :=
    (plusSeamRootDisc_eq X H h).trans (plusRunDisc'_eq X H.concrete (plusSeamCands X) h hroot)
  have e1 := plusRootPres_wrapQ1 X H.concrete r tT words h tD _ (dflt r tT) hone _
    (plusInv (le_refl _) (𝐗) (runWs X Cp r) tT.hE words) (fun _ h => h)
    (letterStepSimOnS_witOn_full X H h tT tD hroot s₁ (fun _ => True) _ _ _ words _ (fun _ h => h))
    (hvar_letterMap_run_final X H h tT tD hroot _ (fun _ => True) _ _ _)
    (plusRun_hcodes X tT tD hroot s₁ (fun _ => True) words)
    hwit hvps hvr (fun z => (hnames z).2) hzT hz
  -- the coordinate of the turn of the expansion
  have hjm : (𝐰𝐜𝐓)[mT] ∈ 𝐰𝐜𝐓 := List.getElem_mem hmT
  have hnT : ¬ ∃ j' : Fin tT.ps.length, tT.ps.get j' = (𝐰𝐜𝐓)[mT] := by
    rintro ⟨j', hj'⟩
    exact plusWrapSlot_off_vars_on X tT.toOn hjm (hj' ▸ List.get_mem tT.ps j')
  obtain ⟨y, hy⟩ := kindAt_reader_of_mem_readSlots (𝐓𝐋𝐔) 1 tT.E _
    (plusWordCoords_sub_readSlots X (routeTyping X) (concExtra X) _ _ tT.hE _ hjm)
  have hT1 := plusRootPres_hidden (plusRouteHid X r tT) zT hnT hy
  have hnd : (𝐰𝐜𝐓).Nodup := nodup_wordCoords (𝐗) (runWs X Cp r) (turnCoords_lt (fun _ => rfl))
    (fun g _ => turnCoords_nodup (𝐗) _ (runWs X Cp r) g) (runText X Cp r) tT.hE
  have hname : plusRouteHid X r tT zT ((𝐰𝐜𝐓)[mT]) = plusPairName (runWs X Cp r) tT.hE zT (2 * mT) := by
    rw [plusPairName_turn]
    unfold plusRouteHid plusHiddenName
    rw [hnd.idxOf_getElem mT hmT]
  show plusPresNum (runWs X Cp r) tD.hE (plusHidOn X r tD.toOn) zD
    ((plusKeyFrontVars X r tD.E (plusRunLeaf X) (plusSeamRootDisc X (Cp := Cp) r) p).getD
      (Xs.length + (da.front (𝐊𝐫 r)).length + (Xs.length - 1 - i)) 0) c = _
  rw [hsd]
  unfold plusPresNum
  rw [e1, hT1, hname]

end SymPlGH.Paper.Section14Record
