module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivTablePorts
public import SymPlGH.Paper.Section14RecordPlusEntryIslandKitDec

/-!
# The leaf tables of the private expression on the words of the leaves (Section 14.10, Lemma 14.47;
Lemma 14.37)

The listed readouts of the tree of the strand of a covered detached tree have readouts of the catalogue
(`detachedP_decs_readout`), and at the kit a readout of the catalogue is a listed readout of its side up to its label
and its string. So over a word program extending the program of the evaluation of a covered record at the kit, the
target of every leaf table of the private expression, the word `Z` of the listed readout of its enlarged leaf, is a
word of the leaves of the island data of `D⁺` (`kit_leafNodesAt`); the tables outside the island cores are transports.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.Section14RecordKit

/-! ## The listed readouts of a covered tree -/

section Covered

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- A covered readout has a readout of the catalogue. -/
theorem readoutCovered_isSome (s : Bool) (k : ℕ) : ∀ (d p : ℕ), Cat.ReadoutCovered ws s k d p →
    (Cat.readout s k).isSome
  | 0, p, h => ((PlusCatalogue.readoutCovered_zero Cat ws s k p).mp h).1
  | d + 1, p, h => by
      rw [PlusCatalogue.ReadoutCovered.eq_2] at h
      obtain ⟨x, z, -, -, -, hz⟩ := h
      exact readoutCovered_isSome s k d z hz

mutual
/-- **The listed readouts of the tree of the strand of a covered tree have readouts of the catalogue.** -/
theorem detachedP_decs_readout (s : Bool) :
    ∀ t : RTree, Cat.TreeCovered ws s t → ∀ k ∈ (Cat.detachedP ws t).decs, (Cat.readout s k).isSome
  | .equality cs, h, k, hk => by
      rw [PlusCatalogue.TreeCovered] at h
      exact detachedPF_decs_readout s cs .unit h (by simp [GPTree.decs]) k hk
  | .crossing _ p inv c, h, k, hk => by
      rw [PlusCatalogue.TreeCovered] at h
      simp only [PlusCatalogue.detachedP, GPTree.decs] at hk
      exact detachedP_decs_readout s c h.2 k hk
  | .readout _ k' p d, h, k, hk => by
      rw [PlusCatalogue.TreeCovered] at h
      simp only [PlusCatalogue.detachedP, PlusCatalogue.readoutP, decs_foldr_strip, List.mem_singleton] at hk
      subst hk
      exact readoutCovered_isSome Cat ws s _ d p h.2
  | .corner _, h, _, _ => by rw [PlusCatalogue.TreeCovered] at h; exact h.elim

/-- The listed readouts of the trees of a covered forest, in front of a tree whose listed readouts have readouts. -/
theorem detachedPF_decs_readout (s : Bool) :
    ∀ (cs : RForest) (acc : GPTree), Cat.ForestCovered ws s cs → (∀ k ∈ acc.decs, (Cat.readout s k).isSome) →
      ∀ k ∈ (Cat.detachedPF ws cs acc).decs, (Cat.readout s k).isSome
  | .nil, _, h, _, _, _ => by rw [PlusCatalogue.ForestCovered] at h; exact h.elim
  | .cons t .nil, acc, h, ha, k, hk => by
      rw [PlusCatalogue.ForestCovered] at h
      simp only [PlusCatalogue.detachedPF, GPTree.decs, List.mem_append] at hk
      rcases hk with hk | hk
      · exact detachedP_decs_readout s t h k hk
      · exact ha k hk
  | .cons t (.cons t' rest), acc, h, ha, k, hk => by
      simp only [PlusCatalogue.ForestCovered] at h
      refine detachedPF_decs_readout s (.cons t' rest) _ h.2.2 ?_ k hk
      intro j hj
      simp only [GPTree.decs, List.mem_append] at hj
      rcases hj with hj | hj
      · exact detachedP_decs_readout s t h.2.1 j hj
      · exact ha j hj
end

end Covered

/-! ## Leaves on words -/

section Words

variable {n : ℕ} {S : CouponSignature n}

/-- **An expression whose leaf tables have targets among the words `Zs` has its leaves on those words.** -/
theorem leafNodesAt_of_tableNodes (leafL : ℕ → Bool) (Zs : List Word) (ws : WordProgram) :
    ∀ c : CExpr S, (∀ x ∈ CExpr.tableNodesT c, leafL x.1 = true → portWordAt ws x.2.2 ∈ Zs) →
      LeafNodesAt leafL Zs ws c
  | .table l s t, h => fun hl => h (l, s, t) (by simp [CExpr.tableNodesT]) hl
  | .comp f g, h => ⟨leafNodesAt_of_tableNodes leafL Zs ws f (fun x hx => h x (List.mem_append_left _ hx)),
      leafNodesAt_of_tableNodes leafL Zs ws g (fun x hx => h x (List.mem_append_right _ hx))⟩
  | .tensor f g, h => ⟨leafNodesAt_of_tableNodes leafL Zs ws f (fun x hx => h x (List.mem_append_left _ hx)),
      leafNodesAt_of_tableNodes leafL Zs ws g (fun x hx => h x (List.mem_append_right _ hx))⟩
  | .occ _, _ | .read _, _ | .select _, _ | .identity _, _ | .cup _, _ | .cap _, _ => trivial

end Words

/-! ## The kit -/

section Kit

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (B : KitBlocks X) (V : KitBanks B) (K : RecordKit)

set_option hygiene false in
local notation "𝐂𝐚𝐭" => plusCatalogue X B V
set_option hygiene false in
local notation "𝐄𝐯" => kitEvalData X B V
set_option hygiene false in
local notation "𝐑" => routeTyping X
set_option hygiene false in
local notation "𝐱" => kitExtra X B V
set_option hygiene false in
local notation "𝕋" => routeTable X (routeTyping X)
set_option hygiene false in
local notation "𝐤" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel
set_option hygiene false in
local notation "𝐡𝐝₀" => (plusCore X (routeTyping X) (kitExtra X B V)).lo_dual_datum
  (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)
set_option hygiene false in
/-- The evaluation expression of the record. -/
local notation "𝐜𝐄" => (Record.evalWithG 𝐂𝐚𝐭 𝐄𝐯 K ((𝐂𝐚𝐭).stdLegS r.program sel starts) r).2
set_option hygiene false in
local notation "𝐗" => datumExpansionAt (plusLo X (routeTyping X) (kitExtra X B V)) (𝐡𝐝₀) rail (plusIslandTableI X B V)

/-- **The strings of the listed readouts of a detached tree of a covered record at the kit are words of the leaves of
the island data of `D⁺`.** -/
theorem kit_decZ_mem (r : Record) (hcov : r.Covered 𝐂𝐚𝐭 K) {i : ℕ} {t : RTree} {w : ℕ} {sg : Bool × ℕ × GPTree}
    (hi : r.exprs[i]? = some (.detached t w)) (hsg : evalDetached 𝐂𝐚𝐭 𝐄𝐯 K r.program t w = some sg) :
    ∀ d ∈ sg.2.2.decs, (𝐄𝐯).decZ sg.1 d ∈ plusIslandI_Zs X B := by
  have hcv : (𝐂𝐚𝐭).NodeCovered r.program K (.detached t w) := hcov _ (List.mem_of_getElem? hi)
  simp only [PlusCatalogue.NodeCovered] at hcv
  obtain ⟨m, hsrc, -, -, -, htc⟩ := hcv
  unfold evalDetached at hsg
  rw [hsrc] at hsg
  cases hsg
  intro d hd
  obtain ⟨kk, hkk⟩ := Option.isSome_iff_exists.mp (detachedP_decs_readout 𝐂𝐚𝐭 r.program _ t htc d hd)
  obtain ⟨d', hd', -, hw⟩ := kit_readout_listed X B V hkk
  show B.wl (B.block _ d) ∈ plusIslandI_Zs X B
  rw [← hw]
  exact kitDecZ_mem X B _ hd'

set_option linter.unusedVariables false in
/-- **The leaf tables of the private expression at the kit have their targets on the words of the leaves of the
island data of `D⁺`** (Lemma 14.37), over a word program extending the program of the evaluation of a covered record:
the target of a leaf table is the word of the listed readout of its enlarged leaf. -/
theorem kit_leafNodesAt (r : Record) (hcov : r.Covered 𝐂𝐚𝐭 K) (hold : PlusCatalogue.OldWords 𝐂𝐚𝐭 r.program)
    (hin : ∀ j l, r.exprLegs K j = some l → ∀ it ∈ l.1 ++ l.2, it.InProgram r.program)
    (sel starts : ℕ → ℕ → ℕ → Bool) (ws' : WordProgram) (hws : ∃ m, ws' = Record.evalProgram 𝐂𝐚𝐭 𝐄𝐯 K r ++ m)
    (rail : Letter → Bool) {E : Σ u v, OExpr (plusRD X 𝐑 𝐱).signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars (𝐗) ws' 𝐜𝐄 = some (E, ps)) :
    LeafNodesAt (coreLeafL 𝐤) (plusIslandI_Zs X B) ws' 𝐜𝐄 := by
  have hpre := kit_portWord_pre X B V K r ws' hws
  have hCu : ∀ s, (𝐤) ((𝐄𝐯).labCu s) = some (.cu s) := fun s => by
    show (𝐤) (coreLabel (𝕋) (𝕋).islandLabel (.cu s)) = some (.cu s)
    exact routeCoreOf_coreLabel (routeCoreNodup X (routeTyping X)) (by cases s <;> simp [coreKinds])
  have hDp : ∀ s, (𝐤) ((𝐄𝐯).labDp s) = some (.dp s) := fun s => by
    show (𝐤) (coreLabel (𝕋) (𝕋).islandLabel (.dp s)) = some (.dp s)
    exact routeCoreOf_coreLabel (routeCoreNodup X (routeTyping X)) (by cases s <;> simp [coreKinds])
  have hSl : ∀ s, (𝐤) ((𝐄𝐯).labSl s) = some (.sl s) := fun s => by
    show (𝐤) (coreLabel (𝕋) (𝕋).islandLabel (.sl s)) = some (.sl s)
    exact routeCoreOf_coreLabel (routeCoreNodup X (routeTyping X)) (by cases s <;> simp [coreKinds])
  have hLO := leavesOut_privOutMem 𝐄𝐯 K r hcov ws' hpre (routeRail X) (routeRail_oldName X B V) hold
    (kitWiresOld X B V) hin (fun _ => True) (fun _ _ _ _ _ => trivial) _ (one_le_couponArity_kit X B V)
    (kit_fixed_le X B V r.program) sel starts (island := fun _ => true)
    (Core := fun J => ∀ x ∈ CExpr.tableNodesT J, coreLeafL 𝐤 x.1 = true →
      portWordAt ws' x.2.2 ∈ plusIslandI_Zs X B)
    (fun i t w sg core hi hsg hc => ⟨rfl, fun x hx hl => ?_⟩)
  · refine leafNodesAt_of_tableNodes _ _ _ _ (fun x hx hl => ?_)
    rcases tableNodes_leavesOut _ hLO x hx with hL | ⟨J, -, hJ, hxJ⟩
    · have h1 := (hL.1 _ _ _ rfl).1
      rw [h1, plusCatalogue_transLabel, coreLeafL_trLabel] at hl
      exact absurd hl Bool.false_ne_true
    · exact hJ x hxJ hl
  · have hb := kitDetached_bank X B V K r hcov (List.mem_of_getElem? hi) hsg
    have hClk := kitCloseLabel_coreOf X B V sg.1 hb
    obtain ⟨o, hxo⟩ := leavesFrom_of_tableNodes core 0 x hx
    obtain ⟨Zw, k', l', kd, o₀, i₀, vb₀, -, -, -, -, -, ht, hdi⟩ := islandCore_decLeaf _ (coreLeafL 𝐤)
      (by show coreLeafL 𝐤 ((𝐄𝐯).labDp sg.1) = false; unfold coreLeafL; rw [hDp])
      (fun _ => by show coreLeafL 𝐤 ((𝐄𝐯).labSl sg.1) = false; unfold coreLeafL; rw [hSl])
      (by show coreLeafL 𝐤 (kitCloseLabel X B V sg.1 sg.2.1) = false; unfold coreLeafL; rw [hClk])
      (by show coreLeafL 𝐤 ((𝐄𝐯).labCu sg.1) = false; unfold coreLeafL; rw [hCu]) hc 0 hxo hl
    obtain ⟨d, hd, -, -, hw⟩ := decIn_toG ((𝐄𝐯).leafP r.program) ((𝐂𝐚𝐭).colourLetter sg.1 false)
      ((𝐄𝐯).decZ sg.1) (evalBase 𝐂𝐚𝐭 𝐄𝐯 K r i) sg.2.2 ((𝐂𝐚𝐭).emptyAddr r.program, false) ((𝐄𝐯).labCl sg.1 sg.2.1)
      ((𝐄𝐯).labCu sg.1) ((𝐄𝐯).labDp sg.1) ((𝐄𝐯).labSl sg.1) ((𝐄𝐯).labDl sg.1) ((𝐄𝐯).decs sg.1) ws'
      ((𝐂𝐚𝐭).plusProgram r.program).word ((𝐄𝐯).decL sg.1) (kit_word_islandAddr X B V K r ws' hws i t w sg hi hsg)
      sg.2.2 0 (fun j ξ h => by simpa using h)
      (fun d _ a ha => portWord_leafAddr X B V r.program (plusOld_letters X B V (B.old _ a ha))) hdi
    rw [ht, hw]
    exact kit_decZ_mem X B V K r hcov hi hsg d hd

end Kit

end SymPlGH.Paper.Section14Record
