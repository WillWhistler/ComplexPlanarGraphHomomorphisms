module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingRootLensKit
public import SymPlGH.Paper.Section14RecordKitValues
public import SymPlGH.Paper.Section14RecordDetachedReversed
public import SymPlGH.Paper.Section14RecordTableLedgerKit
public import SymPlGH.Paper.Section14RecordTableLedger
public import SymPlGH.Paper.Section14RecordOutcomeFacts

/-!
# The comparison of `D⁺` with its evaluation at the record kit (Section 14.10; proof of Lemma 14.37)

At the kit of the route with the record kit of the values (`recordKit`), whose detached boxes start at the bank wire
read forwards (`recordKit_detached_src_false`), at every well-typed covered record with backward words whose root is
one of its nodes: `D⁺` at the starts of the runs exists and expands at the root (`kit_plus_root`), so does its
evaluation (`kit_eval_root`), the two match on the sites of the comparison (`matchAt_plusWith_evalWith_kit`), and
the comparisons of `D⁺` and of `D⁺` with readers on the added legs with the evaluation expression have sites of the
right lengths at the root (`lenGood_plusWith_record`, `lenGood_plusWith_addStarts_record`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open Matrix SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Section14RecordKit
open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation
  SymPlGH.UnitEquation
open scoped BigOperators

attribute [local instance] SymPlGH.Evaluation.Odd.Record.Expr.labelsFintype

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
local notation "𝐟" => rangeSection (routeLetters X).K
set_option hygiene false in
local notation "𝐜" => starRingEnd (routeLetters X).K.K
set_option hygiene false in
local notation "𝐁" => routeBlocks X
set_option hygiene false in
local notation "𝐕" => routeBanks X
set_option hygiene false in
local notation "𝐱" => kitExtra X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐑" => routeTyping X
set_option hygiene false in
local notation "𝐂" => plusCatalogue X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐐" => plusDataKit X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐄" => kitEvalData X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐑𝐋" => routeLifted (plusTD X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)))
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X)
set_option hygiene false in
local notation "𝐭𝐛𝐥" => plusEvalTableT X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))
  (kitIslandTable X (routeBlocks X) (routeBanks X))
set_option hygiene false in
local notation "𝐀" => (plusTDatum X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).regAlgebra
  (plusTD_laws X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)))
set_option hygiene false in
local notation "𝐏" => (routeLifted (plusTD X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)))
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X)).passage
  (plusTD_laws X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)))
set_option hygiene false in
local notation "𝐌" => routeMat (plusCore X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))) 𝐟 𝐜
set_option hygiene false in
local notation "𝚷" => twistedResolution (plusTDatum X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)))
  (plusTwist X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)))

set_option hygiene false in
local notation "𝚯" => (routeLifted (plusTD X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)))
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X)).liftedReader
  (fun a => (plusRD X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).readerCount a)
  (fun l a => plusTD_readerCount_lifted X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X)) _ _ _ l a)
set_option hygiene false in
local notation "𝐢𝐬𝐥" => islandSitesB (kitForced X (routeBlocks X) (routeBanks X))
  ((plusDataKit X (routeBlocks X) (routeBanks X)).code
    (1 : (plusTDatum X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).Perms))
set_option hygiene false in
local notation "𝐋𝐭" => (fun l : ℕ => l = plusTrLabel X (routeTyping X))

/-- **The detached boxes of the record kit start at the bank wire read forwards.** -/
theorem recordKit_detached_src_false (r' : ℕ) :
    ∀ t ws w m, ((recordKit X r').detached t ws w).src = [m] → m.2 = false := by
  intro t ws w m h
  rw [show ((recordKit X r').detached t ws w).src = [(w, false)] from detachedMapR_src t ws w] at h
  cases h
  rfl

/-- **`D⁺` exists and expands at the root at the kit**, at a well-typed covered record whose root is one of its nodes. -/
theorem kit_plus_root (K : RecordKit) (r : Record) (starts : ℕ → ℕ → ℕ → Bool) (hwt : r.WellTyped K)
    (hcov : r.Covered 𝐂 K) (hroot : r.rootNode < r.exprs.length) :
    (𝐂.plusFrom r.program (𝐂.stdLegS r.program (Record.fwdOut 𝐂 K r) starts) K (r.exprLegs K) 0 []
        r.exprs).getD r.rootNode none = some (Record.plusWith 𝐂 starts K r).2 ∧
      (CExpr.expandVars 𝐐.X (Record.tws 𝐂 K r) (Record.plusWith 𝐂 starts K r).2).isSome := by
  obtain ⟨src, tgt, hlg, -, -, -⟩ := hwt r.rootNode hroot
  obtain ⟨c, hc, E, ps, hE⟩ := PlusCatalogue.typed_fold r K (𝐂.stdLegS r.program (Record.fwdOut 𝐂 K r) starts)
    (fun i j o a ha => PlusCatalogue.typed_stdLegS _ starts i j o a ha) (plusCatalogue_wordsListed X 𝐁 𝐕 r.program)
    (kit_oldWords X 𝐁 𝐕 r.program) hwt r.exprs [] [] 0 rfl rfl rfl hcov (fun j la h => by simp at h) r.rootNode
    (src, tgt) hlg
  have h1 := plusFrom_root_of_isSome 𝐂 K r starts (by rw [hc]; rfl)
  rw [hc, Option.some.injEq] at h1
  refine ⟨by rw [hc, h1], ?_⟩
  rw [← h1]
  show (CExpr.expandVars 𝐐.X (𝐂.plusProgram r.program) c).isSome
  rw [hE]; rfl

/-- **The expansion `D⁺` and the evaluation at the starts of the runs give related entries node by node at the
kit.** -/
theorem kit_forall₂_plusFrom_evalFrom (K : RecordKit)
    (hK : ∀ t ws w m, (K.detached t ws w).src = [m] → m.2 = false) (r : Record) (hb : Backward r.program)
    (hwt : r.WellTyped K) (hcov : r.Covered 𝐂 K) (more : WordProgram)
    (hmore : Record.evalProgram 𝐂 𝐄 K r = 𝐂.plusProgram r.program ++ more) :
    List.Forall₂ (OptRel (EntryGood 𝐂 r 𝐋𝐭 𝐢𝐬𝐥 𝐀 (𝐑𝐋).dim (𝐑𝐋).σ 𝐏 𝐌 𝚷 𝚯 𝐭𝐛𝐥 more))
      (𝐂.plusFrom r.program (𝐂.stdLegS r.program (Record.fwdOut 𝐂 K r) (Record.runStarts 𝐂 K r)) K
        (r.exprLegs K) 0 [] r.exprs)
      (evalFrom 𝐂 𝐄 K (𝐂.stdLegS r.program (Record.fwdOut 𝐂 K r) (Record.runStarts 𝐂 K r)) r (r.exprLegs K) 0 []
        r.exprs) :=
  forall₂_plusFrom_evalFrom 𝐂 𝐄 K r 𝐋𝐭 𝐢𝐬𝐥 𝐀 (𝐑𝐋).dim (𝐑𝐋).σ 𝐏 𝐌 𝚷 𝚯 𝐭𝐛𝐥 more
    (fun t => twistedResolution_complete (plusTD_laws X 𝐑 𝐱) (plusTwist_laws X 𝐑 𝐱) t)
    (fun l a => (𝐑𝐋).liftedReader_sum (plusTD_laws X 𝐑 𝐱) _ _ l a) (kitEvalTable_tr X 𝐁 𝐕) rfl
    (Record.fwdOut 𝐂 K r) (Record.runStarts 𝐂 K r) (r.exprLegs K) (Record.exprLegs_inProgram K r hwt)
    (fun _ _ _ g _ _ => flatW_mem_letters 𝐂 (legWord r.program g))
    (kit_entryGood_detached X 𝚯 (fun l a => (𝐑𝐋).liftedReader_sum (plusTD_laws X 𝐑 𝐱) _ _ l a) K hK r hb more
      hmore (Record.runStarts 𝐂 K r) (startsAux_runStarts 𝐂 K r))
    0 [] [] r.exprs rfl hcov List.Forall₂.nil

/-- **The evaluation exists at the root at the kit** wherever `D⁺` does. -/
theorem kit_eval_root (K : RecordKit) (hK : ∀ t ws w m, (K.detached t ws w).src = [m] → m.2 = false) (r : Record)
    (hb : Backward r.program) (hwt : r.WellTyped K) (hcov : r.Covered 𝐂 K) (hroot : r.rootNode < r.exprs.length) :
    ((evalFrom 𝐂 𝐄 K (𝐂.stdLegS r.program (Record.fwdOut 𝐂 K r) (Record.runStarts 𝐂 K r)) r (r.exprLegs K) 0 []
      r.exprs).getD r.rootNode none).isSome := by
  obtain ⟨more, hmore⟩ := evalProgram_eq_append 𝐂 𝐄 K r
  have hrel := optRel_getD (kit_forall₂_plusFrom_evalFrom X K hK r hb hwt hcov more hmore) r.rootNode
  rw [(kit_plus_root X K r (Record.runStarts 𝐂 K r) hwt hcov hroot).1] at hrel
  revert hrel
  cases (evalFrom 𝐂 𝐄 K (𝐂.stdLegS r.program (Record.fwdOut 𝐂 K r) (Record.runStarts 𝐂 K r)) r (r.exprLegs K) 0 []
    r.exprs).getD r.rootNode none <;> intro hrel
  · exact hrel.elim
  · rfl

/-- **`D⁺` and its evaluation expression match on the sites of the comparison at the kit** (`matchAt_plusWith_evalWith`
at the starts of the runs, its hypotheses discharged at the kit). -/
theorem matchAt_plusWith_evalWith_kit (K : RecordKit)
    (hK : ∀ t ws w m, (K.detached t ws w).src = [m] → m.2 = false) (r : Record) (hb : Backward r.program)
    (hwt : r.WellTyped K) (hcov : r.Covered 𝐂 K) :
    MatchAt 𝐀 (𝐑𝐋).dim (𝐑𝐋).σ 𝐏 𝐌 𝚷 𝐐.readers 𝚯 𝐐.code 𝐐.readers_le 𝐐.X { 𝐐.X with table := 𝐭𝐛𝐥 }
      (Record.plusWith 𝐂 (Record.runStarts 𝐂 K r) K r).1 (Record.evalWith 𝐂 𝐄 K (Record.runStarts 𝐂 K r) r).1
      (Record.plusWith 𝐂 (Record.runStarts 𝐂 K r) K r).2 (Record.evalWith 𝐂 𝐄 K (Record.runStarts 𝐂 K r) r).2
      (siteFrom 𝐐.X (Record.plusWith 𝐂 (Record.runStarts 𝐂 K r) K r).1 𝐋𝐭 𝐢𝐬𝐥
        (Record.plusWith 𝐂 (Record.runStarts 𝐂 K r) K r).2 (Record.evalWith 𝐂 𝐄 K (Record.runStarts 𝐂 K r) r).2).1
      (siteFrom 𝐐.X (Record.plusWith 𝐂 (Record.runStarts 𝐂 K r) K r).1 𝐋𝐭 𝐢𝐬𝐥
        (Record.plusWith 𝐂 (Record.runStarts 𝐂 K r) K r).2 (Record.evalWith 𝐂 𝐄 K (Record.runStarts 𝐂 K r) r).2).2 := by
  obtain ⟨more, hmore⟩ := evalProgram_eq_append 𝐂 𝐄 K r
  exact matchAt_plusWith_evalWith 𝐂 𝐄 K r 𝐋𝐭 𝐢𝐬𝐥 𝐀 (𝐑𝐋).dim (𝐑𝐋).σ 𝐏 𝐌 𝚷 𝚯 𝐭𝐛𝐥 more
    (fun t => twistedResolution_complete (plusTD_laws X 𝐑 𝐱) (plusTwist_laws X 𝐑 𝐱) t)
    (fun l a => (𝐑𝐋).liftedReader_sum (plusTD_laws X 𝐑 𝐱) _ _ l a) (kitEvalTable_tr X 𝐁 𝐕) rfl
    (Record.runStarts 𝐂 K r) hwt hcov hmore (fun _ _ _ g _ _ => flatW_mem_letters 𝐂 (legWord r.program g))
    (kit_entryGood_detached X 𝚯 (fun l a => (𝐑𝐋).liftedReader_sum (plusTD_laws X 𝐑 𝐱) _ _ l a) K hK r hb more
      hmore (Record.runStarts 𝐂 K r) (startsAux_runStarts 𝐂 K r))

/-- **The comparison of `D⁺` with its evaluation expression has sites of the right lengths at the root at the record
kit** (the first clause of the variable invariant at the root): at a well-typed covered record with backward words
whose root is one of its nodes. -/
theorem lenGood_plusWith_record (r' : ℕ) (r : Record) (hb : Backward r.program) (hwt : r.WellTyped (recordKit X r'))
    (hcov : r.Covered 𝐂 (recordKit X r')) (hroot : r.rootNode < r.exprs.length) :
    LenGood 𝐐.X (Record.tws 𝐂 (recordKit X r') r) (SpecL 𝐋𝐭) (chainOrIsland 𝐢𝐬𝐥)
      (Record.plusWith 𝐂 (Record.runStarts 𝐂 (recordKit X r') r) (recordKit X r') r).2
      (Record.evalWith 𝐂 𝐄 (recordKit X r') (Record.runStarts 𝐂 (recordKit X r') r) r).2 := by
  have hp := kit_plus_root X (recordKit X r') r (Record.runStarts 𝐂 (recordKit X r') r) hwt hcov hroot
  exact lenGood_plusWith_kit X 𝚯 (fun l a => (𝐑𝐋).liftedReader_sum (plusTD_laws X 𝐑 𝐱) _ _ l a) (recordKit X r')
    (recordKit_detached_src_false X r') r hb hwt hcov (by rw [hp.1]; rfl)
    (kit_eval_root X (recordKit X r') (recordKit_detached_src_false X r') r hb hwt hcov hroot) hp.2

/-- **The comparison of `D⁺` with readers on the added legs with the evaluation expression has sites of the right
lengths at the root at the record kit** (the hypothesis `hA₀` of `siteA_fixed_plusWith`, at the starts of the runs):
at a well-typed covered record with backward words whose root is one of its nodes. -/
theorem lenGood_plusWith_addStarts_record (r' : ℕ) (r : Record) (hb : Backward r.program)
    (hwt : r.WellTyped (recordKit X r')) (hcov : r.Covered 𝐂 (recordKit X r')) (hroot : r.rootNode < r.exprs.length) :
    LenGood 𝐐.X (Record.tws 𝐂 (recordKit X r') r) (SpecL 𝐋𝐭) (chainOrIsland 𝐢𝐬𝐥)
      (Record.plusWith 𝐂 (Record.addStarts 𝐂 (recordKit X r') r (Record.runStarts 𝐂 (recordKit X r') r))
        (recordKit X r') r).2
      (Record.evalWith 𝐂 𝐄 (recordKit X r') (Record.runStarts 𝐂 (recordKit X r') r) r).2 := by
  have hp := kit_plus_root X (recordKit X r') r (Record.runStarts 𝐂 (recordKit X r') r) hwt hcov hroot
  exact lenGood_plusWith_addStarts_kit X 𝚯 (fun l a => (𝐑𝐋).liftedReader_sum (plusTD_laws X 𝐑 𝐱) _ _ l a)
    (recordKit X r') (recordKit_detached_src_false X r') r hb hwt hcov (by rw [hp.1]; rfl)
    (kit_eval_root X (recordKit X r') (recordKit_detached_src_false X r') r hb hwt hcov hroot) hp.2

/-- **At the closed record at the end of the run, `D⁺` against its evaluation expression has sites of the right
lengths at the root** at the record kit. -/
theorem lenGood_plusWith_outcome (r' : ℕ) {r : Record} {root : ℕ} (h : RunInv (recordKit X r') r)
    (hp : PlusInv 𝐂 (recordKit X r') r) (hcl : r.IsClosed root) :
    LenGood 𝐐.X (Record.tws 𝐂 (recordKit X r') r) (SpecL 𝐋𝐭) (chainOrIsland 𝐢𝐬𝐥)
      (Record.plusWith 𝐂 (Record.runStarts 𝐂 (recordKit X r') r) (recordKit X r') r).2
      (Record.evalWith 𝐂 𝐄 (recordKit X r') (Record.runStarts 𝐂 (recordKit X r') r) r).2 := by
  obtain ⟨hwt, hcov, hroot, -⟩ := outcome_facts 𝐂 (recordKit X r') h hp hcl
  exact lenGood_plusWith_record X r' r h.backward hwt hcov hroot

/-- **At the closed record at the end of the run, `D⁺` with readers on the added legs against the evaluation
expression has sites of the right lengths at the root** at the record kit. -/
theorem lenGood_plusWith_addStarts_outcome (r' : ℕ) {r : Record} {root : ℕ} (h : RunInv (recordKit X r') r)
    (hp : PlusInv 𝐂 (recordKit X r') r) (hcl : r.IsClosed root) :
    LenGood 𝐐.X (Record.tws 𝐂 (recordKit X r') r) (SpecL 𝐋𝐭) (chainOrIsland 𝐢𝐬𝐥)
      (Record.plusWith 𝐂 (Record.addStarts 𝐂 (recordKit X r') r (Record.runStarts 𝐂 (recordKit X r') r))
        (recordKit X r') r).2
      (Record.evalWith 𝐂 𝐄 (recordKit X r') (Record.runStarts 𝐂 (recordKit X r') r) r).2 := by
  obtain ⟨hwt, hcov, hroot, -⟩ := outcome_facts 𝐂 (recordKit X r') h hp hcl
  exact lenGood_plusWith_addStarts_record X r' r h.backward hwt hcov hroot

/-- **At the closed record at the end of the run, `D⁺` and its evaluation expression match on the sites of the
comparison** at the record kit. -/
theorem matchAt_plusWith_evalWith_outcome (r' : ℕ) {r : Record} {root : ℕ} (h : RunInv (recordKit X r') r)
    (hp : PlusInv 𝐂 (recordKit X r') r) (hcl : r.IsClosed root) :
    MatchAt 𝐀 (𝐑𝐋).dim (𝐑𝐋).σ 𝐏 𝐌 𝚷 𝐐.readers 𝚯 𝐐.code 𝐐.readers_le 𝐐.X { 𝐐.X with table := 𝐭𝐛𝐥 }
      (Record.plusWith 𝐂 (Record.runStarts 𝐂 (recordKit X r') r) (recordKit X r') r).1
      (Record.evalWith 𝐂 𝐄 (recordKit X r') (Record.runStarts 𝐂 (recordKit X r') r) r).1
      (Record.plusWith 𝐂 (Record.runStarts 𝐂 (recordKit X r') r) (recordKit X r') r).2
      (Record.evalWith 𝐂 𝐄 (recordKit X r') (Record.runStarts 𝐂 (recordKit X r') r) r).2
      (siteFrom 𝐐.X (Record.plusWith 𝐂 (Record.runStarts 𝐂 (recordKit X r') r) (recordKit X r') r).1 𝐋𝐭 𝐢𝐬𝐥
        (Record.plusWith 𝐂 (Record.runStarts 𝐂 (recordKit X r') r) (recordKit X r') r).2
        (Record.evalWith 𝐂 𝐄 (recordKit X r') (Record.runStarts 𝐂 (recordKit X r') r) r).2).1
      (siteFrom 𝐐.X (Record.plusWith 𝐂 (Record.runStarts 𝐂 (recordKit X r') r) (recordKit X r') r).1 𝐋𝐭 𝐢𝐬𝐥
        (Record.plusWith 𝐂 (Record.runStarts 𝐂 (recordKit X r') r) (recordKit X r') r).2
        (Record.evalWith 𝐂 𝐄 (recordKit X r') (Record.runStarts 𝐂 (recordKit X r') r) r).2).2 := by
  obtain ⟨hwt, hcov, -⟩ := outcome_facts 𝐂 (recordKit X r') h hp hcl
  exact matchAt_plusWith_evalWith_kit X (recordKit X r') (recordKit_detached_src_false X r') r h.backward hwt hcov

end Kit

end SymPlGH.Paper.Section14Record
