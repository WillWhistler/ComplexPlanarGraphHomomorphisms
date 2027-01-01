module

public import SymPlGH.Paper.Section14PlusDiscFamilySeamRoot
public import SymPlGH.Paper.Section14PlusDiscFamilyROffConcrete
public import SymPlGH.Paper.Section14PlusDiscFamilyConcrete
public import SymPlGH.Paper.Section14PlusDiscSeamRows
public import SymPlGH.Paper.Section14PlusDiscFamilyRowRoot

/-!
# The entries and the stations of the pruned family of the disc with seams of the root (Lemma 14.36)

At the outcome of the run the tokens of the symbolic disc with seams of the root are printed (`discRootToksS_exists`);
the symbolic disc spells the disc with seams (`sDiscAtS_of_discAt'`). So the right offsets of the pruned family of the
disc with seams (`discROffS_exists`), its entries with given keys (`discEntriesS_exists`) and the entries at their reached
stations (`discStationEntriesS_exists`) are printed by programs, where the disc with seams is valid, its ports are
bounded and its wrap keys are printed.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Section14Composite
open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute
  SymPlGH.Paper.Section14RecordKit
open SymPlGH.Record.Direct.CompileProg (NB BB PB TB windowsProgram windowsProgram_run)
open SymPlGH.Record.Direct.CoreProg (wordLens wordLensProgram wordLensProgram_run)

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
local notation "𝐑" => routeTyping X
local notation "𝐞𝐱" => concExtra X
local notation "𝐂" => (concreteCat X : PlusCatalogue (plusDataAt X (routeTyping X) (concExtra X)))
local notation "𝐊" => recordKit X Cp.tagPeriod
local notation "𝐂𝐏" => concreteCataloguePrograms X
local notation "𝐊𝐏" => datumKitPrograms X Cp.tagPeriod
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X 𝐑 𝐞𝐱) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X 𝐑 𝐞𝐱)
local notation "𝐌" => plusML X 𝐑 𝐞𝐱
local notation "𝐕" => ClassVariant D DL DR C

variable (S : Section14Concrete X Cp) (cands : Bool → List Letter)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 480000 in
/-- **The tokens of the symbolic disc with seams of the root of the outcome, as a program on the inputs**, with the
program `tree` of the detached trees. -/
theorem discRootToksS_exists (hmc : S.pieces.MapCosts)
    (tree : Program (SIn (plusDataAt X 𝐑 𝐞𝐱)) (Option (TD (plusDataAt X 𝐑 𝐞𝐱) × ℕ)) (sinBits _) (detEvalB _))
    (htree : ∀ (i : ℕ) (t : RTree) (w : ℕ) (ts : List (TokParts (plusDataAt X 𝐑 𝐞𝐱))) (c : SDiscCtx) (m : Letter),
      c.Sound 𝐂 → Backward c.1.program → (𝐊.detached t c.1.program w).src = [m] →
      tree.run (((i, .detached t w), ts), c) =
        (sDetTree 𝐂 c.1.program (discLegCOf (Cp := Cp) X c.1) i (𝐂.side m) t 2 c.2.2.1).map
          fun v => (tdOf 𝐂 c.1.program v.1, v.2)) :
    ∃ toksP : Program (Input D) (List (DTok (plusDataAt X 𝐑 𝐞𝐱))) (InputBits D) (dtoksBits _),
      ∀ x r root, (S.pieces.run x).outcome = some (r, root) →
        ∀ Δs, sDiscAt (sNodePartsS 𝐂 𝐊 r.program (Record.discLeg 𝐂 𝐊 r) cands (r.exprLegs 𝐊)
            (Record.gapPlan 𝐂 𝐊 r)) r r.rootNode = some Δs →
          toksP.run x = Disc.stoks 𝐂 r.program Δs := by
  obtain ⟨rootP, hroot⟩ := discRootPS_exists cands (discLegCOf (Cp := Cp) X) (discExpansionP X) 𝐂𝐏 𝐊𝐏
    (discLegCP (Cp := Cp) X) (discLegCP_run X) datumIsWireP tree 𝐊.arity (discExpansionP_run X S)
    (fun a => datumIsWireP_run X Cp.tagPeriod a) htree
  refine ⟨(optionGetD (dtoksBits _) []).comp (rootP.comp (discCtxP X S)), ?_⟩
  intro x r root h Δs hΔs
  obtain ⟨hcl, -, -, -, hinv, -⟩ := S.pieces.outcome_spec h
  have hb : FixedWordsLE 𝐊.arity r := hinv.fixedArity
  have hleg : discLegCOf (Cp := Cp) X r = Record.discLeg 𝐂 𝐊 r := discLegOfP_eq 𝐂 𝐊 𝐂𝐏 𝐊𝐏 𝐊.arity r hb
  have hc := discCtxP_run X S hmc h
  have hn : (r.below (r.exprs.length + 1) r.rootNode).Nodup := below_nodup_outcome X Cp.tagPeriod hinv hcl
  have hg : ∀ i e, r.exprs[i]? = some e → goodFixed 𝐊.arity ((discCtxP X S).run x) i e := by
    intro i e he
    have hm := hinv.fixedArity e (List.mem_of_getElem? he)
    rw [hc]
    cases e with
    | fixed t s g => simp only at hm; exact ⟨(Nat.le_add_right _ _).trans hm, (Nat.le_add_left _ _).trans hm⟩
    | fixedMap t s g => simp only at hm; exact ⟨(Nat.le_add_right _ _).trans hm, (Nat.le_add_left _ _).trans hm⟩
    | _ => trivial
  have hrun := hroot ((discCtxP X S).run x) (by rw [hc]; exact hinv) (by rw [hc]; exact hn)
    (discCtxP_sound X S hmc h) (by rw [hc] at hg ⊢; exact hg)
  rw [Program.comp_run, Program.comp_run, hrun, hc]
  rw [hleg]
  change (sDiscAt (sNodePartsS 𝐂 𝐊 r.program (Record.discLeg 𝐂 𝐊 r) cands (r.exprLegs 𝐊) (Record.gapPlan 𝐂 𝐊 r)) r
    r.rootNode |>.map (Disc.stoks 𝐂 r.program) |>.getD []) = _
  rw [hΔs]
  rfl

/-- **The symbolic disc with seams of the root spells the disc with seams** at an outcome. -/
theorem sDiscAtS_of_discAt' {x : Input D} {r : Record} {root : ℕ} (h : (S.pieces.run x).outcome = some (r, root))
    {Δ : Disc Letter (SymPlGH.Paper.Section14Composite.Piece (plusDataAt X 𝐑 𝐞𝐱))}
    (hΔ : Record.discAt' 𝐂 (Record.discLeg 𝐂 𝐊 r) cands 𝐊 r root = some Δ) :
    ∃ Δs, sDiscAt (sNodePartsS 𝐂 𝐊 r.program (Record.discLeg 𝐂 𝐊 r) cands (r.exprLegs 𝐊) (Record.gapPlan 𝐂 𝐊 r)) r
      r.rootNode = some Δs ∧ DRel 𝐂 r.program Δs Δ := by
  obtain ⟨-, -, -, -, -, -, -, hrootEq, -⟩ := S.pieces.outcome_spec h
  have hrel := sDiscAt_discAt'_rel 𝐂 (Record.discLeg 𝐂 𝐊 r) cands 𝐊 r r.rootNode
  rw [hrootEq, hΔ] at hrel
  rw [← hrootEq] at hrel
  revert hrel
  cases sDiscAt (sNodePartsS 𝐂 𝐊 r.program (Record.discLeg 𝐂 𝐊 r) cands (r.exprLegs 𝐊) (Record.gapPlan 𝐂 𝐊 r)) r
    r.rootNode with
  | none => intro hrel; exact hrel.elim
  | some Δs => intro hrel; exact ⟨Δs, rfl, hrel⟩

theorem readCapLeaf_decide_old :
    (readCapLeaf (A := SymPlGH.Paper.Section14Composite.Piece (plusDataAt X 𝐑 𝐞𝐱))
      (fun a : Letter => decide (a.1 ∈ 𝐂.oldNames) = true)) = readCapLeaf (fun a : Letter => a.1 ∈ 𝐂.oldNames) := by
  funext δ
  cases δ <;> simp [readCapLeaf]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 640000 in
/-- **The right offsets of the pruned family of the disc with seams at an outcome**, where the disc with seams is
valid. -/
theorem discROffS_exists (hmc : S.pieces.MapCosts)
    (hvalid : ∀ x r root, (S.pieces.run x).outcome = some (r, root) →
      ∀ Δ, Record.discAt' 𝐂 (Record.discLeg 𝐂 𝐊 r) cands 𝐊 r root = some Δ → Δ.Valid (plusKinds 𝐂 r.program)) :
    ∃ p : Program (Input D) (List (Equiv.Perm 𝐕)) (InputBits D) (listBitEncoding (finTypeBits _)),
      ∀ x r root, (S.pieces.run x).outcome = some (r, root) →
        ∀ Δ, Record.discAt' 𝐂 (Record.discLeg 𝐂 𝐊 r) cands 𝐊 r root = some Δ →
          p.run x =
            (discPrunedFamily (readCapLeaf (fun a : Letter => a.1 ∈ 𝐂.oldNames)) Δ).reverse.map
              fun e => pathOffset (plusRootStepLift X r (Δ.term (plusKinds 𝐂 r.program))) e.2 := by
  obtain ⟨toksP, htoks⟩ := discRootToksS_exists X S cands hmc
    (detTreeP 𝐂𝐏 𝐊𝐏 (discLegCP (Cp := Cp) X) (discLegCOf (Cp := Cp) X) (discLegCP_run X))
    (fun i t w ts c m hc hb hm => detTreeP_run 𝐂𝐏 𝐊𝐏 (discLegCP (Cp := Cp) X)
      (discLegCOf (Cp := Cp) X) (discLegCP_run X) i t w ts c hc hb m hm)
  let perm := rOffPermP 𝐓𝐋𝐔 (plusDataAt X 𝐑 𝐞𝐱).X (𝐂𝐏).letterOf (𝐂𝐏).letterOf_run
  refine ⟨rOffListP toksP (plusDiscWsP X S) (discOldLetterP X) (perm false) (perm true), ?_⟩
  intro x r root h Δ hΔ
  obtain ⟨Δs, hΔs, hDR⟩ := sDiscAtS_of_discAt' X S cands h hΔ
  rw [← readCapLeaf_decide_old X]
  refine rOffListP_run toksP (plusDiscWsP X S) (discOldLetterP X) (perm false) (perm true)
    𝐂 r.program _ (𝐓𝐋𝐔).σ (discOldLetterP_run X) ?_ ?_ x hDR (hvalid x r root h Δ hΔ)
    (htoks x r root h Δs hΔs) (plusDiscWsP_run X S h)
  · exact fun w => rOffPermP_run 𝐓𝐋𝐔 (plusDataAt X 𝐑 𝐞𝐱).X (𝐂𝐏).letterOf (𝐂𝐏).letterOf_run false _ w
  · intro w
    rw [rOffDual, dualStr_eq]
    exact rOffPermP_run 𝐓𝐋𝐔 (plusDataAt X 𝐑 𝐞𝐱).X (𝐂𝐏).letterOf (𝐂𝐏).letterOf_run true _ w

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 480000 in
/-- **The entries of the pruned family of the disc with seams of the root, as a program on the inputs**: with the
keys printed by `keysP` and ports of at most `b` items, it prints the entries of the pruned family, the last first. -/
theorem discEntriesS_exists (hmc : S.pieces.MapCosts)
    (keysP : Program (Input D) (List (List Step × WrapKey)) (InputBits D)
      (listBitEncoding (prodBitEncoding stepsBits wrapKeyBits))) (b : ℕ)
    (hport : ∀ x r root, (S.pieces.run x).outcome = some (r, root) →
      ∀ Δ, Record.discAt' 𝐂 (Record.discLeg 𝐂 𝐊 r) cands 𝐊 r root = some Δ →
        ∀ e ∈ discPrunedFamily (readCapLeaf (fun a : Letter => a.1 ∈ 𝐂.oldNames)) Δ, e.1.port.length ≤ b) :
    ∃ entriesP : Program (Input D) (List (DiscEntry (plusDataAt X 𝐑 𝐞𝐱))) (InputBits D)
        (listBitEncoding (discEntryBits _)),
      ∀ x r root, (S.pieces.run x).outcome = some (r, root) →
        ∀ Δ, Record.discAt' 𝐂 (Record.discLeg 𝐂 𝐊 r) cands 𝐊 r root = some Δ →
          entriesP.run x =
            (discPrunedFamily (readCapLeaf (fun a : Letter => a.1 ∈ 𝐂.oldNames)) Δ).reverse.map
              (discEntryOf (keysP.run x)) := by
  obtain ⟨toksP, htoks⟩ := discRootToksS_exists X S cands hmc
    (detTreeP 𝐂𝐏 𝐊𝐏 (discLegCP (Cp := Cp) X) (discLegCOf (Cp := Cp) X) (discLegCP_run X))
    (fun i t w ts c m hc hb hm => detTreeP_run 𝐂𝐏 𝐊𝐏 (discLegCP (Cp := Cp) X)
      (discLegCOf (Cp := Cp) X) (discLegCP_run X) i t w ts c hc hb m hm)
  refine ⟨entriesGP toksP (plusDiscWsP X S) (discOldLetterP X) b keysP, ?_⟩
  intro x r root h Δ hΔ
  obtain ⟨Δs, hΔs, hDR⟩ := sDiscAtS_of_discAt' X S cands h hΔ
  rw [← readCapLeaf_decide_old X]
  exact entriesGP_run 𝐂 r.program (fun a : Letter => decide (a.1 ∈ 𝐂.oldNames)) toksP (plusDiscWsP X S)
    (discOldLetterP X) b keysP (discOldLetterP_run X) x hDR (htoks x r root h Δs hΔs) (plusDiscWsP_run X S h)
    (by rw [readCapLeaf_decide_old X]; exact hport x r root h Δ hΔ)

open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram
  inProgram_run) in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 480000 in
/-- **The wrap keys of the disc with seams, as a program**, from those of the disc without seams with the positions
moved by a program `posP`, where the disc of the root exists and the keys with seams are those without seams with the
positions moved. -/
theorem discKeysS_of_pos (hmc : S.pieces.MapCosts)
    (posP : Program (List Step × Input D) (List Step) (prodBitEncoding stepsBits (InputBits D)) stepsBits)
    (hroot : ∀ x r root, (S.pieces.run x).outcome = some (r, root) →
      (Record.discAt 𝐂 (Record.discLeg 𝐂 𝐊 r) 𝐊 r root).isSome)
    (hpos : ∀ x r root, (S.pieces.run x).outcome = some (r, root) →
      ∀ Δ, Record.discAt' 𝐂 (Record.discLeg 𝐂 𝐊 r) cands 𝐊 r root = some Δ →
        Record.wrapKeys' 𝐂 𝐊 r (Record.discLeg 𝐂 𝐊 r) cands root 0 =
          (Record.wrapKeys 𝐂 𝐊 r (Record.discLeg 𝐂 𝐊 r) root 0).map fun e => (posP.run (e.1, x), e.2)) :
    ∃ keysP : Program (Input D) (List (List Step × WrapKey)) (InputBits D)
      (listBitEncoding (prodBitEncoding stepsBits wrapKeyBits)),
      ∀ x r root, (S.pieces.run x).outcome = some (r, root) →
        ∀ Δ, Record.discAt' 𝐂 (Record.discLeg 𝐂 𝐊 r) cands 𝐊 r root = some Δ →
          keysP.run x = Record.wrapKeys' 𝐂 𝐊 r (Record.discLeg 𝐂 𝐊 r) cands root 0 := by
  obtain ⟨kP, hk⟩ := discKeys_exists X S hmc
  refine ⟨mapWithProgram kP ((posP.comp (((projectFirst stepsBits wrapKeyBits).comp
      (entProgram (eI := InputBits D) (prodBitEncoding stepsBits wrapKeyBits))).fanout
      (inProgram (Program.identity (InputBits D))))).fanout
    ((projectSecond stepsBits wrapKeyBits).comp (entProgram (eI := InputBits D) (prodBitEncoding stepsBits wrapKeyBits)))),
    ?_⟩
  intro x r root h Δ hΔ
  obtain ⟨Δ0, hΔ0⟩ := Option.isSome_iff_exists.mp (hroot x r root h)
  rw [hpos x r root h Δ hΔ, mapWithProgram_run, hk x r root h Δ0 hΔ0]
  simp [Program.comp_run, Program.fanout_run, entProgram_run, inProgram_run, Program.identity_run]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 640000 in
/-- **The list of the discs of the disc with seams at their reached stations, from the innermost outwards**
(Lemma 14.36): where the disc with seams of the root is valid, its ports are bounded and its wrap keys are printed,
each retained position contributes its entries at precisely the reached blocks of its right offset. -/
theorem discStationEntriesS_exists (hmc : S.pieces.MapCosts)
    (hvalid : ∀ x r root, (S.pieces.run x).outcome = some (r, root) →
      ∀ Δ, Record.discAt' 𝐂 (Record.discLeg 𝐂 𝐊 r) cands 𝐊 r root = some Δ → Δ.Valid (plusKinds 𝐂 r.program))
    (b : ℕ)
    (hport : ∀ x r root, (S.pieces.run x).outcome = some (r, root) →
      ∀ Δ, Record.discAt' 𝐂 (Record.discLeg 𝐂 𝐊 r) cands 𝐊 r root = some Δ →
        ∀ e ∈ discPrunedFamily (readCapLeaf (fun a : Letter => a.1 ∈ 𝐂.oldNames)) Δ, e.1.port.length ≤ b)
    (hkeys : ∃ keysP : Program (Input D) (List (List Step × WrapKey)) (InputBits D)
      (listBitEncoding (prodBitEncoding stepsBits wrapKeyBits)),
      ∀ x r root, (S.pieces.run x).outcome = some (r, root) →
        ∀ Δ, Record.discAt' 𝐂 (Record.discLeg 𝐂 𝐊 r) cands 𝐊 r root = some Δ →
          keysP.run x = Record.wrapKeys' 𝐂 𝐊 r (Record.discLeg 𝐂 𝐊 r) cands root 0) :
    DiscStationEntries' X S cands := by
  obtain ⟨keysP, hkeysP⟩ := hkeys
  obtain ⟨ep, he⟩ := discEntriesS_exists X S cands hmc keysP b hport
  obtain ⟨op, ho⟩ := discROffS_exists X S cands hmc hvalid
  refine ⟨rOffStationsP ep op (reachedAt 𝐓𝐋𝐔 𝐌), ?_⟩
  intro x r root h Δ hΔ
  have he' := he x r root h Δ hΔ
  rw [hkeysP x r root h Δ hΔ] at he'
  rw [rOffStationsP_run ep op (reachedAt 𝐓𝐋𝐔 𝐌) x _ _ _ he' (ho x r root h Δ hΔ)]
  simp only [plusDiscList, plusStations, List.map_flatMap, List.map_map, Function.comp_def]

end SymPlGH.Paper.Section14Record

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Section14Composite
open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute
  SymPlGH.Paper.Section14RecordKit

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
local notation "𝐑" => routeTyping X
local notation "𝐞𝐱" => concExtra X
local notation "𝐂" => (concreteCat X : PlusCatalogue (plusDataAt X (routeTyping X) (concExtra X)))
local notation "𝐊" => recordKit X Cp.tagPeriod

variable {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) (cands : Bool → List Letter)

/-- **The entries of the disc with seams at their reached stations on the concrete parts**: where the disc with seams
of the root is valid, its ports are bounded, and its wrap keys are those without seams with the positions moved by a
program `posP`. -/
theorem discStationEntriesH_exists
    (hvalid : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ Δ, Record.discAt' 𝐂 (Record.discLeg 𝐂 𝐊 r) cands 𝐊 r root = some Δ → Δ.Valid (plusKinds 𝐂 r.program))
    (b : ℕ)
    (hport : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ Δ, Record.discAt' 𝐂 (Record.discLeg 𝐂 𝐊 r) cands 𝐊 r root = some Δ →
        ∀ e ∈ discPrunedFamily (readCapLeaf (fun a : Letter => a.1 ∈ 𝐂.oldNames)) Δ, e.1.port.length ≤ b)
    (posP : Program (List Step × Input D) (List Step) (prodBitEncoding stepsBits (InputBits D)) stepsBits)
    (hpos : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ Δ, Record.discAt' 𝐂 (Record.discLeg 𝐂 𝐊 r) cands 𝐊 r root = some Δ →
        Record.wrapKeys' 𝐂 𝐊 r (Record.discLeg 𝐂 𝐊 r) cands root 0 =
          (Record.wrapKeys 𝐂 𝐊 r (Record.discLeg 𝐂 𝐊 r) root 0).map fun e => (posP.run (e.1, x), e.2)) :
    DiscStationEntries' X H.concrete cands :=
  discStationEntriesS_exists X H.concrete cands H.mapCosts hvalid b hport
    (discKeysS_of_pos X H.concrete cands H.mapCosts posP
      (fun x r root h => by rw [plusRunDisc_at X H h]; rfl) hpos)

end SymPlGH.Paper.Section14Record
