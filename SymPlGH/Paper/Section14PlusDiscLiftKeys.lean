module

public import SymPlGH.Paper.Section14PlusDiscLiftTagsP
public import SymPlGH.Paper.Section14PlusDiscFamilySeamConcrete
public import SymPlGH.Paper.Section14PlusDiscSeamRowsPos

/-!
# The wrap keys of the disc with seams of the root as a program (Lemma 14.36)

The position in the disc with seams of the root of a position of the disc of the root (`liftPos`) is printed by one
program on the inputs (`liftPosP_exists`): the walk of `lpLiftGP` on the tags of the tokens of the symbolic discs of
the root without and with seams. The keys of the wraps of the disc with seams are those of the disc without seams with
the positions so moved (`Record.wrapKeys'_eq_map`), so they are printed by a program (`discKeysLiftS_exists`), and the
entries of the disc with seams at their reached stations are printed (`discStationEntriesH_seams`), where the disc with
seams of the root is valid and its ports are bounded.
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
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run)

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

variable (S : Section14Concrete X Cp) (cands : Bool → List Letter)

/-- The tags of a list of tokens printed by a program, as a program on the position and the input. -/
def lpTagsOfP (toksP : Program (Input D) (List (DTok (plusDataAt X 𝐑 𝐞𝐱))) (InputBits D) (dtoksBits _)) :
    Program (List Step × Input D) (List ℕ) (prodBitEncoding stepsBits (InputBits D)) lpTB :=
  mapWithProgram (toksP.comp (projectSecond stepsBits (InputBits D)))
    ((projectFirst NB _).comp (entProgram (eI := prodBitEncoding stepsBits (InputBits D)) (dtokBits _)))

theorem lpTagsOfP_run (toksP : Program (Input D) (List (DTok (plusDataAt X 𝐑 𝐞𝐱))) (InputBits D) (dtoksBits _))
    (p : List Step) (x : Input D) : (lpTagsOfP X toksP).run (p, x) = (toksP.run x).map Prod.fst := by
  simp [lpTagsOfP, mapWithProgram_run, Program.comp_run, entProgram_run]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 640000 in
/-- **The positions in the disc with seams of the root, as a program** on the position and the input: at an outcome
where the disc of the root and the disc with seams of the root exist, it prints `liftPos` from the one to the other. -/
theorem liftPosP_exists (hmc : S.pieces.MapCosts) :
    ∃ posP : Program (List Step × Input D) (List Step) (prodBitEncoding stepsBits (InputBits D)) stepsBits,
      ∀ x r root, (S.pieces.run x).outcome = some (r, root) →
        ∀ Δ₀ Δ, Record.discAt 𝐂 (Record.discLeg 𝐂 𝐊 r) 𝐊 r root = some Δ₀ →
          Record.discAt' 𝐂 (Record.discLeg 𝐂 𝐊 r) cands 𝐊 r root = some Δ →
            ∀ p, posP.run (p, x) = liftPos Δ₀ Δ p := by
  obtain ⟨tP, ht⟩ := discRootToks_exists X S hmc
    (detTreeP 𝐂𝐏 𝐊𝐏 (discLegCP (Cp := Cp) X) (discLegCOf (Cp := Cp) X) (discLegCP_run X))
    (fun i t w ts c m hc hb hm => detTreeP_run 𝐂𝐏 𝐊𝐏 (discLegCP (Cp := Cp) X)
      (discLegCOf (Cp := Cp) X) (discLegCP_run X) i t w ts c hc hb m hm)
  obtain ⟨tP', ht'⟩ := discRootToksS_exists X S cands hmc
    (detTreeP 𝐂𝐏 𝐊𝐏 (discLegCP (Cp := Cp) X) (discLegCOf (Cp := Cp) X) (discLegCP_run X))
    (fun i t w ts c m hc hb hm => detTreeP_run 𝐂𝐏 𝐊𝐏 (discLegCP (Cp := Cp) X)
      (discLegCOf (Cp := Cp) X) (discLegCP_run X) i t w ts c hc hb m hm)
  refine ⟨lpLiftGP (lpTagsOfP X tP) (lpTagsOfP X tP') (projectFirst stepsBits (InputBits D)), ?_⟩
  intro x r root h Δ₀ Δ hΔ₀ hΔ p
  obtain ⟨-, -, -, -, -, -, -, hrootEq, -⟩ := S.pieces.outcome_spec h
  have hrel := sDiscAt_nodeParts_rel (Cat := 𝐂) (K := 𝐊) (Record.discLeg 𝐂 𝐊 r) r r.rootNode
  rw [hrootEq, hΔ₀] at hrel
  rw [← hrootEq] at hrel
  obtain ⟨Δs, hΔs, hDR⟩ : ∃ Δs, sDiscAt (sNodeParts 𝐂 𝐊 r.program (Record.discLeg 𝐂 𝐊 r) (r.exprLegs 𝐊)
      (Record.gapPlan 𝐂 𝐊 r)) r r.rootNode = some Δs ∧ DRel 𝐂 r.program Δs Δ₀ := by
    revert hrel
    cases sDiscAt (sNodeParts 𝐂 𝐊 r.program (Record.discLeg 𝐂 𝐊 r) (r.exprLegs 𝐊) (Record.gapPlan 𝐂 𝐊 r)) r
      r.rootNode with
    | none => intro hrel; exact hrel.elim
    | some Δs => intro hrel; exact ⟨Δs, rfl, hrel⟩
  obtain ⟨Δs', hΔs', hDR'⟩ := sDiscAtS_of_discAt' X S cands h hΔ
  rw [lpLiftGP_run, lpTagsOfP_run, lpTagsOfP_run, projectFirst_run, ht x r root h Δs hΔs,
    ht' x r root h Δs' hΔs', Disc.stoks_fst, Disc.stoks_fst, discRel_lpTags _ _ hDR, discRel_lpTags _ _ hDR',
    lpLift_tags]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 640000 in
/-- **The wrap keys of the disc with seams of the root, as a program**, where the disc of the root exists and the wires
of the seams exist: those of the disc of the root with the positions moved by the program of `liftPosP_exists`. -/
theorem discKeysLiftS_exists (hmc : S.pieces.MapCosts)
    (hroot : ∀ x r root, (S.pieces.run x).outcome = some (r, root) →
      (Record.discAt 𝐂 (Record.discLeg 𝐂 𝐊 r) 𝐊 r root).isSome)
    (hS : ∀ x r root, (S.pieces.run x).outcome = some (r, root) → SeamWiresExist 𝐂 r.program cands) :
    ∃ keysP : Program (Input D) (List (List Step × WrapKey)) (InputBits D)
      (listBitEncoding (prodBitEncoding stepsBits wrapKeyBits)),
      ∀ x r root, (S.pieces.run x).outcome = some (r, root) →
        ∀ Δ, Record.discAt' 𝐂 (Record.discLeg 𝐂 𝐊 r) cands 𝐊 r root = some Δ →
          keysP.run x = Record.wrapKeys' 𝐂 𝐊 r (Record.discLeg 𝐂 𝐊 r) cands root 0 := by
  obtain ⟨posP, hpos⟩ := liftPosP_exists X S cands hmc
  refine discKeysS_of_pos X S cands hmc posP hroot ?_
  intro x r root h Δ hΔ
  obtain ⟨Δ₀, hΔ₀⟩ := Option.isSome_iff_exists.mp (hroot x r root h)
  rw [Record.wrapKeys'_eq_map 𝐂 𝐊 r (Record.discLeg 𝐂 𝐊 r) cands
    (Record.seamPartsRel_of 𝐂 𝐊 r (Record.discLeg 𝐂 𝐊 r) cands (hS x r root h)) hΔ hΔ₀]
  exact List.map_congr_left fun e _ => by rw [hpos x r root h Δ₀ Δ hΔ₀ hΔ e.1]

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

variable {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W)

/-- **The wrap keys of the disc with seams of the root on the concrete parts, as a program**, at the candidate wires of
the banks. -/
theorem discKeysLiftH_exists :
    ∃ keysP : Program (Input D) (List (List Step × WrapKey)) (InputBits D)
      (listBitEncoding (prodBitEncoding stepsBits wrapKeyBits)),
      ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
        ∀ Δ, Record.discAt' 𝐂 (Record.discLeg 𝐂 𝐊 r) (plusSeamCands X) 𝐊 r root = some Δ →
          keysP.run x = Record.wrapKeys' 𝐂 𝐊 r (Record.discLeg 𝐂 𝐊 r) (plusSeamCands X) root 0 :=
  discKeysLiftS_exists X H.concrete (plusSeamCands X) H.mapCosts
    (fun x r root h => by rw [plusRunDisc_at X H h]; rfl) (fun _ r _ _ => plusSeamWiresExist X r.program)

/-- **The entries of the disc with seams at their reached stations on the concrete parts** (Lemma 14.36), at the
candidate wires of the banks: where the disc with seams of the root is valid and its ports are bounded. -/
theorem discStationEntriesH_seams
    (hvalid : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ Δ, Record.discAt' 𝐂 (Record.discLeg 𝐂 𝐊 r) (plusSeamCands X) 𝐊 r root = some Δ →
        Δ.Valid (plusKinds 𝐂 r.program))
    (b : ℕ)
    (hport : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ Δ, Record.discAt' 𝐂 (Record.discLeg 𝐂 𝐊 r) (plusSeamCands X) 𝐊 r root = some Δ →
        ∀ e ∈ discPrunedFamily (readCapLeaf (fun a : Letter => a.1 ∈ 𝐂.oldNames)) Δ, e.1.port.length ≤ b) :
    DiscStationEntries' X H.concrete (plusSeamCands X) :=
  discStationEntriesS_exists X H.concrete (plusSeamCands X) H.mapCosts hvalid b hport (discKeysLiftH_exists X H)

end SymPlGH.Paper.Section14Record
