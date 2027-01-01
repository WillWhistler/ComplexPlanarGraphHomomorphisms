module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeExpOK
public import SymPlGH.Paper.Section14RecordAssemblyConcreteMoves
public import SymPlGH.Paper.Section14RecordKitCatalogueFormsCovered
public import SymPlGH.Paper.Section14RecordPlusRunsGatherCoveredConcrete
public import SymPlGH.Paper.Section14RecordPlusDatumFacts
public import SymPlGH.Paper.Section14RecordPlusDatumWords

/-!
# The runs through the gathering maps after the merge at the matrix of the datum (Theorem 14.10; Lemma 14.23)

The words spelling the letters of the kit are words of old letters, and no old letter is a colour letter
(`plusCatalogue_wl_isColour`). So at the matrix of the datum the gathering maps have their runs at the record after
the merge of the unshaded bigon (`concrete_ubMergeGatherRuns`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.Section14RecordKit
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.WireSystemRoute

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **No old letter is a colour letter** of the catalogue at the kit. -/
theorem plusCatalogue_isColour_old (B : KitBlocks X) (V : KitBanks B) {M : ℕ}
    (hold : M ∈ (routeTable X (routeTyping X)).oldLetters) (o : Bool) : (plusCatalogue X B V).isColour (M, o) = false := by
  obtain ⟨hL, hR, -⟩ := (routeTable X (routeTyping X)).physicalLetters
  have hne : ∀ s, M ≠ (routeTable X (routeTyping X)).L.strand s := by
    intro s hs
    cases s
    · exact hL (by simpa [PhysicalLabels.strand, hs] using hold)
    · exact hR (by simpa [PhysicalLabels.strand, hs] using hold)
  simp only [PlusCatalogue.isColour, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
  exact ⟨hne false, hne true⟩

/-- **No letter of a word spelling a letter of the kit is a colour letter.** -/
theorem plusCatalogue_wl_isColour (B : KitBlocks X) (V : KitBanks B) :
    ∀ x : Letter, ∀ a ∈ (plusCatalogue X B V).wl x, (plusCatalogue X B V).isColour a = false := by
  intro x a ha
  rw [plusCatalogue_wl_eq] at ha
  obtain ⟨M, o⟩ := a
  unfold flatLetter at ha
  split_ifs at ha
  · obtain ⟨b, hb, e⟩ := mem_dualWord_fst ha
    have hold := B.old _ b hb
    rw [e] at hold
    exact plusCatalogue_isColour_old X B V hold o
  · exact plusCatalogue_isColour_old X B V (B.old _ _ ha) o

variable {X}

/-- **The runs through the gathering maps after the merge of the unshaded bigon** at the matrix of the datum. -/
theorem concrete_ubMergeGatherRuns (W : RouteWireSystem X) (r : ℕ) :
    ∀ (r₀ : Record) (i : ℕ) (vis : Bool), StageInv (recordKit X r) (routeBlocks X).letters r₀ →
      r₀.FormsSound (recordKit X r) (concreteKt X) → MergeContentShape r₀ i vis → MergeTreeShape r₀ i vis →
      PlusInv (concreteCat X) (recordKit X r) r₀ ∧ FaceCover (concreteCat X) (recordKit X r) r₀ →
      Record.GatherRunsAt (concreteCat X) (recordKit X r) (r₀.mergeOp i vis (concreteFormOps X r)) := by
  intro r₀ i vis hS hFs hsh _ hP
  have cast : ∀ {b b' : Bool → ℕ → Prop} (e : b = b')
      {ops : KitFormOps (recordKit X r) (concreteKt X) (routeBlocks X).letters b
        (fun v => (recordKit X r).gen v.src v.tgt v.f)},
      (concreteCat X).GatherCovered (recordKit X r) ops → (concreteCat X).GatherCovered (recordKit X r) (e ▸ ops) := by
    intro b b' e ops h
    subst e
    exact h
  have hgc : (concreteCat X).GatherCovered (recordKit X r) (concreteFormOps X r) :=
    cast _ (concreteCat_gatherCovered X r)
  have h : Record.GatherRunsAt (concreteCat X) (recordKit X r) (r₀.mergeOp i vis (concreteFormOps X r)) :=
    Record.gatherRunsAt_mergeOp (recordKit_detachedLocal X r) (recordKit_dim X r)
    ⟨(kitLaws W (routeBlocks X)).magic, (kitLaws W (routeBlocks X)).mate⟩ (concreteFormOps X r)
    (concreteFormOps_rotInv X r) (recordKit_mapClosure X r) (recordKit_bank_letters X r)
    (plusCatalogue_lettersApart X (routeBlocks X) (routeBanks X))
    (plusCatalogue_transColour X (routeBlocks X) (routeBanks X))
    (plusCatalogue_wl_isColour X (routeBlocks X) (routeBanks X))
    (plusCatalogue_lettersSpelled X)
    (plusCatalogue_wordsListed X (routeBlocks X) (routeBanks X))
    (plusCatalogue_oldWords X (routeBlocks X) (routeBanks X))
    (plusCatalogue_flatRename X (routeBlocks X) (routeBanks X)) (concreteCat_rotCovered' X r) hgc hS hFs hsh
    hP.1.covered
  exact @h

end SymPlGH.Paper.Section14Record
