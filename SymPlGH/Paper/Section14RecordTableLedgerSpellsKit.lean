module

public import SymPlGH.Paper.Section14RecordTableLedgerSpells
public import SymPlGH.Paper.Section14RecordTableLedgerKit

/-!
# The value of the table from the laws of the kit (Lemma 14.34)

The value clause of the facts of the table (`TableFacts.value`) asks for the laws of the kit at the expansion and, at
every outcome of the run, the facts of the catalogue on the letters of the program and the spelling of the detached
trees. The closed record of an outcome is covered by the catalogue (`Section14Pieces.outcome_spec`), so its detached
trees spell their strings (`Record.detachedSpells_of_covered`); the value clause follows from the laws of the kit and
the facts of the catalogue on every program (`Section14Pieces.tableValue_of_laws`). At the kit of the wire system the
letter of a wire `w` is `(w, false)`, and the laws and the facts of the catalogue hold (`recordKit_laws_kit`,
`pieceHyps_kit`): `kit_tableValueHyps`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.Decision.Even.Exist SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record
  SymPlGH.Paper.Section14RecordKit

namespace Section14Pieces

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R} (S : Section14Pieces D)

/-- **The value clause of the facts of the table** from the laws of the kit at the expansion and the facts of the
catalogue on the letters of every program. -/
theorem tableValue_of_laws {dimE : ℕ → ℕ} {wk : ℕ → Word} (hlaws : KitAtLaws S.cat dimE S.K wk S.scalars)
    (hp : ∀ ws, PieceHyps S.cat ws dimE) :
    ∃ (dimE : ℕ → ℕ) (wk : ℕ → Word), KitAtLaws S.cat dimE S.K wk S.scalars ∧
      ∀ x r root, (S.run x).outcome = some (r, root) → PieceHyps S.cat r.program dimE ∧
        ∀ e ∈ r.exprs, ∀ t w, e = .detached t w → t.SpellsV S.cat r.program (S.cat.side (S.K.wire w)) :=
  ⟨dimE, wk, hlaws, fun _ _ _ h =>
    ⟨hp _, Record.detachedSpells_of_covered hlaws.dims hlaws.detached (S.outcome_spec h).2.2.2.2.2.1.covered⟩⟩

end Section14Pieces

section Kit

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **The hypotheses of the value clause at the kit of the wire system**: the laws of the kit at the expansion (from
the reading of the maps `φ_ψ` of Lemma 14.22 as the expansion), the facts of the catalogue on the letters of every
program, and the letter `(w, false)` of every wire `w`. -/
theorem kit_tableValueHyps (hφ : Section14RecordKit.DetachedReads X) (r m : ℕ) :
    KitAtLaws (plusCatalogue X (routeBlocks X) (routeBanks X)) (routeTable X (routeTyping X)).alphabet.dim
        (Section14RecordKit.recordKit X r) (routeBlocks X).wl m ∧
      (∀ ws, PieceHyps (plusCatalogue X (routeBlocks X) (routeBanks X)) ws
        (routeTable X (routeTyping X)).alphabet.dim) ∧
      ∀ w, (plusCatalogue X (routeBlocks X) (routeBanks X)).side ((Section14RecordKit.recordKit X r).wire w) =
        (plusCatalogue X (routeBlocks X) (routeBanks X)).side (w, false) :=
  ⟨recordKit_laws_kit X hφ r m, pieceHyps_kit X (routeBlocks X) (routeBanks X), fun _ => rfl⟩

/-- **The detached trees of a record covered at the kit spell their strings.** -/
theorem kit_detachedSpells (hφ : Section14RecordKit.DetachedReads X) (k : ℕ) {r : Record}
    (hcov : r.Covered (plusCatalogue X (routeBlocks X) (routeBanks X)) (Section14RecordKit.recordKit X k)) :
    ∀ e ∈ r.exprs, ∀ t w, e = .detached t w →
      t.SpellsV (plusCatalogue X (routeBlocks X) (routeBanks X)) r.program
        ((plusCatalogue X (routeBlocks X) (routeBanks X)).side (w, false)) :=
  let h := kit_tableValueHyps X hφ k 0
  Record.detachedSpells_of_covered h.1.dims h.1.detached hcov

end Kit

end SymPlGH.Paper.Section14Record
