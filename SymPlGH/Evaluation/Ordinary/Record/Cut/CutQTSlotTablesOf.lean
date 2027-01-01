module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQTRoleTablesOfCut
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQTablesGatedCut
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQTReaderTableCut
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQBlockTableOf
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQTFramesOfTables
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The slot frames of the T-frame of type Q at the cut from the tables of the roles

Lemma 17.27 (**Q**).

At every split of type Q at the cut the slot frames read off by keys (`cutQFrLc`, `cutQFrRLc`, `cutQPlainMLc`, with
the sectors `cutQSecFc`, `cutQSecRc`) have as tables of the roles their strand matrices: the guarded roles without a
gate (`cutQT_split_table`, …, `cutQT_copy_table`), the gated roles (`cutQ_edgeTable`, …), the root, the counit and the
line swaps (`cutQT_root_table`, `cutQT_counit_table`, `cutQT_swap_table`), the collected blocks (`cutQ_blockTable`)
and the readers of the sort letters (`cutQ_readerTable`) (`cutQTRoleTables_cut`); the tables of the atoms without a
carrier vanish at the twist one (`cutQ_hone`, from `table_one_zero_cut`). So these slot frames exist at every split
(`cut_qt_slot_tables_exist`), and with them the tables of type Q over every split (`cutQTablesOverSplit_cut`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Geometry LabelProp Strand CodeLegs
open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Record
open SymPlGH SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity)
open SymPlGH.Algebra.Super (gradingOp)
open Matrix
open scoped Matrix Kronecker BigOperators

namespace Ribbon

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq
attribute [local instance] CutRecordCore.fJ CutRecordCore.dJ CutRecordCore.fGy CutRecordCore.dGy
attribute [local instance] CutRecordCore.gG CutRecordCore.fG CutRecordCore.dG CutRecordCore.aG
attribute [local instance] CutRecordCore.fBlk CutRecordCore.dBlk CutRecordCore.nB CutRecordCore.nD
attribute [local instance] CutQCoords.dec CutQCoords.grp CutQCoords.deq CutQCoords.nz

section Tables

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  {T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀} {I : CutRecordInputs T} {hμ : I.μ = 2}
  {extra : Finset ℂ} {R : PhysRecordField P (physCover T extra)} {G : CutQGauge I hμ R}

open scoped Notation.PRo Notation.PσL SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PL Notation.PSig_2
  Notation.BF Notation.HQ Notation.GG Notation.PΦ_2 Notation.PC_PKs Notation.HS Notation.RdF Notation.FamR

variable (d : CutQSplitDataG I hμ R G)

open scoped Notation.QCQ Notation.QSQ Notation.QSA Notation.SA_CFz Notation.PEx_2 Notation.CC Notation.HUB_PFLc_etc

attribute [local instance] cutQ_blk_nonempty

open scoped Notation.LAW_TAB

set_option maxHeartbeats 400000 in
open Classical in
/-- **The tables of the atoms without a carrier vanish at the twist one at the cut** (`table_one_zero_cut`: the twists
of their pairs of matrix parts are zero). -/
theorem cutQ_hone (G' : NonemptyConnectedPublicGraphInput) (t : Fin (tagCount (PEx G')) → Fin I.D) (a : RefAtom PSig)
    (p : Path I.J₀ ((PSig).input a.1)) (q : Path I.J₀ ((PSig).output a.1))
    (ha : xFlagC PRo (physRoleOf T R) a.1 = none) (_ : LAW G' t a p q) : TAB G' t a p q 1 = 0 := by
  obtain ⟨hbb, hS⟩ := cutQ_Sq_blocks d G' t
  rw [hS]
  have h := (HQ).table_one_zero_cut (ρ := PRo) (σ' := PσL) (g₀ := I.tagIx (compiledLetterIdx Lf.period .even) 0)
    (m₀ := cutQm₀ (I := I)) (rest := qMultRest (cutKXQ I)) (hσ := HS) (hlA2 := d.hlA2)
    (hlX2 := d.hlX2) (gr := cutQGrd (I := I) (G := G)) (hrest := qMultRest_inj (cutKXQ I))
    (hrest_tog := qMultRest_tog (cutKXQ I)) (hline := cutQ_hline (I := I))
    (hgrA := cutQ_hgrA (I := I) (G := G)) (hgrX := cutQ_hgrX (I := I) (G := G)) (hdet := cutQ_hdet (I := I) (G := G))
    (crd := (CC).crd) (roleOf := physRoleOf T R) (sec := QSQ) (hub := HUB) (Ψt := fun a => (PKs a).Ψ)
    (idx := fun a => (PKs a).idx) (e := I.e) (κ := R.L.complexEmbedding) (Btc := BtC G' t)
    (hcoup := physRoles_coupon_roleOf T R) (hhub := fun _ => rfl)
    (hsec0 := fun x t hx => (HQ).qSecQ_eq_zero PRo PσL d.hlA2 d.hlX2 HS x t hx) a ha t hbb p q
  exact h

/-- **The tables of the roles and of the readers at the cut** at the slot frames read off by keys. -/
theorem cutQTRoleTables_cut :
    CutQTRoleTables d (cutQFrLc d) (cutQFrRLc d) (cutQPlainMLc d) cutQSecFc cutQSecRc where
  root := cutQT_root_table d
  copy := cutQT_copy_table d
  counit := cutQT_counit_table d
  split := cutQT_split_table d
  cup := cutQT_cup_table d
  edge := cutQ_edgeTable d hμ
  cap := cutQT_cap_table d
  evenField := cutQ_evenFieldTable d hμ
  oddField := cutQ_oddFieldTable d hμ
  oddLeaf := cutQ_oddLeafTable d hμ
  exch := cutQ_exchTable d hμ
  swap := cutQT_swap_table d
  block := cutQ_blockTable d
  reader := cutQ_readerTable d hμ

/-- **Slot frames whose tables at the cut are the strand matrices** at every split of type Q. -/
theorem cutQTSlotTablesAt_cut : CutQTSlotTablesAt d :=
  ⟨cutQFrLc d, cutQFrRLc d, cutQPlainMLc d, cutQSecFc, cutQSecRc, cutQTRoleTables_cut d,
    fun G' t a p q ha hl => cutQ_hone d G' t a p q ha hl⟩

end Tables

/-- **Slot frames whose tables at the cut are the strand matrices exist at every split of type Q.** -/
theorem cut_qt_slot_tables_exist : CutQTSlotTablesExist := by
  intro q P Lf hdiag scale frt r₀ hr₀ hrh₀ hW₀ _ T I hμ extra R G d
  exact cutQTSlotTablesAt_cut d

/-- **The tables of type Q exist over every split** (`cutQTablesOverSplit_of_tables` at `cut_qt_slot_tables_exist`). -/
theorem cutQTablesOverSplit_cut : CutQTablesOverSplit :=
  cutQTablesOverSplit_of_tables cut_qt_slot_tables_exist

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
