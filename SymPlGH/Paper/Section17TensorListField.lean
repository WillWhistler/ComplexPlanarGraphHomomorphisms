module

public import SymPlGH.Paper.Section17NumberFieldPrintedQCut
public import SymPlGH.Paper.Section17NumberFieldPrintedPlainCut

/-! # The list entries in a common record field at the cut, Lemma 17.29 -/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section17

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary.TypedRecord
open SymPlGH.Evaluation.Ordinary.TypedRecord.Strand SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp
open SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Ordinary SymPlGH.Geometry SymPlGH.Evaluation.Ordinary.TypedRecord.CodeLegs
open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Record
open SymPlGH SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity)
open Matrix
open scoped Matrix Kronecker BigOperators

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq
attribute [local instance] CutRecordCore.fJ CutRecordCore.dJ CutRecordCore.fGy CutRecordCore.dGy
attribute [local instance] CutRecordCore.gG CutRecordCore.fG CutRecordCore.dG CutRecordCore.aG
attribute [local instance] CutRecordCore.fBlk CutRecordCore.dBlk CutRecordCore.nB CutRecordCore.nD
variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]

open SymPlGH.Evaluation.Odd.Overlap.ShiftClock (algNum mem_algNum)

variable (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) (I : CutRecordInputs T)
  {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))
  (V : ∀ (y : PLetter Lf.period) (l m : I.J₀), Matrix (I.Rg.Idx (.letter y) l m) (I.Rg.Idx (.letter y) l m) ℂ)

set_option hygiene false in
local notation "K₀" => RingHom.fieldRange R.L.complexEmbedding

/-- One field for the actual generators, tensor maps, gauge, opened label components,
read projections, scales, label operators on the letters and both orientations of the cups. -/
structure CutTensorField : Prop where
  entries : CutQEntries I R V
  tag : ∀ y g l m, EntriesIn K₀ (I.Tf y g l m)
  cup : ∀ x l m, EntriesIn K₀ (cupKB (physRoles T R) I.Pp.fibre (physLetterT T R) (cutLB T R) x l m)

open Classical in
private def tagNumbers : Finset ℂ :=
  Finset.univ.biUnion fun y : PLetter Lf.period => Finset.univ.biUnion fun g : I.Gy y =>
    Finset.univ.biUnion fun l : I.J₀ => Finset.univ.biUnion fun m : I.J₀ => entrySet (I.Tf y g l m)

open Classical in
private def cupNumbers : Finset ℂ :=
  Finset.univ.biUnion fun x : CompiledLetter Lf.period => Finset.univ.biUnion fun l : I.J₀ =>
    Finset.univ.biUnion fun m : I.J₀ =>
      entrySet (cupKB (physRoles T R) I.Pp.fibre (physLetterT T R) (cutLB T R) x l m)

private theorem tagNumbers_alg : ∀ z ∈ tagNumbers T I, IsAlgebraic ℚ z := by
  intro z hz
  obtain ⟨y, -, hz⟩ := Finset.mem_biUnion.mp hz
  obtain ⟨g, -, hz⟩ := Finset.mem_biUnion.mp hz
  obtain ⟨l, -, hz⟩ := Finset.mem_biUnion.mp hz
  obtain ⟨m, -, hz⟩ := Finset.mem_biUnion.mp hz
  refine isAlgebraic_of_mem_entrySet (fun i j => ?_) hz
  by_cases he : y = cutL .even
  · subst y
    exact mem_algNum.mp (I.halg g l m i j)
  · rw [I.hone y he g l m, Matrix.one_apply]
    split_ifs
    · exact isAlgebraic_one
    · exact isAlgebraic_zero

private theorem cupNumbers_alg : ∀ z ∈ cupNumbers T I R, IsAlgebraic ℚ z := by
  intro z hz
  obtain ⟨x, -, hz⟩ := Finset.mem_biUnion.mp hz
  obtain ⟨l, -, hz⟩ := Finset.mem_biUnion.mp hz
  obtain ⟨m, -, hz⟩ := Finset.mem_biUnion.mp hz
  exact isAlgebraic_of_mem_entrySet (fun i j => mem_algNum.mp (I.hCalg R x l m i j)) hz

include R in
set_option maxHeartbeats 3000000 in
/-- Simultaneously cover all positions and all slots, without changing any of their complex values. -/
theorem cutTensorField_exists (hV : ∀ y l m i j, V y l m i j ∈ algNum) :
    ∃ (extra' : Finset ℂ) (R' : PhysRecordField P (physCover T extra')), CutTensorField T I R' V := by
  classical
  let S := cutNumsQ T I R V ∪ tagNumbers T I ∪ cupNumbers T I R
  obtain ⟨R₀⟩ := nonempty_physRecordField_cover T S I.htag (by
    intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · rcases Finset.mem_union.mp hz with hz | hz
      · exact (Finset.mem_insert.mp hz).elim (fun h => h ▸ (Complex.isIntegral_I ℚ).isAlgebraic)
          (isAlgebraic_of_mem_cutNumsR T I R V hV z)
      · exact tagNumbers_alg T I z hz
    · exact cupNumbers_alg T I R z hz)
  let R' := R₀.withRange
  have hRf : ∀ z ∈ RingHom.fieldRange R'.L.complexEmbedding, R'.L.complexEmbedding (R'.f z) = z :=
    fun z hz => rangeSection_spec R₀.L.complexEmbedding hz
  have hS : ∀ z ∈ S, z ∈ RingHom.fieldRange R'.L.complexEmbedding :=
    fun z hz => PhysRecordField.mem_range R' (Finset.mem_union_right _ hz)
  have hGQR : ∀ z ∈ cutNumsQ T I R V, z ∈ RingHom.fieldRange R'.L.complexEmbedding :=
    fun z hz => hS z (Finset.mem_union_left _ (Finset.mem_union_left _ hz))
  have hGR : ∀ z ∈ cutNumsR T I R V, z ∈ RingHom.fieldRange R'.L.complexEmbedding :=
    fun z hz => hGQR z (Finset.mem_insert_of_mem hz)
  have hG : ∀ z ∈ cutNums T I R V, z ∈ RingHom.fieldRange R'.L.complexEmbedding :=
    fun z hz => hGR z (Finset.mem_union_left _ (Finset.mem_union_left _ hz))
  have hE : CutQEntries I R' V :=
    ⟨hRf, cutNums_V T I R V hG, fun a x w h l m => cutNums_J T I R V hG a x w h l m, cutNums_U T I R V hG,
      cutNums_C T I R V hG R', fun x b c v => cutNums_Q T I R V hG x b c v,
      fun x => hGR _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_univ x)))),
      fun x l m i j => hGR _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _,
        Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ _,
          mem_entrySet _ i j⟩⟩⟩)), hGQR _ (Finset.mem_insert_self _ _)⟩
  refine ⟨S, R', hE, ?_, ?_⟩
  · intro y g l m i j
    apply hS
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨y, Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨g, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ _, mem_entrySet _ i j⟩⟩⟩⟩))
  · intro x l m i j
    apply hS
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ _,
      mem_entrySet _ i j⟩⟩⟩)

end SymPlGH.Paper.Section17
