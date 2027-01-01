module

public import SymPlGH.Paper.Section14MovingNamesExpansion
public import SymPlGH.Even.Direct.LabelledRouteData
public import SymPlGH.Even.Direct.RouteWalk.RouteWalkDomain

/-!
# The table of the expansion on the positions at the lifts, its family and the labels of `Inv`
# (Lemmas 14.35, 14.54 (ML1), 14.55)

The record of the expansion `D⁺` (`plusRecord`, the lifted record over the typed datum `plusTD`) is read on the
positions of the variables of its text at the lifts: a block of slot legs for a leaf, one leg for a start, of the
kind of the variable at the lifts (`plusLiftedTable`, the table `F`). This is the table on which `Inv` (`plusInv`) is
defined.

* `plusLiftedTable_mem`: **Lemma 14.35, membership**: the table `F` of every closed text of the expansion is zero or a nonzero
  multiple of a member of the family of the labelled frame of the expansion, `twPlanarFamily` at `plusTD` with the
  twists `plusTwist`;
* `plusLiftedTable_support_inv`: the table vanishes outside `Inv`;
* `plusLab`, `plusLab_names`, `plusLab_permitted`, `plusLab_eq_some_iff`: **the map `z ↦ lab z`** on `Inv`: every
  tuple of `Inv` is the tuple of blocks of a unique family of labels of the variables of the text, the label of every
  leaf being the code of a permitted list of the leaf;
* `plusLiftedTable_of_lab`: the table at a tuple of `Inv` is the marginal of the record at its labels.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.MovingNames
open SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation
open scoped BigOperators

attribute [local instance] SymPlGH.Evaluation.Odd.Record.Expr.labelsFintype

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {R : RouteTyping} {ex : List PlusKey}

set_option quotPrecheck false
set_option hygiene false

/-- The section of the field of the letters. -/
local notation "𝐟" => rangeSection (routeLetters X).K
/-- The conjugation of the field of the letters. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X R ex (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a
/-- The readers of the untyped letters. -/
local notation "𝐫𝐝" => fun a => (plusRD X R ex).readerCount a
/-- The code legs of the typed datum of the expansion on its slots. -/
local notation "𝐂𝐋" => RecordCodeLegs.ofSlots (plusTDatum X R ex) (le_refl _) (plusTD_laws X R ex)

attribute [local instance] Classical.propDecidable

section Table

variable (ws : WordProgram) {c : CExpr (plusRD X R ex).signature} {E : Expr (plusRD X R ex).signature [] []}
  {ps : List ℕ} (hE : CExpr.expandVars (plusX X R ex) ws c = some (⟨[], [], E⟩, ps))

/-- **The table `F` of a closed text of the expansion** (Lemma 14.35, Section 14.10 'Lifts and names'): the marginal of
the lifted record of the expansion on the labels of the variables of the text, read on the positions of the variables
at the lifts (a block of slot legs at a leaf, one leg at a start), zero where a block is the block of no label. -/
abbrev plusLiftedTable : (Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) E (CExpr.selectOf (plusX X R ex) ws hE) j) →
    Fin (plusTDatum X R ex).slotWidth) → (routeLetters X).K.K :=
  blockRecord ((𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) E (CExpr.selectOf (plusX X R ex) ws hE))
    (fun j => (𝐂𝐋).kindBlocks (textLabelCode (plusTDatum X R ex))
      ((𝐓𝐋𝐔).liftKindAt 1 E (CExpr.selectOf (plusX X R ex) ws hE j)).kindIndex)
    (marginal (CExpr.selectOf (plusX X R ex) ws hE)
      (Expr.tupleRecord (textLabelCode (plusTDatum X R ex)) (plusRecord X R ex E)))

/-- **Lemma 14.35 (Family), membership**: the table `F` of every closed text of the expansion is zero or a nonzero
multiple of a member of the family of the labelled frame of the expansion. -/
theorem plusLiftedTable_mem :
    plusLiftedTable ws hE = 0 ∨
      plusLiftedTable ws hE ∈ (twPlanarFamily (𝐂𝐋) (plusTwist X R ex) (plusAct X R ex)).scaled.functions
        (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) E (CExpr.selectOf (plusX X R ex) ws hE) j) :=
  blockRecord_liftedTextRecord_mem (plusTD X R ex) (routePerm X) (plusCore X R ex) (plusTD_laws X R ex) (𝐂𝐋)
    (plusTwist_lawsAct X R ex) (tablePerm_dual D DL DR C X.fixed X.finite) (plusCore_rangeSection X R ex)
    (plusTD_rangeSection X R ex) (RingHom.id _) (fun _ => rfl) (plusTypedCouponsOf X R ex) (𝐫𝐝) (𝐡𝐫)
    (textLabelCode (plusTDatum X R ex)) (readerCount_le_textLabelCount (plusTDatum X R ex)) E
    (CExpr.selectOf (plusX X R ex) ws hE)

/-- **The table vanishes outside `Inv`** (Section 14.10, 'Permitted lists'). -/
theorem plusLiftedTable_support_inv (words : List GroupWordNode)
    (z : Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) E (CExpr.selectOf (plusX X R ex) ws hE) j) →
      Fin (plusTDatum X R ex).slotWidth) (hz : plusLiftedTable ws hE z ≠ 0) :
    plusInv (le_refl _) (plusX X R ex) ws hE words z :=
  plusRecord_support_subset (le_refl _) (plusX X R ex) ws hE words z hz

/-! ## The labels of the tuples of `Inv` -/

/-- **The labels named by a tuple of positions at the lifts**: the codes of the variables of the text whose blocks are
the blocks of the tuple. -/
def PlusNames (z : Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) E (CExpr.selectOf (plusX X R ex) ws hE) j) →
    Fin (plusTDatum X R ex).slotWidth) (cz : Fin ps.length → Fin (textLabelCount (plusTDatum X R ex))) : Prop :=
  Decodes ((𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) E (CExpr.selectOf (plusX X R ex) ws hE))
    (fun j => (𝐂𝐋).kindBlocks (textLabelCode (plusTDatum X R ex))
      ((𝐓𝐋𝐔).liftKindAt 1 E (CExpr.selectOf (plusX X R ex) ws hE j)).kindIndex) cz z

/-- **The map `z ↦ lab z`** (Lemma 14.55): the family of labels of the variables of the text named by a tuple of
positions, `none` where a block names no label. -/
def plusLab (z : Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) E (CExpr.selectOf (plusX X R ex) ws hE) j) →
    Fin (plusTDatum X R ex).slotWidth) : Option (Fin ps.length → Fin (textLabelCount (plusTDatum X R ex))) :=
  if h : ∃ cz, PlusNames ws hE z cz then some (Classical.choose h) else none

/-- A tuple names at most one family of labels. -/
theorem plusNames_unique
    {z : Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) E (CExpr.selectOf (plusX X R ex) ws hE) j) →
      Fin (plusTDatum X R ex).slotWidth} {cz cz' : Fin ps.length → Fin (textLabelCount (plusTDatum X R ex))}
    (h : PlusNames ws hE z cz) (h' : PlusNames ws hE z cz') : cz = cz' :=
  Decodes.unique (fun _ => (𝐂𝐋).atomBlock_injective (textLabelCode (plusTDatum X R ex)) _) h h'

/-- **The specification of `lab`**: `lab z` is the family of labels named by `z`. -/
theorem plusLab_eq_some_iff
    (z : Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) E (CExpr.selectOf (plusX X R ex) ws hE) j) →
      Fin (plusTDatum X R ex).slotWidth) (cz : Fin ps.length → Fin (textLabelCount (plusTDatum X R ex))) :
    plusLab ws hE z = some cz ↔ PlusNames ws hE z cz := by
  unfold plusLab
  split_ifs with h
  · refine ⟨fun e => ?_, fun hc => ?_⟩
    · rw [← Option.some.inj e]
      exact Classical.choose_spec h
    · rw [plusNames_unique ws hE (Classical.choose_spec h) hc]
  · exact ⟨fun e => absurd e (by simp), fun hc => absurd ⟨cz, hc⟩ h⟩

/-- **Every tuple of `Inv` names labels**, the label of every leaf being the code of a permitted list of the leaf
(Section 14.10, 'Permitted lists'). -/
theorem plusInv_names (words : List GroupWordNode)
    {z : Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) E (CExpr.selectOf (plusX X R ex) ws hE) j) →
      Fin (plusTDatum X R ex).slotWidth} (hz : plusInv (le_refl _) (plusX X R ex) ws hE words z) :
    ∃ cz, PlusNames ws hE z cz ∧
      ∀ f, ∃ g ∈ occPermitted (𝐓𝐋𝐔) (plusX X R ex) ws (EvenProg.outPC (𝐓𝐋𝐔) (plusX X R ex) ws) hE (plusML X R ex)
          (routeMat (plusCore X R ex) 𝐟 𝐜) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) f,
        cz ((𝐓𝐋𝐔).occIdx E (CExpr.selectOf (plusX X R ex) ws hE) f) = textLabelCode (plusTDatum X R ex) g := by
  unfold plusInv at hz
  exact (𝐓𝐋𝐔).textDomain_decodes (plusTD_laws X R ex) (le_refl _) E _ _ _ _ _ _ _ _ _ words
    (textLabelCode (plusTDatum X R ex)) (readerCount_le_textLabelCount (plusTDatum X R ex)) z hz

/-- **`lab z` is defined on `Inv`.** -/
theorem plusLab_isSome (words : List GroupWordNode)
    {z : Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) E (CExpr.selectOf (plusX X R ex) ws hE) j) →
      Fin (plusTDatum X R ex).slotWidth} (hz : plusInv (le_refl _) (plusX X R ex) ws hE words z) :
    ∃ cz, plusLab ws hE z = some cz := by
  obtain ⟨cz, hcz, -⟩ := plusInv_names ws hE words hz
  exact ⟨cz, (plusLab_eq_some_iff ws hE z cz).mpr hcz⟩

/-- **The label of a leaf of a tuple of `Inv` is the code of a permitted list of the leaf.** -/
theorem plusLab_permitted (words : List GroupWordNode)
    {z : Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) E (CExpr.selectOf (plusX X R ex) ws hE) j) →
      Fin (plusTDatum X R ex).slotWidth} (hz : plusInv (le_refl _) (plusX X R ex) ws hE words z)
    {cz : Fin ps.length → Fin (textLabelCount (plusTDatum X R ex))} (hl : plusLab ws hE z = some cz)
    (f : Fin (Fintype.card ((𝐓𝐋𝐔).OccVar E (CExpr.selectOf (plusX X R ex) ws hE)))) :
    ∃ g ∈ occPermitted (𝐓𝐋𝐔) (plusX X R ex) ws (EvenProg.outPC (𝐓𝐋𝐔) (plusX X R ex) ws) hE (plusML X R ex)
        (routeMat (plusCore X R ex) 𝐟 𝐜) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) f,
      cz ((𝐓𝐋𝐔).occIdx E (CExpr.selectOf (plusX X R ex) ws hE) f) = textLabelCode (plusTDatum X R ex) g := by
  obtain ⟨cz', hcz', hperm⟩ := plusInv_names ws hE words hz
  rw [plusNames_unique ws hE ((plusLab_eq_some_iff ws hE z cz).mp hl) hcz']
  exact hperm f

/-- **The table at a tuple naming labels is the marginal of the record at these labels.** -/
theorem plusLiftedTable_of_lab
    {z : Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) E (CExpr.selectOf (plusX X R ex) ws hE) j) →
      Fin (plusTDatum X R ex).slotWidth} {cz : Fin ps.length → Fin (textLabelCount (plusTDatum X R ex))}
    (hl : plusLab ws hE z = some cz) :
    plusLiftedTable ws hE z = marginal (CExpr.selectOf (plusX X R ex) ws hE)
      (Expr.tupleRecord (textLabelCode (plusTDatum X R ex)) (plusRecord X R ex E)) cz := by
  have hn := (plusLab_eq_some_iff ws hE z cz).mp hl
  have hx : ∃ cz', PlusNames ws hE z cz' := ⟨cz, hn⟩
  unfold plusLiftedTable blockRecord
  split_ifs with h'
  · congr 1
    exact plusNames_unique ws hE (Classical.choose_spec h') hn
  · exact absurd hx h'

/-- **The table vanishes at a tuple naming no labels.** -/
theorem plusLiftedTable_of_lab_none
    {z : Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) E (CExpr.selectOf (plusX X R ex) ws hE) j) →
      Fin (plusTDatum X R ex).slotWidth} (hl : plusLab ws hE z = none) : plusLiftedTable ws hE z = 0 := by
  have hx : ¬ ∃ cz', PlusNames ws hE z cz' := by
    rintro ⟨cz', hc⟩
    rw [(plusLab_eq_some_iff ws hE z cz').mpr hc] at hl
    exact absurd hl (by simp)
  unfold plusLiftedTable blockRecord
  simp only [show ¬ (∃ z', Decodes _ _ z' z) from hx, ↓reduceDIte]

end Table

end SymPlGH.Paper.Section14Record
