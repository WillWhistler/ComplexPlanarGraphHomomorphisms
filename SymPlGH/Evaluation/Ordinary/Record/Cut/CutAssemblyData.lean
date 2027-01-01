module

public import SymPlGH.Evaluation.Ordinary.Record.PhysRecordTables
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelledAtoms

/-!
# Data of the records assembly at the cut

See Lemma 17.27.

The transitions of the frames of the typed `X` and its dual (`cutTrXL`): on `X` a group element stepping the left label
to the right one when one exists, on the dual the inverse of the transition of `X` between the reversed labels; they
step the labels (`cutTrXL_smul`) and reverse between the two letters (`cutTrXL_dual`). The index values of the strands
are finitely many, so they embed into one `Fin n` (`embFin`). On the physical record tables a letter that is not a line
is `A` or a typed `X` or its dual (`physSort_cases`). A record field keeps its field, embedding and conjugation with
a section on the whole range of its embedding (`PhysRecordField.withRange`); the range is closed under conjugation.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Geometry LabelProp Strand CodeLegs
open PlanarCounting.Statement SymPlGH.GHStatement

section RangeSection

variable {K : Type} [Field K] (κ : K →+* ℂ)

open Classical in
/-- **A section of a complex embedding on its range**: a preimage of a number of the range, zero elsewhere. -/
def rangeSection (z : ℂ) : K := if h : ∃ x, κ x = z then Classical.choose h else 0

/-- The chosen preimage of an element of the field range maps to it. -/
theorem rangeSection_spec {z : ℂ} (h : z ∈ κ.fieldRange) : κ (rangeSection κ z) = z := by
  have h' : ∃ x, κ x = z := RingHom.mem_fieldRange.mp h
  unfold rangeSection
  rw [dite_eq_left h']
  exact Classical.choose_spec h'

end RangeSection

section RecordField

variable {q : ℕ} {P : Presentation q}

/-- **The record field with its section taken on the range of its embedding**: the same field, embedding and
conjugation, a section on every number of the range. -/
def PhysRecordField.withRange {S : Finset ℂ} (R : PhysRecordField P S) : PhysRecordField P S where
  L := R.L
  ι := R.ι
  hι := R.hι
  f := rangeSection R.L.complexEmbedding
  hf z hz := rangeSection_spec R.L.complexEmbedding (RingHom.mem_fieldRange.mpr ⟨R.f z, R.hf z hz⟩)
  σ := R.σ
  hσ := R.hσ

/-- The range of the embedding of a record field is closed under conjugation. -/
theorem PhysRecordField.star_mem_range {S : Finset ℂ} (R : PhysRecordField P S) {z : ℂ}
    (h : z ∈ R.L.complexEmbedding.fieldRange) : star z ∈ R.L.complexEmbedding.fieldRange := by
  obtain ⟨x, rfl⟩ := RingHom.mem_fieldRange.mp h
  exact RingHom.mem_fieldRange.mpr ⟨R.σ x, R.hσ x⟩

/-- The numbers covered by a record field lie in the range of its embedding. -/
theorem PhysRecordField.mem_range {S : Finset ℂ} (R : PhysRecordField P S) {z : ℂ} (hz : z ∈ S) :
    z ∈ R.L.complexEmbedding.fieldRange :=
  RingHom.mem_fieldRange.mpr ⟨R.f z, R.hf z hz⟩

end RecordField

namespace Ribbon

section Trans

variable {Gl : Type} [CommGroup Gl] {J₀ : Type} [MulAction Gl J₀]

open Classical in
/-- A group element stepping a label to another, when one exists. -/
def cutTrX (l l' : J₀) : Gl := if h : ∃ g : Gl, g • l = l' then Classical.choose h else 1

/-- The chosen transport from `l` to `l'` moves `l` to `l'`. -/
theorem cutTrX_smul {l l' : J₀} (h : ∃ g : Gl, g • l = l') : (cutTrX l l' : Gl) • l = l' := by
  unfold cutTrX
  rw [dite_eq_left h]
  exact Classical.choose_spec h

/-- **The transitions of the frames of the typed `X` and its dual**: on `X` a group element stepping the left label to
the right one, on the dual the inverse of the transition of `X` between the reversed labels. -/
def cutTrXL (b : Bool) (l l' : J₀) : Gl := if b then (cutTrX l' l)⁻¹ else cutTrX l l'

/-- **The transitions of the dual reverse those of `X`.** -/
theorem cutTrXL_dual (b : Bool) (m l : J₀) : (cutTrXL (!b) l m : Gl) = (cutTrXL b m l)⁻¹ := by
  cases b
  · rfl
  · simp [cutTrXL]

/-- **The transitions step the labels** when a group element does. -/
theorem cutTrXL_smul (b : Bool) {l l' : J₀} (h : ∃ g : Gl, g • l = l') : (cutTrXL b l l' : Gl) • l = l' := by
  cases b
  · exact cutTrX_smul h
  · obtain ⟨g, hg⟩ := h
    have h' : ∃ g : Gl, g • l' = l := ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩
    show (cutTrX l' l)⁻¹ • l = l'
    rw [inv_smul_eq_iff, cutTrX_smul h']

/-- **The transitions at the steps of the tags step the labels as the tags do** (the hypothesis `htrXL`). -/
theorem cutTrXv_smul {d : ℕ} (tagTr : Fin d → Gl) (o : Bool) (l : J₀) (v : Fin d) :
    trXv tagTr cutTrXL o l v • l = tagTr v • l :=
  cutTrXL_smul o ⟨tagTr v, rfl⟩

end Trans

section Emb

/-- **A finite type embeds into the numbers below any bound of its cardinality.** -/
def embFin (α : Type) [Fintype α] {n : ℕ} (h : Fintype.card α ≤ n) : α ↪ Fin n :=
  (Fintype.equivFin α).toEmbedding.trans ⟨Fin.castLE h, Fin.castLE_injective h⟩

end Emb


section Phys

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0}
  (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))

/-- **A letter of the physical record tables that is not a line is `A`, or a typed `X` or its dual.** -/
theorem physSort_cases (x : Fin (physTables T R).letters) (hx : IsSortT (physRoles T R) x) :
    x = (physRoles T R).letter .even ∨ ∃ o, x = (physRoles T R).letter (.odd o) := by
  have e : x = (physRoles T R).letter ((compiledLetterIdx Lf.period).symm x) :=
    ((compiledLetterIdx Lf.period).apply_symm_apply x).symm
  generalize (compiledLetterIdx Lf.period).symm x = y at e
  subst e
  cases y with
  | even => exact Or.inl rfl
  | odd o => exact Or.inr ⟨o, rfl⟩
  | line r d => exact absurd rfl (hx (r, d))


end Phys

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
