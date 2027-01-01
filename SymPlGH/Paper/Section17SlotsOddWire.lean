module

public import SymPlGH.Paper.Section17SlotsHalves
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionUnitsX

/-!
# Lemma 17.21 (i) and (iv): the two actions respect adjoints; the slots of the odd wire

Let matrix units of the blocks of the algebra of grade zero act on the coordinates of a letter at every pair of face
labels on the left and on the right, resolving a projection `Pr` (`MatrixUnitActsP`): the coordinate space of the
wire between `l` and `m` is the range of `Pr` (`wireSpace`), as for the odd wire, the range of the projection
`emb emb*` on two colour wires. Then:

* `projUnitsL`, `projUnitsR`: the left units and the right units are actions of matrix units on the coordinate space;
  `projUnits_comm`: **the two actions commute**; `projUnitsL_adjoint`, `projUnitsR_adjoint`: **they respect
  adjoints**, the adjoint of `E a b` being `E b a`;
* `projSlotsEquiv`: **so the coordinate space has a row slot, a multiplicity slot and a column slot**;
* `actsUnitsL_respectsAdjoints`, `actsUnitsR_respectsAdjoints`: for units resolving the identity (the colour wire) the
  two actions on the whole coordinate space respect adjoints.

At the cut: on the colour strand (`cut_colourWire_actions`, regular fibre; `cutF_colourWire_actions`, fibre over the
pairs) the two actions commute and respect adjoints (Lemma 17.21 (i), first sentence); on the odd wire and its reverse
(`cut_oddWire_slots`, `cutF_oddWire_slots`) the two actions commute, respect adjoints, and give the three slots
(Lemma 17.21 (iv)), between any two face labels.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section17

open Module Matrix
open SymPlGH.Decision.Spaces SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon

/-- The inner product moves a matrix to the other side as its adjoint. -/
theorem star_mulVec_dotProduct {ι : Type} [Fintype ι] (M : Matrix ι ι ℂ) (v w : ι → ℂ) :
    star (M *ᵥ v) ⬝ᵥ w = star v ⬝ᵥ (Mᴴ *ᵥ w) := by
  rw [star_mulVec, dotProduct_mulVec]

section Fibre

variable {L : Type} {F : Alphabet L} {Lab : Type} [Fintype Lab] [DecidableEq Lab] {R : RegularFibre F Lab}
  {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}
  {ML MR : ∀ y : L, Blk → Fin B → Fin B → ∀ l m : Lab, Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ}
  {y : L}

/-- The adjoint of a left unit is the reversed left unit. -/
theorem unitL_adjoint (hadj : ∀ l m i p q, (ML y i p q l m)ᴴ = ML y i q p l m) (l m : Lab) (a b : Blk × Fin B)
    (v w : R.Idx (.letter y) l m → ℂ) :
    star (unitL ML y l m a b v) ⬝ᵥ w = star v ⬝ᵥ unitL ML y l m b a w := by
  unfold unitL
  by_cases h : a.1 = b.1
  · rw [ite_eq_left h, ite_eq_left h.symm, Matrix.toLin'_apply, Matrix.toLin'_apply, star_mulVec_dotProduct, hadj, h]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
    simp

/-- The adjoint of a right unit is the reversed right unit. -/
theorem unitR_adjoint (hadj : ∀ l m i p q, (MR y i p q l m)ᴴ = MR y i q p l m) (l m : Lab) (a b : Blk × Fin B)
    (v w : R.Idx (.letter y) l m → ℂ) :
    star (unitR MR y l m a b v) ⬝ᵥ w = star v ⬝ᵥ unitR MR y l m b a w := by
  unfold unitR
  by_cases h : a.1 = b.1
  · rw [ite_eq_left h, ite_eq_left h.symm, Matrix.toLin'_apply, Matrix.toLin'_apply, star_mulVec_dotProduct, hadj, h]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
    simp

/-- **For units resolving the identity, the left action respects adjoints.** -/
theorem actsUnitsL_respectsAdjoints (h : MatrixUnitActs ML MR y) (l m : Lab) :
    (actsUnitsL h l m).RespectsAdjoints :=
  fun a b v w => unitL_adjoint h.adjL l m a b v w

/-- **For units resolving the identity, the right action respects adjoints.** -/
theorem actsUnitsR_respectsAdjoints (h : MatrixUnitActs ML MR y) (l m : Lab) :
    (actsUnitsR h l m).RespectsAdjoints :=
  fun a b v w => unitR_adjoint h.adjR l m a b v w

variable {Pr : ∀ l m : Lab, Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ}

variable (Pr) in
/-- **The coordinate space of a wire read on a projection**: the range of `Pr` between `l` and `m`. -/
def wireSpace (l m : Lab) : Submodule ℂ (R.Idx (.letter y) l m → ℂ) where
  carrier := {v | Pr l m *ᵥ v = v}
  add_mem' {v w} hv hw := by
    simp only [Set.mem_ofPred_eq, mulVec_add] at *
    rw [hv, hw]
  zero_mem' := by simp
  smul_mem' c v hv := by
    simp only [Set.mem_ofPred_eq, mulVec_smul] at *
    rw [hv]

variable (h : MatrixUnitActsP ML MR y Pr) (l m : Lab)
include h

theorem unitL_mem (a b : Blk × Fin B) (v : R.Idx (.letter y) l m → ℂ) :
    unitL ML y l m a b v ∈ wireSpace Pr l m := by
  change Pr l m *ᵥ _ = _
  unfold unitL
  split_ifs
  · rw [Matrix.toLin'_apply, mulVec_mulVec, h.P_mulL]
  · simp

theorem unitR_mem (a b : Blk × Fin B) (v : R.Idx (.letter y) l m → ℂ) :
    unitR MR y l m a b v ∈ wireSpace Pr l m := by
  change Pr l m *ᵥ _ = _
  unfold unitR
  split_ifs
  · rw [Matrix.toLin'_apply, mulVec_mulVec, h.P_mulR]
  · simp

theorem unitLP_mul (a b c d : Blk × Fin B) (v : R.Idx (.letter y) l m → ℂ) :
    unitL ML y l m a b (unitL ML y l m c d v) = if b = c ∧ a.1 = b.1 then unitL ML y l m a d v else 0 := by
  obtain ⟨i, p⟩ := a
  obtain ⟨i₁, q⟩ := b
  obtain ⟨i₂, r⟩ := c
  obtain ⟨i₃, s⟩ := d
  by_cases h1 : i = i₁
  · subst h1
    by_cases h2 : i₂ = i₃
    · subst h2
      simp only [unitL, ite_true, ← Matrix.toLin'_mul_apply, h.mulL, Prod.mk.injEq, and_true]
      by_cases e1 : i = i₂
      · subst e1
        by_cases e2 : q = r
        · simp [e2]
        · simp [e2]
      · simp [e1]
    · simp only [unitL, ite_true, ite_eq_right h2, LinearMap.zero_apply, map_zero]
      by_cases e : i = i₂
      · subst e; simp [h2]
      · simp [e]
  · simp only [unitL, ite_eq_right h1, LinearMap.zero_apply]
    rw [ite_eq_right fun e => h1 e.2]

theorem unitRP_mul (a b c d : Blk × Fin B) (v : R.Idx (.letter y) l m → ℂ) :
    unitR MR y l m a b (unitR MR y l m c d v) = if b = c ∧ a.1 = b.1 then unitR MR y l m a d v else 0 := by
  obtain ⟨i, p⟩ := a
  obtain ⟨i₁, q⟩ := b
  obtain ⟨i₂, r⟩ := c
  obtain ⟨i₃, s⟩ := d
  by_cases h1 : i = i₁
  · subst h1
    by_cases h2 : i₂ = i₃
    · subst h2
      simp only [unitR, ite_true, ← Matrix.toLin'_mul_apply, h.mulR, Prod.mk.injEq, and_true]
      by_cases e1 : i = i₂
      · subst e1
        by_cases e2 : q = r
        · simp [e2]
        · simp [Ne.symm e2, e2]
      · simp [e1]
    · simp only [unitR, ite_true, ite_eq_right h2, LinearMap.zero_apply, map_zero]
      by_cases e : i = i₂
      · subst e; simp [h2]
      · simp [e]
  · simp only [unitR, ite_eq_right h1, LinearMap.zero_apply]
    rw [ite_eq_right fun e => h1 e.2]

theorem unitLP_sum (v : R.Idx (.letter y) l m → ℂ) : ∑ a, unitL ML y l m a a v = Pr l m *ᵥ v := by
  simp only [unitL, ite_true]
  rw [Fintype.sum_prod_type]
  simp only [Matrix.toLin'_apply]
  rw [← h.sumL l m, Matrix.sum_mulVec]
  simp only [Matrix.sum_mulVec]

theorem unitRP_sum (v : R.Idx (.letter y) l m → ℂ) : ∑ a, unitR MR y l m a a v = Pr l m *ᵥ v := by
  simp only [unitR, ite_true]
  rw [Fintype.sum_prod_type]
  simp only [Matrix.toLin'_apply]
  rw [← h.sumR l m, Matrix.sum_mulVec]
  simp only [Matrix.sum_mulVec]

/-- **The left action of the matrix units on the coordinate space of a wire read on a projection.** -/
def projUnitsL : Units (wireSpace Pr l m) (Prod.fst : Blk × Fin B → Blk) where
  E a b := ((unitL ML y l m a b).restrict fun v _ => unitL_mem h l m a b v)
  mul a b c d v := Subtype.ext (by
    change unitL ML y l m a b (unitL ML y l m c d v) = _
    rw [unitLP_mul h l m]
    split_ifs <;> rfl)
  off a b hab := LinearMap.ext fun v => Subtype.ext (by
    change unitL ML y l m a b v = (0 : R.Idx (.letter y) l m → ℂ)
    rw [unitL_off l m hab, LinearMap.zero_apply])
  sum v := Subtype.ext (by
    rw [Submodule.coe_sum]
    change ∑ a, unitL ML y l m a a v = v
    rw [unitLP_sum h l m]
    exact v.2)

/-- **The right action of the matrix units on the coordinate space of a wire read on a projection.** -/
def projUnitsR : Units (wireSpace Pr l m) (Prod.fst : Blk × Fin B → Blk) where
  E a b := ((unitR MR y l m a b).restrict fun v _ => unitR_mem h l m a b v)
  mul a b c d v := Subtype.ext (by
    change unitR MR y l m a b (unitR MR y l m c d v) = _
    rw [unitRP_mul h l m]
    split_ifs <;> rfl)
  off a b hab := LinearMap.ext fun v => Subtype.ext (by
    change unitR MR y l m a b v = (0 : R.Idx (.letter y) l m → ℂ)
    rw [unitR_off l m hab, LinearMap.zero_apply])
  sum v := Subtype.ext (by
    rw [Submodule.coe_sum]
    change ∑ a, unitR MR y l m a a v = v
    rw [unitRP_sum h l m]
    exact v.2)

/-- **The two actions on the coordinate space of a wire read on a projection commute.** -/
theorem projUnits_comm (a b c d : Blk × Fin B) (v : wireSpace Pr l m) :
    (projUnitsL h l m).E a b ((projUnitsR h l m).E c d v) = (projUnitsR h l m).E c d ((projUnitsL h l m).E a b v) :=
  Subtype.ext (by
    change unitL ML y l m a b (unitR MR y l m c d v) = unitR MR y l m c d (unitL ML y l m a b v)
    unfold unitL unitR
    split_ifs
    · rw [← Matrix.toLin'_mul_apply, ← Matrix.toLin'_mul_apply, h.commLR]
    all_goals simp)

/-- **The left action on the coordinate space of a wire read on a projection respects adjoints.** -/
theorem projUnitsL_adjoint (a b : Blk × Fin B) (v w : wireSpace Pr l m) :
    star (((projUnitsL h l m).E a b v : wireSpace Pr l m) : R.Idx (.letter y) l m → ℂ) ⬝ᵥ (w : _) =
      star (v : R.Idx (.letter y) l m → ℂ) ⬝ᵥ (((projUnitsL h l m).E b a w : wireSpace Pr l m) : _) :=
  unitL_adjoint h.adjL l m a b v w

/-- **The right action on the coordinate space of a wire read on a projection respects adjoints.** -/
theorem projUnitsR_adjoint (a b : Blk × Fin B) (v w : wireSpace Pr l m) :
    star (((projUnitsR h l m).E a b v : wireSpace Pr l m) : R.Idx (.letter y) l m → ℂ) ⬝ᵥ (w : _) =
      star (v : R.Idx (.letter y) l m → ℂ) ⬝ᵥ (((projUnitsR h l m).E b a w : wireSpace Pr l m) : _) :=
  unitR_adjoint h.adjR l m a b v w

variable [NeZero B]

/-- **The slots of a wire read on a projection**: its coordinate space between `l` and `m` is row slot ⊗
multiplicity slot ⊗ column slot. -/
def projSlotsEquiv :
    wireSpace Pr l m ≃ₗ[ℂ] ((p : (Blk × Fin B) × (Blk × Fin B)) →
      corner (projUnitsL h l m) (projUnitsR h l m) blkBase blkBase p.1.1 p.2.1) :=
  slotEquiv blkBase_fst blkBase_fst (projUnits_comm h l m)

theorem projSlotsEquiv_left (a b : Blk × Fin B) (v : wireSpace Pr l m) (p : (Blk × Fin B) × (Blk × Fin B)) :
    ((projSlotsEquiv h l m ((projUnitsL h l m).E a b v) p : corner _ _ _ _ _ _) : wireSpace Pr l m) =
      if p.1 = a then (projUnitsL h l m).E (blkBase p.1.1) b ((projUnitsR h l m).E (blkBase p.2.1) p.2 v) else 0 :=
  slotEquiv_left blkBase_fst blkBase_fst (projUnits_comm h l m) a b v p

theorem projSlotsEquiv_right (a b : Blk × Fin B) (v : wireSpace Pr l m) (p : (Blk × Fin B) × (Blk × Fin B)) :
    ((projSlotsEquiv h l m ((projUnitsR h l m).E a b v) p : corner _ _ _ _ _ _) : wireSpace Pr l m) =
      if p.2 = a then (projUnitsL h l m).E (blkBase p.1.1) p.1 ((projUnitsR h l m).E (blkBase p.2.1) b v) else 0 :=
  slotEquiv_right blkBase_fst blkBase_fst (projUnits_comm h l m) a b v p

variable (Pr) in
omit h in
/-- **The two actions on the coordinate space of a wire read on a projection commute and respect adjoints, and the
space is the sum of its slots** (the conclusion of Lemma 17.21 (iv)). -/
def ProjSlots (h : MatrixUnitActsP ML MR y Pr) (l m : Lab) : Prop :=
  (∀ a b c d (v : wireSpace Pr l m),
      (projUnitsL h l m).E a b ((projUnitsR h l m).E c d v) = (projUnitsR h l m).E c d ((projUnitsL h l m).E a b v)) ∧
    (∀ a b (v w : wireSpace Pr l m),
      star (((projUnitsL h l m).E a b v : wireSpace Pr l m) : R.Idx (.letter y) l m → ℂ) ⬝ᵥ (w : _) =
        star (v : R.Idx (.letter y) l m → ℂ) ⬝ᵥ (((projUnitsL h l m).E b a w : wireSpace Pr l m) : _)) ∧
    (∀ a b (v w : wireSpace Pr l m),
      star (((projUnitsR h l m).E a b v : wireSpace Pr l m) : R.Idx (.letter y) l m → ℂ) ⬝ᵥ (w : _) =
        star (v : R.Idx (.letter y) l m → ℂ) ⬝ᵥ (((projUnitsR h l m).E b a w : wireSpace Pr l m) : _)) ∧
    finrank ℂ (wireSpace Pr l m) = ∑ p : (Blk × Fin B) × (Blk × Fin B),
      finrank ℂ (corner (projUnitsL h l m) (projUnitsR h l m) blkBase blkBase p.1.1 p.2.1)

/-- **Lemma 17.21 (iv) for a wire read on a projection**: the two actions on its coordinate space between `l` and `m`
commute and respect adjoints, and the space is the sum of the multiplicity spaces over a row and a column index, the
left action moving the row index only and the right action the column index only (`projSlotsEquiv_left`,
`projSlotsEquiv_right`). -/
theorem proj_slots : ProjSlots Pr h l m :=
  ⟨projUnits_comm h l m, projUnitsL_adjoint h l m, projUnitsR_adjoint h l m,
    finrank_eq_sum_slots blkBase_fst blkBase_fst (projUnits_comm h l m)⟩

end Fibre

/-! ## At the cut -/

section Cut

open CategoryTheory MonoidalCategory Idempotents SymPlGH.ComplexDagger SymPlGH.CompactOpening
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural Word
open SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Symmetric SymPlGH.IdempotentCompletion SymPlGH.Evaluation.Ordinary.TypedRecord
open SymPlGH.Evaluation.Ordinary.Palette (PLetter statePalette StateMatrixUnits)
open PlanarCounting.Statement SymPlGH.GHStatement

universe u v

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  (pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀)
  {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  {R : GeneratedReading (DaggerKaroubi.monoidalDagger d)
    (statePalette (physPaletteData Lf hdiag scale frt hr₀ hrh₀ hW₀) (physWords Lf hdiag scale frt hr₀ hrh₀ hW₀))}
  [∀ X Y : DaggerKaroubi d.toComplexDagger, FiniteDimensional ℂ (X ⟶ Y)]
  {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}

section Regular

variable {Lab : Type} [Fintype Lab] [DecidableEq Lab] (Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) Lab)
  {f : Blk → Fin B → Fin B → (𝟙_ (DaggerKaroubi d.toComplexDagger) ⟶
      R.w (Word.letter (some CompiledLetter.even : PLetter Lf.period)))}
  (hf : StateMatrixUnits _ _ R f)

include hf

/-- **Lemma 17.21 (i), the two actions on the colour wire at the cut**: the products with the matrix units of the
algebra of grade zero on the left and on the right act on the coordinate space of the colour strand between two face
labels by matrix units; the two actions commute and respect adjoints. -/
theorem cut_colourWire_actions (l m : Lab) :
    (∀ a b c d v, (actsUnitsL (cutMatrixUnits_A (pd := pd) Pl hf) l m).E a b
        ((actsUnitsR (cutMatrixUnits_A (pd := pd) Pl hf) l m).E c d v) =
      (actsUnitsR (cutMatrixUnits_A (pd := pd) Pl hf) l m).E c d
        ((actsUnitsL (cutMatrixUnits_A (pd := pd) Pl hf) l m).E a b v)) ∧
    (actsUnitsL (cutMatrixUnits_A (pd := pd) Pl hf) l m).RespectsAdjoints ∧
    (actsUnitsR (cutMatrixUnits_A (pd := pd) Pl hf) l m).RespectsAdjoints :=
  ⟨actsUnits_comm _ l m, actsUnitsL_respectsAdjoints _ l m, actsUnitsR_respectsAdjoints _ l m⟩

variable [NeZero B]

/-- **Lemma 17.21 (iv) at the cut**: on the coordinate space of the odd wire (`o = false`) or its reverse
(`o = true`) between any two face labels, the range of its read projection, the left and the right units of the
algebra of grade zero commute, respect adjoints, and give a row slot, a multiplicity slot and a column slot. -/
theorem cut_oddWire_slots
    (hRP : ∀ x, pd.RP x = SymPlGH.Evaluation.Ordinary.Palette.cutReadProj pd.Z ((compiledLetterIdx Lf.period).symm x))
    (o : Bool) (l m : Lab) :
    ProjSlots _ (cutMatrixUnits_X (pd := pd) Pl hf hRP o) l m :=
  proj_slots _ l m

end Regular

section Pairs

variable (R)
variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {Pl : PointedLabels (DaggerKaroubi.monoidalDagger d) (J₀ × Bool)}
  {fo : DaggerKaroubi d.toComplexDagger} {ε : fo ⊗ fo ≅ 𝟙_ (DaggerKaroubi d.toComplexDagger)}
  (Mv : FermionMove Pl fo ε)
  {x : Blk → Fin B → Fin B → ∀ a : J₀, (cutFibreF pd R Mv).Idx (.letter qStrandL) a a → ℂ}
  (hx : RegularFibre.VecUnits ((cutFibreF pd R Mv).mulFam (mulF pd)) ((cutFibreF pd R Mv).cupVec (mulF pd) (unitF pd))
    ((cutFibreF pd R Mv).unitVec (unitF pd)) x)

include hx

/-- **Lemma 17.21 (i), the two actions on the colour wire at the fermionic cut**, in the fibre over the pairs: the
left multiplications by matrix units `x_{ipq}(a)` of the algebra of grade zero at the face label `a` and the right
multiplications by those at `b` act on the coordinate space of the colour strand between `a` and `b` by matrix units;
the two actions commute and respect adjoints. -/
theorem cutF_colourWire_actions (a b : J₀) :
    (∀ s t s' t' v, (actsUnitsL (cutF_matrixUnitActsA pd R Mv hx) a b).E s t
        ((actsUnitsR (cutF_matrixUnitActsA pd R Mv hx) a b).E s' t' v) =
      (actsUnitsR (cutF_matrixUnitActsA pd R Mv hx) a b).E s' t'
        ((actsUnitsL (cutF_matrixUnitActsA pd R Mv hx) a b).E s t v)) ∧
    (actsUnitsL (cutF_matrixUnitActsA pd R Mv hx) a b).RespectsAdjoints ∧
    (actsUnitsR (cutF_matrixUnitActsA pd R Mv hx) a b).RespectsAdjoints :=
  ⟨actsUnits_comm _ a b, actsUnitsL_respectsAdjoints _ a b, actsUnitsR_respectsAdjoints _ a b⟩

variable [NeZero B]

/-- **Lemma 17.21 (iv) at the fermionic cut**, in the fibre over the pairs: on the coordinate space of the odd wire
or its reverse between any two face labels `a`, `b`, the range of its read projection, the left units of the algebra
of grade zero at `a` and the right units at `b` commute, respect adjoints, and give a row slot, a multiplicity slot
and a column slot. -/
theorem cutF_oddWire_slots
    (hRP : ∀ x, pd.RP x = SymPlGH.Evaluation.Ordinary.Palette.cutReadProj pd.Z ((compiledLetterIdx Lf.period).symm x))
    (o : Bool) (a b : J₀) :
    ProjSlots _ (cutF_matrixUnitActsX pd R Mv hx hRP o) a b :=
  proj_slots _ a b

end Pairs

end Cut

end SymPlGH.Paper.Section17
