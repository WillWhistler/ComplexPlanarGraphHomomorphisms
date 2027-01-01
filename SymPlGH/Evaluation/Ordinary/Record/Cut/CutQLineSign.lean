module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQActXUnits
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQLineBits
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutPaletteB
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutImplAlgGauge
public import SymPlGH.Evaluation.Ordinary.Record.Strands.MatrixUnitGaugeQExists
public import SymPlGH.Evaluation.Ordinary.Record.Strands.MatrixUnitSchurQ
public import SymPlGH.Evaluation.Ordinary.FibreLineAlpha
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The signs of the twists of the odd generator on the blocks

See Section 17.

An exchange past a line carrying the generator at the target label to `s ⋆ u` at the source label forces `s` to be the
sign of the line (`RegularFibre.eq_lineSign_of_passes`), which is central, an involution, even and its own star.

Let `s` be a central even involution of the strand of the unit grade. In a coherent matrix-unit gauge of type Q the
left multiplication by `s` commutes with the units, the tags, the parity and the toggle of the bit, so it is diagonal
with an entry depending only on the tag (`gauge_leftMulMat_central`). The unit of the strand is of the unit grade and
its parts under the left and the right unit of a block agree, so on the coordinates where the part of the unit under
the left unit of a block lives the tag is the single tag of the unit grade with both blocks equal to the block. Hence
the part of `s` under the left unit of a block is a sign times the part of the unit (`blkUnitL_mulVec_central`), the
sign of the bit of `s` at the block (`CutRecordCore.blockBit`); the unit is of the unit grade since the root sees only
the unit grade (`cutUnit_grade`).

The copy carries the left units to the left multiplications by the parts of the unit, so the left multiplication by
`s` on `A` is the sum of the left block units with these signs (`cutOddL_central_eq`), diagonal in the gauge
(`gauge_cutOddL_central`). On an odd letter the split does the same for the right multiplication with the right block
units (`cutOddRX_central_eq`, the unit acting as the read projection), and a left multiplication carried by the cup to
the transposed right one on the other odd letter is the sum of the left block units (`leftX_of_slide`); in the gauge
both are diagonal on the live coordinates (`gauge_sum_blkUnitR_X`, `gauge_sum_blkUnitL_X`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix
open scoped Kronecker

namespace RegularFibre

variable {L : Type} {F : Alphabet L} {Lab : Type} [Fintype Lab] [DecidableEq Lab] (R : RegularFibre F Lab)
  {ℓ N : Word L} (σ : F.homSpan (.tensor ℓ N) (.tensor N ℓ)) {a m : Lab} (j : R.Idx ℓ a m)
  (hj : ∀ j' : R.Idx ℓ a m, j' = j) (hR : ∀ c, c ≠ a → IsEmpty (R.Idx ℓ c m))
  (μ : F.homSpan (.tensor N N) N) (η : F.homSpan .empty N)
  (hμ : μ.1 * (μ.1 ⊗ₖ (1 : Mat F.dim N N)) =
    μ.1 * ((1 : Mat F.dim N N) ⊗ₖ μ.1) * ofEquiv (Equiv.prodAssoc (Index F.dim N) (Index F.dim N) (Index F.dim N)))
  (hηR : μ.1 * ((1 : Mat F.dim N N) ⊗ₖ η.1) = ofEquiv (Equiv.prodUnique (Index F.dim N) Unit))

include hj hR hμ hηR in
/-- **An exchange carrying the generator to `s ⋆ u` forces `s` to be the sign of the line**: `u ⋆ u = e` at the source
label. -/
theorem eq_lineSign_of_passes {um : R.Idx N m m → ℂ} {ua : R.Idx N a a → ℂ}
    (hsa : R.leftMul μ ua a ua = R.unitVec η a) (s : R.Idx N a a → ℂ)
    (hp : R.map σ a m *ᵥ (R.J ℓ N a m *ᵥ relTensorVec (I₁ := fun k => R.Idx ℓ a k) (I₂ := fun k => R.Idx N k m) m
        (Pi.single j 1) um) =
      R.J N ℓ a m *ᵥ relTensorVec (I₁ := fun k => R.Idx N a k) (I₂ := fun k => R.Idx ℓ k m) a
        (R.leftMul μ s a ua) (Pi.single j 1)) :
    s = R.lineSign σ j μ (um := um) (ua := ua) := by
  have h1 : R.leftMul μ s a ua = R.lineAlphaF σ j um :=
    R.J_line_injective j hj hR (hp.symm.trans (R.map_swap_eq σ j hj hR um))
  calc s = R.leftMul μ s a (R.unitVec η a) := (R.leftMul_unitVec_right μ η hηR s).symm
    _ = R.leftMul μ s a (R.leftMul μ ua a ua) := by rw [hsa]
    _ = R.leftMul μ (R.leftMul μ s a ua) a ua := R.leftMul_assoc μ hμ s ua a ua
    _ = R.lineSign σ j μ (um := um) (ua := ua) := by rw [h1]; rfl

end RegularFibre

namespace TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural
open SymPlGH.Evaluation.Odd.Record LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity)
open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Algebra.Super (gradingOp sgn)
open scoped Matrix Kronecker

namespace Ribbon

section Conj

variable {α : Type} [Fintype α] [DecidableEq α]

/-- For an isometry `V`, `V (X v) = (V X Vᴴ) (V v)`. -/
theorem conj_mulVec (V X : Matrix α α ℂ) (hV : Vᴴ * V = 1) (v : α → ℂ) :
    V *ᵥ (X *ᵥ v) = (V * X * Vᴴ) *ᵥ (V *ᵥ v) := by
  rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc (V * X), hV, Matrix.mul_one]

/-- An isometry is injective on vectors. -/
theorem mulVec_injective_of_unitary (V : Matrix α α ℂ) (hV : Vᴴ * V = 1) {v w : α → ℂ} (h : V *ᵥ v = V *ᵥ w) :
    v = w := by
  have h2 := congrArg (fun x => Vᴴ *ᵥ x) h
  simpa only [mulVec_mulVec, hV, one_mulVec] using h2

end Conj

section Diag

variable {ι G' Blk : Type} [Fintype ι] [DecidableEq ι] [DecidableEq G'] [DecidableEq Blk] {B K : ℕ}
  {fam : ι → G'} {mult : ι → Fin K} {row col : ι → Fin B} {blkOf : G' → Blk × Blk}
  (hinj : ∀ c c', fam c = fam c' → mult c = mult c' → row c = row c' → col c = col c' → c = c')

include hinj in
/-- The left units of a block summed over the diagonal are the coordinate projection of the left block. -/
theorem sum_unitL_eq (i : Blk) :
    ∑ p, unitL fam mult row col blkOf i p p = diagonal fun c => if (blkOf (fam c)).1 = i then 1 else 0 := by
  ext c' c
  rw [Matrix.sum_apply, Finset.sum_eq_single (row c)]
  · by_cases h : c' = c
    · subst h
      simp [unitL]
    · rw [diagonal_apply_ne _ h]
      simp only [unitL, of_apply]
      refine ite_eq_right_iff.mpr fun hh => absurd (hinj _ _ hh.2.2.1 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2) h
  · intro p _ hp
    simp only [unitL, of_apply]
    exact ite_eq_right_iff.mpr fun hh => absurd hh.2.1.symm hp
  · simp

include hinj in
/-- The right units of a block summed over the diagonal are the coordinate projection of the right block. -/
theorem sum_unitR_eq (i : Blk) :
    ∑ p, unitR fam mult row col blkOf i p p = diagonal fun c => if (blkOf (fam c)).2 = i then 1 else 0 := by
  ext c' c
  rw [Matrix.sum_apply, Finset.sum_eq_single (col c)]
  · by_cases h : c' = c
    · subst h
      simp [unitR]
    · rw [diagonal_apply_ne _ h]
      simp only [unitR, of_apply]
      refine ite_eq_right_iff.mpr fun hh => absurd (hinj _ _ hh.2.2.1 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2) h
  · intro p _ hp
    simp only [unitR, of_apply]
    exact ite_eq_right_iff.mpr fun hh => absurd hh.2.1.symm hp
  · simp

/-- The tag projections summed over the tags of a grade are the coordinate projection of the grade. -/
theorem sum_famProj_grade {Gl : Type} [DecidableEq Gl] [Fintype G'] (gr : G' → Gl) (h : Gl) :
    ∑ g ∈ Finset.univ.filter (fun g => gr g = h), (diagonal fun c => if fam c = g then (1 : ℂ) else 0) =
      diagonal fun c => if gr (fam c) = h then 1 else 0 := by
  ext c' c
  rw [Matrix.sum_apply]
  by_cases hc : c' = c
  · subst hc
    simp only [diagonal_apply_eq]
    rw [Finset.sum_ite_eq]
    simp [Finset.mem_filter]
  · simp [diagonal_apply_ne _ hc]

end Diag

section DiagX

variable {ι Blk : Type} [Fintype ι] [DecidableEq ι] [DecidableEq Blk] {B K : ℕ}
  (live : ι → Bool) (blk : ι → Blk × Blk) (row col : ι → Fin B) (mult : ι → Fin K)
  (hinj : ∀ c c', blk c = blk c' → row c = row c' → col c = col c' → mult c = mult c' → c = c')

end DiagX


attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq
attribute [local instance] CutRecordCore.fJ CutRecordCore.dJ CutRecordCore.fGy CutRecordCore.dGy
attribute [local instance] CutRecordCore.gG CutRecordCore.fG CutRecordCore.dG CutRecordCore.aG
attribute [local instance] CutRecordCore.fBlk CutRecordCore.dBlk CutRecordCore.nD

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0}
  [NeZero Lf.period] {T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀} (I : CutRecordCore T)
  {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))
  (hc : RoleParity (physRoleOf T R ((physRoles T R).coupon .copy)))
  (hr : RoleParity (physRoleOf T R ((physRoles T R).coupon .root)))
  (hw₁ : cutSigIn T R .copy = [(physRoles T R).letter .even])
  (hw₂ : cutSigOut T R .copy = [(physRoles T R).letter .even, (physRoles T R).letter .even])
  (hv₀ : cutSigIn T R .root = []) (hv₁ : cutSigOut T R .root = [(physRoles T R).letter .even])
  (u s : ∀ a : I.J₀, I.Rg.Idx (.letter (cutL .even)) a a → ℂ)

open scoped Notation.μC_ηC

variable (V : ∀ l m : I.J₀, Matrix (I.Rg.Idx (.letter (cutL .even)) l m) (I.Rg.Idx (.letter (cutL .even)) l m) ℂ)
  (famA : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL .even)) l m → I.Gy (cutL .even))
  (multA : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL .even)) l m → Fin 2)
  (rowA colA : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL .even)) l m → Fin I.B)
  (hV : ∀ l m, (V l m)ᴴ * V l m = 1)
  (hdiagA : ∀ g l m, V l m * I.Tf (cutL .even) g l m * (V l m)ᴴ = diagonal fun c => if famA l m c = g then 1 else 0)
  (hinjA : ∀ l m c c', famA l m c = famA l m c' → multA l m c = multA l m c' → rowA l m c = rowA l m c' →
    colA l m c = colA l m c' → c = c')
  (hrowsA : ∀ l m c r, ∃ c', famA l m c' = famA l m c ∧ multA l m c' = multA l m c ∧ rowA l m c' = r ∧
    colA l m c' = colA l m c)
  (hcolsA : ∀ l m c q, ∃ c', famA l m c' = famA l m c ∧ multA l m c' = multA l m c ∧ rowA l m c' = rowA l m c ∧
    colA l m c' = q)
  (hleftA : ∀ i r s l m, V l m * I.mL (cutL .even) i r s l m * (V l m)ᴴ =
    unitL (famA l m) (multA l m) (rowA l m) (colA l m) I.blkOf i r s)
  (hrightA : ∀ i r s l m, V l m * I.mR (cutL .even) i r s l m * (V l m)ᴴ =
    unitR (famA l m) (multA l m) (rowA l m) (colA l m) I.blkOf i r s)
  (hlA : ∀ l m, V l m * cutOddL I R hc hw₁ hw₂ u l m * (V l m)ᴴ =
    bitToggle (famA l m) (multA l m) (rowA l m) (colA l m))
  (hpA : ∀ l m, V l m * gradingOp (I.par (.letter (cutL .even)) l m) * (V l m)ᴴ = bitParity (multA l m))
  (hgrU : ∀ a, tagGradeSum I.Tf I.grOf (cutL .even) 1 a a *ᵥ u a = u a)
  (huu : ∀ a, I.Rg.leftMul μC (u a) a (u a) = I.Rg.unitVec ηC a)
  (hcen : ∀ a v, tagGradeSum I.Tf I.grOf (cutL .even) 1 a a *ᵥ v = v →
    I.Rg.leftMul μC (s a) a v = I.Rg.leftMul μC v a (s a))
  (hss : ∀ a, I.Rg.leftMul μC (s a) a (s a) = I.Rg.unitVec ηC a)
  (hev : ∀ a, gradingOp (I.par _ a a) *ᵥ s a = s a)
  (hgr : ∀ a, tagGradeSum I.Tf I.grOf (cutL .even) 1 a a *ᵥ s a = s a)

include hr hv₀ hv₁ hV hdiagA hinjA hrowsA hcolsA hleftA hrightA hlA hpA hgrU huu hcen hev hgr in
/-- **The left multiplication by a central even element of the unit grade in a gauge of type Q** is diagonal with an
entry depending only on the tag. -/
theorem gauge_leftMulMat_central (l m : I.J₀) :
    ∃ lam : I.Gy (cutL .even) → ℂ,
      V l m * cutOddL I R hc hw₁ hw₂ s l m * (V l m)ᴴ = diagonal fun c => lam (famA l m c) := by
  have hS := I.hstrand R hc hr hw₁ hw₂ hv₀ hv₁
  refine eq_diagonal_of_comm_toggle (blkOf := I.blkOf) (hinjA l m) (hrowsA l m) (hcolsA l m) _ (fun i r s' => ?_)
    (fun i r s' => ?_) (fun g => ?_) ?_ ?_ ?_
  · rw [← hleftA]
    exact conj_comm_conj _ _ _ (hV l m) (cutOddL_comm_mL I R hc hr hw₁ hw₂ hv₀ hv₁ s hcen i r s' l m)
  · rw [← hrightA]
    exact conj_comm_conj _ _ _ (hV l m) (cutOddL_comm_mR I R hc hw₁ hw₂ s i r s' l m)
  · rw [show famProj (famA l m) g = V l m * I.Tf (cutL .even) g l m * (V l m)ᴴ from (hdiagA g l m).symm]
    exact conj_comm_conj _ _ _ (hV l m) (cutOddL_comm_tag I R hc hr hw₁ hw₂ hv₀ hv₁ s hcen hgr g l m).symm
  · have e := I.Rg.leftMulMat_grading I.par I.hparMap I.hparJ μC (s l) m
    rw [hev] at e
    have hΓ : gradingOp (I.par (.letter (cutL .even)) l m) * cutOddL I R hc hw₁ hw₂ s l m =
        cutOddL I R hc hw₁ hw₂ s l m * gradingOp (I.par (.letter (cutL .even)) l m) := by
      calc _ = gradingOp (I.par (.letter (cutL .even)) l m) * cutOddL I R hc hw₁ hw₂ s l m *
            gradingOp (I.par (.letter (cutL .even)) l m) * gradingOp (I.par (.letter (cutL .even)) l m) := by
              rw [Matrix.mul_assoc _ (gradingOp _), SymPlGH.Algebra.Super.gradingOp_mul_self, Matrix.mul_one]
        _ = _ := by rw [e]
    rw [← hpA]
    exact conj_comm_conj _ _ _ (hV l m) hΓ
  · have hsu : cutOddL I R hc hw₁ hw₂ s l m * cutOddL I R hc hw₁ hw₂ u l m =
        cutOddL I R hc hw₁ hw₂ u l m * cutOddL I R hc hw₁ hw₂ s l m := by
      simp only [cutOddL]
      rw [I.Rg.leftMulMat_mul μC hS.1 (s l) (u l) m, I.Rg.leftMulMat_mul μC hS.1 (u l) (s l) m, hcen l (u l) (hgrU l)]
    rw [← hlA]
    exact (conj_comm_conj _ _ _ (hV l m) hsu).symm
  · rw [← hlA, ← TypedRecord.conj_mul_conj _ _ (hV l m), cutOddL_sq I R hc hr hw₁ hw₂ hv₀ hv₁ u huu l m,
      Matrix.mul_one]
    exact mul_eq_one_comm.mp (hV l m)


include hc hr hw₁ hw₂ hv₀ hv₁ in
/-- **The parts of the unit under the left and the right unit of a block agree**: the unit is central. -/
theorem blkUnitL_unit_eq (i : I.Blk) (a : I.J₀) :
    blkUnitL I (cutL .even) i a a *ᵥ I.Rg.unitVec ηC a = blkUnitR I (cutL .even) i a a *ᵥ I.Rg.unitVec ηC a := by
  have hS := I.hstrand R hc hr hw₁ hw₂ hv₀ hv₁
  have hecen : ∀ b v, I.Rg.leftMul μC (I.Rg.unitVec ηC b) b v = I.Rg.leftMul μC v b (I.Rg.unitVec ηC b) :=
    fun b v => (I.Rg.leftMul_unit μC ηC hS.2.1 b b v).trans (I.Rg.leftMul_unitVec_right μC ηC hS.2.2.1 v).symm
  rw [blkUnitL, blkUnitR, Matrix.sum_mulVec, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h := cut_unit_central I R hc hr hw₁ hw₂ hv₀ hv₁ (fun b => I.Rg.unitVec ηC b) (fun b v _ => hecen b v) i p p a
  rw [I.hmActA.adjR, I.hmActA.adjL] at h
  exact h.symm

include hr hv₀ hv₁ hV hdiagA hinjA hrowsA hcolsA hleftA hrightA hlA hpA hgrU huu hcen hss hev hgr in
/-- **The part of a central even involution of the unit grade under the left unit of a block** is the sign of its bit
at the block times the part of the unit (Section 17: the odd ordinary centre is a line), the unit being of the
unit grade (`cutUnit_grade`). -/
theorem blkUnitL_mulVec_central
    (a : I.J₀) (i : I.Blk) :
    blkUnitL I (cutL .even) i a a *ᵥ s a =
      ((-1 : ℂ) ^ (I.blockBit (fun b => I.Rg.unitVec ηC b) s a i).val) •
        (blkUnitL I (cutL .even) i a a *ᵥ I.Rg.unitVec ηC a) := by
  classical
  have hS := I.hstrand R hc hr hw₁ hw₂ hv₀ hv₁
  have heGr := cutUnit_grade I R hc hr hw₁ hw₂ hv₀ hv₁
  obtain ⟨lam, hW⟩ := gauge_leftMulMat_central I R hc hr hw₁ hw₂ hv₀ hv₁ u s V famA multA rowA colA hV hdiagA
    hinjA hrowsA hcolsA hleftA hrightA hlA hpA hgrU huu hcen hev hgr a a
  have hsq : ∀ c, lam (famA a a c) * lam (famA a a c) = 1 := by
    intro c
    have h2 : V a a * cutOddL I R hc hw₁ hw₂ s a a * (V a a)ᴴ * (V a a * cutOddL I R hc hw₁ hw₂ s a a * (V a a)ᴴ) =
        1 := by
      rw [← TypedRecord.conj_mul_conj _ _ (hV a a), cutOddL_sq I R hc hr hw₁ hw₂ hv₀ hv₁ s hss a a,
        Matrix.mul_one]
      exact mul_eq_one_comm.mp (hV a a)
    rw [hW, diagonal_mul_diagonal] at h2
    have h3 := congrFun (congrFun h2 c) c
    rwa [diagonal_apply_eq, one_apply_eq] at h3
  have hse : cutOddL I R hc hw₁ hw₂ s a a *ᵥ I.Rg.unitVec ηC a = s a := by
    show I.Rg.leftMulMat μC (s a) a *ᵥ I.Rg.unitVec ηC a = s a
    rw [I.Rg.leftMulMat_mulVec]
    exact I.Rg.leftMul_unitVec_right μC ηC hS.2.2.1 (s a)
  have hPL : V a a * blkUnitL I (cutL .even) i a a * (V a a)ᴴ =
      diagonal fun c => if (I.blkOf (famA a a c)).1 = i then 1 else 0 := by
    rw [blkUnitL, Matrix.mul_sum, Finset.sum_mul]
    simp only [hleftA]
    exact sum_unitL_eq (hinjA a a) i
  have hPR : V a a * blkUnitR I (cutL .even) i a a * (V a a)ᴴ =
      diagonal fun c => if (I.blkOf (famA a a c)).2 = i then 1 else 0 := by
    rw [blkUnitR, Matrix.mul_sum, Finset.sum_mul]
    simp only [hrightA]
    exact sum_unitR_eq (hinjA a a) i
  have hG1 : V a a * tagGradeSum I.Tf I.grOf (cutL .even) 1 a a * (V a a)ᴴ =
      diagonal fun c => if I.grOf _ (famA a a c) = 1 then 1 else 0 := by
    rw [tagGradeSum, Matrix.mul_sum, Finset.sum_mul]
    simp only [hdiagA]
    exact sum_famProj_grade _ _
  have hxg : ∀ c, (V a a *ᵥ I.Rg.unitVec ηC a) c ≠ 0 → I.grOf _ (famA a a c) = 1 := by
    intro c hx
    have h : V a a *ᵥ (tagGradeSum I.Tf I.grOf (cutL .even) 1 a a *ᵥ I.Rg.unitVec ηC a) =
        V a a *ᵥ I.Rg.unitVec ηC a := by rw [heGr a]
    rw [conj_mulVec _ _ (hV a a), hG1] at h
    have hc := congrFun h c
    rw [mulVec_diagonal] at hc
    by_contra hne
    simp only [hne, ite_false, zero_mul] at hc
    exact hx hc.symm
  have hPQ := blkUnitL_unit_eq I R hc hr hw₁ hw₂ hv₀ hv₁ i a
  have hbl : ∀ c, (V a a *ᵥ I.Rg.unitVec ηC a) c ≠ 0 → (I.blkOf (famA a a c)).1 = i →
      I.blkOf (famA a a c) = (i, i) := by
    intro c hx h1
    have h : V a a *ᵥ (blkUnitL I (cutL .even) i a a *ᵥ I.Rg.unitVec ηC a) =
        V a a *ᵥ (blkUnitR I (cutL .even) i a a *ᵥ I.Rg.unitVec ηC a) := by rw [hPQ]
    rw [conj_mulVec _ _ (hV a a), conj_mulVec _ _ (hV a a), hPL, hPR] at h
    have hc := congrFun h c
    simp only [mulVec_diagonal, h1, ite_true, one_mul] at hc
    by_cases h2 : (I.blkOf (famA a a c)).2 = i
    · exact Prod.ext h1 h2
    · simp only [h2, ite_false, zero_mul] at hc
      exact absurd hc hx
  have hfam : ∀ c c', (V a a *ᵥ I.Rg.unitVec ηC a) c ≠ 0 → (V a a *ᵥ I.Rg.unitVec ηC a) c' ≠ 0 →
      (I.blkOf (famA a a c)).1 = i → (I.blkOf (famA a a c')).1 = i → famA a a c = famA a a c' := by
    intro c c' hx hx' h1 h1'
    by_contra hne
    have hT : I.Tf (cutL .even) (famA a a c) a a = I.Tf (cutL .even) (famA a a c') a a := by
      rw [I.hTagBlk (famA a a c) a a, I.hTagBlk (famA a a c') a a, hxg c hx, hxg c' hx', hbl c hx h1,
        hbl c' hx' h1']
    have h0 : I.Tf (cutL .even) (famA a a c) a a = 0 := by
      rw [← I.TF.idem _ (famA a a c) a a]
      nth_rewrite 2 [hT]
      exact I.TF.orth _ _ _ a a hne
    have h := hdiagA (famA a a c) a a
    rw [h0, Matrix.mul_zero, Matrix.zero_mul] at h
    have h3 := congrFun (congrFun h c) c
    rw [diagonal_apply_eq] at h3
    split_ifs at h3 with hh
    · exact zero_ne_one h3
    · exact hh rfl
  have hsv : V a a *ᵥ (blkUnitL I (cutL .even) i a a *ᵥ s a) = fun c =>
      (if (I.blkOf (famA a a c)).1 = i then 1 else 0) * (lam (famA a a c) * (V a a *ᵥ I.Rg.unitVec ηC a) c) := by
    rw [← hse, conj_mulVec _ _ (hV a a), hPL, conj_mulVec _ _ (hV a a), hW]
    funext c
    simp only [mulVec_diagonal]
  have hev' : V a a *ᵥ (blkUnitL I (cutL .even) i a a *ᵥ I.Rg.unitVec ηC a) = fun c =>
      (if (I.blkOf (famA a a c)).1 = i then 1 else 0) * (V a a *ᵥ I.Rg.unitVec ηC a) c := by
    rw [conj_mulVec _ _ (hV a a), hPL]
    funext c
    simp only [mulVec_diagonal]
  have key : ∃ l0 : ℂ, l0 * l0 = 1 ∧
      blkUnitL I (cutL .even) i a a *ᵥ s a = l0 • (blkUnitL I (cutL .even) i a a *ᵥ I.Rg.unitVec ηC a) := by
    by_cases hex : ∃ c, (V a a *ᵥ I.Rg.unitVec ηC a) c ≠ 0 ∧ (I.blkOf (famA a a c)).1 = i
    · obtain ⟨c0, hx0, h0⟩ := hex
      refine ⟨lam (famA a a c0), hsq c0, mulVec_injective_of_unitary _ (hV a a) ?_⟩
      rw [mulVec_smul, hsv, hev']
      funext c
      simp only [Pi.smul_apply, smul_eq_mul]
      by_cases h1 : (I.blkOf (famA a a c)).1 = i
      · simp only [h1, ↓reduceIte, one_mul]
        by_cases hx : (V a a *ᵥ I.Rg.unitVec ηC a) c = 0
        · rw [hx, mul_zero, mul_zero]
        · rw [hfam c c0 hx hx0 h1 h0]
      · simp only [h1, ↓reduceIte, zero_mul, mul_zero]
    · refine ⟨1, one_mul 1, mulVec_injective_of_unitary _ (hV a a) ?_⟩
      rw [one_smul, hsv, hev']
      funext c
      by_cases h1 : (I.blkOf (famA a a c)).1 = i
      · have hx : (V a a *ᵥ I.Rg.unitVec ηC a) c = 0 := by
          by_contra hx
          exact hex ⟨c, hx, h1⟩
        simp only [h1, ↓reduceIte, one_mul]
        rw [hx, mul_zero]
      · simp only [h1, ↓reduceIte, zero_mul]
  obtain ⟨l0, hl0, hP⟩ := key
  unfold CutRecordCore.blockBit
  split_ifs with hb
  · rw [show ((-1 : ℂ) ^ ((1 : Fin 2).val)) = -1 by norm_num, neg_one_smul]
    exact hb
  · simp only [Fin.val_zero, pow_zero, one_smul]
    have h01 : l0 = 1 ∨ l0 = -1 := by
      have h := show (l0 - 1) * (l0 + 1) = 0 by
        rw [show (l0 - 1) * (l0 + 1) = l0 * l0 - 1 by ring, hl0, sub_self]
      rcases mul_eq_zero.mp h with h | h
      · exact Or.inl (sub_eq_zero.mp h)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h)
    rcases h01 with h | h
    · rw [hP, h, one_smul]
    · exact absurd (by rw [hP, h, neg_one_smul]) hb

include hr hv₀ hv₁ in
/-- **The left multiplication by the part of the unit under the left unit of a block** is the left unit of the block:
the copy carries the left units on its input to those on its first output. -/
theorem leftMul_blkUnitL_unit (i : I.Blk) (a b : I.J₀) (v : I.Rg.Idx (.letter (cutL .even)) a b → ℂ) :
    I.Rg.leftMul μC (blkUnitL I (cutL .even) i a a *ᵥ I.Rg.unitVec ηC a) b v = blkUnitL I (cutL .even) i a b *ᵥ v := by
  have hS := I.hstrand R hc hr hw₁ hw₂ hv₀ hv₁
  rw [blkUnitL, blkUnitL, Matrix.sum_mulVec, Matrix.sum_mulVec, I.Rg.leftMul_sum_left]
  refine Finset.sum_congr rfl fun p _ => ?_
  have e := leftMul_genMul_left_of I.Pp (someL (physLetterT T R)) ((physRoles T R).letter .even)
    (fun y a b => I.mL (someL (physLetterT T R) y) i p p a b) _ _ hw₁ hw₂ _
    (fun a b => (I.hmCopy R hc i p p a b).1) (I.Rg.unitVec ηC a) v
  have e' : I.Rg.leftMul μC ((I.mL (cutL .even) i p p a a)ᴴ *ᵥ I.Rg.unitVec ηC a) b v =
      (I.mL (cutL .even) i p p a b)ᴴ *ᵥ I.Rg.leftMul μC (I.Rg.unitVec ηC a) b v := e
  rw [I.hmActA.adjL, I.hmActA.adjL] at e'
  rw [e']
  congr 1
  exact I.Rg.leftMul_unit μC ηC hS.2.1 a b v

include hr hv₀ hv₁ hV hdiagA hinjA hrowsA hcolsA hleftA hrightA hlA hpA hgrU huu hcen hss hev hgr in
/-- **The left multiplication by a central even involution of the unit grade on `A`** is the sum of the left units of
the blocks with the signs of its bits. -/
theorem cutOddL_central_eq
    (a b : I.J₀) :
    cutOddL I R hc hw₁ hw₂ s a b = ∑ i, ((-1 : ℂ) ^ (I.blockBit (fun c => I.Rg.unitVec ηC c) s a i).val) •
      blkUnitL I (cutL .even) i a b := by
  have hsum : s a = ∑ i, blkUnitL I (cutL .even) i a a *ᵥ s a := by
    rw [← Matrix.sum_mulVec]
    simp only [blkUnitL]
    rw [I.hmActA.sumL a a, one_mulVec]
  refine Matrix.ext_of_mulVec_single fun j => ?_
  show I.Rg.leftMulMat μC (s a) b *ᵥ _ = _
  rw [I.Rg.leftMulMat_mulVec, hsum, I.Rg.leftMul_sum_left, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [blkUnitL_mulVec_central I R hc hr hw₁ hw₂ hv₀ hv₁ u s V famA multA rowA colA hV hdiagA hinjA hrowsA hcolsA
    hleftA hrightA hlA hpA hgrU huu hcen hss hev hgr a i, I.Rg.leftMul_smul_left,
    leftMul_blkUnitL_unit I R hc hr hw₁ hw₂ hv₀ hv₁, Matrix.smul_mulVec]

include hr hv₀ hv₁ hV hdiagA hinjA hrowsA hcolsA hleftA hrightA hlA hpA hgrU huu hcen hss hev hgr in
/-- **A central even involution of the unit grade is the sum of the parts of the unit under the right units of the
blocks with the signs of its bits.** -/
theorem central_eq_sum_blkUnitR
    (a : I.J₀) :
    s a = ∑ i, ((-1 : ℂ) ^ (I.blockBit (fun c => I.Rg.unitVec ηC c) s a i).val) •
      (blkUnitR I (cutL .even) i a a *ᵥ I.Rg.unitVec ηC a) := by
  have hsum : s a = ∑ i, blkUnitL I (cutL .even) i a a *ᵥ s a := by
    rw [← Matrix.sum_mulVec]
    simp only [blkUnitL]
    rw [I.hmActA.sumL a a, one_mulVec]
  rw [hsum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [blkUnitL_mulVec_central I R hc hr hw₁ hw₂ hv₀ hv₁ u s V famA multA rowA colA hV hdiagA hinjA hrowsA hcolsA
    hleftA hrightA hlA hpA hgrU huu hcen hss hev hgr a i, blkUnitL_unit_eq I R hc hr hw₁ hw₂ hv₀ hv₁ i a]

section X

variable (o : Bool) (hs : RoleParity (physRoleOf T R ((physRoles T R).coupon (.split o))))
  (hs₁ : cutSigIn T R (.split o) = [(physRoles T R).letter (.odd o)])
  (hs₂ : cutSigOut T R (.split o) = [(physRoles T R).letter (.odd o), (physRoles T R).letter .even])

/-- **The right multiplication on an odd letter by the part of a vector under the right unit of a block** is the right
unit of the block after the right multiplication by the vector: the split carries the right units of `A` on its second
output to those of the odd letter on its input. -/
theorem rightMul_blkUnitR (i : I.Blk) (l m : I.J₀) (w : I.Rg.Idx (.letter (cutL .even)) m m → ℂ)
    (v : I.Rg.Idx (.letter (cutL (.odd o))) l m → ℂ) :
    I.Rg.rightMul (cutActRXG I.toCutPalData T R o hs hs₁ hs₂) (blkUnitR I (cutL .even) i m m *ᵥ w) l v =
      blkUnitR I (cutL (.odd o)) i l m *ᵥ I.Rg.rightMul (cutActRXG I.toCutPalData T R o hs hs₁ hs₂) w l v := by
  rw [blkUnitR, blkUnitR, Matrix.sum_mulVec, Matrix.sum_mulVec, I.Rg.rightMul_sum_left]
  refine Finset.sum_congr rfl fun p _ => ?_
  have e := rightMul_adj12_right_of I.Pp (someL (physLetterT T R)) ((physRoles T R).letter (.odd o))
    ((physRoles T R).letter .even)
    (fun y a b => I.mR (someL (physLetterT T R) y) i p p a b) _ _ hs₁ hs₂ _
    (fun a b => (I.hmSplit R o hs i p p a b).2.1) v w
  have e' : I.Rg.rightMul (cutActRXG I.toCutPalData T R o hs hs₁ hs₂) ((I.mR (cutL .even) i p p m m)ᴴ *ᵥ w) l v =
      (I.mR (cutL (.odd o)) i p p l m)ᴴ *ᵥ I.Rg.rightMul (cutActRXG I.toCutPalData T R o hs hs₁ hs₂) w l v := e
  rwa [I.hmActA.adjR, (I.hmActX o).adjR] at e'

include hr hv₀ hv₁ hV hdiagA hinjA hrowsA hcolsA hleftA hrightA hlA hpA hgrU huu hcen hss hev hgr in
/-- **The right multiplication on an odd letter by a central even involution of the unit grade** is the sum of the
right units of the blocks with the signs of its bits at the right label, the unit acting as the read projection
(`hRe`). -/
theorem cutOddRX_central_eq
    (hRe : ∀ l m, I.Rg.rightMulMat (cutActRXG I.toCutPalData T R o hs hs₁ hs₂) (I.Rg.unitVec ηC m) l =
      I.readProjL R (.odd o) l m) (l m : I.J₀) :
    cutOddRX I R s o hs hs₁ hs₂ l m = ∑ i, ((-1 : ℂ) ^ (I.blockBit (fun c => I.Rg.unitVec ηC c) s m i).val) •
      blkUnitR I (cutL (.odd o)) i l m := by
  refine Matrix.ext_of_mulVec_single fun j => ?_
  show I.Rg.rightMulMat (cutActRXG I.toCutPalData T R o hs hs₁ hs₂) (s m) l *ᵥ _ = _
  rw [I.Rg.rightMulMat_mulVec, central_eq_sum_blkUnitR I R hc hr hw₁ hw₂ hv₀ hv₁ u s V famA multA rowA colA hV
    hdiagA hinjA hrowsA hcolsA hleftA hrightA hlA hpA hgrU huu hcen hss hev hgr m, I.Rg.rightMul_sum_left,
    Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [I.Rg.rightMul_smul_left, rightMul_blkUnitR I R o hs hs₁ hs₂, ← I.Rg.rightMulMat_mulVec, hRe, mulVec_mulVec,
    Matrix.smul_mulVec]
  congr 2
  rw [blkUnitR, Finset.sum_mul]
  exact Finset.sum_congr rfl fun p _ => (I.hmActX o).mulR_P l m i p p

end X

/-- The cup of an odd letter at the cut, between the palette letters. -/
abbrev cutCupOdd (o : Bool) (l m : I.J₀) :
    Matrix (I.Rg.Idx (.letter (cutL (.odd (!o)))) l m) (I.Rg.Idx (.letter (cutL (.odd o))) m l) ℂ :=
  cupKB (physRoles T R) I.Pp.fibre (physLetterT T R) (cutLB T R) (.odd o) l m

/-- **A left multiplication on an odd letter carried by the cup to the transposed sum of right units with
coefficients on the other** is the sum of the left units with these coefficients: the cup carries the right units of
one odd letter to the transposed left units of the other. -/
theorem leftX_of_slide (o : Bool) (l m : I.J₀) (c : I.Blk → ℂ)
    (Lx : Matrix (I.Rg.Idx (.letter (cutL (.odd (!o)))) l m) (I.Rg.Idx (.letter (cutL (.odd (!o)))) l m) ℂ)
    (hsl : Lx * cutCupOdd I R o l m = cutCupOdd I R o l m * (∑ i, c i • blkUnitR I (cutL (.odd o)) i m l)ᵀ) :
    Lx = ∑ i, c i • blkUnitL I (cutL (.odd (!o))) i l m := by
  have hC := cupKB_unitary_of_cupStandard (physRoles T R) I.Pp (cutLB T R) (.odd o) (I.hcupStd (.odd o)) l m
  have hC2 : cutCupOdd I R o l m * (cutCupOdd I R o l m)ᴴ = 1 := hC.2
  have hb : ∀ i, cutCupOdd I R o l m * (blkUnitR I (cutL (.odd o)) i m l)ᵀ =
      blkUnitL I (cutL (.odd (!o))) i l m * cutCupOdd I R o l m := by
    intro i
    rw [blkUnitR, blkUnitL, Matrix.transpose_sum, Matrix.mul_sum, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun p _ => ((I.hmBend R (.odd o) (Or.inr ⟨o, rfl⟩) i p p l m).1).symm
  calc Lx = Lx * cutCupOdd I R o l m * (cutCupOdd I R o l m)ᴴ := by rw [Matrix.mul_assoc, hC2, Matrix.mul_one]
    _ = _ := by
      rw [hsl, Matrix.transpose_sum, Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, hb, Matrix.mul_assoc, hC2, Matrix.mul_one]

end Ribbon

end TypedRecord

end SymPlGH.Evaluation.Ordinary
