module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQOddGen
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQActXUnits
public import SymPlGH.Evaluation.Ordinary.Record.Strands.GenMulGradeComm

/-!
# The right multiplication by the odd generator of a type Q record at the cut

See Lemma 17.19.

For the product `μ` of the strand the right multiplication by `u` is the product with `u` as its right factor. An
operator passing the product on the left factor commutes with every right multiplication
(`rightMulMat_comm_of_left`). An operator passing it on the right factor is the right multiplication by its image of
the unit (`mulVec_eq_leftMul_unit_right`), so it commutes with the right multiplication by a vector commuting with
that image (`rightMulMat_comm_of_right`). Grade readers pass the product of a vector of the unit grade on the left
factor when the coupon adds the grades (`leftMul_genMul_grade_left`). At the cut the parts of the unit under the right
units of `A` are of the unit grade (`cutUnit_mR_grade`), so the right multiplication `r = cutOddR` by the odd
involution, central on the neutral fibre, commutes with the left units (`cutOddR_comm_mL`), with the right units
(`cutOddR_comm_mR`), with the grade readers (`cutOddR_comm_grade`) and with the tags of `A` (`cutOddR_comm_tag`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix
open scoped Kronecker

namespace RegularFibre

variable {L : Type} {F : Alphabet L} {Lab : Type} [Fintype Lab] [DecidableEq Lab] (R : RegularFibre F Lab)
  {A : Word L} (μ : F.homSpan (.tensor A A) A)

/-- The right multiplication through the product is the product with the vector as its right factor. -/
theorem rightMul_eq_leftMul {m b : Lab} (x : R.Idx A m b → ℂ) (a : Lab) (v : R.Idx A a m → ℂ) :
    R.rightMul μ x a v = R.leftMul μ v b x := rfl

/-- **An operator passing the product on the left factor commutes with every right multiplication.** -/
theorem rightMulMat_comm_of_left (H : ∀ a b, Matrix (R.Idx A a b) (R.Idx A a b) ℂ)
    (hH : ∀ {a m b : Lab} (y : R.Idx A a m → ℂ) (v : R.Idx A m b → ℂ),
      R.leftMul μ (H a m *ᵥ y) b v = H a b *ᵥ R.leftMul μ y b v) {b : Lab} (u : R.Idx A b b → ℂ) (a : Lab) :
    H a b * R.rightMulMat μ u a = R.rightMulMat μ u a * H a b :=
  R.rightMulMat_comm_of_pass μ u a (H a b) fun v => hH v u

variable (η : F.homSpan .empty A)
  (hηR : μ.1 * ((1 : Mat F.dim A A) ⊗ₖ η.1) = ofEquiv (Equiv.prodUnique (Index F.dim A) Unit))

include hηR in
/-- **The unit vector multiplies as the identity on the right**, at every pair of labels. -/
theorem leftMul_unitVec_right_of {a b : Lab} (x : R.Idx A a b → ℂ) : R.leftMul μ x b (R.unitVec η b) = x := by
  simp only [leftMul, unitVec]
  have h1 := R.j_natural ⟨1, F.one_mem A⟩ η a b b x (Pi.single (R.unitPt b) 1)
  rw [R.map_one, one_mulVec] at h1
  rw [← h1, mulVec_mulVec, ← R.map_comp]
  have e : (⟨μ.1 * ((1 : Mat F.dim A A) ⊗ₖ η.1), F.comp_mem (F.tensor_mem (F.one_mem A) η.2) μ.2⟩ :
      F.homSpan (.tensor A .empty) A) = ⟨ofEquiv (Equiv.prodUnique (Index F.dim A) Unit), F.read_mem (.unitR A)⟩ :=
    Subtype.ext hηR
  rw [e]
  exact R.J_unitR A a b x

include hηR in
/-- **An operator passing the product on the right factor is the right multiplication by its image of the unit.** -/
theorem mulVec_eq_leftMul_unit_right (H : ∀ a b, Matrix (R.Idx A a b) (R.Idx A a b) ℂ)
    (hH : ∀ {a m b : Lab} (y : R.Idx A a m → ℂ) (v : R.Idx A m b → ℂ),
      R.leftMul μ y b (H m b *ᵥ v) = H a b *ᵥ R.leftMul μ y b v) {a b : Lab} (v : R.Idx A a b → ℂ) :
    H a b *ᵥ v = R.leftMul μ v b (H b b *ᵥ R.unitVec η b) := by
  rw [hH]
  exact congrArg _ (R.leftMul_unitVec_right_of μ η hηR v).symm

include hηR in
/-- **An operator passing the product on the right factor commutes with the right multiplication by a vector
commuting with its image of the unit.** -/
theorem rightMulMat_comm_of_right
    (hμ : μ.1 * (μ.1 ⊗ₖ (1 : Mat F.dim A A)) =
      μ.1 * ((1 : Mat F.dim A A) ⊗ₖ μ.1) * ofEquiv (Equiv.prodAssoc (Index F.dim A) (Index F.dim A) (Index F.dim A)))
    (H : ∀ a b, Matrix (R.Idx A a b) (R.Idx A a b) ℂ)
    (hH : ∀ {a m b : Lab} (y : R.Idx A a m → ℂ) (v : R.Idx A m b → ℂ),
      R.leftMul μ y b (H m b *ᵥ v) = H a b *ᵥ R.leftMul μ y b v) {b : Lab} (u : R.Idx A b b → ℂ)
    (hcen : R.leftMul μ u b (H b b *ᵥ R.unitVec η b) = R.leftMul μ (H b b *ᵥ R.unitVec η b) b u) (a : Lab) :
    H a b * R.rightMulMat μ u a = R.rightMulMat μ u a * H a b := by
  refine R.rightMulMat_comm_of_pass μ u a (H a b) fun v => ?_
  rw [rightMul_eq_leftMul, rightMul_eq_leftMul, R.mulVec_eq_leftMul_unit_right μ η hηR H hH v,
    ← R.leftMul_assoc μ hμ, ← hcen, R.leftMul_assoc μ hμ, ← R.mulVec_eq_leftMul_unit_right μ η hηR H hH]

end RegularFibre

end SymPlGH.Evaluation.Ordinary

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open scoped Matrix Kronecker

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural
open SymPlGH.Evaluation.Odd.Record LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity)
open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Algebra.Super (gradingOp sgn)

namespace Ribbon

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq
attribute [local instance] CutRecordCore.fJ CutRecordCore.dJ CutRecordCore.fGy CutRecordCore.dGy
attribute [local instance] CutRecordCore.gG CutRecordCore.fG CutRecordCore.dG CutRecordCore.aG
attribute [local instance] CutRecordCore.fBlk CutRecordCore.dBlk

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
  (u : ∀ a : I.J₀, I.Rg.Idx (.letter (cutL .even)) a a → ℂ)

/-- **The right multiplication by the odd generator** on the fibre of `A` at a pair of labels. -/
abbrev cutOddR (l m : I.J₀) : Matrix (I.Rg.Idx (.letter (cutL .even)) l m) (I.Rg.Idx (.letter (cutL .even)) l m) ℂ :=
  I.Rg.rightMulMat (cutMulG I.toCutPalData T R hc hw₁ hw₂) (u m) l

/-- **The right multiplication by the odd generator commutes with the left units of `A`.** -/
theorem cutOddR_comm_mL (i : I.Blk) (p p' : Fin I.B) (l m : I.J₀) :
    I.mL (cutL .even) i p p' l m * cutOddR I R hc hw₁ hw₂ u l m =
      cutOddR I R hc hw₁ hw₂ u l m * I.mL (cutL .even) i p p' l m := by
  refine I.Rg.rightMulMat_comm_of_left _ (fun a b => I.mL (cutL .even) i p p' a b) (fun y v => ?_) (u m) l
  have e := leftMul_genMul_left_of I.Pp (someL (physLetterT T R)) ((physRoles T R).letter .even)
    (fun y a b => I.mL (someL (physLetterT T R) y) i p' p a b) _ _ hw₁ hw₂ _
    (fun a b => (I.hmCopy R hc i p' p a b).1) y v
  have e' : I.Rg.leftMul (cutMulG I.toCutPalData T R hc hw₁ hw₂) ((I.mL (cutL .even) i p' p _ _)ᴴ *ᵥ y) _ v =
      (I.mL (cutL .even) i p' p _ _)ᴴ *ᵥ I.Rg.leftMul (cutMulG I.toCutPalData T R hc hw₁ hw₂) y _ v := e
  rwa [I.hmActA.adjL, I.hmActA.adjL] at e'

include hc hw₁ hw₂ hr hv₀ hv₁ in
/-- **The parts of the unit under the right units of `A` are of the unit grade**: the right units commute with the
grade readers (`hGRm`) and the unit is of the unit grade. -/
theorem cutUnit_mR_grade (i : I.Blk) (p p' : Fin I.B) (a : I.J₀) :
    tagGradeSum I.Tf I.grOf (cutL .even) 1 a a *ᵥ
        (I.mR (cutL .even) i p p' a a *ᵥ I.Rg.unitVec (cutUnitG I.toCutPalData T R hr hv₀ hv₁) a) =
      I.mR (cutL .even) i p p' a a *ᵥ I.Rg.unitVec (cutUnitG I.toCutPalData T R hr hv₀ hv₁) a := by
  rw [mulVec_mulVec, (I.hGRm 1 i p p' a a).2, ← mulVec_mulVec, cutUnit_grade I R hc hr hw₁ hw₂ hv₀ hv₁ a]

include hr hv₀ hv₁ in
/-- **The right multiplication by the odd generator commutes with the right units of `A`**, the generator being
central on the neutral fibre, where the parts of the unit under the right units lie (`cutUnit_mR_grade`). -/
theorem cutOddR_comm_mR
    (hcen : ∀ a v, tagGradeSum I.Tf I.grOf (cutL .even) 1 a a *ᵥ v = v →
      I.Rg.leftMul (cutMulG I.toCutPalData T R hc hw₁ hw₂) (u a) a v =
        I.Rg.leftMul (cutMulG I.toCutPalData T R hc hw₁ hw₂) v a (u a))
    (i : I.Blk) (p p' : Fin I.B) (l m : I.J₀) :
    I.mR (cutL .even) i p p' l m * cutOddR I R hc hw₁ hw₂ u l m =
      cutOddR I R hc hw₁ hw₂ u l m * I.mR (cutL .even) i p p' l m := by
  refine I.Rg.rightMulMat_comm_of_right _ (cutUnitG I.toCutPalData T R hr hv₀ hv₁)
    (I.hstrand R hc hr hw₁ hw₂ hv₀ hv₁).2.2.1 (I.hstrand R hc hr hw₁ hw₂ hv₀ hv₁).1
    (fun a b => I.mR (cutL .even) i p p' a b) (fun y v => ?_) (u m)
    (hcen m _ (cutUnit_mR_grade I R hc hr hw₁ hw₂ hv₀ hv₁ i p p' m)) l
  have e := leftMul_genMul_right_of I.Pp (someL (physLetterT T R)) ((physRoles T R).letter .even)
    (fun y a b => I.mR (someL (physLetterT T R) y) i p' p a b) _ _ hw₁ hw₂ _
    (fun a b => (I.hmCopy R hc i p' p a b).2.1) y v
  have e' : I.Rg.leftMul (cutMulG I.toCutPalData T R hc hw₁ hw₂) y _ ((I.mR (cutL .even) i p' p _ _)ᴴ *ᵥ v) =
      (I.mR (cutL .even) i p' p _ _)ᴴ *ᵥ I.Rg.leftMul (cutMulG I.toCutPalData T R hc hw₁ hw₂) y _ v := e
  rwa [I.hmActA.adjR, I.hmActA.adjR] at e'

/-- **The right multiplication by an odd generator of the unit grade commutes with the grade readers of `A`**: the
copy adds the grades of its outputs. -/
theorem cutOddR_comm_grade (hgr : ∀ a, tagGradeSum I.Tf I.grOf (cutL .even) 1 a a *ᵥ u a = u a) (h : I.Gl)
    (l m : I.J₀) :
    tagGradeSum I.Tf I.grOf (cutL .even) h l m * cutOddR I R hc hw₁ hw₂ u l m =
      cutOddR I R hc hw₁ hw₂ u l m * tagGradeSum I.Tf I.grOf (cutL .even) h l m := by
  exact rightMulMat_genMul_grade_comm_of I.Pp (someL (physLetterT T R)) ((physRoles T R).letter .even) _ _ hw₁ hw₂ _
    (fun h y a b => tagGradeSum I.Tf I.grOf (someL (physLetterT T R) y) h a b)
    (fun h y a b => tagGradeSum_conjTranspose I _ h a b) (fun y a b => sum_tagGradeSum I _ a b)
    (fun g g₁ g₂ a b hne => I.hGRcopy R hc g g₁ g₂ a b hne) h (u m) (hgr m) l

include hr hv₀ hv₁ in
/-- **The right multiplication by the odd generator commutes with the tags of `A`.** -/
theorem cutOddR_comm_tag
    (hcen : ∀ a v, tagGradeSum I.Tf I.grOf (cutL .even) 1 a a *ᵥ v = v →
      I.Rg.leftMul (cutMulG I.toCutPalData T R hc hw₁ hw₂) (u a) a v =
        I.Rg.leftMul (cutMulG I.toCutPalData T R hc hw₁ hw₂) v a (u a))
    (hgr : ∀ a, tagGradeSum I.Tf I.grOf (cutL .even) 1 a a *ᵥ u a = u a) (g : I.Gy (cutL .even)) (l m : I.J₀) :
    cutOddR I R hc hw₁ hw₂ u l m * I.Tf (cutL .even) g l m =
      I.Tf (cutL .even) g l m * cutOddR I R hc hw₁ hw₂ u l m := by
  have h1 := cutOddR_comm_grade I R hc hw₁ hw₂ u hgr (I.grOf _ g) l m
  have h2 : (∑ p, I.mL (cutL .even) (I.blkOf g).1 p p l m) * cutOddR I R hc hw₁ hw₂ u l m =
      cutOddR I R hc hw₁ hw₂ u l m * ∑ p, I.mL (cutL .even) (I.blkOf g).1 p p l m :=
    mul_sum_comm _ _ fun p => cutOddR_comm_mL I R hc hw₁ hw₂ u _ p p l m
  have h3 : (∑ p, I.mR (cutL .even) (I.blkOf g).2 p p l m) * cutOddR I R hc hw₁ hw₂ u l m =
      cutOddR I R hc hw₁ hw₂ u l m * ∑ p, I.mR (cutL .even) (I.blkOf g).2 p p l m :=
    mul_sum_comm _ _ fun p => cutOddR_comm_mR I R hc hr hw₁ hw₂ hv₀ hv₁ u hcen _ p p l m
  rw [I.hTagBlk g l m, ← Matrix.mul_assoc (cutOddR I R hc hw₁ hw₂ u l m),
    ← Matrix.mul_assoc (cutOddR I R hc hw₁ hw₂ u l m), ← h1, Matrix.mul_assoc _ (cutOddR I R hc hw₁ hw₂ u l m), ← h2,
    ← Matrix.mul_assoc, Matrix.mul_assoc _ (cutOddR I R hc hw₁ hw₂ u l m), ← h3, ← Matrix.mul_assoc]

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
