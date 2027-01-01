module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQOddGen
public import SymPlGH.Evaluation.Ordinary.Record.Strands.AdjMulFactors

@[expose] public section

attribute [local simp] Function.swap

/-!
# The odd generator on the typed `X` at the cut and the matrix units

Lemma 17.27 (a pure cup has entry `[J(a) = rev c]`).

A vector of `A` central on the neutral fibre multiplied by a left unit is the vector multiplied by the right unit
(`cut_unit_central`): the copy carries the right units on its first output to the left units on its second. So the right
multiplication by the odd generator on the typed `X` through the adjoint split commutes with the left units (the split
carries them to its first output) and with the right units (through the split onto `A` and back, `cutOddRX_comm_mR`). A
map carried by a unitary pairing to the transposed map of another space commutes with the maps carried likewise to the
transposes of maps commuting with it (`comm_of_transport`): through the cup of the odd letter the left multiplication on
one odd letter commutes with the units (`cutOddLX_comm_units`). Multiplications by an odd vector anticommute with the
grading (`leftMulMat_grading_anti'`, `rightMulMat_grading_anti`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix
open SymPlGH.Algebra.Super (gradingOp sgn)
open scoped Kronecker

namespace RegularFibre

variable {L : Type} {F : Alphabet L} {Lab : Type} [Fintype Lab] [DecidableEq Lab] (R : RegularFibre F Lab)

/-- **An operator passing the right multiplication by a vector commutes with its matrix.** -/
theorem rightMulMat_comm_of_pass {N Y : Word L} (ν : F.homSpan (.tensor Y N) Y) {b : Lab} (u : R.Idx N b b → ℂ)
    (a : Lab) (H : Matrix (R.Idx Y a b) (R.Idx Y a b) ℂ)
    (hH : ∀ v, R.rightMul ν u a (H *ᵥ v) = H *ᵥ R.rightMul ν u a v) :
    H * R.rightMulMat ν u a = R.rightMulMat ν u a * H := by
  refine Matrix.ext_of_mulVec_single fun j => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, rightMulMat_mulVec, rightMulMat_mulVec, hH]

variable (par : ∀ W a b, R.Idx W a b → ZMod 2)
  (hparMap : ∀ {X Y : Word L} (f : F.homSpan X Y) (a b : Lab),
    R.map f a b * gradingOp (par X a b) = gradingOp (par Y a b) * R.map f a b)
  (hparJ : ∀ (X Y : Word L) (a c b : Lab) (x : R.Idx X a b → ℂ) (y : R.Idx Y b c → ℂ) (s t : ℂ),
    gradingOp (par X a b) *ᵥ x = s • x → gradingOp (par Y b c) *ᵥ y = t • y →
      gradingOp (par (.tensor X Y) a c) *ᵥ (R.J X Y a c *ᵥ relTensorVec b x y) =
        (s * t) • (R.J X Y a c *ᵥ relTensorVec b x y))
include hparMap hparJ

/-- **The left multiplication through an action by an odd vector anticommutes with the grading.** -/
theorem leftMulMat_grading_anti' {N Y : Word L} (act : F.homSpan (.tensor N Y) Y) {a : Lab} (u : R.Idx N a a → ℂ)
    (hu : gradingOp (par N a a) *ᵥ u = -u) (b : Lab) :
    gradingOp (par Y a b) * R.leftMulMat act u b = -(R.leftMulMat act u b * gradingOp (par Y a b)) := by
  refine Matrix.ext_of_mulVec_single fun j => ?_
  have hu' : gradingOp (par N a a) *ᵥ u = (-1 : ℂ) • u := by rw [hu, neg_one_smul]
  rw [← mulVec_mulVec, leftMulMat_mulVec, Matrix.neg_mulVec, ← mulVec_mulVec,
    gradingOp_mulVec_single (par Y a b), mulVec_smul, leftMulMat_mulVec]
  simp only [leftMul]
  rw [mulVec_mulVec, ← hparMap, ← mulVec_mulVec, hparJ N Y a b a u _ (-1) _ hu'
    (gradingOp_mulVec_single (par Y a b) j), mulVec_smul, neg_one_mul, neg_smul]

/-- **The right multiplication through an action by an odd vector anticommutes with the grading.** -/
theorem rightMulMat_grading_anti {N Y : Word L} (ν : F.homSpan (.tensor Y N) Y) {b : Lab} (u : R.Idx N b b → ℂ)
    (hu : gradingOp (par N b b) *ᵥ u = -u) (a : Lab) :
    gradingOp (par Y a b) * R.rightMulMat ν u a = -(R.rightMulMat ν u a * gradingOp (par Y a b)) := by
  refine Matrix.ext_of_mulVec_single fun j => ?_
  have hu' : gradingOp (par N b b) *ᵥ u = (-1 : ℂ) • u := by rw [hu, neg_one_smul]
  rw [← mulVec_mulVec, rightMulMat_mulVec, Matrix.neg_mulVec, ← mulVec_mulVec,
    gradingOp_mulVec_single (par Y a b), mulVec_smul, rightMulMat_mulVec]
  simp only [rightMul]
  rw [mulVec_mulVec, ← hparMap, ← mulVec_mulVec, hparJ Y N a b b _ u _ (-1)
    (gradingOp_mulVec_single (par Y a b) j) hu', mulVec_smul, mul_neg_one, neg_smul]

end RegularFibre

end SymPlGH.Evaluation.Ordinary

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity)
open PlanarCounting.Statement SymPlGH.GHStatement
open Matrix
open SymPlGH.Algebra.Super (gradingOp sgn)
open scoped Matrix Kronecker

/-- **Maps carried by a unitary pairing to transposes commute** when the maps they are carried to commute. -/
theorem comm_of_transport {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] (C : Matrix α β ℂ)
    (hC : C * Cᴴ = 1) (X Y : Matrix α α ℂ) (X' Y' : Matrix β β ℂ) (hX : X * C = C * X'ᵀ) (hY : Y * C = C * Y'ᵀ)
    (h : X' * Y' = Y' * X') : X * Y = Y * X := by
  have e : X * Y * C = Y * X * C := by
    rw [Matrix.mul_assoc, hY, ← Matrix.mul_assoc, hX, Matrix.mul_assoc, ← transpose_mul, ← h, transpose_mul,
      ← Matrix.mul_assoc, ← hY, Matrix.mul_assoc, ← hX, Matrix.mul_assoc]
  calc X * Y = X * Y * C * Cᴴ := by rw [Matrix.mul_assoc _ C, hC, Matrix.mul_one]
    _ = Y * X := by rw [e, Matrix.mul_assoc _ C, hC, Matrix.mul_one]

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

include hr hv₀ hv₁ in
/-- **A vector central on the neutral fibre multiplied by a left unit is the vector multiplied by the right unit**: the
copy carries the right units on its first output to the left units on its second, the unit is a unit on both sides,
and the unit and its parts under the right units are of the unit grade. -/
theorem cut_unit_central
    (hcen : ∀ a v, tagGradeSum I.Tf I.grOf (cutL .even) 1 a a *ᵥ v = v →
      I.Rg.leftMul (cutMulG I.toCutPalData T R hc hw₁ hw₂) (u a) a v =
        I.Rg.leftMul (cutMulG I.toCutPalData T R hc hw₁ hw₂) v a (u a))
    (i : I.Blk) (p p' : Fin I.B) (a : I.J₀) :
    (I.mR (cutL .even) i p p' a a)ᴴ *ᵥ u a = (I.mL (cutL .even) i p p' a a)ᴴ *ᵥ u a := by
  set μ := cutMulG I.toCutPalData T R hc hw₁ hw₂
  set e := I.Rg.unitVec (cutUnitG I.toCutPalData T R hr hv₀ hv₁) a
  have hunit : ∀ v : I.Rg.Idx (.letter (cutL .even)) a a → ℂ, I.Rg.leftMul μ e a v = v := fun v =>
    I.Rg.leftMul_unit μ _ (I.hstrand R hc hr hw₁ hw₂ hv₀ hv₁).2.1 a a v
  have hpassR := leftMul_genMul_right_of I.Pp (someL (physLetterT T R)) ((physRoles T R).letter .even)
    (fun y a b => I.mR (someL (physLetterT T R) y) i p p' a b) _ _ hw₁ hw₂ _
    (fun a b => (I.hmCopy R hc i p p' a b).2.1) (u a) e
  have hmid := rightMul_adj12_mid_of I.Pp (someL (physLetterT T R)) ((physRoles T R).letter .even)
    ((physRoles T R).letter .even) (fun y a b => I.mR (someL (physLetterT T R) y) i p p' a b) _ _ hw₁ hw₂ _
    (fun y a b => I.mL (someL (physLetterT T R) y) i p p' a b) (fun a b => (I.hmCopy R hc i p p' a b).2.2) e (u a)
  have he : tagGradeSum I.Tf I.grOf (cutL .even) 1 a a *ᵥ e = e := cutUnit_grade I R hc hr hw₁ hw₂ hv₀ hv₁ a
  have hu1 : I.Rg.leftMul μ (u a) a e = u a := by rw [hcen a e he, hunit]
  have hme : tagGradeSum I.Tf I.grOf (cutL .even) 1 a a *ᵥ ((I.mR (cutL .even) i p p' a a)ᴴ *ᵥ e) =
      (I.mR (cutL .even) i p p' a a)ᴴ *ᵥ e := by
    rw [I.hmActA.adjR, mulVec_mulVec, (I.hGRm 1 i p' p a a).2, ← mulVec_mulVec, he]
  have e1 : (I.mR (cutL .even) i p p' a a)ᴴ *ᵥ u a = I.Rg.leftMul μ (u a) a ((I.mR (cutL .even) i p p' a a)ᴴ *ᵥ e) := by
    conv_lhs => rw [← hu1]
    exact hpassR.symm
  have e2 : I.Rg.leftMul μ ((I.mR (cutL .even) i p p' a a)ᴴ *ᵥ e) a (u a) =
      I.Rg.leftMul μ e a ((I.mL (cutL .even) i p p' a a)ᴴ *ᵥ u a) := hmid
  rw [e1, hcen a _ hme, e2, hunit]

section X

variable (o : Bool) (hs : RoleParity (physRoleOf T R ((physRoles T R).coupon (.split o))))
  (hs₁ : cutSigIn T R (.split o) = [(physRoles T R).letter (.odd o)])
  (hs₂ : cutSigOut T R (.split o) = [(physRoles T R).letter (.odd o), (physRoles T R).letter .even])

/-- **The right multiplication by the odd generator on an odd letter**, through the adjoint split. -/
abbrev cutOddRX (l m : I.J₀) :
    Matrix (I.Rg.Idx (.letter (cutL (.odd o))) l m) (I.Rg.Idx (.letter (cutL (.odd o))) l m) ℂ :=
  I.Rg.rightMulMat (cutActRXG I.toCutPalData T R o hs hs₁ hs₂) (u m) l

/-- **The right multiplication by the odd generator on an odd letter commutes with its left units**: the split
carries them to its first output. -/
theorem cutOddRX_comm_mL (i : I.Blk) (p p' : Fin I.B) (l m : I.J₀) :
    I.mL (cutL (.odd o)) i p p' l m * cutOddRX I R u o hs hs₁ hs₂ l m =
      cutOddRX I R u o hs hs₁ hs₂ l m * I.mL (cutL (.odd o)) i p p' l m := by
  refine I.Rg.rightMulMat_comm_of_pass _ (u m) l _ fun v => ?_
  have e := rightMul_adj12_left_of I.Pp (someL (physLetterT T R)) ((physRoles T R).letter (.odd o))
    ((physRoles T R).letter .even)
    (fun y a b => I.mL (someL (physLetterT T R) y) i p' p a b) _ _ hs₁ hs₂ _
    (fun a b => (I.hmSplit R o hs i p' p a b).1) v (u m)
  have e' : I.Rg.rightMul (cutActRXG I.toCutPalData T R o hs hs₁ hs₂) (u m) l
      ((I.mL (cutL (.odd o)) i p' p l m)ᴴ *ᵥ v) =
      (I.mL (cutL (.odd o)) i p' p l m)ᴴ *ᵥ I.Rg.rightMul (cutActRXG I.toCutPalData T R o hs hs₁ hs₂) (u m) l v := e
  rwa [(I.hmActX o).adjL] at e'

include hr hv₀ hv₁ in
/-- **The right multiplication by the odd generator on an odd letter commutes with its right units**: the split
moves them onto `A`, where the central generator turns them into left units, which the split moves back. -/
theorem cutOddRX_comm_mR
    (hcen : ∀ a v, tagGradeSum I.Tf I.grOf (cutL .even) 1 a a *ᵥ v = v →
      I.Rg.leftMul (cutMulG I.toCutPalData T R hc hw₁ hw₂) (u a) a v =
        I.Rg.leftMul (cutMulG I.toCutPalData T R hc hw₁ hw₂) v a (u a))
    (i : I.Blk) (p p' : Fin I.B) (l m : I.J₀) :
    I.mR (cutL (.odd o)) i p p' l m * cutOddRX I R u o hs hs₁ hs₂ l m =
      cutOddRX I R u o hs hs₁ hs₂ l m * I.mR (cutL (.odd o)) i p p' l m := by
  refine I.Rg.rightMulMat_comm_of_pass _ (u m) l _ fun v => ?_
  have e1 := rightMul_adj12_mid_of I.Pp (someL (physLetterT T R)) ((physRoles T R).letter (.odd o))
    ((physRoles T R).letter .even)
    (fun y a b => I.mR (someL (physLetterT T R) y) i p' p a b) _ _ hs₁ hs₂ _
    (fun y a b => I.mL (someL (physLetterT T R) y) i p' p a b) (fun a b => (I.hmSplit R o hs i p' p a b).2.2) v (u m)
  have e2 := rightMul_adj12_right_of I.Pp (someL (physLetterT T R)) ((physRoles T R).letter (.odd o))
    ((physRoles T R).letter .even)
    (fun y a b => I.mR (someL (physLetterT T R) y) i p' p a b) _ _ hs₁ hs₂ _
    (fun a b => (I.hmSplit R o hs i p' p a b).2.1) v (u m)
  have hz := cut_unit_central I R hc hr hw₁ hw₂ hv₀ hv₁ u hcen i p' p m
  have e' : I.Rg.rightMul (cutActRXG I.toCutPalData T R o hs hs₁ hs₂) (u m) l
      ((I.mR (cutL (.odd o)) i p' p l m)ᴴ *ᵥ v) =
      (I.mR (cutL (.odd o)) i p' p l m)ᴴ *ᵥ I.Rg.rightMul (cutActRXG I.toCutPalData T R o hs hs₁ hs₂) (u m) l v := by
    refine e1.trans ?_
    refine Eq.trans ?_ e2
    exact congrArg (fun w => I.Rg.rightMul (cutActRXG I.toCutPalData T R o hs hs₁ hs₂) w l v) hz.symm
  rwa [(I.hmActX o).adjR] at e'

end X

section Transport

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] {Blk : Type} {B : ℕ}

/-- **A map carried by a unitary pairing to the transposed map of another space commutes with the units carried
likewise**, when that map commutes with the units of the other space (Lemma 17.27, a pure cup has entry
`[J(a) = rev c]`): the units of the first letter of a cup are carried to the transposed opposite units of the second. -/
theorem comm_units_of_transport (C : Matrix α β ℂ) (hC : C * Cᴴ = 1) (X : Matrix α α ℂ) (X' : Matrix β β ℂ)
    (hX : X * C = C * X'ᵀ) (Lα Rα : Blk → Fin B → Fin B → Matrix α α ℂ) (Lβ Rβ : Blk → Fin B → Fin B → Matrix β β ℂ)
    (hL : ∀ i p q, Lα i p q * C = C * (Rβ i p q)ᵀ) (hR : ∀ i p q, Rα i p q * C = C * (Lβ i p q)ᵀ)
    (hX'L : ∀ i p q, Lβ i p q * X' = X' * Lβ i p q) (hX'R : ∀ i p q, Rβ i p q * X' = X' * Rβ i p q) (i : Blk)
    (p q : Fin B) : Lα i p q * X = X * Lα i p q ∧ Rα i p q * X = X * Rα i p q :=
  ⟨comm_of_transport C hC _ _ _ _ (hL i p q) hX (hX'R i p q),
    comm_of_transport C hC _ _ _ _ (hR i p q) hX (hX'L i p q)⟩

end Transport

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
