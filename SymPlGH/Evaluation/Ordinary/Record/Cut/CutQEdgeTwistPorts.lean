module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQEdgeSign
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQLineTwistPorts
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The twists of the odd generator at the edges on the ports

See Lemma 17.20.

The twist `v ⋆ u` of the odd generator `u` by an odd central element `v` squaring to minus the unit, both of the unit
grade, is central, even, of the unit grade and squares to minus the unit (`edgeTwist_laws`): these are the hypotheses
of `CutQEdgeSign`. The right twist of a central generator by a central element is its left twist
(`twistR_eq_twistL`). On an odd letter the left multiplication by an edge twist is the sum of the left block units with
the scalars `i(-1)^{u'}` at the left label (`cutLX_edge_eq`, from the right multiplication on the other odd letter
carried by the cup); so at a port it acts on the component of the controlled projector at a tag by the scalar at the
left block of the tag (`cutLX_edge_mul_comp`), and the right multiplication by the scalar at the right block
(`cutRX_edge_mul_comp`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand CodeLegs
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity)
open PlanarCounting.Statement SymPlGH.GHStatement
open Matrix
open SymPlGH.Algebra.Super (gradingOp sgn)
open scoped Matrix Kronecker

namespace Ribbon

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
  (u v : ∀ a : I.J₀, I.Rg.Idx (.letter (cutL .even)) a a → ℂ)

open scoped Notation.μC_ηC

include hr hv₀ hv₁ in
/-- **The twist of the odd generator by an odd element central on the neutral fibre squaring to minus the unit**
(Lemma 17.20: `Ψ(u)`, since `Ψ` reverses products with the sign of the parities) is central on the neutral fibre,
even and squares to minus the unit, and it is of the unit grade when the element is. -/
theorem edgeTwist_laws (hcenU : ∀ a w, tagGradeSum I.Tf I.grOf (cutL .even) 1 a a *ᵥ w = w →
      I.Rg.leftMul μC (u a) a w = I.Rg.leftMul μC w a (u a))
    (huu : ∀ a, I.Rg.leftMul μC (u a) a (u a) = I.Rg.unitVec ηC a)
    (hu : ∀ a, gradingOp (I.par _ a a) *ᵥ u a = -u a)
    (hgrU : ∀ a, tagGradeSum I.Tf I.grOf (cutL .even) 1 a a *ᵥ u a = u a)
    (hcenV : ∀ a w, tagGradeSum I.Tf I.grOf (cutL .even) 1 a a *ᵥ w = w →
      I.Rg.leftMul μC (v a) a w = I.Rg.leftMul μC w a (v a))
    (hvv : ∀ a, I.Rg.leftMul μC (v a) a (v a) = -I.Rg.unitVec ηC a)
    (hv : ∀ a, gradingOp (I.par _ a a) *ᵥ v a = -v a)
    (hgrV : ∀ a, tagGradeSum I.Tf I.grOf (cutL .even) 1 a a *ᵥ v a = v a) :
    (∀ a w, tagGradeSum I.Tf I.grOf (cutL .even) 1 a a *ᵥ w = w →
      I.Rg.leftMul μC (I.Rg.leftMul μC (v a) a (u a)) a w =
        I.Rg.leftMul μC w a (I.Rg.leftMul μC (v a) a (u a))) ∧
      (∀ a, I.Rg.leftMul μC (I.Rg.leftMul μC (v a) a (u a)) a (I.Rg.leftMul μC (v a) a (u a)) =
        -I.Rg.unitVec ηC a) ∧
      (∀ a, gradingOp (I.par _ a a) *ᵥ I.Rg.leftMul μC (v a) a (u a) = I.Rg.leftMul μC (v a) a (u a)) ∧
      ∀ a, tagGradeSum I.Tf I.grOf (cutL .even) 1 a a *ᵥ I.Rg.leftMul μC (v a) a (u a) =
        I.Rg.leftMul μC (v a) a (u a) := by
  obtain ⟨hassoc, hηL, hηR, -⟩ := I.hstrand R hc hr hw₁ hw₂ hv₀ hv₁
  refine ⟨fun a w hw => ?_, fun a => ?_, fun a => ?_, fun a => ?_⟩
  · rw [← I.Rg.leftMul_assoc μC hassoc (v a) (u a) a w, hcenU a w hw, I.Rg.leftMul_assoc μC hassoc (v a) w a (u a),
      hcenV a w hw, ← I.Rg.leftMul_assoc μC hassoc w (v a) a (u a)]
  · rw [← I.Rg.leftMul_assoc μC hassoc (v a) (u a) a, I.Rg.leftMul_assoc μC hassoc (u a) (v a) a (u a),
      hcenU a (v a) (hgrV a), ← I.Rg.leftMul_assoc μC hassoc (v a) (u a) a (u a), huu a,
      I.Rg.leftMul_unitVec_right μC ηC hηR (v a), hvv a]
  · rw [I.Rg.gradingOp_leftMul I.par I.hparMap I.hparJ μC (v a) (u a), hu a, hv a, ← neg_one_smul ℂ (v a),
      ← neg_one_smul ℂ (u a), I.Rg.leftMul_smul_left, I.Rg.leftMul_smul_right, smul_smul, neg_one_mul, neg_neg,
      one_smul]
  · rw [← hcenU a (v a) (hgrV a), ← I.Rg.leftMulMat_mulVec]
    change tagGradeSum I.Tf I.grOf (cutL .even) 1 a a *ᵥ (cutOddL I R hc hw₁ hw₂ u a a *ᵥ v a) =
      cutOddL I R hc hw₁ hw₂ u a a *ᵥ v a
    rw [mulVec_mulVec, cutOddL_comm_grade I R hc hw₁ hw₂ u hgrU 1 a a, ← mulVec_mulVec, hgrV a]

include hc hw₁ hw₂ in
/-- **The right twist of a generator central on the neutral fibre by an element of the unit grade is its left
twist.** -/
theorem twistR_eq_twistL (hcenU : ∀ a w, tagGradeSum I.Tf I.grOf (cutL .even) 1 a a *ᵥ w = w →
      I.Rg.leftMul μC (u a) a w = I.Rg.leftMul μC w a (u a))
    (s : ∀ a : I.J₀, I.Rg.Idx (.letter (cutL .even)) a a → ℂ)
    (hs : ∀ a, tagGradeSum I.Tf I.grOf (cutL .even) 1 a a *ᵥ s a = s a) :
    twistR (qActR I.toCutPalData) u s = twistL (qActL I.toCutPalData) u s := by
  have hm : mulF I.toCutPalData = μC := I.q_cut_palette_laws.mulF_eq R hc hw₁ hw₂
  funext b
  show I.Rg.rightMul (qActR I.toCutPalData (cutL .even)) (s b) b (u b) =
    I.Rg.leftMul (qActL I.toCutPalData (cutL .even)) (s b) b (u b)
  rw [qActR_even, qActL_even]
  show I.Rg.leftMul (mulF I.toCutPalData) (u b) b (s b) = _
  rw [hm]
  exact hcenU b (s b) (hs b)

section Edge

variable (φ : ∀ a : I.J₀, I.Rg.Idx (.letter (cutL .even)) a a → ℂ)
  (V : ∀ l m : I.J₀, Matrix (I.Rg.Idx (.letter (cutL .even)) l m) (I.Rg.Idx (.letter (cutL .even)) l m) ℂ)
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
    I.Rg.leftMul μC (φ a) a v = I.Rg.leftMul μC v a (φ a))
  (hφφ : ∀ a, I.Rg.leftMul μC (φ a) a (φ a) = -I.Rg.unitVec ηC a)
  (hev : ∀ a, gradingOp (I.par _ a a) *ᵥ φ a = φ a)
  (hgr : ∀ a, tagGradeSum I.Tf I.grOf (cutL .even) 1 a a *ᵥ φ a = φ a)

include hr hv₀ hv₁ hV hdiagA hinjA hrowsA hcolsA hleftA hrightA hlA hpA hgrU huu hcen hφφ hev hgr in
/-- **The right multiplication on an odd letter by an edge twist** through the generated right action at the cut is
the sum of the right block units with the scalars `i(-1)^{u'}` at the right label. -/
theorem cutRX_edge_eq (o : Bool) (l m : I.J₀) :
    cutRX I R φ o l m = ∑ i, edgeScalar I φ (fun c => I.Rg.unitVec ηC c) m i • blkUnitR I (cutL (.odd o)) i l m :=
  cutOddRX_edge_eq I R hc hr hw₁ hw₂ hv₀ hv₁ u φ V famA multA rowA colA hV hdiagA hinjA hrowsA hcolsA hleftA
    hrightA hlA hpA hgrU huu hcen hφφ hev hgr o (cutRole_parity T R (.split o) trivial) (cutSigIn_split T R o)
    (cutSigOut_split T R o)
    (fun l m => I.rightMulMat_unit_odd R hc hr hw₁ hw₂ hv₀ hv₁ o (cutRole_parity T R (.split o) trivial)
      (cutSigIn_split T R o) (cutSigOut_split T R o) l m) l m

include hr hv₀ hv₁ hV hdiagA hinjA hrowsA hcolsA hleftA hrightA hlA hpA hgrU huu hcen hφφ hev hgr in
/-- **The left multiplication on an odd letter by an edge twist** is the sum of the left block units with the scalars
`i(-1)^{u'}` at the left label: the cup carries it to the right multiplication on the other odd letter. -/
theorem cutLX_edge_eq (o : Bool) (l m : I.J₀) :
    cutLX I R φ o l m = ∑ i, edgeScalar I φ (fun c => I.Rg.unitVec ηC c) l i • blkUnitL I (cutL (.odd o)) i l m := by
  have h := fun o' => cutLX_of_cutRX I R φ (fun m i => edgeScalar I φ (fun c => I.Rg.unitVec ηC c) m i) o'
    (cutRX_edge_eq I R hc hr hw₁ hw₂ hv₀ hv₁ u φ V famA multA rowA colA hV hdiagA hinjA hrowsA hcolsA hleftA hrightA
      hlA hpA hgrU huu hcen hφφ hev hgr o') l m
  cases o
  · exact h true
  · exact h false

include hc hr hw₁ hw₂ hv₀ hv₁ in
/-- **The right generator twisted at an edge on an odd letter** is the right multiplication by the generator after
that by the twist, the generator being central on the neutral fibre and the twist of the unit grade. -/
theorem rightMulMat_edgeTwist_X (hcenU : ∀ a w, tagGradeSum I.Tf I.grOf (cutL .even) 1 a a *ᵥ w = w →
      I.Rg.leftMul μC (u a) a w = I.Rg.leftMul μC w a (u a))
    (hφ : ∀ a, tagGradeSum I.Tf I.grOf (cutL .even) 1 a a *ᵥ φ a = φ a) (o : Bool) (a c : I.J₀) :
    I.Rg.rightMulMat (qActR I.toCutPalData (cutL (.odd o))) (twistR (qActR I.toCutPalData) u φ c) a =
      cutRX I R u o a c * cutRX I R φ o a c := by
  rw [twistR_eq_twistL I R hc hw₁ hw₂ u hcenU φ hφ]
  exact rightMulMat_twistL_X I R hc hr hw₁ hw₂ hv₀ hv₁ u φ o a c

end Edge

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
