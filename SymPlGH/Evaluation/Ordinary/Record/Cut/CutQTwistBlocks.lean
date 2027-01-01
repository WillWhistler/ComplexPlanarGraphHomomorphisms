module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQLineSignPorts
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQLineTwistPorts
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQEdgeTwistPorts
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QBitRoles
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The twists of the odd generator on the components of the controlled projectors at the cut

See Lemma 17.27.

A twisted generator is the untwisted one multiplied by the left or right multiplication `S` by the twist. When a matrix
`C` commutes with the untwisted generator and `S` acts on it from the right as a scalar `κ`, the untwisted generator
times `C` is `κ⁻¹` times `C` times the twisted generator (`twist_block_left`, `twist_block_right`). At the cut the
components of the controlled projectors commute with the block units (`hRQm`); a sum of block units with coefficients
acts on a component as the coefficient at the block of its tag (`comp_mul_sumL`, `comp_mul_sumR`), and on the tags of
`A` as the coefficient at the left block, with which it commutes when it is the left multiplication by a central
element of the unit grade (`tag_mul_central`). The scalars of the laws are the inverses of the signs of the bits
(`iPow_qLineExp_inv`, `iPow_qEdgeExp_succ`).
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

section Algebra

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **A twist on the left of the untwisted generator** (`Tw = S * U`): when `C` commutes with `U` and `S` acts on `C`
from the right as `κ ≠ 0`, `U * C` is `κ⁻¹` times `C * Tw`. -/
theorem twist_block_left (U C S : Matrix ι ι ℂ) (κ : ℂ) (hκ : κ ≠ 0) (hUC : U * C = C * U)
    (hCS : C * S = κ • C) : U * C = κ⁻¹ • (C * (S * U)) := by
  rw [← Matrix.mul_assoc, hCS, Matrix.smul_mul, ← hUC, smul_smul, inv_mul_cancel₀ hκ, one_smul]

/-- **A twist on the right of the untwisted generator** (`Tw = U * S`): when `C` commutes with `U` and `S` acts on `C`
from the right as `κ ≠ 0`, `U * C` is `κ⁻¹` times `C * Tw`. -/
theorem twist_block_right (U C S : Matrix ι ι ℂ) (κ : ℂ) (hκ : κ ≠ 0) (hUC : U * C = C * U)
    (hCS : C * S = κ • C) : U * C = κ⁻¹ • (C * (U * S)) := by
  rw [← Matrix.mul_assoc, ← hUC, Matrix.mul_assoc, hCS, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hκ, one_smul]

end Algebra

/-- The scalar of a line law is the inverse of the sign of its bit. -/
theorem iPow_qLineExp_inv (v : Fin 2) : iPow (qLineExp v) = ((-1 : ℂ) ^ v.val)⁻¹ := by
  fin_cases v <;> simp [iPow, qLineExp, f4]

/-- The scalar of an edge law at the bit after `v` is the inverse of `i (-1)^v`. -/
theorem iPow_qEdgeExp_succ (v : Fin 2) : iPow (qEdgeExp (v + 1)) = (Complex.I * (-1 : ℂ) ^ v.val)⁻¹ := by
  fin_cases v <;> simp [iPow, qEdgeExp, f4]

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

/-- **A sum of the left block units of an odd letter commutes with the components of the controlled projector.** -/
theorem comp_comm_sumL (o : Bool) (c : I.Blk → ℂ) (v : Fin I.D) (l m : I.J₀) :
    codeCompOf I.C ⟨I.RQ (compiledLetterIdx Lf.period (.odd o)), I.toCutPalData.RQ_memB _⟩ l m (I.e v) *
        (∑ k, c k • blkUnitL I (cutL (.odd o)) k l m) =
      (∑ k, c k • blkUnitL I (cutL (.odd o)) k l m) *
        codeCompOf I.C ⟨I.RQ (compiledLetterIdx Lf.period (.odd o)), I.toCutPalData.RQ_memB _⟩ l m (I.e v) := by
  rw [Matrix.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, blkUnitL, Matrix.mul_sum, Finset.sum_mul]
  refine congrArg (HSMul.hSMul _) ?_
  exact Finset.sum_congr rfl fun p _ => (I.hRQm (.odd o) (Or.inr ⟨o, rfl⟩) v k p p l m).1

/-- **A sum of the right block units of an odd letter commutes with the components of the controlled projector.** -/
theorem comp_comm_sumR (o : Bool) (c : I.Blk → ℂ) (v : Fin I.D) (l m : I.J₀) :
    codeCompOf I.C ⟨I.RQ (compiledLetterIdx Lf.period (.odd o)), I.toCutPalData.RQ_memB _⟩ l m (I.e v) *
        (∑ k, c k • blkUnitR I (cutL (.odd o)) k l m) =
      (∑ k, c k • blkUnitR I (cutL (.odd o)) k l m) *
        codeCompOf I.C ⟨I.RQ (compiledLetterIdx Lf.period (.odd o)), I.toCutPalData.RQ_memB _⟩ l m (I.e v) := by
  rw [Matrix.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, blkUnitR, Matrix.mul_sum, Finset.sum_mul]
  refine congrArg (HSMul.hSMul _) ?_
  exact Finset.sum_congr rfl fun p _ => (I.hRQm (.odd o) (Or.inr ⟨o, rfl⟩) v k p p l m).2

/-- **A sum of the left block units acts on the right of a component as the coefficient at the left block of its
tag.** -/
theorem comp_mul_sumL (o : Bool) (c : I.Blk → ℂ) (v : Fin I.D) (l m : I.J₀) :
    codeCompOf I.C ⟨I.RQ (compiledLetterIdx Lf.period (.odd o)), I.toCutPalData.RQ_memB _⟩ l m (I.e v) *
        (∑ k, c k • blkUnitL I (cutL (.odd o)) k l m) =
      c (I.blkXv o v).1 •
        codeCompOf I.C ⟨I.RQ (compiledLetterIdx Lf.period (.odd o)), I.toCutPalData.RQ_memB _⟩ l m (I.e v) := by
  rw [comp_comm_sumL]
  exact sum_blkUnitL_mul_comp I o c v l m

/-- **A sum of the right block units acts on the right of a component as the coefficient at the right block of its
tag.** -/
theorem comp_mul_sumR (o : Bool) (c : I.Blk → ℂ) (v : Fin I.D) (l m : I.J₀) :
    codeCompOf I.C ⟨I.RQ (compiledLetterIdx Lf.period (.odd o)), I.toCutPalData.RQ_memB _⟩ l m (I.e v) *
        (∑ k, c k • blkUnitR I (cutL (.odd o)) k l m) =
      c (I.blkXv o v).2 •
        codeCompOf I.C ⟨I.RQ (compiledLetterIdx Lf.period (.odd o)), I.toCutPalData.RQ_memB _⟩ l m (I.e v) := by
  rw [comp_comm_sumR]
  exact sum_blkUnitR_mul_comp I o c v l m

variable {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))
  (hc : RoleParity (physRoleOf T R ((physRoles T R).coupon .copy)))
  (hr : RoleParity (physRoleOf T R ((physRoles T R).coupon .root)))
  (hw₁ : cutSigIn T R .copy = [(physRoles T R).letter .even])
  (hw₂ : cutSigOut T R .copy = [(physRoles T R).letter .even, (physRoles T R).letter .even])
  (hv₀ : cutSigIn T R .root = []) (hv₁ : cutSigOut T R .root = [(physRoles T R).letter .even])

include hr hv₀ hv₁ in
/-- **The left multiplication by an element central on the neutral fibre of the unit grade acts on the right of a tag
of `A` as the coefficient at the left block of the tag** when it is a sum of the left block units with coefficients. -/
theorem tag_mul_central (s : ∀ a : I.J₀, I.Rg.Idx (.letter (cutL .even)) a a → ℂ)
    (hcen : ∀ a v, tagGradeSum I.Tf I.grOf (cutL .even) 1 a a *ᵥ v = v →
      I.Rg.leftMul (cutMulG I.toCutPalData T R hc hw₁ hw₂) (s a) a v =
        I.Rg.leftMul (cutMulG I.toCutPalData T R hc hw₁ hw₂) v a (s a))
    (hgr : ∀ a, tagGradeSum I.Tf I.grOf (cutL .even) 1 a a *ᵥ s a = s a) (c : I.J₀ → I.Blk → ℂ)
    (hS : ∀ a b, cutOddL I R hc hw₁ hw₂ s a b = ∑ i, c a i • blkUnitL I (cutL .even) i a b)
    (g : I.Gy (cutL .even)) (a b : I.J₀) :
    I.Tf (cutL .even) g a b * cutOddL I R hc hw₁ hw₂ s a b = c a (I.blkOf g).1 • I.Tf (cutL .even) g a b := by
  rw [← cutOddL_comm_tag I R hc hr hw₁ hw₂ hv₀ hv₁ s hcen hgr g a b, hS]
  exact sum_blkUnitL_mul_tag I (c a) g a b

/-- The scalar of a line law is the sign of its bit. -/
theorem iPow_qLineExp_sign (v : Fin 2) : iPow (qLineExp v) = (-1 : ℂ) ^ v.val := by
  fin_cases v <;> simp [iPow, qLineExp, f4]

section Ports

open scoped Notation.μC_ηC

variable (u : ∀ a : I.J₀, I.Rg.Idx (.letter (cutL .even)) a a → ℂ)

include hc hr hw₁ hw₂ hv₀ hv₁ in
/-- **The components of the controlled projector of an odd letter commute with the left multiplication by the odd
generator** (the laws of `hqueer`). -/
theorem queer_comp_commL (hU : queerLawsAt I.toCutPalData T I.Rg I.Pp I.C I.e I.par I.Tf I.grOf I.lineR u)
    (o : Bool) (v : Fin I.D) (a b : I.J₀) :
    codeCompOf I.C ⟨I.RQ (compiledLetterIdx Lf.period (.odd o)), I.toCutPalData.RQ_memB _⟩ a b (I.e v) *
        cutLX I R u o a b =
      cutLX I R u o a b *
        codeCompOf I.C ⟨I.RQ (compiledLetterIdx Lf.period (.odd o)), I.toCutPalData.RQ_memB _⟩ a b (I.e v) :=
  ((hU.1 R hc hr hw₁ hw₂ hv₀ hv₁ a).2.2.2.2.2.2 o (cutRole_parity T R (.split o) trivial) (cutSigIn_split T R o)
    (cutSigOut_split T R o) (cutRole_parity T R (.cup o) trivial) (cutRole_parity T R (.cap (!o)) trivial)
    (cutSigIn_cup T R o) (cutSigOut_cup T R o) (cutSigIn_cap_not T R o) (cutSigOut_cap T R (!o)) b v).1

include hc hr hw₁ hw₂ hv₀ hv₁ in
/-- **The components of the controlled projector of an odd letter commute with the right multiplication by the odd
generator** (the laws of `hqueer`). -/
theorem queer_comp_commR (hU : queerLawsAt I.toCutPalData T I.Rg I.Pp I.C I.e I.par I.Tf I.grOf I.lineR u)
    (o : Bool) (v : Fin I.D) (a c : I.J₀) :
    codeCompOf I.C ⟨I.RQ (compiledLetterIdx Lf.period (.odd o)), I.toCutPalData.RQ_memB _⟩ a c (I.e v) *
        cutRX I R u o a c =
      cutRX I R u o a c *
        codeCompOf I.C ⟨I.RQ (compiledLetterIdx Lf.period (.odd o)), I.toCutPalData.RQ_memB _⟩ a c (I.e v) :=
  ((hU.1 R hc hr hw₁ hw₂ hv₀ hv₁ c).2.2.2.2.2.2 o (cutRole_parity T R (.split o) trivial) (cutSigIn_split T R o)
    (cutSigOut_split T R o) (cutRole_parity T R (.cup o) trivial) (cutRole_parity T R (.cap (!o)) trivial)
    (cutSigIn_cup T R o) (cutSigOut_cup T R o) (cutSigIn_cap_not T R o) (cutSigOut_cap T R (!o)) a v).2.1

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
  (huu : ∀ a, I.Rg.leftMul (cutMulG I.toCutPalData T R hc hw₁ hw₂) (u a) a (u a) =
    I.Rg.unitVec (cutUnitG I.toCutPalData T R hr hv₀ hv₁) a)
  (hcenU : ∀ a w, tagGradeSum I.Tf I.grOf (cutL .even) 1 a a *ᵥ w = w →
    I.Rg.leftMul (cutMulG I.toCutPalData T R hc hw₁ hw₂) (u a) a w =
      I.Rg.leftMul (cutMulG I.toCutPalData T R hc hw₁ hw₂) w a (u a))

include hr hv₀ hv₁ hV hdiagA hinjA hrowsA hcolsA hleftA hrightA hlA hpA hgrU huu in
/-- **The left multiplication on an odd letter by a central even involution of the unit grade** is the sum of the
left block units with the signs of its bits at the left label: the cup carries it to the right multiplication on the
other odd letter (`cutLX_of_cutRX`, `cutOddRX_central_eq`). -/
theorem cutLX_central_eq (s : ∀ a : I.J₀, I.Rg.Idx (.letter (cutL .even)) a a → ℂ)
    (hcen : ∀ a v, tagGradeSum I.Tf I.grOf (cutL .even) 1 a a *ᵥ v = v →
      I.Rg.leftMul (cutMulG I.toCutPalData T R hc hw₁ hw₂) (s a) a v =
        I.Rg.leftMul (cutMulG I.toCutPalData T R hc hw₁ hw₂) v a (s a))
    (hss : ∀ a, I.Rg.leftMul (cutMulG I.toCutPalData T R hc hw₁ hw₂) (s a) a (s a) =
      I.Rg.unitVec (cutUnitG I.toCutPalData T R hr hv₀ hv₁) a)
    (hev : ∀ a, gradingOp (I.par _ a a) *ᵥ s a = s a)
    (hgr : ∀ a, tagGradeSum I.Tf I.grOf (cutL .even) 1 a a *ᵥ s a = s a) (o : Bool) (l m : I.J₀) :
    cutLX I R s o l m = ∑ i, ((-1 : ℂ) ^ (I.blockBit (fun c => I.Rg.unitVec ηC c) s l i).val) •
      blkUnitL I (cutL (.odd o)) i l m := by
  have hRX : ∀ o' l m, cutRX I R s o' l m = ∑ i, ((-1 : ℂ) ^ (I.blockBit (fun c => I.Rg.unitVec ηC c) s m i).val) •
      blkUnitR I (cutL (.odd o')) i l m := fun o' l m =>
    cutOddRX_central_eq I R hc hr hw₁ hw₂ hv₀ hv₁ u s V famA multA rowA colA hV hdiagA hinjA hrowsA hcolsA hleftA
      hrightA hlA hpA hgrU huu hcen hss hev hgr o' (cutRole_parity T R (.split o') trivial) (cutSigIn_split T R o')
      (cutSigOut_split T R o')
      (fun l m => I.rightMulMat_unit_odd R hc hr hw₁ hw₂ hv₀ hv₁ o' (cutRole_parity T R (.split o') trivial)
        (cutSigIn_split T R o') (cutSigOut_split T R o') l m) l m
  cases o
  · exact cutLX_of_cutRX I R s _ true (hRX true) l m
  · exact cutLX_of_cutRX I R s _ false (hRX false) l m

include hr hv₀ hv₁ hV hdiagA hinjA hrowsA hcolsA hleftA hrightA hlA hpA hgrU huu hcenU in
/-- **The block identity of a line twist on `A`** (Section 17): on a tag the untwisted left generator is the
sign of the bit of the twist at the left block of the tag times the tag after the twisted generator. -/
theorem twistBlk_A (s : ∀ a : I.J₀, I.Rg.Idx (.letter (cutL .even)) a a → ℂ)
    (hcen : ∀ a v, tagGradeSum I.Tf I.grOf (cutL .even) 1 a a *ᵥ v = v →
      I.Rg.leftMul (cutMulG I.toCutPalData T R hc hw₁ hw₂) (s a) a v =
        I.Rg.leftMul (cutMulG I.toCutPalData T R hc hw₁ hw₂) v a (s a))
    (hss : ∀ a, I.Rg.leftMul (cutMulG I.toCutPalData T R hc hw₁ hw₂) (s a) a (s a) =
      I.Rg.unitVec (cutUnitG I.toCutPalData T R hr hv₀ hv₁) a)
    (hev : ∀ a, gradingOp (I.par _ a a) *ᵥ s a = s a)
    (hgr : ∀ a, tagGradeSum I.Tf I.grOf (cutL .even) 1 a a *ᵥ s a = s a) (g : I.Gy (cutL .even)) (a b : I.J₀) :
    cutOddL I R hc hw₁ hw₂ u a b * I.Tf (cutL .even) g a b =
      iPow (qLineExp (I.blockBit (fun c => I.Rg.unitVec ηC c) s a (I.blkOf g).1)) •
        (I.Tf (cutL .even) g a b * (cutOddL I R hc hw₁ hw₂ s a b * cutOddL I R hc hw₁ hw₂ u a b)) := by
  have hS := fun a b => cutOddL_central_eq I R hc hr hw₁ hw₂ hv₀ hv₁ u s V famA multA rowA colA hV hdiagA hinjA
    hrowsA hcolsA hleftA hrightA hlA hpA hgrU huu hcen hss hev hgr a b
  rw [iPow_qLineExp_inv]
  exact twist_block_left _ _ _ _ (pow_ne_zero _ (by norm_num))
    (cutOddL_comm_tag I R hc hr hw₁ hw₂ hv₀ hv₁ u hcenU hgrU g a b)
    (tag_mul_central I R hc hr hw₁ hw₂ hv₀ hv₁ s hcen hgr _ hS g a b)

include hr hv₀ hv₁ hV hdiagA hinjA hrowsA hcolsA hleftA hrightA hlA hpA hgrU huu in
/-- **The block identity of a line twist at a left port of an odd letter** (Section 17): on the component of
the controlled projector at a tag the untwisted left generator is the sign of the bit of the twist at the left label
and the left block of the tag times the component after the twisted generator. -/
theorem twistBlk_XL (hU : queerLawsAt I.toCutPalData T I.Rg I.Pp I.C I.e I.par I.Tf I.grOf I.lineR u)
    (s : ∀ a : I.J₀, I.Rg.Idx (.letter (cutL .even)) a a → ℂ)
    (hcen : ∀ a v, tagGradeSum I.Tf I.grOf (cutL .even) 1 a a *ᵥ v = v →
      I.Rg.leftMul (cutMulG I.toCutPalData T R hc hw₁ hw₂) (s a) a v =
        I.Rg.leftMul (cutMulG I.toCutPalData T R hc hw₁ hw₂) v a (s a))
    (hss : ∀ a, I.Rg.leftMul (cutMulG I.toCutPalData T R hc hw₁ hw₂) (s a) a (s a) =
      I.Rg.unitVec (cutUnitG I.toCutPalData T R hr hv₀ hv₁) a)
    (hev : ∀ a, gradingOp (I.par _ a a) *ᵥ s a = s a)
    (hgr : ∀ a, tagGradeSum I.Tf I.grOf (cutL .even) 1 a a *ᵥ s a = s a) (o : Bool) (v : Fin I.D) (a b : I.J₀) :
    cutLX I R u o a b *
        codeCompOf I.C ⟨I.RQ (compiledLetterIdx Lf.period (.odd o)), I.toCutPalData.RQ_memB _⟩ a b (I.e v) =
      iPow (qLineExp (I.blockBit (fun c => I.Rg.unitVec ηC c) s a (I.blkXv o v).1)) •
        (codeCompOf I.C ⟨I.RQ (compiledLetterIdx Lf.period (.odd o)), I.toCutPalData.RQ_memB _⟩ a b (I.e v) *
          (cutLX I R s o a b * cutLX I R u o a b)) := by
  rw [iPow_qLineExp_inv]
  refine twist_block_left _ _ _ _ (pow_ne_zero _ (by norm_num))
    (queer_comp_commL I R hc hr hw₁ hw₂ hv₀ hv₁ u hU o v a b).symm ?_
  rw [cutLX_central_eq I R hc hr hw₁ hw₂ hv₀ hv₁ u V famA multA rowA colA hV hdiagA hinjA hrowsA hcolsA hleftA
    hrightA hlA hpA hgrU huu s hcen hss hev hgr o a b]
  exact comp_mul_sumL I o _ v a b

include hr hv₀ hv₁ hV hdiagA hinjA hrowsA hcolsA hleftA hrightA hlA hpA hgrU huu in
/-- The right multiplication on an odd letter by a central even involution of the unit grade acts on the component of
the controlled projector at a tag, on either side, as the sign of its bit at the right label and the right block. -/
theorem cutRX_central_comp (s : ∀ a : I.J₀, I.Rg.Idx (.letter (cutL .even)) a a → ℂ)
    (hcen : ∀ a v, tagGradeSum I.Tf I.grOf (cutL .even) 1 a a *ᵥ v = v →
      I.Rg.leftMul (cutMulG I.toCutPalData T R hc hw₁ hw₂) (s a) a v =
        I.Rg.leftMul (cutMulG I.toCutPalData T R hc hw₁ hw₂) v a (s a))
    (hss : ∀ a, I.Rg.leftMul (cutMulG I.toCutPalData T R hc hw₁ hw₂) (s a) a (s a) =
      I.Rg.unitVec (cutUnitG I.toCutPalData T R hr hv₀ hv₁) a)
    (hev : ∀ a, gradingOp (I.par _ a a) *ᵥ s a = s a)
    (hgr : ∀ a, tagGradeSum I.Tf I.grOf (cutL .even) 1 a a *ᵥ s a = s a) (o : Bool) (v : Fin I.D) (a c : I.J₀) :
    codeCompOf I.C ⟨I.RQ (compiledLetterIdx Lf.period (.odd o)), I.toCutPalData.RQ_memB _⟩ a c (I.e v) *
        cutRX I R s o a c =
      ((-1 : ℂ) ^ (I.blockBit (fun c => I.Rg.unitVec ηC c) s c (I.blkXv o v).2).val) •
        codeCompOf I.C ⟨I.RQ (compiledLetterIdx Lf.period (.odd o)), I.toCutPalData.RQ_memB _⟩ a c (I.e v) ∧
    cutRX I R s o a c *
        codeCompOf I.C ⟨I.RQ (compiledLetterIdx Lf.period (.odd o)), I.toCutPalData.RQ_memB _⟩ a c (I.e v) =
      ((-1 : ℂ) ^ (I.blockBit (fun c => I.Rg.unitVec ηC c) s c (I.blkXv o v).2).val) •
        codeCompOf I.C ⟨I.RQ (compiledLetterIdx Lf.period (.odd o)), I.toCutPalData.RQ_memB _⟩ a c (I.e v) := by
  have h := cutOddRX_central_eq I R hc hr hw₁ hw₂ hv₀ hv₁ u s V famA multA rowA colA hV hdiagA hinjA hrowsA hcolsA
    hleftA hrightA hlA hpA hgrU huu hcen hss hev hgr o (cutRole_parity T R (.split o) trivial) (cutSigIn_split T R o)
    (cutSigOut_split T R o)
    (fun l m => I.rightMulMat_unit_odd R hc hr hw₁ hw₂ hv₀ hv₁ o (cutRole_parity T R (.split o) trivial)
      (cutSigIn_split T R o) (cutSigOut_split T R o) l m) a c
  rw [show cutRX I R s o a c = _ from h]
  exact ⟨comp_mul_sumR I o _ v a c, sum_blkUnitR_mul_comp I o _ v a c⟩

include hr hv₀ hv₁ hV hdiagA hinjA hrowsA hcolsA hleftA hrightA hlA hpA hgrU huu in
/-- **The block identity of a line twist at a right output port of an odd letter** (Section 17): on the component of
the controlled projector at a tag the untwisted right generator is the sign of the bit of the twist at the right label
and the right block of the tag times the component after the twisted generator. -/
theorem twistBlk_XR (hU : queerLawsAt I.toCutPalData T I.Rg I.Pp I.C I.e I.par I.Tf I.grOf I.lineR u)
    (s : ∀ a : I.J₀, I.Rg.Idx (.letter (cutL .even)) a a → ℂ)
    (hcen : ∀ a v, tagGradeSum I.Tf I.grOf (cutL .even) 1 a a *ᵥ v = v →
      I.Rg.leftMul (cutMulG I.toCutPalData T R hc hw₁ hw₂) (s a) a v =
        I.Rg.leftMul (cutMulG I.toCutPalData T R hc hw₁ hw₂) v a (s a))
    (hss : ∀ a, I.Rg.leftMul (cutMulG I.toCutPalData T R hc hw₁ hw₂) (s a) a (s a) =
      I.Rg.unitVec (cutUnitG I.toCutPalData T R hr hv₀ hv₁) a)
    (hev : ∀ a, gradingOp (I.par _ a a) *ᵥ s a = s a)
    (hgr : ∀ a, tagGradeSum I.Tf I.grOf (cutL .even) 1 a a *ᵥ s a = s a) (o : Bool) (v : Fin I.D) (a c : I.J₀) :
    cutRX I R u o a c *
        codeCompOf I.C ⟨I.RQ (compiledLetterIdx Lf.period (.odd o)), I.toCutPalData.RQ_memB _⟩ a c (I.e v) =
      iPow (qLineExp (I.blockBit (fun c => I.Rg.unitVec ηC c) s c (I.blkXv o v).2)) •
        (codeCompOf I.C ⟨I.RQ (compiledLetterIdx Lf.period (.odd o)), I.toCutPalData.RQ_memB _⟩ a c (I.e v) *
          (cutRX I R u o a c * cutRX I R s o a c)) := by
  rw [iPow_qLineExp_inv]
  exact twist_block_right _ _ _ _ (pow_ne_zero _ (by norm_num))
    (queer_comp_commR I R hc hr hw₁ hw₂ hv₀ hv₁ u hU o v a c).symm
    (cutRX_central_comp I R hc hr hw₁ hw₂ hv₀ hv₁ u V famA multA rowA colA hV hdiagA hinjA hrowsA hcolsA hleftA
      hrightA hlA hpA hgrU huu s hcen hss hev hgr o v a c).1

include hr hv₀ hv₁ hV hdiagA hinjA hrowsA hcolsA hleftA hrightA hlA hpA hgrU huu in
/-- **The block identity of a line twist at a right input port of an odd letter** (Section 17): on the
component of the controlled projector at a tag the twisted right generator is the sign of the bit of the twist at the
right label and the right block of the tag times the untwisted one. -/
theorem twistBlk_XRin (hU : queerLawsAt I.toCutPalData T I.Rg I.Pp I.C I.e I.par I.Tf I.grOf I.lineR u)
    (s : ∀ a : I.J₀, I.Rg.Idx (.letter (cutL .even)) a a → ℂ)
    (hcen : ∀ a v, tagGradeSum I.Tf I.grOf (cutL .even) 1 a a *ᵥ v = v →
      I.Rg.leftMul (cutMulG I.toCutPalData T R hc hw₁ hw₂) (s a) a v =
        I.Rg.leftMul (cutMulG I.toCutPalData T R hc hw₁ hw₂) v a (s a))
    (hss : ∀ a, I.Rg.leftMul (cutMulG I.toCutPalData T R hc hw₁ hw₂) (s a) a (s a) =
      I.Rg.unitVec (cutUnitG I.toCutPalData T R hr hv₀ hv₁) a)
    (hev : ∀ a, gradingOp (I.par _ a a) *ᵥ s a = s a)
    (hgr : ∀ a, tagGradeSum I.Tf I.grOf (cutL .even) 1 a a *ᵥ s a = s a) (o : Bool) (v : Fin I.D) (a c : I.J₀) :
    cutRX I R u o a c * cutRX I R s o a c *
        codeCompOf I.C ⟨I.RQ (compiledLetterIdx Lf.period (.odd o)), I.toCutPalData.RQ_memB _⟩ a c (I.e v) =
      iPow (qLineExp (I.blockBit (fun c => I.Rg.unitVec ηC c) s c (I.blkXv o v).2)) •
        (codeCompOf I.C ⟨I.RQ (compiledLetterIdx Lf.period (.odd o)), I.toCutPalData.RQ_memB _⟩ a c (I.e v) *
          cutRX I R u o a c) := by
  rw [Matrix.mul_assoc, (cutRX_central_comp I R hc hr hw₁ hw₂ hv₀ hv₁ u V famA multA rowA colA hV hdiagA hinjA
    hrowsA hcolsA hleftA hrightA hlA hpA hgrU huu s hcen hss hev hgr o v a c).2, Matrix.mul_smul,
    ← queer_comp_commR I R hc hr hw₁ hw₂ hv₀ hv₁ u hU o v a c, iPow_qLineExp_sign]

include hr hv₀ hv₁ hV hdiagA hinjA hrowsA hcolsA hleftA hrightA hlA hpA hgrU huu in
/-- **The block identity of an edge twist at the left output port** (Lemma 17.20): on the component of the
controlled projector at a tag the untwisted left generator is the inverse of the scalar `i(-1)^{u'}` of the twist at
the left label and the left block of the tag times the component after the twisted generator. -/
theorem twistBlk_EL (hU : queerLawsAt I.toCutPalData T I.Rg I.Pp I.C I.e I.par I.Tf I.grOf I.lineR u)
    (φ : ∀ a : I.J₀, I.Rg.Idx (.letter (cutL .even)) a a → ℂ)
    (hcen : ∀ a v, tagGradeSum I.Tf I.grOf (cutL .even) 1 a a *ᵥ v = v →
      I.Rg.leftMul (cutMulG I.toCutPalData T R hc hw₁ hw₂) (φ a) a v =
        I.Rg.leftMul (cutMulG I.toCutPalData T R hc hw₁ hw₂) v a (φ a))
    (hφφ : ∀ a, I.Rg.leftMul (cutMulG I.toCutPalData T R hc hw₁ hw₂) (φ a) a (φ a) =
      -I.Rg.unitVec (cutUnitG I.toCutPalData T R hr hv₀ hv₁) a)
    (hev : ∀ a, gradingOp (I.par _ a a) *ᵥ φ a = φ a)
    (hgr : ∀ a, tagGradeSum I.Tf I.grOf (cutL .even) 1 a a *ᵥ φ a = φ a) (o : Bool) (v : Fin I.D) (a b : I.J₀) :
    cutLX I R u o a b *
        codeCompOf I.C ⟨I.RQ (compiledLetterIdx Lf.period (.odd o)), I.toCutPalData.RQ_memB _⟩ a b (I.e v) =
      iPow (qEdgeExp (I.edgeBit (fun c => I.Rg.unitVec ηC c) φ a (I.blkXv o v).1 + 1)) •
        (codeCompOf I.C ⟨I.RQ (compiledLetterIdx Lf.period (.odd o)), I.toCutPalData.RQ_memB _⟩ a b (I.e v) *
          (cutLX I R φ o a b * cutLX I R u o a b)) := by
  rw [iPow_qEdgeExp_succ]
  refine twist_block_left _ _ _ _ (mul_ne_zero Complex.I_ne_zero (pow_ne_zero _ (by norm_num)))
    (queer_comp_commL I R hc hr hw₁ hw₂ hv₀ hv₁ u hU o v a b).symm ?_
  rw [cutLX_edge_eq I R hc hr hw₁ hw₂ hv₀ hv₁ u φ V famA multA rowA colA hV hdiagA hinjA hrowsA hcolsA hleftA hrightA
    hlA hpA hgrU huu hcen hφφ hev hgr o a b]
  exact comp_mul_sumL I o _ v a b

include hr hv₀ hv₁ hV hdiagA hinjA hrowsA hcolsA hleftA hrightA hlA hpA hgrU huu in
/-- **The block identity of an edge twist at the right output port** (Lemma 17.20): on the component of the
controlled projector at a tag the untwisted right generator is the inverse of the scalar `i(-1)^{v'}` of the twist at
the right label and the right block of the tag times the component after the twisted generator. -/
theorem twistBlk_ER (hU : queerLawsAt I.toCutPalData T I.Rg I.Pp I.C I.e I.par I.Tf I.grOf I.lineR u)
    (φ : ∀ a : I.J₀, I.Rg.Idx (.letter (cutL .even)) a a → ℂ)
    (hcen : ∀ a v, tagGradeSum I.Tf I.grOf (cutL .even) 1 a a *ᵥ v = v →
      I.Rg.leftMul (cutMulG I.toCutPalData T R hc hw₁ hw₂) (φ a) a v =
        I.Rg.leftMul (cutMulG I.toCutPalData T R hc hw₁ hw₂) v a (φ a))
    (hφφ : ∀ a, I.Rg.leftMul (cutMulG I.toCutPalData T R hc hw₁ hw₂) (φ a) a (φ a) =
      -I.Rg.unitVec (cutUnitG I.toCutPalData T R hr hv₀ hv₁) a)
    (hev : ∀ a, gradingOp (I.par _ a a) *ᵥ φ a = φ a)
    (hgr : ∀ a, tagGradeSum I.Tf I.grOf (cutL .even) 1 a a *ᵥ φ a = φ a) (o : Bool) (v : Fin I.D) (a c : I.J₀) :
    cutRX I R u o a c *
        codeCompOf I.C ⟨I.RQ (compiledLetterIdx Lf.period (.odd o)), I.toCutPalData.RQ_memB _⟩ a c (I.e v) =
      iPow (qEdgeExp (I.edgeBit (fun c => I.Rg.unitVec ηC c) φ c (I.blkXv o v).2 + 1)) •
        (codeCompOf I.C ⟨I.RQ (compiledLetterIdx Lf.period (.odd o)), I.toCutPalData.RQ_memB _⟩ a c (I.e v) *
          (cutRX I R u o a c * cutRX I R φ o a c)) := by
  rw [iPow_qEdgeExp_succ]
  refine twist_block_right _ _ _ _ (mul_ne_zero Complex.I_ne_zero (pow_ne_zero _ (by norm_num)))
    (queer_comp_commR I R hc hr hw₁ hw₂ hv₀ hv₁ u hU o v a c).symm ?_
  rw [cutRX_edge_eq I R hc hr hw₁ hw₂ hv₀ hv₁ u φ V famA multA rowA colA hV hdiagA hinjA hrowsA hcolsA hleftA hrightA
    hlA hpA hgrU huu hcen hφφ hev hgr o a c]
  exact comp_mul_sumR I o _ v a c


section Gens

/-- `A` carries the odd generator. -/
theorem cutL_even_mem_qCarrier : (cutL .even : PLetter Lf.period) ∈ qCarrier := Finset.mem_insert_self _ _

/-- The odd letters carry the odd generator. -/
theorem cutL_odd_mem_qCarrier (o : Bool) : (cutL (.odd o) : PLetter Lf.period) ∈ qCarrier := by
  cases o
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)

/-- **The left generator of an element on `A`** is its left multiplication. -/
theorem oddGenL_A (x : ∀ a : I.J₀, I.Rg.Idx (.letter (cutL .even)) a a → ℂ) (a b : I.J₀) :
    oddGenL (· ∈ qCarrier) (qActL I.toCutPalData) x (cutL .even) () 0 0 a b = cutOddL I R hc hw₁ hw₂ x a b := by
  show (if cutL .even ∈ qCarrier then I.Rg.leftMulMat (qActL I.toCutPalData (cutL .even)) (x a) b else 1) = _
  rw [ite_eq_left cutL_even_mem_qCarrier, qActL_even, I.q_cut_palette_laws.mulF_eq R hc hw₁ hw₂]
  rfl

/-- **The left generator of an element on an odd letter** is its left multiplication through the generated left
action. -/
theorem oddGenL_X (x : ∀ a : I.J₀, I.Rg.Idx (.letter (cutL .even)) a a → ℂ) (o : Bool) (a b : I.J₀) :
    oddGenL (· ∈ qCarrier) (qActL I.toCutPalData) x (cutL (.odd o)) () 0 0 a b = cutLX I R x o a b := by
  show (if cutL (.odd o) ∈ qCarrier then I.Rg.leftMulMat (qActL I.toCutPalData (cutL (.odd o))) (x a) b else 1) = _
  rw [ite_eq_left (cutL_odd_mem_qCarrier o), qActL_odd, I.q_cut_palette_laws.actLX_eq R o
    (cutRole_parity T R (.cup o) trivial) (cutRole_parity T R (.cap (!o)) trivial) (cutSigIn_cup T R o)
    (cutSigOut_cup T R o) (cutSigIn_cap_not T R o) (cutSigOut_cap T R (!o))]
  rfl

/-- **The right generator of an element on an odd letter** is its right multiplication through the generated right
action. -/
theorem oddGenR_X (x : ∀ a : I.J₀, I.Rg.Idx (.letter (cutL .even)) a a → ℂ) (o : Bool) (a c : I.J₀) :
    oddGenR (· ∈ qCarrier) (qActR I.toCutPalData) x (cutL (.odd o)) () 0 0 a c = cutRX I R x o a c := by
  show (if cutL (.odd o) ∈ qCarrier then I.Rg.rightMulMat (qActR I.toCutPalData (cutL (.odd o))) (x c) a else 1) = _
  rw [ite_eq_left (cutL_odd_mem_qCarrier o), qActR_odd, I.q_cut_palette_laws.actRX_eq R o
    (cutRole_parity T R (.split o) trivial) (cutSigIn_split T R o) (cutSigOut_split T R o)]
  rfl

variable (s : ∀ a : I.J₀, I.Rg.Idx (.letter (cutL .even)) a a → ℂ)

include hr hv₀ hv₁ in
/-- The left generator twisted by `s` on `A`. -/
theorem oddGenL_twist_A (a b : I.J₀) :
    oddGenL (· ∈ qCarrier) (qActL I.toCutPalData) (twistL (qActL I.toCutPalData) u s) (cutL .even) () 0 0 a b =
      cutOddL I R hc hw₁ hw₂ s a b * cutOddL I R hc hw₁ hw₂ u a b := by
  show (if cutL .even ∈ qCarrier then I.Rg.leftMulMat (qActL I.toCutPalData (cutL .even))
    (twistL (qActL I.toCutPalData) u s a) b else 1) = _
  rw [ite_eq_left cutL_even_mem_qCarrier]
  exact leftMulMat_twistL_A I R hc hr hw₁ hw₂ hv₀ hv₁ u s a b

include hc hr hw₁ hw₂ hv₀ hv₁ in
/-- The left generator twisted by `s` on an odd letter. -/
theorem oddGenL_twist_X (o : Bool) (a b : I.J₀) :
    oddGenL (· ∈ qCarrier) (qActL I.toCutPalData) (twistL (qActL I.toCutPalData) u s) (cutL (.odd o)) () 0 0 a b =
      cutLX I R s o a b * cutLX I R u o a b := by
  show (if cutL (.odd o) ∈ qCarrier then I.Rg.leftMulMat (qActL I.toCutPalData (cutL (.odd o)))
    (twistL (qActL I.toCutPalData) u s a) b else 1) = _
  rw [ite_eq_left (cutL_odd_mem_qCarrier o)]
  exact leftMulMat_twistL_X I R hc hr hw₁ hw₂ hv₀ hv₁ u s o a b

include hc hr hw₁ hw₂ hv₀ hv₁ in
/-- The right generator twisted on the left by `s` on an odd letter. -/
theorem oddGenR_twist_X (o : Bool) (a c : I.J₀) :
    oddGenR (· ∈ qCarrier) (qActR I.toCutPalData) (twistL (qActL I.toCutPalData) u s) (cutL (.odd o)) () 0 0 a c =
      cutRX I R u o a c * cutRX I R s o a c := by
  show (if cutL (.odd o) ∈ qCarrier then I.Rg.rightMulMat (qActR I.toCutPalData (cutL (.odd o)))
    (twistL (qActL I.toCutPalData) u s c) a else 1) = _
  rw [ite_eq_left (cutL_odd_mem_qCarrier o)]
  exact rightMulMat_twistL_X I R hc hr hw₁ hw₂ hv₀ hv₁ u s o a c

include hc hr hw₁ hw₂ hv₀ hv₁ hcenU in
/-- The right generator twisted on the right by an element of the unit grade on an odd letter. -/
theorem oddGenR_twistR_X (hs : ∀ a, tagGradeSum I.Tf I.grOf (cutL .even) 1 a a *ᵥ s a = s a) (o : Bool)
    (a c : I.J₀) :
    oddGenR (· ∈ qCarrier) (qActR I.toCutPalData) (twistR (qActR I.toCutPalData) u s) (cutL (.odd o)) () 0 0 a c =
      cutRX I R u o a c * cutRX I R s o a c := by
  show (if cutL (.odd o) ∈ qCarrier then I.Rg.rightMulMat (qActR I.toCutPalData (cutL (.odd o)))
    (twistR (qActR I.toCutPalData) u s c) a else 1) = _
  rw [ite_eq_left (cutL_odd_mem_qCarrier o)]
  exact rightMulMat_edgeTwist_X I R hc hr hw₁ hw₂ hv₀ hv₁ u s hcenU hs o a c

end Gens

set_option hygiene false in
local notation "QLg" => (oddGenL (· ∈ qCarrier) (qActL I.toCutPalData) u)

set_option hygiene false in
local notation "QRg" => (oddGenR (· ∈ qCarrier) (qActR I.toCutPalData) u)

include hr hv₀ hv₁ hV hdiagA hinjA hrowsA hcolsA hleftA hrightA hlA hpA hgrU huu hcenU in
/-- **The block relation of a line twist at the output `A`** (an even field; Section 17), for the generators
of the bit laws and the component of the support control at a tag. -/
theorem genBlk_A (s : ∀ a : I.J₀, I.Rg.Idx (.letter (cutL .even)) a a → ℂ)
    (hcen : ∀ a v, tagGradeSum I.Tf I.grOf (cutL .even) 1 a a *ᵥ v = v →
      I.Rg.leftMul (cutMulG I.toCutPalData T R hc hw₁ hw₂) (s a) a v =
        I.Rg.leftMul (cutMulG I.toCutPalData T R hc hw₁ hw₂) v a (s a))
    (hss : ∀ a, I.Rg.leftMul (cutMulG I.toCutPalData T R hc hw₁ hw₂) (s a) a (s a) =
      I.Rg.unitVec (cutUnitG I.toCutPalData T R hr hv₀ hv₁) a)
    (hev : ∀ a, gradingOp (I.par _ a a) *ᵥ s a = s a)
    (hgr : ∀ a, tagGradeSum I.Tf I.grOf (cutL .even) 1 a a *ᵥ s a = s a) (v : Fin I.D) (b d : I.J₀) :
    cond false (QRg) (QLg) (cutL .even) () 0 0 b d *
        codeCompOf I.C ⟨I.toCutPalData.RQl (compiledLetterIdx Lf.period .even), I.toCutPalData.RQl_memB _⟩ b d
          (I.e v) =
      iPow (qLineExp (I.blockBit (fun c => I.Rg.unitVec ηC c) s b
          (I.blkOf (I.tagIx (compiledLetterIdx Lf.period .even) v)).1)) •
        (codeCompOf I.C ⟨I.toCutPalData.RQl (compiledLetterIdx Lf.period .even), I.toCutPalData.RQl_memB _⟩ b d
            (I.e v) *
          oddGenL (· ∈ qCarrier) (qActL I.toCutPalData) (twistL (qActL I.toCutPalData) u s) (cutL .even) () 0 0
            b d) := by
  rw [Bool.cond_false, oddGenL_A I R hc hw₁ hw₂, oddGenL_twist_A I R hc hr hw₁ hw₂ hv₀ hv₁ u s, I.h_rq_al]
  exact twistBlk_A I R hc hr hw₁ hw₂ hv₀ hv₁ u V famA multA rowA colA hV hdiagA hinjA hrowsA hcolsA hleftA hrightA
    hlA hpA hgrU huu hcenU s hcen hss hev hgr _ b d

include hr hv₀ hv₁ hV hdiagA hinjA hrowsA hcolsA hleftA hrightA hlA hpA hgrU huu in
/-- **The block relation of a line twist at a left output port of an odd letter** (an odd field, the left port of an
exchange; Section 17). -/
theorem genBlk_XL (hU : queerLawsAt I.toCutPalData T I.Rg I.Pp I.C I.e I.par I.Tf I.grOf I.lineR u)
    (s : ∀ a : I.J₀, I.Rg.Idx (.letter (cutL .even)) a a → ℂ)
    (hcen : ∀ a v, tagGradeSum I.Tf I.grOf (cutL .even) 1 a a *ᵥ v = v →
      I.Rg.leftMul (cutMulG I.toCutPalData T R hc hw₁ hw₂) (s a) a v =
        I.Rg.leftMul (cutMulG I.toCutPalData T R hc hw₁ hw₂) v a (s a))
    (hss : ∀ a, I.Rg.leftMul (cutMulG I.toCutPalData T R hc hw₁ hw₂) (s a) a (s a) =
      I.Rg.unitVec (cutUnitG I.toCutPalData T R hr hv₀ hv₁) a)
    (hev : ∀ a, gradingOp (I.par _ a a) *ᵥ s a = s a)
    (hgr : ∀ a, tagGradeSum I.Tf I.grOf (cutL .even) 1 a a *ᵥ s a = s a) (o : Bool) (v : Fin I.D) (b d : I.J₀) :
    cond false (QRg) (QLg) (cutL (.odd o)) () 0 0 b d *
        codeCompOf I.C ⟨I.toCutPalData.RQl (compiledLetterIdx Lf.period (.odd o)), I.toCutPalData.RQl_memB _⟩ b d
          (I.e v) =
      iPow (qLineExp (I.blockBit (fun c => I.Rg.unitVec ηC c) s b (I.blkXv o v).1)) •
        (codeCompOf I.C ⟨I.toCutPalData.RQl (compiledLetterIdx Lf.period (.odd o)), I.toCutPalData.RQl_memB _⟩ b d
            (I.e v) *
          oddGenL (· ∈ qCarrier) (qActL I.toCutPalData) (twistL (qActL I.toCutPalData) u s) (cutL (.odd o)) () 0 0
            b d) := by
  rw [Bool.cond_false, oddGenL_X I R u o, oddGenL_twist_X I R hc hr hw₁ hw₂ hv₀ hv₁ u s o, I.comp_RQl,
    Matrix.mul_smul, Matrix.smul_mul, twistBlk_XL I R hc hr hw₁ hw₂ hv₀ hv₁ u V famA multA rowA colA hV hdiagA hinjA
      hrowsA hcolsA hleftA hrightA hlA hpA hgrU huu hU s hcen hss hev hgr o v b d]
  exact smul_comm _ _ _

include hr hv₀ hv₁ hV hdiagA hinjA hrowsA hcolsA hleftA hrightA hlA hpA hgrU huu in
/-- **The block relation of a line twist at a right output port of an odd letter** (the right port of an exchange;
Section 17). -/
theorem genBlk_XR (hU : queerLawsAt I.toCutPalData T I.Rg I.Pp I.C I.e I.par I.Tf I.grOf I.lineR u)
    (s : ∀ a : I.J₀, I.Rg.Idx (.letter (cutL .even)) a a → ℂ)
    (hcen : ∀ a v, tagGradeSum I.Tf I.grOf (cutL .even) 1 a a *ᵥ v = v →
      I.Rg.leftMul (cutMulG I.toCutPalData T R hc hw₁ hw₂) (s a) a v =
        I.Rg.leftMul (cutMulG I.toCutPalData T R hc hw₁ hw₂) v a (s a))
    (hss : ∀ a, I.Rg.leftMul (cutMulG I.toCutPalData T R hc hw₁ hw₂) (s a) a (s a) =
      I.Rg.unitVec (cutUnitG I.toCutPalData T R hr hv₀ hv₁) a)
    (hev : ∀ a, gradingOp (I.par _ a a) *ᵥ s a = s a)
    (hgr : ∀ a, tagGradeSum I.Tf I.grOf (cutL .even) 1 a a *ᵥ s a = s a) (o : Bool) (v : Fin I.D) (a c : I.J₀) :
    cond true (QRg) (QLg) (cutL (.odd o)) () 0 0 a c *
        codeCompOf I.C ⟨I.toCutPalData.RQl (compiledLetterIdx Lf.period (.odd o)), I.toCutPalData.RQl_memB _⟩ a c
          (I.e v) =
      iPow (qLineExp (I.blockBit (fun c => I.Rg.unitVec ηC c) s c (I.blkXv o v).2)) •
        (codeCompOf I.C ⟨I.toCutPalData.RQl (compiledLetterIdx Lf.period (.odd o)), I.toCutPalData.RQl_memB _⟩ a c
            (I.e v) *
          oddGenR (· ∈ qCarrier) (qActR I.toCutPalData) (twistL (qActL I.toCutPalData) u s) (cutL (.odd o)) () 0 0
            a c) := by
  rw [Bool.cond_true, oddGenR_X I R u o, oddGenR_twist_X I R hc hr hw₁ hw₂ hv₀ hv₁ u s o, I.comp_RQl,
    Matrix.mul_smul, Matrix.smul_mul, twistBlk_XR I R hc hr hw₁ hw₂ hv₀ hv₁ u V famA multA rowA colA hV hdiagA hinjA
      hrowsA hcolsA hleftA hrightA hlA hpA hgrU huu hU s hcen hss hev hgr o v a c]
  exact smul_comm _ _ _

include hr hv₀ hv₁ hV hdiagA hinjA hrowsA hcolsA hleftA hrightA hlA hpA hgrU huu in
/-- **The block relation of a line twist at a right input port of an odd letter** (an odd leaf; Section 17). -/
theorem genBlk_XRin (hU : queerLawsAt I.toCutPalData T I.Rg I.Pp I.C I.e I.par I.Tf I.grOf I.lineR u)
    (s : ∀ a : I.J₀, I.Rg.Idx (.letter (cutL .even)) a a → ℂ)
    (hcen : ∀ a v, tagGradeSum I.Tf I.grOf (cutL .even) 1 a a *ᵥ v = v →
      I.Rg.leftMul (cutMulG I.toCutPalData T R hc hw₁ hw₂) (s a) a v =
        I.Rg.leftMul (cutMulG I.toCutPalData T R hc hw₁ hw₂) v a (s a))
    (hss : ∀ a, I.Rg.leftMul (cutMulG I.toCutPalData T R hc hw₁ hw₂) (s a) a (s a) =
      I.Rg.unitVec (cutUnitG I.toCutPalData T R hr hv₀ hv₁) a)
    (hev : ∀ a, gradingOp (I.par _ a a) *ᵥ s a = s a)
    (hgr : ∀ a, tagGradeSum I.Tf I.grOf (cutL .even) 1 a a *ᵥ s a = s a) (o : Bool) (v : Fin I.D) (a c : I.J₀) :
    oddGenR (· ∈ qCarrier) (qActR I.toCutPalData) (twistL (qActL I.toCutPalData) u s) (cutL (.odd o)) () 0 0 a c *
        codeCompOf I.C ⟨I.toCutPalData.RQl (compiledLetterIdx Lf.period (.odd o)), I.toCutPalData.RQl_memB _⟩ a c
          (I.e v) =
      iPow (qLineExp (I.blockBit (fun c => I.Rg.unitVec ηC c) s c (I.blkXv o v).2)) •
        (codeCompOf I.C ⟨I.toCutPalData.RQl (compiledLetterIdx Lf.period (.odd o)), I.toCutPalData.RQl_memB _⟩ a c
            (I.e v) *
          cond true (QRg) (QLg) (cutL (.odd o)) () 0 0 a c) := by
  rw [Bool.cond_true, oddGenR_X I R u o, oddGenR_twist_X I R hc hr hw₁ hw₂ hv₀ hv₁ u s o, I.comp_RQl,
    Matrix.mul_smul, Matrix.smul_mul, twistBlk_XRin I R hc hr hw₁ hw₂ hv₀ hv₁ u V famA multA rowA colA hV hdiagA
      hinjA hrowsA hcolsA hleftA hrightA hlA hpA hgrU huu hU s hcen hss hev hgr o v a c]
  exact smul_comm _ _ _

include hr hv₀ hv₁ hV hdiagA hinjA hrowsA hcolsA hleftA hrightA hlA hpA hgrU huu in
/-- **The block relation of an edge twist at the left output port** (Lemma 17.20). -/
theorem genBlk_EL (hU : queerLawsAt I.toCutPalData T I.Rg I.Pp I.C I.e I.par I.Tf I.grOf I.lineR u)
    (φ : ∀ a : I.J₀, I.Rg.Idx (.letter (cutL .even)) a a → ℂ)
    (hcen : ∀ a v, tagGradeSum I.Tf I.grOf (cutL .even) 1 a a *ᵥ v = v →
      I.Rg.leftMul (cutMulG I.toCutPalData T R hc hw₁ hw₂) (φ a) a v =
        I.Rg.leftMul (cutMulG I.toCutPalData T R hc hw₁ hw₂) v a (φ a))
    (hφφ : ∀ a, I.Rg.leftMul (cutMulG I.toCutPalData T R hc hw₁ hw₂) (φ a) a (φ a) =
      -I.Rg.unitVec (cutUnitG I.toCutPalData T R hr hv₀ hv₁) a)
    (hev : ∀ a, gradingOp (I.par _ a a) *ᵥ φ a = φ a)
    (hgr : ∀ a, tagGradeSum I.Tf I.grOf (cutL .even) 1 a a *ᵥ φ a = φ a) (o : Bool) (v : Fin I.D) (b d : I.J₀) :
    cond false (QRg) (QLg) (cutL (.odd o)) () 0 0 b d *
        codeCompOf I.C ⟨I.toCutPalData.RQl (compiledLetterIdx Lf.period (.odd o)), I.toCutPalData.RQl_memB _⟩ b d
          (I.e v) =
      iPow (qEdgeExp (I.edgeBit (fun c => I.Rg.unitVec ηC c) φ b (I.blkXv o v).1 + 1)) •
        (codeCompOf I.C ⟨I.toCutPalData.RQl (compiledLetterIdx Lf.period (.odd o)), I.toCutPalData.RQl_memB _⟩ b d
            (I.e v) *
          oddGenL (· ∈ qCarrier) (qActL I.toCutPalData) (twistL (qActL I.toCutPalData) u φ) (cutL (.odd o)) () 0 0
            b d) := by
  rw [Bool.cond_false, oddGenL_X I R u o, oddGenL_twist_X I R hc hr hw₁ hw₂ hv₀ hv₁ u φ o, I.comp_RQl,
    Matrix.mul_smul, Matrix.smul_mul, twistBlk_EL I R hc hr hw₁ hw₂ hv₀ hv₁ u V famA multA rowA colA hV hdiagA hinjA
      hrowsA hcolsA hleftA hrightA hlA hpA hgrU huu hU φ hcen hφφ hev hgr o v b d]
  exact smul_comm _ _ _

include hr hv₀ hv₁ hV hdiagA hinjA hrowsA hcolsA hleftA hrightA hlA hpA hgrU huu hcenU in
/-- **The block relation of an edge twist at the right output port** (Lemma 17.20). -/
theorem genBlk_ER (hU : queerLawsAt I.toCutPalData T I.Rg I.Pp I.C I.e I.par I.Tf I.grOf I.lineR u)
    (φ : ∀ a : I.J₀, I.Rg.Idx (.letter (cutL .even)) a a → ℂ)
    (hcen : ∀ a v, tagGradeSum I.Tf I.grOf (cutL .even) 1 a a *ᵥ v = v →
      I.Rg.leftMul (cutMulG I.toCutPalData T R hc hw₁ hw₂) (φ a) a v =
        I.Rg.leftMul (cutMulG I.toCutPalData T R hc hw₁ hw₂) v a (φ a))
    (hφφ : ∀ a, I.Rg.leftMul (cutMulG I.toCutPalData T R hc hw₁ hw₂) (φ a) a (φ a) =
      -I.Rg.unitVec (cutUnitG I.toCutPalData T R hr hv₀ hv₁) a)
    (hev : ∀ a, gradingOp (I.par _ a a) *ᵥ φ a = φ a)
    (hgr : ∀ a, tagGradeSum I.Tf I.grOf (cutL .even) 1 a a *ᵥ φ a = φ a) (o : Bool) (v : Fin I.D) (a c : I.J₀) :
    cond true (QRg) (QLg) (cutL (.odd o)) () 0 0 a c *
        codeCompOf I.C ⟨I.toCutPalData.RQl (compiledLetterIdx Lf.period (.odd o)), I.toCutPalData.RQl_memB _⟩ a c
          (I.e v) =
      iPow (qEdgeExp (I.edgeBit (fun c => I.Rg.unitVec ηC c) φ c (I.blkXv o v).2 + 1)) •
        (codeCompOf I.C ⟨I.toCutPalData.RQl (compiledLetterIdx Lf.period (.odd o)), I.toCutPalData.RQl_memB _⟩ a c
            (I.e v) *
          oddGenR (· ∈ qCarrier) (qActR I.toCutPalData) (twistR (qActR I.toCutPalData) u φ) (cutL (.odd o)) () 0 0
            a c) := by
  rw [Bool.cond_true, oddGenR_X I R u o, oddGenR_twistR_X I R hc hr hw₁ hw₂ hv₀ hv₁ u hcenU φ hgr o, I.comp_RQl,
    Matrix.mul_smul, Matrix.smul_mul, twistBlk_ER I R hc hr hw₁ hw₂ hv₀ hv₁ u V famA multA rowA colA hV hdiagA hinjA
      hrowsA hcolsA hleftA hrightA hlA hpA hgrU huu hU φ hcen hφφ hev hgr o v a c]
  exact smul_comm _ _ _

end Ports

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
