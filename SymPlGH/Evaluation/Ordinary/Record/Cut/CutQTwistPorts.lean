module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQTwistLaws
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQLineBits
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LineStates
public import SymPlGH.Evaluation.Ordinary.Record.Q.QBitLawsD
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutLeafField
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The twist relations at the ports of the type-Q cut from the block identities

See Lemma 17.27.

On the range of the projector of an input port before the Kronecker block the relation of a twisted and an untwisted
generator holds when the shapes of the products are multiples (`twist_of_shape_in`). At a role with a twisted generator
at a sort port the projector of the port is the projector of the tag of its reference there (`cutQ_OPj_oddField`,
`cutQ_OPj_exch`, `cutQ_OPj_edge`, `cutQ_IPj_oddLeaf`); the operator at the port is read on the block of the sort letter
between the labels the rest of the word allows, the label after a line being its image (`cutQ_line_label`). So the
twist relations of the roles (the premises `twEF` … `twEDr` of `cutQ_htwG`) hold with the bits of the roles
(`CutRecordCore.roleUBits`) when the generators satisfy on the components of the controlled projectors the block
identities with the signs of the bits (`cutQ_htwG_of_blocks`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

section ShapeIn

open SymPlGH.Evaluation.Odd.Record Matrix LabelProp Strand SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word
open scoped BigOperators Kronecker

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {Lt : Type} {F : Alphabet Lt} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Lt → Prop} {reader : ∀ W : Word Lt, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) {n : ℕ} (σ : Fin n → Lt)

/-- **A label-keeping letter operator at one position acts on the adjoint of the Kronecker block of a word through its
shape.** -/
theorem posOp_single_kron_in (M : ∀ x, Matrix (Fin (pdim Φ σ x)) (Fin (pdim Φ σ x)) ℂ)
    (hM : ∀ x s s', M x s s' ≠ 0 → coordLabels Φ σ x s = coordLabels Φ σ x s') (w : List (Fin n)) (m : ℕ)
    (a c : J₀) :
    (kronAt Φ σ w a c)ᴴ * posOp w (PosFam.single m M) =
      shapeAt Φ σ (colBlocks Φ σ M) w m a c * (kronAt Φ σ w a c)ᴴ := by
  rw [← kronAt_conj_posOp Φ σ w _ (labelDiag_single Φ σ m M hM) a c, ← Matrix.mul_assoc,
    kronAt_conj_posOp_single Φ σ M hM w m a c]

/-- **The relation of a twisted and an untwisted generator at an input port on the range of a projector at that
position holds on the adjoint of the Kronecker block** when the shapes of the products are multiples. -/
theorem twist_of_shape_in (w : List (Fin n)) (m : ℕ) (A B Pm : ∀ x, Matrix (Fin (pdim Φ σ x)) (Fin (pdim Φ σ x)) ℂ)
    (hA : ∀ x s s', A x s s' ≠ 0 → coordLabels Φ σ x s = coordLabels Φ σ x s')
    (hB : ∀ x s s', B x s s' ≠ 0 → coordLabels Φ σ x s = coordLabels Φ σ x s')
    (hP : ∀ x s s', Pm x s s' ≠ 0 → coordLabels Φ σ x s = coordLabels Φ σ x s') (a c : J₀) (κ : ℂ)
    (h : shapeAt Φ σ (colBlocks Φ σ (fun x => B x * Pm x)) w m a c =
      κ • shapeAt Φ σ (colBlocks Φ σ (fun x => Pm x * A x)) w m a c) :
    (kronAt Φ σ w a c)ᴴ * posOp w (PosFam.single m B) * posOp w (PosFam.single m Pm) =
      κ • ((kronAt Φ σ w a c)ᴴ * posOp w (PosFam.single m Pm) * posOp w (PosFam.single m A)) := by
  rw [Matrix.mul_assoc, ← posOp_single_mul, posOp_single_kron_in Φ σ _ (labels_mul Φ σ B Pm hB hP) w m a c, h,
    Matrix.smul_mul, Matrix.mul_assoc, ← posOp_single_mul,
    posOp_single_kron_in Φ σ _ (labels_mul Φ σ Pm A hP hA) w m a c]

/-- A word of one letter has a fibre exactly where the letter has. -/
theorem nonempty_ofList_single (x : Fin n) (a c : J₀) (h : Nonempty (Φ.Idx (ofList σ [x]) a c)) :
    Nonempty (Φ.Idx (.letter (σ x)) a c) := by
  have hc := Ribbon.idx_card_tensor Φ (.letter (σ x)) .empty a c
  simp only [LabelledSuperFibre.unit_dim, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] at hc
  rw [← Fintype.card_pos_iff] at h ⊢
  have h' : 0 < Fintype.card (Φ.Idx (.tensor (.letter (σ x)) .empty) a c) := h
  omega

end ShapeIn

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Geometry LabelProp Strand CodeLegs
open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Record
open SymPlGH SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity)
open SymPlGH.Algebra.Super (gradingOp)
open Matrix
open scoped Matrix Kronecker BigOperators

namespace Ribbon

section TwistLaws

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0}
  [NeZero Lf.period] {T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀} (I : CutRecordCore T)
  {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq
attribute [local instance] CutRecordCore.fJ CutRecordCore.dJ CutRecordCore.fGy CutRecordCore.dGy
attribute [local instance] CutRecordCore.gG CutRecordCore.fG CutRecordCore.dG CutRecordCore.aG
attribute [local instance] CutRecordCore.fBlk CutRecordCore.dBlk CutRecordCore.nB CutRecordCore.nD
attribute [local instance] CutQCoords.dec CutQCoords.grp CutQCoords.deq CutQCoords.nz

variable {K₀ : ℕ} [NeZero K₀]
  {V : ∀ (y : PLetter Lf.period) (l m : I.J₀), Matrix (I.Rg.Idx (.letter y) l m) (I.Rg.Idx (.letter y) l m) ℂ}
  {famA : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL .even)) l m → I.Gy (cutL .even)}
  {multA : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL .even)) l m → Fin 2}
  {rowA colA : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL .even)) l m → Fin I.B}
  {blkX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → I.Blk × I.Blk}
  {rowX colX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → Fin I.B}
  {multX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → Fin (2 * (2 * (2 * K₀)))}
  {liveX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → Bool}
  {πX : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL (.odd true))) l m ≃ I.Rg.Idx (.letter (cutL (.odd false))) m l}
  {lA GrA : ∀ l m : I.J₀, Matrix (I.Rg.Idx (.letter (cutL .even)) l m) (I.Rg.Idx (.letter (cutL .even)) l m) ℂ}
  {lX rX GrX : ∀ (b : Bool) (l m : I.J₀), Matrix (I.Rg.Idx (.letter (cutL (.odd b))) l m)
    (I.Rg.Idx (.letter (cutL (.odd b))) l m) ℂ}

variable {rA : ∀ l m : I.J₀, Matrix (I.Rg.Idx (.letter (cutL .even)) l m) (I.Rg.Idx (.letter (cutL .even)) l m) ℂ}
  (hR : CutGaugeQR (physRoles T R) I.Pp (physLetterT T R) (cutLB T R) I.mL I.mR (I.Tf (cutL .even))
    (I.ιA (cutL .even)) I.blkOf (fun b l m => I.readProjL R (.odd b) l m) V famA multA rowA colA blkX rowX colX
    multX liveX πX lA GrA lX rX GrX (qMultStd K₀) rA)
  (hlA2 : ∀ l m, lA l m * lA l m = 1) (hlX2 : ∀ b l m, lX b l m * lX b l m = I.readProjL R (.odd b) l m)

variable {Dp : ℕ} (C₀ : CodeFibre I.Pp.fibre Dp) (O : CodeOps (cutPalB I.toCutPalData)) (hO : OpsLiteral C₀ O)
  (RQℓ : ∀ x : Fin (physTables T R).letters, Mat (cutPalB I.toCutPalData).dim
    (.letter (someL (physLetterT T R) x)) (.tensor codeLetter (.letter (someL (physLetterT T R) x))))
  (hRQℓ : ∀ x, RReal (F := cutPalB I.toCutPalData) (RQℓ x))
  (RQ : ∀ x : Fin (physTables T R).letters, Mat (cutPalB I.toCutPalData).dim
    (.letter (someL (physLetterT T R) x)) (.tensor codeLetter (.letter (someL (physLetterT T R) x))))
  (h_rq : ∀ x, RReal (F := cutPalB I.toCutPalData) (RQ x))
  (hzero : ∀ X Y : Word (PLetter Lf.period),
    RReal (F := cutPalB I.toCutPalData) (0 : Mat (cutPalB I.toCutPalData).dim X Y))
  (e : Fin I.D ≃ Fin Dp)

open scoped Notation.PRo Notation.PσL SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PL Notation.HQ_2
  Notation.GG_2 Notation.PΦ_4 Notation.PC_PKs_etc Notation.PSig_2 Notation.HS Notation.GGn_PKF_etc

set_option linter.unusedVariables false in
/-- **The output projector of an odd field** is the projector of the tag of its second reference at its odd output. -/
theorem cutQ_OPj_oddField (Pt : ∀ x : Fin (physTables T R).letters, Fin I.D → Matrix (Fin (pdim PΦ PL x))
      (Fin (pdim PΦ PL x)) ℂ) {kt : ℕ} (t : Fin kt → Fin I.D) (r : TagRefs) (r' : Fin Lf.period) (o : Bool) :
    (OPj t) (Fin.castAdd _ ((PRo).coupon (.oddField r' o)), r) =
      PosFam.single 0 (fun x => ptAt PΦ PL Pt (List.ofFn t) x r.2.1.2) * 1 := by
  simp only [outProj, Fin.addCases_left, physRoles_roleOf_coupon]
  rfl

set_option linter.unusedVariables false in
/-- **The output projector of an edge** is the projector of the tag of its second reference at its odd output. -/
theorem cutQ_OPj_edge (Pt : ∀ x : Fin (physTables T R).letters, Fin I.D → Matrix (Fin (pdim PΦ PL x))
      (Fin (pdim PΦ PL x)) ℂ) {kt : ℕ} (t : Fin kt → Fin I.D) (r : TagRefs) (o : Bool) :
    (OPj t) (Fin.castAdd _ ((PRo).coupon (.edge o)), r) =
      PosFam.single 0 (fun x => ptAt PΦ PL Pt (List.ofFn t) x r.2.1.2) * 1 := by
  simp only [outProj, Fin.addCases_left, physRoles_roleOf_coupon]
  rfl

set_option linter.unusedVariables false in
/-- **The output projector of an exchange** is the projector of the tag of its second reference at its odd output. -/
theorem cutQ_OPj_exch (Pt : ∀ x : Fin (physTables T R).letters, Fin I.D → Matrix (Fin (pdim PΦ PL x))
      (Fin (pdim PΦ PL x)) ℂ) {kt : ℕ} (t : Fin kt → Fin I.D) (r : TagRefs) (ℓ : LineLetter Lf.period) (o : Bool) :
    (OPj t) (Fin.castAdd _ ((PRo).coupon (.exch ℓ o)), r) =
      PosFam.single 0 (fun x => ptAt PΦ PL Pt (List.ofFn t) x r.2.1.2) * 1 := by
  simp only [outProj, Fin.addCases_left, physRoles_roleOf_coupon]
  rfl

set_option linter.unusedVariables false in
/-- **The input projector of an odd leaf** is the projector of the tag of its first reference at its odd input. -/
theorem cutQ_IPj_oddLeaf (Pt : ∀ x : Fin (physTables T R).letters, Fin I.D → Matrix (Fin (pdim PΦ PL x))
      (Fin (pdim PΦ PL x)) ℂ) {kt : ℕ} (t : Fin kt → Fin I.D) (r : TagRefs) (r' : Fin Lf.period) (o : Bool) :
    (IPj t) (Fin.castAdd _ ((PRo).coupon (.oddLeaf r' o)), r) =
      PosFam.single 1 (fun x => ptAt PΦ PL Pt (List.ofFn t) x r.1.2) * 1 := by
  simp only [inProj, Fin.addCases_left, physRoles_roleOf_coupon]
  rfl

/-- **After a line the label is its image**: a fibre of the letter of a line is empty off the image. -/
theorem cutQ_line_label (ℓ : LineLetter Lf.period) (j d : I.J₀)
    (h : Nonempty (LabelledSuperFibre.Idx PΦ (.letter (PL ((PRo).letter (CompiledLetter.ofLine ℓ)))) j d)) :
    d = I.lineR ℓ j := by
  obtain ⟨q⟩ := h
  by_contra hne
  have hc := I.hlines ℓ j d
  simp only [hne, ↓reduceIte] at hc
  exact (Fintype.card_eq_zero_iff.mp hc).false q

/-- An operator at the second letter of a word of two letters is a multiple of another when its blocks are at the
label the first letter reaches. -/
theorem shapeAt_one_smul_of_eq {u : List (Fin (physTables T R).letters)} (y x : Fin (physTables T R).letters)
    (hw : u = [y, x])
    (H H' : ∀ z : Fin (physTables T R).letters, ∀ a b : I.J₀,
      Matrix (LabelledSuperFibre.Idx PΦ (.letter (PL z)) a b) (LabelledSuperFibre.Idx PΦ (.letter (PL z)) a b) ℂ)
    (a c j₀ : I.J₀) (κ : ℂ) (hj : ∀ j, Nonempty (LabelledSuperFibre.Idx PΦ (.letter (PL y)) a j) → j = j₀)
    (h : H x j₀ c = κ • H' x j₀ c) :
    shapeAt PΦ PL H u 1 a c = κ • shapeAt PΦ PL H' u 1 a c := by
  subst hw
  refine shapeAt_cons_succ_smul PΦ PL H H' y [x] 0 a c κ fun j hj' => ?_
  obtain rfl := hj j hj'
  refine shapeAt_cons_zero_smul PΦ PL H H' x [] j c κ fun j' hj'' => ?_
  obtain rfl : j' = c := by
    by_contra hjd
    obtain ⟨q⟩ := hj''
    have h0 := LabelledSuperFibre.unit_dim PΦ j' c
    simp only [hjd, ↓reduceIte] at h0
    exact (Fintype.card_eq_zero_iff.mp h0).false q
  exact h

/-- **The twist relation at the second letter of an input port read on its block**: when the input word is a line
`y` and the sort letter `x`, the line reaching the label `j₀` from the left outer label, and the projector of the
port is the projector of the tag `tg` at the second position, the twist relation holds when on the block from `j₀` to
the right outer label the twisted generator times the component of the controlled projector at the tag is `iPow e'`
times the component times the untwisted generator. -/
theorem cutQ_twIn_second (qL qR : LetterOps (Rg := I.Rg))
    (Pt : ∀ x : Fin (physTables T R).letters, Fin I.D → Matrix (Fin (pdim PΦ PL x)) (Fin (pdim PΦ PL x)) ℂ)
    (hPj : ∀ {k : ℕ} (z : Fin k → Fin I.D),
      physPj T R (cutPalB I.toCutPalData) PΦ PC RQℓ hRQℓ e z = ptAt PΦ PL Pt (List.ofFn z))
    (k : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀)) (P : Bool) (m : ℕ)
    (Ht : LetterOps (Rg := I.Rg)) (e' : Fin 4) {kt : ℕ} (t : Fin kt → Fin I.D) (r : TagRefs) (b d : I.J₀)
    (y x : Fin (physTables T R).letters) (hx : IsSortT PRo x) (tg : ℕ) (j₀ : I.J₀)
    (hw : WI = [y, x])
    (hj : ∀ j, Nonempty (LabelledSuperFibre.Idx PΦ (.letter (PL y)) b j) → j = j₀)
    (hIPj : (IPj t) ATk = PosFam.single 1 (fun z => ptAt PΦ PL Pt (List.ofFn t) z tg) * 1)
    (hm : m = 1)
    (hblk : Ht (PL x) () 0 0 j₀ d *
        codeCompOf C₀ ⟨RQℓ x, (hRQℓ x).mem⟩ j₀ d (e ((List.ofFn t).getD tg 0)) =
      iPow e' • (codeCompOf C₀ ⟨RQℓ x, (hRQℓ x).mem⟩ j₀ d (e ((List.ofFn t).getD tg 0)) *
        cond P qR qL (PL x) () 0 0 j₀ d)) :
    CutQTwIn I R hR qL qR Pt k P m Ht e' t r b d := by
  subst hm
  have hPl := cutQ_ptLabels I R hR C₀ RQℓ hRQℓ e Pt hPj t
  unfold CutQTwIn
  rw [hIPj, mul_one]
  refine twist_of_shape_in PΦ PL _ 1 (GGn P) GTw (fun y => ptAt PΦ PL Pt (List.ofFn t) y tg)
    (fun y s s' h => (HQ).gaugeGens_labels PRo PσL _ P y s s' h)
    (fun y s s' h => (HQ).gaugeGens_labels PRo PσL _ false y s s' h)
    (fun y s s' h => hPl y tg s s' h) b d (iPow e') ?_
  refine shapeAt_one_smul_of_eq I R hR y x hw _ _ b d j₀ (iPow e') hj ?_
  have hPm : ptAt PΦ PL Pt (List.ofFn t) x tg = letterBlocksOp PΦ PL (fun y a c => V (PL y) a c *
      codeCompOf C₀ ⟨RQℓ y, (hRQℓ y).mem⟩ a c (e ((List.ofFn t).getD tg 0)) * (V (PL y) a c)ᴴ) x := by
    have h1 := physPj_gauge_blocks T R (cutPalB I.toCutPalData) I.Pp GG C₀ RQℓ hRQℓ e t x hx tg
    rw [hPj] at h1
    exact h1
  have hcol : ∀ H : ∀ y : Fin (physTables T R).letters, ∀ a c : I.J₀,
      Matrix (LabelledSuperFibre.Idx PΦ (.letter (PL y)) a c) (LabelledSuperFibre.Idx PΦ (.letter (PL y)) a c) ℂ,
      (letterCol PΦ PL x j₀ d)ᴴ * letterBlocksOp PΦ PL H x * letterCol PΦ PL x j₀ d = H x j₀ d := fun H =>
    congrFun (congrFun (congrFun (colBlocks_letterBlocksOp H) x) j₀) d
  have hU := ((HQ).unitary (PL x) j₀ d).1
  have hcm : ∀ A B : Matrix (I.Rg.Idx (.letter (PL x)) j₀ d) (I.Rg.Idx (.letter (PL x)) j₀ d) ℂ,
      V (PL x) j₀ d * A * (V (PL x) j₀ d)ᴴ * (V (PL x) j₀ d * B * (V (PL x) j₀ d)ᴴ) =
        V (PL x) j₀ d * (A * B) * (V (PL x) j₀ d)ᴴ := fun A B => by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (V (PL x) j₀ d)ᴴ (V (PL x) j₀ d), hU, Matrix.one_mul]
  show (letterCol PΦ PL x j₀ d)ᴴ * (GTw x * ptAt PΦ PL Pt (List.ofFn t) x tg) * letterCol PΦ PL x j₀ d =
    iPow e' • ((letterCol PΦ PL x j₀ d)ᴴ * (ptAt PΦ PL Pt (List.ofFn t) x tg * GGn P x) * letterCol PΦ PL x j₀ d)
  rw [hPm]
  simp only [CutGaugeQ.gaugeGens]
  rw [letterBlocksOp_mul, letterBlocksOp_mul, hcol, hcol, hcm, hcm, hblk, Matrix.mul_smul, Matrix.smul_mul]

/-- **The twist relation at the head of an output port of two letters read on its block**: when the output word is the
sort letter `x` and a letter `y` reaching the right outer label only from `j₀`, and the projector of the port is the
projector of the tag `tg` at the head, the twist relation holds when on the block from the left outer label to `j₀` the
untwisted generator times the component of the controlled projector at the tag is `iPow e'` times the component times
the twisted generator. -/
theorem cutQ_twOut_head (qL qR : LetterOps (Rg := I.Rg))
    (Pt : ∀ x : Fin (physTables T R).letters, Fin I.D → Matrix (Fin (pdim PΦ PL x)) (Fin (pdim PΦ PL x)) ℂ)
    (hPj : ∀ {k : ℕ} (z : Fin k → Fin I.D),
      physPj T R (cutPalB I.toCutPalData) PΦ PC RQℓ hRQℓ e z = ptAt PΦ PL Pt (List.ofFn z))
    (k : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀)) (P : Bool) (m : ℕ)
    (Ht : LetterOps (Rg := I.Rg)) (e' : Fin 4) {kt : ℕ} (t : Fin kt → Fin I.D) (r : TagRefs) (b d : I.J₀)
    (x y : Fin (physTables T R).letters) (hx : IsSortT PRo x) (tg : ℕ) (j₀ : I.J₀)
    (hw : WO = [x, y])
    (hj : ∀ j, Nonempty (LabelledSuperFibre.Idx PΦ (.letter (PL y)) j d) → j = j₀)
    (hOPj : (OPj t) ATk = PosFam.single 0 (fun z => ptAt PΦ PL Pt (List.ofFn t) z tg) * 1)
    (hm : m = 0)
    (hblk : cond P qR qL (PL x) () 0 0 b j₀ *
        codeCompOf C₀ ⟨RQℓ x, (hRQℓ x).mem⟩ b j₀ (e ((List.ofFn t).getD tg 0)) =
      iPow e' • (codeCompOf C₀ ⟨RQℓ x, (hRQℓ x).mem⟩ b j₀ (e ((List.ofFn t).getD tg 0)) *
        Ht (PL x) () 0 0 b j₀)) :
    CutQTwOut I R hR qL qR Pt k P m Ht e' t r b d := by
  subst hm
  have hPl := cutQ_ptLabels I R hR C₀ RQℓ hRQℓ e Pt hPj t
  unfold CutQTwOut
  rw [hOPj, mul_one]
  refine twist_of_shape PΦ PL _ 0 (GGn P) GTw (fun y => ptAt PΦ PL Pt (List.ofFn t) y tg)
    (fun y s s' h => (HQ).gaugeGens_labels PRo PσL _ P y s s' h)
    (fun y s s' h => (HQ).gaugeGens_labels PRo PσL _ false y s s' h)
    (fun y s s' h => hPl y tg s s' h) b d (iPow e') ?_
  refine shapeAt_zero_smul_of_eq I R hR x [y] hw _ _ b d (iPow e') fun j hj' => ?_
  obtain rfl := hj j (nonempty_ofList_single PΦ PL y j d hj')
  have hPm : ptAt PΦ PL Pt (List.ofFn t) x tg = letterBlocksOp PΦ PL (fun y a c => V (PL y) a c *
      codeCompOf C₀ ⟨RQℓ y, (hRQℓ y).mem⟩ a c (e ((List.ofFn t).getD tg 0)) * (V (PL y) a c)ᴴ) x := by
    have h1 := physPj_gauge_blocks T R (cutPalB I.toCutPalData) I.Pp GG C₀ RQℓ hRQℓ e t x hx tg
    rw [hPj] at h1
    exact h1
  have hcol : ∀ H : ∀ y : Fin (physTables T R).letters, ∀ a c : I.J₀,
      Matrix (LabelledSuperFibre.Idx PΦ (.letter (PL y)) a c) (LabelledSuperFibre.Idx PΦ (.letter (PL y)) a c) ℂ,
      (letterCol PΦ PL x b j)ᴴ * letterBlocksOp PΦ PL H x * letterCol PΦ PL x b j = H x b j := fun H =>
    congrFun (congrFun (congrFun (colBlocks_letterBlocksOp H) x) b) j
  have hU := ((HQ).unitary (PL x) b j).1
  have hcm : ∀ A B : Matrix (I.Rg.Idx (.letter (PL x)) b j) (I.Rg.Idx (.letter (PL x)) b j) ℂ,
      V (PL x) b j * A * (V (PL x) b j)ᴴ * (V (PL x) b j * B * (V (PL x) b j)ᴴ) =
        V (PL x) b j * (A * B) * (V (PL x) b j)ᴴ := fun A B => by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (V (PL x) b j)ᴴ (V (PL x) b j), hU, Matrix.one_mul]
  show (letterCol PΦ PL x b j)ᴴ * (GGn P x * ptAt PΦ PL Pt (List.ofFn t) x tg) * letterCol PΦ PL x b j =
    iPow e' • ((letterCol PΦ PL x b j)ᴴ * (ptAt PΦ PL Pt (List.ofFn t) x tg * GTw x) * letterCol PΦ PL x b j)
  rw [hPm]
  simp only [CutGaugeQ.gaugeGens]
  rw [letterBlocksOp_mul, letterBlocksOp_mul, hcol, hcol, hcm, hcm, hblk, Matrix.mul_smul, Matrix.smul_mul]

set_option linter.unusedVariables false in
include hO hzero in
/-- **The port laws of the roles with a twisted generator at every tuple of tags from the block identities** (Section
17): the twist relations of `cutQ_htwG` hold with the bits of the roles (`CutRecordCore.roleUBits` at the unit vector
`eU`, the line twists `s` and the edge twists `φ`, `huC`) when on the components of the controlled projectors the
generators satisfy the block identities with the signs of the bits: at the output `A` of an even field (`hbA`), at the
left and right ports of the odd letters (`hbXL`, `hbXR`), at the odd input of an odd leaf (`hbXRin`) and at the output
of an edge (`hbEL`, `hbER`); the block carries the untwisted generator. -/
theorem cutQ_htwG_of_blocks (qL qR : LetterOps (Rg := I.Rg))
    (Γc : ∀ x : Fin (physTables T R).letters, Fin (pdim PΦ PL x) → ZMod 2)
    (Pt : ∀ x : Fin (physTables T R).letters, Fin I.D → Matrix (Fin (pdim PΦ PL x)) (Fin (pdim PΦ PL x)) ℂ)
    (hPj : ∀ {k : ℕ} (z : Fin k → Fin I.D),
      physPj T R (cutPalB I.toCutPalData) PΦ PC RQℓ hRQℓ e z = ptAt PΦ PL Pt (List.ofFn z))
    (hcomm : ∀ {kt : ℕ} (z : Fin kt → Fin I.D) (t' : ℕ), GLetterComm (fullCoords PΦ PL) GGn
      (fun x => gradingOp (Γc x)) fun x => physPj T R (cutPalB I.toCutPalData) PΦ PC RQℓ hRQℓ e z x t')
    {live : ∀ x, Fin (pdim PΦ PL x) → Prop} [∀ x, DecidablePred (live x)]
    {Cq : QCoordsK (liveCoords (fullCoords PΦ PL) live)} {sec : ∀ x, Fin (Cq.dim₀ x) → Fin 2}
    {rS : Fin (physTables T R).letters → Bool}
    (hLG : LiveGens (fullCoords PΦ PL) GGn (fun x => gradingOp (Γc x)) live Cq sec rS)
    (qLs qRs : LineLetter Lf.period → LetterOps (Rg := I.Rg))
    (qLE qRE : Bool → LetterOps (Rg := I.Rg)) (qG : LetterOps (Rg := I.Rg))
    (hEF : BitLawEvenField T I.Pp qL qR qLs) (hOF : BitLawOddField T I.Pp qL qR qLs)
    (hOL : BitLawOddLeaf T I.Pp qL qRs) (hEX : BitLawExch T I.Pp qL qR qLs qRs)
    (hBK : BitLawBlock T I.Pp qL qR fun _ => qL) (hED : BitLawEdge T I.Pp qL qR qLE qRE qG)
    (hZG : ∀ x, gradingOp (Γc x) = (HQ).gaugePar PRo PσL (fun y l m => qG y () 0 0 l m) x)
    (eU : ∀ a : I.J₀, I.Rg.Idx (.letter (cutL .even)) a a → ℂ)
    (s : LineLetter Lf.period → ∀ a : I.J₀, I.Rg.Idx (.letter (cutL .even)) a a → ℂ)
    (φ : Bool → Bool → ∀ a : I.J₀, I.Rg.Idx (.letter (cutL .even)) a a → ℂ)
    (uC : Fin (PSig).coupons → Config I.D → I.J₀ → I.J₀ → Fin 2 × Fin 2)
    (huC : ∀ c τ b d, uC (Fin.castAdd _ c) τ b d = I.roleUBits eU s φ τ b d (physRoleOf T R c))
    (hbA : ∀ (ℓ : LineLetter Lf.period) (v : Fin I.D) (b d : I.J₀),
      cond false qR qL (PL ((PRo).letter .even)) () 0 0 b d *
          codeCompOf C₀ ⟨RQℓ ((PRo).letter .even), (hRQℓ _).mem⟩ b d (e v) =
        iPow (qLineExp (I.blockBit eU (s ℓ) b (I.blkOf (I.tagIx (compiledLetterIdx Lf.period .even) v)).1)) •
          (codeCompOf C₀ ⟨RQℓ ((PRo).letter .even), (hRQℓ _).mem⟩ b d (e v) *
            qLs ℓ (PL ((PRo).letter .even)) () 0 0 b d))
    (hbXL : ∀ (ℓ : LineLetter Lf.period) (o : Bool) (v : Fin I.D) (b d : I.J₀),
      cond false qR qL (PL ((PRo).letter (.odd o))) () 0 0 b d *
          codeCompOf C₀ ⟨RQℓ ((PRo).letter (.odd o)), (hRQℓ _).mem⟩ b d (e v) =
        iPow (qLineExp (I.blockBit eU (s ℓ) b (I.blkXv o v).1)) •
          (codeCompOf C₀ ⟨RQℓ ((PRo).letter (.odd o)), (hRQℓ _).mem⟩ b d (e v) *
            qLs ℓ (PL ((PRo).letter (.odd o))) () 0 0 b d))
    (hbXR : ∀ (ℓ : LineLetter Lf.period) (o : Bool) (v : Fin I.D) (a c : I.J₀),
      cond true qR qL (PL ((PRo).letter (.odd o))) () 0 0 a c *
          codeCompOf C₀ ⟨RQℓ ((PRo).letter (.odd o)), (hRQℓ _).mem⟩ a c (e v) =
        iPow (qLineExp (I.blockBit eU (s ℓ) c (I.blkXv o v).2)) •
          (codeCompOf C₀ ⟨RQℓ ((PRo).letter (.odd o)), (hRQℓ _).mem⟩ a c (e v) *
            qRs ℓ (PL ((PRo).letter (.odd o))) () 0 0 a c))
    (hbXRin : ∀ (ℓ : LineLetter Lf.period) (o : Bool) (v : Fin I.D) (a c : I.J₀),
      qRs ℓ (PL ((PRo).letter (.odd o))) () 0 0 a c *
          codeCompOf C₀ ⟨RQℓ ((PRo).letter (.odd o)), (hRQℓ _).mem⟩ a c (e v) =
        iPow (qLineExp (I.blockBit eU (s ℓ) c (I.blkXv o v).2)) •
          (codeCompOf C₀ ⟨RQℓ ((PRo).letter (.odd o)), (hRQℓ _).mem⟩ a c (e v) *
            cond true qR qL (PL ((PRo).letter (.odd o))) () 0 0 a c))
    (hbEL : ∀ (o : Bool) (v : Fin I.D) (b d : I.J₀),
      cond false qR qL (PL ((PRo).letter (.odd o))) () 0 0 b d *
          codeCompOf C₀ ⟨RQℓ ((PRo).letter (.odd o)), (hRQℓ _).mem⟩ b d (e v) =
        iPow (qEdgeExp (I.edgeBit eU (φ o false) b (I.blkXv o v).1 + 1)) •
          (codeCompOf C₀ ⟨RQℓ ((PRo).letter (.odd o)), (hRQℓ _).mem⟩ b d (e v) *
            qLE o (PL ((PRo).letter (.odd o))) () 0 0 b d))
    (hbER : ∀ (o : Bool) (v : Fin I.D) (a c : I.J₀),
      cond true qR qL (PL ((PRo).letter (.odd o))) () 0 0 a c *
          codeCompOf C₀ ⟨RQℓ ((PRo).letter (.odd o)), (hRQℓ _).mem⟩ a c (e v) =
        iPow (qEdgeExp (I.edgeBit eU (φ o true) c (I.blkXv o v).2 + 1)) •
          (codeCompOf C₀ ⟨RQℓ ((PRo).letter (.odd o)), (hRQℓ _).mem⟩ a c (e v) *
            qRE o (PL ((PRo).letter (.odd o))) () 0 0 a c))
    {kt : ℕ} (t : Fin kt → Fin I.D) (b d : I.J₀) (c : Fin (physTables T R).signature.coupons)
    (r : TagRefs) (hp : ¬ PlainBitRole (physRoleOf T R c)) :
    ∀ rl ∈ roleRels PRo (uC (Fin.castAdd _ c) (refConfig (List.ofFn t, List.ofFn t) r) b d) (physRoleOf T R c),
      KHolds Cq sec rS (liveFam (fullCoords PΦ PL) live (inp := fun a : RefAtom PSig => (PSig).input a.1)
        (out := fun a => (PSig).output a.1) (PKF t) (Fin.castAdd _ c, r) b d) rl := by
  have hLj : ∀ (ℓ : LineLetter Lf.period) (j d : I.J₀),
      Nonempty (LabelledSuperFibre.Idx PΦ (.letter (PL ((PRo).letter (.line ℓ.1 ℓ.2)))) j d) →
        j = (I.lineR ℓ).symm d := fun ℓ j d h =>
    ((Equiv.symm_apply_eq _).mpr (cutQ_line_label I R hR ℓ j d h)).symm
  refine cutQ_htwG I R hR C₀ O hO RQℓ hRQℓ RQ h_rq hzero e qL qR Γc Pt hPj hcomm hLG qLs qRs (fun _ => qL) qLE qRE qG
    hEF hOF hOL hEX hBK hED hZG uC ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t b d c r hp
  · intro kt t r b d r'
    rw [huC, physRoles_roleOf_coupon]
    simp only [CutRecordCore.roleUBits, refConfig, refTag, ite_self]
    exact cutQ_twOut_single I R hR C₀ RQℓ hRQℓ e qL qR Pt hPj _ false 0 _ _ t r b d _ (isSortT_even PRo) r.2.1.2
      (by rw [withReaders_output_coupon]; exact cutSigOut_evenField T R r')
      (cutQ_OPj_evenField I R hR Pt t r r') rfl (hbA (r', false) _ b d)
  · intro kt t r b d r' o
    rw [huC, physRoles_roleOf_coupon]
    simp only [CutRecordCore.roleUBits, refConfig, refTag, ite_self]
    exact cutQ_twOut_single I R hR C₀ RQℓ hRQℓ e qL qR Pt hPj _ false 0 _ _ t r b d _ (isSortT_odd PRo o) r.2.1.2
      (by rw [withReaders_output_coupon]; exact cutSigOut_oddField T R r' o)
      (cutQ_OPj_oddField I R hR Pt t r r' o) rfl (hbXL (r', !o) o _ b d)
  · intro kt t r b d r' o
    rw [huC, physRoles_roleOf_coupon]
    simp only [CutRecordCore.roleUBits, refConfig, refTag, ite_self]
    exact cutQ_twIn_second I R hR C₀ RQℓ hRQℓ e qL qR Pt hPj _ true 1 _ _ t r b d _ _ (isSortT_odd PRo o) r.1.2
      (I.lineR (r', o) b) (by rw [withReaders_input_coupon]; exact lineSigIn_oddLeaf T R r' o)
      (fun j h => cutQ_line_label I R hR (r', o) b j h)
      (cutQ_IPj_oddLeaf I R hR Pt t r r' o) rfl (hbXRin (r', o) o _ _ d)
  · intro kt t r b d ℓ o
    rw [huC, physRoles_roleOf_coupon]
    simp only [CutRecordCore.roleUBits, refConfig, refTag, ite_self]
    exact cutQ_twOut_head I R hR C₀ RQℓ hRQℓ e qL qR Pt hPj _ false 0 _ _ t r b d _ _ (isSortT_odd PRo o) r.2.1.2
      ((I.lineR ℓ).symm d) (by rw [withReaders_output_coupon]; exact cutSigOut_exch T R ℓ o) (fun j h => hLj ℓ j d h)
      (cutQ_OPj_exch I R hR Pt t r ℓ o) rfl (hbXL ℓ o _ b _)
  · intro kt t r b d ℓ o
    rw [huC, physRoles_roleOf_coupon]
    simp only [CutRecordCore.roleUBits, refConfig, refTag, ite_self]
    exact cutQ_twOut_head I R hR C₀ RQℓ hRQℓ e qL qR Pt hPj _ true 0 _ _ t r b d _ _ (isSortT_odd PRo o) r.2.1.2
      ((I.lineR ℓ).symm d) (by rw [withReaders_output_coupon]; exact cutSigOut_exch T R ℓ o) (fun j h => hLj ℓ j d h)
      (cutQ_OPj_exch I R hR Pt t r ℓ o) rfl (hbXR ℓ o _ b _)
  · intro kt t r b d w
    rw [huC, physRoles_roleOf_coupon]
    simp only [CutRecordCore.roleUBits]
    exact cutQ_twOut_plain I R hR C₀ RQℓ hRQℓ e qL qR Γc Pt hPj hcomm t b d _ r false _
  · intro kt t r b d o
    rw [huC, physRoles_roleOf_coupon]
    simp only [CutRecordCore.roleUBits, refConfig, refTag, ite_self]
    exact cutQ_twOut_single I R hR C₀ RQℓ hRQℓ e qL qR Pt hPj _ false 0 _ _ t r b d _ (isSortT_odd PRo o) r.2.1.2
      (by rw [withReaders_output_coupon]; exact cutSigOut_edge T R o)
      (cutQ_OPj_edge I R hR Pt t r o) rfl (hbEL o _ b d)
  · intro kt t r b d o
    rw [huC, physRoles_roleOf_coupon]
    simp only [CutRecordCore.roleUBits, refConfig, refTag, ite_self]
    exact cutQ_twOut_single I R hR C₀ RQℓ hRQℓ e qL qR Pt hPj _ true 0 _ _ t r b d _ (isSortT_odd PRo o) r.2.1.2
      (by rw [withReaders_output_coupon]; exact cutSigOut_edge T R o)
      (cutQ_OPj_edge I R hR Pt t r o) rfl (hbER o _ b d)


/-- **The bit law of an edge depends on the grading only at the odd letters**: its input is the odd letter. -/
theorem bitLawEdge_congr (qL qR : LetterOps (Rg := I.Rg)) (qLE qRE : Bool → LetterOps (Rg := I.Rg))
    (qG qG' : LetterOps (Rg := I.Rg))
    (h : ∀ (o : Bool) (a b : I.J₀), qG (cutL (.odd o)) () 0 0 a b = qG' (cutL (.odd o)) () 0 0 a b)
    (hED : BitLawEdge T I.Pp qL qR qLE qRE qG) : BitLawEdge T I.Pp qL qR qLE qRE qG' := by
  intro extra R' o h' a c
  have key : ∀ Q : LetterOps (Rg := I.Rg),
      cutShape T R' I.Pp (fun y i p q a b => Q y i p q a b * qG y i p q a b) (cutSigIn T R' (.edge o)) 0 () 0 0 a c =
        cutShape T R' I.Pp (fun y i p q a b => Q y i p q a b * qG' y i p q a b) (cutSigIn T R' (.edge o)) 0 () 0 0 a
          c := fun Q => by
    rw [cutSigIn_edge T R' o]
    refine congrFun (congrFun (shapeAt_congr I.Pp.fibre (someL (physLetterT T R')) _ _ _ 0 (by simp) ?_) a) c
    funext a' b'
    exact congrArg (Q _ () 0 0 a' b' * ·) (h o a' b')
  exact ⟨by rw [← key qR]; exact (hED R' o h' a c).1, by rw [← key qL]; exact (hED R' o h' a c).2⟩

end TwistLaws

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
