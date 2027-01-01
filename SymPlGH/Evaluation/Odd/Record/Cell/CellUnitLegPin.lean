module

public import SymPlGH.Evaluation.Odd.Record.JointRightOfLeft
public import SymPlGH.Evaluation.Odd.Record.Cell.CellJZFreeUnitPair
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJProbeLiteral
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJGramPlanar
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegUnitR
public import SymPlGH.Evaluation.Odd.Record.Cell.CellChartCounitKills
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The two unit legs of the host read at the copied pin (Lemma 15.17)

Lemma 15.17 (the two position maps: a vector beside the unit of the host).

At the copied pin `o`, the block `B_(o o)` of the passage of the pins past the wire twins fixes the probe range
(`probeRange_cut_fix`), and the unit `η` of the host on the wire twins lies in the probe range (`hostWireUnit_range`);
so the blocks `B_(x o)` with `x ≠ o` kill both. Hence, read at `o`:
* `ρ⁻¹ (g ⊗ η)` is `g ⊗ η` for every `g` fixed by `B_(o o)`, in particular for the probe range:
  `d₁ = unitInSecond η` on the probe range (`pinRead_rightUnitLeg`, `pinRead_rightUnitLeg_probeRange`);
* `λ⁻¹ (η ⊗ g)` is `η ⊗ g` for every actual `g`, in particular `λ⁻¹ (η ⊗ 1) = unitInFirst η`
  (`pinRead_leftUnitLeg`, `pinRead_leftUnitLeg_id`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record
open scoped Kronecker

section Generic

variable {Z P A : Type} [Fintype Z] [DecidableEq Z] [Fintype P] [DecidableEq P] [Fintype A]

/-- **A column of checkerboard blocks kills what the diagonal block fixes**: if `B_(o o) G = G` then
`B_(x o) G = if x = o then G else 0`. -/
theorem block_mul_of_diag_fix (c : Matrix (Z × P) (P × Z) ℂ) (hc : CheckerboardBlockProjections c) (o x : P)
    (G : Matrix Z A ℂ) (hG : passageBlock c o o * G = G) :
    passageBlock c x o * G = if x = o then G else 0 := by
  calc passageBlock c x o * G = passageBlock c x o * (passageBlock c o o * G) := by rw [hG]
    _ = (passageBlock c x o * passageBlock c o o) * G := (Matrix.mul_assoc _ _ _).symm
    _ = if x = o then G else 0 := by
        rw [hc.columnProduct o x o]
        split_ifs with h
        · subst h; exact hG
        · exact Matrix.zero_mul _

/-- **A sum over the pins of a column of blocks against a fixed block collapses to the copied pin.** -/
theorem sum_block_collapse (c : Matrix (Z × P) (P × Z) ℂ) (hc : CheckerboardBlockProjections c) (o : P)
    (G : Matrix Z A ℂ) (hG : passageBlock c o o * G = G) (u : P → ℂ) (a : Z) (w : A) :
    ∑ x, (∑ a', passageBlock c x o a a' * G a' w) * u x = G a w * u o := by
  have hx : ∀ x, (∑ a', passageBlock c x o a a' * G a' w) = if x = o then G a w else 0 := fun x => by
    have e := congrFun (congrFun (block_mul_of_diag_fix c hc o x G hG) a) w
    rw [Matrix.mul_apply] at e
    rw [e]; split_ifs <;> rfl
  simp only [hx, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- A vector fixed by a projection fixed by a block is fixed by the block. -/
theorem mulVec_fix_of_range {B PR : Matrix Z Z ℂ} {η : Z → ℂ} (hB : B * PR = PR) (hη : PR *ᵥ η = η) :
    B *ᵥ η = η := by
  rw [← hη, Matrix.mulVec_mulVec, hB]

/-- The entry at one pin of a product with a column that vanishes off that pin. -/
theorem pin_mul_apply {W V : Type} [Fintype W] [Fintype V] (M : Matrix (P × Z) (P × W) ℂ)
    (v : Matrix (P × W) (P × V) ℂ) (o : P) (hv : ∀ s, s ≠ o → ∀ c e, v (s, c) (o, e) = 0) (a : Z) (e : V) :
    (M * v) (o, a) (o, e) = ∑ c, M (o, a) (o, c) * v (o, c) (o, e) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single o
    (fun s _ hs => Finset.sum_eq_zero fun c _ => by rw [hv s hs c e, mul_zero]) (by simp)]

/-- **Compressed collapse of a column of blocks**: if the first leg of `E` is fixed by the diagonal block `B_(o o)`,
then `Σ_(a, b) conj E((a, b), k) Σ_x B_(x o)(a, w) u_x(b) = Σ_(a, b) conj E((a, b), k) [a = w] u_o(b)`. -/
theorem compressed_block_collapse {Z' J : Type} [Fintype Z'] (c : Matrix (Z × P) (P × Z) ℂ)
    (hc : CheckerboardBlockProjections c) (o : P) (E : Matrix (Z × Z') J ℂ)
    (hE : ∀ a b k, ∑ c', passageBlock c o o a c' * E (c', b) k = E (a, b) k) (u : P → Z' → ℂ) (k : J) (w : Z) :
    ∑ ab : Z × Z', star (E ab k) * ∑ x, passageBlock c x o ab.1 w * u x ab.2 =
      ∑ ab : Z × Z', star (E ab k) * (if ab.1 = w then u o ab.2 else 0) := by
  have hv : ∀ b, (fun a => star (E (a, b) k)) ᵥ* passageBlock c o o = fun a => star (E (a, b) k) := by
    intro b
    funext a
    rw [Matrix.vecMul, dotProduct, ← hE a b k, star_sum]
    refine Finset.sum_congr rfl fun c' _ => ?_
    have hh := congrFun (congrFun (hc.hermitian o o).eq c') a
    rw [Matrix.conjTranspose_apply] at hh
    rw [star_mul', ← hh, mul_comm]
  have hx : ∀ b x, ∑ a, star (E (a, b) k) * passageBlock c x o a w =
      if x = o then star (E (w, b) k) else 0 := by
    intro b x
    have e1 : ∑ a, star (E (a, b) k) * passageBlock c x o a w =
        ((fun a => star (E (a, b) k)) ᵥ* passageBlock c x o) w := rfl
    rw [e1, ← hv b, Matrix.vecMul_vecMul, hc.columnProduct o o x]
    by_cases h : x = o
    · subst h; rw [ite_eq_left rfl, ite_eq_left rfl, hv b]
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h, Matrix.vecMul_zero]; rfl
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  have e2 : ∀ x, ∑ a, star (E (a, b) k) * (passageBlock c x o a w * u x b) =
      (if x = o then star (E (w, b) k) else 0) * u x b := fun x => by
    rw [← hx b x, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by ring
  simp only [e2, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_ite, mul_zero,
    Finset.sum_ite_eq]

end Generic

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.LObjY Notation.AlphY Notation.ExtCY_2 Notation.CBaseY Notation.EActY Notation.CRY
  Notation.CRc Notation.EDagY Notation.AWY Notation.PosEY Notation.UReal Notation.inclTF Notation.probeLetters
  Notation.XW Notation.CrossEY Notation.MuCY Notation.cSY



set_option maxHeartbeats 1200000 in
/-- The probe range read at the copied pin is fixed by the block of the copied pin. -/
theorem probeRange_pinFix :
    passageBlock (cellPairPassMat Y (XW)) (cellPairPt S) (cellPairPt S) *
        (Matrix.of fun c w => pairReadAll Y (probeRange Y) (cellPairPt S, c) (cellPairPt S, w)) =
      Matrix.of fun c w => pairReadAll Y (probeRange Y) (cellPairPt S, c) (cellPairPt S, w) := by
  ext a b
  have e := probeRange_cut_fix Y a b
  rw [(cellPtRead Y).passCut_eq_passageBlock (cellPairPassMat_checkerboard Y (XW))] at e
  rw [Matrix.mul_apply, Matrix.of_apply]
  exact e

/-- The copied row of the unit of the host on the wire twins lies in the probe range read at the copied pin. -/
theorem hostWireUnit_probeFix :
    (Matrix.of fun c w => pairReadAll Y (probeRange Y) (cellPairPt S, c) (cellPairPt S, w) :
      Matrix (Fine.wordTy (YB) ((CBaseY) (XW))) (Fine.wordTy (YB) ((CBaseY) (XW))) ℂ) *ᵥ
        pairStateBlock Y (hostWireUnit Y) = pairStateBlock Y (hostWireUnit Y) := by
  funext a
  have e0 := congrArg (fun f : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ XW =>
    pairReadAll Y f (cellPairPt S, a) (cellPairPt S, ())) (hostWireUnit_range Y)
  have e1 := congrFun (congrFun (pairReadAll_comp Y (hostWireUnit_actual Y) (probeRange_actual Y))
    (cellPairPt S, a)) (cellPairPt S, ())
  have e2 := pin_mul_apply (pairReadAll Y (probeRange Y)) (pairReadAll Y (hostWireUnit Y)) (cellPairPt S)
    (fun s hs c e => pairReadAll_pinDiag Y (hostWireUnit_actual Y) hs c e) a ()
  exact e2.symm.trans (e1.symm.trans e0)

/-- **The copied row of the unit of the host on the wire twins is fixed by the block of the copied pin.** -/
theorem hostWireUnit_pinFix :
    passageBlock (cellPairPassMat Y (XW)) (cellPairPt S) (cellPairPt S) *ᵥ pairStateBlock Y (hostWireUnit Y) =
      pairStateBlock Y (hostWireUnit Y) :=
  mulVec_fix_of_range (probeRange_pinFix Y) (hostWireUnit_probeFix Y)

set_option maxHeartbeats 800000 in
/-- **The second position map read at the copied pin**: for every actual `g : U → V`,
`λ⁻¹ (η ⊗ g)` read at `o` is `η(a) g(o)(b, w)`. -/
theorem pinRead_leftUnitLeg {U V : Detectors.Alpha.AWords (LObjY)} (hU : cellWireWords Y U) {g : U ⟶ V}
    (hg : g.hom ∈ (EActY).actual) (a : Fine.wordTy (YB) ((CBaseY) (XW))) (b : Fine.wordTy (YB) ((CBaseY) V))
    (w : Fine.wordTy (YB) ((CBaseY) U)) :
    pairReadAll Y ((λ_ U).inv ≫ (hostWireUnit Y ⊗ₘ g)) (cellPairPt S, (cellAppendEquiv Y (XW) V).symm (a, b))
        (cellPairPt S, w) =
      pairStateBlock Y (hostWireUnit Y) a * pairReadAll Y g (cellPairPt S, b) (cellPairPt S, w) := by
  have hT := actual_tensorHom_cell Y (hostWireUnit_actual Y) hg
  have hc := pairReadAll_comp Y (f := (λ_ U).inv) (g := hostWireUnit Y ⊗ₘ g) (ActualClass.leftUnitor_inv_mem _) hT
  have hl := pairReadAll_leftUnitor_inv Y hU
  have hm := hc.trans ((congrArg (pairReadAll Y (hostWireUnit Y ⊗ₘ g) * ·) hl).trans (Matrix.mul_one _))
  have ht := congrFun (congrFun (pairReadAll_tensorHom Y (hostWireUnit_actual Y) hg) (cellPairPt S, (a, b)))
    (cellPairPt S, ((), w))
  have hb := congrFun (congrFun (pointBlock_tensorRule (cellPairPassMat_checkerboard Y (XW))
    (h := pairReadAll Y g) (fun x x' u w h => pairReadAll_pinDiag Y hg h u w) (pairReadAll Y (hostWireUnit Y))
    (cellPairPt S)) (a, b)) ((), w)
  have hap := tensorRule_block_apply (cellPairPassMat Y (XW)) (pairReadAll Y g) (pairReadAll Y (hostWireUnit Y))
    (cellPairPt S) a b () w
  have hG : passageBlock (cellPairPassMat Y (XW)) (cellPairPt S) (cellPairPt S) *
      (Matrix.of fun c (_ : Unit) => pairStateBlock Y (hostWireUnit Y) c) =
      Matrix.of fun c (_ : Unit) => pairStateBlock Y (hostWireUnit Y) c := by
    ext c u
    rw [Matrix.mul_apply, Matrix.of_apply]
    exact congrFun (hostWireUnit_pinFix Y) c
  have hcol := sum_block_collapse (cellPairPassMat Y (XW)) (cellPairPassMat_checkerboard Y (XW)) (cellPairPt S)
    (Matrix.of fun c (_ : Unit) => pairStateBlock Y (hostWireUnit Y) c) hG
    (fun x => pairReadAll Y g (x, b) (x, w)) a ()
  refine (congrFun (congrFun hm _) _).trans (ht.trans (hb.trans (hap.trans ?_)))
  exact hcol

set_option maxHeartbeats 400000 in
/-- **The second position map on the wire twins read at the copied pin is `unitInFirst η`**. -/
theorem pinRead_leftUnitLeg_id :
    (Matrix.of fun (ab : Fine.wordTy (YB) ((CBaseY) (XW)) × Fine.wordTy (YB) ((CBaseY) (XW)))
        (w : Fine.wordTy (YB) ((CBaseY) (XW))) =>
      pairReadAll Y ((λ_ (XW)).inv ≫ (hostWireUnit Y ⊗ₘ 𝟙 (XW)))
        (cellPairPt S, (cellAppendEquiv Y (XW) (XW)).symm ab) (cellPairPt S, w)) =
      ComplexRecordData.unitInFirst (pairStateBlock Y (hostWireUnit Y)) := by
  ext ab w
  refine (pinRead_leftUnitLeg Y (U := XW) (V := XW) (xw_wire Y) (g := 𝟙 (XW))
    ((EActY).id_mem (Detectors.Alpha.aread (LObjY) (XW))) ab.1 ab.2 w).trans ?_
  rw [pairReadAll_id_wire Y (xw_wire Y)]
  simp only [ComplexRecordData.unitInFirst, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq, true_and, mul_ite,
    mul_one, mul_zero]

set_option maxHeartbeats 400000 in
/-- **The first position map on the wire twins, compressed by rows whose first leg the copied block fixes**: `Σ_(a, b) conj E((a, b), k) d₁((a, b), w) = Σ_(a, b) conj E((a, b), k) unitInSecond η ((a, b), w)`
for `d₁ = ρ⁻¹ (1 ⊗ η)` read at the copied pin. -/
theorem pinRead_rightUnitLeg_compressed {J : Type}
    (E : Matrix (Fine.wordTy (YB) ((CBaseY) (XW)) × Fine.wordTy (YB) ((CBaseY) (XW))) J ℂ)
    (hE : ∀ a b k, ∑ c, passageBlock (cellPairPassMat Y (XW)) (cellPairPt S) (cellPairPt S) a c * E (c, b) k =
      E (a, b) k) (k : J) (w : Fine.wordTy (YB) ((CBaseY) (XW))) :
    ∑ ab, star (E ab k) * pairReadAll Y ((ρ_ (XW)).inv ≫ (𝟙 (XW) ⊗ₘ hostWireUnit Y))
        (cellPairPt S, (cellAppendEquiv Y (XW) (XW)).symm ab) (cellPairPt S, w) =
      ∑ ab, star (E ab k) * ComplexRecordData.unitInSecond (pairStateBlock Y (hostWireUnit Y)) ab w := by
  have hid := pairReadAll_id_wire Y (xw_wire Y)
  have hr : ∀ ab : Fine.wordTy (YB) ((CBaseY) (XW)) × Fine.wordTy (YB) ((CBaseY) (XW)),
      pairReadAll Y ((ρ_ (XW)).inv ≫ (𝟙 (XW) ⊗ₘ hostWireUnit Y))
        (cellPairPt S, (cellAppendEquiv Y (XW) (XW)).symm ab) (cellPairPt S, w) =
      ∑ x, passageBlock (cellPairPassMat Y (XW)) x (cellPairPt S) ab.1 w * unitLegL Y (hostWireUnit Y) x ab.2 := by
    rintro ⟨a, b⟩
    have h0 := pairReadAll_freePair Y (U := XW) (X₁ := XW) (X₂ := XW) (g := 𝟙 (XW))
      ((EActY).id_mem (Detectors.Alpha.aread (LObjY) (XW))) (hostWireUnit_actual Y) (cellPairPt S) a b w
    refine h0.trans (Finset.sum_congr rfl fun x _ => ?_)
    refine congrArg (· * unitLegL Y (hostWireUnit Y) x b) ?_
    rw [hid]
    simp only [Matrix.one_apply, Prod.mk.injEq, true_and, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  refine (Finset.sum_congr rfl fun ab _ => congrArg (star (E ab k) * ·) (hr ab)).trans ?_
  refine (compressed_block_collapse (cellPairPassMat Y (XW)) (cellPairPassMat_checkerboard Y (XW)) (cellPairPt S) E
    hE (fun x b => unitLegL Y (hostWireUnit Y) x b) k w).trans ?_
  refine Finset.sum_congr rfl fun ab _ => ?_
  simp only [ComplexRecordData.unitInSecond, Matrix.of_apply]
  rfl

end RNatCell

end SymPlGH.Evaluation.Odd.Record
