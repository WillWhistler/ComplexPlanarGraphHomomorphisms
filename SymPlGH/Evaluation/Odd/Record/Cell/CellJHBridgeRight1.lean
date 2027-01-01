module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellJHBridgeLeft
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCableSort
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCutHBridge
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJLetterData
public import SymPlGH.Decision.Spaces.Pair.UnitAction
public import SymPlGH.Evaluation.Odd.Chains.PtReadCableCol
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The passage of the cut code at the copied pin is the passage of the form (Lemma 15.17)

See Section 15.

* `jWordCode_off_pin`: the copy of a code on the word of two host letters at a pin `t ≠ t₀` never reaches the copied
  pin `t₀` past the word: the positions act equally at both ends of the word (`pairRead_copied`).
* `hostCableHat`: the host cable of a code conjugated into the wire twins; it reads as the host cable.
* `hostCableHat_off_pin`: read at a pin `t ≠ t₀`, between a row arriving at `t₀` past the letters and fixed at `t₀`
  past the word, and a column of the code at `t` beside a column of the probes at `t₀`, the host cable is `0`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.LObjY Notation.AlphY Notation.ExtCY_2 Notation.CBaseY Notation.EActY Notation.CRY
  Notation.CRc Notation.EDagY Notation.AWY Notation.PosEY Notation.UReal Notation.inclTF Notation.probeLetters
  Notation.XW Notation.CrossEY Notation.MuCY Notation.Pair3Y Notation.cSY Notation.adjTF Notation.X2 Notation.PBY
  Notation.WlY

variable {e : Y.jWord ⟶ Y.jWord} {mu : Y.jWord ⊗ Y.jWord ⟶ Y.jWord}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ Y.jWord}

/-! ### The copies of a code at the pins other than the copied pin -/

set_option maxHeartbeats 1600000 in
/-- **The columns of the isometry of a code at a pin are fixed by the reading of its projection there.** -/
theorem jWordCode_rd_fix_at (K : CellWordCode Y Y.jWord e mu u) (y : K.codeR.H) (t : oneSlotPt S)
    (V : Fine.wordTy (YB) ((CBaseY) Y.jWord)) :
    ∑ m, pairReadAll Y e (t, V) (t, m) *
        K.embR (((Equiv.refl (oneSlotPt S)).prodCongr (cellKeptEquiv Y Y.jWord)).symm (t, m)) y =
      K.embR (((Equiv.refl (oneSlotPt S)).prodCongr (cellKeptEquiv Y Y.jWord)).symm (t, V)) y := by
  have h1 : ∑ o, (K.embR * K.embRᴴ) (((Equiv.refl (oneSlotPt S)).prodCongr (cellKeptEquiv Y Y.jWord)).symm (t, V)) o *
      K.embR o y = K.embR (((Equiv.refl (oneSlotPt S)).prodCongr (cellKeptEquiv Y Y.jWord)).symm (t, V)) y := by
    rw [← Matrix.mul_apply, Matrix.mul_assoc, K.embR_iso, Matrix.mul_one]
  rw [K.embR_range, rhat_eq_pairReadAll,
    ← Equiv.sum_comp ((Equiv.refl (oneSlotPt S)).prodCongr (cellKeptEquiv Y Y.jWord)).symm] at h1
  simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply] at h1
  rw [Fintype.sum_prod_type] at h1
  rw [Finset.sum_eq_single t (fun t' _ ht => Finset.sum_eq_zero fun m _ => by
      rw [pairReadAll_diag Y K.he _ _ (Ne.symm ht), zero_mul])
    (fun h => absurd (Finset.mem_univ _) h)] at h1
  exact h1

/-- A matrix of the pins and coordinates after the identity of the pins beside a block of the coordinates. -/
theorem oneKron_pinRow_apply {T A : Type} [Fintype T] [DecidableEq T] [Fintype A] {Z : Type}
    (B : Matrix A A ℂ) (M : Matrix (T × A) Z ℂ) (t : T) (a : A) (z : Z) :
    (((1 : Matrix T T ℂ) ⊗ₖ B) * M) (t, a) z = ∑ a', B a a' * M (t, a') z := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]

set_option maxHeartbeats 4000000 in
/-- **The copy of a code on the word of two host letters at a pin other than the copied pin never reaches the copied
pin past the word** (Lemma 15.17): the block of the passage of the points from `t` to `t₀`
kills the columns of the isometry at `t`, since the copied point passes every reading into the word literally. -/
theorem jWordCode_off_pin (K : CellWordCode Y Y.jWord e mu u) (y : K.codeR.H) {t : oneSlotPt S}
    (ht : t ≠ cellPairPt S) (a' : Fine.wordTy (YB) ((CBaseY) (X2))) :
    ∑ a, (cellPtRead Y).passCut (X2) (cellPairPt S) t a' a *
        K.embR (((Equiv.refl (oneSlotPt S)).prodCongr (cellKeptEquiv Y Y.jWord)).symm (t, a)) y = 0 := by
  set Pc := Fine.wordCar (PBY) ((CBaseY) Y.jWord) with hPc
  set Rt : Matrix (Fine.wordTy (YB) ((CBaseY) Y.jWord)) (Fine.wordTy (YB) ((CBaseY) Y.jWord)) ℂ :=
    fun a b => pairReadAll Y e (t, a) (t, b) with hRt
  have hside : ∀ (s : Bool) (z : S.outer.X s), z ≠ copiedPt S s →
      passageBlock (Pc.pass s) (copiedPt S s) z * Rt = 0 := by
    intro s z hz
    have hoff : ∀ x, x ≠ copiedPt S s → passageBlock (Pc.pass s) x (copiedPt S s) * Rt = 0 := by
      intro x hx
      have h := pairRead_copied (Y := Y) Y.jWord_posComm K.he s hx
      ext a b
      have e1 := congrFun (congrFun h (t, a)) (t, b)
      rw [oneKron_pinRow_apply] at e1
      rw [Matrix.mul_apply]
      exact e1
    have hfix := block_fix_of_off (Pc.pass s) (Pc.magic s) (copiedPt S s) Rt hoff
    exact block_in_off_of_fix (Pc.pass s) (Pc.magic s) hfix hz
  set Ψ : Matrix (Fine.wordTy (YB) ((CBaseY) Y.jWord)) Unit ℂ := fun a _ =>
    K.embR (((Equiv.refl (oneSlotPt S)).prodCongr (cellKeptEquiv Y Y.jWord)).symm (t, a)) y with hΨ
  have hRΨ : Rt * Ψ = Ψ := by
    ext a o
    rw [Matrix.mul_apply]
    exact jWordCode_rd_fix_at Y K y t a
  have hblock : passageBlock (pairPassage Pc) (cellPairPt S) t =
      passageBlock (Pc.pass false) (copiedPt S false) t.1 * passageBlock (Pc.pass true) (copiedPt S true) t.2 :=
    rfl
  have hzero : passageBlock (pairPassage Pc) (cellPairPt S) t * Ψ = 0 := by
    rw [hblock, ← hRΨ]
    by_cases h2 : t.2 = copiedPt S true
    · have h1 : t.1 ≠ copiedPt S false := fun h1 => ht (Prod.ext h1 h2)
      rw [outer_blocks_commute Pc, Matrix.mul_assoc, ← Matrix.mul_assoc _ Rt, hside false t.1 h1, Matrix.zero_mul,
        Matrix.mul_zero]
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ Rt, hside true t.2 h2, Matrix.zero_mul, Matrix.mul_zero]
  have hb : (cellPtRead Y).passCut (X2) (cellPairPt S) t = passageBlock (pairPassage Pc) (cellPairPt S) t :=
    ((cellPtRead Y).passCut_eq_passageBlock (cellPairPassMat_checkerboard Y (X2)) (cellPairPt S) t).trans
      (congrArg (fun P => passageBlock P (cellPairPt S) t) (cellPairPassMat_eq_pairPassage Y Y.jWord))
  have h := congrFun (congrFun hzero a') ()
  rw [Matrix.mul_apply, ← hb] at h
  exact h

/-- A map tensored beside, followed by the retraction and the map whiskered on the right, when the map is split by
the retraction. -/
theorem tensor_whiskerRight_retract {C : Type*} [Category C] [MonoidalCategory C] {A B A' Z : C} (i : A ⟶ B)
    (r : B ⟶ A) (J : A' ⟶ Z) (hir : i ≫ r = 𝟙 A) : (i ⊗ₘ J) ≫ ((r ≫ i) ▷ Z) = i ⊗ₘ J := by
  rw [← MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom, ← Category.assoc, hir,
    Category.id_comp, Category.comp_id]

/-! ### The cuts of the points arriving at the copied pin past a juxtaposition of words in the wire -/

/-- The position at the right end of a juxtaposition acts on the second word. -/
theorem unitRight_tensor_eq (z : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ 𝟙_ (Detectors.Alpha.AWords (LObjY)))
    (A B : Detectors.Alpha.AWords (LObjY)) : unitRight z (A ⊗ B) = A ◁ unitRight z B :=
  SymPlGH.Decision.Spaces.Pair.ract_tensor z A B

set_option maxHeartbeats 1600000 in
/-- **The cut of the points arriving at the copied pin past two words in the wire** factors through the points reached
past the first word. -/
theorem passCut_cellTensor {A B : Detectors.Alpha.AWords (LObjY)} (hA : cellWireWords Y A) (hB : cellWireWords Y B)
    (t : oneSlotPt S) (a a' : Fine.wordTy (YB) ((CBaseY) A)) (b b' : Fine.wordTy (YB) ((CBaseY) B)) :
    (cellPtRead Y).rd (unitRight (cellPosAW Y) (A ⊗ B)) (t, (cellPtRead Y).pt A B a b)
        (t, (cellPtRead Y).pt A B a' b') =
      ∑ s, (cellPtRead Y).passCut A s t a a' * (cellPtRead Y).passCut B (cellPairPt S) s b b' := by
  have hAB : cellWireWords Y (A ⊗ B) := (cellPtRead Y).wire_tensor hA hB
  rw [rd_unitRight_cellPosAW_at Y hAB t]
  refine (cellPtRead Y).passCut_tensor hA (unitRight_cellPosAW_actual Y B) (cellPairPt S) t
    (fun s y y' => rd_unitRight_cellPosAW_at Y hB s y y') (fun y y' => ?_) a a' b b'
  rw [← unitRight_tensor_eq]
  exact rd_unitRight_cellPosAW_at Y hAB t y y'

/-! ### The host cable conjugated into the wire twins -/

/-- **The host cable of a code on the word of two host letters, conjugated into the wire twins on the word of the
code.** -/
abbrev hostCableHat (Pp : LetterPasses (AlphY) Y.jWord e.hom e.hom mu.hom u.hom) :
    (X2) ⊗ (WlY) ⟶ (WlY) ⊗ (X2) :=
  InducedCategory.homMk ((((adjTF) ⊗ₘ (adjTF)) ⊗ₘ 𝟙 (Detectors.Alpha.aread (LObjY) (WlY))) ≫
    (hostCable Y Pp ((AlphY).rword probeLetters)).hom ≫
      (𝟙 (Detectors.Alpha.aread (LObjY) (WlY)) ⊗ₘ ((inclTF) ⊗ₘ (inclTF))))

set_option maxHeartbeats 16000000 in
/-- The realization of the conjugated host cable is the realization of the host cable. -/
theorem realize_hostCableHat (Pp : LetterPasses (AlphY) Y.jWord e.hom e.hom mu.hom u.hom) :
    (AlphY).realize (hostCableHat Y Pp).hom = (AlphY).realize (hostCable Y Pp ((AlphY).rword probeLetters)).hom := by
  have hA : (EDagY).adjoint (((inclTF) ⊗ₘ (inclTF)) ⊗ₘ 𝟙 (Detectors.Alpha.aread (LObjY) (WlY))) =
      ((adjTF) ⊗ₘ (adjTF)) ⊗ₘ 𝟙 (Detectors.Alpha.aread (LObjY) (WlY)) := by
    simp only [ReadWords.adjoint_tensorHom', (EDagY).adjoint_id]
  have hs : (((inclTF) ⊗ₘ (inclTF)) ⊗ₘ 𝟙 (Detectors.Alpha.aread (LObjY) (WlY))) ≫
      (AlphY).rincl ((X2) ⊗ (WlY)) = (AlphY).rincl (Y.jWord ⊗ (WlY)) := by
    have e1 : (AlphY).rincl ((X2) ⊗ (WlY)) = ((AlphY).rincl (X2) ⊗ₘ (AlphY).rincl (WlY)) ≫
        ((ExtCY).appendIso ((AlphY).rword (X2)) ((AlphY).rword (WlY))).inv := rfl
    have e2 : (AlphY).rincl (Y.jWord ⊗ (WlY)) = ((AlphY).rincl Y.jWord ⊗ₘ (AlphY).rincl (WlY)) ≫
        ((ExtCY).appendIso ((AlphY).rword (X2)) ((AlphY).rword (WlY))).inv := rfl
    rw [e1, e2, tensor_tensor_comp]
    erw [rincl_probe_pair Y, Category.id_comp]
  have ht : (𝟙 (Detectors.Alpha.aread (LObjY) (WlY)) ⊗ₘ ((inclTF) ⊗ₘ (inclTF))) ≫
      (AlphY).rincl ((WlY) ⊗ (X2)) = (AlphY).rincl ((WlY) ⊗ Y.jWord) := by
    have e1 : (AlphY).rincl ((WlY) ⊗ (X2)) = ((AlphY).rincl (WlY) ⊗ₘ (AlphY).rincl (X2)) ≫
        ((ExtCY).appendIso ((AlphY).rword (WlY)) ((AlphY).rword (X2))).inv := rfl
    have e2 : (AlphY).rincl ((WlY) ⊗ Y.jWord) = ((AlphY).rincl (WlY) ⊗ₘ (AlphY).rincl Y.jWord) ≫
        ((ExtCY).appendIso ((AlphY).rword (WlY)) ((AlphY).rword (X2))).inv := rfl
    rw [e1, e2, tensor_tensor_comp]
    conv_lhs => enter [1, 2]; erw [rincl_probe_pair Y]
    rw [Category.id_comp]
  have e1 := adjoint_conj_comp (EDagY) hA (hostCable Y Pp ((AlphY).rword probeLetters)).hom
    (𝟙 (Detectors.Alpha.aread (LObjY) (WlY)) ⊗ₘ ((inclTF) ⊗ₘ (inclTF))) ((AlphY).rincl ((X2) ⊗ (WlY)))
    ((AlphY).rincl ((WlY) ⊗ (X2)))
  have e2 := congrArg₂ (fun x z => (EDagY).adjoint x ≫ (hostCable Y Pp ((AlphY).rword probeLetters)).hom ≫ z) hs ht
  have e3 := e1.trans e2
  exact e3

set_option maxHeartbeats 16000000 in
/-- **The conjugated host cable reads as the host cable** (Lemma 15.17). -/
theorem pairReadAll_hostCableHat (Pp : LetterPasses (AlphY) Y.jWord e.hom e.hom mu.hom u.hom) :
    pairReadAll Y (hostCableHat Y Pp) = pairReadAll Y (hostCable Y Pp ((AlphY).rword probeLetters)) := by
  unfold pairReadAll cellLastRead
  conv_lhs => rw [realize_hostCableHat Y Pp]
  rfl

/-! ### The conjugated host cable off the copied pin -/

/-- The reading of the projection of a code at the copied pin is self-adjoint. -/
theorem jWordCode_rd_star (K : CellWordCode Y Y.jWord e mu u) (a b : Fine.wordTy (YB) ((CBaseY) Y.jWord)) :
    star (pairReadAll Y e (cellPairPt S, a) (cellPairPt S, b)) =
      pairReadAll Y e (cellPairPt S, b) (cellPairPt S, a) := by
  have h : (K.embR * K.embRᴴ)ᴴ = K.embR * K.embRᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [K.embR_range, rhat_eq_pairReadAll] at h
  have e1 := congrFun (congrFun h (((Equiv.refl (oneSlotPt S)).prodCongr (cellKeptEquiv Y Y.jWord)).symm
    (cellPairPt S, b))) (((Equiv.refl (oneSlotPt S)).prodCongr (cellKeptEquiv Y Y.jWord)).symm (cellPairPt S, a))
  simp only [Matrix.conjTranspose_apply, Matrix.submatrix_apply, Equiv.apply_symm_apply] at e1
  exact e1

/-- The cut of the points past a word is self-adjoint. -/
theorem cellPassCut_star (U : Detectors.Alpha.AWords (LObjY)) (t₀ t : oneSlotPt S)
    (y y' : Fine.wordTy (YB) ((CBaseY) U)) :
    star ((cellPtRead Y).passCut U t₀ t y y') = (cellPtRead Y).passCut U t₀ t y' y := by
  simp only [PtRead.passCut, star_sum, star_mul', star_star]
  exact Finset.sum_congr rfl fun z _ => mul_comm _ _

set_option maxHeartbeats 1600000 in
/-- The projection of a code read at the copied pin is fixed by the cut of the points returning past the word, on the
right. -/
theorem jWordCode_rd_cut_fix_right (K : CellWordCode Y Y.jWord e mu u) (v₀ v' : Fine.wordTy (YB) ((CBaseY) (X2))) :
    ∑ v, pairReadAll Y e (cellPairPt S, v₀) (cellPairPt S, v) *
        (cellPtRead Y).passCut (X2) (cellPairPt S) (cellPairPt S) v v' =
      pairReadAll Y e (cellPairPt S, v₀) (cellPairPt S, v') := by
  have hr : (cellPtRead Y).rd (probeConj Y e) = pairReadAll Y e := pairReadAll_probeConj Y e
  have h := probeConj_cut_fix Y K.he v' v₀
  simp only [hr] at h
  calc _ = ∑ v, star ((cellPtRead Y).passCut (X2) (cellPairPt S) (cellPairPt S) v' v *
          pairReadAll Y e (cellPairPt S, v) (cellPairPt S, v₀)) := Finset.sum_congr rfl fun v _ => by
        rw [star_mul', cellPassCut_star, mul_comm]
        exact congrArg (_ * ·) (jWordCode_rd_star Y K _ _).symm
    _ = star (∑ v, (cellPtRead Y).passCut (X2) (cellPairPt S) (cellPairPt S) v' v *
          pairReadAll Y e (cellPairPt S, v) (cellPairPt S, v₀)) := (star_sum _ _).symm
    _ = star (pairReadAll Y e (cellPairPt S, v') (cellPairPt S, v₀)) := congrArg star h
    _ = _ := jWordCode_rd_star Y K _ _

set_option maxHeartbeats 4000000 in
/-- **The conjugated host cable read at a pin `t` other than the copied pin vanishes** between the row of a letter
arriving at `t₀` past the letters and of the projection of the code at `t₀`, and the column of the code at `t` beside
a column of the letters fixed by the return cut at `t₀` (Section 15): the positions at the right ends
commute with the cable, the letters reach `t₀` only from `t₀`, and the code at `t` never reaches `t₀`. -/
theorem hostCableHat_off_pin (K : CellWordCode Y Y.jWord e mu u)
    (Pp : LetterPasses (AlphY) Y.jWord e.hom e.hom mu.hom u.hom) (hC : (hostCableHat Y Pp).hom ∈ (EActY).actual)
    {t : oneSlotPt S} (ht : t ≠ cellPairPt S) (c₁ : Fine.wordTy (YB) ((CBaseY) (WlY)))
    (v₀ : Fine.wordTy (YB) ((CBaseY) (X2))) (y : K.codeR.H) (φ : Fine.wordTy (YB) ((CBaseY) (WlY)) → ℂ)
    (hφ : ∀ w', ∑ w, (cellPtRead Y).passCut (WlY) (cellPairPt S) (cellPairPt S) w' w * φ w = φ w') :
    ∑ x, ∑ v, ∑ a, ∑ w, (cellPtRead Y).pass (WlY) (c₁, cellPairPt S) (t, x) *
        pairReadAll Y e (cellPairPt S, v₀) (cellPairPt S, v) *
        (cellPtRead Y).rd (hostCableHat Y Pp) (t, (cellPtRead Y).pt (WlY) (X2) x v)
          (t, (cellPtRead Y).pt (X2) (WlY) a w) *
        (K.embR (((Equiv.refl (oneSlotPt S)).prodCongr (cellKeptEquiv Y Y.jWord)).symm (t, a)) y * φ w) = 0 := by
  have hX2 := x2_wire Y
  have hWl : cellWireWords Y (WlY) := wireListWord_wire Y _
  have hchW := cellPairPassMat_checkerboard Y (WlY)
  have hbW : ∀ s s', (cellPtRead Y).passCut (WlY) s s' = passageBlock ((cellPtRead Y).pass (WlY)) s s' :=
    fun s s' => (cellPtRead Y).passCut_eq_passageBlock hchW s s'
  have hρ₁ : ∀ s x', ∑ x, (cellPtRead Y).pass (WlY) (c₁, cellPairPt S) (t, x) *
      (cellPtRead Y).passCut (WlY) s t x x' =
      if s = cellPairPt S then (cellPtRead Y).pass (WlY) (c₁, cellPairPt S) (t, x') else 0 := by
    intro s x'
    have h := congrFun (congrFun (hchW.columnProduct t (cellPairPt S) s) c₁) x'
    rw [Matrix.mul_apply] at h
    rw [hbW]
    refine h.trans ?_
    by_cases hs : s = cellPairPt S
    · subst hs; simp [passageBlock]; try rfl
    · simp [Ne.symm hs, hs]; try rfl
  have hφ' : ∀ s w', ∑ w, (cellPtRead Y).passCut (WlY) (cellPairPt S) s w' w * φ w =
      if s = cellPairPt S then φ w' else 0 := by
    intro s w'
    by_cases hs : s = cellPairPt S
    · subst hs; rw [ite_eq_left_of_eq_true _ _ (eq_self _)]; exact hφ w'
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hs)]
      set Φ : Matrix ((cellPtRead Y).ι (WlY)) Unit ℂ := fun w _ => φ w with hΦ
      have hfix : passageBlock ((cellPtRead Y).pass (WlY)) (cellPairPt S) (cellPairPt S) * Φ = Φ := by
        ext w o
        rw [Matrix.mul_apply, ← hbW]
        exact hφ w
      have h := congrFun (congrFun (block_in_off_of_fix _ hchW hfix hs) w') ()
      rw [Matrix.mul_apply] at h
      rw [hbW]
      exact h
  exact (cellPtRead Y).rd_off_pin_eq_zero hC (unitRight_cellPosAW_actual Y _) (unitRight_cellPosAW_actual Y _)
    (unitRight_natural (cellPosAW Y) (hostCableHat Y Pp)) (cellPairPt S) t
    (fun a w a' w' => passCut_cellTensor Y hX2 hWl t a a' w w')
    (fun x v x' v' => passCut_cellTensor Y hWl hX2 t x x' v v')
    (fun x => (cellPtRead Y).pass (WlY) (c₁, cellPairPt S) (t, x))
    (fun v => pairReadAll Y e (cellPairPt S, v₀) (cellPairPt S, v))
    (fun a => K.embR (((Equiv.refl (oneSlotPt S)).prodCongr (cellKeptEquiv Y Y.jWord)).symm (t, a)) y) φ
    hρ₁ (jWordCode_rd_cut_fix_right Y K v₀) (jWordCode_off_pin Y K y ht) hφ'

/-! ### The passage `r_(J,C)` on the wire twins against the conjugated host cable at the copied pin -/

/-- **The realization of the wire twin of the two probes into the word of the realization list of the probes**: the
adjoint of the probes followed by the realization into the word of the list. -/
abbrev probeWireIncl : (XW) ⟶ (WlY) := probeAdjS Y ≫ hostWireIncl Y probeLetters

/-- The probe wire inclusion is actual. -/
theorem probeWireIncl_actual : (probeWireIncl Y).hom ∈ (EActY).actual :=
  (EActY).comp_mem (probeAdjS_actual Y) (hostWireIncl_actual Y probeLetters)

set_option maxHeartbeats 8000000 in
/-- The realization of the probes in their wire twin realizes as the identity of the probes. -/
theorem realize_probeIncl : (AlphY).realize (probeIncl Y).hom = (AlphY).realize (𝟙 (Detectors.Alpha.aread (LObjY)
    probeLetters)) := by
  show (EDagY).adjoint ((AlphY).rincl probeLetters) ≫ (inclTF) ≫ (AlphY).rincl (XW) =
    (EDagY).adjoint ((AlphY).rincl probeLetters) ≫ 𝟙 _ ≫ (AlphY).rincl probeLetters
  exact congrArg ((EDagY).adjoint ((AlphY).rincl probeLetters) ≫ ·)
    (((congrArg ((inclTF) ≫ ·) (rincl_jRealWord_pair Y)).trans (comp_idTensor_comp (inclTF)
      ((ExtCY).appendIso [true, false, true, false] [true, false, true, false]).inv)).trans (Category.id_comp _).symm)

set_option maxHeartbeats 8000000 in
/-- **The realization into the word of the list reads as the range of the probes.** -/
theorem pairReadAll_probeWireIncl : pairReadAll Y (probeWireIncl Y) = pairReadAll Y (probeRange Y) := by
  have h1 : (AlphY).realize (probeWireIncl Y).hom = (AlphY).realize (probeAdjS Y).hom ≫
      (AlphY).realize (𝟙 (Detectors.Alpha.aread (LObjY) probeLetters)) := by
    refine (Detectors.Alpha.Realized.realize_comp (AlphY) (probeAdjS Y).hom (hostWireIncl Y probeLetters).hom).trans ?_
    rw [realize_hostWireIncl Y probeLetters]
    erw [eqToHom_refl, Category.comp_id]
  have h2 : (AlphY).realize (probeRange Y).hom = (AlphY).realize (probeAdjS Y).hom ≫
      (AlphY).realize (𝟙 (Detectors.Alpha.aread (LObjY) probeLetters)) := by
    rw [show probeRange Y = probeAdjS Y ≫ probeIncl Y from congrArg (· ≫ probeIncl Y) (probeAdjS_eq Y)]
    refine (Detectors.Alpha.Realized.realize_comp (AlphY) (probeAdjS Y).hom (probeIncl Y).hom).trans ?_
    rw [realize_probeIncl Y]
  unfold pairReadAll cellLastRead
  rw [h1, h2]
  rfl

set_option maxHeartbeats 8000000 in
/-- The passage `r_(J,C)` on the wire twins outputs its first letter in the range of the probes. -/
theorem probeConjPair3_range : probeConjPair3 Y ≫ (probeRange Y ▷ (X2)) = probeConjPair3 Y := by
  have hr : probeRange Y = probeAdjS Y ≫ probeIncl Y := congrArg (· ≫ probeIncl Y) (probeAdjS_eq Y)
  rw [hr]
  refine InducedCategory.hom_ext ?_
  show ((((adjTF) ⊗ₘ (adjTF)) ⊗ₘ (adjTF)) ≫ (Pair3Y) ≫ ((inclTF) ⊗ₘ ((inclTF) ⊗ₘ (inclTF)))) ≫
      (((adjTF) ≫ (inclTF)) ▷ Detectors.Alpha.aread (LObjY) (X2)) =
    (((adjTF) ⊗ₘ (adjTF)) ⊗ₘ (adjTF)) ≫ (Pair3Y) ≫ ((inclTF) ⊗ₘ ((inclTF) ⊗ₘ (inclTF)))
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
    (tensor_whiskerRight_retract (inclTF) (adjTF) ((inclTF) ⊗ₘ (inclTF)) (probeIncl_adjS Y)))))

set_option maxHeartbeats 8000000 in
/-- **After the conjugated range on the pair, `r_(J,C)` on the wire twins followed by the realization into the word of
the list is that realization beside followed by the conjugated host cable** (B2 on the wire twins). -/
theorem probePair3_cable_map {R : Detectors.Alpha.aread (LObjY) Y.jWord ⟶ Detectors.Alpha.aread (LObjY) Y.jWord}
    (Pp : LetterPasses (AlphY) Y.jWord e.hom e.hom mu.hom u.hom)
    (hB : (R ▷ Detectors.Alpha.aread (LObjY) probeLetters) ≫ (Pair3Y) ≫
        ((hostWireIncl Y probeLetters).hom ▷ Detectors.Alpha.aread (LObjY) Y.jWord) =
      (R ▷ Detectors.Alpha.aread (LObjY) probeLetters) ≫
        (Detectors.Alpha.aread (LObjY) Y.jWord ◁ (hostWireIncl Y probeLetters).hom) ≫
          (hostCable Y Pp ((AlphY).rword probeLetters)).hom) :
    (probeConjR Y R ▷ (XW)) ≫ probeConjPair3 Y ≫ (probeWireIncl Y ▷ (X2)) =
      (probeConjR Y R ▷ (XW)) ≫ ((X2) ◁ probeWireIncl Y) ≫ hostCableHat Y Pp := by
  have h₂ : ((inclTF) ⊗ₘ (inclTF)) ≫ ((adjTF) ⊗ₘ (adjTF)) = 𝟙 _ := by
    rw [tensorHom_comp_tensorHom, probeIncl_adjS Y, MonoidalCategory.id_tensorHom_id]
  exact InducedCategory.hom_ext (conj_passCable R (Pair3Y) (hostCable Y Pp ((AlphY).rword probeLetters)).hom
    (hostWireIncl Y probeLetters).hom ((inclTF) ⊗ₘ (inclTF)) ((adjTF) ⊗ₘ (adjTF)) (inclTF) (adjTF) h₂
    (probeIncl_adjS Y) hB)

set_option maxHeartbeats 8000000 in
/-- **The passage `r_(J,C)` on the wire twins and the conjugated host cable agree at the copied pin on a column of the
code beside a column of the probes** (Lemma 15.17; B2 read at the copied pin): the first output letter of
`r_(J,C)` is in the range of the probes, the realization into the word of the list reads as that range, and the
points pass the code at the copied pin back to it only. -/
theorem probePair3_cols {R : Detectors.Alpha.aread (LObjY) Y.jWord ⟶ Detectors.Alpha.aread (LObjY) Y.jWord}
    (hR : R ∈ (EActY).actual) (he : e.hom = R) (K : CellWordCode Y Y.jWord e mu u)
    (Pp : LetterPasses (AlphY) Y.jWord e.hom e.hom mu.hom u.hom) (hC : (hostCableHat Y Pp).hom ∈ (EActY).actual)
    (hB : (R ▷ Detectors.Alpha.aread (LObjY) probeLetters) ≫ (Pair3Y) ≫
        ((hostWireIncl Y probeLetters).hom ▷ Detectors.Alpha.aread (LObjY) Y.jWord) =
      (R ▷ Detectors.Alpha.aread (LObjY) probeLetters) ≫
        (Detectors.Alpha.aread (LObjY) Y.jWord ◁ (hostWireIncl Y probeLetters).hom) ≫
          (hostCable Y Pp ((AlphY).rword probeLetters)).hom)
    (c : Fine.wordTy (YB) ((CBaseY) (XW))) (v : Fine.wordTy (YB) ((CBaseY) (X2))) (y : K.codeR.H)
    (φ : Fine.wordTy (YB) ((CBaseY) (XW)) → ℂ)
    (hφ : ∀ w, ∑ w', (cellPtRead Y).rd (probeRange Y) (cellPairPt S, w) (cellPairPt S, w') * φ w' = φ w) :
    ∑ V, ∑ w, (cellPtRead Y).rd (probeConjPair3 Y) (cellPairPt S, (cellPtRead Y).pt (XW) (X2) c v)
        (cellPairPt S, (cellPtRead Y).pt (X2) (XW) V w) * (jWordCodeCol Y K y V * φ w) =
      ∑ V, ∑ w, (cellPtRead Y).rd (hostCableHat Y Pp) (cellPairPt S, (cellPtRead Y).pt (WlY) (X2) c v)
        (cellPairPt S, (cellPtRead Y).pt (X2) (WlY) V w) * (jWordCodeCol Y K y V * φ w) := by
  have hr : (cellPtRead Y).rd (probeConjR Y R) = pairReadAll Y e :=
    (congrArg (cellPtRead Y).rd (probeConj_eq_probeConjR Y he).symm).trans (pairReadAll_probeConj Y e)
  have hRψ : ∀ V, ∑ m, (cellPtRead Y).rd (probeConjR Y R) (cellPairPt S, V) (cellPairPt S, m) *
      jWordCodeCol Y K y m = jWordCodeCol Y K y V := by
    intro V; rw [hr]; exact jWordCodeCol_rd_fix Y K y V
  have hX2 : (cellPtRead Y).wire (X2) := (cellPtRead Y).wire_tensor (xw_wire Y) (xw_wire Y)
  have hA1 : (cellPtRead Y).act (probeConjR Y R ▷ (XW)) :=
    (cellPtRead Y).act_whiskerRight (xw_wire Y) (probeConjR_actual Y hR)
  have hq : (cellPtRead Y).act (probeConjPair3 Y) := probeConjPair3_actual Y
  have hι : (cellPtRead Y).act (probeWireIncl Y ▷ (X2)) :=
    (cellPtRead Y).act_whiskerRight hX2 (probeWireIncl_actual Y)
  have hι' : (cellPtRead Y).act ((X2) ◁ probeWireIncl Y) :=
    (cellPtRead Y).act_whiskerLeft hX2 (probeWireIncl_actual Y)
  have hpr := (cellPtRead Y).act_whiskerRight hX2 (probeRange_actual Y)
  have colR : ∀ m, ∑ x, (cellPtRead Y).rd (probeConjR Y R ▷ (XW)) (cellPairPt S, m) (cellPairPt S, x) *
      (jWordCodeCol Y K y ((cellPtRead Y).tens (X2) (XW) x).1 * φ ((cellPtRead Y).tens (X2) (XW) x).2) =
      jWordCodeCol Y K y ((cellPtRead Y).tens (X2) (XW) m).1 * φ ((cellPtRead Y).tens (X2) (XW) m).2 := fun m =>
    ((cellPtRead Y).sum_tens_mul_col (X2) (XW)
      (fun x => (cellPtRead Y).rd (probeConjR Y R ▷ (XW)) (cellPairPt S, m) (cellPairPt S, x))
      (jWordCodeCol Y K y) φ).trans
      ((cellPtRead Y).rd_whiskerRight_col (xw_wire Y) (probeConjR_actual Y hR) (cellPairPt S) (jWordCodeCol Y K y)
        φ hRψ m)
  have e : (cellPtRead Y).rd (probeWireIncl Y) = (cellPtRead Y).rd (probeRange Y) := pairReadAll_probeWireIncl Y
  have hrow' : ∀ n, (cellPtRead Y).rd (probeWireIncl Y ▷ (X2)) (cellPairPt S, (cellPtRead Y).pt (WlY) (X2) c v)
      (cellPairPt S, n) = (cellPtRead Y).rd (probeRange Y ▷ (X2)) (cellPairPt S, (cellPtRead Y).pt (XW) (X2) c v)
        (cellPairPt S, n) := fun n => by
    simp only [(cellPtRead Y).rd_whiskerRight hX2 (probeWireIncl_actual Y),
      (cellPtRead Y).rd_whiskerRight hX2 (probeRange_actual Y), PtRead.tens_pt]
    exact congrArg (· * _) (congrFun (congrFun e _) _)
  have hpR := fun m => (cellPtRead Y).rd_row_of_proj hq hpr (probeConjPair3_range Y) (cellPairPt S)
    ((cellPtRead Y).pt (WlY) (X2) c v) ((cellPtRead Y).pt (XW) (X2) c v) hrow' hι m
  have hcol : ∀ n, ∑ x, (cellPtRead Y).rd ((X2) ◁ probeWireIncl Y) (cellPairPt S, n) (cellPairPt S, x) *
      (jWordCodeCol Y K y ((cellPtRead Y).tens (X2) (XW) x).1 * φ ((cellPtRead Y).tens (X2) (XW) x).2) =
      jWordCodeCol Y K y ((cellPtRead Y).tens (X2) (WlY) n).1 * φ ((cellPtRead Y).tens (X2) (WlY) n).2 := by
    intro n
    have e1 := (cellPtRead Y).rd_whiskerLeft_col hX2 (probeWireIncl_actual Y) (cellPairPt S) (jWordCodeCol Y K y) φ
      (fun s z => jWordCodeCol_pass Y K y s z) (x2_pass_star Y) n
    have e2 := (congrArg (fun M => ∑ w, M (cellPairPt S, ((cellPtRead Y).tens (X2) (WlY) n).2) (cellPairPt S, w) *
      φ w) e).trans (hφ ((cellPtRead Y).tens (X2) (WlY) n).2)
    refine ((cellPtRead Y).sum_tens_mul_col (X2) (XW)
      (fun x => (cellPtRead Y).rd ((X2) ◁ probeWireIncl Y) (cellPairPt S, n) (cellPairPt S, x))
      (jWordCodeCol Y K y) φ).trans (e1.trans ?_)
    exact congrArg (jWordCodeCol Y K y ((cellPtRead Y).tens (X2) (WlY) n).1 * ·) e2
  have key := (cellPtRead Y).rd_cable_col hA1 hq hι hι' hC (probePair3_cable_map Y Pp hB) (cellPairPt S)
    (fun x => jWordCodeCol Y K y ((cellPtRead Y).tens (X2) (XW) x).1 * φ ((cellPtRead Y).tens (X2) (XW) x).2) colR
    ((cellPtRead Y).pt (WlY) (X2) c v) ((cellPtRead Y).pt (XW) (X2) c v) hpR
    (fun n => jWordCodeCol Y K y ((cellPtRead Y).tens (X2) (WlY) n).1 * φ ((cellPtRead Y).tens (X2) (WlY) n).2) hcol
  have s1 := (cellPtRead Y).sum_tens_mul_col (X2) (XW)
    (fun x => (cellPtRead Y).rd (probeConjPair3 Y) (cellPairPt S, (cellPtRead Y).pt (XW) (X2) c v) (cellPairPt S, x))
    (jWordCodeCol Y K y) φ
  have s2 := (cellPtRead Y).sum_tens_mul_col (X2) (WlY)
    (fun x => (cellPtRead Y).rd (hostCableHat Y Pp) (cellPairPt S, (cellPtRead Y).pt (WlY) (X2) c v) (cellPairPt S, x))
    (jWordCodeCol Y K y) φ
  exact s1.symm.trans (key.trans s2)


end RNatCell

end SymPlGH.Evaluation.Odd.Record
