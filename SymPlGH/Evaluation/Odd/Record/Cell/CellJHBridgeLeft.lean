module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJMulPinPass
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegUnitR
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPairPassOld
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostPinOrth
public import SymPlGH.Evaluation.Odd.Chains.PtReadPinLocal
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The passage of the form at the copied pin, contracted on both code indices (Lemma 15.17)

Lemma 15.17 (both ends of each letter of the pair carry one position), Lemma 15.17 (the selected
pieces on consecutive words), Lemma 15.17.

For a code on the word of two host letters whose projection is the range `R`, with `ψ_y(V) = i((t₀, V), y)` the
columns of its isometry at the copied pin `t₀`:
* `jWordCodeCol_pass`: the points pass `ψ_y` past the word of two host letters from `t₀` back to `t₀` only, since
  the conjugated range commutes with the position at both ends of the word (`probeConj_cut_fix`).
* `jMulPinN_embR_contract`: the conjugated ranges followed by the merged pins, contracted with the isometry on both
  outputs, read at `(t₀, V W)`, is `ψ_(y₁)(V) ψ_(y₂)(W)`.
* `jMulQ_contract_two`: the compression `jMulQ` contracted with the rows of the code at `t₀` and the columns of the
  code is `a c_S⁻² Σ_(V, w) q(a₁ v | V w) ψ_(y₁)(V) ψ_(y₂)(w a₂)`, `q` the passage `r_(J,C)` conjugated into the
  wire twins, read at `t₀`.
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
  Notation.XW Notation.CrossEY Notation.MuCY Notation.Pair3Y Notation.cSY Notation.adjTF Notation.X2

/-! ### The positions of the copied point at the ends of a word in the wire -/

/-- The left unit insertion of the position of the cell is actual. -/
theorem unitLeft_cellPosAW_actual (U : Detectors.Alpha.AWords (LObjY)) :
    (unitLeft (cellPosAW Y) U).hom ∈ (EActY).actual :=
  (EActY).comp_mem (ChainData.leftUnitor_inv_actual (act := EActY) _)
    ((EActY).comp_mem ((EActY).whiskerRight_mem _ (cellPosAW_actual Y)) ((EActY).leftUnitor_mem _))

/-- The right unit insertion of the position of the cell is actual. -/
theorem unitRight_cellPosAW_actual (U : Detectors.Alpha.AWords (LObjY)) :
    (unitRight (cellPosAW Y) U).hom ∈ (EActY).actual := by
  have hri : (ρ_ U).inv.hom ∈ (EActY).actual := by
    have h := (EActY).adjoint_mem ((EActY).rightUnitor_mem (Detectors.Alpha.aread (LObjY) U))
    rwa [(ReadWords.dagger _ BimCat.bimMonoidalDagger).adjoint_rightUnitor] at h
  exact (EActY).comp_mem hri ((EActY).comp_mem ((EActY).whiskerLeft_mem _ (cellPosAW_actual Y))
    ((EActY).rightUnitor_mem _))

/-- **The position of the cell at the right end of a word in the wire reads at every point pair `t` as the cut of the
points from `t` arriving at the copied point pair past the word.** -/
theorem rd_unitRight_cellPosAW_at {U : Detectors.Alpha.AWords (LObjY)} (hU : cellWireWords Y U) (t : oneSlotPt S)
    (y y' : Fine.wordTy (YB) ((CBaseY) U)) :
    (cellPtRead Y).rd (unitRight (cellPosAW Y) U) (t, y) (t, y') =
      (cellPtRead Y).passCut U (cellPairPt S) t y y' := by
  have hUw : (cellPtRead Y).wire U := hU
  have hρr : ∀ (u : oneSlotPt S × Fine.wordTy (YB) ((CBaseY) U))
      (w : oneSlotPt S × Fine.wordTy (YB) ((CBaseY) (U ⊗ 𝟙_ (Detectors.Alpha.AWords (LObjY))))),
      (cellPtRead Y).rd (ρ_ U).hom u w =
        if u.1 = w.1 ∧ u.2 = ((cellPtRead Y).tens U (𝟙_ _) w.2).1 then 1 else 0 := by
    intro u w
    have h := congrFun (congrFun (pairReadAll_rightUnitor_hom Y hU) u) w
    refine h.trans ((Matrix.submatrix_apply _ _ _ _ _).trans ((Matrix.one_apply).trans ?_))
    exact if_congr Prod.ext_iff rfl rfl
  exact (cellPtRead Y).rd_eq_passCut_of_rightUnitor hUw (unitRight_cellPosAW_actual Y U) (cellPosAW_actual Y)
    ((EActY).rightUnitor_mem _) (Iso.hom_inv_id_assoc (ρ_ U) _) hρr (cellPairPt S)
    (fun s s' o o' => pairReadAll_cellPosAW Y s s' o o') () (fun _ => rfl) t t y y'

/-- The word `X2` is a wire word. -/
theorem x2_wire : cellWireWords Y (X2) := (cellPtRead Y).wire_tensor (xw_wire Y) (xw_wire Y)

/-! ### The conjugated range at both ends of the word of two host letters -/

/-- **A map of the word of two host letters conjugated into the wire twins commutes with the position from the left
end to the right end** (Lemma 15.16, the two probe letters). -/
theorem probeConj_posComm (e : Y.jWord ⟶ Y.jWord) :
    unitLeft (cellPosAW Y) (X2) ≫ probeConj Y e = probeConj Y e ≫ unitRight (cellPosAW Y) (X2) :=
  unitLeft_comp_eq_comp_unitRight (cellPosAW Y)
    (g := ((AWY).adjoint (probeIncl Y) ⊗ₘ (AWY).adjoint (probeIncl Y)) ≫ e) (i := probeIncl Y ⊗ₘ probeIncl Y)
    (Category.assoc _ _ _).symm
    (Fine.unitCommutes_tensor (probeLetters_unitCommutes Y) (probeLetters_unitCommutes Y))

/-- **Every actual map of the word of two host letters reads at the copied point pair with columns fixed by the cut
of the points returning past the whole word.** -/
theorem probeConj_cut_fix {e : Y.jWord ⟶ Y.jWord} (he : e.hom ∈ (EActY).actual)
    (a b : Fine.wordTy (YB) ((CBaseY) (X2))) :
    ∑ c, (cellPtRead Y).passCut (X2) (cellPairPt S) (cellPairPt S) a c *
        (cellPtRead Y).rd (probeConj Y e) (cellPairPt S, c) (cellPairPt S, b) =
      (cellPtRead Y).rd (probeConj Y e) (cellPairPt S, a) (cellPairPt S, b) :=
  (cellPtRead Y).rd_fix_of_pos_comm (probeConj_actual Y he) (unitLeft_cellPosAW_actual Y _)
    (unitRight_cellPosAW_actual Y _) (probeConj_posComm Y e) (cellPairPt S) (rd_unitLeft_cellPosAW Y (x2_wire Y))
    (rd_unitRight_cellPosAW Y (x2_wire Y)) a b

/-! ### The columns of the isometry of a code at the copied pin -/

variable {e : Y.jWord ⟶ Y.jWord} {mu : Y.jWord ⊗ Y.jWord ⟶ Y.jWord}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ Y.jWord}

/-- **The column of the isometry of a code at the copied pin**, on the coordinates of the word. -/
abbrev jWordCodeCol (K : CellWordCode Y Y.jWord e mu u) (y : K.codeR.H) (V : Fine.wordTy (YB) ((CBaseY) Y.jWord)) :
    ℂ :=
  K.embR (((Equiv.refl (oneSlotPt S)).prodCongr (cellKeptEquiv Y Y.jWord)).symm (cellPairPt S, V)) y

/-- **The columns of the isometry at the copied pin are fixed by the reading of the projection there.** -/
theorem jWordCodeCol_rd_fix (K : CellWordCode Y Y.jWord e mu u) (y : K.codeR.H)
    (V : Fine.wordTy (YB) ((CBaseY) Y.jWord)) :
    ∑ m, pairReadAll Y e (cellPairPt S, V) (cellPairPt S, m) * jWordCodeCol Y K y m = jWordCodeCol Y K y V := by
  have h1 : ∑ o, (K.embR * K.embRᴴ) (((Equiv.refl (oneSlotPt S)).prodCongr (cellKeptEquiv Y Y.jWord)).symm
      (cellPairPt S, V)) o * K.embR o y =
      K.embR (((Equiv.refl (oneSlotPt S)).prodCongr (cellKeptEquiv Y Y.jWord)).symm (cellPairPt S, V)) y := by
    rw [← Matrix.mul_apply, Matrix.mul_assoc, K.embR_iso, Matrix.mul_one]
  rw [K.embR_range, rhat_eq_pairReadAll,
    ← Equiv.sum_comp ((Equiv.refl (oneSlotPt S)).prodCongr (cellKeptEquiv Y Y.jWord)).symm] at h1
  simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply] at h1
  rw [Fintype.sum_prod_type] at h1
  rw [Finset.sum_eq_single (cellPairPt S) (fun t _ ht => Finset.sum_eq_zero fun m _ => by
      rw [pairReadAll_diag Y K.he _ _ (Ne.symm ht), zero_mul])
    (fun h => absurd (Finset.mem_univ _) h)] at h1
  exact h1

/-- The point of two words of two host letters is the point of the word of the two probe letters twice. -/
theorem pt_x2_eq (a b : Fine.wordTy (YB) ((CBaseY) Y.jWord)) :
    (cellPtRead Y).pt (X2) (X2) a b = (cellAppendEquiv Y Y.jWord Y.jWord).symm (a, b) :=
  rfl

/-- The column of the isometry of a code at the copied pin as a column on the coordinates of two host letters. -/
def jWordCodeColM (K : CellWordCode Y Y.jWord e mu u) (y : K.codeR.H) :
    Matrix ((cellPtRead Y).ι (X2)) Unit ℂ := fun c _ => jWordCodeCol Y K y c

/-- **The points pass the columns of the isometry at the copied pin past the word of two host letters from the copied
pin back to it only** (Lemma 15.17): the block of the passage from `t₀` to `s` sends `ψ_y` to `[s = t₀] ψ_y`. -/
theorem jWordCodeCol_pass (K : CellWordCode Y Y.jWord e mu u) (y : K.codeR.H) (s : oneSlotPt S)
    (z : Fine.wordTy (YB) ((CBaseY) (X2))) :
    ∑ m, (cellPtRead Y).pass (X2) (z, s) (cellPairPt S, m) * jWordCodeCol Y K y m =
      if s = cellPairPt S then jWordCodeCol Y K y z else 0 := by
  have hr : (cellPtRead Y).rd (probeConj Y e) = pairReadAll Y e := pairReadAll_probeConj Y e
  have hfix := probeConj_cut_fix Y K.he
  simp only [hr] at hfix
  have hcol : ∀ z', ∑ c, (cellPtRead Y).passCut (X2) (cellPairPt S) (cellPairPt S) z' c * jWordCodeCol Y K y c =
      jWordCodeCol Y K y z' := by
    intro z'
    have e1 : ∀ c, jWordCodeCol Y K y c =
        ∑ m, pairReadAll Y e (cellPairPt S, c) (cellPairPt S, m) * jWordCodeCol Y K y m :=
      fun c => (jWordCodeCol_rd_fix Y K y c).symm
    conv_lhs => arg 2; ext c; rw [e1 c, Finset.mul_sum]
    rw [Finset.sum_comm, e1 z']
    refine Finset.sum_congr rfl fun m _ => ?_
    have h3 := congrArg (fun r => r * jWordCodeCol Y K y m) (hfix z' m)
    simp only [Finset.sum_mul] at h3
    exact (Finset.sum_congr rfl fun c _ => (mul_assoc _ _ _).symm).trans h3
  have hch := cellPairPassMat_checkerboard Y (X2)
  have hb : (cellPtRead Y).passCut (X2) (cellPairPt S) (cellPairPt S) =
      passageBlock ((cellPtRead Y).pass (X2)) (cellPairPt S) (cellPairPt S) :=
    (cellPtRead Y).passCut_eq_passageBlock hch (cellPairPt S) (cellPairPt S)
  have hfixM : passageBlock ((cellPtRead Y).pass (X2)) (cellPairPt S) (cellPairPt S) *
      jWordCodeColM Y K y = jWordCodeColM Y K y := by
    ext z' o
    rw [Matrix.mul_apply, ← hb]
    exact hcol z'
  by_cases hs : s = cellPairPt S
  · subst hs
    rw [ite_eq_left_of_eq_true _ _ (eq_self _)]
    have h := congrFun (congrFun hfixM z) ()
    rw [Matrix.mul_apply] at h
    exact h
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hs)]
    have h := congrFun (congrFun (block_off_of_fix _ hch hfixM hs) z) ()
    rw [Matrix.mul_apply] at h
    exact h

/-- The block of the passage of the points returning to the copied pin past the word of two host letters is
self-adjoint. -/
theorem x2_pass_star (z V : Fine.wordTy (YB) ((CBaseY) (X2))) :
    star ((cellPtRead Y).pass (X2) (z, cellPairPt S) (cellPairPt S, V)) =
      (cellPtRead Y).pass (X2) (V, cellPairPt S) (cellPairPt S, z) := by
  have h := congrFun (congrFun ((cellPairPassMat_checkerboard Y (X2)).hermitian (cellPairPt S) (cellPairPt S)).eq V) z
  rw [Matrix.conjTranspose_apply] at h
  exact h

/-- **The points pass the columns of the isometry at the copied pin past the opened word of two host letters from the
copied pin back to it only**, in the coordinates of the opened word (the passage of the base change). -/
theorem jWordCodeCol_pinPass (K : CellWordCode Y Y.jWord e mu u) (y : K.codeR.H) (a₂ : oneSlotPt S)
    (x : WordIdx (fun _ : Fin (Charged.dLetters period) => q) (keptWord Y Y.jWord)) :
    ∑ x₁, passageBlock (pairPassage (oldWordCarrier S (keptWord Y Y.jWord))) a₂ (cellPairPt S) x x₁ *
        K.embR (cellPairPt S, x₁) y =
      if a₂ = cellPairPt S then K.embR (cellPairPt S, x) y else 0 := by
  have hold := cellPairPass_old Y Y.jWord
  have e1 : ∀ x₁, passageBlock (pairPassage (oldWordCarrier S (keptWord Y Y.jWord))) a₂ (cellPairPt S) x x₁ =
      cellPairPassMat Y Y.jWord (cellKeptEquiv Y Y.jWord x, a₂) (cellPairPt S, cellKeptEquiv Y Y.jWord x₁) := by
    intro x₁
    rw [← hold]
    unfold passageBlock
    rw [Matrix.submatrix_apply]
    rfl
  have e2 : ∀ x₁, K.embR (cellPairPt S, x₁) y = jWordCodeCol Y K y (cellKeptEquiv Y Y.jWord x₁) := by
    intro x₁
    simp only [jWordCodeCol, Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.prodCongr_apply, Equiv.refl_apply,
      Prod.map, Equiv.symm_apply_apply]
  simp only [e1, e2]
  have h := jWordCodeCol_pass Y K y a₂ (cellKeptEquiv Y Y.jWord x)
  exact (Equiv.sum_comp (cellKeptEquiv Y Y.jWord) (fun m => cellPairPassMat Y Y.jWord
    (cellKeptEquiv Y Y.jWord x, a₂) (cellPairPt S, m) * jWordCodeCol Y K y m)).trans h

/-- **The conjugated ranges followed by the merged pins, contracted with the isometry of the code on both outputs, at
the copied pin** (Lemma 15.17): at `(t₀, V W)` it is `ψ_(y₁)(V) ψ_(y₂)(W)`; the second pin is passed back
across the first word to `t₀` only. -/
theorem jMulPinN_embR_contract (K : CellWordCode Y Y.jWord e mu u)
    {R : Detectors.Alpha.aread (LObjY) Y.jWord ⟶ Detectors.Alpha.aread (LObjY) Y.jWord} (hR : R ∈ (EActY).actual)
    (he : e.hom = R) (V W : Fine.wordTy (YB) ((CBaseY) (X2))) (y₁ y₂ : K.codeR.H) :
    ∑ g, K.embR g.1 y₁ * K.embR g.2 y₂ * jMulPinN Y R (cellPairPt S, (cellPtRead Y).pt (X2) (X2) V W) g =
      jWordCodeCol Y K y₁ V * jWordCodeCol Y K y₂ W := by
  have hRR : (probeConjR Y R ⊗ₘ probeConjR Y R).hom ∈ (EActY).actual :=
    tensor_actual (probeConjR_actual Y hR) (probeConjR_actual Y hR)
  set A : oneSlotPt S × (WordIdx (fun _ : Fin (Charged.dLetters period) => q) (keptWord Y Y.jWord) ×
      WordIdx (fun _ : Fin (Charged.dLetters period) => q) (keptWord Y Y.jWord)) → ℂ := fun y =>
    (cellPtRead Y).rd (probeConjR Y R ⊗ₘ probeConjR Y R) (cellPairPt S, (cellPtRead Y).pt (X2) (X2) V W)
      (y.1, (cellAppendEquiv Y Y.jWord Y.jWord).symm (cellKeptEquiv Y Y.jWord y.2.1, cellKeptEquiv Y Y.jWord y.2.2))
    with hA
  -- the merged pins contracted with the isometry
  have s2 : ∀ y : oneSlotPt S × (WordIdx (fun _ : Fin (Charged.dLetters period) => q) (keptWord Y Y.jWord) ×
      WordIdx (fun _ : Fin (Charged.dLetters period) => q) (keptWord Y Y.jWord)),
      ∑ g, pinMerge S (keptWord Y Y.jWord) y g * (K.embR g.1 y₁ * K.embR g.2 y₂) =
        ∑ a₂, ∑ x₁, passageBlock (pairPassage (oldWordCarrier S (keptWord Y Y.jWord))) a₂ y.1 y.2.1 x₁ *
          (K.embR (y.1, x₁) y₁ * K.embR (a₂, y.2.2) y₂) := by
    intro y
    have h := pinMerge_mul_apply S (keptWord Y Y.jWord)
      (Matrix.of fun (g : openedIdx S (keptWord Y Y.jWord) × openedIdx S (keptWord Y Y.jWord))
        (z : K.codeR.H × K.codeR.H) => K.embR g.1 z.1 * K.embR g.2 z.2) y.1 y.2.1 y.2.2 (y₁, y₂)
    rw [Matrix.mul_apply] at h
    simpa only [Matrix.of_apply] using h
  have s3 : ∀ x ystr, ∑ a₂, ∑ x₁, passageBlock (pairPassage (oldWordCarrier S (keptWord Y Y.jWord))) a₂
      (cellPairPt S) x x₁ * (K.embR (cellPairPt S, x₁) y₁ * K.embR (a₂, ystr) y₂) =
      K.embR (cellPairPt S, x) y₁ * K.embR (cellPairPt S, ystr) y₂ := by
    intro x ystr
    have e : ∀ a₂, ∑ x₁, passageBlock (pairPassage (oldWordCarrier S (keptWord Y Y.jWord))) a₂
        (cellPairPt S) x x₁ * (K.embR (cellPairPt S, x₁) y₁ * K.embR (a₂, ystr) y₂) =
        (if a₂ = cellPairPt S then K.embR (cellPairPt S, x) y₁ else 0) * K.embR (a₂, ystr) y₂ := by
      intro a₂
      rw [← jWordCodeCol_pinPass Y K y₁ a₂ x, Finset.sum_mul]
      exact Finset.sum_congr rfl fun x₁ _ => by ring
    simp only [e, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have s1 : ∑ g, K.embR g.1 y₁ * K.embR g.2 y₂ * jMulPinN Y R (cellPairPt S, (cellPtRead Y).pt (X2) (X2) V W) g =
      ∑ y, A y * ∑ g, pinMerge S (keptWord Y Y.jWord) y g * (K.embR g.1 y₁ * K.embR g.2 y₂) := by
    unfold jMulPinN
    simp only [Finset.mul_sum, hA]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun g _ => by ring
  have s4 : ∑ y, A y * ∑ g, pinMerge S (keptWord Y Y.jWord) y g * (K.embR g.1 y₁ * K.embR g.2 y₂) =
      ∑ x, ∑ ystr, A (cellPairPt S, (x, ystr)) *
        (K.embR (cellPairPt S, x) y₁ * K.embR (cellPairPt S, ystr) y₂) := by
    simp only [s2]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (cellPairPt S) (fun t _ ht => Finset.sum_eq_zero fun p _ => by
        rw [hA]
        simp only
        rw [(cellPtRead Y).rd_diag hRR _ _ (Ne.symm ht), zero_mul])
      (fun h => absurd (Finset.mem_univ _) h), Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun ystr _ => by rw [s3]
  have hcol : ∀ y x, K.embR (cellPairPt S, x) y = jWordCodeCol Y K y (cellKeptEquiv Y Y.jWord x) := by
    intro y x
    simp only [jWordCodeCol, Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.prodCongr_apply, Equiv.refl_apply,
      Prod.map, Equiv.symm_apply_apply]
  have s5 : ∑ x, ∑ ystr, A (cellPairPt S, (x, ystr)) *
        (K.embR (cellPairPt S, x) y₁ * K.embR (cellPairPt S, ystr) y₂) =
      ∑ Y₁, ∑ Y₂, (cellPtRead Y).rd (probeConjR Y R ⊗ₘ probeConjR Y R)
        (cellPairPt S, (cellPtRead Y).pt (X2) (X2) V W) (cellPairPt S, (cellPtRead Y).pt (X2) (X2) Y₁ Y₂) *
          (jWordCodeCol Y K y₁ Y₁ * jWordCodeCol Y K y₂ Y₂) := by
    simp only [hcol, hA]
    refine Fintype.sum_equiv (cellKeptEquiv Y Y.jWord) _ _ fun x => ?_
    refine Fintype.sum_equiv (cellKeptEquiv Y Y.jWord) _ _ fun x₁ => ?_
    rw [pt_x2_eq, pt_x2_eq]
  have hr : (cellPtRead Y).rd (probeConjR Y R) = pairReadAll Y e :=
    (congrArg (cellPtRead Y).rd (probeConj_eq_probeConjR Y he).symm).trans (pairReadAll_probeConj Y e)
  have hfix : ∀ ψV : Fine.wordTy (YB) ((CBaseY) (X2)), ∀ y : K.codeR.H,
      ∑ m, (cellPtRead Y).rd (probeConjR Y R) (cellPairPt S, ψV) (cellPairPt S, m) * jWordCodeCol Y K y m =
        jWordCodeCol Y K y ψV := by
    intro ψV y
    rw [hr]
    exact jWordCodeCol_rd_fix Y K y ψV
  rw [s1, s4, s5]
  refine (cellPtRead Y).rd_tensorHom_fix ?_ (probeConjR_actual Y hR) (cellPairPt S)
    (jWordCodeCol Y K y₁) (jWordCodeCol Y K y₂) (fun s z => jWordCodeCol_pass Y K y₁ s z) (x2_pass_star Y)
    (fun ψV => hfix ψV y₁) (fun ψV => hfix ψV y₂) V W
  exact (cellPtRead Y).wire_tensor (xw_wire Y) (xw_wire Y)

/-- **The compression of the passage of the form, contracted on both code indices at the copied pin**: by the
rows of the code at `t₀` on its row index and by the columns of the code on its column index, it is the passage of
the form at the copied pair contracted with the columns of the code on both outputs (`jMulPass_hq`). -/
theorem jMulQ_contract_pass (K : CellWordCode Y Y.jWord e mu u)
    {R : Detectors.Alpha.aread (LObjY) Y.jWord ⟶ Detectors.Alpha.aread (LObjY) Y.jWord}
    (hR : R ∈ (EActY).actual) (hRR : R ≫ R = R) (he : e.hom = R)
    (hJP : ((R ▷ Detectors.Alpha.aread (LObjY) probeLetters) ≫ (Pair3Y)) ≫
      (Detectors.Alpha.aread (LObjY) probeLetters ◁ R) = (R ▷ Detectors.Alpha.aread (LObjY) probeLetters) ≫ (Pair3Y))
    (hw : keptWord Y Y.jWord = keptWord Y ((XW) ⊗ (XW)))
    (v a : (cellPtRead Y).ι (XW) × (cellPtRead Y).ι (XW)) (y₁ y₂ : K.codeR.H) :
    ∑ y, K.embR ((cellPinProdE Y hw).symm (cellPairPt S, v)) y *
        ∑ w, K.embR w y₂ * jMulQ Y K R hw ((cellPinProdE Y hw).symm (cellPairPt S, a), y) (y₁, w) =
      ∑ w, K.embR w y₂ * ∑ v'', K.embR ((cellPinProdE Y hw).symm v'') y₁ *
        jMulPass Y K R hw ((cellPairPt S, a), (cellPairPt S, v)) (v'', cellPinProdE Y hw w) := by
  have h : ∀ w, ∑ v'', K.embR ((cellPinProdE Y hw).symm v'') y₁ *
      jMulPass Y K R hw ((cellPairPt S, a), (cellPairPt S, v)) (v'', cellPinProdE Y hw w) =
      ∑ y, jMulQ Y K R hw ((cellPinProdE Y hw).symm (cellPairPt S, a), y) (y₁, w) *
        K.embR ((cellPinProdE Y hw).symm (cellPairPt S, v)) y := fun w => by
    have h0 := jMulPass_hq Y K hR hRR he hJP hw a v y₁ (cellPinProdE Y hw w)
    rwa [Equiv.symm_apply_apply] at h0
  calc _ = ∑ w, K.embR w y₂ * ∑ y, jMulQ Y K R hw ((cellPinProdE Y hw).symm (cellPairPt S, a), y) (y₁, w) *
          K.embR ((cellPinProdE Y hw).symm (cellPairPt S, v)) y := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun y _ => by ring
    _ = _ := Finset.sum_congr rfl fun w _ => by rw [h w]

/-- Distributing a contraction over a scaled double sum and moving the outer sums inside. -/
private theorem sum_mul_sum_contract {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (A : α → ℂ) (B : β → ℂ) (c : ℂ) (M : γ → δ → ℂ) (N : γ → δ → β → α → ℂ) :
    ∑ w, A w * ∑ g, B g * (c * ∑ V, ∑ w₁, M V w₁ * N V w₁ g w) =
      c * ∑ V, ∑ w₁, M V w₁ * ∑ w, ∑ g, B g * A w * N V w₁ g w := by
  simp only [Finset.mul_sum]
  rw [PtRead.ptSum4_swap]
  refine Finset.sum_congr rfl fun V _ => Finset.sum_congr rfl fun w₁ _ =>
    Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun g₁ _ => by ring

/-- **The passage of the form at the copied pair, contracted with the columns of the code on both outputs, is the
passage `r_(J,C)` on the wire twins read at the copied pin against the columns of the code there** (Lemma 15.17):
`a c_S⁻² Σ_(V, w) q(a₁ v | V w) ψ_(y₁)(V) ψ_(y₂)(w a₂)`. -/
theorem jMulPass_contract (K : CellWordCode Y Y.jWord e mu u)
    {R : Detectors.Alpha.aread (LObjY) Y.jWord ⟶ Detectors.Alpha.aread (LObjY) Y.jWord}
    (hR : R ∈ (EActY).actual) (he : e.hom = R) (hw : keptWord Y Y.jWord = keptWord Y ((XW) ⊗ (XW)))
    (v a : (cellPtRead Y).ι (XW) × (cellPtRead Y).ι (XW)) (y₁ y₂ : K.codeR.H) :
    ∑ w, K.embR w y₂ * ∑ v'', K.embR ((cellPinProdE Y hw).symm v'') y₁ *
        jMulPass Y K R hw ((cellPairPt S, a), (cellPairPt S, v)) (v'', cellPinProdE Y hw w) =
      K.a * ((cSY) * (cSY))⁻¹ * ∑ V, ∑ w₁, (cellPtRead Y).rd (probeConjPair3 Y)
        (cellPairPt S, (cellPtRead Y).pt (XW) (X2) a.1 ((cellPtRead Y).pt (XW) (XW) v.1 v.2))
        (cellPairPt S, (cellPtRead Y).pt (X2) (XW) V w₁) *
          (jWordCodeCol Y K y₁ V * jWordCodeCol Y K y₂ ((cellPtRead Y).pt (XW) (XW) w₁ a.2)) := by
  set Mq := fun (V : Fine.wordTy (YB) ((CBaseY) (X2))) (w₁ : Fine.wordTy (YB) ((CBaseY) (XW))) =>
    (cellPtRead Y).rd (probeConjPair3 Y)
      (cellPairPt S, (cellPtRead Y).pt (XW) (X2) a.1 ((cellPtRead Y).pt (XW) (XW) v.1 v.2))
      (cellPairPt S, (cellPtRead Y).pt (X2) (XW) V w₁) with hMq
  have e1 : ∀ w v'', jMulPass Y K R hw ((cellPairPt S, a), (cellPairPt S, v)) (v'', cellPinProdE Y hw w) =
      K.a * ((cSY) * (cSY))⁻¹ * ∑ V, ∑ w₁, Mq V w₁ *
        jMulPinN Y R (cellPairPt S, (cellPtRead Y).pt (X2) (X2) V ((cellPtRead Y).pt (XW) (XW) w₁ a.2))
          ((cellPinProdE Y hw).symm v'', w) := by
    intro w v''
    simp only [jMulPass, PtRead.pairMidPass, Equiv.symm_apply_apply, hMq]
    rfl
  simp only [e1]
  have e2 : ∀ w, ∑ v'', K.embR ((cellPinProdE Y hw).symm v'') y₁ * (K.a * ((cSY) * (cSY))⁻¹ * ∑ V, ∑ w₁, Mq V w₁ *
        jMulPinN Y R (cellPairPt S, (cellPtRead Y).pt (X2) (X2) V ((cellPtRead Y).pt (XW) (XW) w₁ a.2))
          ((cellPinProdE Y hw).symm v'', w)) =
      ∑ g₁, K.embR g₁ y₁ * (K.a * ((cSY) * (cSY))⁻¹ * ∑ V, ∑ w₁, Mq V w₁ *
        jMulPinN Y R (cellPairPt S, (cellPtRead Y).pt (X2) (X2) V ((cellPtRead Y).pt (XW) (XW) w₁ a.2)) (g₁, w)) :=
    fun w => Equiv.sum_comp (cellPinProdE Y hw).symm (fun g₁ => K.embR g₁ y₁ * (K.a * ((cSY) * (cSY))⁻¹ *
      ∑ V, ∑ w₁, Mq V w₁ * jMulPinN Y R (cellPairPt S,
        (cellPtRead Y).pt (X2) (X2) V ((cellPtRead Y).pt (XW) (XW) w₁ a.2)) (g₁, w)))
  simp only [e2]
  have e3 : ∀ V w₁, jWordCodeCol Y K y₁ V * jWordCodeCol Y K y₂ ((cellPtRead Y).pt (XW) (XW) w₁ a.2) =
      ∑ w, ∑ g₁, K.embR g₁ y₁ * K.embR w y₂ *
        jMulPinN Y R (cellPairPt S, (cellPtRead Y).pt (X2) (X2) V ((cellPtRead Y).pt (XW) (XW) w₁ a.2)) (g₁, w) := by
    intro V w₁
    rw [← jMulPinN_embR_contract Y K hR he V ((cellPtRead Y).pt (XW) (XW) w₁ a.2) y₁ y₂, Fintype.sum_prod_type,
      Finset.sum_comm]
  simp only [e3]
  exact sum_mul_sum_contract _ _ _ Mq _

/-- **The compression of the passage of the form, contracted on both code indices at the copied pin, is the
passage `r_(J,C)` on the wire twins read at the copied pin against the columns of the code there** (Lemma 15.17). -/
theorem jMulQ_contract_two (K : CellWordCode Y Y.jWord e mu u)
    {R : Detectors.Alpha.aread (LObjY) Y.jWord ⟶ Detectors.Alpha.aread (LObjY) Y.jWord}
    (hR : R ∈ (EActY).actual) (hRR : R ≫ R = R) (he : e.hom = R)
    (hJP : ((R ▷ Detectors.Alpha.aread (LObjY) probeLetters) ≫ (Pair3Y)) ≫
      (Detectors.Alpha.aread (LObjY) probeLetters ◁ R) = (R ▷ Detectors.Alpha.aread (LObjY) probeLetters) ≫ (Pair3Y))
    (hw : keptWord Y Y.jWord = keptWord Y ((XW) ⊗ (XW)))
    (v a : (cellPtRead Y).ι (XW) × (cellPtRead Y).ι (XW)) (y₁ y₂ : K.codeR.H) :
    ∑ y, K.embR ((cellPinProdE Y hw).symm (cellPairPt S, v)) y *
        ∑ w, K.embR w y₂ * jMulQ Y K R hw ((cellPinProdE Y hw).symm (cellPairPt S, a), y) (y₁, w) =
      K.a * ((cSY) * (cSY))⁻¹ * ∑ V, ∑ w₁, (cellPtRead Y).rd (probeConjPair3 Y)
        (cellPairPt S, (cellPtRead Y).pt (XW) (X2) a.1 ((cellPtRead Y).pt (XW) (XW) v.1 v.2))
        (cellPairPt S, (cellPtRead Y).pt (X2) (XW) V w₁) *
          (jWordCodeCol Y K y₁ V * jWordCodeCol Y K y₂ ((cellPtRead Y).pt (XW) (XW) w₁ a.2)) :=
  (jMulQ_contract_pass Y K hR hRR he hJP hw v a y₁ y₂).trans (jMulPass_contract Y K hR he hw v a y₁ y₂)

/-- **The passage of the form contracted on both outputs is fixed by the conjugated range on the passed pair at
the copied pin** (`pairMidPass_jMul_fix`). -/
theorem jMulPass_contract_fix (K : CellWordCode Y Y.jWord e mu u)
    {R : Detectors.Alpha.aread (LObjY) Y.jWord ⟶ Detectors.Alpha.aread (LObjY) Y.jWord}
    (hR : R ∈ (EActY).actual) (hRR : R ≫ R = R)
    (hJP : ((R ▷ Detectors.Alpha.aread (LObjY) probeLetters) ≫ (Pair3Y)) ≫
      (Detectors.Alpha.aread (LObjY) probeLetters ◁ R) = (R ▷ Detectors.Alpha.aread (LObjY) probeLetters) ≫ (Pair3Y))
    (hw : keptWord Y Y.jWord = keptWord Y ((XW) ⊗ (XW)))
    (b a : (cellPtRead Y).ι (XW) × (cellPtRead Y).ι (XW)) (y₁ y₂ : K.codeR.H) :
    ∑ b' : (cellPtRead Y).ι (XW) × (cellPtRead Y).ι (XW), (cellPtRead Y).rd (probeConjR Y R)
        (cellPairPt S, (cellPtRead Y).pt (XW) (XW) b.1 b.2) (cellPairPt S, (cellPtRead Y).pt (XW) (XW) b'.1 b'.2) *
      (∑ w, K.embR w y₂ * ∑ v'', K.embR ((cellPinProdE Y hw).symm v'') y₁ *
        jMulPass Y K R hw ((cellPairPt S, a), (cellPairPt S, b')) (v'', cellPinProdE Y hw w)) =
      ∑ w, K.embR w y₂ * ∑ v'', K.embR ((cellPinProdE Y hw).symm v'') y₁ *
        jMulPass Y K R hw ((cellPairPt S, a), (cellPairPt S, b)) (v'', cellPinProdE Y hw w) := by
  have hP : ∀ b' v'' w, jMulPass Y K R hw ((cellPairPt S, a), (cellPairPt S, b')) (v'', cellPinProdE Y hw w) =
      K.a * ((cSY) * (cSY))⁻¹ * (cellPtRead Y).pairMidPass (probeConjPair3 Y) (jMulPinN Y R) (cellPairPt S) a b'
        ((cellPinProdE Y hw).symm v'', (cellPinProdE Y hw).symm (cellPinProdE Y hw w)) := fun _ _ _ => rfl
  simp only [hP]
  simp only [← pairMidPass_jMul_fix Y hR hRR hJP a b]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v'' _ => Finset.sum_congr rfl fun b' _ => ?_
  ring

end RNatCell

end SymPlGH.Evaluation.Odd.Record
