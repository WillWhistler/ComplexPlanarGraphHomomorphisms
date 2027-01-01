module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJLegs
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCapWvWRead
public import SymPlGH.Evaluation.Odd.Chains.PtReadLegTrace
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The trace of the left leg of the action in the middle at the cell (Lemma 15.17)

Lemma 15.17 (the trace of the action of the pad algebra on the cut wire is its counit read through the
chart), Lemma 15.17 (the reading at the pairs of outer points).

At the cell of a support pair (`RNatCell`):

* `pairReadAll_cellPosAW`, `pairReadAll_cellPosL`: the position of the cell, and its left action on `W`, read at the
  pairs of outer points as the projection onto the copied point pair;
* `trace_cellLegL`: **the left leg of a chart `χ : H → W Wᵛ`** (`cellLegL`) has at the point `t` and the coordinate
  `b` the trace `[t = t₀] Σ_x χ_(t₀)((x, x) | b)`, from the reading of the evaluation (`pairReadAll_cellCapWvW`), of the
  right unitor and of the position, and the unitary passage of the points past `W` (`PtRead.trace_legL`);
* `trace_cellMidL_legL`: the left leg `L_b` of the action in the middle has the trace of the chart at the copied point
  pair: the premise `hL` of the counit form of the action of the comparison code.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Decision.Spaces.Pair
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.LObjY Notation.EActY Notation.CBaseY Notation.AlphY Notation.PosEY Notation.ExtCY_2
  Notation.CRY Notation.CRc Notation.EDagY

/-- **The position of the cell**, as a closed arrow of the words over the alphabet of the cell. -/
abbrev cellPosAW : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ 𝟙_ (Detectors.Alpha.AWords (LObjY)) :=
  InducedCategory.homMk (PosEY)

/-- The position of the cell is actual. -/
theorem cellPosAW_actual : (cellPosAW Y).hom ∈ (EActY).actual :=
  cellPosE_actual Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

/-- **The position of the cell reads as the indicator of the copied point pair.** -/
theorem pairReadAll_cellPosAW (t t' : oneSlotPt S) (u u' : Unit) :
    pairReadAll Y (cellPosAW Y) (t, u) (t', u') = if t = cellPairPt S ∧ t' = cellPairPt S then 1 else 0 := by
  have e1 : (AlphY).realize (cellPosAW Y).hom = PosEY := by
    change (EDagY).adjoint (𝟙 _) ≫ PosEY ≫ 𝟙 _ = PosEY
    rw [(EDagY).adjoint_id, Category.id_comp, Category.comp_id]
  have e3 := cellRead_cellPos_eq Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw (by rw [Matrix.conjTranspose_one, Matrix.mul_one])
  have e4 : (CRY) (cellPosAW Y) = (CRc) (PosEY) := (congrArg (fun g => (CRc) g) e1).trans rfl
  have e6 := congrFun (congrFun (e4.trans e3) (cellPairEquivW Y _ (t, u))) (cellPairEquivW Y _ (t', u'))
  refine e6.trans ?_
  change Fine.pointProj (cellPt Y.M Y.O Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec) Unit
    (cellPairEquiv Y t, ()) (cellPairEquiv Y t', ()) = _
  simp only [Fine.pointProj, Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Matrix.one_apply_eq, mul_one]
  have hp : ∀ s, cellPairEquiv Y s = cellPt Y.M Y.O Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec ↔
      s = cellPairPt S := fun s =>
    ⟨fun h => (cellPairEquiv Y).injective (h.trans (cellPairEquiv_cellPairPt Y).symm),
      fun h => h ▸ cellPairEquiv_cellPairPt Y⟩
  by_cases h : t = cellPairPt S <;> by_cases h' : t' = cellPairPt S
  · subst h; subst h'; simp [cellPairEquiv_cellPairPt]
  · have : cellPairEquiv Y t ≠ cellPairEquiv Y t' := fun e => h' (((cellPairEquiv Y).injective e).symm.trans h)
    simp [h', this]
  · have : cellPairEquiv Y t ≠ cellPairEquiv Y t' := fun e => h ((cellPairEquiv Y).injective e |>.trans h')
    simp [h, this]
  · simp only [h, h', and_false, ite_false]
    split_ifs with h1 h2
    · exact absurd ((hp t).mp h2) h
    · rfl
    · rfl

example (x : Fin q × Unit) : (cellAppendEquiv Y (𝟙_ _) (cellW Y) x).2 = x := rfl

private theorem mul_mul_eq_self_of_eq_one {l m : Type} [Fintype l] [Fintype m] [DecidableEq l]
    [DecidableEq m] {a : Matrix l l ℂ} {M : Matrix l m ℂ} {b : Matrix m m ℂ} (ha : a = 1) (hb : b = 1) :
    a * M * b = M := by
  subst ha hb; rw [Matrix.one_mul, Matrix.mul_one]

/-- **The position of the cell on `W` reads as the position beside `W`**: the unitors read as identities. -/
theorem pairReadAll_cellPosL_eq : pairReadAll Y (cellPosL Y) = pairReadAll Y (cellPosAW Y ▷ cellW Y) := by
  have hW : cellWireWords Y (cellW Y) := rfl
  have hUW : cellWireWords Y (𝟙_ (Detectors.Alpha.AWords (LObjY)) ⊗ cellW Y) := ⟨trivial, rfl⟩
  have a1 : (λ_ (cellW Y)).inv.hom ∈ (EActY).actual := ChainData.leftUnitor_inv_actual (act := EActY) _
  have a2 : (cellPosAW Y ▷ cellW Y).hom ∈ (EActY).actual := (EActY).whiskerRight_mem _ (cellPosAW_actual Y)
  have a3 : (λ_ (cellW Y)).hom.hom ∈ (EActY).actual := (EActY).leftUnitor_mem _
  have hinv := pairReadAll_leftUnitor_inv Y hW
  have hhom : pairReadAll Y (λ_ (cellW Y)).hom =
      (1 : Matrix (oneSlotPt S × Fine.wordTy (YB) ((CBaseY) (cellW Y)))
        (oneSlotPt S × Fine.wordTy (YB) ((CBaseY) (cellW Y))) ℂ) := by
    have h := pairReadAll_comp Y a3 a1
    have h2 := (congrArg (pairReadAll Y) (Iso.hom_inv_id (λ_ (cellW Y)))).trans (pairReadAll_id_wire Y hUW)
    have h3 := h.symm.trans h2
    exact (Matrix.one_mul _).symm.trans
      ((congrArg (fun M => M * pairReadAll Y (λ_ (cellW Y)).hom) hinv).symm.trans h3)
  have e : cellPosL Y = (λ_ (cellW Y)).inv ≫ (cellPosAW Y ▷ cellW Y) ≫ (λ_ (cellW Y)).hom := rfl
  calc pairReadAll Y (cellPosL Y)
      = pairReadAll Y ((λ_ (cellW Y)).inv ≫ (cellPosAW Y ▷ cellW Y) ≫ (λ_ (cellW Y)).hom) := congrArg _ e
    _ = pairReadAll Y ((cellPosAW Y ▷ cellW Y) ≫ (λ_ (cellW Y)).hom) * pairReadAll Y (λ_ (cellW Y)).inv :=
        pairReadAll_comp Y a1 ((EActY).comp_mem a2 a3)
    _ = (pairReadAll Y (λ_ (cellW Y)).hom * pairReadAll Y (cellPosAW Y ▷ cellW Y)) *
          pairReadAll Y (λ_ (cellW Y)).inv :=
        congrArg (fun M => M * pairReadAll Y (λ_ (cellW Y)).inv) (pairReadAll_comp Y a2 a3)
    _ = pairReadAll Y (cellPosAW Y ▷ cellW Y) := by
        exact mul_mul_eq_self_of_eq_one hhom hinv

/-- **The position of the cell on `W` reads as the projection onto the copied point pair.** -/
theorem pairReadAll_cellPosL (t t' : oneSlotPt S) (x x' : Fin q × Unit) :
    pairReadAll Y (cellPosL Y) (t, x) (t', x') = if t = cellPairPt S ∧ t' = cellPairPt S ∧ x = x' then 1 else 0 := by
  have e := pairReadAll_whiskerRight_apply Y (cellPosAW_actual Y) (show cellWireWords Y (cellW Y) from rfl)
    (t, x) (t', x')
  refine (congrFun (congrFun (pairReadAll_cellPosL_eq Y) (t, x)) (t', x')).trans (e.trans ?_)
  refine (congrArg (· * _) (pairReadAll_cellPosAW Y t t' _ _)).trans ?_
  have hxx : (cellAppendEquiv Y (𝟙_ _) (cellW Y) x).2 = (cellAppendEquiv Y (𝟙_ _) (cellW Y) x').2 ↔ x = x' :=
    Iff.rfl
  simp only [hxx]
  clear hxx e
  split_ifs
  all_goals first
    | (rename_i a b c; first | exact (c ⟨a.1, a.2, b⟩).elim | exact (b c.2.2).elim | exact (a ⟨c.1, c.2.1⟩).elim)
    | norm_num

/-- **The trace of the left leg of a chart at the cell** (Lemma 15.17): at a point `t` and a coordinate `b` of `H`,
`Σ_x l_t(x | b, x)` vanishes off the copied point pair and is the trace `Σ_x χ_(t₀)((x, x) | b)` of the chart there. -/
theorem trace_cellLegL {H : Detectors.Alpha.AWords (LObjY)} {χ : H ⟶ cellW Y ⊗ cellWv Y}
    (hχ : χ.hom ∈ (EActY).actual) (t : oneSlotPt S) (b : Fine.wordTy (YB) ((CBaseY) H)) :
    ∑ x, pairReadAll Y (cellLegL Y χ) (t, x) (t, (cellPtRead Y).pt H (cellW Y) b x) =
      if t = cellPairPt S then
        ∑ x, pairReadAll Y χ (cellPairPt S, (cellPtRead Y).pt (cellW Y) (cellWv Y) x x) (cellPairPt S, b)
      else 0 := by
  have hP : ∀ (t t' : oneSlotPt S) (x x' : Fin q × Unit),
      ∑ z, ∑ s, star ((cellPtRead Y).pass (cellW Y) (z, s) (t, x)) * (cellPtRead Y).pass (cellW Y) (z, s) (t', x') =
        if t = t' ∧ x = x' then 1 else 0 := by
    intro t t' x x'
    have h := congrFun (congrFun (cellPairPassMat_unitary' Y (cellW Y)) (t, x)) (t', x')
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply] at h
    simp only [Matrix.conjTranspose_apply] at h
    refine h.trans (if_congr ?_ rfl rfl)
    exact Prod.mk.injEq _ _ _ _ ▸ Iff.rfl
  have hevr : ∀ (s s' : oneSlotPt S) (o : Unit) (v : Fine.wordTy (YB) ((CBaseY) (cellWv Y ⊗ cellW Y))),
      (cellPtRead Y).rd (cellCapWvW Y) (s, o) (s', v) =
        if s = s' ∧ (Equiv.refl (Fin q × Unit)) ((cellPtRead Y).tens (cellWv Y) (cellW Y) v).1 =
          ((cellPtRead Y).tens (cellWv Y) (cellW Y) v).2 then 1 else 0 := by
    intro s s' o v
    have hv : v = (cellAppendEquiv Y (cellWv Y) (cellW Y)).symm
        ((((cellAppendEquiv Y (cellWv Y) (cellW Y) v).1).1, ()), (((cellAppendEquiv Y (cellWv Y) (cellW Y) v).2).1,
          ())) := (Equiv.symm_apply_apply _ v).symm
    have h := pairReadAll_cellCapWvW Y s' s ((cellAppendEquiv Y (cellWv Y) (cellW Y) v).1).1
      ((cellAppendEquiv Y (cellWv Y) (cellW Y) v).2).1
    change pairReadAll Y ((Detectors.Alpha.AWords.dagger (EDagY) (LObjY)).adjoint (cellCupW Y)) (s, o) (s', v) = _
    conv_lhs => rw [hv]
    refine h.trans (if_congr ?_ rfl rfl)
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1.symm, Prod.ext h2 rfl⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1.symm, congrArg Prod.fst h2⟩
  have hρr : ∀ (u : oneSlotPt S × Fine.wordTy (YB) ((CBaseY) (cellW Y)))
      (w : oneSlotPt S × Fine.wordTy (YB) ((CBaseY) (cellW Y ⊗ 𝟙_ (Detectors.Alpha.AWords (LObjY))))),
      (cellPtRead Y).rd (ρ_ (cellW Y)).hom u w =
        if u.1 = w.1 ∧ u.2 = ((cellPtRead Y).tens (cellW Y) (𝟙_ _) w.2).1 then 1 else 0 := by
    intro u w
    have h := congrFun (congrFun (pairReadAll_rightUnitor_hom Y (show cellWireWords Y (cellW Y) from rfl)) u) w
    refine h.trans ((Matrix.submatrix_apply _ _ _ _ _).trans ((Matrix.one_apply).trans ?_))
    exact if_congr Prod.ext_iff rfl rfl
  have her : ∀ (u w : oneSlotPt S × Fine.wordTy (YB) ((CBaseY) (cellW Y))),
      (cellPtRead Y).rd (cellPosL Y) u w = if u.1 = cellPairPt S ∧ w.1 = cellPairPt S ∧ u.2 = w.2 then 1 else 0 :=
    fun u w => pairReadAll_cellPosL Y u.1 w.1 u.2 w.2
  have e := (cellPtRead Y).trace_legL (W := cellW Y) (Wv := cellWv Y) (H := H)
    (show (cellPtRead Y).wire (cellW Y) from rfl) (show (cellPtRead Y).wire (cellWv Y) from rfl) hχ
    (cellCapWvW_actual Y) ((EActY).rightUnitor_mem _)
    (cellPosL_actual Y) (Equiv.refl (Fin q × Unit)) (cellPairPt S) hP () (fun _ => rfl)
    (fun s s' o v => (hevr s s' o v).trans (if_congr Iff.rfl rfl rfl))
    (fun u w => (hρr u w).trans (if_congr Iff.rfl rfl rfl))
    (fun u w => (her u w).trans (if_congr Iff.rfl rfl rfl)) t b
  exact e

/-- **The trace of the left leg of the action in the middle at the cell from a chart** (Lemma 15.17, the premise `hL`
of the counit form): the left leg `L_b` of `cellLegL χ` has the trace `Σ_x χ_(t₀)((x, x) | b)` of the chart at the
copied point pair, the counit of `W Wᵛ` read through the chart. -/
theorem trace_cellMidL_legL {H : Detectors.Alpha.AWords (LObjY)} {χ : H ⟶ cellW Y ⊗ cellWv Y}
    (hχ : χ.hom ∈ (EActY).actual) (b : Fine.wordTy (YB) ((CBaseY) H)) :
    (cellMidL Y (cellLegL Y χ) b).trace =
      ∑ x, pairReadAll Y χ (cellPairPt S, (cellPtRead Y).pt (cellW Y) (cellWv Y) x x) (cellPairPt S, b) := by
  have e := trace_cellLegL Y hχ (cellPairPt S) b
  simp only [↓reduceIte] at e
  refine Eq.trans ?_ e
  unfold Matrix.trace
  simp only [Matrix.diag_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp (cellWEquiv Y).symm
    (fun x => (cellPtRead Y).cutLAct (cellLegL Y χ) (cellPairPt S) b x x)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
