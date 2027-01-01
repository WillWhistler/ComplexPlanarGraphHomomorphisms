module

public import SymPlGH.Evaluation.Odd.Chains.PtReadTensorFix
public import SymPlGH.Evaluation.Odd.Chains.PtReadPosFix
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegUnitR
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJChartW
public import SymPlGH.Evaluation.Odd.Record.Cell.CellChartCounitKillsW
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJUnitPinK3
public import SymPlGH.Evaluation.Odd.Record.Cell.CellGradeFlips
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJAssembly
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundleOpened
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinActCarries
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# A code on the word of two host letters is literal for the passage of the pin through each letter (Lemma 15.17)

Lemma 15.17, Section 15 (the positions of the cell commute with both probes; the probes are realized isometrically in
`Wᵛ W Wᵛ W`), Lemma 15.17 (the reading at the cell through the realization).

At the cell of a support pair, with `X = Wᵛ W Wᵛ W ⊗ Wᵛ W Wᵛ W` the wire twin of the two probe letters `P_R P_L`:

* `cellPosAW_probe_unitCommutes`, `probeLetters_unitCommutes`: the position of the cell acts equally on both sides of
  each probe and of the two probe letters;
* `probeRange_cut_fix`: the range projection `ι ιᴴ` of the realization `ι` of the two probes in `X` commutes with the
  position from the left end of `X` to its right end, so its reading at the copied point pair is fixed by the cut of the
  points returning past `X`;
* `pairReadAll_probeConj`: a map `e` of the word of two host letters reads as its conjugate `(ιᴴ ⊗ ιᴴ) e (ι ⊗ ι)` on
  `X X`, whose realization is that of `e`;
* `jWordCode_pin_fix`, `jWordCode_pin_fix_left`: **for every code on the word of two host letters the columns of the
  isometry of its range, read at the copied point pair, are fixed by the cut of the second letter (`hQi`) and of the
  first letter**: the passage of the copied point through each letter is literal on the range.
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
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes

section Generic

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- A map followed by the identity of a product and a comparison is the map followed by the comparison. -/
theorem comp_idTensor_comp {P Q₁ Q₂ R : C} (i : P ⟶ Q₁ ⊗ Q₂) (a : Q₁ ⊗ Q₂ ⟶ R) :
    i ≫ (𝟙 Q₁ ⊗ₘ 𝟙 Q₂) ≫ a = i ≫ a := by
  rw [MonoidalCategory.id_tensorHom_id, Category.id_comp]

/-- Two maps tensored, then two maps tensored and a comparison: the composites tensored, then the comparison. -/
theorem tensor_tensor_comp {A A' B B' D D' Z : C} (i : A ⟶ B) (j : A' ⟶ B') (r : B ⟶ D) (s : B' ⟶ D')
    (a : D ⊗ D' ⟶ Z) : (i ⊗ₘ j) ≫ ((r ⊗ₘ s) ≫ a) = ((i ≫ r) ⊗ₘ (j ≫ s)) ≫ a := by
  rw [← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom]

/-- **A map conjugated by two isometries and then realized by `R` is the map realized by the isometries followed by
`R`.** -/
theorem adjoint_conj_tensor (d : MonoidalDagger C) {A A' B B' Z : C} (i : A ⟶ B) (j : A' ⟶ B')
    (g : A ⊗ A' ⟶ A ⊗ A') (R : B ⊗ B' ⟶ Z) :
    d.adjoint R ≫ ((d.adjoint i ⊗ₘ d.adjoint j) ≫ g ≫ (i ⊗ₘ j)) ≫ R =
      d.adjoint ((i ⊗ₘ j) ≫ R) ≫ g ≫ ((i ⊗ₘ j) ≫ R) := by
  rw [d.adjoint_comp, ReadWords.adjoint_tensorHom']
  simp only [Category.assoc]

/-- The range projection of the rows of a matrix permuted is the range projection permuted. -/
theorem submatrix_mul_conjTranspose_self {m n h : Type} [Fintype h] (A : Matrix m h ℂ) (σ : n ≃ m) :
    A.submatrix σ id * (A.submatrix σ id)ᴴ = (A * Aᴴ).submatrix σ σ := by
  ext x y
  simp [Matrix.mul_apply]

/-- The Gram of the rows of a matrix permuted is its Gram. -/
theorem conjTranspose_mul_submatrix_self {m n h : Type} [Fintype m] [Fintype n] (A : Matrix m h ℂ) (σ : n ≃ m) :
    (A.submatrix σ id)ᴴ * A.submatrix σ id = Aᴴ * A := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id]
  exact Fintype.sum_equiv σ _ _ (fun _ => rfl)

end Generic

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.LObjY Notation.AlphY Notation.ExtCY_2 Notation.CBaseY Notation.EActY Notation.CRY
  Notation.CRc Notation.EDagY Notation.AWY Notation.PosEY Notation.UReal Notation.inclTF Notation.probeLetters
  Notation.XW

/-! ### The position on the probe letters -/

/-- **The position of the cell acts equally on both sides of each probe** (Section 15). -/
theorem cellPosAW_probe_unitCommutes (b : Bool) :
    UnitCommutes (cellPosAW Y).hom (LObjY (Sum.inr (Sum.inl b))) := by
  have h := Detectors.Alpha.unitCommutes_comp
    (cellUnitReal_commutes Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw b true)
    (cellUnitReal_commutes Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw b false)
  change UnitCommutes (PosEY) _
  unfold cellPosE
  rw [ReadWords.inlHom_comp]
  exact h

/-- **The position of the cell acts equally on both sides of the two probe letters.** -/
theorem probeLetters_unitCommutes : UnitCommutes (cellPosAW Y) (probeLetters) :=
  Fine.unitCommutes_tensor (letter_unitCommutes _ (cellPosAW_probe_unitCommutes Y true))
    (letter_unitCommutes _ (cellPosAW_probe_unitCommutes Y false))

/-! ### The range of the realization of the two probes in the wire twin -/

/-- **The realization of the two probe letters in their wire twin**, as a map of words. -/
abbrev probeIncl : (probeLetters) ⟶ XW := InducedCategory.homMk (inclTF)

/-- The probe inclusion is actual. -/
theorem probeIncl_actual : (probeIncl Y).hom ∈ (EActY).actual :=
  Detectors.Alpha.actual_tensorHom (EActY) ((UReal) true).toReal.incl_actual ((UReal) false).toReal.incl_actual

/-- The probe inclusion is an isometry. -/
theorem probeIncl_iso : probeIncl Y ≫ (AWY).adjoint (probeIncl Y) = 𝟙 _ :=
  InducedCategory.hom_ext (tensor_isometry (EDagY) ((UReal) true).toReal.incl_iso ((UReal) false).toReal.incl_iso)

/-- **The range projection of the realization of the two probes in their wire twin.** -/
abbrev probeRange : XW ⟶ XW := (AWY).adjoint (probeIncl Y) ≫ probeIncl Y

/-- The probe range is actual. -/
theorem probeRange_actual : (probeRange Y).hom ∈ (EActY).actual :=
  (EActY).comp_mem ((EActY).adjoint_mem (probeIncl_actual Y)) (probeIncl_actual Y)

/-- **The range of the two probes commutes with the position from the left end of the wire twin to its right end.** -/
theorem probeRange_posComm :
    unitLeft (cellPosAW Y) (XW) ≫ probeRange Y = probeRange Y ≫ unitRight (cellPosAW Y) (XW) :=
  unitLeft_comp_eq_comp_unitRight (cellPosAW Y) rfl (probeLetters_unitCommutes Y)

/-- **The position of the cell acting at the left end of a word of the letters `W`, `Wᵛ` reads at the copied point
pair as the identity.** -/
theorem rd_unitLeft_cellPosAW {U : Detectors.Alpha.AWords (LObjY)} (hU : cellWireWords Y U)
    (y y' : Fine.wordTy (YB) ((CBaseY) U)) :
    (cellPtRead Y).rd (unitLeft (cellPosAW Y) U) (cellPairPt S, y) (cellPairPt S, y') = if y = y' then 1 else 0 := by
  have hUw : (cellPtRead Y).wire U := hU
  have hli : (λ_ U).inv.hom ∈ (EActY).actual := ChainData.leftUnitor_inv_actual (act := EActY) _
  have hL : (unitLeft (cellPosAW Y) U).hom ∈ (EActY).actual :=
    (EActY).comp_mem hli ((EActY).comp_mem ((EActY).whiskerRight_mem _ (cellPosAW_actual Y))
      ((EActY).leftUnitor_mem _))
  have hlr := (cellPtRead Y).rd_leftUnitor_hom_of_inv (X := U) hli ((EActY).leftUnitor_mem _)
    (fun u w => (congrFun (congrFun (pairReadAll_id_wire Y hU) u) w).trans Matrix.one_apply)
    (fun u w => (congrFun (congrFun (pairReadAll_leftUnitor_inv Y hU) u) w).trans
      ((Matrix.one_apply).trans (if_congr Prod.ext_iff rfl rfl))) () (fun _ => rfl)
  have e := (cellPtRead Y).rd_eq_ind_of_leftUnitor hUw hL (cellPosAW_actual Y) ((EActY).leftUnitor_mem _)
    (Iso.hom_inv_id_assoc (λ_ U) _) hlr (cellPairPt S) (fun s s' o o' => pairReadAll_cellPosAW Y s s' o o') ()
    (fun _ => rfl) (cellPairPt S) (cellPairPt S) y y'
  refine e.trans ?_
  by_cases h : y = y'
  · simp [h]
  · simp [h]
    exact h

/-- **The position of the cell acting at the right end of a word of the letters `W`, `Wᵛ` reads at the copied point
pair as the cut of the points returning past the word.** -/
theorem rd_unitRight_cellPosAW {U : Detectors.Alpha.AWords (LObjY)} (hU : cellWireWords Y U)
    (y y' : Fine.wordTy (YB) ((CBaseY) U)) :
    (cellPtRead Y).rd (unitRight (cellPosAW Y) U) (cellPairPt S, y) (cellPairPt S, y') =
      (cellPtRead Y).passCut U (cellPairPt S) (cellPairPt S) y y' := by
  have hUw : (cellPtRead Y).wire U := hU
  have hri : (ρ_ U).inv.hom ∈ (EActY).actual := by
    have h := (EActY).adjoint_mem ((EActY).rightUnitor_mem (Detectors.Alpha.aread (LObjY) U))
    rwa [(ReadWords.dagger _ BimCat.bimMonoidalDagger).adjoint_rightUnitor] at h
  have hR : (unitRight (cellPosAW Y) U).hom ∈ (EActY).actual :=
    (EActY).comp_mem hri ((EActY).comp_mem ((EActY).whiskerLeft_mem _ (cellPosAW_actual Y))
      ((EActY).rightUnitor_mem _))
  have hρr : ∀ (u : oneSlotPt S × Fine.wordTy (YB) ((CBaseY) U))
      (w : oneSlotPt S × Fine.wordTy (YB) ((CBaseY) (U ⊗ 𝟙_ (Detectors.Alpha.AWords (LObjY))))),
      (cellPtRead Y).rd (ρ_ U).hom u w =
        if u.1 = w.1 ∧ u.2 = ((cellPtRead Y).tens U (𝟙_ _) w.2).1 then 1 else 0 := by
    intro u w
    have h := congrFun (congrFun (pairReadAll_rightUnitor_hom Y hU) u) w
    refine h.trans ((Matrix.submatrix_apply _ _ _ _ _).trans ((Matrix.one_apply).trans ?_))
    exact if_congr Prod.ext_iff rfl rfl
  exact (cellPtRead Y).rd_eq_passCut_of_rightUnitor hUw hR (cellPosAW_actual Y) ((EActY).rightUnitor_mem _)
    (Iso.hom_inv_id_assoc (ρ_ U) _) hρr (cellPairPt S) (fun s s' o o' => pairReadAll_cellPosAW Y s s' o o') ()
    (fun _ => rfl) (cellPairPt S) (cellPairPt S) y y'

/-- **The range of the two probes read at the copied point pair is fixed by the cut of the points returning past the
wire twin** (Section 15). -/
theorem probeRange_cut_fix (a b : Fine.wordTy (YB) ((CBaseY) (XW))) :
    ∑ c, (cellPtRead Y).passCut (XW) (cellPairPt S) (cellPairPt S) a c *
        (cellPtRead Y).rd (probeRange Y) (cellPairPt S, c) (cellPairPt S, b) =
      (cellPtRead Y).rd (probeRange Y) (cellPairPt S, a) (cellPairPt S, b) := by
  have hX : cellWireWords Y (XW) := jHostWire_wire Y
  have hli : (λ_ (XW)).inv.hom ∈ (EActY).actual := ChainData.leftUnitor_inv_actual (act := EActY) _
  have hri : (ρ_ (XW)).inv.hom ∈ (EActY).actual := by
    have h := (EActY).adjoint_mem ((EActY).rightUnitor_mem (Detectors.Alpha.aread (LObjY) (XW)))
    rwa [(ReadWords.dagger _ BimCat.bimMonoidalDagger).adjoint_rightUnitor] at h
  have hL : (unitLeft (cellPosAW Y) (XW)).hom ∈ (EActY).actual :=
    (EActY).comp_mem hli ((EActY).comp_mem ((EActY).whiskerRight_mem _ (cellPosAW_actual Y))
      ((EActY).leftUnitor_mem _))
  have hR : (unitRight (cellPosAW Y) (XW)).hom ∈ (EActY).actual :=
    (EActY).comp_mem hri ((EActY).comp_mem ((EActY).whiskerLeft_mem _ (cellPosAW_actual Y))
      ((EActY).rightUnitor_mem _))
  have hLr := rd_unitLeft_cellPosAW Y hX
  have hRr := rd_unitRight_cellPosAW Y hX
  have hc := probeRange_posComm Y
  have r := (cellPtRead Y).rd_fix_of_pos_comm (probeRange_actual Y) hL hR hc (cellPairPt S) hLr hRr a b
  exact r

/-- The word `XW` is a wire word. -/
theorem xw_wire : (cellPtRead Y).wire (XW) := jHostWire_wire Y

/-! ### A map of the word of two host letters on the wire twins -/

/-- **A map of the word of two host letters conjugated into the wire twins of its probe letters.** -/
abbrev probeConj (e : Y.jWord ⟶ Y.jWord) : (XW) ⊗ (XW) ⟶ (XW) ⊗ (XW) :=
  ((AWY).adjoint (probeIncl Y) ⊗ₘ (AWY).adjoint (probeIncl Y)) ≫ e ≫ (probeIncl Y ⊗ₘ probeIncl Y)

/-- The probe conjugate of an actual map is actual. -/
theorem probeConj_actual {e : Y.jWord ⟶ Y.jWord} (he : e.hom ∈ (EActY).actual) :
    (probeConj Y e).hom ∈ (EActY).actual :=
  (EActY).comp_mem (Detectors.Alpha.actual_tensorHom (EActY) ((EActY).adjoint_mem (probeIncl_actual Y))
    ((EActY).adjoint_mem (probeIncl_actual Y))) ((EActY).comp_mem he
      (Detectors.Alpha.actual_tensorHom (EActY) (probeIncl_actual Y) (probeIncl_actual Y)))

/-- The conjugate absorbs the ranges of the probes on both letters. -/
theorem probeConj_range (e : Y.jWord ⟶ Y.jWord) :
    probeConj Y e ≫ (probeRange Y ⊗ₘ probeRange Y) = probeConj Y e := by
  have h' : probeIncl Y ≫ (AWY).adjoint (probeIncl Y) ≫ probeIncl Y = probeIncl Y := by
    rw [← Category.assoc, probeIncl_iso, Category.id_comp]
  simp only [probeConj, probeRange, Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom, h']

/-- The realizations of the two probe letters, twice, followed by the realization of the wire twins: the realization of
the word of two host letters. -/
theorem rincl_probe_pair : (inclTF ⊗ₘ inclTF) ≫ (AlphY).rincl ((XW) ⊗ (XW)) = (AlphY).rincl Y.jWord := by
  have h1 : (AlphY).rincl ((XW) ⊗ (XW)) = ((AlphY).rincl (XW) ⊗ₘ (AlphY).rincl (XW)) ≫
      ((ExtCY).appendIso ((AlphY).rword (XW)) ((AlphY).rword (XW))).inv := rfl
  have h2 : (AlphY).rincl Y.jWord = ((inclTF ≫ ((ExtCY).appendIso [true, false, true, false]
      [true, false, true, false]).inv) ⊗ₘ (inclTF ≫ ((ExtCY).appendIso [true, false, true, false]
      [true, false, true, false]).inv)) ≫
      ((ExtCY).appendIso ((AlphY).rword (XW)) ((AlphY).rword (XW))).inv := rfl
  have hx : inclTF ≫ (AlphY).rincl (XW) =
      inclTF ≫ ((ExtCY).appendIso [true, false, true, false] [true, false, true, false]).inv :=
    (congrArg (inclTF ≫ ·) (rincl_jRealWord_pair Y)).trans (comp_idTensor_comp (inclTF)
      ((ExtCY).appendIso [true, false, true, false] [true, false, true, false]).inv)
  have h4 := tensor_tensor_comp (inclTF) (inclTF) ((AlphY).rincl (XW)) ((AlphY).rincl (XW))
    ((ExtCY).appendIso ((AlphY).rword (XW)) ((AlphY).rword (XW))).inv
  exact (congrArg ((inclTF ⊗ₘ inclTF) ≫ ·) h1).trans (h4.trans ((congrArg
    (fun x => (x ⊗ₘ x) ≫ ((ExtCY).appendIso ((AlphY).rword (XW)) ((AlphY).rword (XW))).inv) hx).trans h2.symm))

/-- **The realization of the conjugate is the realization of the map.** -/
theorem realize_probeConj (e : Y.jWord ⟶ Y.jWord) :
    (AlphY).realize (probeConj Y e).hom = (AlphY).realize e.hom := by
  have key := adjoint_conj_tensor (EDagY) (inclTF) (inclTF) e.hom ((AlphY).rincl ((XW) ⊗ (XW)))
  exact key.trans (congrArg (fun x => (EDagY).adjoint x ≫ e.hom ≫ x) (rincl_probe_pair Y))

/-- **A map of the word of two host letters reads at the cell as its conjugate on the wire twins** (Lemma 15.17). -/
theorem pairReadAll_probeConj (e : Y.jWord ⟶ Y.jWord) : pairReadAll Y (probeConj Y e) = pairReadAll Y e := by
  unfold pairReadAll cellLastRead
  conv_lhs => rw [realize_probeConj Y e]
  rfl

/-! ### The literal passage of the pin through each letter for every map of the word of two host letters -/

/-! ### The literal passage of the pin through each letter on the range of a code -/

variable {e : Y.jWord ⟶ Y.jWord} {mu : Y.jWord ⊗ Y.jWord ⟶ Y.jWord}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ Y.jWord}

/-- The split coordinates of the opened word of two host letters read the map at the coordinates of the wire twins. -/
theorem jWord_prodE_coord (hw : keptWord Y Y.jWord = keptWord Y ((XW) ⊗ (XW))) (t : oneSlotPt S)
    (a b : Fine.wordTy (YB) ((CBaseY) (XW))) :
    ((Equiv.refl (oneSlotPt S)).prodCongr (cellKeptEquiv Y Y.jWord)) ((cellPinProdE Y hw).symm (t, (a, b))) =
      (t, (cellPtRead Y).pt (XW) (XW) a b) :=
  Prod.ext rfl ((cellKeptEquiv Y ((XW) ⊗ (XW))).apply_symm_apply _)

/-- The range projection of a code on the word of two host letters, on the split coordinates. -/
theorem jWord_embR_range_prodE (K : CellWordCode Y Y.jWord e mu u)
    (hw : keptWord Y Y.jWord = keptWord Y ((XW) ⊗ (XW))) (t t' : oneSlotPt S)
    (x x' : Fine.wordTy (YB) ((CBaseY) (XW)) × Fine.wordTy (YB) ((CBaseY) (XW))) :
    (K.embR.submatrix (cellPinProdE Y hw).symm id * (K.embR.submatrix (cellPinProdE Y hw).symm id)ᴴ) (t, x) (t', x') =
      (cellPtRead Y).rd (probeConj Y e) (t, (cellPtRead Y).pt (XW) (XW) x.1 x.2)
        (t', (cellPtRead Y).pt (XW) (XW) x'.1 x'.2) := by
  have h1 := submatrix_mul_conjTranspose_self K.embR (cellPinProdE Y hw).symm
  have hr : K.embR * K.embRᴴ = rhat Y e := K.embR_range
  calc (K.embR.submatrix (cellPinProdE Y hw).symm id * (K.embR.submatrix (cellPinProdE Y hw).symm id)ᴴ) (t, x) (t', x')
      = (K.embR * K.embRᴴ) ((cellPinProdE Y hw).symm (t, x)) ((cellPinProdE Y hw).symm (t', x')) :=
        congrFun (congrFun h1 (t, x)) (t', x')
    _ = rhat Y e ((cellPinProdE Y hw).symm (t, x)) ((cellPinProdE Y hw).symm (t', x')) :=
        congrFun (congrFun hr _) _
    _ = pairReadAll Y e (((Equiv.refl (oneSlotPt S)).prodCongr (cellKeptEquiv Y Y.jWord))
          ((cellPinProdE Y hw).symm (t, x))) (((Equiv.refl (oneSlotPt S)).prodCongr (cellKeptEquiv Y Y.jWord))
          ((cellPinProdE Y hw).symm (t', x'))) :=
        congrFun (congrFun (rhat_eq_pairReadAll e) _) _
    _ = pairReadAll Y e (t, (cellPtRead Y).pt (XW) (XW) x.1 x.2) (t', (cellPtRead Y).pt (XW) (XW) x'.1 x'.2) :=
        congrArg₂ (pairReadAll Y e) (jWord_prodE_coord Y hw t x.1 x.2) (jWord_prodE_coord Y hw t' x'.1 x'.2)
    _ = (cellPtRead Y).rd (probeConj Y e) (t, (cellPtRead Y).pt (XW) (XW) x.1 x.2)
          (t', (cellPtRead Y).pt (XW) (XW) x'.1 x'.2) :=
        (congrFun (congrFun (pairReadAll_probeConj Y e) _) _).symm

/-- The range embedding of a code on the word of two host letters is an isometry onto the product. -/
theorem jWord_embR_iso_prodE (K : CellWordCode Y Y.jWord e mu u)
    (hw : keptWord Y Y.jWord = keptWord Y ((XW) ⊗ (XW))) :
    (K.embR.submatrix (cellPinProdE Y hw).symm id)ᴴ * K.embR.submatrix (cellPinProdE Y hw).symm id = 1 :=
  (conjTranspose_mul_submatrix_self K.embR (cellPinProdE Y hw).symm).trans K.embR_iso

/-- The range embedding of a code on the word of two host letters is diagonal on the product. -/
theorem jWord_embR_diag_prodE (K : CellWordCode Y Y.jWord e mu u)
    (hw : keptWord Y Y.jWord = keptWord Y ((XW) ⊗ (XW)))
    (x : Fine.wordTy (YB) ((CBaseY) (XW)) × Fine.wordTy (YB) ((CBaseY) (XW))) (t : oneSlotPt S)
    (x' : Fine.wordTy (YB) ((CBaseY) (XW)) × Fine.wordTy (YB) ((CBaseY) (XW))) (ht : t ≠ cellPairPt S) :
    (K.embR.submatrix (cellPinProdE Y hw).symm id * (K.embR.submatrix (cellPinProdE Y hw).symm id)ᴴ)
      (cellPairPt S, x) (t, x') = 0 := by
  rw [jWord_embR_range_prodE Y K hw]
  exact pairReadAll_diag Y (probeConj_actual Y K.he) _ _ (Ne.symm ht)

/-- **The range of a code on the word of two host letters is literal for the passage of the copied point through the
second letter** (Lemma 15.17; the premise `hQi`): the columns of the isometry of its range at the copied point pair are
fixed by the cut of the points returning past the second wire twin. -/
theorem jWordCode_pin_fix (K : CellWordCode Y Y.jWord e mu u)
    (hw : keptWord Y Y.jWord = keptWord Y ((XW) ⊗ (XW))) (a b₁ : Fine.wordTy (YB) ((CBaseY) (XW)))
    (y : K.codeR.H) :
    ∑ b, (cellPtRead Y).passCut (XW) (cellPairPt S) (cellPairPt S) b₁ b *
        K.embR ((cellPinProdE Y hw).symm (cellPairPt S, (a, b))) y =
      K.embR ((cellPinProdE Y hw).symm (cellPairPt S, (a, b₁))) y := by
  refine iso_fix_of_block (K.embR.submatrix (cellPinProdE Y hw).symm id) (jWord_embR_iso_prodE Y K hw)
    (cellPairPt S) (fun x t x' ht => jWord_embR_diag_prodE Y K hw x t x' ht) _ (fun a b₁ x' => ?_) a b₁ y
  simp only [jWord_embR_range_prodE Y K hw]
  exact (cellPtRead Y).rd_fix_of_tensor_fix (xw_wire Y) (xw_wire Y) (probeRange_actual Y)
    (probeRange_actual Y) (probeConj_actual Y K.he) (probeConj_range Y e) (cellPairPassMat_unitary' Y (XW))
    (cellPairPt S) (probeRange_cut_fix Y) (probeRange_cut_fix Y) a b₁ _

/-- **The range of a code on the word of two host letters is literal for the passage of the copied point through the
first letter** (Lemma 15.17). -/
theorem jWordCode_pin_fix_left (K : CellWordCode Y Y.jWord e mu u)
    (hw : keptWord Y Y.jWord = keptWord Y ((XW) ⊗ (XW))) (a b : Fine.wordTy (YB) ((CBaseY) (XW)))
    (y : K.codeR.H) :
    ∑ a', (cellPtRead Y).passCut (XW) (cellPairPt S) (cellPairPt S) a a' *
        K.embR ((cellPinProdE Y hw).symm (cellPairPt S, (a', b))) y =
      K.embR ((cellPinProdE Y hw).symm (cellPairPt S, (a, b))) y := by
  refine iso_fix_of_block_left (K.embR.submatrix (cellPinProdE Y hw).symm id) (jWord_embR_iso_prodE Y K hw)
    (cellPairPt S) (fun x t x' ht => jWord_embR_diag_prodE Y K hw x t x' ht) _ (fun a b x' => ?_) a b y
  simp only [jWord_embR_range_prodE Y K hw]
  exact (cellPtRead Y).rd_fix_of_tensor_fix_left (xw_wire Y) (xw_wire Y)
    (probeRange_actual Y) (probeRange_actual Y) (probeConj_actual Y K.he) (probeConj_range Y e)
    (cellPairPassMat_unitary' Y (XW)) (cellPairPt S) (probeRange_cut_fix Y) a b _

/-- **The isometry of the range of a code on the word of two host letters, read at the copied point pair, lies in the
ranges of the probes on both letters**: `i((t₀, a, b), y) = Σ_(a'', b'') P(a, a'') P(b, b'') i((t₀, a'', b''), y)`,
`P` the reading at `t₀` of the range of the realization of the two probes in their wire twin. -/
theorem jWordCode_pin_expand (K : CellWordCode Y Y.jWord e mu u)
    (hw : keptWord Y Y.jWord = keptWord Y ((XW) ⊗ (XW))) (a b : Fine.wordTy (YB) ((CBaseY) (XW)))
    (y : K.codeR.H) :
    K.embR ((cellPinProdE Y hw).symm (cellPairPt S, (a, b))) y =
      ∑ a'', ∑ b'', (cellPtRead Y).rd (probeRange Y) (cellPairPt S, a) (cellPairPt S, a'') *
        (cellPtRead Y).rd (probeRange Y) (cellPairPt S, b) (cellPairPt S, b'') *
          K.embR ((cellPinProdE Y hw).symm (cellPairPt S, (a'', b''))) y := by
  refine iso_expand_of_block (K.embR.submatrix (cellPinProdE Y hw).symm id) (jWord_embR_iso_prodE Y K hw)
    (cellPairPt S) (fun x t x' ht => jWord_embR_diag_prodE Y K hw x t x' ht)
    (fun a a'' => (cellPtRead Y).rd (probeRange Y) (cellPairPt S, a) (cellPairPt S, a''))
    (fun b b'' => (cellPtRead Y).rd (probeRange Y) (cellPairPt S, b) (cellPairPt S, b'')) (fun a b x' => ?_) a b y
  simp only [jWord_embR_range_prodE Y K hw]
  exact (cellPtRead Y).rd_eq_tensor_expand (xw_wire Y) (xw_wire Y) (probeRange_actual Y)
    (probeRange_actual Y) (probeConj_actual Y K.he) (probeConj_range Y e) (cellPairPassMat_unitary' Y (XW))
    (cellPairPt S) (probeRange_cut_fix Y) a b _

end RNatCell

end SymPlGH.Evaluation.Odd.Record
