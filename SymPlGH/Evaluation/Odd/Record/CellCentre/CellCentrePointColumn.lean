module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJHostChartWSplit
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostChartSurj
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJChartWUnitRead
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJLegLMul
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinActPinSum
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegsActDef
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegUnitL
public import SymPlGH.Evaluation.Odd.Structure.GradeMates
public import SymPlGH.Evaluation.Odd.Codes.PinUnitLegs
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCentre.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The centre points of the cell as word vectors of the host through the right leg (Lemma 15.17)

Lemma 15.17 (the points of `J` at the position pairs), Lemma 15.17 (the right leg acts on
`Sᵛ` at the matching cut), Lemma 15.17 (the unit of the letter acting through the legs), Section 15
(the host chart onto the double cut of the pad), Theorem 15.11 (the mate of grade one).

At the cell, for a closed map `p` read as the indicator of the point pair `s` (a position):

* `PtRead.rd_comp_unitRight_whiskerRight`: a state followed by the right action of `p` on the first letter reads at a
  point `t` as the cut past that letter from `s` to `t`, applied to the first coordinate of the state;
* `cellWvPinBlock_eq_W`: the block of the passage of the pins through `Wᵛ` from `s` to `t₀` is the transpose of the
  block through `W` from `t₀` to `s` (the mate of grade one);
* `cellLegRChart_centre`: **the R-leg reading of the position `p`**: the unit of the host on the wire twin through the
  chart, with `p` inserted between `W` and `Wᵛ`, reads at the copied point pair as `c_S P_(t₀ s)`, `P_(t₀ s)` the pin
  block of `Wᵛ`;
* `cellCentreVec`, `cellCentreVec_comp_chart`: that state lies in the final space of the chart (the two-sided cut),
  so it is the chart of the host vector `v_s = (u χ (p in the middle)) χᴴ`;
* `cellCentreCol`, `sum_cellCentreCol_legRChart`, `sum_cellCentreCol_midR`: **the word vector `w_s = c_S⁻¹ v_s` at
  `t₀`**: `Σ_b w_s(b) X_b = P_(t₀ s)` and `Σ_b w_s(b) R_(t, b) = [t = s] P_(t₀ s)`;
* `sum_cellCentre_pinAct`: with the unit column `η` of the host on the second leg, the vector `w_s ⊗ η` (at any
  weights of the pins of the opened word summing to one against the column `P_(t₀ s)`) acts through the legs with the
  pin moved as `P_(t₀ s) ⊗ 1`: the action premise of the position columns.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Chains.PtRead

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (K : PtRead C)

/-- **A state followed by a closed point indicator between the two letters, read at a point** (Lemma 15.17): if `p`
reads as the indicator of `s`, then `u ≫ ((ρ⁻¹ (W ◁ p) ρ) ▷ Wᵛ)` reads at `t` as `Σ_(y₁') Q_t(y₁, y₁') u_t(y₁', y)`,
`Q_t` the cut past `W` from `s` to `t`. -/
theorem rd_comp_unitRight_whiskerRight {W Wv Z : C} (hW : K.wire W) (hWv : K.wire Wv) {u : Z ⟶ W ⊗ Wv}
    (hu : K.act u) {p : 𝟙_ C ⟶ 𝟙_ C} (hp : K.act p) (hρ : K.act (ρ_ W).hom) (hρi : K.act (ρ_ W).inv)
    (hρr : ∀ u w, K.rd (ρ_ W).hom u w = if u.1 = w.1 ∧ u.2 = (K.tens W (𝟙_ C) w.2).1 then 1 else 0)
    (s : K.Pt) (hpr : ∀ s₁ s₂ o o', K.rd p (s₁, o) (s₂, o') = if s₁ = s ∧ s₂ = s then 1 else 0)
    (o₀ : K.ι (𝟙_ C)) (ho : ∀ o, o = o₀) (t : K.Pt) (y₁ : K.ι W) (y : K.ι Wv) (z : K.ι Z) :
    K.rd (u ≫ (((ρ_ W).inv ≫ (W ◁ p) ≫ (ρ_ W).hom) ▷ Wv)) (t, K.pt W Wv y₁ y) (t, z) =
      ∑ y₁', K.passCut W s t y₁ y₁' * K.rd u (t, K.pt W Wv y₁' y) (t, z) := by
  have he : K.act ((ρ_ W).inv ≫ (W ◁ p) ≫ (ρ_ W).hom) := K.act_comp hρi (K.act_comp (K.act_whiskerLeft hW hp) hρ)
  have hm := K.act_whiskerRight hWv he
  have hconj : (ρ_ W).hom ≫ ((ρ_ W).inv ≫ (W ◁ p) ≫ (ρ_ W).hom) = (W ◁ p) ≫ (ρ_ W).hom :=
    Iso.hom_inv_id_assoc _ _
  have hrd := K.rd_eq_passCut_of_rightUnitor hW he hp hρ hconj hρr s hpr o₀ ho
  rw [K.rd_comp hu hm, Matrix.mul_apply, K.sum_pair,
    Finset.sum_eq_single t (fun t' _ ht => Finset.sum_eq_zero fun w _ => by
      rw [K.rd_diag hu (t', w) (t, z) ht, mul_zero]) (fun h => absurd (Finset.mem_univ t) h),
    K.sum_tens W Wv]
  refine Finset.sum_congr rfl fun y₁' _ => ?_
  rw [Finset.sum_eq_single y (fun b _ hb => by
      rw [K.rd_whiskerRight hWv he, K.tens_pt, K.tens_pt]
      simp only [Ne.symm hb, ite_false, mul_zero, zero_mul])
    (fun h => absurd (Finset.mem_univ y) h)]
  rw [K.rd_whiskerRight hWv he, K.tens_pt, K.tens_pt, hrd]
  simp only [ite_true, mul_one, passCut]

end SymPlGH.Evaluation.Odd.Chains.PtRead

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory

section FinalCut

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] (d : MonoidalDagger C)

/-- **Final projection of a map read through the adjoint of an isometry**: if `ι ιᴴ = 1`, then
`(ιᴴ L)ᴴ (ιᴴ L) = Lᴴ L`. -/
theorem adjoint_comp_final_of_iso {P X Z : C} (ι : P ⟶ X) (L : P ⟶ Z) (hι : ι ≫ d.adjoint ι = 𝟙 P) :
    d.adjoint (d.adjoint ι ≫ L) ≫ (d.adjoint ι ≫ L) = d.adjoint L ≫ L := by
  rw [d.adjoint_comp, d.adjoint_adjoint, Category.assoc, ← Category.assoc ι, hι, Category.id_comp]

/-- **A state through a map whose final projection is a two-sided cut it is fixed by**: a map `m` after the image
`u χ`, sent back through `χᴴ` and then through `χ`, is `u χ m`. -/
theorem state_final_cut (z : 𝟙_ C ⟶ 𝟙_ C) {A X Z : C} (u : A ⟶ X) (χ : X ⟶ Z) (m : Z ⟶ Z)
    (hP : d.adjoint χ ≫ χ = unitLeft z Z ≫ unitRight z Z) (hL : χ ≫ unitLeft z Z = χ)
    (hR : χ ≫ unitRight z Z = χ) : (((u ≫ χ) ≫ m) ≫ d.adjoint χ) ≫ χ = (u ≫ χ) ≫ m := by
  rw [Category.assoc, hP, Category.assoc, ← Category.assoc m, ← unitLeft_natural, Category.assoc,
    ← unitRight_natural]
  simp only [Category.assoc]
  rw [reassoc_of% hR, reassoc_of% hL]

end FinalCut

section PinMoved

open Matrix
open scoped Kronecker

variable {Pt V A B n m : Type} [Fintype Pt] [DecidableEq Pt] [Fintype V] [Fintype A] [Fintype B] [Fintype n]
  [DecidableEq n] [Fintype m] [DecidableEq m]

/-- **A product vector through the action with the pin moved** (Lemma 15.17): if the action at `(x, v)` is
`Σ_(s') (R_(s', a) ⊗ L_b)(B_(x s')ᴴ ⊗ 1)` with `(a, b) = E v`, the column `col` carries the right legs to
`[s' = s] P` and `η` the left legs to `1`, then a vector `W(x, v) = f(x) col(a) η(b)` with
`Σ_x f(x) P B_(x s)ᴴ = P` acts as `P ⊗ 1`. -/
theorem sum_smul_pinMoved_legs (E : V ≃ A × B) (R : Pt → A → Matrix n n ℂ) (L : B → Matrix m m ℂ)
    (Bk : Pt → Pt → Matrix n n ℂ) (Act : Pt × V → Matrix (n × m) (n × m) ℂ)
    (hAct : ∀ x, Act x = ∑ s', (R s' (E x.2).1 ⊗ₖ L (E x.2).2) * ((Bk x.1 s')ᴴ ⊗ₖ (1 : Matrix m m ℂ)))
    (col : A → ℂ) (η : B → ℂ) (Ps : Matrix n n ℂ) (s : Pt)
    (hR : ∀ s', ∑ a, col a • R s' a = if s' = s then Ps else 0) (hL : ∑ b, η b • L b = 1)
    (f : Pt → ℂ) (hf : ∑ x, f x • (Ps * (Bk x s)ᴴ) = Ps)
    (W : Pt × V → ℂ) (hW : ∀ x, W x = f x.1 * (col (E x.2).1 * η (E x.2).2)) :
    ∑ x, W x • Act x = Ps ⊗ₖ (1 : Matrix m m ℂ) := by
  have hG : ∀ s', ∑ v, (col (E v).1 * η (E v).2) • (R s' (E v).1 ⊗ₖ L (E v).2) =
      (if s' = s then Ps else 0) ⊗ₖ (1 : Matrix m m ℂ) := fun s' => by
    rw [Codes.sum_unit_smul_legs E (R s') L col η _ (fun _ => rfl), hR s', hL]
  have hx : ∀ x₁, ∑ v, W (x₁, v) • Act (x₁, v) = f x₁ • ((Ps * (Bk x₁ s)ᴴ) ⊗ₖ (1 : Matrix m m ℂ)) := by
    intro x₁
    have e1 : ∀ v, W (x₁, v) • Act (x₁, v) = f x₁ • ∑ s', ((col (E v).1 * η (E v).2) •
        (R s' (E v).1 ⊗ₖ L (E v).2)) * ((Bk x₁ s')ᴴ ⊗ₖ (1 : Matrix m m ℂ)) := fun v => by
      rw [hW, hAct, mul_smul, Finset.smul_sum]
      simp only [Matrix.smul_mul]
    simp only [e1, ← Finset.smul_sum]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hG]
    rw [Finset.sum_eq_single s (fun s' _ h => by simp only [h, ite_false, Matrix.zero_kronecker, Matrix.zero_mul])
      (fun h => absurd (Finset.mem_univ s) h)]
    simp only [ite_true, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have hk : ∑ x₁, f x₁ • ((Ps * (Bk x₁ s)ᴴ) ⊗ₖ (1 : Matrix m m ℂ)) =
      (∑ x₁, f x₁ • (Ps * (Bk x₁ s)ᴴ)) ⊗ₖ (1 : Matrix m m ℂ) := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul, Finset.sum_mul, mul_assoc]
  rw [Fintype.sum_prod_type]
  simp only [hx]
  rw [hk, hf]

end PinMoved

end SymPlGH.Evaluation.Odd.Chains

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.LObjY Notation.AlphY Notation.ExtCY_2 Notation.CBaseY Notation.EActY Notation.CRY
  Notation.CRc Notation.EDagY Notation.AWY Notation.PosEY Notation.WLY Notation.eBY Notation.cSY Notation.padInclY
  Notation.ExtLetters Notation.UReal Notation.inclTF Notation.probeLetters Notation.XW

/-! ### The pin blocks of `Wᵛ` as transposed pin blocks of `W` -/

include Y in
/-- The blocks of the left carrier of grade `N − 1` are the transposed opposite blocks of grade one (Theorem 15.11). -/
theorem cellW_mate_block (s : Bool) (j l : S.outer.X s) :
    passageBlock ((S.W (period - 1)).pass s) j l = (passageBlock ((S.W 1).pass s) l j)ᵀ := by
  have hN : 1 ≤ period := C.entryPositive
  obtain ⟨-, lawsQL, lawsPL, -⟩ := pair.outerChargedPassage_dualLaws C finite S.charts
  have h1 : (1 + (period - 1)) % period = 0 := by
    rw [Nat.add_sub_cancel' hN, Nat.mod_self]
  have h2 : ((period - 1) * 1 + (period - 1) * (period - 1)) % period = 0 := by
    rw [← Nat.mul_add, Nat.mul_mod, h1, Nat.mul_zero, Nat.zero_mod]
  cases s
  · rw [(S.passW (period - 1)).2, (S.passW 1).2]
    exact passageBlock_mate_of_add hN lawsQL h2 j l
  · rw [(S.passW (period - 1)).1, (S.passW 1).1]
    exact passageBlock_mate_of_add hN lawsPL h1 j l

/-- **The pin block of `Wᵛ` from `s` to `t` is the transposed pin block of `W` from `t` to `s`**, entrywise in the
coordinates of the letters. -/
theorem cellWvPinBlock_eq_W (t s : oneSlotPt S) (i j : Fin q) :
    cellWvPinBlock Y t s i j = cellPairPassMat Y (cellW Y) ((cellWireLetterEquiv Y false).symm j, s)
      (t, (cellWireLetterEquiv Y false).symm i) := by
  have h1 := congrFun (congrFun (cellPairPassMat_letter_true Y) ((cellWireLetterEquiv Y true).symm i, t))
    (s, (cellWireLetterEquiv Y true).symm j)
  have h2 := congrFun (congrFun (cellPairPassMat_letter_false Y) ((cellWireLetterEquiv Y false).symm j, s))
    (t, (cellWireLetterEquiv Y false).symm i)
  simp only [Matrix.submatrix_apply, Prod.map_apply, id_eq, Equiv.apply_symm_apply] at h1 h2
  have hv : passageBlock (pairPassage (S.W (period - 1))) t s = (passageBlock (pairPassage (S.W 1)) s t)ᵀ := by
    obtain ⟨m₁, m₂⟩ := t
    obtain ⟨s₁, s₂⟩ := s
    rw [passageBlock_successiveCablePassage, passageBlock_successiveCablePassage, cellW_mate_block Y false,
      cellW_mate_block Y true, ← Matrix.transpose_mul, outer_blocks_commute (S.W 1)]
  have e := congrFun (congrFun hv i) j
  simp only [passageBlock, Matrix.transpose_apply] at e
  show cellPairPassMat Y (cellWv Y) ((cellWireLetterEquiv Y true).symm i, t)
    (s, (cellWireLetterEquiv Y true).symm j) = _
  rw [h1, h2]
  exact e

/-! ### The R-leg reading of a position -/

/-- **The unit of the host on the wire twin through the chart reads at the copied point pair as `c_S` times the
coordinate pairing.** -/
theorem hostWireUnit_chart_read (x' z : Fin q × Unit) :
    pairReadAll Y (hostWireUnit Y ≫ Y.jHostChartW)
      (cellPairPt S, (cellPtRead Y).pt (cellW Y) (cellWv Y) x' z) (cellPairPt S, ()) =
        if z = x' then (cSY) else 0 := by
  obtain ⟨y, ⟨⟩⟩ := x'
  obtain ⟨y', ⟨⟩⟩ := z
  have e0 := (congrArg (pairReadAll Y) (hostWireUnit_jHostChartW Y)).trans (hostLetterUnit_jHostChartL Y)
  have e1 := congrFun (congrFun e0 (cellPairPt S, (cellPtRead Y).pt (cellW Y) (cellWv Y) (y, ()) (y', ())))
    (cellPairPt S, ())
  have e2 := pairReadAll_cellPosCup Y (cellPairPt S) y y'
  simp only [Matrix.smul_apply, smul_eq_mul] at e1
  refine e1.trans ?_
  erw [e2]
  by_cases h : y = y'
  · subst h; simp
  · have h' : ¬ ((y', ()) : Fin q × Unit) = (y, ()) := fun e => h (congrArg Prod.fst e).symm
    simp [h, h']

/-- **The closed map `p` inserted between `W` and `Wᵛ`**: its right action on `W`, beside `Wᵛ`. -/
abbrev cellPosBetween (p : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ 𝟙_ (Detectors.Alpha.AWords (LObjY))) :
    cellW Y ⊗ cellWv Y ⟶ cellW Y ⊗ cellWv Y :=
  unitRight p (cellW Y) ▷ cellWv Y

/-- The map between positions of an actual scalar is actual. -/
theorem cellPosBetween_actual {p : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ 𝟙_ (Detectors.Alpha.AWords (LObjY))}
    (hpA : p.hom ∈ (EActY).actual) : (cellPosBetween Y p).hom ∈ (EActY).actual :=
  (EActY).whiskerRight_mem _ ((EActY).comp_mem (actual_rightUnitorInv (EActY) _)
    ((EActY).comp_mem ((EActY).whiskerLeft_mem _ hpA) ((EActY).rightUnitor_mem _)))

/-- **The R-leg reading of a position, entrywise**: for a closed map `p` read as the indicator of the point pair `s`,
the unit of the host on the wire twin through the chart, with `p` between `W` and `Wᵛ`, reads at the copied point pair
as `c_S` times the pin block of `Wᵛ` from `s` to `t₀`. -/
theorem cellCentre_read (hχ : Y.jHostChartW.hom ∈ (EActY).actual)
    (p : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ 𝟙_ (Detectors.Alpha.AWords (LObjY)))
    (hpA : p.hom ∈ (EActY).actual) (s : oneSlotPt S)
    (hpr : ∀ s₁ s₂ (o o' : Unit), pairReadAll Y p (s₁, o) (s₂, o') = if s₁ = s ∧ s₂ = s then 1 else 0)
    (i j : Fin q) :
    pairReadAll Y ((hostWireUnit Y ≫ Y.jHostChartW) ≫ cellPosBetween Y p)
      (cellPairPt S, (cellPtRead Y).pt (cellW Y) (cellWv Y) ((cellWireLetterEquiv Y true).symm j)
        ((cellWireLetterEquiv Y true).symm i)) (cellPairPt S, ()) =
      (cSY) * cellWvPinBlock Y (cellPairPt S) s i j := by
  have hu : (hostWireUnit Y ≫ Y.jHostChartW).hom ∈ (EActY).actual := (EActY).comp_mem (hostWireUnit_actual Y) hχ
  have hW : cellWireWords Y (cellW Y) := rfl
  have hρr : ∀ (u : oneSlotPt S × Fine.wordTy (YB) ((CBaseY) (cellW Y)))
      (w : oneSlotPt S × Fine.wordTy (YB) ((CBaseY) (cellW Y ⊗ 𝟙_ (Detectors.Alpha.AWords (LObjY))))),
      (cellPtRead Y).rd (ρ_ (cellW Y)).hom u w =
        if u.1 = w.1 ∧ u.2 = ((cellPtRead Y).tens (cellW Y) (𝟙_ _) w.2).1 then 1 else 0 := by
    intro u w
    have h := congrFun (congrFun (pairReadAll_rightUnitor_hom Y hW) u) w
    refine h.trans ((Matrix.submatrix_apply _ _ _ _ _).trans ((Matrix.one_apply).trans ?_))
    exact if_congr Prod.ext_iff rfl rfl
  have hch : CheckerboardBlockProjections ((cellPtRead Y).pass (cellW Y)) := by
    change CheckerboardBlockProjections (cellPairPassMat Y (cellW Y))
    rw [cellPairPassMat_eq_pairPassage]
    exact pairPassage_magic _
  have hQ := (cellPtRead Y).passCut_eq_passageBlock hch s (cellPairPt S)
  have a := (cellPtRead Y).rd_comp_unitRight_whiskerRight (show (cellPtRead Y).wire (cellW Y) from rfl)
    (show (cellPtRead Y).wire (cellWv Y) from rfl) hu hpA ((EActY).rightUnitor_mem _)
    (actual_rightUnitorInv (EActY) _) (fun u w => (hρr u w).trans (if_congr Iff.rfl rfl rfl)) s
    (fun s₁ s₂ o o' => (hpr s₁ s₂ o o').trans (if_congr Iff.rfl rfl rfl)) () (fun _ => rfl) (cellPairPt S)
    ((cellWireLetterEquiv Y true).symm j) ((cellWireLetterEquiv Y true).symm i) ()
  have b : ∀ y₁' : Fin q × Unit, (cellPtRead Y).passCut (cellW Y) s (cellPairPt S)
      ((cellWireLetterEquiv Y true).symm j) y₁' * (cellPtRead Y).rd (hostWireUnit Y ≫ Y.jHostChartW)
        (cellPairPt S, (cellPtRead Y).pt (cellW Y) (cellWv Y) y₁' ((cellWireLetterEquiv Y true).symm i))
        (cellPairPt S, ()) =
      if (cellWireLetterEquiv Y true).symm i = y₁' then
        (cellPtRead Y).passCut (cellW Y) s (cellPairPt S) ((cellWireLetterEquiv Y true).symm j) y₁' * (cSY)
      else 0 := fun y₁' => by
    have h := hostWireUnit_chart_read Y y₁' ((cellWireLetterEquiv Y true).symm i)
    refine (congrArg (fun x => (cellPtRead Y).passCut (cellW Y) s (cellPairPt S)
      ((cellWireLetterEquiv Y true).symm j) y₁' * x) h).trans ?_
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd h1 h2
    · exact absurd h2 h1
    · exact mul_zero _
  refine a.trans ((Finset.sum_congr rfl fun y₁' _ => b y₁').trans ?_)
  refine (Finset.sum_eq_single ((cellWireLetterEquiv Y true).symm i) (fun y _ hy => ?_)
    (fun h => absurd (Finset.mem_univ _) h)).trans ?_
  · simp only [Ne.symm hy, ite_false]
  simp only [ite_true]
  rw [hQ, cellWvPinBlock_eq_W Y, mul_comm]
  rfl

/-- **The R-leg reading of a position** (Lemma 15.17): the unit of the host on the wire twin through the chart, with
`p` between `W` and `Wᵛ`, reads at the copied point pair, its first letter turned, as `c_S P_(t₀ s)`. -/
theorem cellLegRChart_centre (hχ : Y.jHostChartW.hom ∈ (EActY).actual)
    (p : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ 𝟙_ (Detectors.Alpha.AWords (LObjY)))
    (hpA : p.hom ∈ (EActY).actual) (s : oneSlotPt S)
    (hpr : ∀ s₁ s₂ (o o' : Unit), pairReadAll Y p (s₁, o) (s₂, o') = if s₁ = s ∧ s₂ = s then 1 else 0) :
    cellLegRChart Y ((hostWireUnit Y ≫ Y.jHostChartW) ≫ cellPosBetween Y p) () =
      (cSY) • cellWvPinBlock Y (cellPairPt S) s :=
  Matrix.ext fun i j => by
    rw [Matrix.smul_apply, smul_eq_mul]
    exact cellCentre_read Y hχ p hpA s hpr i j

/-- The realization of the two probes in their wire twin is an isometry, as a map of words. -/
theorem probeRealW_comp_adjoint :
    (InducedCategory.homMk (inclTF) : (probeLetters) ⟶ (XW)) ≫
      (AWY).adjoint (InducedCategory.homMk (inclTF) : (probeLetters) ⟶ (XW)) = 𝟙 (probeLetters) := by
  apply InducedCategory.hom_ext
  apply InducedCategory.hom_ext
  have hadj : BimCat.adj (inclTF).hom = BimCat.adj ((UReal) true).toReal.incl.hom ⊗ₘ
      BimCat.adj ((UReal) false).toReal.incl.hom := BimCat.adj_tensorHom_bim _ _
  change (inclTF).hom ≫ BimCat.adj (inclTF).hom = 𝟙 _
  rw [hadj]
  exact inclTF_iso_hom Y

/-- **The final projection of the chart of the host letters on the wire twin is the two-sided cut by the position of
the cell** (Lemma 15.17). -/
theorem jHostChartW_adjoint_comp_self :
    (AWY).adjoint Y.jHostChartW ≫ Y.jHostChartW =
      unitLeft (cellPosAW Y) (cellW Y ⊗ cellWv Y) ≫ unitRight (cellPosAW Y) (cellW Y ⊗ cellWv Y) :=
  (congrArg (fun c => (AWY).adjoint c ≫ c) (jHostChartW_eq_adjoint_comp Y)).trans
    ((adjoint_comp_final_of_iso (AWY) (InducedCategory.homMk (inclTF) : (probeLetters) ⟶ (XW)) Y.jHostChartL
      (probeRealW_comp_adjoint Y)).trans (jHostChartL_adjoint_comp Y))

/-- **The host vector of the centre point at `p`**: the unit of the host through the chart, `p` inserted between `W`
and `Wᵛ`, and back through the adjoint of the chart. -/
def cellCentreVec (p : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ 𝟙_ (Detectors.Alpha.AWords (LObjY))) :
    𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ (XW) :=
  ((hostWireUnit Y ≫ Y.jHostChartW) ≫ cellPosBetween Y p) ≫ (AWY).adjoint Y.jHostChartW

/-- The centre vector of an actual scalar is actual, given that the host chart is. -/
theorem cellCentreVec_actual (hχ : Y.jHostChartW.hom ∈ (EActY).actual)
    {p : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ 𝟙_ (Detectors.Alpha.AWords (LObjY))}
    (hpA : p.hom ∈ (EActY).actual) : (cellCentreVec Y p).hom ∈ (EActY).actual :=
  (EActY).comp_mem ((EActY).comp_mem ((EActY).comp_mem (hostWireUnit_actual Y) hχ) (cellPosBetween_actual Y hpA))
    ((EActY).adjoint_mem hχ)

/-- **The chart carries the host vector of the centre point to the unit with `p` between the letters**: that state
lies in the two-sided cut, the final space of the chart. -/
theorem cellCentreVec_comp_chart (p : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ 𝟙_ (Detectors.Alpha.AWords (LObjY))) :
    cellCentreVec Y p ≫ Y.jHostChartW = (hostWireUnit Y ≫ Y.jHostChartW) ≫ cellPosBetween Y p := by
  have hL : Y.jHostChartW ≫ unitLeft (cellPosAW Y) (cellW Y ⊗ cellWv Y) = Y.jHostChartW :=
    (jHostChartW_cut Y).symm
  have hR : Y.jHostChartW ≫ unitRight (cellPosAW Y) (cellW Y ⊗ cellWv Y) = Y.jHostChartW := jHostChartW_cutR Y
  exact state_final_cut (AWY) (cellPosAW Y) (hostWireUnit Y) Y.jHostChartW (cellPosBetween Y p)
    (jHostChartW_adjoint_comp_self Y) hL hR

/-- **The word vector of the centre point at `p`**: the host vector read at the copied point pair, over `c_S`. -/
def cellCentreCol (p : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ 𝟙_ (Detectors.Alpha.AWords (LObjY))) :
    Fine.wordTy (YB) ((CBaseY) (XW)) → ℂ :=
  fun b => (cSY)⁻¹ * pairStateBlock Y (cellCentreVec Y p) b

/-- **The R-leg image of the word vector of the centre point is the pin block** (Lemma 15.17):
`Σ_b w_s(b) X_b = P_(t₀ s)`, `X_b` the chart at the copied point pair with its first letter turned. -/
theorem sum_cellCentreCol_legRChart (hχ : Y.jHostChartW.hom ∈ (EActY).actual)
    (p : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ 𝟙_ (Detectors.Alpha.AWords (LObjY)))
    (hpA : p.hom ∈ (EActY).actual) (s : oneSlotPt S)
    (hpr : ∀ s₁ s₂ (o o' : Unit), pairReadAll Y p (s₁, o) (s₂, o') = if s₁ = s ∧ s₂ = s then 1 else 0) :
    ∑ b, cellCentreCol Y p b • cellLegRChart Y Y.jHostChartW b = cellWvPinBlock Y (cellPairPt S) s := by
  have hv := cellCentreVec_actual Y hχ hpA
  have hC := cellLegRChart_centre Y hχ p hpA s hpr
  have hc := hostChartScale_ne_zero Y
  ext i j
  have e := (cellPtRead Y).sum_rd_unit_mul_rd hv hχ (cellPairPt S)
    ((cellPtRead Y).pt (cellW Y) (cellWv Y) ((cellWireLetterEquiv Y true).symm j)
      ((cellWireLetterEquiv Y true).symm i)) ()
  have e1 : (cellPtRead Y).rd (cellCentreVec Y p ≫ Y.jHostChartW) = pairReadAll Y
      ((hostWireUnit Y ≫ Y.jHostChartW) ≫ cellPosBetween Y p) :=
    congrArg (pairReadAll Y) (cellCentreVec_comp_chart Y p)
  have e2 : pairReadAll Y ((hostWireUnit Y ≫ Y.jHostChartW) ≫ cellPosBetween Y p)
      (cellPairPt S, (cellPtRead Y).pt (cellW Y) (cellWv Y) ((cellWireLetterEquiv Y true).symm j)
        ((cellWireLetterEquiv Y true).symm i)) (cellPairPt S, ()) = (cSY) * cellWvPinBlock Y (cellPairPt S) s i j := by
    have h := congrFun (congrFun hC i) j
    simp only [Matrix.smul_apply, smul_eq_mul] at h
    exact h
  have e3 : ∑ b, pairStateBlock Y (cellCentreVec Y p) b * cellLegRChart Y Y.jHostChartW b i j =
      (cSY) * cellWvPinBlock Y (cellPairPt S) s i j :=
    e.trans ((congrFun (congrFun e1 _) _).trans e2)
  have e4 : ∀ b, (cellCentreCol Y p b • cellLegRChart Y Y.jHostChartW b) i j =
      (cSY)⁻¹ * (pairStateBlock Y (cellCentreVec Y p) b * cellLegRChart Y Y.jHostChartW b i j) := fun b => by
    rw [Matrix.smul_apply, smul_eq_mul]
    exact mul_assoc _ _ _
  rw [Matrix.sum_apply, Finset.sum_congr rfl fun b _ => e4 b, ← Finset.mul_sum, e3, ← mul_assoc,
    inv_mul_cancel₀ hc, one_mul]

/-- **The word vector of the centre point acts through the right leg at the pin `t` as `[t = s] P_(t₀ s)`**
(Lemma 15.17). -/
theorem sum_cellCentreCol_midR (hχ : Y.jHostChartW.hom ∈ (EActY).actual)
    (p : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ 𝟙_ (Detectors.Alpha.AWords (LObjY)))
    (hpA : p.hom ∈ (EActY).actual) (s : oneSlotPt S)
    (hpr : ∀ s₁ s₂ (o o' : Unit), pairReadAll Y p (s₁, o) (s₂, o') = if s₁ = s ∧ s₂ = s then 1 else 0)
    (t : oneSlotPt S) :
    ∑ b, cellCentreCol Y p b • cellMidR Y (cellLegR Y Y.jHostChartW) (t, b) =
      if t = s then cellWvPinBlock Y (cellPairPt S) s else 0 := by
  have h1 : ∀ b, cellMidR Y (cellLegR Y Y.jHostChartW) (t, b) = cellWvPinBlock Y (cellPairPt S) t *
      (cellWvPinBlock Y (cellPairPt S) t * (cellLegRChart Y Y.jHostChartW b * cellWvPinBlock Y (cellPairPt S) t)) :=
    fun b => cellMidR_legR_jHostChartW Y hχ t b
  simp only [h1]
  have h2 : ∑ b, cellCentreCol Y p b • (cellWvPinBlock Y (cellPairPt S) t *
      (cellWvPinBlock Y (cellPairPt S) t * (cellLegRChart Y Y.jHostChartW b * cellWvPinBlock Y (cellPairPt S) t))) =
      cellWvPinBlock Y (cellPairPt S) t * (cellWvPinBlock Y (cellPairPt S) t *
        ((∑ b, cellCentreCol Y p b • cellLegRChart Y Y.jHostChartW b) * cellWvPinBlock Y (cellPairPt S) t)) := by
    simp only [Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul]
  rw [h2, sum_cellCentreCol_legRChart Y hχ p hpA s hpr, cellWvPinBlock_row Y _ s t]
  by_cases h : t = s
  · subst h
    simp only [ite_true, cellWvPinBlock_row Y _ t t]
  · simp only [Ne.symm h, h, ite_false, Matrix.mul_zero]

/-! ### The action premise of the position columns -/

/-- **The centre column beside the unit on the opened word of the two host words**: at the pin `x` and the coordinates
`(a, b)` of the two host words, `f(x) w_s(a) c_S⁻¹ η(b)`, `η` the unit column of the host. -/
def cellCentreWord (p : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ 𝟙_ (Detectors.Alpha.AWords (LObjY)))
    (f : oneSlotPt S → ℂ) : openedIdx S (keptWord Y ((XW) ⊗ (XW))) → ℂ :=
  fun x => f x.1 * (cellCentreCol Y p
    (((cellKeptEquiv Y ((XW) ⊗ (XW))).trans (cellAppendEquiv Y (XW) (XW))) x.2).1 *
    ((cSY)⁻¹ * pairStateBlock Y (hostWireUnit Y)
      (((cellKeptEquiv Y ((XW) ⊗ (XW))).trans (cellAppendEquiv Y (XW) (XW))) x.2).2))

/-- **The centre column beside the unit acts through the legs with the pin moved as the pin block beside `1`**
(Lemma 15.17): for weights `f` of the pins with `Σ_x f(x) P_(t₀ s) P_(x s)ᴴ = P_(t₀ s)` (for instance
`f ≡ 1`, `cellCentre_weights_one`), `Σ_x W(x) A_x = P_(t₀ s) ⊗ 1` for `W = cellCentreWord p f`. -/
theorem sum_cellCentre_pinAct (hχ : Y.jHostChartW.hom ∈ (EActY).actual)
    (p : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ 𝟙_ (Detectors.Alpha.AWords (LObjY)))
    (hpA : p.hom ∈ (EActY).actual) (s : oneSlotPt S)
    (hpr : ∀ s₁ s₂ (o o' : Unit), pairReadAll Y p (s₁, o) (s₂, o') = if s₁ = s ∧ s₂ = s then 1 else 0)
    (f : oneSlotPt S → ℂ)
    (hf : ∑ x, f x • (cellWvPinBlock Y (cellPairPt S) s * (cellWvPinBlock Y x s)ᴴ) =
      cellWvPinBlock Y (cellPairPt S) s) :
    ∑ x, cellCentreWord Y p f x • cellPinAct Y (cellLegR Y Y.jHostChartW) (cellLegL Y Y.jHostChartW) x =
      cellWvPinBlock Y (cellPairPt S) s ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ) := by
  have hr := cellLegR_actual Y hχ
  have hl := cellLegL_actual Y hχ
  have hX : cellWireWords Y (XW) := jHostWire_wire Y
  have hL0 := sum_smul_cellMidL_legL Y hχ (pairStateBlock Y (hostWireUnit Y)) (cSY)
    (fun x' z => jHostChartW_unit_read Y hχ x' z)
  have hL : ∑ b, ((cSY)⁻¹ * pairStateBlock Y (hostWireUnit Y) b) • cellMidL Y (cellLegL Y Y.jHostChartW) b = 1 := by
    simp only [mul_smul]
    rw [← Finset.smul_sum, hL0, smul_smul, inv_mul_cancel₀ (hostChartScale_ne_zero Y), one_smul]
  have hAct : ∀ x : openedIdx S (keptWord Y ((XW) ⊗ (XW))),
      cellPinAct Y (cellLegR Y Y.jHostChartW) (cellLegL Y Y.jHostChartW) x =
        ∑ s', (cellMidR Y (cellLegR Y Y.jHostChartW)
          (s', (((cellKeptEquiv Y ((XW) ⊗ (XW))).trans (cellAppendEquiv Y (XW) (XW))) x.2).1) ⊗ₖ
          cellMidL Y (cellLegL Y Y.jHostChartW)
            (((cellKeptEquiv Y ((XW) ⊗ (XW))).trans (cellAppendEquiv Y (XW) (XW))) x.2).2) *
          ((cellWvPinBlock Y x.1 s')ᴴ ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ)) := fun x =>
    (cellPinAct_apply Y hr hl x).trans (Finset.sum_congr rfl fun s' _ =>
      congrArg (· * ((cellWvPinBlock Y x.1 s')ᴴ ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ)))
        (cellPinAct_eq Y hX hX hr hl (cellLegL_cut Y _) (s', x.2)))
  exact sum_smul_pinMoved_legs ((cellKeptEquiv Y ((XW) ⊗ (XW))).trans (cellAppendEquiv Y (XW) (XW)))
    (fun s' a => cellMidR Y (cellLegR Y Y.jHostChartW) (s', a)) (cellMidL Y (cellLegL Y Y.jHostChartW))
    (fun x s' => cellWvPinBlock Y x s') (cellPinAct Y (cellLegR Y Y.jHostChartW) (cellLegL Y Y.jHostChartW)) hAct
    (cellCentreCol Y p) (fun b => (cSY)⁻¹ * pairStateBlock Y (hostWireUnit Y) b) (cellWvPinBlock Y (cellPairPt S) s) s
    (sum_cellCentreCol_midR Y hχ p hpA s hpr) hL f hf (cellCentreWord Y p f) (fun _ => rfl)

/-- The constant weights `f ≡ 1` of the pins satisfy the weight premise of `sum_cellCentre_pinAct`: the pin blocks of
`Wᵛ` into `s` sum to `1`. -/
theorem cellCentre_weights_one (s : oneSlotPt S) :
    ∑ x, (1 : ℂ) • (cellWvPinBlock Y (cellPairPt S) s * (cellWvPinBlock Y x s)ᴴ) =
      cellWvPinBlock Y (cellPairPt S) s := by
  simp only [one_smul, cellWvPinBlock_conjTranspose Y, ← Finset.mul_sum, cellWvPinBlock_col Y, Matrix.mul_one]

/-- **The action premise `hact` of the position columns at the first fused letter** (Lemma 15.17): for the action
`c • cellLegsAct` of the comparison codes by the legs of the chart of the host letters, `c ≠ 0`, a vector `V` of the
opened word of the first fused letter equal to `c⁻¹` times the centre column beside the unit, read along the
identification of the opened words, acts as `P_(t₀ s) ⊗ 1`. -/
theorem hact_cellCentre (hχ : Y.jHostChartW.hom ∈ (EActY).actual)
    (p : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ 𝟙_ (Detectors.Alpha.AWords (LObjY)))
    (hpA : p.hom ∈ (EActY).actual) (s : oneSlotPt S)
    (hpr : ∀ s₁ s₂ (o o' : Unit), pairReadAll Y p (s₁, o) (s₂, o') = if s₁ = s ∧ s₂ = s then 1 else 0)
    (f : oneSlotPt S → ℂ)
    (hf : ∑ x, f x • (cellWvPinBlock Y (cellPairPt S) s * (cellWvPinBlock Y x s)ᴴ) =
      cellWvPinBlock Y (cellPairPt S) s)
    (Dt : RNatSort → OpenedCode S) (hw : ∀ j, (Dt (RNatSort.comp j)).word = keptWord Y ((XW) ⊗ (XW)))
    (c : ℂ) (hc : c ≠ 0) (V : openedIdx S (Dt (RNatSort.comp 0)).word → ℂ)
    (hV : ∀ x, V x = c⁻¹ * cellCentreWord Y p f (cast (congrArg (openedIdx S) (hw 0)) x)) :
    ∑ x, V x • (c • cellLegsAct Y Dt Y.jHostChartW hw 0 x) =
      cellWvPinBlock Y (cellPairPt S) s ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ) := by
  have hs : ∀ (a : ℂ) (M : Matrix (Fin q × (Fin q × Unit)) (Fin q × (Fin q × Unit)) ℂ), (c⁻¹ * a) • (c • M) = a • M :=
    fun a M => by rw [smul_smul, mul_comm (c⁻¹ * a) c, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  have e1 : ∀ x, V x • (c • cellLegsAct Y Dt Y.jHostChartW hw 0 x) =
      cellCentreWord Y p f (cast (congrArg (openedIdx S) (hw 0)) x) •
        cellPinAct Y (cellLegR Y Y.jHostChartW) (cellLegL Y Y.jHostChartW)
          (cast (congrArg (openedIdx S) (hw 0)) x) := fun x => by
    have e : cellLegsAct Y Dt Y.jHostChartW hw 0 x = cellPinAct Y (cellLegR Y Y.jHostChartW)
        (cellLegL Y Y.jHostChartW) (cast (congrArg (openedIdx S) (hw 0)) x) :=
      ite_eq_left_of_eq_true _ _ (eq_self _)
    rw [e, hV]
    exact hs _ _
  rw [Finset.sum_congr rfl fun x _ => e1 x]
  exact (Fintype.sum_equiv (Equiv.cast (congrArg (openedIdx S) (hw 0)))
    (fun x => cellCentreWord Y p f (cast (congrArg (openedIdx S) (hw 0)) x) •
      cellPinAct Y (cellLegR Y Y.jHostChartW) (cellLegL Y Y.jHostChartW) (cast (congrArg (openedIdx S) (hw 0)) x))
    (fun y => cellCentreWord Y p f y • cellPinAct Y (cellLegR Y Y.jHostChartW) (cellLegL Y Y.jHostChartW) y)
    (fun _ => rfl)).trans (sum_cellCentre_pinAct Y hχ p hpA s hpr f hf)

/-- **The action premise `hact` of the position columns at the second fused letter** (Lemma 15.17): there the
legs act read along the source, so the same vector acts as `Uᴴ (P_(t₀ s) ⊗ 1) U`, `U = pairOneSrc`. -/
theorem hact_cellCentre_one (hχ : Y.jHostChartW.hom ∈ (EActY).actual)
    (p : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ 𝟙_ (Detectors.Alpha.AWords (LObjY)))
    (hpA : p.hom ∈ (EActY).actual) (s : oneSlotPt S)
    (hpr : ∀ s₁ s₂ (o o' : Unit), pairReadAll Y p (s₁, o) (s₂, o') = if s₁ = s ∧ s₂ = s then 1 else 0)
    (f : oneSlotPt S → ℂ)
    (hf : ∑ x, f x • (cellWvPinBlock Y (cellPairPt S) s * (cellWvPinBlock Y x s)ᴴ) =
      cellWvPinBlock Y (cellPairPt S) s)
    (Dt : RNatSort → OpenedCode S) (hw : ∀ j, (Dt (RNatSort.comp j)).word = keptWord Y ((XW) ⊗ (XW)))
    (c : ℂ) (hc : c ≠ 0) (V : openedIdx S (Dt (RNatSort.comp 1)).word → ℂ)
    (hV : ∀ x, V x = c⁻¹ * cellCentreWord Y p f (cast (congrArg (openedIdx S) (hw 1)) x)) :
    ∑ x, V x • (c • cellLegsAct Y Dt Y.jHostChartW hw 1 x) =
      (pairOneSrc (period := period) D)ᴴ * (cellWvPinBlock Y (cellPairPt S) s ⊗ₖ
        (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ)) * pairOneSrc (period := period) D := by
  have hs : ∀ (a : ℂ) (M : Matrix (Fin q × (Fin q × Unit)) (Fin q × (Fin q × Unit)) ℂ), (c⁻¹ * a) • (c • M) = a • M :=
    fun a M => by rw [smul_smul, mul_comm (c⁻¹ * a) c, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  have e1 : ∀ x, V x • (c • cellLegsAct Y Dt Y.jHostChartW hw 1 x) =
      (pairOneSrc (period := period) D)ᴴ * (cellCentreWord Y p f (cast (congrArg (openedIdx S) (hw 1)) x) •
        cellPinAct Y (cellLegR Y Y.jHostChartW) (cellLegL Y Y.jHostChartW)
          (cast (congrArg (openedIdx S) (hw 1)) x)) * pairOneSrc (period := period) D := fun x => by
    have e : cellLegsAct Y Dt Y.jHostChartW hw 1 x = (pairOneSrc (period := period) D)ᴴ *
        cellPinAct Y (cellLegR Y Y.jHostChartW) (cellLegL Y Y.jHostChartW) (cast (congrArg (openedIdx S) (hw 1)) x) *
          pairOneSrc (period := period) D :=
      ite_eq_right_of_eq_false _ _ (eq_false (by decide))
    rw [e, hV, hs, Matrix.mul_smul, Matrix.smul_mul]
  rw [Finset.sum_congr rfl fun x _ => e1 x, ← Finset.sum_mul, ← Finset.mul_sum]
  congr 2
  exact (Fintype.sum_equiv (Equiv.cast (congrArg (openedIdx S) (hw 1)))
    (fun x => cellCentreWord Y p f (cast (congrArg (openedIdx S) (hw 1)) x) •
      cellPinAct Y (cellLegR Y Y.jHostChartW) (cellLegL Y Y.jHostChartW) (cast (congrArg (openedIdx S) (hw 1)) x))
    (fun y => cellCentreWord Y p f y • cellPinAct Y (cellLegR Y Y.jHostChartW) (cellLegL Y Y.jHostChartW) y)
    (fun _ => rfl)).trans (sum_cellCentre_pinAct Y hχ p hpA s hpr f hf)

/-- **The position of the cell is an actual closed map read as the indicator of the copied point pair**: the premises
`hpA`, `hpr` of the centre column at `s = t₀`. -/
theorem cellPosAW_centrePremises : (cellPosAW Y).hom ∈ (EActY).actual ∧
    ∀ s₁ s₂ (o o' : Unit), pairReadAll Y (cellPosAW Y) (s₁, o) (s₂, o') =
      if s₁ = cellPairPt S ∧ s₂ = cellPairPt S then 1 else 0 :=
  ⟨cellPosAW_actual Y, fun s₁ s₂ o o' => pairReadAll_cellPosAW Y s₁ s₂ o o'⟩

end RNatCell

end SymPlGH.Evaluation.Odd.Record
