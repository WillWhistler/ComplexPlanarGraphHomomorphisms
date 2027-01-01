module

public import SymPlGH.Evaluation.Odd.Record.Centre.CentreTurnedNatural
public import SymPlGH.Evaluation.Odd.Record.PairOneSourceMembers
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedLetterSplit
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinActMember
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellPin.Notation
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# The adjoint coaction of the turned action of the centre is actual (Lemma 15.17)

Lemma 15.17 (the centre point acts on the
pair word by the host product), Lemma 15.17 (the readings of actual maps at the opened words are
members), Section 15 (the letters `l(R, 1)` and `l(L, −1)` are identified through the source).

The action of the coordinates of the opened word of `X₁` on `Wᵛ` read from a right action `g : X₁ Wᵛ → Wᵛ` at the
diagonal pin, `A_w(y', y) = κ ĝ((p, y'), (p, (w, y)))`, has an actual adjoint coaction `(w, y) y' ↦ (A_w)ᴴ(y, y')`
from the pin chart of `l(L, −1)` to the chart of the opened word and the pin chart: it is the adjoint of
`κ · ε ĝ ι`, the opened letter split `ι` (`openedLetterSplit_mem`), the reading `ĝ` of an actual map (`rhat_mem`)
and the counit `ε` of the pins beside the letter (`oneSlot_counit_mem`); the pin-diagonal `ĝ` makes `ε ĝ ι` the
reading at the diagonal pin (`pinCounit_mul_apply`). Conjugated by the unitary `U = H / √q` of the grade of
`l(R, 1)`, the coaction is `(1 ⊗ Uᴴ) M U` (`conjAct_adjCoaction`), a member at `l(R, 1)` since the core `H` is a
member from `l(R, 1)` to `l(L, −1)` (`srcCore_letter_mem`) and the scales give the rational `1 / q`. Together: the
adjoint coaction of `centreHeadAct` on both head letters, the input `hA` of `centreHost_actualAdj`
(`centreHeadAct_hA`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix
open SymPlGH.OrderedCoordinateMatrix (ofEquiv ofEquiv_apply)
open scoped Kronecker

section Generic

variable {Q P Wx Z W X Y' : Type} [Fintype P] [DecidableEq P] [Fintype Wx] [DecidableEq Wx]

/-- **The counit of the pins after a pin-diagonal map reads the map at the diagonal pin**: for `K` the counit of the
pins beside the coordinate `c y'` and `R` vanishing off the diagonal of the pins, `(K R)(y', (p, z)) = R((p, c y'),
(p, z))`. -/
theorem pinCounit_mul_apply (K : Matrix Q (P × Wx) ℂ) (c : Q → Wx)
    (hK : ∀ y' p z, K y' (p, z) = if z = c y' then 1 else 0)
    (R : Matrix (P × Wx) (P × Z) ℂ) (hd : ∀ p p' y z, p ≠ p' → R (p, y) (p', z) = 0)
    (y' : Q) (p₀ : P) (z₀ : Z) : (K * R) y' (p₀, z₀) = R (p₀, c y') (p₀, z₀) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single p₀, Finset.sum_eq_single (c y')]
  · simp only [hK, ↓reduceIte, one_mul]
  · intro z _ hz
    simp only [hK, hz, ↓reduceIte, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h
  · intro p _ hp
    exact Finset.sum_eq_zero fun z _ => by rw [hd p p₀ z z₀ hp, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

omit [Fintype P] [DecidableEq P] [Fintype Wx] [DecidableEq Wx] in
/-- **A map before a permutation read along a bijection of its rows** reads the map at the permuted column. -/
theorem mul_ofEquiv_submatrix_apply [Fintype Z] [DecidableEq Y'] (R : Matrix W Z ℂ) (e : X ≃ Y') (t : Z ≃ Y')
    (i : W) (x : X) : (R * (ofEquiv e).submatrix t id) i x = R i (t.symm (e x)) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (t.symm (e x))]
  · simp only [Matrix.submatrix_apply, ofEquiv_apply, id, Equiv.apply_symm_apply, ↓reduceIte, mul_one]
  · intro z _ hz
    have h' : ¬ (t z = e x) := fun h => hz (t.eq_symm_apply.mpr h)
    simp only [Matrix.submatrix_apply, ofEquiv_apply, id, h', ↓reduceIte, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

omit [Fintype P] [DecidableEq P] [Fintype Wx] [DecidableEq Wx] in
/-- **The adjoint coaction of an action conjugated by `U`** is the adjoint coaction of the action between `U` and
`1 ⊗ Uᴴ`: `(Uᴴ A_w U)ᴴ = Uᴴ A_wᴴ U`. -/
theorem conjAct_adjCoaction [Fintype X] [DecidableEq X] [Fintype Y'] (U : Matrix Y' Y' ℂ) (A : X → Matrix Y' Y' ℂ) :
    (Matrix.of fun (wy : X × Y') y => (conjAct U A wy.1)ᴴ wy.2 y) =
      ((1 : Matrix X X ℂ) ⊗ₖ Uᴴ) * (Matrix.of fun (wy : X × Y') y => (A wy.1)ᴴ wy.2 y) * U := by
  ext ⟨w, y⟩ y'
  have e : (conjAct U A w)ᴴ = Uᴴ * ((A w)ᴴ * U) := by
    simp only [conjAct, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [Matrix.of_apply, e, Matrix.mul_assoc, Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Finset.sum_eq_single w]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul]
    rfl
  · intro w' _ hw'
    exact Finset.sum_eq_zero fun a _ => by
      rw [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hw'), zero_mul, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

end Generic

end SymPlGH.Evaluation.Odd.Codes

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
  SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces.Pair SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Codes
open SymPlGH.OrderedCoordinateMatrix (ofEquiv ofEquiv_apply)
open SymPlGH.Record.Direct (emptyChart)
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.Lp Notation.cw_cellPin Notation.WI Notation.LObjY Notation.EActY Notation.AlphY Notation.HostY

/-! ### The counit of the pins beside `Wᵛ` and the opened split at `Wᵛ` -/

/-- **A member into the opened word of a list is a member into the opened word of an equal list**, read through the
cast of the coordinates. -/
theorem bank_openedKept_castOut {v v' : List (Fin (Charged.dLetters period))} (h : v = v') {Jt : Type} [Fintype Jt]
    {a : ℕ} {sh : Fin a → Bool} {cu : Fin a → (Lp).PortCurrent} {χ : Matrix (Fin a → Fin q ⊕ Fin q) Jt ℂ}
    {Mx : Matrix (openedIdx S v) Jt ℂ}
    (hM : Mx ∈ (Lp).currentCodeMapBank sh (shores (openedKeptWord D period v)) cu
      (currents (openedKeptWord D period v)) χ (openedKeptChart S v)) :
    Mx.submatrix ((Equiv.refl (oneSlotPt S)).prodCongr (Equiv.cast (congrArg WI h.symm))) id ∈
      (Lp).currentCodeMapBank sh (shores (openedKeptWord D period v')) cu (currents (openedKeptWord D period v')) χ
        (openedKeptChart S v') := by
  subst h
  refine Set.mem_of_eq_of_mem ?_ hM
  ext ⟨p, z⟩ j
  rfl

/-- **The counit of the pins beside `Wᵛ` is a member** from the opened word of `Wᵛ` to the letter `l(L, −1)`: the
counit of the one-slot algebra (`oneSlot_counit_mem`) beside the identity of the word of the letter. -/
theorem wvPinCounit_mem : ∃ K : Matrix (Fin q) (openedIdx S (keptWord Y (cellWv Y))) ℂ,
    (∀ y' p z, K y' (p, z) = if z = centreWvKept Y y' then 1 else 0) ∧
    K ∈ (Lp).currentCodeMapBank (shores (openedKeptWord D period (keptWord Y (cellWv Y))))
      (shores (chargedLetterWord D period (Charged.dletter period false Degree.negOne)))
      (currents (openedKeptWord D period (keptWord Y (cellWv Y))))
      (currents (chargedLetterWord D period (Charged.dletter period false Degree.negOne)))
      (openedKeptChart S (keptWord Y (cellWv Y)))
      (wordPinChart (chargedLetterWord D period (Charged.dletter period false Degree.negOne))) := by
  have h1 := (Lp).currentCodeMapBank_parallel (oneSlot_counit_mem Y)
    (chargedWordChart_wire C Y.positive [Charged.dletter period false Degree.negOne])
  have h2 := (Lp).currentCodeMapBank_recastCuts
    (u' := shores (openedKeptWord D period (keptWord Y (cellWv Y))))
    (v' := shores (chargedLetterWord D period (Charged.dletter period false Degree.negOne)))
    (p' := currents (openedKeptWord D period (keptWord Y (cellWv Y))))
    (q' := currents (chargedLetterWord D period (Charged.dletter period false Degree.negOne)))
    (A' := openedKeptChart S (keptWord Y (cellWv Y)))
    (B' := wordPinChart (chargedLetterWord D period (Charged.dletter period false Degree.negOne))) h1 rfl rfl
    (shores_tensor (oneSlotWord D period) (cw [Charged.dletter period false Degree.negOne])).symm
    (by
      funext i
      fin_cases i
      rfl)
    (currents_tensor (oneSlotWord D period) (cw [Charged.dletter period false Degree.negOne])).symm
    (by
      funext i
      fin_cases i
      rfl)
    (Equiv.refl _) ((Equiv.prodPUnit (Fin q)).symm.trans (Equiv.punitProd _).symm)
    (by ext z ⟨p, u⟩; rfl)
    (by
      ext z y
      change (1 : ℂ) * (wordPinChart (chargedLetterWord D period (Charged.dletter period false Degree.negOne)) _ y *
        1) = _
      rw [one_mul, mul_one]
      exact congrArg (fun z' => wordPinChart (chargedLetterWord D period (Charged.dletter period false Degree.negOne))
        z' y) (funext fun i => congrArg z (Fin.ext (Nat.zero_add _))))
  refine ⟨_, fun y' p z => ?_, h2⟩
  have hc := centreWvKept_apply Y y'
  change CodeFamily.Carrier.onesRow (oneSlotPt S) () p *
    (1 : Matrix (WI [Charged.dletter period false Degree.negOne]) (WI [Charged.dletter period false Degree.negOne]) ℂ)
      (y', ()) z = _
  rw [CodeFamily.Carrier.onesRow, Matrix.of_apply, one_mul]
  by_cases h : z = centreWvKept Y y'
  · rw [h, hc, Matrix.one_apply_eq]
    exact (ite_eq_left_of_eq_true _ _ (eq_self _)).symm
  · exact (Matrix.one_apply_ne (fun e => h (e.symm.trans hc.symm))).trans
      (ite_eq_right_of_eq_false _ _ (eq_false h)).symm

/-- **The opened word of `X₁ Wᵛ` split as the opened word of `X₁` beside the letter `l(L, −1)` is a member**, and a
map after it reads at the coordinates `(p, (w, y)) ↦ (p, k⁻¹(w, y))` of the opened word of `X₁ Wᵛ`. -/
theorem wvOpenedSplit_mem (X₁ : Detectors.Alpha.AWords (LObjY)) :
    ∃ M : Matrix (openedIdx S (keptWord Y (X₁ ⊗ cellWv Y))) (openedIdx S (keptWord Y X₁) × Fin q) ℂ,
    (∀ {Wt : Type} (R : Matrix Wt (openedIdx S (keptWord Y (X₁ ⊗ cellWv Y))) ℂ) i (w : openedIdx S (keptWord Y X₁))
      (y : Fin q), (R * M) i (w, y) =
        R i (w.1, (keptCoord2 q period ((AlphY).rword X₁) ((AlphY).rword (cellWv Y))).symm (w.2, centreWvKept Y y))) ∧
    M ∈ (Lp).currentCodeMapBank
      (Fin.append (shores (openedKeptWord D period (keptWord Y X₁)))
        (shores (chargedLetterWord D period (Charged.dletter period false Degree.negOne))))
      (shores (openedKeptWord D period (keptWord Y (X₁ ⊗ cellWv Y))))
      (Fin.append (currents (openedKeptWord D period (keptWord Y X₁)))
        (currents (chargedLetterWord D period (Charged.dletter period false Degree.negOne))))
      (currents (openedKeptWord D period (keptWord Y (X₁ ⊗ cellWv Y))))
      (orderedProductChart (openedKeptChart S (keptWord Y X₁))
        (wordPinChart (chargedLetterWord D period (Charged.dletter period false Degree.negOne))))
      (openedKeptChart S (keptWord Y (X₁ ⊗ cellWv Y))) := by
  have he : keptWord Y X₁ ++ [Charged.dletter period false Degree.negOne] = keptWord Y (X₁ ⊗ cellWv Y) :=
    (wireKept_append period ((AlphY).rword X₁) ((AlphY).rword (cellWv Y))).symm
  have h := bank_openedKept_castOut he
    (openedLetterSplit_mem Y.xfer S C Y.positive (keptWord Y X₁) (Charged.dletter period false Degree.negOne))
  refine ⟨_, fun R i w y => ?_, h⟩
  have f1 : ((Equiv.refl (oneSlotPt S)).prodCongr (Equiv.cast (congrArg WI he.symm))).symm
      (openedLetterEquiv q S (keptWord Y X₁) (Charged.dletter period false Degree.negOne) (w, y)) =
      (w.1, (keptCoord2 q period ((AlphY).rword X₁) ((AlphY).rword (cellWv Y))).symm (w.2, (y, ()))) := rfl
  exact (Codes.mul_ofEquiv_submatrix_apply R _ _ i (w, y)).trans (congrArg (R i) (f1.trans
    (congrArg (fun v => (w.1, (keptCoord2 q period ((AlphY).rword X₁) ((AlphY).rword (cellWv Y))).symm (w.2, v)))
      (centreWvKept_apply Y y).symm)))

/-! ### The adjoint coaction on `l(L, −1)` -/

variable {Y}

/-- **The adjoint coaction of the pin reading of a right action on `Wᵛ` is actual** (Lemma 15.17): for an
actual `g : X₁ Wᵛ → Wᵛ` and a scale `κ` in the field, the coaction `(w, y) y' ↦ (A_w)ᴴ(y, y')` of
`A = wvReadAct κ g` is a member from the pin chart of `l(L, −1)` to the chart of the opened word of `X₁` and the pin
chart. -/
theorem wvReadAct_adjCoaction_mem (κ : ℂ) (t : D.presentation.field.K) (ht : t ≠ 0)
    (hκ : D.presentation.field.complexEmbedding t = κ) {X₁ : Detectors.Alpha.AWords (LObjY)}
    {g : X₁ ⊗ cellWv Y ⟶ cellWv Y} (hg : g.hom ∈ (EActY).actual) :
    (fun (wy : openedIdx S (keptWord Y X₁) × Fin q) y => (wvReadAct κ g wy.1)ᴴ wy.2 y) ∈
      (Lp).currentCodeMapBank (shores (chargedLetterWord D period (Charged.dletter period false Degree.negOne)))
      (Fin.append (shores (openedKeptWord D period (keptWord Y X₁)))
        (shores (chargedLetterWord D period (Charged.dletter period false Degree.negOne))))
      (currents (chargedLetterWord D period (Charged.dletter period false Degree.negOne)))
      (Fin.append (currents (openedKeptWord D period (keptWord Y X₁)))
        (currents (chargedLetterWord D period (Charged.dletter period false Degree.negOne))))
      (wordPinChart (chargedLetterWord D period (Charged.dletter period false Degree.negOne)))
      (orderedProductChart (openedKeptChart S (keptWord Y X₁))
        (wordPinChart (chargedLetterWord D period (Charged.dletter period false Degree.negOne)))) := by
  obtain ⟨K, hK, hKm⟩ := wvPinCounit_mem Y
  obtain ⟨M, hM, hMm⟩ := wvOpenedSplit_mem Y X₁
  have hR := rhat_mem Y hg
  have s1 := (Lp).currentCodeMapBank_series (chart_iso_classical (openedKeptChart_iso S _)) hMm hR
  have s2 := (Lp).currentCodeMapBank_series (chart_iso_classical (openedKeptChart_iso S _)) s1 hKm
  have s3 := currentCodeMapBank_read_smul ht s2
  have s4 := local_adjoint C Y.conj Y.keep s3
  refine Set.mem_of_eq_of_mem ?_ s4
  have hd : ∀ p p' y z, p ≠ p' → rhat Y g (p, y) (p', z) = 0 := fun p p' y z hp =>
    pairReadAll_pinDiag Y hg (a := p') (a' := p) hp (cellKeptEquiv Y (cellWv Y) y)
      (cellKeptEquiv Y (X₁ ⊗ cellWv Y) z)
  ext ⟨w, y⟩ y'
  have e1 : (K * (rhat Y g * M)) y' (w, y) = rhat Y g (w.1, centreWvKept Y y')
      (w.1, (keptCoord2 q period ((AlphY).rword X₁) ((AlphY).rword (cellWv Y))).symm (w.2, centreWvKept Y y)) :=
    (congrFun (congrFun (Matrix.mul_assoc K (rhat Y g) M).symm y') (w, y)).trans
      ((hM (K * rhat Y g) y' w y).trans (Codes.pinCounit_mul_apply K (centreWvKept Y) hK (rhat Y g) hd y' w.1 _))
  have e2 : wvReadAct κ g w y' y = D.presentation.field.complexEmbedding t * (K * (rhat Y g * M)) y' (w, y) :=
    (wvReadAct_eq_rhat κ g w y' y).trans (congrArg₂ (· * ·) hκ.symm e1.symm)
  exact congrArg star e2

/-- **The adjoint coaction on an opened word equal to the opened word of `X₁`**, read through the cast of the
coordinates. -/
theorem wvReadAct_adjCoaction_cast (κ : ℂ) (t : D.presentation.field.K) (ht : t ≠ 0)
    (hκ : D.presentation.field.complexEmbedding t = κ) {X₁ : Detectors.Alpha.AWords (LObjY)}
    {g : X₁ ⊗ cellWv Y ⟶ cellWv Y} (hg : g.hom ∈ (EActY).actual) {w : List (Fin (Charged.dLetters period))}
    (hw : w = keptWord Y X₁) :
    (fun (wy : openedIdx S w × Fin q) y => (wvReadAct κ g (wordCastAt Y hw wy.1))ᴴ wy.2 y) ∈
      (Lp).currentCodeMapBank (shores (chargedLetterWord D period (Charged.dletter period false Degree.negOne)))
      (Fin.append (shores (openedKeptWord D period w))
        (shores (chargedLetterWord D period (Charged.dletter period false Degree.negOne))))
      (currents (chargedLetterWord D period (Charged.dletter period false Degree.negOne)))
      (Fin.append (currents (openedKeptWord D period w))
        (currents (chargedLetterWord D period (Charged.dletter period false Degree.negOne))))
      (wordPinChart (chargedLetterWord D period (Charged.dletter period false Degree.negOne)))
      (orderedProductChart (openedKeptChart S w)
        (wordPinChart (chargedLetterWord D period (Charged.dletter period false Degree.negOne)))) := by
  subst hw
  exact wvReadAct_adjCoaction_mem κ t ht hκ hg

/-! ### The adjoint coaction on `l(R, 1)` -/

/-- **The adjoint coaction of the conjugate action on the head letter `l(R, 1)` is actual** (Lemma 15.17):
the coaction on `l(L, −1)` between the core of the grade of `l(R, 1)` and its adjoint, scaled by `1 / q`. -/
theorem wvReadAct_adjCoaction_conj (κ : ℂ) (t : D.presentation.field.K) (ht : t ≠ 0)
    (hκ : D.presentation.field.complexEmbedding t = κ) {X₁ : Detectors.Alpha.AWords (LObjY)}
    {g : X₁ ⊗ cellWv Y ⟶ cellWv Y} (hg : g.hom ∈ (EActY).actual) {w : List (Fin (Charged.dLetters period))}
    (hw : w = keptWord Y X₁) :
    (fun (wy : openedIdx S w × Fin q) y => (Codes.conjAct (rightHeadSrc (D := D) (period := period))
        (fun v => wvReadAct κ g (wordCastAt Y hw v)) wy.1)ᴴ wy.2 y) ∈
      (Lp).currentCodeMapBank (shores (chargedLetterWord D period (Charged.dletter period true Degree.one)))
      (Fin.append (shores (openedKeptWord D period w))
        (shores (chargedLetterWord D period (Charged.dletter period true Degree.one))))
      (currents (chargedLetterWord D period (Charged.dletter period true Degree.one)))
      (Fin.append (currents (openedKeptWord D period w))
        (currents (chargedLetterWord D period (Charged.dletter period true Degree.one))))
      (wordPinChart (chargedLetterWord D period (Charged.dletter period true Degree.one)))
      (orderedProductChart (openedKeptChart S w)
        (wordPinChart (chargedLetterWord D period (Charged.dletter period true Degree.one)))) := by
  have h0 := wvReadAct_adjCoaction_cast κ t ht hκ hg hw
  have hc := srcCore_letter_mem C Y.conj Y.keep (Charged.isKeptD_one period true)
    (letterEquiv_dletter_true Degree.one) chargeOf_partner_one
  have hout := (Lp).currentCodeMapBank_parallel (opened_wire (S := S) Y.xfer (chargedWordChart_wire C Y.positive w))
    (local_adjoint C Y.conj Y.keep hc)
  have s1 := (Lp).currentCodeMapBank_series (chart_iso_classical (CodeRanges.letter_iso _)) hc h0
  have s2 := (Lp).currentCodeMapBank_series (chart_iso_classical (orderedProductChart_isometry _ _
    (openedKeptChart_iso S _) (CodeRanges.letter_iso _))) s1 hout
  have hq : (q : D.presentation.field.K) ≠ 0 := by
    intro h0
    have h1 := congrArg D.presentation.field.complexEmbedding h0
    rw [map_natCast, map_zero] at h1
    exact (Nat.cast_ne_zero.mpr Y.positive.ne') h1
  have s3 := currentCodeMapBank_read_smul (inv_ne_zero hq) s2
  refine Set.mem_of_eq_of_mem ((Codes.conjAct_adjCoaction (rightHeadSrc (D := D) (period := period))
    (fun v => wvReadAct κ g (wordCastAt Y hw v))).trans ?_) s3
  rw [rightHeadSrc, srcMat_eq_smul, map_inv₀, map_natCast]
  have hs : hadamardClassScale (Fin q) * hadamardClassScale (Fin q) = (q : ℂ)⁻¹ := by
    rw [hadamardClassScale_mul_self, Fintype.card_fin]
  simp only [Matrix.conjTranspose_smul, Matrix.kronecker_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    hadamardClassScale_adjoint, Matrix.mul_assoc]
  rw [hs]
  rfl

/-! ### The adjoint coaction of the head actions -/

/-- **The adjoint coaction of the head actions is actual** (Lemma 15.17): on the head
letter `l(L, −1)` of the left shore and `l(R, 1)` of the right shore, for an actual right action on `Wᵛ` and a scale
in the field; the input `hA` of `centreHost_actualAdj`. -/
theorem headReadAct_hA {Dt : RNatSort → OpenedCode S} {X₁ : Detectors.Alpha.AWords (LObjY)}
    (hw : (Dt RNatSort.centre).word = keptWord Y X₁) (κ : ℂ) (t : D.presentation.field.K) (ht : t ≠ 0)
    (hκ : D.presentation.field.complexEmbedding t = κ) {g : X₁ ⊗ cellWv Y ⟶ cellWv Y}
    (hg : g.hom ∈ (EActY).actual) (j : Fin 2) :
    (fun (wy : openedIdx S (Dt RNatSort.centre).word × Fin q) y => (headReadAct hw κ g j wy.1)ᴴ wy.2 y) ∈
      (Lp).currentCodeMapBank
      (shores (chargedLetterWord D period
        (Charged.dletter period (decide (j = 1)) (ExpansionTable.pairDeg period (decide (j = 1))))))
      (Fin.append (shores (openedKeptWord D period (Dt RNatSort.centre).word)) (shores (chargedLetterWord D period
        (Charged.dletter period (decide (j = 1)) (ExpansionTable.pairDeg period (decide (j = 1)))))))
      (currents (chargedLetterWord D period
        (Charged.dletter period (decide (j = 1)) (ExpansionTable.pairDeg period (decide (j = 1))))))
      (Fin.append (currents (openedKeptWord D period (Dt RNatSort.centre).word)) (currents (chargedLetterWord D period
        (Charged.dletter period (decide (j = 1)) (ExpansionTable.pairDeg period (decide (j = 1)))))))
      (wordPinChart (chargedLetterWord D period
        (Charged.dletter period (decide (j = 1)) (ExpansionTable.pairDeg period (decide (j = 1))))))
      (orderedProductChart (openedKeptChart S (Dt RNatSort.centre).word) (wordPinChart (chargedLetterWord D period
        (Charged.dletter period (decide (j = 1)) (ExpansionTable.pairDeg period (decide (j = 1))))))) := by
  fin_cases j
  · exact wvReadAct_adjCoaction_cast κ t ht hκ hg hw
  · exact wvReadAct_adjCoaction_conj κ t ht hκ hg hw

/-- **The adjoint coaction of the action of the centre on the head letters is actual**
(Lemma 15.17): for `centreHeadAct` with an actual centre projection and a scale in the field; the input `hA`
of `centreHost_actualAdj`. -/
theorem centreHeadAct_hA {Dt : RNatSort → OpenedCode S} (hw : (Dt RNatSort.centre).word = keptWord Y (HostY).obj)
    (κ : ℂ) (t : D.presentation.field.K) (ht : t ≠ 0) (hκ : D.presentation.field.complexEmbedding t = κ)
    {e : (HostY).obj ⟶ (HostY).obj} (he : e.hom ∈ (EActY).actual) (j : Fin 2) :
    (fun (wy : openedIdx S (Dt RNatSort.centre).word × Fin q) y => (centreHeadAct hw κ e j wy.1)ᴴ wy.2 y) ∈
      (Lp).currentCodeMapBank
      (shores (chargedLetterWord D period
        (Charged.dletter period (decide (j = 1)) (ExpansionTable.pairDeg period (decide (j = 1))))))
      (Fin.append (shores (openedKeptWord D period (Dt RNatSort.centre).word)) (shores (chargedLetterWord D period
        (Charged.dletter period (decide (j = 1)) (ExpansionTable.pairDeg period (decide (j = 1)))))))
      (currents (chargedLetterWord D period
        (Charged.dletter period (decide (j = 1)) (ExpansionTable.pairDeg period (decide (j = 1))))))
      (Fin.append (currents (openedKeptWord D period (Dt RNatSort.centre).word)) (currents (chargedLetterWord D period
        (Charged.dletter period (decide (j = 1)) (ExpansionTable.pairDeg period (decide (j = 1)))))))
      (wordPinChart (chargedLetterWord D period
        (Charged.dletter period (decide (j = 1)) (ExpansionTable.pairDeg period (decide (j = 1))))))
      (orderedProductChart (openedKeptChart S (Dt RNatSort.centre).word) (wordPinChart (chargedLetterWord D period
        (Charged.dletter period (decide (j = 1)) (ExpansionTable.pairDeg period (decide (j = 1))))))) :=
  headReadAct_hA hw κ t ht hκ (centreTurn_actual Y he) j

end RNatCell

end SymPlGH.Evaluation.Odd.Record
