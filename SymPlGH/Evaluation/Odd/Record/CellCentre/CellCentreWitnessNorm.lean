module

public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreSpanColumns
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortsLeft
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCentre.Notation

/-!
# Normalized span witnesses and the opened vectors of the position columns at the cell (Lemma 15.17)

Lemma 15.17 (the position columns sum to the unit of `J`), Lemmas 15.17 and 15.16 (the chart carries
the unit of the host to the unit).

* `sum_unitCol_legRChart`: the unit column of the host, over `c_S`, has chart `1` at the copied point pair;
* `sum_cellWvPinBlock_row`: the pin blocks of `Wᵛ` into the copied point pair sum to `1`;
* `normWitness`, `normWitness_chart`, `sum_normWitness`: span witnesses for every pin, one of them replaced so that
  the family sums to the unit column over `c_S` and still has charts `P_(t₀ s)`;
* `cellCentre_weights_copied`: the indicator of the copied point pair satisfies the weight premise;
* `cellCodes_sortsLeft_emb_range`: the range of the opened code of a sort of the cell is the reading of the
  projection of its code (`embR_range`);
* `mulVec_emb_adjoint_of_range`: a vector fixed by the range of an isometry is the isometry of its adjoint image (the
  premise `hV` with `u′ = embᴴ V`).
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

/-- **A vector fixed by the range of an isometry is the isometry of its adjoint image**: `emb (embᴴ V) = V`. -/
theorem mulVec_emb_adjoint_of_range {X H : Type} [Fintype X] [Fintype H] (emb : Matrix X H ℂ) (V : X → ℂ)
    (h : (emb * embᴴ) *ᵥ V = V) (x : X) : ∑ l, emb x l * (embᴴ *ᵥ V) l = V x := by
  have e := congrFun h x
  rw [← Matrix.mulVec_mulVec] at e
  exact e

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.LObjY Notation.AlphY Notation.ExtCY_2 Notation.CBaseY Notation.EActY Notation.CRY
  Notation.CRc Notation.EDagY Notation.AWY Notation.PosEY Notation.WLY Notation.eBY Notation.cSY Notation.padInclY
  Notation.ExtLetters Notation.UReal Notation.inclTF Notation.probeLetters Notation.XW

set_option maxHeartbeats 1600000 in
/-- **The unit column of the host over `c_S` has chart `1`** at the copied point pair (Lemma 15.16). -/
theorem sum_unitCol_legRChart (hχ : Y.jHostChartW.hom ∈ (EActY).actual) :
    ∑ b, ((cSY)⁻¹ * pairStateBlock Y (hostWireUnit Y) b) • cellLegRChart Y Y.jHostChartW b = 1 := by
  have hc := hostChartScale_ne_zero Y
  ext i j
  have e := jHostChartW_unit_read Y hχ ((cellWireLetterEquiv Y true).symm j) ((cellWireLetterEquiv Y true).symm i)
  have e4 : ∀ b, ((((cSY)⁻¹ * pairStateBlock Y (hostWireUnit Y) b) • cellLegRChart Y Y.jHostChartW b) i j) =
      (cSY)⁻¹ * (pairStateBlock Y (hostWireUnit Y) b * pairReadAll Y Y.jHostChartW
        (cellPairPt S, (cellPtRead Y).pt (cellW Y) (cellWv Y) ((cellWireLetterEquiv Y true).symm j)
          ((cellWireLetterEquiv Y true).symm i)) (cellPairPt S, b)) := fun b => by
    rw [Matrix.smul_apply, smul_eq_mul]
    exact mul_assoc _ _ _
  rw [Matrix.sum_apply, Finset.sum_congr rfl fun b _ => e4 b, ← Finset.mul_sum, e, Matrix.one_apply]
  by_cases h : i = j
  · subst h
    simp only [Equiv.refl_apply, ite_true]
    exact inv_mul_cancel₀ hc
  · have h' : ¬ (Equiv.refl (Fin q × Unit)) ((cellWireLetterEquiv Y true).symm i) =
        (cellWireLetterEquiv Y true).symm j := fun e => h ((cellWireLetterEquiv Y true).symm.injective e)
    simp only [h', h, ite_false, mul_zero]

/-- **The pin blocks of `Wᵛ` into the copied point pair sum to `1`** (the rows of the magic passage). -/
theorem sum_cellWvPinBlock_row : ∑ s, cellWvPinBlock Y (cellPairPt S) s = 1 := by
  have hm := cellPtRead_pass_Wv_magic Y
  ext i j
  have e := congrFun (congrFun (hm.rowSum (cellPairPt S)) ((cellWireLetterEquiv Y true).symm i))
    ((cellWireLetterEquiv Y true).symm j)
  rw [Matrix.sum_apply] at e ⊢
  simp only [Matrix.submatrix_apply]
  refine e.trans ?_
  by_cases h : i = j
  · subst h
    exact (Matrix.one_apply_eq _).trans (Matrix.one_apply_eq _).symm
  · exact (Matrix.one_apply_ne ((cellWireLetterEquiv Y true).symm.injective.ne h)).trans
      (Matrix.one_apply_ne h).symm

/-- **The normalized span witnesses**: the witness at `s₀` replaced by the unit column over `c_S` minus the others. -/
def normWitness (w : oneSlotPt S → Fine.wordTy (YB) ((CBaseY) (XW)) → ℂ) (s₀ : oneSlotPt S) :
    oneSlotPt S → Fine.wordTy (YB) ((CBaseY) (XW)) → ℂ :=
  fun s => if s = s₀ then (fun b => (cSY)⁻¹ * pairStateBlock Y (hostWireUnit Y) b) - ∑ t ∈ Finset.univ.erase s₀, w t
    else w s

/-- The normalized span witnesses sum to the unit column over `c_S`. -/
theorem sum_normWitness (w : oneSlotPt S → Fine.wordTy (YB) ((CBaseY) (XW)) → ℂ) (s₀ : oneSlotPt S) :
    ∑ s, normWitness Y w s₀ s = fun b => (cSY)⁻¹ * pairStateBlock Y (hostWireUnit Y) b := by
  funext b
  rw [Finset.sum_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ s₀)]
  have e0 : normWitness Y w s₀ s₀ b = (cSY)⁻¹ * pairStateBlock Y (hostWireUnit Y) b -
      ∑ t ∈ Finset.univ.erase s₀, w t b := by
    unfold normWitness
    rw [ite_eq_left_of_eq_true _ _ (eq_self _), Pi.sub_apply, Finset.sum_apply]
  have e1 : ∑ t ∈ Finset.univ.erase s₀, normWitness Y w s₀ t b = ∑ t ∈ Finset.univ.erase s₀, w t b :=
    Finset.sum_congr rfl fun t ht => by
      unfold normWitness
      rw [ite_eq_right_of_eq_false _ _ (eq_false (Finset.ne_of_mem_erase ht))]
  rw [e0, e1, sub_add_cancel]

set_option maxHeartbeats 800000 in
/-- **The normalized span witnesses are span witnesses** (Lemma 15.17). -/
theorem normWitness_chart (hχ : Y.jHostChartW.hom ∈ (EActY).actual)
    (w : oneSlotPt S → Fine.wordTy (YB) ((CBaseY) (XW)) → ℂ)
    (hw : ∀ s, ∑ b, w s b • cellLegRChart Y Y.jHostChartW b = cellWvPinBlock Y (cellPairPt S) s) (s₀ s : oneSlotPt S) :
    ∑ b, normWitness Y w s₀ s b • cellLegRChart Y Y.jHostChartW b = cellWvPinBlock Y (cellPairPt S) s := by
  by_cases h : s = s₀
  · subst h
    have e : ∀ b, normWitness Y w s s b = (cSY)⁻¹ * pairStateBlock Y (hostWireUnit Y) b -
        ∑ t ∈ Finset.univ.erase s, w t b := fun b => by
      unfold normWitness
      rw [ite_eq_left_of_eq_true _ _ (eq_self _), Pi.sub_apply, Finset.sum_apply]
    simp only [e, sub_smul, Finset.sum_sub_distrib, Finset.sum_smul]
    rw [sum_unitCol_legRChart Y hχ, Finset.sum_comm, Finset.sum_congr rfl fun t _ => hw t,
      ← sum_cellWvPinBlock_row Y, ← Finset.add_sum_erase _ _ (Finset.mem_univ s), add_sub_cancel_right]
  · have e : ∀ b, normWitness Y w s₀ s b = w s b := fun b => by
      unfold normWitness
      rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
    simp only [e]
    exact hw s

/-- **The indicator of the copied point pair satisfies the weight premise**: `P_(t₀ s) P_(t₀ s)ᴴ = P_(t₀ s)`. -/
theorem cellCentre_weights_copied (s : oneSlotPt S) :
    ∑ x, (if x = cellPairPt S then (1 : ℂ) else 0) •
      (cellWvPinBlock Y (cellPairPt S) s * (cellWvPinBlock Y x s)ᴴ) = cellWvPinBlock Y (cellPairPt S) s := by
  rw [Finset.sum_eq_single (cellPairPt S) (fun x _ hx => by simp only [hx, ite_false, zero_smul])
    (fun h => absurd (Finset.mem_univ _) h)]
  simp only [ite_true, one_smul, cellWvPinBlock_conjTranspose Y, cellWvPinBlock_row Y _ s s]

/-- **The range of the opened code of a sort of the cell is the reading of the projection of its code** (Lemma 15.17):
`emb embᴴ = r̂ e` for the codes given at their left letters. -/
theorem cellCodes_sortsLeft_emb_range (hper : 2 < period) (sc : RNatSort → CellSortCode Y) (t : RNatSort) :
    (cellCodes Y (Y.sortsLeft hper sc) t).emb * (cellCodes Y (Y.sortsLeft hper sc) t).embᴴ = rhat Y (sc t).e :=
  (sc t).K.embR_range

end RNatCell

end SymPlGH.Evaluation.Odd.Record
