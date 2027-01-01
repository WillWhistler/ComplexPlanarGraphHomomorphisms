module

public import SymPlGH.Evaluation.Odd.Structure.ShoreSideOpp
public import SymPlGH.Evaluation.Odd.Structure.ShoreRightSide
public import SymPlGH.Evaluation.Odd.Structure.OuterCellTrace
public import SymPlGH.Evaluation.Odd.Structure.HostCornerChart

@[expose] public section

attribute [local simp] Function.swap

/-!
# The readers of the left positions at the mirror shore (Lemma 15.16)

In the second construction the other orientation involves `conj Q'_(I_* I)`; these too are class
indicators: the identity cap gives `Σ_I |Q'_(I_* I)(x', x)|² = [x = x']`, so each projection is diagonal, with
support a union of entire classes; for either construction `S_0` preserves each class and flips the unit, so it flips
each class indicator (Theorem 15.11, Lemma 15.16).

On the mirror shore the wire is `V_(R,-1)`, passed by `O_L` at grade `N − 1`: its reader at the copied point and the
class `J` is the transpose of the transported block of the left charged passage OUT of its point, the other
orientation. By the identity cap that block `Q'_J` is diagonal (`ComplexEntrance.pointBlock_offDiag`), and in the
gauged S-form its diagonal depends on the outer class alone (`SForm.Q_apply_diag`, with the unimodular column
factors). So its curry at the cup is in the range of the conjugate T-form chart, and the S-host passage `S'` passes the
conjugated diagonal `k_J`, a class function. The text further shows that `Q'_J` is the indicator of one class; the
packages use only that the diagonal is constant on the classes.

* `conj_diag_apply`: `(U X U^*)_(i j) = Σ_y U_(i y) X_(y y) conj U_(j y)` for a diagonal `X`;
* `SForm.Q_apply_diag`: the diagonal of a magic block, `Q_(IJ)((A, s), (A, s)) = b⁻¹ Σ_λ |w^λ_(IJ)(A)|²`;
* `MaskedDoubleHadamardForm.chargedPassage_diag_class`: the diagonal of a block of the charged passage is constant
  on the outer classes;
* `transitS_offClass`: the transit vanishes across the outer classes;
* at the matrices `M`: `R1_falseBlock`, `mirrorCol`, `R1_refReader_cup`, `mirrorCol_passes`, the readers
  `rightOpp : M.rightSide.Opp`, and **the field `opp_fixed` of the mirror packages**, `shore_oppFixedR`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure.SForm

open Matrix
open scoped BigOperators ComplexConjugate

variable {Λ ρ 𝒥 σ : Type} [Fintype Λ] [Fintype ρ] [Fintype 𝒥] [Fintype σ]
  [DecidableEq Λ] [DecidableEq ρ] [DecidableEq 𝒥] [DecidableEq σ]
  {H : Matrix (Λ × ρ) (𝒥 × σ) ℂ} (F : SForm H)

/-- **The diagonal of a magic block depends on the outer class alone** when the column factors are unimodular:
`Q_(IJ)((A, s), (A, s)) = b⁻¹ Σ_λ |w^λ_(IJ)(A)|²`. -/
theorem Q_apply_diag (unitA : ∀ J l s, F.A J l s * conj (F.A J l s) = 1) (I J : 𝒥) (a : 𝒥 × σ) :
    F.Q I J a a = (Fintype.card Λ : ℂ)⁻¹ * ∑ l, F.w l I J a.1 * conj (F.w l I J a.1) := by
  obtain ⟨A, s⟩ := a
  dsimp only
  have hG : ∀ (l : Λ) (B : 𝒥), F.G (l, B) (A, s) = if B = A then F.A A l s else 0 := by
    intro l B
    show (if B = A then F.A B l s else 0) = _
    split_ifs with h
    · rw [h]
    · rfl
  have hD : ∀ (l l' : Λ) (B B' : 𝒥),
      F.D I J (l', B') (l, B) = if l' = l then F.w l' I J B' * conj (F.w l' I J B) else 0 :=
    fun _ _ _ _ => rfl
  have hrow : ∀ l : Λ, ((F.G)ᴴ * F.D I J) (A, s) (l, A) =
      star (F.A A l s) * (F.w l I J A * conj (F.w l I J A)) := by
    intro l
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single l, Finset.sum_eq_single A]
    · rw [conjTranspose_apply, hG, ite_eq_left rfl, hD, ite_eq_left rfl]
    · intro B _ hB
      rw [conjTranspose_apply, hG, ite_eq_right hB, star_zero, zero_mul]
    · simp
    · intro l' _ hl'
      refine Finset.sum_eq_zero fun B _ => ?_
      rw [hD, ite_eq_right hl', mul_zero]
    · simp
  rw [Q, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fintype.sum_prod_type]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_eq_single A, hrow, hG, ite_eq_left rfl]
  · have hu := unitA A l s
    rw [Complex.star_def]
    linear_combination (F.w l I J A * conj (F.w l I J A)) * hu
  · intro B _ hB
    rw [hG, ite_eq_right hB, mul_zero]
  · simp

end SymPlGH.Evaluation.Odd.Structure.SForm

namespace SymPlGH.TwoSorted.MaskedDoubleHadamardForm

open Matrix SymPlGH.Evaluation.Odd.Structure SymPlGH.CopyPartition
open scoped ComplexConjugate

variable {I : Type} [Fintype I] [DecidableEq I] {H : Matrix I I ℂ} {S : Finset I}
  {C : MaskedHadamardClassNumbering H S}

/-- **The diagonal of a block of the charged passage is constant on the outer classes** (C29 with the unimodular
column factors `A_J`). -/
theorem chargedPassage_diag_class (F : MaskedDoubleHadamardForm C) (hadamard : H.IsHadamard)
    (J I₀ : Fin (Fintype.card I / S.card)) {y y' : I} (h : (C.column y).1 = (C.column y').1) :
    passageBlock C.chargedPassage J I₀ y y = passageBlock C.chargedPassage J I₀ y' y' := by
  have unitA : ∀ K l s, (F.gaugedSForm hadamard).A K l s * conj ((F.gaugedSForm hadamard).A K l s) = 1 :=
    fun K l s => Unitary.mul_star_self_of_mem ((F.columnHadamard K).apply_mem l s)
  rw [F.passageBlock_chargedPassage_eq_Q hadamard I₀ J, Matrix.submatrix_apply, Matrix.submatrix_apply,
    SForm.Q_apply_diag _ unitA, SForm.Q_apply_diag _ unitA, h]

end SymPlGH.TwoSorted.MaskedDoubleHadamardForm

namespace SymPlGH.Evaluation.Odd

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.TwoSorted
open scoped Kronecker

/-- `(U X U^*)_(i j) = Σ_y U_(i y) X_(y y) conj U_(j y)` for a diagonal `X`. -/
theorem conj_diag_apply {n : Type} [Fintype n] (U X : Matrix n n ℂ) (hX : ∀ y x, y ≠ x → X y x = 0)
    (i j : n) : (U * X * Uᴴ) i j = ∑ y, U i y * X y y * star (U j y) := by
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Matrix.mul_apply, Finset.sum_eq_single y, Matrix.conjTranspose_apply]
  · intro x _ hx
    rw [hX x y hx, mul_zero]
  · simp

section Transit

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S : Finset (Fin q)}
  (C : MaskedHadamardClassNumbering H S) (F : MaskedDoubleHadamardForm C) (hadamard : H.IsHadamard)
  [Nonempty S]

/-- **The transit is block diagonal over the outer column classes.** -/
theorem transitS_offClass (y' : Fin q) (κ t : S) (y : Fin q) (h : (C.column y').1 ≠ (C.column y).1) :
    transitS C F hadamard (y', κ) (t, y) = 0 := by
  have h0 := fourCycleS_offClass C F hadamard y' κ t y h
  simp only [fourCycleS, Matrix.map_apply] at h0
  exact star_eq_zero.mp h0

end Transit

namespace OddSupportPair.ShoreMatrices

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite charts)

/-- **The blocks of `O_L` on `V_(R,-1)`** (grade `N − 1`, the mate of grade one): the transposes of the opposite
blocks of the transported left charged passage, `B'_(a b) = (U' Q_(b a) U'^*)ᵀ`; at the copied point `a = J₀` the
reader is the transpose of the block out of the point. -/
theorem R1_falseBlock (a b : Fin (Fintype.card (Fin q) / pair.leftSupport.card)) :
    passageBlock (M.R1.pass false) a b =
      (MaskedDoubleHadamardForm.normalizedSource (core D.presentation)ᵀ *
        passageBlock charts.left.chargedPassage b a *
        (MaskedDoubleHadamardForm.normalizedSource (core D.presentation)ᵀ)ᴴ)ᵀ := by
  have pos := C.entryPositive
  obtain ⟨-, -, -, lawsQR⟩ := pair.outerChargedPassage_dualLaws C finite charts
  have h := passageBlock_mate_of_add pos lawsQR (x := 1) (y := (period - 1) * 1)
    (by rw [Nat.mul_one, Nat.add_sub_cancel' pos, Nat.mod_self]) a b
  rw [lawsQR.power_one, transportCodePassage_block] at h
  rw [M.R1_false]
  exact h

/-- **The column of the readers of the mirror shore**: the conjugated diagonal of the block `Q'_J` of the left
charged passage out of its point. -/
abbrev mirrorCol (J : Fin (Fintype.card (Fin q) / pair.leftSupport.card)) : Matrix (Fin q) Unit ℂ :=
  Matrix.of fun y _ => star (passageBlock charts.left.chargedPassage J charts.left.referenceClass y y)

/-- **The curry of the mirror reader at the cup lies in the range of the conjugate T-form chart** (Lemma 15.16,
the identity cap of Theorem 15.11): `(B'_(J₀ J)^* ⊗ 1) η = G' (c (η ⊗ k_J))` with `c = q^(-1/2) h_L^(1/2)`. -/
theorem R1_refReader_cup (J : Fin (Fintype.card (Fin q) / pair.leftSupport.card)) :
    ((passageBlock (M.R1.pass false) charts.left.referenceClass J)ᴴ ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) *
        (coordinateCopy (C := Fin q) * (Carrier.onesRow (Fin q))ᴴ) =
      outerChartL (core D.presentation)ᴴ (fineIncidence charts.left) *
        ((hadamardClassScale (Fin q) *
          (hadamardClassScale (Fin (Fintype.card (Fin q) / pair.leftSupport.card)))⁻¹) •
          Matrix.of fun (ly : pair.leftSupport × Fin q) (_ : Unit) =>
            onesCol pair.leftSupport ly.1 () * mirrorCol (charts := charts) J ly.2 ()) := by
  have : Nonempty (Fin (Fintype.card (Fin q) / pair.leftSupport.card)) := ⟨charts.left.referenceClass⟩
  have hs := hadamardClassScale_ne_zero' (Fin (Fintype.card (Fin q) / pair.leftSupport.card))
  obtain ⟨-, entL⟩ := pair.complexEntrance_of_cyclic C finite charts
  rw [Matrix.mul_smul, outerChartL_mul_hostCol]
  ext ⟨i, j⟩ ⟨⟩
  rw [kron_one_mul_cup_apply, conjTranspose_apply, M.R1_falseBlock charts.left.referenceClass J, Matrix.transpose_apply,
    conj_diag_apply _ _ (fun y x h => entL.pointBlock_offDiag J h)]
  simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, MaskedDoubleHadamardForm.normalizedSource,
    Matrix.transpose_apply, Matrix.conjTranspose_apply, star_sum, star_mul', star_star,
    hadamardClassScale_adjoint, Finset.mul_sum, mirrorCol]
  refine Finset.sum_congr rfl fun y _ => ?_
  field_simp

/-- **The S-host passage of the mirror shore passes every reader column** (Lemma 15.16): `S'`
vanishes across the outer classes, passes the unit, and
`k_J` is constant on the classes. -/
theorem mirrorCol_passes (J : Fin (Fintype.card (Fin q) / pair.leftSupport.card)) :
    transitS charts.left charts.leftForm M.hadamard.transpose *
        (((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ mirrorCol (charts := charts) J) *
          (Carrier.rightUnitorMat pair.leftSupport)ᴴ) =
      (mirrorCol (charts := charts) J ⊗ₖ (1 : Matrix pair.leftSupport pair.leftSupport ℂ)) *
        (Carrier.leftUnitorMat pair.leftSupport)ᴴ :=
  classFunction_passes (fun y => (charts.left.column y).1) _
    (transitS_offClass charts.left charts.leftForm M.hadamard.transpose)
    M.rightSide.laws.s_unitThrough _ fun y y' h => by
      show star (passageBlock charts.left.chargedPassage J charts.left.referenceClass y y) =
        star (passageBlock charts.left.chargedPassage J charts.left.referenceClass y' y')
      rw [charts.leftForm.chargedPassage_diag_class M.hadamard.transpose J charts.left.referenceClass h]

/-- **The readers of the left positions at the mirror shore** (Lemma 15.16, the second construction): the
conjugated diagonals `k_J` of the blocks of the left charged passage out of its point, read at the cup through the
conjugate T-form chart and passed by the S-host passage `S'`. -/
def rightOpp : M.rightSide.Opp where
  k J := mirrorCol (charts := charts) J
  c := hadamardClassScale (Fin q) *
    (hadamardClassScale (Fin (Fintype.card (Fin q) / pair.leftSupport.card)))⁻¹
  reader_cup J := M.R1_refReader_cup J
  sm_passes J := M.mirrorCol_passes J

variable (O : OuterOpening (outerCodeFamily _ _ M.hL M.hR)) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg) (i : Fin (O.n + 2))
  (pDR : CPass O.res V M.DR) (pAL : CPass O.res V M.AL) (pR1 : CPass O.res V M.R1)
  (pRv : CPass O.res V M.Rv)

/-- **The S-host of the mirror shore fixes the curries of the left positions** (Lemma 15.16 at the mirror
shore): the field `opp_fixed` of the mirror packages. -/
theorem shore_oppFixedR (hi : O.sort i = false) : M.rightSide.OppFixed O hV hp i pDR pAL pR1 pRv hi :=
  M.rightSide.shore_oppFixed O hV hp i pDR pAL pR1 pRv M.rightOpp hi

end OddSupportPair.ShoreMatrices

end SymPlGH.Evaluation.Odd
