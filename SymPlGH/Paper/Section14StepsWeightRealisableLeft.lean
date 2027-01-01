module

public import SymPlGH.Paper.Section14StepsWeightRealisable
public import SymPlGH.Paper.Section14StepsWeightCycleLeft

@[expose] public section

attribute [local simp] Function.swap

/-!
# The isometry of a left weight is realisable on the displacement wire (Lemma 14.18, the mirror)

Let `f` be a weight of the left side, a product of left fields of the datum (`marks`), with the conjugate weight
`conj f` (`conjMarks`), at the degree `a - b`. For a displacement wire `𝕄̂_f` of the right side framed on the
matrices of the right colour wire and a map `J` with `J e_x = c conj V_x` in the basis of `𝕄̂_f`, where `V_x` is
formed with `Cᵀ`:

* `returnBankR`: the matrix of a neutral return of the right side is a realisable map of the right colour wire.
* `weightCycleL`: the four-cycle with the weight `f` at one inner vertex and `conj f` at the other; its matrix is
  `S(y, x) conj S(y, x)`, `S(y, x) = ∑_i f_i C^a(i, y) conj C^b(i, x)` (`weightCycleL_table`).
* `realisable_isoJ_weightL` (**Lemma 14.18**, the mirror): the vector `J f` is realisable on the displacement
  wire; `realisable_isoJ_weightL_charged`: a nonzero multiple of it on the charged frame.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option quotPrecheck false

namespace SymPlGH.Paper.StepsWeightRealisableLeft

open Matrix SymPlGH.Paper.StepsDisplacement SymPlGH.Paper.StepsFiveWire SymPlGH.Paper.StepsDisplacementFrame
  SymPlGH.Paper.StepsWeight SymPlGH.Paper.StepsRuns SymPlGH.Paper.StepsSquareRange SymPlGH.TwoSorted
  MarkedRectangularOperator SymPlGH.Paper.StepsWeightRealisable SymPlGH.Paper.StepsWeightCycleLeft
open scoped Kronecker ComplexConjugate

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} (D : FramedProductData P R)

local notation "emb" => D.presentation.field.complexEmbedding
local notation "Hr" => physicalPinChart (singleHostNumbering (FieldReaderCycle.rightCarryColour q q))

theorem pins_casesR (pins : Fin 1 → Fin q ⊕ Fin q) :
    ∃ s : Fin q ⊕ Fin q, pins = NativeNeutralReturn.markedReturnShoreOrder (l := q) (r := q) false s :=
  (NativeNeutralReturn.markedReturnShoreOrder (l := q) (r := q) false).surjective pins |>.imp fun _ h => h.symm

/-- **The matrix of a neutral return of the right side is realisable** on the right colour wire. -/
theorem returnBankR (g : NativeNeutralReturn D.presentation D.residuePalette false) :
    (Matrix.of fun (y x : Fin q) => emb (g.table x y)) ∈
      D.neutralCodeMapBank (fun _ : Fin 1 => true) (fun _ : Fin 1 => true) Hr Hr := by
  refine ⟨g.asMarkedReturn.asRectangular, 1, one_ne_zero, ?_⟩
  rw [one_smul]
  have blocks := g.asMarkedReturn_blocks
  ext py px
  obtain ⟨sy, rfl⟩ := pins_casesR py
  obtain ⟨sx, rfl⟩ := pins_casesR px
  have hb := congrFun (congrFun blocks sy) sx
  simp only [Matrix.submatrix_apply] at hb
  rw [hb]
  rcases sy with y | y <;> rcases sx with x | x <;>
    simp [Matrix.mul_apply, physicalPinChart, singleHostNumbering, NativeNeutralReturn.markedReturnShoreOrder,
      FieldReaderCycle.rightCarryColour, funext_iff, Equiv.funUnique]

section Cycle

variable {period : ℕ} (periodPositive : 0 < period)

theorem neutral_sumR (div : D.residuePalette.rightOrder ∣ period) (u : ℤ) :
    D.residuePalette.rightOrder ∣ (finMod periodPositive (-u)).val + (finMod periodPositive u).val := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  rw [finMod_cast div, finMod_cast div]
  push_cast
  ring

theorem grade_sumL (div : D.residuePalette.leftOrder ∣ period) (marks : List (Fin D.presentation.leftFields.length))
    (u v : ℤ) (grade : (((marks.map D.residuePalette.left_grade).sum : ℕ) : ZMod D.residuePalette.leftOrder) =
      ((v - u : ℤ) : ZMod D.residuePalette.leftOrder)) :
    (marks.map D.residuePalette.left_grade).sum ≡ (finMod periodPositive (-u)).val + (finMod periodPositive v).val
      [MOD D.residuePalette.leftOrder] := by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [grade]
  push_cast
  rw [finMod_cast div, finMod_cast div]
  push_cast
  ring

/-- **The four-cycle of a left weight**: the right terminals `x, y`; the weight `f` (`marks`) at the inner vertex
joined to `x` by `-b` and to `y` by `a` edges, and `conj f` (`conjMarks`) at the inner vertex joined to `x` by `b`
and to `y` by `-a` edges. -/
def weightCycleL (leftDivides : D.residuePalette.leftOrder ∣ period)
    (rightDivides : D.residuePalette.rightOrder ∣ period) (a b : ℤ)
    (marks conjMarks : List (Fin D.presentation.leftFields.length))
    (grade : (((marks.map D.residuePalette.left_grade).sum : ℕ) : ZMod D.residuePalette.leftOrder) =
      ((a - b : ℤ) : ZMod D.residuePalette.leftOrder))
    (grade' : (((conjMarks.map D.residuePalette.left_grade).sum : ℕ) : ZMod D.residuePalette.leftOrder) =
      ((b - a : ℤ) : ZMod D.residuePalette.leftOrder)) :
    NativeNeutralReturn D.presentation D.residuePalette false :=
  leftMarkedFourCycle D.residuePalette (finMod periodPositive (-b)).val (finMod periodPositive a).val
    (finMod periodPositive b).val (finMod periodPositive (-a)).val marks conjMarks
    (grade_sumL D periodPositive leftDivides marks b a grade)
    (by
      have h := grade_sumL D periodPositive leftDivides conjMarks (-b) (-a) (by rw [grade']; push_cast; ring_nf)
      rwa [neg_neg] at h)
    (neutral_sumR D periodPositive rightDivides b)
    (by
      have h := neutral_sumR D periodPositive rightDivides a
      rwa [Nat.add_comm] at h)

/-- **The matrix of the four-cycle of a left weight**: `S(y, x) conj S(y, x)`,
`S(y, x) = ∑_i f_i Cᵀ^a(y, i) conj Cᵀ^b(x, i)`. -/
theorem weightCycleL_table (leftDivides : D.residuePalette.leftOrder ∣ period)
    (rightDivides : D.residuePalette.rightOrder ∣ period) (torsion : ∀ i j, D.presentation.block i j ^ period = 1)
    (had : (blockMatrix D).IsHadamard) (a b : ℤ) {f : Fin q → ℂ}
    (marks conjMarks : List (Fin D.presentation.leftFields.length))
    (hf : ∀ x, emb (gradedProductTable D.presentation.leftFields marks x) = f x)
    (hf' : ∀ x, emb (gradedProductTable D.presentation.leftFields conjMarks x) = star (f x))
    (grade : (((marks.map D.residuePalette.left_grade).sum : ℕ) : ZMod D.residuePalette.leftOrder) =
      ((a - b : ℤ) : ZMod D.residuePalette.leftOrder))
    (grade' : (((conjMarks.map D.residuePalette.left_grade).sum : ℕ) : ZMod D.residuePalette.leftOrder) =
      ((b - a : ℤ) : ZMod D.residuePalette.leftOrder)) (x y : Fin q) :
    emb ((weightCycleL D periodPositive leftDivides rightDivides a b marks conjMarks grade grade').table x y) =
      (∑ i, f i * pw (blockMatrix D)ᵀ a y i * star (pw (blockMatrix D)ᵀ b x i)) *
        star (∑ i, f i * pw (blockMatrix D)ᵀ a y i * star (pw (blockMatrix D)ᵀ b x i)) := by
  rw [weightCycleL, leftMarkedFourCycle_table]
  simp only [map_mul, map_sum, emb_pow_finMod D periodPositive torsion, hf, hf', pw_neg D had, star_sum,
    star_mul', star_star, pw_transpose, Matrix.transpose_apply]
  congr 1
  · exact Finset.sum_congr rfl fun j _ => by ring
  · exact Finset.sum_congr rfl fun j _ => by ring

end Cycle

local notation "nn" => (Fintype.card (Fin q) : ℂ)

/-- **Lemma 14.18, the realisability of `J f`, for a left weight**: for a map `J` from the left colours to a
displacement wire `𝕄̂_f` of the right side with `J e_x = c conj V_x` (`c ≠ 0`, `V_x` formed with `Cᵀ`) in the
basis of `𝕄̂_f`, the vector `J f` is realisable on the framed wire `𝕄̂_f`. -/
theorem realisable_isoJ_weightL [Nonempty (Fin q)]
    (lcR : CheckerboardEncoderControl D.residuePalette true (FieldReaderCycle.rightCarryColour q q) emb)
    {r d : ℕ} [NeZero r] {S : SideAlgebra (Fin q) r d} (N : DisplacementWire S)
    (proj : RealisableOnMatrices (controlWire D lcR) (dispProj N))
    {period : ℕ} (periodPositive : 0 < period) (leftDivides : D.residuePalette.leftOrder ∣ period)
    (rightDivides : D.residuePalette.rightOrder ∣ period) (torsion : ∀ i j, D.presentation.block i j ^ period = 1)
    (had : (blockMatrix D).IsHadamard) (a b : ℤ) {f : Fin q → ℂ}
    (marks conjMarks : List (Fin D.presentation.leftFields.length))
    (hf : ∀ x, emb (gradedProductTable D.presentation.leftFields marks x) = f x)
    (hf' : ∀ x, emb (gradedProductTable D.presentation.leftFields conjMarks x) = star (f x))
    (grade : (((marks.map D.residuePalette.left_grade).sum : ℕ) : ZMod D.residuePalette.leftOrder) =
      ((a - b : ℤ) : ZMod D.residuePalette.leftOrder))
    (grade' : (((conjMarks.map D.residuePalette.left_grade).sum : ℕ) : ZMod D.residuePalette.leftOrder) =
      ((b - a : ℤ) : ZMod D.residuePalette.leftOrder))
    {J : Matrix (Fin r) (Fin q) ℂ} {c : ℂ} (hc : c ≠ 0)
    (hJ : ∀ x, elt N (fun g => J g x) = c • (Vm (pw (blockMatrix D)ᵀ a) (pw (blockMatrix D)ᵀ b) f x).map conj) :
    (Matrix.of fun g (_ : Unit) => (J *ᵥ f) g) ∈ D.neutralCodeMapBank (Fin.elim0 : Fin 0 → Bool)
      (dispFrame (controlWire D lcR) N proj).word emptyPacketChart (dispFrame (controlWire D lcR) N proj).chart := by
  set g := weightCycleL D periodPositive leftDivides rightDivides a b marks conjMarks grade grade'
  set M0 : Matrix (Fin q) (Fin q) ℂ := Matrix.of fun y x => emb (g.table x y) with hM0
  have hM := returnBankR D g
  have hv := vec_bank D (controlWire D lcR) (M := M0) hM
  have nz : nn ≠ 0 := by rw [Fintype.card_fin]; exact Nat.cast_ne_zero.mpr (Fin.pos_iff_nonempty.mpr inferInstance).ne'
  have key : dispBasis N *ᵥ (J *ᵥ f) = fun p => (c / nn) * M0 p.1 p.2 := by
    funext ⟨x, z⟩
    have e1 : (dispBasis N *ᵥ (J *ᵥ f)) (x, z) = ∑ y, f y * elt N (fun g => J g y) x z := by
      simp only [mulVec, dotProduct, dispBasis, Matrix.of_apply, elt, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun g _ => by ring
    rw [e1]
    simp only [hJ, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Vm_apply, map_mul, Complex.conj_conj]
    simp only [hM0, Matrix.of_apply]
    rw [weightCycleL_table D periodPositive leftDivides rightDivides torsion had a b marks conjMarks hf hf' grade
      grade' z x]
    have hT : Tm (pw (blockMatrix D)ᵀ a) (pw (blockMatrix D)ᵀ b) f x z =
        nn⁻¹ * ∑ j, f j * pw (blockMatrix D)ᵀ a x j * star (pw (blockMatrix D)ᵀ b z j) := Tm_apply _ _ _ x z
    rw [hT]
    set S := ∑ j, f j * pw (blockMatrix D)ᵀ a x j * star (pw (blockMatrix D)ᵀ b z j) with hSdef
    have hS' : ∑ j, f j * (pw (blockMatrix D)ᵀ a x j * conj (pw (blockMatrix D)ᵀ b z j)) = S := by
      rw [hSdef]
      exact Finset.sum_congr rfl fun j _ => by rw [Complex.star_def]; ring
    calc _ = c * conj (nn⁻¹ * S) * ∑ j, f j * (pw (blockMatrix D)ᵀ a x j * conj (pw (blockMatrix D)ᵀ b z j)) := by
          simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = c / nn * (S * star S) := by
          rw [hS', map_mul, map_inv₀, Complex.conj_natCast, Complex.star_def]
          field_simp
  obtain ⟨G, s, hs, tab⟩ := hv
  refine ⟨G, s * (nn / c), mul_ne_zero hs (div_ne_zero nz hc), tab.trans ?_⟩
  have e2 : (controlWire D lcR).matricesChart * dispBasis N * (Matrix.of fun g (_ : Unit) => (J *ᵥ f) g) =
      (c / nn) • ((controlWire D lcR).matricesChart * Matrix.of fun (p : Fin q × Fin q) (_ : Unit) => M0 p.1 p.2) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_smul]
    congr 1
    ext p u
    have := congrFun key p
    simp only [mulVec, dotProduct] at this
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul] at this ⊢
    rw [← this]
    rfl
  show _ = (s * (nn / c)) • ((controlWire D lcR).matricesChart * dispBasis N *
    (Matrix.of fun g (_ : Unit) => (J *ᵥ f) g) * emptyPacketChartᴴ)
  rw [e2, Matrix.smul_mul, smul_smul]
  congr 1
  field_simp

/-- **Lemma 14.18 for a left weight, on the charged frame** `dispFrameC` of `𝕄̂_f` (currents `0`): a nonzero
multiple of the vector `J f` is realisable. -/
theorem realisable_isoJ_weightL_charged [Nonempty (Fin q)]
    (lcR : CheckerboardEncoderControl D.residuePalette true (FieldReaderCycle.rightCarryColour q q) emb)
    {r d : ℕ} [NeZero r] {S : SideAlgebra (Fin q) r d} (N : DisplacementWire S)
    (proj : RealisableOnMatrices (controlWire D lcR) (dispProj N))
    {period : ℕ} (periodPositive : 0 < period) (leftDivides : D.residuePalette.leftOrder ∣ period)
    (rightDivides : D.residuePalette.rightOrder ∣ period) (torsion : ∀ i j, D.presentation.block i j ^ period = 1)
    (had : (blockMatrix D).IsHadamard) (a b : ℤ) {f : Fin q → ℂ}
    (marks conjMarks : List (Fin D.presentation.leftFields.length))
    (hf : ∀ x, emb (gradedProductTable D.presentation.leftFields marks x) = f x)
    (hf' : ∀ x, emb (gradedProductTable D.presentation.leftFields conjMarks x) = star (f x))
    (grade : (((marks.map D.residuePalette.left_grade).sum : ℕ) : ZMod D.residuePalette.leftOrder) =
      ((a - b : ℤ) : ZMod D.residuePalette.leftOrder))
    (grade' : (((conjMarks.map D.residuePalette.left_grade).sum : ℕ) : ZMod D.residuePalette.leftOrder) =
      ((b - a : ℤ) : ZMod D.residuePalette.leftOrder))
    {J : Matrix (Fin r) (Fin q) ℂ} {c : ℂ} (hc : c ≠ 0)
    (hJ : ∀ x, elt N (fun g => J g x) = c • (Vm (pw (blockMatrix D)ᵀ a) (pw (blockMatrix D)ᵀ b) f x).map conj) :
    ∃ k : ℂ, k ≠ 0 ∧ k • (Matrix.of fun g (_ : Unit) => (J *ᵥ f) g) ∈ D.residuePalette.currentCodeMapBank
      (Fin.elim0 : Fin 0 → Bool) (dispFrameC (controlWire D lcR) N proj).word 0
      (dispFrameC (controlWire D lcR) N proj).cur emptyPacketChart (dispFrameC (controlWire D lcR) N proj).chart :=
  currentBank_smul_of_neutral D (realisable_isoJ_weightL D lcR N proj periodPositive leftDivides rightDivides torsion
    had a b marks conjMarks hf hf' grade grade' hc hJ)

end SymPlGH.Paper.StepsWeightRealisableLeft
