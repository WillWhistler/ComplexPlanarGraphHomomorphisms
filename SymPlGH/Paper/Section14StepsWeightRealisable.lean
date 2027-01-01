module

public import SymPlGH.Paper.Section14StepsDisplacementFrame
public import SymPlGH.Paper.Section14StepsWeightMatrices
public import SymPlGH.Paper.Section14StepsSquareRangeWire
public import SymPlGH.Problem.Native.NativeMarkedFourCycle
public import SymPlGH.Problem.Native.NativeSelectedMarkedHost

/-!
# The isometry of a weight is realisable on the displacement wire (Lemma 14.18)

Let `f` be a weight of the right side, a product of right fields of the datum (`marks`), with the conjugate weight
`conj f` (`conjMarks`), at the degree `a - b`. For a displacement wire `𝕄̂_f` framed on the matrices of the left
colour wire (`dispFrame`) and a map `J` with `J e_y = c conj V_y` in the basis of `𝕄̂_f`:

* `returnBank`: the matrix of a neutral return of the left side (a gadget with two neutral left terminals) is a
  realisable map of the left colour wire.
* `weightCycle`: the four-cycle with the weight `f` at one inner vertex and `conj f` at the other; its matrix is
  `n² |T(y, x)|²`, `T = C^{∘a} diag(f) C^{∘b *} / n` (`weightCycle_table`).
* `realisable_isoJ_weight` (**Lemma 14.18**, the realisability of `J f`): the vector `J f` is realisable on the
  displacement wire. Indeed `∑_y f_y conj V_y = n |T|²` entrywise, the vector of entries of a multiple of the matrix
  of the four-cycle with its input bent by the cup.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option quotPrecheck false

namespace SymPlGH.Paper.StepsWeightRealisable

open Matrix SymPlGH.Paper.StepsDisplacement SymPlGH.Paper.StepsFiveWire SymPlGH.Paper.StepsDisplacementFrame
  SymPlGH.Paper.StepsWeight SymPlGH.Paper.StepsRuns SymPlGH.Paper.StepsSquareRange SymPlGH.TwoSorted
  MarkedRectangularOperator
open scoped Kronecker ComplexConjugate

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} (D : FramedProductData P R)

local notation "emb" => D.presentation.field.complexEmbedding
local notation "Hl" => physicalPinChart (singleHostNumbering (⟨Sum.inl, Sum.inl_injective⟩ : Fin q ↪ Fin q ⊕ Fin q))

theorem pins_cases (pins : Fin 1 → Fin q ⊕ Fin q) :
    ∃ s : Fin q ⊕ Fin q, pins = NativeNeutralReturn.markedReturnShoreOrder (l := q) (r := q) true s :=
  (NativeNeutralReturn.markedReturnShoreOrder (l := q) (r := q) true).surjective pins |>.imp fun _ h => h.symm

theorem order_inl (y : Fin q) :
    NativeNeutralReturn.markedReturnShoreOrder (l := q) (r := q) true (.inl y) = fun _ => Sum.inl y := rfl

theorem order_inr (y : Fin q) :
    NativeNeutralReturn.markedReturnShoreOrder (l := q) (r := q) true (.inr y) = fun _ => Sum.inr y := rfl

theorem Hl_inl (y i : Fin q) :
    Hl (NativeNeutralReturn.markedReturnShoreOrder (l := q) (r := q) true (.inl y)) i = if y = i then 1 else 0 := by
  rw [order_inl]
  simp [physicalPinChart, singleHostNumbering, funext_iff]

theorem Hl_inr (y i : Fin q) :
    Hl (NativeNeutralReturn.markedReturnShoreOrder (l := q) (r := q) true (.inr y)) i = 0 := by
  rw [order_inr]
  simp [physicalPinChart, singleHostNumbering, funext_iff]

/-- **The matrix of a neutral return of the left side is realisable** on the left colour wire. -/
theorem returnBank (g : NativeNeutralReturn D.presentation D.residuePalette true) :
    (Matrix.of fun (y x : Fin q) => emb (g.table x y)) ∈
      D.neutralCodeMapBank (fun _ : Fin 1 => false) (fun _ : Fin 1 => false) Hl Hl := by
  refine ⟨g.asMarkedReturn.asRectangular, 1, one_ne_zero, ?_⟩
  rw [one_smul]
  have blocks := g.asMarkedReturn_blocks
  ext py px
  obtain ⟨sy, rfl⟩ := pins_cases py
  obtain ⟨sx, rfl⟩ := pins_cases px
  have hb := congrFun (congrFun blocks sy) sx
  simp only [Matrix.submatrix_apply] at hb
  rw [hb]
  rcases sy with y | y <;> rcases sx with x | x <;>
    simp [Matrix.mul_apply, physicalPinChart, singleHostNumbering, NativeNeutralReturn.markedReturnShoreOrder,
      funext_iff, Equiv.funUnique]


section Cycle

variable {period : ℕ} (periodPositive : 0 < period)

theorem neutral_sum (div : D.residuePalette.leftOrder ∣ period) (u : ℤ) :
    D.residuePalette.leftOrder ∣ (finMod periodPositive (-u)).val + (finMod periodPositive u).val := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  rw [finMod_cast div, finMod_cast div]
  push_cast
  ring

theorem grade_sum (div : D.residuePalette.rightOrder ∣ period) (marks : List (Fin D.presentation.rightFields.length))
    (u v : ℤ) (grade : (((marks.map D.residuePalette.right_grade).sum : ℕ) : ZMod D.residuePalette.rightOrder) =
      ((v - u : ℤ) : ZMod D.residuePalette.rightOrder)) :
    (marks.map D.residuePalette.right_grade).sum ≡ (finMod periodPositive (-u)).val + (finMod periodPositive v).val
      [MOD D.residuePalette.rightOrder] := by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [grade]
  push_cast
  rw [finMod_cast div, finMod_cast div]
  push_cast
  ring

/-- **The four-cycle of a weight**: the left terminals `x, y`; the weight `f` (`marks`) at the inner vertex joined
to `x` by `-b` and to `y` by `a` edges, and `conj f` (`conjMarks`) at the inner vertex joined to `x` by `b` and to
`y` by `-a` edges. -/
def weightCycle (leftDivides : D.residuePalette.leftOrder ∣ period)
    (rightDivides : D.residuePalette.rightOrder ∣ period) (a b : ℤ)
    (marks conjMarks : List (Fin D.presentation.rightFields.length))
    (grade : (((marks.map D.residuePalette.right_grade).sum : ℕ) : ZMod D.residuePalette.rightOrder) =
      ((a - b : ℤ) : ZMod D.residuePalette.rightOrder))
    (grade' : (((conjMarks.map D.residuePalette.right_grade).sum : ℕ) : ZMod D.residuePalette.rightOrder) =
      ((b - a : ℤ) : ZMod D.residuePalette.rightOrder)) :
    NativeNeutralReturn D.presentation D.residuePalette true :=
  nativeMarkedFourCycle D.residuePalette (finMod periodPositive (-b)).val (finMod periodPositive a).val
    (finMod periodPositive b).val (finMod periodPositive (-a)).val marks conjMarks
    (grade_sum D periodPositive rightDivides marks b a grade)
    (by
      have h := grade_sum D periodPositive rightDivides conjMarks (-b) (-a) (by rw [grade']; push_cast; ring_nf)
      rwa [neg_neg] at h)
    (by
      have h := neutral_sum D periodPositive leftDivides b
      exact h)
    (by
      have h := neutral_sum D periodPositive leftDivides a
      rwa [Nat.add_comm] at h)

theorem emb_pow_finMod (torsion : ∀ i j, D.presentation.block i j ^ period = 1) (u : ℤ) (x y : Fin q) :
    emb (D.presentation.block x y ^ (finMod periodPositive u).val) = pw (blockMatrix D) u x y :=
  pow_natMod D periodPositive torsion u x y

theorem pw_neg (had : (blockMatrix D).IsHadamard) (u : ℤ) (x y : Fin q) :
    pw (blockMatrix D) (-u) x y = star (pw (blockMatrix D) u x y) := by
  have unit : star (blockMatrix D x y) * blockMatrix D x y = 1 := unit_entries D had x y
  have zs : star (blockMatrix D x y) = (blockMatrix D x y)⁻¹ := eq_inv_of_mul_eq_one_left unit
  rw [pw_apply, pw_apply, _root_.zpow_neg, star_zpow₀, zs, _root_.inv_zpow]

/-- **The matrix of the four-cycle of a weight**: `S(y, x) conj S(y, x)`, `S(y, x) = ∑_j f_j C^a(y, j) conj C^b(x, j)`
(`= n T(y, x)`). -/
theorem weightCycle_table (leftDivides : D.residuePalette.leftOrder ∣ period)
    (rightDivides : D.residuePalette.rightOrder ∣ period) (torsion : ∀ i j, D.presentation.block i j ^ period = 1)
    (had : (blockMatrix D).IsHadamard) (a b : ℤ) {f : Fin q → ℂ}
    (marks conjMarks : List (Fin D.presentation.rightFields.length))
    (hf : ∀ y, emb (gradedProductTable D.presentation.rightFields marks y) = f y)
    (hf' : ∀ y, emb (gradedProductTable D.presentation.rightFields conjMarks y) = star (f y))
    (grade : (((marks.map D.residuePalette.right_grade).sum : ℕ) : ZMod D.residuePalette.rightOrder) =
      ((a - b : ℤ) : ZMod D.residuePalette.rightOrder))
    (grade' : (((conjMarks.map D.residuePalette.right_grade).sum : ℕ) : ZMod D.residuePalette.rightOrder) =
      ((b - a : ℤ) : ZMod D.residuePalette.rightOrder)) (x y : Fin q) :
    emb ((weightCycle D periodPositive leftDivides rightDivides a b marks conjMarks grade grade').table x y) =
      (∑ j, f j * pw (blockMatrix D) a y j * star (pw (blockMatrix D) b x j)) *
        star (∑ j, f j * pw (blockMatrix D) a y j * star (pw (blockMatrix D) b x j)) := by
  rw [weightCycle, nativeMarkedFourCycle_table]
  simp only [map_mul, map_sum, emb_pow_finMod D periodPositive torsion, hf, hf', pw_neg D had, star_sum,
    star_mul', star_star]
  congr 1
  · exact Finset.sum_congr rfl fun j _ => by ring
  · exact Finset.sum_congr rfl fun j _ => by ring

end Cycle

/-- The vector of the entries of a realisable map of a self-dual wire is realisable on its matrices (the input
bent by the cup `s`). -/
theorem vec_bank {X : Type} [Fintype X] [DecidableEq X] (V : FramedWire D X) {M : Matrix X X ℂ}
    (h : Realisable V V M) :
    (Matrix.of fun (p : X × X) (_ : Unit) => M p.1 p.2) ∈
      D.neutralCodeMapBank (Fin.elim0 : Fin 0 → Bool) V.matricesWord emptyPacketChart V.matricesChart := by
  have cup := V.cupS_holds
  unfold FramedWire.cupS at cup
  have par := D.neutralCodeMapBank_parallel h V.dual.unit
  have ser := D.neutralCodeMapBank_series (by convert orderedProductChart_isometry V.chart V.dual.chart V.iso V.dual.iso using 1 <;>
    first | rfl | (ext i j; simp [Matrix.one_apply])) cup par
  have e : (M ⊗ₖ (1 : Matrix X X ℂ)) * (coordCup : Matrix (X × X) Unit ℂ) =
      Matrix.of fun (p : X × X) (_ : Unit) => M p.1 p.2 := by
    ext ⟨u, v⟩ w
    simp [Matrix.mul_apply, Matrix.kronecker_apply, Matrix.one_apply, coordCup, Fintype.sum_prod_type]
  rw [e] at ser
  exact ser

local notation "nn" => (Fintype.card (Fin q) : ℂ)

/-- **Lemma 14.18, the realisability of `J f`**: for a map `J` from the right colours to a displacement wire
`𝕄̂_f` with `J e_y = c conj V_y` (`c ≠ 0`) in the basis of `𝕄̂_f`, the vector `J f` is realisable on the framed
wire `𝕄̂_f`. -/
theorem realisable_isoJ_weight [Nonempty (Fin q)]
    (lc : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩ emb)
    {r d : ℕ} [NeZero r] {S : SideAlgebra (Fin q) r d} (N : DisplacementWire S)
    (proj : RealisableOnMatrices (controlWire D lc) (dispProj N))
    {period : ℕ} (periodPositive : 0 < period) (leftDivides : D.residuePalette.leftOrder ∣ period)
    (rightDivides : D.residuePalette.rightOrder ∣ period) (torsion : ∀ i j, D.presentation.block i j ^ period = 1)
    (had : (blockMatrix D).IsHadamard) (a b : ℤ) {f : Fin q → ℂ}
    (marks conjMarks : List (Fin D.presentation.rightFields.length))
    (hf : ∀ y, emb (gradedProductTable D.presentation.rightFields marks y) = f y)
    (hf' : ∀ y, emb (gradedProductTable D.presentation.rightFields conjMarks y) = star (f y))
    (grade : (((marks.map D.residuePalette.right_grade).sum : ℕ) : ZMod D.residuePalette.rightOrder) =
      ((a - b : ℤ) : ZMod D.residuePalette.rightOrder))
    (grade' : (((conjMarks.map D.residuePalette.right_grade).sum : ℕ) : ZMod D.residuePalette.rightOrder) =
      ((b - a : ℤ) : ZMod D.residuePalette.rightOrder))
    {J : Matrix (Fin r) (Fin q) ℂ} {c : ℂ} (hc : c ≠ 0)
    (hJ : ∀ y, elt N (fun g => J g y) = c • (Vm (pw (blockMatrix D) a) (pw (blockMatrix D) b) f y).map conj) :
    (Matrix.of fun g (_ : Unit) => (J *ᵥ f) g) ∈ D.neutralCodeMapBank (Fin.elim0 : Fin 0 → Bool)
      (dispFrame (controlWire D lc) N proj).word emptyPacketChart (dispFrame (controlWire D lc) N proj).chart := by
  set g := weightCycle D periodPositive leftDivides rightDivides a b marks conjMarks grade grade'
  set M0 : Matrix (Fin q) (Fin q) ℂ := Matrix.of fun y x => emb (g.table x y) with hM0
  have hM := returnBank D g
  have hv := vec_bank D (controlWire D lc) (M := M0) hM
  have nz : nn ≠ 0 := by rw [Fintype.card_fin]; exact Nat.cast_ne_zero.mpr (Fin.pos_iff_nonempty.mpr inferInstance).ne'
  -- the key identity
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
    rw [weightCycle_table D periodPositive leftDivides rightDivides torsion had a b marks conjMarks hf hf' grade grade'
      z x]
    have hT : Tm (pw (blockMatrix D) a) (pw (blockMatrix D) b) f x z =
        nn⁻¹ * ∑ j, f j * pw (blockMatrix D) a x j * star (pw (blockMatrix D) b z j) := Tm_apply _ _ _ x z
    rw [hT]
    set S := ∑ j, f j * pw (blockMatrix D) a x j * star (pw (blockMatrix D) b z j) with hSdef
    have hS' : ∑ j, f j * (pw (blockMatrix D) a x j * conj (pw (blockMatrix D) b z j)) = S := by
      rw [hSdef]
      exact Finset.sum_congr rfl fun j _ => by rw [Complex.star_def]; ring
    calc _ = c * conj (nn⁻¹ * S) * ∑ j, f j * (pw (blockMatrix D) a x j * conj (pw (blockMatrix D) b z j)) := by
          simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = c / nn * (S * star S) := by
          rw [hS', map_mul, map_inv₀, Complex.conj_natCast, Complex.star_def]
          field_simp
  obtain ⟨G, s, hs, tab⟩ := hv
  refine ⟨G, s * (nn / c), mul_ne_zero hs (div_ne_zero nz hc), tab.trans ?_⟩
  have e2 : (controlWire D lc).matricesChart * dispBasis N * (Matrix.of fun g (_ : Unit) => (J *ᵥ f) g) =
      (c / nn) • ((controlWire D lc).matricesChart * Matrix.of fun (p : Fin q × Fin q) (_ : Unit) => M0 p.1 p.2) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_smul]
    congr 1
    ext p u
    have := congrFun key p
    simp only [mulVec, dotProduct] at this
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul] at this ⊢
    rw [← this]
    rfl
  show _ = (s * (nn / c)) • ((controlWire D lc).matricesChart * dispBasis N *
    (Matrix.of fun g (_ : Unit) => (J *ᵥ f) g) * emptyPacketChartᴴ)
  rw [e2, Matrix.smul_mul, smul_smul]
  congr 1
  field_simp


/-- A realisable map with neutral cuts is, up to a nonzero complex multiple, realisable at the currents `0`. -/
theorem currentBank_smul_of_neutral {a b : ℕ} {X Y : Type} [Fintype X] [Fintype Y] {u : Fin a → Bool}
    {v : Fin b → Bool} {A : Matrix (Fin a → Fin q ⊕ Fin q) X ℂ} {B : Matrix (Fin b → Fin q ⊕ Fin q) Y ℂ}
    {T : Matrix Y X ℂ} (h : T ∈ D.neutralCodeMapBank u v A B) :
    ∃ k : ℂ, k ≠ 0 ∧ k • T ∈ D.residuePalette.currentCodeMapBank u v 0 0 A B := by
  obtain ⟨G, scale, hs, tab⟩ := h
  exact ⟨scale, hs, G, 1, one_ne_zero, by rw [tab, map_one, one_smul, Matrix.mul_smul, Matrix.smul_mul]⟩

/-- **Lemma 14.18, the realisability of `J f`, on the charged frame** `dispFrameC` of `𝕄̂_f` (currents `0`): a
nonzero multiple of the vector `J f` is realisable. -/
theorem realisable_isoJ_weight_charged [Nonempty (Fin q)]
    (lc : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩ emb)
    {r d : ℕ} [NeZero r] {S : SideAlgebra (Fin q) r d} (N : DisplacementWire S)
    (proj : RealisableOnMatrices (controlWire D lc) (dispProj N))
    {period : ℕ} (periodPositive : 0 < period) (leftDivides : D.residuePalette.leftOrder ∣ period)
    (rightDivides : D.residuePalette.rightOrder ∣ period) (torsion : ∀ i j, D.presentation.block i j ^ period = 1)
    (had : (blockMatrix D).IsHadamard) (a b : ℤ) {f : Fin q → ℂ}
    (marks conjMarks : List (Fin D.presentation.rightFields.length))
    (hf : ∀ y, emb (gradedProductTable D.presentation.rightFields marks y) = f y)
    (hf' : ∀ y, emb (gradedProductTable D.presentation.rightFields conjMarks y) = star (f y))
    (grade : (((marks.map D.residuePalette.right_grade).sum : ℕ) : ZMod D.residuePalette.rightOrder) =
      ((a - b : ℤ) : ZMod D.residuePalette.rightOrder))
    (grade' : (((conjMarks.map D.residuePalette.right_grade).sum : ℕ) : ZMod D.residuePalette.rightOrder) =
      ((b - a : ℤ) : ZMod D.residuePalette.rightOrder))
    {J : Matrix (Fin r) (Fin q) ℂ} {c : ℂ} (hc : c ≠ 0)
    (hJ : ∀ y, elt N (fun g => J g y) = c • (Vm (pw (blockMatrix D) a) (pw (blockMatrix D) b) f y).map conj) :
    ∃ k : ℂ, k ≠ 0 ∧ k • (Matrix.of fun g (_ : Unit) => (J *ᵥ f) g) ∈ D.residuePalette.currentCodeMapBank
      (Fin.elim0 : Fin 0 → Bool) (dispFrameC (controlWire D lc) N proj).word 0
      (dispFrameC (controlWire D lc) N proj).cur emptyPacketChart (dispFrameC (controlWire D lc) N proj).chart :=
  currentBank_smul_of_neutral D (realisable_isoJ_weight D lc N proj periodPositive leftDivides rightDivides torsion had
    a b marks conjMarks hf hf' grade grade' hc hJ)

end SymPlGH.Paper.StepsWeightRealisable
