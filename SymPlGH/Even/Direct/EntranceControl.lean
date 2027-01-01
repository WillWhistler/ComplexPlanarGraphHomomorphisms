module

public import SymPlGH.Problem.Native.NativeSelectedMarkedHost
public import SymPlGH.Problem.Native.NativeMarkedFourCycle
public import SymPlGH.Problem.Native.NativeNeutralPaletteSwap
public import SymPlGH.Problem.Marked.MarkedShoreSwap
public import SymPlGH.Problem.Marked.MarkedCheckerboardEncoder
public import SymPlGH.Problem.Marked.MarkedConjugate
public import SymPlGH.Problem.NativeRight.NativeRightCarryChart
public import SymPlGH.Problem.Public.PublicGramCharts
public import SymPlGH.Problem.Cyclic.CyclicFramedPresentation
public import SymPlGH.Even.ConjugateRoots

@[expose] public section

attribute [local simp] Function.swap

/-!
# The COPY wire and the encoder control of each strand

Theorem 14.1: each physical strand `A_s` carries its COPY,
and the genuine reflection of the cyclic palette is available. In the placed form used by
the bank and carrier constructions (Lemma 14.13) this is a `CheckerboardEncoderControl`: a
neutral one-to-one wire on the shore whose table is a nonzero scalar times the identity, a marked
mirror placement with its conjugate labels, and a conjugation of the coefficient field compatible
with complex conjugation.

The wire is the outer-cofacial four-cycle `x - y₁ - x' - y₂ - x` with edge multiplicities
`1, p-1, p-1, 1`, `p` the period of the mirror placement: both terminals have degree `p`, every
private vertex has degree `p`, and its table is
`(Σ_y H_{xy} conj H_{x'y}) (Σ_y conj H_{xy} H_{x'y}) = q² [x = x']` by the Hadamard laws.

* `leftNeutralWire`, `leftNeutralWire_table`: the wire on the left shore.
* `rightNeutralWire`, `rightNeutralWire_table`: the wire on the right shore, the left wire of the
  transposed palette with its shores exchanged.
* `FramedProductData.exists_leftControl`, `FramedProductData.exists_rightControl`: the encoder
  controls of the two strands from a conjugation of the coefficient field.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.TwoSorted

open SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.TwoSorted.FieldReaderCycle
open scoped BigOperators Classical Matrix

section Wire

variable {q : ℕ} {P : Presentation q q} (R : ResiduePalette P) (M : MarkedMirrorPlacement R)

local notation "emb" => P.field.complexEmbedding

/-- The neutral four-cycle on the left shore, as a native neutral return. -/
def leftFourCycle : NativeNeutralReturn P R true :=
  nativeMarkedFourCycle R 1 (M.period-1) (M.period-1) 1 [] []
    (by
      change 0 ≡ 1 + (M.period - 1) [MOD R.rightOrder]
      rw [Nat.add_sub_cancel' M.positive]
      exact (Nat.modEq_zero_iff_dvd.mpr M.rightDivides).symm)
    (by
      change 0 ≡ (M.period - 1) + 1 [MOD R.rightOrder]
      rw [Nat.sub_add_cancel M.positive]
      exact (Nat.modEq_zero_iff_dvd.mpr M.rightDivides).symm)
    (by rw [Nat.add_sub_cancel' M.positive]; exact M.leftDivides)
    (by rw [Nat.sub_add_cancel M.positive]; exact M.leftDivides)

/-- **The neutral COPY wire on the left shore** (Theorem 14.1). -/
def leftNeutralWire : UniformNeutralMarkedOperator R false 1 1 :=
  (leftFourCycle R M).asMarkedReturn.asRectangular

variable {R M}

private theorem row_orthogonal (hadamard : P.complexMatrix * P.complexMatrixᴴ = (q : ℂ) • 1) (x y : Fin q) :
    ∑ j : Fin q, emb (P.block x j) * star (emb (P.block y j)) = if x = y then (q : ℂ) else 0 := by
  have e := congrFun (congrFun hadamard x) y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Presentation.complexMatrix, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at e
  exact e

/-- The table of the four-cycle under the embedding: `q² [x = y]`. -/
theorem leftFourCycle_table (edge : ∀ x y, emb (P.block x y ^ (M.period-1)) = star (emb (P.block x y)))
    (hadamard : P.complexMatrix * P.complexMatrixᴴ = (q : ℂ) • 1) (x y : Fin q) :
    emb ((leftFourCycle R M).table x y) = if x = y then (q : ℂ)^2 else 0 := by
  rw [leftFourCycle, nativeMarkedFourCycle_table]
  simp only [gradedProductTable, List.map_nil, List.prod_nil, Pi.one_apply, mul_one, pow_one, map_mul, map_sum,
    edge]
  have second : ∑ j : Fin q, star (emb (P.block x j)) * emb (P.block y j) = if x = y then (q : ℂ) else 0 := by
    have e := row_orthogonal hadamard y x
    simp only [mul_comm (emb (P.block y _))] at e
    rw [e]
    by_cases h : x = y
    · simp [h]
    · simp [h, Ne.symm h]
  rw [row_orthogonal hadamard x y, second]
  by_cases h : x = y <;> simp [h, pow_two]

/-- **The left wire is `q²` times the identity** on the left colours. -/
theorem leftNeutralWire_table (edge : ∀ x y, emb (P.block x y ^ (M.period-1)) = star (emb (P.block x y)))
    (hadamard : P.complexMatrix * P.complexMatrixᴴ = (q : ℂ) • 1) (i j : Fin q) :
    (leftNeutralWire R M).table (fun _ => Sum.inl i) (fun _ => Sum.inl j) =
      if i = j then ((q : P.field.K))^2 else 0 := by
  have read := (leftFourCycle R M).asMarkedReturn_table (side := true) j i
  have pins (k : Fin q) : NativeNeutralReturn.markedReturnShoreOrder (l := q) (r := q) true (.inl k) =
      fun _ => Sum.inl k := by
    funext t
    rfl
  rw [pins, pins] at read
  change (leftFourCycle R M).asMarkedReturn.asRectangular.table _ _ = _
  rw [read]
  apply P.field.complexEmbedding.injective
  rw [leftFourCycle_table edge hadamard]
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h]

end Wire

namespace MarkedMirrorPlacement

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

/-- The same mirror with the two shores exchanged. -/
def transpose (M : MarkedMirrorPlacement R) : MarkedMirrorPlacement R.transpose where
  period := M.period
  positive := M.positive
  leftDivides := M.rightDivides
  rightDivides := M.leftDivides
  leftLabel := M.rightLabel
  rightLabel := M.leftLabel
  left_grade := M.right_grade
  right_grade := M.left_grade

end MarkedMirrorPlacement

section RightWire

variable {q : ℕ} {P : Presentation q q} (R : ResiduePalette P) (M : MarkedMirrorPlacement R)

local notation "emb" => P.field.complexEmbedding

/-- **The neutral COPY wire on the right shore** (Theorem 14.1): the left wire of the transposed palette
with both shores exchanged. -/
def rightNeutralWire : UniformNeutralMarkedOperator R true 1 1 :=
  (leftNeutralWire R.transpose M.transpose).swapShores

variable {R M}

private theorem transpose_hadamard (hadamard : P.complexMatrix.IsHadamard) :
    P.transpose.complexMatrix * P.transpose.complexMatrixᴴ = (q : ℂ) • 1 := by
  have e := hadamard.conjTranspose_mul
  ext x y
  have exy := congrFun (congrFun e y) x
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Presentation.complexMatrix, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, Fintype.card_fin] at exy ⊢
  change ∑ k : Fin q, emb (P.block k x) * star (emb (P.block k y)) = _
  rw [show ∑ k : Fin q, emb (P.block k x) * star (emb (P.block k y)) =
      ∑ k : Fin q, star (emb (P.block k y)) * emb (P.block k x) from
    Finset.sum_congr rfl fun _ _ => mul_comm _ _, exy]
  by_cases h : x = y
  · subst h; simp
  · simp [h, Ne.symm h]

/-- **The right wire is `q²` times the identity** on the right colours. -/
theorem rightNeutralWire_table (edge : ∀ x y, emb (P.block x y ^ (M.period-1)) = star (emb (P.block x y)))
    (hadamard : P.complexMatrix.IsHadamard) (i j : Fin q) :
    (rightNeutralWire R M).table (fun _ => Sum.inr i) (fun _ => Sum.inr j) =
      if i = j then ((q : P.field.K))^2 else 0 := by
  have swapped := (leftNeutralWire R.transpose M.transpose).table_swapShores
    (fun _ => Sum.inl i) (fun _ => Sum.inl j)
  have pins (k : Fin q) : (Sum.swap ∘ fun _ : Fin 1 => (Sum.inl k : Fin q ⊕ Fin q)) = fun _ => Sum.inr k := rfl
  rw [pins, pins] at swapped
  change (leftNeutralWire R.transpose M.transpose).swapShores.table _ _ = _
  rw [swapped]
  exact leftNeutralWire_table (P := P.transpose) (M := M.transpose) (fun x y => edge y x) (transpose_hadamard hadamard) i j

end RightWire

section Control

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}

local notation "emb" => P.field.complexEmbedding

theorem EntranceControl.sq_ne_zero (positive : 0 < q) : ((q : P.field.K))^2 ≠ 0 := by
  intro h
  have e := congrArg emb h
  rw [map_pow, map_natCast, map_zero] at e
  exact positive.ne' (by exact_mod_cast pow_eq_zero_iff (two_ne_zero) |>.mp e)
open EntranceControl

/-- **The encoder control of the left strand** (Theorem 14.1): the left COPY wire, a mirror with its
conjugate labels and a compatible conjugation of the coefficient field. -/
def leftControl (positive : 0 < q) (M : MarkedMirrorPlacement R)
    (edge : ∀ x y, emb (P.block x y ^ (M.period-1)) = star (emb (P.block x y)))
    (left : ∀ m x, emb (P.leftFields.get (M.leftLabel m) x) = star (emb (P.leftFields.get m x)))
    (right : ∀ m y, emb (P.rightFields.get (M.rightLabel m) y) = star (emb (P.rightFields.get m y)))
    (hadamard : P.complexMatrix.IsHadamard) (conjugate : P.field.K →+* P.field.K)
    (compatible : ∀ z, emb (conjugate z) = star (emb z)) :
    CheckerboardEncoderControl R false ⟨Sum.inl, Sum.inl_injective⟩ emb where
  complete x typed := by
    rcases x with i | i
    · exact ⟨i, rfl⟩
    · cases typed
  wire := leftNeutralWire R M
  wireScale := Units.mk0 _ (sq_ne_zero positive)
  readWire i j := by
    have hh : P.complexMatrix * P.complexMatrixᴴ = (q : ℂ) • 1 := by
      simpa only [Fintype.card_fin] using hadamard.mul_conjTranspose
    exact leftNeutralWire_table edge hh i j
  mirror := M
  conjugate := conjugate
  compatible := compatible
  edge := edge
  left := left
  right := right

/-- **The encoder control of the right strand** (Theorem 14.1). -/
def rightControl (positive : 0 < q) (M : MarkedMirrorPlacement R)
    (edge : ∀ x y, emb (P.block x y ^ (M.period-1)) = star (emb (P.block x y)))
    (left : ∀ m x, emb (P.leftFields.get (M.leftLabel m) x) = star (emb (P.leftFields.get m x)))
    (right : ∀ m y, emb (P.rightFields.get (M.rightLabel m) y) = star (emb (P.rightFields.get m y)))
    (hadamard : P.complexMatrix.IsHadamard) (conjugate : P.field.K →+* P.field.K)
    (compatible : ∀ z, emb (conjugate z) = star (emb z)) :
    CheckerboardEncoderControl R true (rightCarryColour q q) emb where
  complete := rightCarryColour_complete q q
  wire := rightNeutralWire R M
  wireScale := Units.mk0 _ (sq_ne_zero positive)
  readWire i j := rightNeutralWire_table edge hadamard i j
  mirror := M
  conjugate := conjugate
  compatible := compatible
  edge := edge
  left := left
  right := right

end Control

namespace FramedProductData

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} (D : FramedProductData P R)

end FramedProductData

end SymPlGH.TwoSorted

namespace SymPlGH.TwoSorted

open MarkedRectangularOperator FieldReaderCycle

namespace FramedProductData

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} (D : FramedProductData P R)

/-- **The two encoder controls of an even datum**: a positive order, a finite edge
period, the Hadamard laws of the physical table and a compatible conjugation of the coefficient
field give the controls of both strands, with one mirror placement. -/
theorem exists_controls (positive : 0 < q) (entryPeriod : ℕ) (periodPositive : 0 < entryPeriod)
    (periodic : ∀ x y, D.presentation.block x y ^ entryPeriod = 1)
    (hadamard : D.presentation.complexMatrix.IsHadamard)
    (conjugate : D.presentation.field.K →+* D.presentation.field.K)
    (compatible : ∀ z, D.presentation.field.complexEmbedding (conjugate z) =
      star (D.presentation.field.complexEmbedding z)) :
    Nonempty (CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩
        D.presentation.field.complexEmbedding) ∧
      Nonempty (CheckerboardEncoderControl D.residuePalette true (rightCarryColour q q)
        D.presentation.field.complexEmbedding) := by
  obtain ⟨M, edge, left, right⟩ := D.exists_markedConjugatePlacement entryPeriod periodPositive periodic
  exact ⟨⟨leftControl positive M edge left right hadamard conjugate compatible⟩,
    ⟨rightControl positive M edge left right hadamard conjugate compatible⟩⟩

end FramedProductData

end SymPlGH.TwoSorted
