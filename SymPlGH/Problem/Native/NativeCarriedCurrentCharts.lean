module

public import SymPlGH.Problem.Native.NativeFlatCodeAtoms
public import SymPlGH.Problem.Native.NativeComponentReturn
public import SymPlGH.Problem.Native.NativeSaturatedHalfBraid
public import SymPlGH.Core.Checkerboard.CheckerboardCurrentChartRange
public import SymPlGH.Core.Checkerboard.CheckerboardCurrentPassageIsometry
public import SymPlGH.Core.Checkerboard.CheckerboardRankOnePassages

/-!
# The original carried atom chart and its two matrix lifts

Flat physical diagonals fix the normalization. The unitary's
component permutation and the atom supports give the common
range on the original component rectangles.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeUniformCodeModel

open SymPlGH SymPlGH.Core SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.ChannelProjection (entries)
open scoped Matrix ComplexOrder Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {side : Bool}
  {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  (C : NativeUniformCodeModel R side colour embed)

local notation "Atom" => Fin C.split.blockCount
local notation "A" => C.split.codeAtom

omit [Nonempty I] in
/-- Each column of the carried chart is the corresponding
transported atom in the original physical coordinates. -/
theorem carriedAtomProbeChart_entry (W : Matrix I I ℂ) (a₀ a : Atom) (i j : I) :
    C.carriedAtomProbeChart W a₀ (i,j) a =
      (C.codeAtomLength a₀)⁻¹ * (W * A a) i j := by
  change (leftHostMultiplier W *ᵥ (C.codeAtomProbeChart a₀).col a) (i,j) = _
  have column : (C.codeAtomProbeChart a₀).col a = (C.codeAtomLength a₀)⁻¹ • entries (A a) := rfl
  rw [column,Matrix.mulVec_smul,leftHostMultiplier_mulVec]
  rfl

/-- The two lifts of a based current span the same component
rectangles, and their original transition has projection blocks. -/
theorem carriedAtomProbeChart_ownPassage_of_components (a₀ : Atom)
    (finite : (ResidueBoundaryGadget.rays R (neutralChannelWord side)).Finite)
    (W : Matrix I I ℂ) (unitary : Wᴴ * W = 1)
    (σ : Equiv.Perm Atom) (permutes : ∀ a, W * A a * Wᴴ = A (σ a))
    (classes : Setoid I) (size : ℕ) (positive : 0 < size)
    (sizes : ∀ i, (matrixAverageClass classes i).card = size)
    (vacuum : A a₀ = (matrixClassAverage classes).map Complex.ofReal)
    (π : Equiv.Perm (Quotient classes))
    (wSupport : ∀ i j, Quotient.mk classes i ≠ π (Quotient.mk classes j) → W i j = 0) :
    let J := C.carriedAtomProbeChart W a₀
    let scale : ℂ := Real.sqrt (Fintype.card I : ℝ)
    let right := checkerboardCurrentRightChart scale J
    let left := checkerboardCurrentLeftChart scale J
    rightᴴ * right = 1 ∧ leftᴴ * left = 1 ∧
      (∀ v : I × Atom → ℂ, ∃ u : Atom × I → ℂ, right *ᵥ u = left *ᵥ v) ∧
      CheckerboardBlockProjections (checkerboardCurrentOppositePassage scale J) := by
  obtain ⟨count,diag,pSupport,_⟩ :=
    C.flatCodeAtoms_of_uniformClassAverage a₀ classes size positive sizes vacuum finite
  let _ : Fintype (Quotient classes) := Fintype.ofFinite _
  let component := Quotient.mk classes
  have width (s : Quotient classes) : Fintype.card {i : I // component i = s} = Fintype.card Atom := by
    induction s using Quotient.inductionOn with
    | _ i =>
      have card : Fintype.card {j : I // component j = component i} =
          (matrixAverageClass classes i).card := by
        apply Fintype.card_of_subtype
        intro j
        exact (mem_matrixAverageClass classes).trans
          ⟨fun h => Quotient.sound (classes.symm h), fun h => classes.symm (Quotient.exact h)⟩
      rw [card,sizes,Fintype.card_fin,count]
  let scale : ℂ := Real.sqrt (Fintype.card I : ℝ)
  let weight := (C.codeAtomLength a₀)⁻¹
  have sizeTrace (a : Atom) : (A a).trace = (C.split.size a₀ : ℂ) := by
    rw [C.split.codeAtom_trace,C.oneMultiplicity,mul_one,C.uniformSize a a₀]
  have totalTrace := congrArg Matrix.trace C.split.codeAtom_sum
  rw [Matrix.trace_sum,Matrix.trace_one] at totalTrace
  simp only [sizeTrace,Finset.sum_const,Fintype.card_fin,Finset.card_univ,
    nsmul_eq_mul,count] at totalTrace
  have scaleSq : star scale * scale = (Fintype.card I : ℂ) := by
    have real : star scale = scale := Complex.conj_ofReal _
    rw [real,← pow_two]
    change ((Real.sqrt (Fintype.card I : ℝ) : ℝ) : ℂ)^2 = _
    rw [← Complex.ofReal_pow,Real.sq_sqrt (Nat.cast_nonneg _),Complex.ofReal_natCast]
  have weightSq : star weight * weight = (C.split.size a₀ : ℂ)⁻¹ := by
    have real : star (C.codeAtomLength a₀) = C.codeAtomLength a₀ := Complex.conj_ofReal _
    unfold weight
    rw [star_inv₀,real,← mul_inv_rev,← pow_two]
    change (((Real.sqrt (C.split.size a₀ : ℝ) : ℝ) : ℂ)^2)⁻¹ = _
    rw [← Complex.ofReal_pow,Real.sq_sqrt (Nat.cast_nonneg _),Complex.ofReal_natCast]
  have live : scale ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)).ne'
  have scaleDiagonal (a : Atom) (i : I) :
      (star weight * weight) * A a i i = (star scale * scale)⁻¹ := by
    rw [weightSq,diag,scaleSq,← totalTrace,mul_inv_rev]
  have orthogonal (a b : Atom) : (A a)ᴴ * A b = if a = b then A a else 0 := by
    rw [show (A a)ᴴ = A a from C.split.codeAtom_hermitian a,C.split.codeAtom_mul]
  have lifted := checkerboardCurrentCharts_andRowNorm_of_atoms component π width live weight W unitary wSupport A
    (fun a i j off => pSupport a i j (fun h => off (Quotient.sound h))) orthogonal scaleDiagonal
  let J : Matrix (I×I) Atom ℂ := Matrix.of fun (p : I×I) a => weight * (W * A a) p.1 p.2
  have chart : C.carriedAtomProbeChart W a₀ = J := by
    ext ⟨i,j⟩ a
    exact C.carriedAtomProbeChart_entry W a₀ a i j
  have rowGram (a : I) (g h : Atom) :
      (∑ b, star (J (a,b) g) * J (a,b) h) =
        if g = h then (star scale * scale)⁻¹ else 0 := by
    have entry (b : I) : star (J (a,b) g) * J (a,b) h =
        (star weight * weight) * ((W*A h) a b * star ((W*A g) a b)) := by
      change star (weight * (W*A g) a b) * (weight * (W*A h) a b) = _
      rw [star_mul]
      ring
    simp only [entry,← Finset.mul_sum]
    change (star weight * weight) * ((W*A h)*(W*A g)ᴴ) a a = _
    have product : A h * (A g)ᴴ = if g = h then A g else 0 := by
      rw [C.split.codeAtom_hermitian g,C.split.codeAtom_mul]
      by_cases same : g = h
      · subst h
        simp
      · simp [same,Ne.symm same]
    rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc (W*A h) (A g)ᴴ,
      Matrix.mul_assoc W (A h) (A g)ᴴ, product]
    split_ifs with same
    · rw [permutes]
      exact scaleDiagonal (σ g) a
    · simp
  have left := checkerboardCurrentLeftChart_isometry_of_rowGram live J rowGram
  dsimp only at ⊢
  rw [chart]
  exact ⟨lifted.1,left,lifted.2.1,
    checkerboardCurrentOppositePassage_blocks _ _ left lifted.1 lifted.2.1 lifted.2.2⟩

/-- The two lifts of a based current are isometric on the physical
component rectangle and have the same range. -/
theorem carriedAtomProbeChart_sameLiftRange_of_components (a₀ : Atom)
    (finite : (ResidueBoundaryGadget.rays R (neutralChannelWord side)).Finite)
    (W : Matrix I I ℂ) (unitary : Wᴴ * W = 1)
    (σ : Equiv.Perm Atom) (permutes : ∀ a, W * A a * Wᴴ = A (σ a))
    (classes : Setoid I) (size : ℕ) (positive : 0 < size)
    (sizes : ∀ i, (matrixAverageClass classes i).card = size)
    (vacuum : A a₀ = (matrixClassAverage classes).map Complex.ofReal)
    (π : Equiv.Perm (Quotient classes))
    (wSupport : ∀ i j, Quotient.mk classes i ≠ π (Quotient.mk classes j) → W i j = 0) :
    let J := C.carriedAtomProbeChart W a₀
    let scale : ℂ := Real.sqrt (Fintype.card I : ℝ)
    let right := checkerboardCurrentRightChart scale J
    let left := checkerboardCurrentLeftChart scale J
    rightᴴ * right = 1 ∧ leftᴴ * left = 1 ∧
      (∀ v : I × Atom → ℂ, ∃ u : Atom × I → ℂ, right *ᵥ u = left *ᵥ v) := by
  have read := C.carriedAtomProbeChart_ownPassage_of_components a₀ finite W unitary σ permutes
    classes size positive sizes vacuum π wSupport
  exact ⟨read.1,read.2.1,read.2.2.1⟩

end SymPlGH.TwoSorted.NativeUniformCodeModel
