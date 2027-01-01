module

public import SymPlGH.Problem.Native.NativeFlatCodeAtoms

/-!
# The flat components of an individual native code
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.Core SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I : Type} [Fintype I] [DecidableEq I] {side : Bool}
  {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  {T : Matrix (I × I) (I × I) ℂ}

local notation "host" => neutralChannelWord side
local notation "pins" => physicalChannelNumbering colour

/-- The selected uniform atom and the supports and moduli of
all atoms on the original physical colour set. -/
structure NativeSplitCodeClasses (D : SplitExpectationModel I T) (root : Fin D.blockCount) where
  classes : Setoid I
  size : ℕ
  sizeLive : 0 < size
  sizes : ∀ i, (matrixAverageClass classes i).card = size
  average : D.codeAtom root = (matrixClassAverage classes).map Complex.ofReal
  count : D.blockCount = size
  diagonal : ∀ a i, D.codeAtom a i i = (size : ℂ)⁻¹
  outside : ∀ a i j, ¬ classes.r i j → D.codeAtom a i j = 0
  flat : ∀ a i j, classes.r i j → ‖D.codeAtom a i j‖ = (size : ℝ)⁻¹

/-- The actual transposed Choi turn places the commutant of
any chosen native split model on the same colour cut. -/
theorem exists_nativeSplitCommutantPlacement
    (member : T ∈ NativeAnchoredChannel.expectationFamily R host pins embed)
    (D : SplitExpectationModel I T)
    (complete : ∀ x, shoreSide x = side → x ∈ Set.range colour)
    (finite : (ResidueBoundaryGadget.rays R (operatorContour host host)).Finite) (inhabited : Nonempty I) :
    ∃ G : MarkedRectangularOperator R host host 0 0, ∃ s : P.field.K, s ≠ 0 ∧
      (G.table.submatrix pins pins).map embed = embed s • D.commutantChannel := by
  let turn := NativeAnchoredChannel.expectation_transpose member
  obtain ⟨c,positive,Q,hermitian,idempotent,_,read,placed⟩ :=
    turn.1.exists_nativeChoiProjection colour embed complete finite Tᵀ inhabited
  have code := D.commutantChannel_eq_of_transposedChoiProjection member.2.1
    Q hermitian idempotent (c : ℂ) (Complex.ofReal_ne_zero.mpr positive.ne') read
  rwa [code] at placed

/-- An induced partition of an averaging projection is read
from its nonzero entries. -/
theorem matrixClassAverage_map_entry {J : Type*} [Fintype J] (classes : Setoid J) {size : ℕ}
    (sizes : ∀ i, (matrixAverageClass classes i).card = size) (i j : J) :
    (Matrix.map (matrixClassAverage classes) Complex.ofReal) i j =
      if classes.r i j then (size : ℂ)⁻¹ else 0 := by
  classical
  change Complex.ofReal (matrixClassAverage classes i j) = _
  by_cases same : classes.r i j
  · rw [ite_eq_left same]
    simp only [matrixClassAverage,same,ite_true,sizes,Complex.ofReal_inv,Complex.ofReal_natCast]
  · rw [ite_eq_right same]
    simp only [matrixClassAverage,same,ite_false,Complex.ofReal_zero]

/-- Finite raw type on the original two- and four-port words
forces the same flat support calculus for an individual
expectation as for the common one. -/
theorem exists_nativeSplitCodeClasses [Nonempty I]
    (member : T ∈ NativeAnchoredChannel.expectationFamily R host pins embed)
    (D : SplitExpectationModel I T) (one : ∀ a, D.multiplicity a = 1)
    (uniformSize : ∀ a b, D.size a = D.size b) (root : Fin D.blockCount)
    (line : ∀ a, D.codeAtom a *ᵥ (1 : I → ℂ) = if a = root then 1 else 0)
    (typed : ∀ i, shoreSide (colour i) = side)
    (complete : ∀ x, shoreSide x = side → x ∈ Set.range colour)
    (finite : (ResidueBoundaryGadget.rays R (operatorContour host host)).Finite)
    (finiteBinary : (ResidueBoundaryGadget.rays R host).Finite) :
    Nonempty (NativeSplitCodeClasses D root) := by
  have placed := exists_nativeSplitCommutantPlacement member D complete finite ‹Nonempty I›
  obtain ⟨G,s,live,read⟩ := exists_nativeSplitUniformAtomPlacement D placed root one line typed complete
  have magnitude {i j k m : I} (first : D.codeAtom root i j ≠ 0) (second : D.codeAtom root k m ≠ 0) :
      ‖D.codeAtom root i j‖ = ‖D.codeAtom root k m‖ :=
    G.norm_eq_of_finite_binary_read finiteBinary embed pins (fun p => D.codeAtom root p.1 p.2)
      s live (fun p => read p.1 p.2) (i := (i,j)) (j := (k,m)) first second
  obtain ⟨classes,size,positive,sizes,_,average⟩ := exists_uniformClassAverage_of_commonModulus_projection _
    (D.codeAtom_hermitian root) ((D.codeAtom_mul root root).trans (ite_eq_left rfl))
    ((line root).trans (ite_eq_left rfl)) (fun _ _ _ _ => magnitude)
  obtain ⟨count,diagonal,outside,flat⟩ :=
    flatSplitCodeAtoms_of_uniformClassAverage member D one uniformSize root classes size positive sizes average finiteBinary
  exact ⟨⟨classes,size,positive,sizes,average,count,diagonal,outside,flat⟩⟩

end SymPlGH.TwoSorted
