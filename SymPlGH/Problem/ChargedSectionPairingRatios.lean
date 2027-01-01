module

public import SymPlGH.Problem.ChargedSectionTwoPath
public import SymPlGH.Problem.Native.NativeMarkedFourCycleGram
public import SymPlGH.Problem.Native.NativeNeutralReturnNumbering
public import SymPlGH.Problem.Native.NativeCodeUniformAtomRead
public import SymPlGH.Problem.Odd.OddDerivativeCubeSignedWords
public import SymPlGH.Problem.Odd.OddFieldKernelBlocks

/-!
# The two physical tests of an odd section field

One charged path measures the phased table. Its companion uses the
conjugate word and complementary bundles. The two-path cycle closes
both charges, so two copies can be joined in the same direction.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH
open scoped Classical BigOperators Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

/-- Parallel powers compare exact nonzero entries of a binary on
the same actual marked boundary, including charged boundaries. -/
theorem ResidueBoundaryGadget.hasTorsionRatios_of_finite_binary
    {word : Fin 2 → Bool} (G : ResidueBoundaryGadget R word)
    (finite : (rays R word).Finite) {I : Type*} (pins : I → Fin 2 → Fin l ⊕ Fin r) :
    HasTorsionRatios (G.tensor ∘ pins) := by
  intro i j live other
  choose powers table using G.exists_tensor_power
  let family := Set.range (fun n => (powers n).tensor)
  have frame : (projectiveRay P.field.K '' family).Finite :=
    finite_linearRead_rays powers (LinearMap.id (R := P.field.K)) finite
  exact isOfFinOrder_iff_pow_eq_one.mpr
    (finite_power_tables_nonzero_entry_ratio_has_finite_order
      family frame G.tensor id 1 Nat.one_pos (fun n => (powers n).tensor) (fun n => ⟨n,rfl⟩)
      (fun n p => by simpa only [id_eq,mul_one] using table n p) live other)

private theorem scaled_embedding_hasTorsionRatios {I K : Type*} [Field K]
    (e : K →+* ℂ) (source : I → K) (coeff : I → ℂ) (scale : ℂ) (live : scale ≠ 0)
    (read : ∀ i, e (source i) = scale * coeff i) (torsion : HasTorsionRatios source) :
    HasTorsionRatios coeff := by
  intro i j hi hj
  have srcLive (i : I) (h : coeff i ≠ 0) : source i ≠ 0 :=
    (map_ne_zero e).mp (show e (source i) ≠ 0 by rw [read]; exact mul_ne_zero live h)
  obtain ⟨n,positive,power⟩ := isOfFinOrder_iff_pow_eq_one.mp (torsion i j (srcLive i hi) (srcLive j hj))
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n,positive,?_⟩
  have eq : e (source i / source j) = coeff i / coeff j := by
    rw [map_div₀,read,read,mul_div_mul_left _ _ live]
  rw [← eq,← map_pow,power,map_one]

/-- The original field has torsion ratios in both of the tests used
for the odd-prime weighted Hadamard block. -/
theorem weightedKernel_and_cycleSquare_torsionRatios
    (R : ResiduePalette P) (embed : P.field.K →+* ℂ)
    (period : ℕ) (wide : 2 ≤ period)
    (leftPeriod : R.leftOrder ∣ period) (rightPeriod : R.rightOrder ∣ period)
    (edgeRoots : ∀ i j, embed (P.block i j) ^ period = 1)
    (word : List (Fin P.rightFields.length))
    (neutral : (word.map R.right_grade).sum ≡ 0 [MOD R.rightOrder])
    (rootOrZero : ∀ k j, P.rightFields.get k j = 0 ∨ P.rightFields.get k j ^ period = 1)
    (w : Fin r → ℂ) (scale : ℂ) (nonzero : scale ≠ 0)
    (wordRead : ∀ j, embed (gradedProductTable P.rightFields word j) = scale * w j)
    (finite : (ResidueBoundaryGadget.rays R (fun _ : Fin 2 => false)).Finite) :
    let T : Matrix (Fin l) (Fin l) ℂ := fun x y =>
      ∑ j, w j * (embed (P.block x j) * star (embed (P.block y j)))
    let S := matrixSquaredModulus T
    HasTorsionRatios (fun ij : Fin l × Fin l => T ij.1 ij.2) ∧
      HasTorsionRatios (fun ij : Fin l × Fin l => (S*S) ij.1 ij.2) := by
  intro T S
  have positive : 0 < period := by omega
  have degree : 1 + (period-1) = period := by omega
  have degree' : period-1+1 = period := by omega
  let neg := repeatMarkWord word (period-1)
  obtain ⟨negGrade,negRead⟩ :=
    DerivativeCube.Tied.rightWord_conjugateRepeat R embed period wide rightPeriod rootOrZero word
  have neutralNeg : (neg.map R.right_grade).sum ≡ 0 [MOD R.rightOrder] := by
    simpa only [Nat.add_zero] using
      ((neutral.add_left (neg.map R.right_grade).sum).symm.trans negGrade)
  have left : R.leftOrder ∣ 1+(period-1) := degree.symm ▸ leftPeriod
  have right : R.leftOrder ∣ period-1+1 := degree'.symm ▸ leftPeriod
  have first : (word.map R.right_grade).sum ≡ 1+(period-1) [MOD R.rightOrder] :=
    neutral.trans (degree.symm ▸ rightPeriod.modEq_zero_nat.symm)
  have second : (neg.map R.right_grade).sum ≡ period-1+1 [MOD R.rightOrder] :=
    neutralNeg.trans (degree'.symm ▸ rightPeriod.modEq_zero_nat.symm)
  let G := chargedMarkedPath R 1 (period-1) word first
  let W := nativeMarkedFourCycle R 1 (period-1) (period-1) 1 word neg first second left right
  let pins (xy : Fin l × Fin l) : Fin 2 → Fin l ⊕ Fin r := ![.inl xy.1,.inl xy.2]
  let path := markedPathRead embed 1 (period-1) word
  have reads (x y : Fin l) : path x y = scale * T x y := by
    change (∑ j, embed (P.block x j) ^ 1 * embed (gradedProductTable P.rightFields word j) *
        embed (P.block y j) ^ (period-1)) = _
    change _ = scale * ∑ j, w j * (embed (P.block x j) * star (embed (P.block y j)))
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [wordRead,power_eq_star_power_of_complement positive (edgeRoots y j) degree,pow_one,pow_one]
    ring
  have actual (ij : Fin l × Fin l) : embed (G.tensor (pins ij)) = scale * T ij.1 ij.2 := by
    change embed ((chargedMarkedPath R 1 (period-1) word first).tensor ![.inl ij.1,.inl ij.2]) = _
    rw [chargedMarkedPath_tensor]
    exact (by simp only [map_sum,map_mul,map_pow,path,markedPathRead] :
      embed (∑ j : Fin r, P.block ij.1 j ^ 1 * gradedProductTable P.rightFields word j *
        P.block ij.2 j ^ (period-1)) = path ij.1 ij.2).trans (reads ij.1 ij.2)
  have firstTest := scaled_embedding_hasTorsionRatios embed (G.tensor ∘ pins) (fun ij => T ij.1 ij.2)
    scale nonzero actual (G.hasTorsionRatios_of_finite_binary finite pins)
  let mass := scale * star scale
  have mass_live : mass ≠ 0 := mul_ne_zero nonzero (star_ne_zero.mpr nonzero)
  let Q := S.map Complex.ofRealHom
  have Wread : W.table.map embed = mass • Q := by
    have read := nativeMarkedFourCycle_map_eq_squaredModulus R embed 1 (period-1) (period-1) 1
      word neg first second left right period positive degree degree' edgeRoots negRead
    change W.table.map embed = fun x y => path x y * star (path x y) at read
    rw [read]
    ext i j
    change path i j * star (path i j) = mass * ((‖T i j‖ ^ 2 : ℝ) : ℂ)
    have norm_square : ((‖T i j‖ ^ 2 : ℝ) : ℂ) = T i j * star (T i j) := by
      rw [Complex.ofReal_pow,Complex.star_def,Complex.mul_conj']
    rw [norm_square,reads,star_mul]
    dsimp only [mass]
    ring
  let C := (W.series W).asOrderedBoundary
  have square : (W.series W).table.map embed = (mass*mass) • (S*S).map Complex.ofRealHom := by
    rw [NativeNeutralReturn.table_series_row,Matrix.map_mul,Wread,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    rw [Matrix.map_mul]
  have actualSquare (ij : Fin l × Fin l) : embed (C.tensor (pins ij)) = (mass*mass) * (S*S) ij.1 ij.2 := by
    change embed ((W.series W).asOrderedBoundary.tensor ![.inl ij.1,.inl ij.2]) = _
    rw [show (W.series W).asOrderedBoundary.tensor ![.inl ij.1,.inl ij.2] = (W.series W).table ij.1 ij.2
      from (W.series W).asOrderedBoundary_tensor ij.1 ij.2]
    exact congrFun (congrFun square ij.1) ij.2
  have secondTest := scaled_embedding_hasTorsionRatios embed (C.tensor ∘ pins)
    (fun ij => Complex.ofRealHom ((S*S) ij.1 ij.2)) (mass*mass)
    (mul_ne_zero mass_live mass_live) actualSquare (C.hasTorsionRatios_of_finite_binary finite pins)
  refine ⟨firstTest,fun ij kl h₁ h₂ => ?_⟩
  obtain ⟨n,np,equal⟩ := isOfFinOrder_iff_pow_eq_one.mp
    (secondTest ij kl ((map_ne_zero Complex.ofRealHom).mpr h₁) ((map_ne_zero Complex.ofRealHom).mpr h₂))
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n,np,Complex.ofRealHom.injective ?_⟩
  rw [map_pow,map_div₀,map_one]
  exact equal

end SymPlGH.TwoSorted
