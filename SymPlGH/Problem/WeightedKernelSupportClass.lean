module

public import SymPlGH.Problem.Flat.FlatProductSupportRead
public import SymPlGH.Problem.Flat.FlatSquareSupport
public import SymPlGH.Problem.Binary.BinaryFiniteType
public import SymPlGH.Problem.UniformNeutralQuotient

/-!
# The two odd-field tests on a selected support

A flat support indicator determines the proportional columns of
the supported Hadamard table. Restricting the weighted two-path to
one original representative per class removes the column phases.
For the series square of the four-cycle the same restriction
counts each middle class with its exact original multiplicity.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped Classical BigOperators Matrix

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Read both tests on the same actual support quotient. The
coefficients are evaluated at original columns of the supplied
Hadamard table. The width in the four-cycle square is the physical
size of every corresponding original column class. -/
theorem exists_weightedKernel_supportClass_torsionRatios
    (H : Matrix I I ℂ) (hadamard : H.IsHadamard) (T : Finset I) (active : T.Nonempty)
    (flat : let L := weightedHadamardKernel H (fun i => if i ∈ T then 1 else 0)
      ∀ i j k l, L i j ≠ 0 → L k l ≠ 0 → ‖L i j‖ = ‖L k l‖)
    (v : I → ℂ) (outside : ∀ i ∉ T, v i = 0)
    (first : let K := weightedHadamardKernel H v
      HasTorsionRatios (fun ij : I × I => K ij.1 ij.2))
    (second : let S := matrixSquaredModulus (weightedHadamardKernel H v)
      HasTorsionRatios (fun ij : I × I => (S * S) ij.1 ij.2)) :
    let C := ProportionalRowClass (selectedSupportColumns H T)
    ∃ (number : C ≃ T) (phase : I → ℂ),
      let classOf := number ∘ proportionalRowClassOf (selectedSupportColumns H T)
      let rep (a : T) := Quotient.out (number.symm a)
      let W : Matrix T T ℂ := fun i j => H i.val (rep j)
      let K := weightedHadamardKernel H v
      let B := weightedHadamardKernel W (fun i => v i.val)
      let S := matrixSquaredModulus K
      let Q := matrixSquaredModulus B
      let width := Fintype.card I / T.card
      (∀ i, ‖phase i‖ = 1) ∧
      (∀ i : T, ∀ j, H i.val j = W i (classOf j) * phase j) ∧
      Function.RightInverse rep classOf ∧ (∀ a, phase (rep a) = 1) ∧
      (∀ x : T, Nat.card {i // classOf i = x} = width) ∧ W.IsHadamard ∧
      (∀ i j, K i j = phase i * star (phase j) * B (classOf i) (classOf j)) ∧
      (∀ i j, (S * S) i j = (width : ℝ) * (Q * Q) (classOf i) (classOf j)) ∧
      HasTorsionRatios (fun ij : T × T => B ij.1 ij.2) ∧
      HasTorsionRatios (fun ij : T × T => (Q * Q) ij.1 ij.2) := by
  intro C
  let L := weightedHadamardKernel H (fun i => if i ∈ T then 1 else 0)
  let _ : Nonempty T := ⟨⟨active.choose,active.choose_spec⟩⟩
  let i₀ : T := Classical.choice inferInstance
  have mass : 0 < ∑ i : T, (1 : ℝ) := by
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
    exact Nat.cast_pos.mpr Fintype.card_pos
  have sat (i j : I) (live : weightedSupportPairing H T (fun _ => 1) i j ≠ 0) :
      ‖weightedSupportPairing H T (fun _ => 1) i j‖ = ∑ x : T, (1 : ℝ) := by
    have diag : ‖L i i‖ = (T.card : ℝ) := indicatorHadamardKernel_diagonal_norm H hadamard T i
    have meaningful : L i i ≠ 0 := by
      rw [← norm_ne_zero_iff,diag]
      exact Nat.cast_ne_zero.mpr active.card_ne_zero
    rw [← indicatorHadamardKernel_eq_supportPairing H T] at live ⊢
    rw [flat i j i i live meaningful,diag]
    simp
  obtain ⟨phase,number,phaseUnit,entry,_,classWidths,_,hW⟩ :=
    weightedSupport_hadamardClass_of_saturatedPairings H hadamard T (fun _ => 1)
      (fun _ => zero_lt_one) mass sat
  let oldClass := proportionalRowClassOf (selectedSupportColumns H T)
  let classOf := number ∘ oldClass
  let rep (a : T) := Quotient.out (number.symm a)
  let W : Matrix T T ℂ := fun i j => H i.val (rep j)
  let K := weightedHadamardKernel H v
  let B := weightedHadamardKernel W (fun i => v i.val)
  let S := matrixSquaredModulus K
  let Q := matrixSquaredModulus B
  let width := Fintype.card I / T.card
  have entryRead (i : T) (j : I) : H i.val j = W i (classOf j) * phase j := by
    change H i.val j = H i.val (Quotient.out (number.symm (number (oldClass j)))) * phase j
    rw [Equiv.symm_apply_apply]
    exact entry i j
  have repReads : Function.RightInverse rep classOf := by
    intro a
    change number (oldClass (Quotient.out (number.symm a))) = a
    exact (congrArg number (proportionalRowClassOf_out (selectedSupportColumns H T) (number.symm a))).trans
      (number.apply_symm_apply a)
  have phaseRep (a : T) : phase (rep a) = 1 := by
    have live : W i₀ a ≠ 0 := by
      intro zero
      have u := Unitary.mul_star_self_of_mem (hW.apply_mem i₀ a)
      change W i₀ a * star (W i₀ a) = 1 at u
      rw [zero,zero_mul] at u
      exact zero_ne_one u
    apply mul_left_cancel₀ live
    simpa only [repReads a,mul_one] using (entryRead i₀ (rep a)).symm
  have fibreWidth (a : T) : Nat.card {i // classOf i = a} = width := by
    let equiv := Equiv.subtypeEquivRight (fun _ : I => number.eq_symm_apply.symm)
      (p := fun i => classOf i = a) (q := fun i => oldClass i = number.symm a)
    exact (Nat.card_congr equiv).trans ((Nat.card_eq_fintype_card).trans (classWidths (number.symm a)))
  have widthPos : 0 < width := by
    rw [← fibreWidth i₀]
    exact Nat.card_pos_iff.mpr ⟨⟨⟨rep i₀,repReads i₀⟩⟩,Finite.of_fintype _⟩
  have kernelRead (i j : I) : K i j = phase i * star (phase j) * B (classOf i) (classOf j) := by
    dsimp only [K,B]
    rw [weightedHadamardKernel_apply H v,weightedHadamardKernel_apply W]
    let f (x : I) := v x * (H x i * star (H x j))
    have filter :
        (∑ x : I, f x) = ∑ x : T, f x.val := by
      rw [← Finset.sum_subtype T (fun _ => Iff.rfl) f]
      exact (Finset.sum_subset (Finset.subset_univ T) (fun x _ absent => by
        simp only [f,outside x absent,zero_mul])).symm
    change (∑ x : I, f x) = _
    rw [filter,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    dsimp only [f]
    rw [entryRead x i,entryRead x j,star_mul]
    ring
  have modulusRead : S = Q.submatrix classOf classOf := by
    ext i j
    change ‖K i j‖ ^ 2 = ‖B (classOf i) (classOf j)‖ ^ 2
    rw [kernelRead,norm_mul,norm_mul,norm_star,phaseUnit,phaseUnit,one_mul,one_mul]
  have squareRead (i j : I) :
      (S * S) i j = (width : ℝ) * (Q * Q) (classOf i) (classOf j) := by
    rw [modulusRead]
    exact mul_uniformTwinPullback_apply classOf width fibreWidth Q Q i j
  have kernelRep (a b : T) : K (rep a) (rep b) = B a b := by
    rw [kernelRead,phaseRep,phaseRep,star_one,one_mul,one_mul,repReads,repReads]
  have squareRep (a b : T) : (S * S) (rep a) (rep b) = (width : ℝ) * (Q * Q) a b := by
    rw [squareRead,repReads,repReads]
  refine ⟨number,phase,phaseUnit,entryRead,repReads,phaseRep,fibreWidth,hW,kernelRead,squareRead,?_,?_⟩
  · intro a b ha hb
    have h := first (rep a.1,rep a.2) (rep b.1,rep b.2)
      (fun hz => ha ((kernelRep a.1 a.2).symm.trans hz))
      (fun hz => hb ((kernelRep b.1 b.2).symm.trans hz))
    change IsOfFinOrder (K (rep a.1) (rep a.2) / K (rep b.1) (rep b.2)) at h
    rw [kernelRep,kernelRep] at h
    exact h
  · intro a b ha hb
    have nonzero : (width : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr widthPos.ne'
    have h := second (rep a.1,rep a.2) (rep b.1,rep b.2)
      (by
        change (S * S) (rep a.1) (rep a.2) ≠ 0
        rw [squareRep]
        exact mul_ne_zero nonzero ha)
      (by
        change (S * S) (rep b.1) (rep b.2) ≠ 0
        rw [squareRep]
        exact mul_ne_zero nonzero hb)
    change IsOfFinOrder ((S * S) (rep a.1) (rep a.2) / (S * S) (rep b.1) (rep b.2)) at h
    rw [squareRep,squareRep,mul_div_mul_left _ _ nonzero] at h
    exact h

end SymPlGH.TwoSorted
