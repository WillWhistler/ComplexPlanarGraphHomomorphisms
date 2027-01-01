module

public import SymPlGH.Problem.ChargedSectionLocalBlockFrame
public import SymPlGH.Problem.Odd.OddFieldBlockActions
public import SymPlGH.Problem.WeightedKernelSupportClass

/-!
# Local raw type of a block of the charged odd field

Both torsion tests, the normalized block and its local tensor
frame come from the same word in the physical section. The local
graph is paid by inserting the original two-bundle strip on
each of its abstract block edges.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH
open scoped Classical BigOperators Matrix

variable {q : ℕ} {P : Presentation q q} (R : ResiduePalette P)

set_option Elab.async false in
/-- A nonconstant odd-prime field gives normalized even blocks over
the original section field, with finite anchored local rays. The
same original charged word supplies both tests and the inserted
two-bundle strips. -/
theorem exists_anchoredLocalBlocks_of_chargedOddField_withActions
    (embed : P.field.K →+* ℂ) (t p : ℕ) (prime : p.Prime) (odd : Odd p)
    (hadamard : Matrix.IsHadamard (fun i j => embed (P.block j i) : Matrix (Fin q) (Fin q) ℂ))
    (coreRoots : ∀ i j, embed (P.block i j) ^ (2 ^ t : ℕ) = 1)
    (period : ℕ) (wide : 2 ≤ period) (leftPeriod : R.leftOrder ∣ period) (rightPeriod : R.rightOrder ∣ period)
    (periodic : ∀ i j, embed (P.block i j) ^ period = 1)
    (word : List (Fin P.rightFields.length))
    (neutral : (word.map R.right_grade).sum ≡ 0 [MOD R.rightOrder])
    (rootOrZero : ∀ k j, P.rightFields.get k j = 0 ∨ P.rightFields.get k j ^ period = 1)
    (w : Fin q → ℂ) (scale : ℂ) (live : scale ≠ 0)
    (source : ∀ j, embed (gradedProductTable P.rightFields word j) = scale * w j)
    (T : Finset (Fin q)) (active : T.Nonempty) (outside : ∀ i ∉ T, w i = 0)
    (weightRoot : ∀ i : T, w i.val ^ p = 1) (variation : ∃ i j : T, w i.val ≠ w j.val)
    (flat : let H : Matrix (Fin q) (Fin q) ℂ := fun i j => embed (P.block j i)
      let L := weightedHadamardKernel H (fun i => if i ∈ T then 1 else 0)
      ∀ i j k l, L i j ≠ 0 → L k l ≠ 0 → ‖L i j‖ = ‖L k l‖)
    (degree : ℕ) (grade : R.leftOrder ∣ degree) (phasePeriod : (2 ^ t : ℕ) ∣ degree)
    (finite : (ResidueBoundaryGadget.rays R (fun _ : Fin 2 => false)).Finite) :
    let H : Matrix (Fin q) (Fin q) ℂ := fun i j => embed (P.block j i)
    let Classes := ProportionalRowClass (selectedSupportColumns H T)
    ∃ (number : Classes ≃ T) (site : T) (B : Finset T) (A : Matrix B B P.field.K),
      let rep (j : T) := Quotient.out (number.symm j)
      let W : Matrix T T ℂ := fun i j => H i.val (rep j)
      let v (i : T) := w i.val
      let K := weightedHadamardKernel W v
      B = matrixRowSupport K site ∧ 0 < B.card ∧ Even B.card ∧
      (∀ x y, embed (A x y) = K x.val y.val / ∑ j, v j) ∧
      Matrix.IsHadamard (fun x y => embed (A x y) : Matrix B B ℂ) ∧
      (∀ x, A x x = 1) ∧ (∀ x y, A x y ^ (2 ^ t * p : ℕ) = 1) ∧
      OddFieldBlockActions (fun x y => embed (A x y) : Matrix B B ℂ) (2 ^ t) p ∧
      ∀ {n : ℕ} (boundary : Fin n → Bool), (ResidueBoundaryGadget.rays R (fun _ : Fin n => false)).Finite →
        (projectiveRay P.field.K '' anchoredLocalBlockTensors A degree boundary).Finite := by
  intro H Classes
  let whole := weightedHadamardKernel H w
  have tests := weightedKernel_and_cycleSquare_torsionRatios R embed period wide leftPeriod rightPeriod
    periodic word neutral rootOrZero w scale live source finite
  have wholeRead :
      whole = fun x y => ∑ b, w b * (embed (P.block x b) * star (embed (P.block y b))) := by
    ext x y
    exact weightedHadamardKernel_apply H w x y
  have firstWhole : HasTorsionRatios (fun ij : Fin q × Fin q => whole ij.1 ij.2) := by
    rw [wholeRead]
    exact tests.1
  have secondWhole : HasTorsionRatios (fun ij : Fin q × Fin q =>
      (matrixSquaredModulus whole * matrixSquaredModulus whole) ij.1 ij.2) := by
    rw [wholeRead]
    exact tests.2
  have charts := exists_weightedKernel_supportClass_torsionRatios H hadamard T active flat w outside firstWhole secondWhole
  let number : Classes ≃ T := charts.choose
  let phase : Fin q → ℂ := charts.choose_spec.choose
  have readsChart := charts.choose_spec.choose_spec
  dsimp only at readsChart
  rcases readsChart with ⟨unit,phaseEntries,repRead,phaseOne,widths,hW,blowup,_,first,square⟩
  let rep (j : T) := Quotient.out (number.symm j)
  let classOf := number ∘ proportionalRowClassOf (selectedSupportColumns H T)
  let W : Matrix T T ℂ := fun i j => H i.val (rep j)
  let v (i : T) := w i.val
  let K := weightedHadamardKernel W v
  let block (j : T) := matrixRowSupport K j
  let sum := ∑ i, v i
  let M : Matrix T T ℂ := fun i j => K i j / sum
  have Hroots (i j : Fin q) : H i j ^ (2 ^ t : ℕ) = 1 := coreRoots j i
  have Wroots (i j : T) : W i j ^ (2 ^ t : ℕ) = 1 := Hroots i.val (rep j)
  obtain ⟨k,positive,even,nonzero,card,blocks,normed⟩ :=
    oddWeightedKernel_columnBlocks_of_complex W hW t p prime odd Wroots v weightRoot variation first square
  let a₀ : T := ⟨active.choose,active.choose_spec⟩
  have phaseRoots (i : Fin q) : phase i ^ (2 ^ t : ℕ) = 1 := by
    have same := congrArg (· ^ (2 ^ t : ℕ)) (phaseEntries a₀ i)
    rw [Hroots,mul_pow,Wroots,one_mul] at same
    exact same.symm
  have diagonal (i : T) : M i i = 1 := by
    change weightedHadamardKernel W v i i / sum = 1
    rw [weightedHadamardKernel_diagonal W hW v,div_self nonzero]
  have separate (i j : T) (different : block i ≠ block j) : M i j = 0 := by
    have zero : K i j = 0 := Classical.byContradiction (fun h => different ((blocks i j).mp h))
    change K i j / sum = 0
    rw [zero,zero_div]
  have complement : 1+(period-1) = period := by omega
  have centre : (word.map R.right_grade).sum ≡ 1+(period-1) [MOD R.rightOrder] := by
    rw [complement]
    exact neutral.trans rightPeriod.modEq_zero_nat.symm
  let G := chargedMarkedPath R 1 (period-1) word centre
  have read (i j : Fin q) : embed (G.tensor ![.inl i,.inl j]) =
      (scale*sum) * (phase i * M (classOf i) (classOf j) * (phase j)⁻¹) := by
    have actual := chargedMarkedPath_weightedKernel_read R embed period wide periodic word centre w
      scale source i j
    have localRead : whole i j = phase i * star (phase j) * K (classOf i) (classOf j) := blowup i j
    calc
      _ = scale * whole i j :=
        actual.trans (congrArg (scale * ·) (congrFun (congrFun wholeRead i) j)).symm
      _ = _ := by
        rw [localRead,Complex.star_def,← Complex.inv_eq_conj (unit j)]
        dsimp only [M]
        have sumLive : sum ≠ 0 := nonzero
        field_simp [sumLive]
        ring
  have widthLive : ((Fintype.card (Fin q) / T.card : ℕ) : P.field.K) ≠ 0 := by
    let : CharZero P.field.K := P.field.charZero
    apply Nat.cast_ne_zero.mpr
    rw [← widths a₀, Nat.card_eq_fintype_card]
    let : Nonempty {i // classOf i = a₀} := ⟨⟨rep a₀,repRead a₀⟩⟩
    exact Fintype.card_ne_zero
  let i := a₀
  let Site := {j : T // block j = block i}
  let B := matrixRowSupport K i
  have same (j : T) : block j = block i ↔ j ∈ B := by
    simp only [B,matrixRowSupport,Finset.mem_filter,Finset.mem_univ,true_and]
    exact eq_comm.trans (blocks i j).symm
  let identify : Site ≃ B := Equiv.subtypeEquivRight same
  obtain ⟨localA,entries,frame⟩ := G.exists_finite_anchoredLocalBlockRays_of_complexStrip
    (chargedMarkedPath_unmarked R 1 (period-1) word centre) embed M a₀ diagonal classOf rep repRead
    phase phaseOne (scale*sum) (mul_ne_zero live nonzero) read (2^t) phaseRoots _ widthLive
    widths block (block i)
    separate identify degree grade phasePeriod
  have localRead (x y : B) : embed (localA x y) = normalizedWeightedKernelClass W v B x y :=
    entries x y
  have reads : (fun x y => embed (localA x y) : Matrix B B ℂ) =
      normalizedWeightedKernelClass W v B :=
    funext fun x => funext (localRead x)
  have hadLocal : Matrix.IsHadamard (fun x y => embed (localA x y) : Matrix B B ℂ) :=
    reads.symm ▸ (normed i).1
  have size : B.card = k := card i
  let : Nonempty T := ⟨a₀⟩
  have closed (x y : T) (hx : x ∈ B) (hy : y ∉ B) : K x y = 0 := by
    by_contra liveCell
    exact hy ((same y).mp (((blocks x y).mp liveCell).symm.trans ((same x).mpr hx)))
  have action := oddFieldBlockActions_of_complexKernel W hW t p prime odd Wroots v weightRoot B
    closed nonzero (normed i).2.2
  have literalAction : OddFieldBlockActions (fun x y => embed (localA x y) : Matrix B B ℂ) (2 ^ t) p :=
    reads.symm ▸ action
  refine ⟨number,i,B,localA,rfl,size.symm ▸ positive,size.symm ▸ even,localRead,hadLocal,?_,?_,literalAction,?_⟩
  · intro x
    apply embed.injective
    rw [localRead,(normed i).2.1,map_one]
  · intro x y
    apply embed.injective
    rw [map_pow,localRead,(normed i).2.2,map_one]
  · intro n boundary full
    exact frame boundary full

end SymPlGH.TwoSorted
