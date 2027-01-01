module

public import SymPlGH.Problem.Native.NativeOrdinaryWordPlacement
public import SymPlGH.Problem.Marked.MarkedExactAdjacentCut

@[expose] public section

attribute [local simp] Function.swap

/-!
# Reduced Gram of an adjacent native ordinary cut

The supported product chart identifies the exact coefficient array
at an ordered cut. The native reflected sewing then supplies its
normalized adjacent Gram.
-/

noncomputable section

namespace SymPlGH.TwoSorted

open Matrix SymPlGH
open scoped Classical BigOperators

variable {l r b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {D : FramedProductData P R} {S C K : Type} {Code : S → Type}
  {shore : S → Bool} {coordinates : ∀ s, Code s ↪ C}
  {chart : ∀ s, Matrix (Fin 1 → Fin l ⊕ Fin r) (Code s) ℂ}
  [Fintype C] [Field K] {embed : K →+* ℂ} {conjugate : K →+* K}

omit [Fintype C] in
private theorem ordinaryCutPairCoordinates_range (s t : S) (pair : Fin 2 → C) :
    pair ∈ Set.range (FramedProductData.ordinaryCutPairCoordinates coordinates s t) ↔
      pair 0 ∈ Set.range (coordinates s) ∧ pair 1 ∈ Set.range (coordinates t) := by
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨Set.mem_range_self p.1,Set.mem_range_self p.2⟩
  · rintro ⟨⟨i,hi⟩,⟨j,hj⟩⟩
    refine ⟨(i,j),?_⟩
    funext k
    fin_cases k
    · exact hi
    · exact hj

omit [Fintype C] in
private theorem ordinaryAmbientWordChart_on_pair (s t : S) (pins : Fin 2 → Fin l ⊕ Fin r)
    (colours : Code s × Code t) :
    ordinaryAmbientWordChart coordinates chart (Fin.append (fun _ : Fin 1 => s) (fun _ : Fin 1 => t)) pins
      (FramedProductData.ordinaryCutPairCoordinates coordinates s t colours) =
      adjacentCodeInclusion (chart s) (chart t) pins colours := by
  unfold ordinaryAmbientWordChart
  rw [Matrix.of_apply,Fin.prod_univ_two]
  change ordinaryAmbientSiteChart (coordinates s) (chart s) (pins 0) (coordinates s colours.1) *
    ordinaryAmbientSiteChart (coordinates t) (chart t) (pins 1) (coordinates t colours.2) = _
  rw [ordinaryAmbientSiteChart_on,ordinaryAmbientSiteChart_on]
  rfl

/-- The read of an actual mixed adjacent cut uses exactly the two
retained code coordinates and the product of the discarded sites. -/
private theorem ambientOrdinaryWordRead_adjacent_matrix [∀ s, Fintype (Code s)]
    (s t : S) (word : Fin b → S) (f : (Fin (2+b) → C) → K)
    (support : OrdinaryWordSupported coordinates
      (Fin.append (Fin.append (fun _ : Fin 1 => s) (fun _ : Fin 1 => t)) word) f)
    (real : ∀ s pins i, star (chart s pins i) = chart s pins i)
    (out : Fin 2 → Fin l ⊕ Fin r) (input : Fin b → Fin l ⊕ Fin r) :
    let retained := Fin.append (fun _ : Fin 1 => s) (fun _ : Fin 1 => t)
    let cols := FramedProductData.ordinaryCutPairCoordinates coordinates s t
    let rows := ordinaryWordCoordinates coordinates word
    let values := (((initialBoundaryArray f).submatrix rows cols).map embed)ᵀ
    ambientOrdinaryWordRead coordinates chart embed (Fin.append retained word) f (Fin.append out input) =
      (adjacentCodeInclusion (chart s) (chart t) * values * (ordinaryWordChart chart word)ᴴ) out input := by
  let retained := Fin.append (fun _ : Fin 1 => s) (fun _ : Fin 1 => t)
  let cols := FramedProductData.ordinaryCutPairCoordinates coordinates s t
  let rows := ordinaryWordCoordinates coordinates word
  let indices := cols.prodMap rows
  let values := (((initialBoundaryArray f).submatrix rows cols).map embed)ᵀ
  dsimp only
  rw [ambientOrdinaryWordRead_append]
  let term (z : (Fin 2 → C) × (Fin b → C)) :=
    ordinaryAmbientWordChart coordinates chart retained out z.1 *
      ordinaryAmbientWordChart coordinates chart word input z.2 * embed (f (Fin.append z.1 z.2))
  let image := (Finset.univ : Finset ((Code s × Code t) × OrdinaryWordColours Code word)).map indices
  have restrict : (∑ z ∈ image, term z) = ∑ z, term z := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro z _ outside
    have missing : Fin.append z.1 z.2 ∉ Set.range (ordinaryWordCoordinates coordinates (Fin.append retained word)) := by
      intro present
      obtain ⟨left,right⟩ := (mem_range_ordinaryWordCoordinates_append coordinates retained word _ _).mp present
      have pair := (mem_range_ordinaryWordCoordinates coordinates retained z.1).mp left
      obtain ⟨ac,hac⟩ := (ordinaryCutPairCoordinates_range (coordinates := coordinates) s t z.1).mpr
        ⟨pair 0,pair 1⟩
      obtain ⟨bc,hbc⟩ := right
      exact outside (Finset.mem_map.mpr ⟨(ac,bc),Finset.mem_univ _,Prod.ext hac hbc⟩)
    simp only [term,support _ missing,map_zero,mul_zero]
  change (∑ z, term z) = (adjacentCodeInclusion (chart s) (chart t) * values *
    (ordinaryWordChart chart word)ᴴ) out input
  rw [← restrict,Finset.sum_map,Fintype.sum_prod_type,Finset.sum_comm,Matrix.mul_apply]
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  change ordinaryAmbientWordChart coordinates chart retained out (cols x) *
    ordinaryAmbientWordChart coordinates chart word input (rows y) * embed (f (Fin.append (cols x) (rows y))) =
    adjacentCodeInclusion (chart s) (chart t) out x * embed (f (Fin.append (cols x) (rows y))) *
     star (ordinaryWordChart chart word input y)
  rw [ordinaryAmbientWordChart_on_pair,ordinaryAmbientWordChart_on,ordinaryWordChart_real chart real]
  ring

namespace NativeOrdinaryWordPlacement

/-- An actual neutral product-chart placement supplies its normalized
Gram at the initial pair. The original discarded chart is used with
the orientation dictated by the cut. -/
theorem initialPairGram_mem [∀ s, Fintype (Code s)]
    (compatible : ∀ z, embed (conjugate z) = star (embed z))
    (real : ∀ s pins i, star (chart s pins i) = chart s pins i)
    (unit : ∀ s, (chart s)ᴴ * chart s = 1)
    (period : ℕ) (positive : 0 < period) (periodic : ∀ x y, D.presentation.block x y ^ period = 1)
    (s t : S) (word : Fin b → S) (f : (Fin (2+b) → C) → K)
    (source : NativeOrdinaryWordPlacement D shore coordinates chart embed
      (Fin.append (Fin.append (fun _ : Fin 1 => s) (fun _ : Fin 1 => t)) word) f) :
    normalizedOrdinaryReducedGram conjugate (initialBoundaryArray f) ∈
      D.ordinaryTypedAdjacentGrams shore chart embed (fun s => coordinates s) := by
  let retained := Fin.append (fun _ : Fin 1 => s) (fun _ : Fin 1 => t)
  let cols := FramedProductData.ordinaryCutPairCoordinates coordinates s t
  let rows := ordinaryWordCoordinates coordinates word
  let reversed : (Fin b → Fin l ⊕ Fin r) ≃ (Fin b → Fin l ⊕ Fin r) := Fin.revPerm.arrowCongr (Equiv.refl _)
  let right := (ordinaryWordChart chart word).submatrix reversed id
  have sameGram : rightᴴ * right = (ordinaryWordChart chart word)ᴴ * ordinaryWordChart chart word := by
    ext x y
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.submatrix_apply,right,id_eq]
    exact reversed.sum_comp (fun q => star (ordinaryWordChart chart word q x) * ordinaryWordChart chart word q y)
  have rightUnit : rightᴴ * right =
      (@Matrix.one (OrdinaryWordColours Code word) ℂ (Classical.decEq _) _ _).one :=
    sameGram.trans ((ordinaryWordChart_isometry chart unit word).trans
      (congrArg (fun dec => (@Matrix.one (OrdinaryWordColours Code word) ℂ dec _ _).one) (Subsingleton.elim _ _)))
  have columnSupport (a : Fin b → C) (p : Fin 2 → C) (outside : p ∉ Set.range cols) :
      initialBoundaryArray f a p = 0 := by
    apply source.supported
    intro present
    have atPair := (mem_range_ordinaryWordCoordinates_append coordinates retained word _ _).mp present
    have each := (mem_range_ordinaryWordCoordinates coordinates retained p).mp atPair.1
    exact outside ((ordinaryCutPairCoordinates_range s t p).mpr ⟨each 0,each 1⟩)
  have rowSupport (a : Fin b → C) (outside : a ∉ Set.range rows) (p : Fin 2 → C) :
      initialBoundaryArray f a p = 0 := by
    apply source.supported
    intro present
    exact outside ((mem_range_ordinaryWordCoordinates_append coordinates retained word _ _).mp present).2
  have tags : shore ∘ Fin.append retained word =
      Fin.append (MarkedRectangularOperator.mixedChannelWord (shore s) (shore t)) (shore ∘ word) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Function.comp_apply,Fin.append_left,retained]
      fin_cases j <;> rfl
    · simp only [Function.comp_apply,Fin.append_right]
  let G := tags ▸ source.gadget
  have neutral := source.gadget.hasNeutralPorts_castWord source.neutral tags
  refine D.normalizedPlacedAdjacentCut_mem shore chart embed conjugate compatible real unit
    coordinates s t rows (initialBoundaryArray f) columnSupport rowSupport G neutral right rightUnit
    source.scale source.live ?_ period positive periodic
  dsimp only
  ext out input
  have read := G.table_openNeutralTensor neutral out (input ∘ Fin.rev)
  have twice : (input ∘ Fin.rev) ∘ Fin.rev = input := by
    funext i
    simp only [Function.comp_apply,Fin.rev_rev]
  rw [twice] at read
  rw [Matrix.map_apply,read,ResidueBoundaryGadget.castMarkedWord_tensor,source.read,
    ambientOrdinaryWordRead_adjacent_matrix s t word f source.supported real,
    Matrix.smul_apply,smul_eq_mul]
  congr 1

end NativeOrdinaryWordPlacement
end SymPlGH.TwoSorted
