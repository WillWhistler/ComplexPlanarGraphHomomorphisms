module

public import SymPlGH.Problem.Marked.MarkedExactAdjacentCut
public import SymPlGH.Problem.Marked.MarkedNextReflectedCut
public import SymPlGH.Problem.ReflectedPairCutChart

/-!
# The next Gram of a reflected native prefix

Two states using the same prefix and tail chart supply the next
ordered cap. In the common real site chart its normalized Gram
comes from one actual reflected sewing and the native
COPY closures.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FramedProductData

open Matrix SymPlGH
open scoped Classical BigOperators

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  (D : FramedProductData P R) {head : Fin a → Bool} {tail : Fin b → Bool}
  {S : Type} {Code : S → Type} [∀ s, Fintype (Code s)]
  (shore : S → Bool) (chart : ∀ s, Matrix (Fin 1 → Fin l ⊕ Fin r) (Code s) ℂ)
  {C A H Z K : Type} [Fintype C] [Fintype A] [Fintype H] [Fintype Z] [Field K]
  (embed : K →+* ℂ) (conjugate : K →+* K)

private theorem reverseDiscardWord {X : Type} (x y : Fin b → X) :
    (Fin.append y (x ∘ Fin.rev)) ∘ Fin.rev = Fin.append x (y ∘ Fin.rev) := by
  rw [Fin.append_comp_rev]
  have same : (x ∘ Fin.rev) ∘ Fin.rev = x := by
    funext i
    simp only [Function.comp_apply,Fin.rev_rev]
  rw [same]
  rfl

/-- The next exact Gram belongs to the typed ordinary bank if the
two original states read through the same class charts. The chart
of the discarded tail may be complex. The exact field support and
identification of the abstract closed prefix factor are retained. -/
theorem normalizedNextMarkedReflectedCapGram_mem
    (compatible : ∀ z, embed (conjugate z) = star (embed z))
    (real : ∀ s pins j, star (chart s pins j) = chart s pins j)
    (unit : ∀ s, (chart s)ᴴ * chart s = 1)
    (coordinates : ∀ s, Code s ↪ C) (s : S)
    (discardCoordinates : (Z × Z) ↪ A) (U : Matrix A (Fin 2 → C) K)
    (columnSupport : ∀ a p, p ∉ Set.range (ordinaryCutPairCoordinates coordinates s s) → U a p = 0)
    (rowSupport : ∀ a ∉ Set.range discardCoordinates, ∀ p, U a p = 0)
    (prefixChart : Matrix (Fin a → Fin l ⊕ Fin r) H ℂ) (prefixUnit : prefixChartᴴ * prefixChart = 1)
    (tailChart : Matrix (Fin b → Fin l ⊕ Fin r) Z ℂ) (tailUnit : tailChartᴴ * tailChart = 1)
    (F G : ResidueBoundaryGadget D.residuePalette (Fin.append head (Fin.cons (shore s) tail)))
    (first : F.HasNeutralPorts) (second : G.HasNeutralPorts)
    (L M : Matrix (Code s × Z) H ℂ) (leftScale rightScale : ℂ)
    (LeftLive : leftScale ≠ 0) (RightLive : rightScale ≠ 0)
    (left : Matrix.of (fun out inp => D.presentation.field.complexEmbedding (F.tensor (Fin.append inp out))) =
      leftScale • (prependSiteChart (chart s) tailChart * L * prefixChartᴴ))
    (right : Matrix.of (fun out inp => D.presentation.field.complexEmbedding (G.tensor (Fin.append inp out))) =
      rightScale • (prependSiteChart (chart s) tailChart * M * prefixChartᴴ))
    (factor : ((U.submatrix discardCoordinates (ordinaryCutPairCoordinates coordinates s s)).map embed)ᵀ =
      reflectedPairCutFactor (M * Lᴴ))
    (period : ℕ) (positive : 0 < period) (periodic : ∀ x y, D.presentation.block x y ^ period = 1) :
    normalizedOrdinaryReducedGram conjugate U ∈
      D.ordinaryTypedAdjacentGrams shore chart embed (fun s => coordinates s) := by
  let reading := D.presentation.field.complexEmbedding
  obtain ⟨cut,neutral,value⟩ := D.exists_nextMarkedReflectedPrefixCut (shore s)
    reading (RingHom.id ℂ) (starRingEnd ℂ) (fun _ => rfl) (fun _ => rfl)
    F G first second period positive periodic
  let scale := rightScale * star leftScale
  have live : scale ≠ 0 := mul_ne_zero RightLive (star_ne_zero.mpr LeftLive)
  have tailPairUnit : (bentCupInclusion tailChart)ᴴ * bentCupInclusion tailChart =
      (@Matrix.one (Z × Z) ℂ (Classical.decEq (Z × Z)) _ _).one :=
    (bentCupInclusion_isometry tailChart tailUnit).trans
      (congrArg (fun dec => (@Matrix.one (Z × Z) ℂ dec _ _).one) (Subsingleton.elim _ _))
  apply D.normalizedPlacedAdjacentCut_mem shore chart embed conjugate compatible real unit
    coordinates s s discardCoordinates U columnSupport rowSupport cut neutral
      (bentCupInclusion tailChart) tailPairUnit
      scale live _ period positive periodic
  dsimp only
  rw [factor]
  ext output input
  let pieces := ((Fin.appendEquiv b b) : (Fin b → Fin l ⊕ Fin r) × (Fin b → Fin l ⊕ Fin r) ≃
    (Fin (b+b) → Fin l ⊕ Fin r)).symm (input ∘ Fin.rev)
  let x := pieces.2 ∘ Fin.rev
  let y := pieces.1
  have discardPins : Fin.append y (x ∘ Fin.rev) = input ∘ Fin.rev := by
    have suffix : x ∘ Fin.rev = pieces.2 := by
      funext i
      simp only [x,Function.comp_apply,Fin.rev_rev]
    rw [suffix]
    exact (Fin.appendEquiv b b).apply_symm_apply _
  have inputPins : Fin.append x (y ∘ Fin.rev) = input := by
    rw [← reverseDiscardWord,discardPins]
    funext i
    simp only [Function.comp_apply,Fin.rev_rev]
  have outputPins : output = ![output 0,output 1] := by
    funext i
    fin_cases i <;> rfl
  change reading ((cut.openNeutralTensor neutral).table output input) =
    (scale • (adjacentCodeInclusion (chart s) (chart s) * reflectedPairCutFactor (M * Lᴴ) *
      (bentCupInclusion tailChart)ᴴ)) output input
  have cutRead := cut.table_openNeutralTensor neutral output (input ∘ Fin.rev)
  have doubleRev : (input ∘ Fin.rev) ∘ Fin.rev = input := by
    funext i
    simp only [Function.comp_apply,Fin.rev_rev]
  rw [doubleRev] at cutRead
  rw [cutRead,← discardPins,outputPins,value]
  simpa only [scale,inputPins,Matrix.smul_apply,smul_eq_mul,Matrix.of_apply,reading,starRingEnd_apply] using
    sharedChart_reflectedPairCut (chart s) tailChart (real s) prefixChart prefixUnit
      _ _ L M leftScale rightScale left right (output 0) (output 1) x y

end SymPlGH.TwoSorted.FramedProductData
