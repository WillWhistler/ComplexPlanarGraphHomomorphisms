module

public import SymPlGH.Paper.Section15StepsBundlesPlaces

/-!
# Section 15.11, group D10: the legs and the cap of the leg over the longer lists

For the proof of Lemma 15.56, (iii), at a place of `𝒩`, read as a place of `𝒩' = 𝒩 ⊗ ℛ`:

* `longOut_legMs`, `longOut_legHs`, `longOut_returning`: `Γ` carries the legs `M`, `H` and the strings returning to
  the place over `𝒩'` to those over `𝒩` beside `ℛ`.
* `legCap_appended`: the cap of the leg over `𝒩'` is, through `Γ`, the cup over `𝒩` beside `ℛ`, adjoint, after the
  concatenation over `𝒩` beside the product of `ℛ`, on the legs beside `ℛ`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Opened
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
open scoped Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Legs

variable {q : ℕ} {Pq : Presentation q q} {R₀ : ResiduePalette Pq} {D : FramedProductData Pq R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  (M : pair.ShoreMatrices C finite charts) {N P : ℕ} (s : Fin N → Bool) (t : Fin P → Bool)
  {pc : (shoreFamily M).Tup s → ℂ}

local notation "Fs" => shoreFamily M
local notation "Ks" => shoreKindCharts M
local notation "s'" => CodeFamily.appendSort t s

/-- **The leg `M` over the longer lists, carried by `Γ`**, is the leg `M` beside `ℛ`. -/
theorem longOut_legMs :
    longOut Fs s t ((shoreKindCharts M).strCarrier [true]) * legMs (q := q) s' ((Fs).appendedConst t s pc) =
      (legMs (q := q) s pc ⊗ₖ (1 : Matrix ((Fs).Tup t) ((Fs).Tup t) ℂ)) * longOut Fs s t ((shoreKindCharts M).strCarrier [true]) :=
  longOut_adjLeft Fs s t ((shoreKindCharts M).strCarrier [true]) pc

/-- **The leg `H` over the longer lists, carried by `Γ`**, is the leg `H` beside `ℛ`, at a place. -/
theorem longOut_legHs (hpc : IsPlace M s pc) :
    longOut Fs s t ((shoreKindCharts M).strCarrier [false]) * legHs Ks s' ((Fs).appendedConst t s pc) =
      (legHs Ks s pc ⊗ₖ (1 : Matrix ((Fs).Tup t) ((Fs).Tup t) ℂ)) * longOut Fs s t ((shoreKindCharts M).strCarrier [false]) :=
  longOut_adjRight Fs s t ((shoreKindCharts M).strCarrier [false]) pc (passesTail_place M s t hpc)

/-- **The string returning to the place over the longer lists, carried by `Γ`**, is the string returning to the
place beside `ℛ`. -/
theorem longOut_returning (hpc : IsPlace M s pc) (T : List Bool) :
    longOut Fs s t ((shoreKindCharts M).strCarrier T) * returning Ks s' ((Fs).appendedConst t s pc) T =
      (returning Ks s pc T ⊗ₖ (1 : Matrix ((Fs).Tup t) ((Fs).Tup t) ℂ)) * longOut Fs s t ((shoreKindCharts M).strCarrier T) := by
  unfold returning returnProj
  rw [← Matrix.mul_assoc, longOut_adjLeft, Matrix.mul_assoc, longOut_adjRight Fs s t _ pc (passesTail_place M s t hpc),
    ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.mul_one]

/-- **The cap of the leg over the longer lists, through `Γ`** (proof of Lemma 15.56, (iii)): the cup over `𝒩` beside
`ℛ`, adjoint, after the concatenation over `𝒩` beside the product of `ℛ`, on the legs beside `ℛ`. -/
theorem legCap_appended (hpc : IsPlace M s pc) :
    legCap Ks s' ((Fs).appendedConst t s pc) =
      ((cupMap Fs (q := q) s ⊗ₖ (1 : Matrix ((Fs).Tup t) ((Fs).Tup t) ℂ)).submatrix id
          ((Fs).tupJoinEquiv t s).symm)ᴴ *
        (longConcat Fs s t ((shoreKindCharts M).strCarrier [false]) ((shoreKindCharts M).strCarrier [true])).submatrix
          (fun p : ((Fs).Tup s × strType q [false, true]) × (Fs).Tup t =>
            ((p.1.1, strAppendEquiv [false] [true] p.1.2), p.2)) id *
        ((legHs Ks s pc ⊗ₖ (1 : Matrix ((Fs).Tup t) ((Fs).Tup t) ℂ)) ⊗ₖ
          (legMs (q := q) s pc ⊗ₖ (1 : Matrix ((Fs).Tup t) ((Fs).Tup t) ℂ))) *
        (longOut Fs s t ((shoreKindCharts M).strCarrier [false]) ⊗ₖ
          longOut Fs s t ((shoreKindCharts M).strCarrier [true])) := by
  have hu := longOut_unitary Fs s t ((shoreKindCharts M).strCarrier [false, true])
  have hcup := longOut_cupMap M s t
  have hcup' : (cupMap Fs (q := q) s') ᴴ =
      ((cupMap Fs (q := q) s ⊗ₖ (1 : Matrix ((Fs).Tup t) ((Fs).Tup t) ℂ)).submatrix id
        ((Fs).tupJoinEquiv t s).symm)ᴴ * longOut Fs s t ((shoreKindCharts M).strCarrier [false, true]) := by
    rw [← hcup, conjTranspose_mul, Matrix.mul_assoc, hu.2, Matrix.mul_one]
  have hcat : longOut Fs s t ((shoreKindCharts M).strCarrier [false, true]) *
      strConcatTo Ks s' [false] [true] [false, true] rfl =
      (longConcat Fs s t ((shoreKindCharts M).strCarrier [false]) ((shoreKindCharts M).strCarrier [true])).submatrix
          (fun p : ((Fs).Tup s × strType q [false, true]) × (Fs).Tup t =>
            ((p.1.1, strAppendEquiv [false] [true] p.1.2), p.2)) id *
        (longOut Fs s t ((shoreKindCharts M).strCarrier [false]) ⊗ₖ
          longOut Fs s t ((shoreKindCharts M).strCarrier [true])) :=
    longOut_strConcat Ks s t [false] [true]
  have hH := longOut_legHs M s t hpc
  have hM := longOut_legMs M s t (pc := pc)
  unfold legCap
  change (cupMap Fs (q := q) s')ᴴ * strConcatTo Ks s' [false] [true] [false, true] rfl *
    (legHs Ks s' ((Fs).appendedConst t s pc) ⊗ₖ legMs (q := q) s' ((Fs).appendedConst t s pc)) = _
  rw [hcup', Matrix.mul_assoc _ (longOut _ _ _ _), hcat]
  simp only [Matrix.mul_assoc]
  congr 2
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, hH, hM]

end Legs

end SymPlGH.Paper.Section15Steps
