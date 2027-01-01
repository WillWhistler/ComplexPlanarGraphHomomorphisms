module

public import SymPlGH.Paper.Section15StepsLiftsLetterString
public import SymPlGH.Paper.Section15StepsLiftsConcatAssoc

/-!
# Section 15.11, group D8: the Gram of the realisation of a letter (Lemma 15.46)

The Gram `ρ^* ρ` of the realisation `ρ = J A` of a lift of a single fine letter is a positive multiple of the
identity. Written `J A = ε (1_H ⊗ B₀) A`, the concatenation `ε` has the Gram `ε^* ε = ∑ t_i r_H(a_i) ⊗ ℓ(b_i)`
(the product over `𝒩`); the readout `B₀` of the letter carries the left action `ℓ` to the action `C`
twisted by the passage of the letter (`B₀^* ℓ(y) B₀ = k C_y`); and the encoding carries `C` on its row to the
right action on `H` (`A^* (1 ⊗ C_y) = A^* (r_H(y) ⊗ 1)`). Then `ρ^* ρ = k λ₀`.

* `sandwich_gram`: the abstract form of this calculation.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Abstract

variable {ι Λ H X Y Z L : Type} [Fintype ι] [Fintype H] [DecidableEq H] [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y] [Fintype Z] [Fintype L] [DecidableEq L]

/-- **The Gram of a readout through a twisted action**: if `ε^* ε = ∑ t_i r(a_i) ⊗ ℓ(b_i)`,
`B₀^* ℓ(b_i) B₀ = k C(b_i)`, `A^* (1 ⊗ C(b_i)) = A^* (r(b_i) ⊗ 1)`, `∑ t_i r(b_i) r(a_i) = 1` and
`A^* A = λ`, then `(ε (1 ⊗ B₀) A)^* (ε (1 ⊗ B₀) A) = k λ`. -/
theorem sandwich_gram (ε : Matrix Z (H × Y) ℂ) (B₀ : Matrix Y X ℂ) (A : Matrix (H × X) L ℂ)
    (rH : Λ → Matrix H H ℂ) (lY : Λ → Matrix Y Y ℂ) (Cx : Λ → Matrix X X ℂ) (t : ι → ℂ) (a b : ι → Λ)
    (k lam : ℂ)
    (hε : εᴴ * ε = ∑ i, t i • (rH (a i) ⊗ₖ lY (b i)))
    (hB : ∀ i, B₀ᴴ * lY (b i) * B₀ = k • Cx (b i))
    (hrow : ∀ i, Aᴴ * ((1 : Matrix H H ℂ) ⊗ₖ Cx (b i)) = Aᴴ * (rH (b i) ⊗ₖ (1 : Matrix X X ℂ)))
    (hsum : ∑ i, t i • (rH (b i) * rH (a i)) = 1)
    (hA : Aᴴ * A = lam • 1) :
    (ε * ((1 : Matrix H H ℂ) ⊗ₖ B₀) * A)ᴴ * (ε * ((1 : Matrix H H ℂ) ⊗ₖ B₀) * A) = (k * lam) • 1 := by
  have hterm : ∀ i, Aᴴ * (((1 : Matrix H H ℂ) ⊗ₖ B₀ᴴ) * (rH (a i) ⊗ₖ lY (b i)) * ((1 : Matrix H H ℂ) ⊗ₖ B₀)) * A =
      k • (Aᴴ * ((rH (b i) * rH (a i)) ⊗ₖ (1 : Matrix X X ℂ)) * A) := by
    intro i
    have e1 : ((1 : Matrix H H ℂ) ⊗ₖ B₀ᴴ) * (rH (a i) ⊗ₖ lY (b i)) * ((1 : Matrix H H ℂ) ⊗ₖ B₀) =
        k • (((1 : Matrix H H ℂ) ⊗ₖ Cx (b i)) * (rH (a i) ⊗ₖ (1 : Matrix X X ℂ))) := by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hB,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.kronecker_smul]
    rw [e1, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, hrow, Matrix.mul_assoc Aᴴ,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  calc (ε * ((1 : Matrix H H ℂ) ⊗ₖ B₀) * A)ᴴ * (ε * ((1 : Matrix H H ℂ) ⊗ₖ B₀) * A)
      = Aᴴ * (((1 : Matrix H H ℂ) ⊗ₖ B₀ᴴ) * (εᴴ * ε) * ((1 : Matrix H H ℂ) ⊗ₖ B₀)) * A := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
          Matrix.conjTranspose_one]
        simp only [Matrix.mul_assoc]
    _ = ∑ i, t i • (Aᴴ * (((1 : Matrix H H ℂ) ⊗ₖ B₀ᴴ) * (rH (a i) ⊗ₖ lY (b i)) *
          ((1 : Matrix H H ℂ) ⊗ₖ B₀)) * A) := by
        rw [hε, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul]
    _ = k • (Aᴴ * ((∑ i, t i • (rH (b i) * rH (a i))) ⊗ₖ (1 : Matrix X X ℂ)) * A) := by
        simp only [hterm, sum_kronecker_right, Matrix.smul_kronecker, Matrix.mul_sum, Matrix.sum_mul,
          Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_comm]
    _ = (k * lam) • 1 := by
        rw [hsum, Matrix.one_kronecker_one, Matrix.mul_one, hA, smul_smul]

end Abstract

section Shores

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  (M : pair.ShoreMatrices C finite charts) (d : FineCodeData M.X charts.right charts.left)
  {N : ℕ} (sort : Fin N → Bool) (pc : CodeFamily.Tup (shoreFamily M) sort → ℂ)

local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "Fs" => shoreFamily M
local notation "Ks" => shoreKindCharts M

/-- **`ȷ` uncut**: `j₀ = 𝟙 ⊗ ȷ(e_φ)`, the action of the letter beside the unit of the list algebra. -/
def letterJ0 (l : FineLetter) : Matrix (G × strType q [true, false]) (fineWire d l.1) ℂ :=
  Matrix.of fun z φ => (shoreFamily M).frameUnit sort z.1 * jmathVec M d l φ z.2

/-- **The uncut readout of a letter with the leg `M`**: `B₀ = ε_{V Vᵛ, V} (j₀ ⊗ 1_M) : D ⊗ M → 𝒩 ⊗ V Vᵛ V`. -/
def letterB0 (l : FineLetter) :
    Matrix (G × strType q [true, false, true]) (fineWire d l.1 × (G × strType q [true])) ℂ :=
  strConcatTo Ks sort [true, false] [true] [true, false, true] rfl *
    (letterJ0 M d sort l ⊗ₖ (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ))

theorem jmath_eq_returning (l : FineLetter) :
    jmath M d sort pc l = returning Ks sort pc [true, false] * letterJ0 M d sort l := rfl

/-- **The readout of a letter is the uncut readout `ε (1_H ⊗ B₀)` after the cuts of the legs**:
`J = ε_{Vᵛ, V Vᵛ V} (1_H ⊗ B₀) (Q ⊗ 1 ⊗ P)`, with `Q = r_H(p_c)`, `P = l_M(p_c)`. -/
theorem letterReadout_eq_uncut (l : FineLetter) :
    letterReadout M d sort pc l =
      strConcatTo Ks sort [false] [true, false, true] realString rfl *
        ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ letterB0 M d sort l) *
        (legHs Ks sort pc ⊗ₖ ((1 : Matrix (fineWire d l.1) (fineWire d l.1) ℂ) ⊗ₖ legMs (q := q) sort pc)) := by
  set e := Equiv.prodAssoc (G × strType q [false]) (fineWire d l.1) (G × strType q [true]) with he
  set Q := legHs Ks sort pc with hQ
  set Pm := legMs (q := q) sort pc with hPm
  set j0 := letterJ0 M d sort l with hj0
  set εi := strConcatTo Ks sort [false] [true, false] [false, true, false] rfl with hεi
  set εo := strConcatTo Ks sort [false, true, false] [true] realString rfl with hεo
  set r3 := adjRight Fs sort ((Ks).strCarrier [false, true, false]) pc with hr3
  have hbi : εi * ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ
      adjLeft (Y := strType q [true, false]) Fs sort pc) = εi * (Q ⊗ₖ
        (1 : Matrix (G × strType q [true, false]) (G × strType q [true, false]) ℂ)) :=
    strConcat_balance [false] [true, false] pc
  have hri : εi * ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ
      adjRight Fs sort ((Ks).strCarrier [true, false]) pc) = r3 * εi :=
    strConcatTo_adjRight Ks sort [false] [true, false] [false, true, false] rfl pc
  have hbo : εo * ((1 : Matrix (G × strType q [false, true, false]) (G × strType q [false, true, false]) ℂ) ⊗ₖ
      adjLeft (Y := strType q [true]) Fs sort pc) = εo * (r3 ⊗ₖ
        (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) :=
    strConcat_balance [false, true, false] [true] pc
  -- the inner part: `ε_in (1 ⊗ l(p) r(p) j₀) = r₃(p) ε_in (1 ⊗ j₀) (Q ⊗ 1)`
  have hin : εi * ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ jmath M d sort pc l) =
      r3 * (εi * ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ j0)) *
        (Q ⊗ₖ (1 : Matrix (fineWire d l.1) (fineWire d l.1) ℂ)) := by
    rw [jmath_eq_returning, returning, returnProj, Matrix.mul_assoc,
      show (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ
          (adjLeft (Y := strType q [true, false]) Fs sort pc * (adjRight Fs sort ((Ks).strCarrier [true, false]) pc * j0)) =
        ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ adjLeft (Y := strType q [true, false]) Fs sort pc) *
        (((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ
            adjRight Fs sort ((Ks).strCarrier [true, false]) pc) *
          ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ j0)) by
        rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one],
      ← Matrix.mul_assoc, hbi, Matrix.mul_assoc,
      ← Matrix.mul_assoc (Q ⊗ₖ (1 : Matrix (G × strType q [true, false]) (G × strType q [true, false]) ℂ)),
      show (Q ⊗ₖ (1 : Matrix (G × strType q [true, false]) (G × strType q [true, false]) ℂ)) *
          ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ
            adjRight Fs sort ((Ks).strCarrier [true, false]) pc) =
        ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ
            adjRight Fs sort ((Ks).strCarrier [true, false]) pc) *
          (Q ⊗ₖ (1 : Matrix (G × strType q [true, false]) (G × strType q [true, false]) ℂ)) by
        rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
          Matrix.one_mul, Matrix.mul_one],
      Matrix.mul_assoc, ← Matrix.mul_assoc εi, hri, Matrix.mul_assoc, Matrix.mul_assoc,
      show (Q ⊗ₖ (1 : Matrix (G × strType q [true, false]) (G × strType q [true, false]) ℂ)) *
          ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ j0) =
        ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ j0) *
          (Q ⊗ₖ (1 : Matrix (fineWire d l.1) (fineWire d l.1) ℂ)) by
        rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
          Matrix.one_mul, Matrix.mul_one]]
    simp only [Matrix.mul_assoc]
  -- the outer part
  have hout : εo * ((εi * ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ jmath M d sort pc l)) ⊗ₖ
      (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) =
      εo * ((εi * ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ j0)) ⊗ₖ
        (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) *
        ((Q ⊗ₖ (1 : Matrix (fineWire d l.1) (fineWire d l.1) ℂ)) ⊗ₖ Pm) := by
    rw [hin, show (r3 * (εi * ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ j0)) *
          (Q ⊗ₖ (1 : Matrix (fineWire d l.1) (fineWire d l.1) ℂ))) ⊗ₖ
          (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) =
        (r3 ⊗ₖ (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) *
          ((εi * ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ j0)) ⊗ₖ
            (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) *
          ((Q ⊗ₖ (1 : Matrix (fineWire d l.1) (fineWire d l.1) ℂ)) ⊗ₖ
            (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) by
        rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one],
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hbo, Matrix.mul_assoc εo,
      show ((1 : Matrix (G × strType q [false, true, false]) (G × strType q [false, true, false]) ℂ) ⊗ₖ
          adjLeft (Y := strType q [true]) Fs sort pc) *
          ((εi * ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ j0)) ⊗ₖ
            (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) =
        ((εi * ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ j0)) ⊗ₖ
            (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) *
          ((1 : Matrix ((G × strType q [false]) × fineWire d l.1) ((G × strType q [false]) × fineWire d l.1) ℂ) ⊗ₖ
            adjLeft (Y := strType q [true]) Fs sort pc) by
        rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
          Matrix.one_mul, Matrix.mul_one],
      Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
    rfl
  -- the reassociation of the two concatenations
  have hassoc : (εo * ((εi * ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ j0)) ⊗ₖ
      (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ))).submatrix id e.symm =
      strConcatTo Ks sort [false] [true, false, true] realString rfl *
        ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ letterB0 M d sort l) := by
    have c1 : (εo * (εi ⊗ₖ (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ))).submatrix id
        (Equiv.prodAssoc (G × strType q [false]) (G × strType q [true, false]) (G × strType q [true])).symm =
        strConcatTo Ks sort [false] [true, false, true] realString rfl *
          ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ
            strConcatTo Ks sort [true, false] [true] [true, false, true] rfl) := by
      ext ⟨g, y⟩ ⟨⟨n, s⟩, ⟨⟨n', t'⟩, ⟨n'', t''⟩⟩⟩
      exact (strConcat_assoc_apply Ks sort [false] [true, false] [true] g y n s n' t' n'' t'').symm
    have c2 : (((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ j0) ⊗ₖ
        (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)).submatrix
        (Equiv.prodAssoc (G × strType q [false]) (G × strType q [true, false]) (G × strType q [true])).symm e.symm =
        (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ
          (j0 ⊗ₖ (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) :=
      (kron_kron_assoc' _ _ _).symm
    rw [show (εi * ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ j0)) ⊗ₖ
        (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) =
        (εi ⊗ₖ (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) *
          (((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ j0) ⊗ₖ
            (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ)) by
        rw [← Matrix.mul_kronecker_mul, Matrix.mul_one],
      ← Matrix.mul_assoc,
      Matrix.submatrix_mul _ _ id (Equiv.prodAssoc (G × strType q [false]) (G × strType q [true, false])
        (G × strType q [true])).symm e.symm (Equiv.bijective _), c1, c2, letterB0, Matrix.mul_assoc,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [letterReadout, hout, Matrix.submatrix_mul _ _ id e.symm e.symm e.symm.bijective, hassoc,
    ← kron_kron_assoc']

end Shores

end SymPlGH.Paper.Section15Steps
