module

public import SymPlGH.Evaluation.Odd.Record.VerLetterMatrix
public import SymPlGH.Evaluation.Odd.Record.DensityKron

/-!
# The readings of the letter fibre are even

Theorem 13.32 (the unitary super fibre `ω`: every arrow is read as an even map), Lemma 15.17 (the letter algebras are
the matrix superalgebras `End(S_a)`, the parity of the fibre being the parity of
the sites).

In letter coordinates (`LetterCoords`) the parity of the fibre of a letter is the parity of its sites. The comparison
`Kmat` of the fibres of a concatenation is even (`Kmat_even`: the coherence maps are read even and the tensor
structure `J` is even), so by induction on words the coordinates `Wword` carry the parity of the fibre of a word to
the parity of its sites (`Wword_parity`). Hence the coordinate reading of every arrow is even (`Phi_parity`,
`siteEven_Phi`), in particular the reading of every generator of the verification data.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Idempotents Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum
open SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.Evaluation.Symmetric OrderedCoordinateMatrix
open SymPlGH.Evaluation.Odd.Overlap (SiteIdx WordSiteIdx SiteMatrix siteKron siteAdj siteSwap siteMul siteUnit
  parityOp wordParity siteParity sgn)
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Sharp
  SymPlGH.Decision.Spaces.Pair SymPlGH.Tensor.Symmetry
open scoped Kronecker

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal CompactOpening.karoubi_monoidal_preadditive
  CompactOpening.karoubi_monoidal_linear IdempotentCompletion.symmetric

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace VWord

variable {D : VComponent laws} {H : CrossingLaws D} (ω : UnitarySuperFibre (Ranges H) (rangesDagger H))

omit laws in
/-- The sign of a sum of parities is the product of the signs. -/
theorem sgn_add_parity (p q : ZMod 2) : sgn ℂ (p + q) = sgn ℂ p * sgn ℂ q := by
  have h01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have h0 : sgn ℂ (0 : ZMod 2) = 1 := by simp [sgn]
  have h1 : sgn ℂ (1 : ZMod 2) = -1 := by simp [sgn]
  have h2 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases h01 p with rfl | rfl <;> rcases h01 q with rfl | rfl
  · rw [add_zero, h0, mul_one]
  · rw [zero_add, h0, one_mul]
  · rw [add_zero, h0, mul_one]
  · rw [h2, h0, h1, neg_mul_neg, mul_one]

/-- The parity of the empty word of sites is `1`. -/
theorem parityOp_nil_sites : parityOp (𝕜 := ℂ) (S := sites D) [] = 1 := by
  ext x y
  simp [parityOp, wordParity, sgn]

/-- The parity of a word of sites is the tensor product of the parities of its sites. -/
theorem parityOp_cons_sites (a : Fin D.G.pieces) (U : List (Fin D.G.pieces)) :
    parityOp (𝕜 := ℂ) (S := sites D) (a :: U) = siteSign a ⊗ₖ parityOp (𝕜 := ℂ) (S := sites D) U := by
  ext ⟨x, y⟩ ⟨x', y'⟩
  simp only [parityOp, siteSign, Matrix.diagonal_apply, kroneckerMap_apply, Prod.mk.injEq]
  by_cases hx : x = x' <;> by_cases hy : y = y' <;> simp [hx, hy, wordParity, sgn_add_parity]

/-- **The comparison of the fibres of a concatenation is even.** -/
theorem Kmat_even (U U' : List (Fin D.G.pieces)) :
    ω.γ (X H (U ++ U')) * Kmat ω U U' = Kmat ω U U' * (ω.γ (X H U) ⊗ₖ ω.γ (X H U')) := by
  unfold Kmat
  rw [← Matrix.mul_assoc, ← ω.even (cT H U U'), Matrix.mul_assoc, ω.J_even, ← Matrix.mul_assoc]

variable {ω}

/-- **The coordinates of a word carry the parity of its fibre to the parity of its sites.** -/
theorem Wword_parity (C : LetterCoords ω) : ∀ U : List (Fin D.G.pieces),
    Wword ω C.Wa U * ω.γ (X H U) * (Wword ω C.Wa U)ᴴ = parityOp (𝕜 := ℂ) (S := sites D) U
  | [] => by
    have h1 : ω.γ (X H ([] : List (Fin D.G.pieces))) = 1 := ω.unit_even
    rw [h1, Matrix.mul_one, parityOp_nil_sites]
    exact (Wnil_unitary ω).2
  | a :: U => by
    have ih := Wword_parity C U
    have hK := Kmat_unitary ω [a] U
    have hE := Kmat_even ω [a] U
    have hKK : (Kmat ω [a] U)ᴴ * ω.γ (X H ([a] ++ U)) * Kmat ω [a] U =
        ω.γ (X H [a]) ⊗ₖ ω.γ (X H U) := by
      rw [Matrix.mul_assoc, hE, ← Matrix.mul_assoc, hK.1, Matrix.one_mul]
    change (C.Wa a ⊗ₖ Wword ω C.Wa U) * (Kmat ω [a] U)ᴴ * ω.γ (X H ([a] ++ U)) *
      ((C.Wa a ⊗ₖ Wword ω C.Wa U) * (Kmat ω [a] U)ᴴ)ᴴ = _
    rw [conjTranspose_mul, conjTranspose_conjTranspose]
    calc (C.Wa a ⊗ₖ Wword ω C.Wa U) * (Kmat ω [a] U)ᴴ * ω.γ (X H ([a] ++ U)) *
          (Kmat ω [a] U * (C.Wa a ⊗ₖ Wword ω C.Wa U)ᴴ)
        = (C.Wa a ⊗ₖ Wword ω C.Wa U) * ((Kmat ω [a] U)ᴴ * ω.γ (X H ([a] ++ U)) * Kmat ω [a] U) *
          (C.Wa a ⊗ₖ Wword ω C.Wa U)ᴴ := by simp only [Matrix.mul_assoc]
      _ = (C.Wa a * ω.γ (X H [a]) * (C.Wa a)ᴴ) ⊗ₖ (Wword ω C.Wa U * ω.γ (X H U) * (Wword ω C.Wa U)ᴴ) := by
        rw [hKK, conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul]
      _ = parityOp (𝕜 := ℂ) (S := sites D) (a :: U) := by
        rw [C.parity a, ih, parityOp_cons_sites]

/-- **The coordinate reading of every arrow is even** (Theorem 13.32 and Lemma 15.17). -/
theorem Phi_parity (C : LetterCoords ω) {U V : List (Fin D.G.pieces)} (f : (⟨U⟩ : VWord laws D) ⟶ ⟨V⟩) :
    Phi ω C.Wa f * parityOp (𝕜 := ℂ) (S := sites D) U = parityOp (𝕜 := ℂ) (S := sites D) V * Phi ω C.Wa f := by
  have hU := Wword_unitary ω C.unitary U
  have hV := Wword_unitary ω C.unitary V
  have hev : psi ω f * ω.γ (X H U) = ω.γ (X H V) * psi ω f := ω.even _
  rw [← Wword_parity C U, ← Wword_parity C V]
  unfold Phi
  calc Wword ω C.Wa V * psi ω f * (Wword ω C.Wa U)ᴴ * (Wword ω C.Wa U * ω.γ (X H U) * (Wword ω C.Wa U)ᴴ)
      = Wword ω C.Wa V * (psi ω f * ω.γ (X H U)) * (Wword ω C.Wa U)ᴴ := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (Wword ω C.Wa U)ᴴ, hU.1, Matrix.one_mul]
    _ = Wword ω C.Wa V * (ω.γ (X H V) * psi ω f) * (Wword ω C.Wa U)ᴴ := by rw [hev]
    _ = Wword ω C.Wa V * ω.γ (X H V) * (Wword ω C.Wa V)ᴴ * (Wword ω C.Wa V * psi ω f * (Wword ω C.Wa U)ᴴ) := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (Wword ω C.Wa V)ᴴ, hV.1, Matrix.one_mul]

end VWord

end SymPlGH.Evaluation.Odd.Record
