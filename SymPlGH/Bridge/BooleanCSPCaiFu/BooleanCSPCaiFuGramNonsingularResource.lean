module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuGramInfiniteOrderFiniteQuery

/-!
# Public right-EQ₂ suppression from a nonsingular actual Gram

At fixed presentation time, a nonsingular Gram either has a positive
scalar identity power or every positive power is projectively
non-scalar. The first case uses the checked single-query physical
chain; the second uses the paid original-field interpolation family.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Problem
open SymPlGH.Reduction.Exact
open scoped Matrix

noncomputable section

variable (P : Presentation 2)

theorem gramScalarPower_scale_ne_zero
    (G : Matrix (Fin 2) (Fin 2) P.K)
    (hdet : G.det ≠ 0)
    (n : ℕ) (scale : P.K)
    (hpower : G ^ n = scale • (1 : Matrix (Fin 2) (Fin 2) P.K)) :
    scale ≠ 0 := by
  intro zero
  have hd : (G ^ n).det ≠ 0 := by
    rw [Matrix.det_pow]
    exact pow_ne_zero _ hdet
  rw [zero, zero_smul] at hpower
  rw [hpower] at hd
  exact hd (by simp)

/-- A uniform fixed-presentation finite query from the original
fixed-language CSP source to the original public palette. The only
matrix hypothesis is nonsingularity; the scalar-power case is chosen
once for the fixed actual binary. -/
def fixedLanguageRawPlanarIncidenceFiniteQueryOfGramNonsingular
    (language : WeightedLanguage P.K 2)
    (resource : BooleanCSPFixedLanguageCopyRightResource language
      (P.extend [] [caiFuRightEqualitySignature]).palette)
    (copy : CaiFuNamedLeftCopyTwo P.palette)
    (right : PaletteFormalBoundary P.palette (fun _ : Fin 2 => false))
    (binary : Fin 2 → Fin 2 → P.K)
    (htable : ∀ u v : Fin 2, right.sourceValue ![u,v] = binary u v)
    (rightFree : right.gadget.shape.circles = 0)
    (hdet : (caiFuBinaryLeftGramMatrix P binary).det ≠ 0)
    (signatureEncoding : (arity : ℕ) →
      BitEncoding (Signature P.K 2 arity)) :
    StructuredFiniteQuery
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P language)
      (planeInputBitEncoding P)
      (valueBitEncoding P) (valueBitEncoding P)
      (fixedLanguageRawPlanarIncidenceCSPValue P language)
      (planarHolantTarget P) := by
  classical
  let G := caiFuBinaryLeftGramMatrix P binary
  by_cases finite : ∃ n : ℕ, 0 < n ∧ ∃ scale : P.K,
      G ^ n = scale • (1 : Matrix (Fin 2) (Fin 2) P.K)
  · let n := Classical.choose finite
    have hn : 0 < n := (Classical.choose_spec finite).1
    let scale : P.K := Classical.choose (Classical.choose_spec finite).2
    have hpower : G ^ n = scale • (1 : Matrix (Fin 2) (Fin 2) P.K) :=
      Classical.choose_spec (Classical.choose_spec finite).2
    let markers : List Unit := List.replicate (n - 1) ()
    have length : markers.length + 1 = n := by
      simp only [markers, List.length_replicate]
      omega
    have hscalar : scale ≠ 0 :=
      gramScalarPower_scale_ne_zero P G hdet n scale hpower
    have physicalPower : G ^ (markers.length + 1) =
        scale • (1 : Matrix (Fin 2) (Fin 2) P.K) := by
      rw [length]
      exact hpower
    exact fixedLanguageRawPlanarIncidenceFiniteQueryOfGramFiniteOrder
      P language resource copy right binary htable markers scale hscalar
        physicalPower signatureEncoding
  · have infinite : ∀ n : ℕ, 0 < n → ∀ scale : P.K,
        G ^ n ≠ scale • (1 : Matrix (Fin 2) (Fin 2) P.K) := by
      intro n hn scale hpower
      exact finite ⟨n, hn, scale, hpower⟩
    exact fixedLanguageRawPlanarIncidenceFiniteQueryOfGramInfiniteOrder
      P language resource copy right binary htable rightFree hdet infinite
        signatureEncoding

end

end SymPlGH.Bridge
