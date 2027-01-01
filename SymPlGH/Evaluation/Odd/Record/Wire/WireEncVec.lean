module

public import SymPlGH.Evaluation.Odd.Record.Wire.WireEncodings
public import SymPlGH.Decision.Compile.Bal.OddCol.FlatBend

/-!
# The encoded literal states over the words of the wires, read on the words of the chain datum (Section 43)

See Section 44.

* `wireLeafCol_wireEnc`: **the encoded literal state over the words of the wires, read through `wireRead`, is the
  encoded literal state of the chain datum**: each letter of the wires is realized by its letter, and `wireRead`
  whiskers identities (`map_whiskerLeft_vec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Evaluation.Odd.Detectors SymPlGH.Decision.Spaces.Pair
open SymPlGH.Decision.Compile (FM)
open SymPlGH.Decision.Compile.Bal.OddCol (encVec map_whiskerLeft_vec)
open scoped TensorProduct Matrix

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  {D : ChainData d act} {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S] {Ξ : Type} {side : Ξ → Pk}
  (X : ∀ x, TotalZeroLift (S (side x))) (kP kQ : Pk) (G : BimFunctor d F) {n : ℕ}

/-- **The encoded literal state over the words of the wires, read through `wireRead`, is the encoded literal state of
the chain datum**: each letter of the wires is realized by its letter, and `wireRead` whiskers identities. -/
theorem wireLeafCol_wireEnc (enc : ∀ b, Fin n → (G.obj (D.letter b)).bim.ι → ℂ) :
    ∀ (w : List Bool) (σ : FM), wireLeafCol X kP kQ G (wireEnc X kP kQ G enc) w σ = encVec G D enc w σ
  | [], σ => by
    change mat (G.map (𝟙 _)) *ᵥ (σ 0 0 • (mat G.ε.hom *ᵥ unitVec F)) = σ 0 0 • (mat G.ε.hom *ᵥ unitVec F)
    rw [G.map_id, mat_id, Matrix.one_mulVec]
  | b :: T, σ => by
    have hstep : ∀ i : Fin n, mat (G.map (D.letter b ◁ wireRead X kP kQ T)) *ᵥ
        (mat (G.μ (D.letter b) (aread (lobj X) ((wireWordsChainData X kP kQ).wordObj T))).hom *ᵥ
          balancedVec (enc b i) (encVec (aWordsRealization G (lobj X)) (wireWordsChainData X kP kQ)
            (wireEnc X kP kQ G enc) T fun r c => σ (i * n ^ T.length + r) c)) =
        mat (G.μ (D.letter b) (D.wordObj T)).hom *ᵥ
          balancedVec (enc b i) (encVec G D enc T fun r c => σ (i * n ^ T.length + r) c) := fun i =>
      (map_whiskerLeft_vec G (D.letter b) (wireRead X kP kQ T) (enc b i) _).trans
        (congrArg (fun t => mat (G.μ (D.letter b) (D.wordObj T)).hom *ᵥ balancedVec (enc b i) t)
          (wireLeafCol_wireEnc enc T fun r c => σ (i * n ^ T.length + r) c))
    cases b
    · change mat (G.map (D.letter false ◁ wireRead X kP kQ T)) *ᵥ
          (mat (G.μ (D.letter false) (aread (lobj X) ((wireWordsChainData X kP kQ).wordObj T))).hom *ᵥ
            ∑ i : Fin n, balancedVec (enc false i) (encVec (aWordsRealization G (lobj X))
              (wireWordsChainData X kP kQ) (wireEnc X kP kQ G enc) T fun r c => σ (i * n ^ T.length + r) c)) =
        mat (G.μ (D.letter false) (D.wordObj T)).hom *ᵥ
          ∑ i : Fin n, balancedVec (enc false i) (encVec G D enc T fun r c => σ (i * n ^ T.length + r) c)
      rw [Matrix.mulVec_sum, Matrix.mulVec_sum, Matrix.mulVec_sum]
      exact Finset.sum_congr rfl fun i _ => hstep i
    · change mat (G.map (D.letter true ◁ wireRead X kP kQ T)) *ᵥ
          (mat (G.μ (D.letter true) (aread (lobj X) ((wireWordsChainData X kP kQ).wordObj T))).hom *ᵥ
            ∑ i : Fin n, balancedVec (enc true i) (encVec (aWordsRealization G (lobj X))
              (wireWordsChainData X kP kQ) (wireEnc X kP kQ G enc) T fun r c => σ (i * n ^ T.length + r) c)) =
        mat (G.μ (D.letter true) (D.wordObj T)).hom *ᵥ
          ∑ i : Fin n, balancedVec (enc true i) (encVec G D enc T fun r c => σ (i * n ^ T.length + r) c)
      rw [Matrix.mulVec_sum, Matrix.mulVec_sum, Matrix.mulVec_sum]
      exact Finset.sum_congr rfl fun i _ => hstep i

end SymPlGH.Evaluation.Odd.Detectors.Alpha
