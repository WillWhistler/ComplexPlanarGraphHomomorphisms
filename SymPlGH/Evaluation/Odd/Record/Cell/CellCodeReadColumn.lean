module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodeReadPinUnit
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodeRangeOpened
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The columns of the compressed reading of a map of words in the opened coordinates (Lemma 15.17)

Lemma 15.17 (the first position map read on the codes).

For an actual map `f` of words absorbing the projection of the target code, the columns of its compressed reading,
embedded into the opened word of the target, are the reading of `f` at the opened words applied to the columns of the
source: `E' (E'ᴴ f̂ E) = f̂ E` (`embR_codeReadR`), since `E' E'ᴴ` is the reading of the projection.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.EActY

variable {Y} {U U' : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} {e' : U' ⟶ U'} {mu' : U' ⊗ U' ⟶ U'}
  {u' : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U'} (K : CellWordCode Y U e mu u) (K' : CellWordCode Y U' e' mu' u')

/-- **The compressed reading of an actual map of words is the opened reading read back through the embeddings**:
`v'ᴴ f̂ v = E'ᴴ rhat(f) E`. -/
theorem codeReadR_eq_embR {f : U ⟶ U'} :
    codeReadR Y K K' f = K'.embRᴴ * rhat Y f * K.embR := by
  have hc : codeRead Y K K' f = K'.embᴴ * rhat Y f * K.emb :=
    (ofEquiv_conj₂ (keptIdxEquiv Y U) (keptIdxEquiv Y U') (codeRead Y K K' f)).symm
  have e2 : (K'.emb * K'.rangeIso)ᴴ * rhat Y f * (K.emb * K.rangeIso) =
      K'.rangeIsoᴴ * (K'.embᴴ * rhat Y f * K.emb) * K.rangeIso := by
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  exact (congrArg (fun M => K'.rangeIsoᴴ * M * K.rangeIso) hc).trans e2.symm

/-- **The columns of the compressed reading, embedded in the opened word of the target**: for an
actual map absorbing the projection of the target code, `E' (codeReadR f) = rhat(f) E`. -/
theorem embR_codeReadR {f : U ⟶ U'} (hf : f.hom ∈ (EActY).actual) (hef : f ≫ e' = f) :
    K'.embR * codeReadR Y K K' f = rhat Y f * K.embR := by
  have h1 : rhat Y e' * rhat Y f = rhat Y f := by
    rw [← rhat_comp Y hf K'.he, hef]
  rw [codeReadR_eq_embR K K', ← Matrix.mul_assoc, ← Matrix.mul_assoc, K'.embR_range, h1]

end RNatCell

end SymPlGH.Evaluation.Odd.Record
