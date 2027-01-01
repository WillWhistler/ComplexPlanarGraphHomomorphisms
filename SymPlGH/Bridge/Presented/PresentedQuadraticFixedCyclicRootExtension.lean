module

public import SymPlGH.Bridge.Presented.PresentedQuadraticFixedProductFieldMapSemantic
public import SymPlGH.Bridge.Presented.PresentedGroupCopyFixedCyclotomicExtension

/-!
# Exact cyclic quadratic evaluation in the original presented field
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Complexity.Structured

/-- Adjoin the primitive root once, evaluate in that fixed field, and
apply the rational-linear retraction to return the original value.
The runtime machine is fixed before the numeric system is read. -/
theorem exists_fixedCyclicQuadraticEvaluator
    {d : ℕ} (P : Presentation d) (modulus : ℕ) (positive : 0 < modulus) :
    ∃ evaluate : Program (FixedCyclicQuadraticNetworkWord P) P.K
        (fixedCyclicQuadraticNetworkEncoding P) P.bitEncoding,
      ∀ input, FixedCyclicQuadraticNetworkEasy P modulus positive
          (qbarComplexEmbedding.comp P.intoQbar) input →
        evaluate.run input = fixedCyclicQuadraticNetworkValue P modulus positive input := by
  obtain ⟨Q, old, root, primitive, _, preserves, _, _⟩ :=
    P.exists_extension_for_primitive_root modulus positive
  let : NeZero modulus := ⟨positive.ne'⟩
  let : DecidableEq Q.K := Classical.decEq _
  let embeddingQ := qbarComplexEmbedding.comp Q.intoQbar
  have agree (x : P.K) : embeddingQ (old x) = (qbarComplexEmbedding.comp P.intoQbar) x := by
    simpa only [embeddingQ, RingHom.comp_apply] using congrArg qbarComplexEmbedding (preserves x)
  obtain ⟨bounds, exactValue⟩ :=
    exists_fixedCyclicQuadraticSourcePacket_exact_on_easy Q modulus positive root primitive embeddingQ
  let evalQ := fixedGroupQuadraticValueProgram Q (fixedCyclicQuadraticNetworkEncoding Q) modulus
    (fixedCyclicQuadraticSourcePacket Q modulus positive root)
    (fun p => root ^ (modulus / (p.val ^ modulus.factorization p.val))) bounds
  let retract := rationalLinearProgram Q P (fieldEmbeddingRetraction P Q old)
  refine ⟨retract.comp (evalQ.comp (fixedCyclicQuadraticFieldMapProgram P Q old)), ?_⟩
  intro input easy
  have mappedEasy := fixedCyclicQuadraticNetworkEasy_map
    P Q old modulus positive _ embeddingQ agree input easy
  simp only [Program.comp_run, fixedCyclicQuadraticFieldMapProgram_run, evalQ, retract,
    rationalLinearProgram_run, exactValue _ mappedEasy,
    ← fixedCyclicQuadraticNetworkValue_map P Q old modulus positive input]
  exact fieldEmbeddingRetraction_apply P Q old _

end SymPlGH.Bridge
