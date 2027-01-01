module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuComplementPhaseReduction
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuNonplanarPhaseSections
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuSignedAffineTensor

/-!
# Remove a global complement sign by a literal unary factor

An eigenvalue minus one is canceled by identifying all ports of a
second copy at a selected source bit. Multiplication by that sign is
an involutive affine phase change up to its nonzero vacuum scalar.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Problem SymPlGH.Core
open SymPlGH.GHStatement (IsCFGWBinaryAffine binaryWordBits)
open scoped BigOperators

private def portSign {K : Type} [Ring K] {n : ℕ} (port : Fin n) (word : Fin n → Fin 2) : K :=
  if word port = 0 then 1 else -1

private theorem literalComplexAffine_mul_portSign {n : ℕ}
    (table : (Fin n → Fin 2) → ℂ) (port : Fin n)
    (affine : IsCFGWBinaryAffine Complex.I (⟨n, table⟩ : SymPlGH.Statement.Signature ℂ 2)) :
    IsCFGWBinaryAffine Complex.I (⟨n, fun word => portSign port word * table word⟩ : SymPlGH.Statement.Signature ℂ 2) := by
  classical
  obtain ⟨scalar, rows, terms, value⟩ := affine
  change List (AffineParityCoefficientTerm n) at terms
  let selected (i : Fin n) := decide (i = port)
  let signs := affinePolynomialTerms (caiFuSignedPolynomial selected)
  refine ⟨scalar, rows, signs ++ terms, ?_⟩
  intro word
  change Fin n → Fin 2 at word
  have signRead : caiFuSignedPhase (K := ℂ) selected word = portSign port word := by
    unfold caiFuSignedPhase
    rw [Finset.prod_eq_single port]
    · have bit : word port = 0 ∨ word port = 1 := by omega
      rcases bit with zero | one
      · simp [selected, portSign, zero]
      · simp [selected, portSign, one]
    · intro i _ different
      simp [selected, different]
    · simp
  have signPhase : fourthPhase Complex.I (affineCoefficientRawExponent signs (binaryWordBits word)) = portSign port word := by
    rw [affinePolynomialTerms_rawExponent]
    exact (caiFuSignedPolynomial_phase Complex.I Complex.I_sq selected word).trans signRead
  change portSign port word * table word =
    if SymPlGH.GHStatement.BinaryAffineSupport rows word then
      scalar * fourthPhase Complex.I (affineCoefficientRawExponent (signs ++ terms) (binaryWordBits word))
    else 0
  have tableRead := value word
  change table word = _ at tableRead
  rw [tableRead, affineCoefficientRawExponent_append, fourthPhase_add Complex.I Complex.I_sq, signPhase]
  split_ifs
  · ring
  · exact mul_zero _

/-- Every residual full-support phase has a realized complement-
invariant outside-affine table in the same language. -/
theorem CaiFuFullSupportPhaseWitness.exists_complementInvariant
    {P : Presentation 2} {L : WeightedLanguage P.K 2} (witness : CaiFuFullSupportPhaseWitness P L) :
    ∃ source : CaiFuUniformPhaseTable P L witness.signature.arity,
      (∀ word, source.table (fun i => word i + 1) = source.table word) ∧
        ¬ IsCFGWBinaryAffine Complex.I source.complexSignature := by
  let _ : CharZero P.K := algebraRat.charZero P.K
  by_cases positiveSign : witness.sign = 1
  · let source : CaiFuUniformPhaseTable P L witness.signature.arity :=
      ⟨witness.signature.table, witness.actual, witness.nonzero, witness.uniform⟩
    refine ⟨source, ?_, witness.outside⟩
    intro word
    simpa only [positiveSign, one_mul] using witness.complement word
  have negativeSign : witness.sign = -1 := by
    have factored : (witness.sign - 1) * (witness.sign + 1) = 0 := by
      linear_combination witness.signSquare
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp factored).resolve_left (sub_ne_zero.mpr positiveSign))
  have positiveArity : 0 < witness.signature.arity := by
    by_contra empty
    have vacua : (fun _ : Fin witness.signature.arity => (0 : Fin 2)) = fun _ => 1 := by
      funext i
      have bound := i.isLt
      omega
    have signAtVacuum := witness.complement (fun _ => 0)
    change witness.signature.table (fun _ => 1) = witness.sign * witness.signature.table (fun _ => 0) at signAtVacuum
    rw [← vacua, negativeSign, neg_one_mul] at signAtVacuum
    have zero : (2 : P.K) * witness.signature.table (fun _ => 0) = 0 := by linear_combination signAtVacuum
    exact mul_ne_zero two_ne_zero (witness.nonzero _) zero
  let port : Fin witness.signature.arity := ⟨0, positiveArity⟩
  let table (word : Fin witness.signature.arity → Fin 2) :=
    witness.signature.table word * witness.signature.table (fun _ => word port)
  let source : CaiFuUniformPhaseTable P L witness.signature.arity := {
    table := table
    actual := witness.actual.mul (witness.actual.reindex (fun _ => port))
    nonzero := fun word => mul_ne_zero (witness.nonzero word) (witness.nonzero _)
    uniform := by intro word; simp only [table, mul_pow, witness.uniform] }
  refine ⟨source, ?_, ?_⟩
  · intro word
    change witness.signature.table (fun i => word i + 1) * witness.signature.table (fun _ => word port + 1) = table word
    rw [witness.complement word, show witness.signature.table (fun _ => word port + 1) =
      witness.sign * witness.signature.table (fun _ => word port) from witness.complement (fun _ => word port)]
    change _ = witness.signature.table word * witness.signature.table (fun _ => word port)
    rw [negativeSign, neg_one_mul, neg_one_mul, neg_mul_neg]
  · intro affine
    apply witness.outside
    let embed := presentationComplexEmbedding P
    let a := embed (witness.signature.table (fun _ => 0))
    have aNe : a ≠ 0 := (map_ne_zero embed).mpr (witness.nonzero _)
    have constantRead (word : Fin witness.signature.arity → Fin 2) :
        embed (witness.signature.table (fun _ => word port)) = a * portSign port word := by
      have bit : word port = 0 ∨ word port = 1 := by omega
      rcases bit with zero | one
      · simp [a, portSign, zero]
      · have oneValue := witness.complement (fun _ => 0)
        change witness.signature.table (fun _ => 1) = witness.sign * witness.signature.table (fun _ => 0) at oneValue
        rw [negativeSign, neg_one_mul] at oneValue
        rw [show (fun _ : Fin witness.signature.arity => word port) = (fun _ => 1) by simp [one], oneValue, map_neg]
        simp [a, portSign, one]
    let signed (word : Fin witness.signature.arity → Fin 2) := portSign port word * embed (witness.signature.table word)
    have normalize : (⟨witness.signature.arity, fun word => source.complexSignature.table word / a⟩ :
        SymPlGH.Statement.Signature ℂ 2) = ⟨witness.signature.arity, signed⟩ := by
      apply congrArg (fun values => (⟨witness.signature.arity, values⟩ : SymPlGH.Statement.Signature ℂ 2))
      funext word
      change embed (table word) / a = signed word
      change embed (witness.signature.table word * witness.signature.table (fun _ => word port)) / a = _
      rw [map_mul, constantRead]
      unfold signed
      field_simp [aNe]
    have restored := literalComplexAffine_mul_portSign signed port
      (normalize ▸ affine.divide Complex.I source.complexSignature a)
    have restore : (⟨witness.signature.arity, fun word => portSign port word * signed word⟩ :
        SymPlGH.Statement.Signature ℂ 2) = witness.signature.map embed := by
      apply congrArg (fun values => (⟨witness.signature.arity, values⟩ : SymPlGH.Statement.Signature ℂ 2))
      funext word
      change portSign port word * (portSign port word * embed (witness.signature.table word)) = _
      by_cases zero : word port = 0 <;> simp [portSign, zero]
    exact restore ▸ restored

end SymPlGH.Bridge
