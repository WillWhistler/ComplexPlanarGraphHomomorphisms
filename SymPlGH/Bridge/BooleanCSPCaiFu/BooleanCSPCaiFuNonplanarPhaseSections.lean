module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuLemma217PhysicalSections
public import SymPlGH.Problem.Nonplanar.NonplanarPinHeredity
public import SymPlGH.Problem.Nonplanar.NonplanarSumFirst

/-!
# Pinned sections of full-support fourth-root phases

An actual unit pin realizes the same ordered fibre used by the
planar phase criterion. Applying that criterion descends a realized
outside-affine full-support table to at most three ports.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Problem SymPlGH.Core
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.GHStatement (IsCFGWBinaryAffine IsBinaryAffineSupport BinaryAffineCoordinateChart
  binaryWordBits binaryWordBitsEquiv)
open scoped BigOperators

/-- A realized Boolean table with a common nonzero fourth power. -/
structure CaiFuUniformPhaseTable (P : Presentation 2) (L : WeightedLanguage P.K 2) (arity : ℕ) where
  table : (Fin arity → Fin 2) → P.K
  actual : NonplanarRealizable L arity table
  nonzero : ∀ word, table word ≠ 0
  uniform : ∀ word, table word ^ 4 = table (fun _ => 0) ^ 4

/-- The complex signature of a uniform phase table. -/
noncomputable def CaiFuUniformPhaseTable.complexSignature
    {P : Presentation 2} {L : WeightedLanguage P.K 2} {arity : ℕ}
    (source : CaiFuUniformPhaseTable P L arity) : SymPlGH.Statement.Signature ℂ 2 :=
  ⟨arity, fun word => presentationComplexEmbedding P (source.table word)⟩

/-- Exact cylindrical restriction by a literal, actually realized pin. -/
theorem caiFuNonplanarRealizable_literalFibre
    {K : Type} [Field K] (L : WeightedLanguage K 2) (n : ℕ)
    (table : (Fin (n + 2) → Fin 2) → K) (actual : NonplanarRealizable L (n + 2) table)
    (slot : Fin (n + 2)) (bit : Fin 2) (pin : NonplanarRealizable L 1 (pinSignature bit)) :
    NonplanarRealizable L (n + 1) (caiFuLiteralFibreSignature n table slot bit).table := by
  let steps := (n + 2) - slot.val
  let moved (x : Fin (n + 2) → Fin 2) := table (x ∘ ((finRotate (n + 2))^[steps]))
  let weighted (x : Fin (n + 2) → Fin 2) := moved x * pinSignature bit (fun _ => x 0)
  have actualWeighted : NonplanarRealizable L (n + 2) weighted :=
    (actual.reindex ((finRotate (n + 2))^[steps])).mul (pin.reindex (fun _ => 0))
  have read : nonplanarSumFirst weighted = (caiFuLiteralFibreSignature n table slot bit).table := by
    funext tail
    change (∑ colour : Fin 2, weighted (Fin.cons colour tail)) = table (caiFuSelectedRightFibreWord (n + 1) slot bit tail)
    rw [Finset.sum_eq_single_of_mem bit (Finset.mem_univ _)]
    · change moved (Fin.cons bit tail) * pinSignature bit (fun _ => bit) = _
      have pinOne : pinSignature (F := K) bit (fun _ => bit) = 1 := by
        simp [pinSignature]
      rw [pinOne, mul_one]
      change table (Fin.cons bit tail ∘ ((finRotate (n + 2))^[steps])) =
        table (rotateAssignmentN steps (Fin.cons bit tail))
      rw [rotateAssignmentN_eq_iterate]
    · intro colour _ different
      change moved (Fin.cons colour tail) * pinSignature bit (fun _ => colour) = 0
      have pinZero : pinSignature (F := K) bit (fun _ => colour) = 0 := by
        simp [pinSignature, different]
      rw [pinZero, mul_zero]
  exact read ▸ actualWeighted.sum_first L

/-- Read a full-support uniform phase as powers of the literal
complex fourth root, normalized at the vacuum. -/
theorem CaiFuUniformPhaseTable.exists_complexExponent
    {P : Presentation 2} {L : WeightedLanguage P.K 2} {arity : ℕ}
    (source : CaiFuUniformPhaseTable P L arity) :
    ∃ exponent : (Fin arity → Fin 2) → ZMod 4, exponent (fun _ => 0) = 0 ∧
      ∀ word, source.complexSignature.table word = source.complexSignature.table (fun _ => 0) *
        fourthPhase Complex.I (exponent word) := by
  let embed := presentationComplexEmbedding P
  let base := embed (source.table (fun _ => 0))
  have baseNe : base ≠ 0 := (map_ne_zero embed).mpr (source.nonzero _)
  have root (word : Fin arity → Fin 2) : (embed (source.table word) / base) ^ 4 = 1 := by
    rw [div_pow]
    have powers := congrArg embed (source.uniform word)
    simpa only [base, map_pow] using div_eq_one_iff_eq (pow_ne_zero 4 baseNe) |>.mpr
      (by simpa only [base, map_pow] using powers)
  choose exponent read using fun word => exists_fourthPhase_of_pow_four_eq_one Complex.I Complex.I_sq
    (embed (source.table word) / base) (root word)
  refine ⟨exponent, ?_, fun word => ?_⟩
  · apply fourthPhase_injective Complex.I Complex.I_sq
    simpa only [base, div_self baseNe, fourthPhase_zero] using (read (fun _ => 0)).symm
  · change (Fin arity → Fin 2) at word
    change embed (source.table word) = base * fourthPhase Complex.I (exponent word)
    rw [← read, mul_comm, div_mul_cancel₀ _ baseNe]

/-- The realized section with its inherited common fourth power. -/
noncomputable def CaiFuUniformPhaseTable.literalFibre
    {P : Presentation 2} {L : WeightedLanguage P.K 2} {n : ℕ}
    (source : CaiFuUniformPhaseTable P L (n + 2)) (slot : Fin (n + 2)) (bit : Fin 2)
    (pin : NonplanarRealizable L 1 (pinSignature bit)) : CaiFuUniformPhaseTable P L (n + 1) where
  table := (caiFuLiteralFibreSignature n source.table slot bit).table
  actual := caiFuNonplanarRealizable_literalFibre L n source.table source.actual slot bit pin
  nonzero := fun word => source.nonzero (caiFuSelectedRightFibreWord (n + 1) slot bit word)
  uniform := fun word => (source.uniform (caiFuSelectedRightFibreWord (n + 1) slot bit word)).trans
    (source.uniform (caiFuSelectedRightFibreWord (n + 1) slot bit (fun _ => 0))).symm

private theorem fourthRootAffine_of_all_fibres
    (P : Presentation 2) (L : WeightedLanguage P.K 2) (n : ℕ) (large : 2 ≤ n)
    (source : CaiFuUniformPhaseTable P L (n + 2))
    (affine : ∀ slot bit, IsCFGWBinaryAffine Complex.I
      (caiFuLiteralFibreSignature n source.complexSignature.table slot bit)) :
    IsCFGWBinaryAffine Complex.I source.complexSignature := by
  let values (word : Fin (n + 2) → Fin 2) := presentationComplexEmbedding P (source.table word)
  let complex : SymPlGH.Statement.Signature ℂ 2 := ⟨n + 2, values⟩
  have nonzero (word : Fin (n + 2) → Fin 2) : values word ≠ 0 :=
    (map_ne_zero (presentationComplexEmbedding P)).mpr (source.nonzero word)
  let chart : BinaryAffineCoordinateChart complex := {
    dimension := n + 2
    ports := Function.Embedding.refl (Fin (n + 2))
    lift := LinearMap.id
    selected := fun _ _ => rfl
    support_iff := by
      intro word
      exact ⟨fun _ => ⟨binaryWordBits word, rfl⟩, fun _ => nonzero word⟩ }
  have support : IsBinaryAffineSupport complex := by
    refine ⟨[], fun word => ⟨fun _ row present => ?_, fun _ => nonzero word⟩⟩
    cases present
  obtain ⟨exponent, zero, read⟩ := source.exists_complexExponent
  let normalized (bits : Fin chart.dimension → ZMod 2) := exponent (chart.word bits)
  have normalizedZero : normalized 0 = 0 := by
    change exponent (chart.word 0) = 0
    rw [chart.word_zero, zero]
  exact caiFuFourthRootAffineSupport_of_tableSections n (n + 1) (by omega) values support chart rfl
    (values (fun _ => 0)) (nonzero _) normalized normalizedZero (fun bits => read (chart.word bits))
    (fun i => affine (chart.ports i) 0) (affine (chart.ports 0) 1)

/-- Repeated literal pins reduce any outside-affine uniform phase
in a fixed language to a realized full-support table of arity ≤ 3. -/
theorem caiFuUniformPhase_exists_smallNonaffine
    (P : Presentation 2) (L : WeightedLanguage P.K 2)
    (pins : ∀ bit : Fin 2, NonplanarRealizable L 1 (pinSignature bit))
    (arity : ℕ) (source : CaiFuUniformPhaseTable P L arity)
    (outside : ¬ IsCFGWBinaryAffine Complex.I source.complexSignature) :
    ∃ (small : ℕ) (result : CaiFuUniformPhaseTable P L small),
      small ≤ 3 ∧ ¬ IsCFGWBinaryAffine Complex.I result.complexSignature := by
  classical
  induction arity using Nat.strong_induction_on with
  | ind arity prior =>
    by_cases small : arity ≤ 3
    · exact ⟨arity, source, small, outside⟩
    obtain ⟨n, length⟩ : ∃ n, arity = n + 2 := ⟨arity - 2, by omega⟩
    subst arity
    have obstructions : ∃ slot bit, ¬ IsCFGWBinaryAffine Complex.I
        (caiFuLiteralFibreSignature n source.complexSignature.table slot bit) := by
      by_contra absent
      apply outside
      exact fourthRootAffine_of_all_fibres P L n (by omega) source
        (fun slot bit => Classical.byContradiction fun contra => absent ⟨slot, bit, contra⟩)
    obtain ⟨slot, bit, bad⟩ := obstructions
    exact prior (n + 1) (by omega) (source.literalFibre slot bit (pins bit)) bad

end SymPlGH.Bridge
