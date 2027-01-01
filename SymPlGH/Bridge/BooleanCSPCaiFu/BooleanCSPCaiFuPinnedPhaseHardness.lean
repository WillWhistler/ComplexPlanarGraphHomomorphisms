module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuSmallPhaseGram
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuTernaryPhaseAffine
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuParityDouble
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuLemma38BinaryPhase

/-!
# Nonplanar hardness of a full-support phase with pins

A minimal outside-affine section has at most three ports. An odd
mixed coefficient on any face gives the binary Gram terminal. If
all faces are even, the remaining obstruction is the cubic phase
and gives the ternary Gram terminal.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Problem SymPlGH.Core
open SymPlGH.GHStatement (IsCFGWBinaryAffine)

private alias phaseRatioRead := SymPlGH.Bridge.cai_fu_complex_embedded_phase_ratio

private theorem phaseRatioSquare_iff {K : Type} [Field K]
    (embed : K →+* ℂ) (r s : K) (a b : ZMod 4)
    (readR : embed r = fourthPhase Complex.I a) (readS : embed s = fourthPhase Complex.I b) :
    r ^ 2 = s ^ 2 ↔ 2 * (a - b) = 0 := by
  have atPhase : embed (r ^ 2) = embed (s ^ 2) ↔ a + a = b + b := by
    rw [map_pow, map_pow, readR, readS, pow_two, pow_two,
      ← fourthPhase_add Complex.I Complex.I_sq, ← fourthPhase_add Complex.I Complex.I_sq]
    exact (fourthPhase_injective Complex.I Complex.I_sq).eq_iff
  rw [← embed.injective.eq_iff, atPhase, mul_sub, two_mul, two_mul, sub_eq_zero]

private theorem normal_face_words :
    (∀ bit : Fin 2, ∀ word : Fin 2 → Fin 2,
      caiFuSelectedRightFibreWord 2 0 bit word = ![bit, word 0, word 1]) ∧
    (∀ bit : Fin 2, ∀ word : Fin 2 → Fin 2,
      caiFuSelectedRightFibreWord 2 1 bit word = ![word 1, bit, word 0]) ∧
    (∀ bit : Fin 2, ∀ word : Fin 2 → Fin 2,
      caiFuSelectedRightFibreWord 2 2 bit word = ![word 0, word 1, bit]) := by
  decide

private theorem ternary_uniform_phase_hard (P : Presentation 2) (L : WeightedLanguage P.K 2)
    (pins : ∀ bit : Fin 2, NonplanarRealizable L 1 (pinSignature bit))
    (source : CaiFuUniformPhaseTable P L 3)
    (outside : ¬ IsCFGWBinaryAffine Complex.I source.complexSignature) :
    CheckedRawCSPStructuredTuringHard P L := by
  classical
  let face (slot : Fin 3) (bit : Fin 2) := source.literalFibre slot bit (pins bit)
  by_cases bad : ∃ slot bit, (face slot bit).relativeRatio ![0] ^ 2 ≠ (face slot bit).relativeRatio ![1] ^ 2
  · obtain ⟨slot, bit, defect⟩ := bad
    exact (face slot bit).structuredHard_of_binarySquareDefect defect
  have allFaces (slot : Fin 3) (bit : Fin 2) :
      (face slot bit).relativeRatio ![0] ^ 2 = (face slot bit).relativeRatio ![1] ^ 2 := by
    by_contra diff
    exact bad ⟨slot, bit, diff⟩
  obtain ⟨phase, _, exactPhase⟩ := source.exists_complexExponent
  let embed := presentationComplexEmbedding P
  let scalar := embed (source.table (fun _ => 0))
  have scalarNe : scalar ≠ 0 := (map_ne_zero embed).mpr (source.nonzero _)
  have read : ∀ word, embed (source.table word) = scalar * fourthPhase Complex.I (phase word) := exactPhase
  have ratios (tail : Fin 2 → Fin 2) :
      embed (source.relativeRatio tail) = fourthPhase Complex.I
        (phase (Fin.cons 1 tail) - phase (Fin.cons 0 tail)) :=
    phaseRatioRead embed source.table scalar scalarNe phase read _ _
  have evenFace (slot : Fin 3) (bit : Fin 2) :
      2 * caiFuBinaryPhaseDifference (fun word => phase (caiFuSelectedRightFibreWord 2 slot bit word)) = 0 := by
    let f := face slot bit
    let localPhase (word : Fin 2 → Fin 2) := phase (caiFuSelectedRightFibreWord 2 slot bit word)
    have localRead : ∀ word, embed (f.table word) = scalar * fourthPhase Complex.I (localPhase word) :=
      fun word => read (caiFuSelectedRightFibreWord 2 slot bit word)
    have phase0 : embed (f.relativeRatio ![0]) = fourthPhase Complex.I (localPhase ![1,0] - localPhase ![0,0]) :=
      phaseRatioRead embed f.table scalar scalarNe localPhase localRead _ _
    have phase1 : embed (f.relativeRatio ![1]) = fourthPhase Complex.I (localPhase ![1,1] - localPhase ![0,1]) :=
      phaseRatioRead embed f.table scalar scalarNe localPhase localRead _ _
    have parity := (phaseRatioSquare_iff embed _ _ _ _ phase1 phase0).mp (allFaces slot bit).symm
    change 2 * caiFuBinaryPhaseDifference localPhase = 0
    unfold caiFuBinaryPhaseDifference
    linear_combination parity
  have even01 : 2 * (phase ![1,1,0] - phase ![1,0,0] - phase ![0,1,0] + phase ![0,0,0]) = 0 := by
    simpa only [caiFuBinaryPhaseDifference, normal_face_words.2.2, Matrix.cons_val_zero, Matrix.cons_val_one] using evenFace 2 0
  have even02 (middle : Fin 2) :
      2 * (phase ![1,middle,1] - phase ![1,middle,0] - phase ![0,middle,1] + phase ![0,middle,0]) = 0 := by
    have rotated := evenFace 1 middle
    simp only [caiFuBinaryPhaseDifference, normal_face_words.2.1, Matrix.cons_val_zero, Matrix.cons_val_one] at rotated
    linear_combination rotated
  have even12 : 2 * (phase ![0,1,1] - phase ![0,1,0] - phase ![0,0,1] + phase ![0,0,0]) = 0 := by
    simpa only [caiFuBinaryPhaseDifference, normal_face_words.1, Matrix.cons_val_zero, Matrix.cons_val_one] using evenFace 0 0
  have squareB : source.relativeRatio ![0,1] ^ 2 = source.relativeRatio ![0,0] ^ 2 := by
    apply (phaseRatioSquare_iff embed _ _ _ _ (ratios ![0,1]) (ratios ![0,0])).mpr
    change 2 * ((phase ![1,0,1] - phase ![0,0,1]) - (phase ![1,0,0] - phase ![0,0,0])) = 0
    linear_combination even02 0
  have squareC : source.relativeRatio ![1,0] ^ 2 = source.relativeRatio ![0,0] ^ 2 := by
    apply (phaseRatioSquare_iff embed _ _ _ _ (ratios ![1,0]) (ratios ![0,0])).mpr
    change 2 * ((phase ![1,1,0] - phase ![0,1,0]) - (phase ![1,0,0] - phase ![0,0,0])) = 0
    linear_combination even01
  have squareD : source.relativeRatio ![1,1] ^ 2 = source.relativeRatio ![0,0] ^ 2 := by
    apply Eq.trans ?_ squareC
    apply (phaseRatioSquare_iff embed _ _ _ _ (ratios ![1,1]) (ratios ![1,0])).mpr
    change 2 * ((phase ![1,1,1] - phase ![0,1,1]) - (phase ![1,1,0] - phase ![0,1,0])) = 0
    linear_combination even02 1
  apply source.structuredHard_of_ternarySignDefect squareB squareC squareD
  intro equal
  have product := congrArg embed equal
  rw [map_mul, map_mul, ratios, ratios, ratios, ratios,
    ← fourthPhase_add Complex.I Complex.I_sq, ← fourthPhase_add Complex.I Complex.I_sq] at product
  have phaseEqual := fourthPhase_injective Complex.I Complex.I_sq product
  change (phase ![1,1,1] - phase ![0,1,1]) + (phase ![1,0,0] - phase ![0,0,0]) =
    (phase ![1,0,1] - phase ![0,0,1]) + (phase ![1,1,0] - phase ![0,1,0]) at phaseEqual
  have cubic : caiFuTernaryPhaseDifference phase = 0 := by
    unfold caiFuTernaryPhaseDifference
    linear_combination phaseEqual
  exact outside (caiFuTernaryPhase_literalComplexAffine _ scalar phase read even01 (even02 0) even12 cubic)

private theorem signature_eq_of_port_cast {K : Type} {m n : ℕ} (length : m = n)
    (first : (Fin m → Fin 2) → K) (second : (Fin n → Fin 2) → K)
    (same : ∀ word, first word = second (word ∘ Fin.cast length.symm)) :
    (⟨m, first⟩ : SymPlGH.Statement.Signature K 2) = ⟨n, second⟩ := by
  subst n
  exact congrArg (fun values => (⟨m, values⟩ : SymPlGH.Statement.Signature K 2)) (funext same)

/-- Two actual unit pins and an outside-affine full-support table
with uniform fourth powers give unconditional nonplanar hardness. -/
theorem caiFuUniformPhase_structuredHard_of_pins
    (P : Presentation 2) (L : WeightedLanguage P.K 2)
    (pins : ∀ bit : Fin 2, NonplanarRealizable L 1 (pinSignature bit))
    (arity : ℕ) (original : CaiFuUniformPhaseTable P L arity)
    (outside : ¬ IsCFGWBinaryAffine Complex.I original.complexSignature) :
    CheckedRawCSPStructuredTuringHard P L := by
  obtain ⟨small, source, smallWidth, bad⟩ := caiFuUniformPhase_exists_smallNonaffine P L pins arity original outside
  let pad := 3 - small
  have size : small + pad = 3 := by dsimp [pad]; omega
  let selector := Fin.castLE smallWidth
  let lifted : CaiFuUniformPhaseTable P L 3 := {
    table := fun word => source.table (word ∘ selector)
    actual := source.actual.reindex selector
    nonzero := fun word => source.nonzero (word ∘ selector)
    uniform := fun word => source.uniform (word ∘ selector) }
  apply ternary_uniform_phase_hard P L pins lifted
  intro inside
  apply bad
  let table (word : Fin (small + pad) → Fin 2) : ℂ := source.complexSignature.table (word ∘ Fin.castAdd pad)
  have liftedTable : (⟨small + pad, table⟩ : SymPlGH.Statement.Signature ℂ 2) = lifted.complexSignature := by
    change (⟨small + pad, table⟩ : SymPlGH.Statement.Signature ℂ 2) =
      ⟨3, fun word => presentationComplexEmbedding P (source.table (word ∘ selector))⟩
    apply signature_eq_of_port_cast size
    intro word
    rfl
  have h := IsCFGWBinaryAffine.fix_suffix Complex.I table (liftedTable.symm ▸ inside) (fun _ => 0)
  have restrict (word : Fin small → Fin 2) : table (Fin.append word (fun _ => 0)) = source.complexSignature.table word := by
    change source.complexSignature.table (Fin.append word (fun _ => 0) ∘ Fin.castAdd pad) = _
    congr 1
    funext i
    exact Fin.append_left word _ i
  have tableEq : (⟨small, fun word => table (Fin.append word (fun _ => 0))⟩ :
      SymPlGH.Statement.Signature ℂ 2) = source.complexSignature :=
    congrArg (fun weights => (⟨small, weights⟩ : SymPlGH.Statement.Signature ℂ 2)) (funext restrict)
  exact tableEq ▸ h

/-- The literal singleton roster with its two appended unit pins
supplies the pinned hard endpoint without an additional premise. -/
theorem CaiFuUniformPhaseTable.fixedTableWithPins_structuredHard
    {P : Presentation 2} {L : WeightedLanguage P.K 2} {arity : ℕ}
    (source : CaiFuUniformPhaseTable P L arity)
    (outside : ¬ IsCFGWBinaryAffine Complex.I source.complexSignature) :
    CheckedRawCSPStructuredTuringHard P (((fixedTableLanguage source.table).withPin 0).withPin 1) := by
  let L₀ := fixedTableLanguage source.table
  let L₁ := L₀.withPin (0 : Fin 2)
  let pinned := L₁.withPin (1 : Fin 2)
  have generator : NonplanarRealizable L₀ arity source.table :=
    NonplanarRealizable.generator (L := L₀) ⟨0, Nat.zero_lt_one⟩
  have pinActual (bit : Fin 2) : NonplanarRealizable pinned 1 (pinSignature bit) := by
    fin_cases bit
    · exact (NonplanarRealizable.withPin_pin L₀ 0).withPin L₁ 1
    · exact NonplanarRealizable.withPin_pin L₁ 1
  let available : CaiFuUniformPhaseTable P pinned arity :=
    ⟨source.table, (generator.withPin L₀ 0).withPin L₁ 1, source.nonzero, source.uniform⟩
  exact caiFuUniformPhase_structuredHard_of_pins P pinned pinActual arity available outside

end SymPlGH.Bridge
