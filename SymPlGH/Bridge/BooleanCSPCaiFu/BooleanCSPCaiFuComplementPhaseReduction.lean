module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuAffineSupportProjection
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuComplementIsingHardness
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuComplementShift
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuComplementSupportMarginal
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuHadamardComplementBinary

/-!
# Reduction to full-support fourth-root phases for Theorem 5.7(C)

The support and Ising terminals discharge two complement-covariant
cases. A zero vacuum yields an actual scaled disequality, so a fixed
word shift puts a supported entry at zero. In the residual case the
affine support projection leaves a realized full-support obstruction.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Problem
open SymPlGH.GHStatement (IsCFGWBinaryAffine IsBinaryAffineSupport binaryXor binaryXor_zero_left
  binaryXorShiftSignature isCFGWBinaryAffine_xorShift_iff)

/-- The remaining nonplanar phase obstruction after checking support
and fourth powers. Every entry is a common scalar times a fourth root
of unity, and the table is still outside the literal affine class. -/
structure CaiFuFullSupportPhaseWitness (P : Presentation 2) (L : WeightedLanguage P.K 2) where
  signature : SymPlGH.Statement.Signature P.K 2
  actual : NonplanarRealizable L signature.arity signature.table
  nonzero : ∀ word, signature.table word ≠ 0
  uniform : ∀ word, signature.table word ^ 4 = signature.table (fun _ => 0) ^ 4
  sign : P.K
  signSquare : sign ^ 2 = 1
  complement : ∀ word, signature.table (fun i => word i + 1) = sign * signature.table word
  outside : ¬ IsCFGWBinaryAffine Complex.I (signature.map (presentationComplexEmbedding P))

private theorem complementHardOrFullSupport_of_vacuum
    (P : Presentation 2) (L : WeightedLanguage P.K 2) (sig : SymPlGH.Statement.Signature P.K 2)
    (actual : NonplanarRealizable L sig.arity sig.table)
    (sign : P.K) (signSquare : sign ^ 2 = 1)
    (covariant : ∀ word, sig.table (fun i => word i + 1) = sign * sig.table word)
    (vacuum : sig.table (fun _ => 0) ≠ 0)
    (outside : ¬ IsCFGWBinaryAffine Complex.I (sig.map (presentationComplexEmbedding P))) :
    CheckedRawCSPStructuredTuringHard P L ∨ Nonempty (CaiFuFullSupportPhaseWitness P L) := by
  classical
  by_cases different : ∃ word, sig.table word ≠ 0 ∧ sig.table word ^ 4 ≠ sig.table (fun _ => 0) ^ 4
  · obtain ⟨word, nonzero, unequal⟩ := different
    exact Or.inl (caiFuComplementCovariant_structuredHard_of_unequalFourthPowers P L sig actual
      sign signSquare covariant vacuum word nonzero unequal)
  have uniform (word : Fin sig.arity → Fin 2) (nonzero : sig.table word ≠ 0) :
      sig.table word ^ 4 = sig.table (fun _ => 0) ^ 4 := by
    by_contra bad
    exact different ⟨word, nonzero, bad⟩
  have signNe : sign ≠ 0 := by
    intro zero
    simp [zero] at signSquare
  by_cases support : IsBinaryAffineSupport sig
  · obtain ⟨chart⟩ := support.exists_coordinateChart sig vacuum
    right
    refine ⟨⟨chart.projectedSignature, chart.projected_realizable L actual,
      chart.projected_nonzero, ?_, sign, signSquare, chart.projected_complement sign signNe covariant,
      fun affine => outside (chart.projected_affine_reflect _ support affine)⟩⟩
    intro word
    rw [chart.projected_vacuum]
    exact uniform _ (chart.projected_nonzero word)
  · have complement (word : Fin sig.arity → Fin 2) :
        sig.table (fun i => word i + 1) ≠ 0 ↔ sig.table word ≠ 0 := by
      rw [covariant]
      exact ⟨fun nz z => nz (by rw [z, mul_zero]), mul_ne_zero signNe⟩
    exact Or.inl (caiFuComplementSupport_structuredHard_of_uniformPower P L sig actual vacuum
      complement support 4 (by decide) uniform)

/-- A realized complement-covariant outside-affine table gives
unconditional checked nonplanar hardness or a specified full-support
fourth-root phase obstruction in the same original language. -/
theorem caiFuComplementCovariant_hardOrFullSupportPhase
    (P : Presentation 2) (L : WeightedLanguage P.K 2) (sig : SymPlGH.Statement.Signature P.K 2)
    (actual : NonplanarRealizable L sig.arity sig.table)
    (sign : P.K) (signSquare : sign ^ 2 = 1)
    (covariant : ∀ word, sig.table (fun i => word i + 1) = sign * sig.table word)
    (outside : ¬ IsCFGWBinaryAffine Complex.I (sig.map (presentationComplexEmbedding P))) :
    CheckedRawCSPStructuredTuringHard P L ∨ Nonempty (CaiFuFullSupportPhaseWitness P L) := by
  classical
  by_cases vacuum : sig.table (fun _ => 0) ≠ 0
  · exact complementHardOrFullSupport_of_vacuum P L sig actual sign signSquare covariant vacuum outside
  have witness : ∃ word, sig.table word ≠ 0 := by
    by_contra zero
    apply outside
    refine ⟨0, [], [], fun word => ?_⟩
    have value : sig.table word = 0 := not_ne_iff.mp (fun nonzero => zero ⟨word, nonzero⟩)
    change presentationComplexEmbedding P (sig.table word) = if _ then _ else _
    simp [value]
  obtain ⟨point, nonzero⟩ := witness
  have actualNeq := caiFuComplementCovariant_scaledDisequality_realizable L sig.table actual sign signSquare
    (not_ne_iff.mp vacuum) covariant point nonzero
  obtain ⟨factor, factorNe, actualShift⟩ := caiFuNonplanarXorShift_of_scaledDisequality L sig.table actual
    (sig.table point ^ 2) (pow_ne_zero 2 nonzero) actualNeq point
  let shifted : SymPlGH.Statement.Signature P.K 2 :=
    ⟨sig.arity, fun word => factor * sig.table (binaryXor word point)⟩
  have shiftedVacuum : shifted.table (fun _ => 0) ≠ 0 := by
    change factor * sig.table (binaryXor (fun _ => 0) point) ≠ 0
    rw [binaryXor_zero_left]
    exact mul_ne_zero factorNe nonzero
  have shiftedCovariant (word : Fin sig.arity → Fin 2) :
      shifted.table (fun i => word i + 1) = sign * shifted.table word := by
    have commute : binaryXor (fun i => word i + 1) point = fun i => binaryXor word point i + 1 := by
      funext i
      simp [binaryXor, add_assoc, add_comm]
    change factor * sig.table (binaryXor (fun i => word i + 1) point) =
      sign * (factor * sig.table (binaryXor word point))
    rw [commute, covariant]
    ring
  let embed := presentationComplexEmbedding P
  have shiftedOutside : ¬ IsCFGWBinaryAffine Complex.I (shifted.map embed) := by
    intro inside
    have cancelled := inside.divide Complex.I (shifted.map embed) (embed factor)
    have normalize : (⟨sig.arity, fun word => (shifted.map embed).table word / embed factor⟩ :
        SymPlGH.Statement.Signature ℂ 2) = binaryXorShiftSignature (sig.map embed) point := by
      apply congrArg (fun table => (⟨sig.arity, table⟩ : SymPlGH.Statement.Signature ℂ 2))
      funext word
      change embed (factor * sig.table (binaryXor word point)) / embed factor =
        embed (sig.table (binaryXor word point))
      rw [map_mul, mul_comm, mul_div_cancel_right₀ _ ((map_ne_zero embed).mpr factorNe)]
    exact outside ((isCFGWBinaryAffine_xorShift_iff Complex.I (sig.map embed) point).mp (normalize ▸ cancelled))
  exact complementHardOrFullSupport_of_vacuum P L shifted actualShift sign signSquare shiftedCovariant
    shiftedVacuum shiftedOutside

end SymPlGH.Bridge
