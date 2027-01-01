module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuComplementSignCorrection
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuHadamardAffineField
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuHadamardComplement
public import SymPlGH.Bridge.Challenge.ChallengeSemantics

/-!
# The nonplanar obstruction at a named original right label

The right Hadamard transform preserves the right label and each
ordered port. One original fixed-parity outside-affine row gives
hardness or a realized complement-invariant uniform-phase table
over the complete transformed right roster.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Problem SymPlGH.Core.CaiFu
open SymPlGH.GHStatement (IsCFGWBinaryAffine)

private theorem rightTable_heq {K : Type} (first second : SymPlGH.Statement.Signature K 2)
    (same : first = second) : HEq first.table second.table := by
  subst second
  rfl

/-- The exact transformed language needed for the Theorem 5.7
crossover already realizes the obstruction from any named
original right label of fixed parity outside the affine class. -/
theorem caiFuNamedParityNonaffine_transformedCSP_hardOrInvariantPhase
    (P : Presentation 2) (label : Fin P.palette.right.length) (parity : Fin 2)
    (supported : let source := P.palette.right.get label; ∀ word,
      booleanHammingWeight word % 2 ≠ parity.val → source.table word = 0)
    (outside : ¬ IsCFGWBinaryAffine Complex.I ((P.palette.right.get label).map (presentationComplexEmbedding P))) :
    let Q := Holographic.presentation P (caiFuHadamardMatrix (F := P.K))
    let L := languageOfList Q.palette.right
    CheckedRawCSPStructuredTuringHard Q L ∨
      ∃ (arity : ℕ) (source : CaiFuUniformPhaseTable Q L arity),
        (∀ word, source.table (fun i => word i + 1) = source.table word) ∧
          ¬ IsCFGWBinaryAffine Complex.I source.complexSignature := by
  let _ : CharZero P.K := algebraRat.charZero P.K
  let H := caiFuHadamardMatrix (F := P.K)
  let Q := Holographic.presentation P H
  let L := languageOfList Q.palette.right
  let f := P.palette.right.get label
  let transformed : SymPlGH.Statement.Signature Q.K 2 := Holographic.rightSignature H f
  let index : Fin L.signatureCount := ⟨label.val, by
    change label.val < (P.palette.right.map (Holographic.rightSignature H)).length
    simpa only [List.length_map] using label.isLt⟩
  have lookup : Q.palette.right.get index = transformed := by
    change (P.palette.right.map (Holographic.rightSignature H))[label.val] = _
    rw [List.getElem_map]
    rfl
  have actual : NonplanarRealizable L transformed.arity transformed.table :=
    NonplanarRealizable.of_heq L (congrArg SymPlGH.Statement.Signature.arity lookup)
      (rightTable_heq _ _ lookup) (NonplanarRealizable.generator index)
  let sign : Q.K := (-1 : Q.K) ^ parity.val
  have signSquare : sign ^ 2 = 1 := by
    change ((-1 : Q.K) ^ parity.val) ^ 2 = 1
    rw [← pow_mul, mul_comm parity.val 2, pow_mul]
    simp
  have covariant : ∀ word, transformed.table (fun i => word i + 1) = sign * transformed.table word :=
    caiFuRightHadamard_globalComplement f parity supported
  have outsideTransformed : ¬ IsCFGWBinaryAffine Complex.I (transformed.map (presentationComplexEmbedding Q)) :=
    fun affine => outside ((caiFuRightHadamard_literalComplexAffine_iff P f).mp affine)
  rcases caiFuComplementCovariant_hardOrFullSupportPhase Q L transformed actual sign signSquare
      covariant outsideTransformed with hard | residual
  · exact Or.inl hard
  · obtain ⟨witness⟩ := residual
    obtain ⟨source, invariant, bad⟩ := witness.exists_complementInvariant
    exact Or.inr ⟨_, source, invariant, bad⟩

end SymPlGH.Bridge
