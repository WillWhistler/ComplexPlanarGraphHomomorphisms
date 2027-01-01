module

public import SymPlGH.Problem.Binary.BinaryAffineSemanticSupport
public import SymPlGH.Core.Boolean.BooleanModFourPhaseCharacter
public import SymPlGH.Problem.Binary.BinaryNondegenerateWitness
public import SymPlGH.Problem.Binary.BinaryClassifiedForms
/-!
# Nondegenerate endpoint affine signatures

A weighted-equality signature with one zero endpoint is a product of
unary signatures. Therefore both endpoint weights of a nondegenerate
signature are nonzero. The affine phase ratio theorem then places the
endpoint case in the displayed F1 family.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.GHStatement
open SymPlGH.Statement

/-- A Boolean word has no ones exactly when every entry is zero. -/
theorem binaryOneCount_eq_zero_iff_allZero
    {n : ℕ} (x : Fin n → Fin 2) :
    binaryOneCount x = 0 ↔ ∀ i, x i = 0 := by
  classical
  rw [← binaryOneSupport_card]
  constructor
  · intro h i
    have hs : binaryOneSupport x = ∅ := Finset.card_eq_zero.mp h
    have hi : x i ≠ 1 := by
      intro hx
      have himem : i ∈ binaryOneSupport x := by
        simp [binaryOneSupport, hx]
      rw [hs] at himem
      simp at himem
    omega
  · intro h
    have hs : binaryOneSupport x = ∅ := by
      ext i
      simp [binaryOneSupport, h i]
    rw [hs]
    simp

end SymPlGH.GHStatement
