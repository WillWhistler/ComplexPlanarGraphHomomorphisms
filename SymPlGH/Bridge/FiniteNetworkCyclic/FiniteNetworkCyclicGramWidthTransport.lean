module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicGramRadicalSemanticBridge

/-!
# Transport between verified physical Gram and Smith generator widths

The accepted square has one row per printed Smith generator. The two
width expressions arise from different physical lists; a checked
length equality gives an additive equivalence of their coefficient
groups. This preserves the semantic lift, Gram entries, and kernel
cardinality without identifying dependent `Fin` types by automation.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Core
open scoped Classical

/-- Reindex a cyclic coefficient word along an equality of its two
physically established widths. -/
def coefficientWidthAddEquiv
    (modulus n k : ℕ) (hwidth : n = k) :
    (Fin n → ZMod modulus) ≃+
      (Fin k → ZMod modulus) := by
  cases hwidth
  exact AddEquiv.refl _

/-- The width equivalence sends unit vectors to unit vectors. -/
@[simp] theorem coefficientWidthAddEquiv_unit
    (modulus n k : ℕ) (hwidth : n = k)
    (row : Fin n) :
    coefficientWidthAddEquiv modulus n k hwidth
        (groupCopyCyclicUnit modulus n row) =
      groupCopyCyclicUnit modulus k
        (Fin.cast hwidth row) := by
  cases hwidth
  rfl

/-- Reindexing the source word preserves surjectivity of the
semantic generator lift. -/
theorem coefficientWidthLift_surjective
    {B : Type*} [AddCommGroup B]
    (modulus n k : ℕ) (hwidth : n = k)
    (generatorLift : (Fin k → ZMod modulus) →+ B)
    (hsurjective : Function.Surjective generatorLift) :
    Function.Surjective
      (generatorLift.comp
        (coefficientWidthAddEquiv modulus n k
          hwidth).toAddMonoidHom) := by
  intro value
  obtain ⟨word, hword⟩ := hsurjective value
  refine ⟨(coefficientWidthAddEquiv modulus n k
    hwidth).symm word, ?_⟩
  simpa using hword

/-- A transported lift has exactly the same coefficient-relation
cardinality, including arbitrarily redundant generator lists. -/
theorem coefficientWidthLift_ker_card
    {B : Type*} [AddCommGroup B]
    (modulus n k : ℕ) (hwidth : n = k)
    (generatorLift : (Fin k → ZMod modulus) →+ B) :
    Nat.card
      (generatorLift.comp
        (coefficientWidthAddEquiv modulus n k
          hwidth).toAddMonoidHom).ker =
      Nat.card generatorLift.ker := by
  let e := coefficientWidthAddEquiv modulus n k hwidth
  exact Nat.card_congr (Equiv.subtypeEquiv e.toEquiv
    (fun word => by
      change generatorLift (e word) = 0 ↔
        generatorLift (e word) = 0
      rfl))

/-- The Gram entry of the reindexed lift is the original entry at
the corresponding Smith generator positions. -/
theorem coefficientWidthLift_gram
    {X : Type*} [AddCommGroup X]
    (L : AddSubgroup X) (phase : L → ℂ)
    (modulus n k : ℕ) (hwidth : n = k)
    (generatorLift : (Fin k → ZMod modulus) →+ L)
    (first second : Fin n) :
    groupCopyGeneratorGram L phase modulus n
        (generatorLift.comp
          (coefficientWidthAddEquiv modulus n k
            hwidth).toAddMonoidHom) first second =
      groupCopyGeneratorGram L phase modulus k
        generatorLift
        (Fin.cast hwidth first)
        (Fin.cast hwidth second) := by
  cases hwidth
  rfl

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
