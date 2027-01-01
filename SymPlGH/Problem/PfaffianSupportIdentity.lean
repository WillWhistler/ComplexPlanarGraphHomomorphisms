module

public import SymPlGH.Algorithm.Pfaffian.PrincipalMinorGrassmannPlucker
public import SymPlGH.Problem.Binary.BinaryMatchgateIdentities

/-!
# Ordered identities for principal-Pfaffian Boolean signatures

The table indexed by the one-set of a Boolean word satisfies the public
ordered matchgate identities. The proof converts a port toggle to a singleton
symmetric difference and enumerates differing ports increasingly, so the
principal-minor relation applies with the sign used by the signature API.
-/

@[expose] public section

namespace SymPlGH.GHStatement
open SymPlGH.Statement
open SymPlGH.Algorithm.Pfaffian
noncomputable section
open scoped symmDiff

/-- Toggling one port changes the support of a binary word by that port. -/
lemma binaryOneSupport_toggleAt {n : ℕ}
    (x : Fin n → Fin 2) (port : Fin n) :
    binaryOneSupport (binaryToggleAt x port) =
      binaryOneSupport x ∆ {port} := by
  have hword : binaryWordOfSupport (binaryOneSupport x) = x := by
    exact (binarySupportEquiv n).left_inv x
  rw [← hword, binaryToggleAt_wordOfSupport,
    binaryOneSupport_wordOfSupport]
  simp only [binaryOneSupport_wordOfSupport]
  by_cases hp : port ∈ binaryOneSupport x
  · rw [binaryToggleSupport, ite_eq_left hp,
      symmDiff_singleton_eq_erase _ _ hp]
  · rw [binaryToggleSupport, ite_eq_right hp,
      symmDiff_singleton_eq_insert _ _ hp]

/-- A port lies in the symmetric difference of two supports exactly when the two words differ
    there. -/
lemma binaryOneSupport_symmDiff_mem {n : ℕ}
    (x y : Fin n → Fin 2) (port : Fin n) :
    port ∈ binaryOneSupport x ∆ binaryOneSupport y ↔
      x port ≠ y port := by
  simp only [Finset.mem_symmDiff, binaryOneSupport,
    Finset.mem_filter, Finset.mem_univ, true_and]
  have hbit : ∀ a b : Fin 2,
      (a = 1 ∧ ¬ b = 1) ∨ (b = 1 ∧ ¬ a = 1) ↔ a ≠ b := by
    decide
  exact hbit _ _

/-- A strictly increasing list of exactly the differing positions of two binary words is the
    ordered enumeration of the symmetric difference of their supports. -/
lemma differingPositions_orderEmbOfFin
    {n m : ℕ}
    (positions : Fin m → Fin n) (hmono : StrictMono positions)
    (x y : Fin n → Fin 2)
    (hdiff : ∀ port : Fin n,
      (∃ t : Fin m, positions t = port) ↔ x port ≠ y port) :
    ∃ hcard : (binaryOneSupport x ∆ binaryOneSupport y).card = m,
      positions =
        (binaryOneSupport x ∆ binaryOneSupport y).orderEmbOfFin hcard := by
  let D := binaryOneSupport x ∆ binaryOneSupport y
  have hDimage : D = Finset.image positions Finset.univ := by
    ext port
    simp only [D, binaryOneSupport_symmDiff_mem,
      Finset.mem_image, Finset.mem_univ, true_and]
    exact (hdiff port).symm
  have hcard : D.card = m := by
    rw [hDimage, Finset.card_image_of_injective _ hmono.injective,
      Finset.card_univ, Fintype.card_fin]
  refine ⟨hcard, ?_⟩
  apply Finset.orderEmbOfFin_unique hcard
  · intro t
    exact (binaryOneSupport_symmDiff_mem x y (positions t)).mpr
      ((hdiff (positions t)).mp ⟨t, rfl⟩)
  · exact hmono

end
end SymPlGH.GHStatement
