module

public import SymPlGH.Evaluation.Ordinary.StructuralBraid
public import SymPlGH.Evaluation.Parity.LiftHalf

/-!
# The braid relation of an ordinary sheet

See Section 17. At the normal form (core diagonal one) and physical finite raw type, the regular block
of the lift (`exists_regular_block_of_lift`) is a unitary satisfying the triangle law with the
core, so the four-cycle of the structural alphabet satisfies the braid relation in both
variables. At order one the identity matrix is such a unitary.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Parity SymPlGH.Assembly SymPlGH.FiniteType
open SymPlGH.ProjectingSpider
open scoped Matrix

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y))

/-- A unitary satisfying the triangle law with the core of a normalized lift at finite raw
type. -/
theorem exists_triangleLaw_unitary (hdiag : ∀ a, L.core a a = 1) (frt : OrdinaryFRT M) :
    ∃ G : Matrix (Fin L.order) (Fin L.order) ℂ,
      Gᴴ * G = 1 ∧ TriangleLaw (triangleDataOfLift L hdiag).H G := by
  by_cases order : 2 ≤ L.order
  · obtain ⟨G, _, _, hG, _, _, tri, _⟩ := exists_regular_block_of_lift L hdiag order frt
    exact ⟨G, hG, tri⟩
  · have one : ∀ i j : Fin L.order, i = j := fun i j => Fin.ext (by omega)
    refine ⟨1, by simp, ?_⟩
    intro i f s
    rw [one f i, one s i]
    have h : (triangleDataOfLift L hdiag).H i i = 1 := hdiag i
    rw [physicalTriangle, h, Finset.sum_eq_single i]
    · have hn : (L.order : ℂ) = 1 := by
        have : L.order = 1 := by have := L.order_pos; omega
        rw [this, Nat.cast_one]
      simp [hn]
    · intro b _ hb; exact absurd (one b i) hb
    · simp

/-- **The braid relation of an ordinary sheet**, second variable. -/
theorem lift_four_passageNatural (hdiag : ∀ a, L.core a a = 1) (frt : OrdinaryFRT M) :
    PassageNatural (structuralAlphabet (triangleDataOfLift L hdiag)) L.order
      (fun ℓ' => structuralCross (triangleDataOfLift L hdiag) () ℓ')
      ((structuralAlphabet (triangleDataOfLift L hdiag)).read StructuralGen.four) := by
  obtain ⟨G, hG, tri⟩ := exists_triangleLaw_unitary L hdiag frt
  exact four_passageNatural_of_triangleLaw _ G hG tri

/-- **The braid relation of an ordinary sheet**, first variable. -/
theorem lift_four_naturalLeft (hdiag : ∀ a, L.core a a = 1) (frt : OrdinaryFRT M) :
    NaturalLeft (structuralAlphabet (triangleDataOfLift L hdiag))
      (structuralCross (triangleDataOfLift L hdiag))
      ((structuralAlphabet (triangleDataOfLift L hdiag)).read StructuralGen.four) (.letter ()) := by
  obtain ⟨G, hG, tri⟩ := exists_triangleLaw_unitary L hdiag frt
  exact four_naturalLeft_of_triangleLaw _ G hG tri

end SymPlGH.Evaluation.Ordinary
