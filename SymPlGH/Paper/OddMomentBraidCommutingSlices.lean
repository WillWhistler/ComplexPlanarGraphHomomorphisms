module

public import SymPlGH.Evaluation.Ordinary.StructuralBraidLift

/-!
# The braid relation from commuting slices (Lemma 17.4)

Let `H` be a symmetric Hadamard matrix with unit diagonal (`TriangleData`) whose slices
`U_a` commute. Then the four-cycle `P` of `H` passes the colour wire on either side: it satisfies
the braid relation `(P ⊗ 1)(1 ⊗ P)(P ⊗ 1) = (1 ⊗ P)(P ⊗ 1)(1 ⊗ P)`, in its two naturality forms
(`braid_passageNatural_of_commute`, `braid_naturalLeft_of_commute`).

The commuting slices have a common orthonormal eigenbasis, whose matrix `G` is a unitary
satisfying the triangle law with `H` (Lemma 16.4); at order one `G = 1`. The braid
relation then follows from the triangle law.

Under the standing hypotheses finite type makes the slices commute (Lemma 16.3), which gives
back the forms at an ordinary sheet of finite type (`lift_four_passageNatural'`,
`lift_four_naturalLeft'`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.OddMoment

open SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Parity SymPlGH.Decision.Spaces Word
open SymPlGH.Assembly SymPlGH.FiniteType SymPlGH.ProjectingSpider
open scoped Matrix

section Commuting

variable {n : ℕ} (D : TriangleData n)

/-- The unit-diagonal Hadamard matrix with commuting slices as a projecting half. -/
def projectingHalfOfCommute (order : 2 ≤ n) (comm : ∀ a b : Fin n, Commute (D.U a) (D.U b)) :
    ProjectingHalf n where
  H := D.H
  scale := D.scale
  order_ge_two := order
  scale_sq := D.scale_sq
  scale_real := D.scale_real
  symmetric := D.symmetric
  diagonal_one := D.diagonal_one
  row_hadamard := D.row_hadamard
  entry_unit := D.entry_unit
  slices_commute := comm

/-- **Commuting slices give a unitary with the triangle law** (Lemma 16.4): the
matrix of a common orthonormal eigenbasis of the slices; the identity at order one. -/
theorem exists_triangleLaw_unitary_of_commute (comm : ∀ a b : Fin n, Commute (D.U a) (D.U b)) :
    ∃ G : Matrix (Fin n) (Fin n) ℂ, Gᴴ * G = 1 ∧ TriangleLaw D.H G := by
  by_cases order : 2 ≤ n
  · let P := projectingHalfOfCommute D order comm
    obtain ⟨b, values, hb⟩ := P.exists_sliceOrthonormalBasis
    exact ⟨regularBasisMatrix b, P.regularBasisMatrix_unitary_left b values hb,
      P.triangleLaw_of_sliceEigenbasis b values hb⟩
  · have one : ∀ i j : Fin n, i = j := fun i j => Fin.ext (by omega)
    refine ⟨1, by simp, ?_⟩
    intro i f s
    rw [one f i, one s i]
    rw [physicalTriangle, D.diagonal_one i, Finset.sum_eq_single i]
    · have hn : (n : ℂ) = 1 := by
        have : n = 1 := by have := D.order_pos; omega
        rw [this, Nat.cast_one]
      simp [hn]
    · intro b _ hb; exact absurd (one b i) hb
    · simp

/-- **The braid relation** (Lemma 17.4), second variable: for a symmetric Hadamard matrix
with unit diagonal whose slices commute, the four-cycle passes the colour wire through the
four-cycle. -/
theorem braid_passageNatural_of_commute (comm : ∀ a b : Fin n, Commute (D.U a) (D.U b)) :
    PassageNatural (structuralAlphabet D) n (fun ℓ' => structuralCross D () ℓ')
      ((structuralAlphabet D).read StructuralGen.four) := by
  obtain ⟨G, hG, tri⟩ := exists_triangleLaw_unitary_of_commute D comm
  exact four_passageNatural_of_triangleLaw D G hG tri

/-- **The braid relation** (Lemma 17.4), first variable. -/
theorem braid_naturalLeft_of_commute (comm : ∀ a b : Fin n, Commute (D.U a) (D.U b)) :
    NaturalLeft (structuralAlphabet D) (structuralCross D)
      ((structuralAlphabet D).read StructuralGen.four) (.letter ()) := by
  obtain ⟨G, hG, tri⟩ := exists_triangleLaw_unitary_of_commute D comm
  exact four_naturalLeft_of_triangleLaw D G hG tri

end Commuting

section Sheet

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y))

/-- The braid relation of an ordinary sheet of finite type, second variable: the case of
Lemma 17.4 in which finite type makes the slices commute (Lemma 16.3). -/
theorem lift_four_passageNatural' (hdiag : ∀ a, L.core a a = 1) (frt : OrdinaryFRT M) :
    PassageNatural (structuralAlphabet (triangleDataOfLift L hdiag)) L.order
      (fun ℓ' => structuralCross (triangleDataOfLift L hdiag) () ℓ')
      ((structuralAlphabet (triangleDataOfLift L hdiag)).read StructuralGen.four) :=
  braid_passageNatural_of_commute _ (commute_of_ordinaryFRT L hdiag frt)

/-- The braid relation of an ordinary sheet of finite type, first variable. -/
theorem lift_four_naturalLeft' (hdiag : ∀ a, L.core a a = 1) (frt : OrdinaryFRT M) :
    NaturalLeft (structuralAlphabet (triangleDataOfLift L hdiag))
      (structuralCross (triangleDataOfLift L hdiag))
      ((structuralAlphabet (triangleDataOfLift L hdiag)).read StructuralGen.four) (.letter ()) :=
  braid_naturalLeft_of_commute _ (commute_of_ordinaryFRT L hdiag frt)

end Sheet

end SymPlGH.Paper.OddMoment

end
