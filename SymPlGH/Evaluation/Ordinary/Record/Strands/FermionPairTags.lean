module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.KeyedFibreFacts
public import SymPlGH.Evaluation.Ordinary.FermionPairCup

/-!
# The tags of the letters on the fibre over the pairs

Lemmas 17.27 and 17.16 (statements about labels are read on
`J₀ = J / ⟨f⟩`, with the action of `A_pt / ⟨f⟩ = Γ`).

Families of tags on the regular fibre with the move of a fermion, read block by block on the fibre over the pairs
(`liftPair`), are families of tags there (`pair_tag_families`): complete families of orthogonal projections whose rank is
at most the sum of the ranks of their two blocks (`rank_liftPair_le`), supported on the tagged letters where the right
pair is the left pair moved by the grade of the tag, when every block is.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary Matrix

namespace Ribbon

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  (R : RegularFermionFibre F J₀)

/-- The rank of a sum of matrices is at most the sum of the ranks. -/
theorem matrix_rank_add_le {m n : Type} [Fintype m] [Fintype n] (A B : Matrix m n ℂ) :
    (A + B).rank ≤ A.rank + B.rank := by
  simp only [← Matrix.finrank_range_mulVecLin]
  have h : (A + B).mulVecLin = A.mulVecLin + B.mulVecLin := by
    ext v i
    simp
  rw [h]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

/-- **The rank of a family read on the fibre over the pairs** is at most the sum of the ranks of its two blocks. -/
theorem rank_liftPair_le {X : Word L} (H : ∀ a c : J₀ × Bool, Matrix (R.Idx X a c) (R.Idx X a c) ℂ) (a c : J₀) :
    (R.liftPair H a c).rank ≤ (H (a, false) (c, false)).rank + (H (a, false) (c, true)).rank := by
  have e : R.liftPair H a c = R.liftPair H a c * R.expProj X false a c + R.liftPair H a c * R.expProj X true a c := by
    rw [← Matrix.mul_add, show R.expProj X false a c + R.expProj X true a c = 1 by
      rw [← R.expProj_sum X a c, Fintype.sum_bool, add_comm], Matrix.mul_one]
  rw [e]
  exact (matrix_rank_add_le _ _).trans (add_le_add (R.rank_liftPair_expProj H false a c)
    (R.rank_liftPair_expProj H true a c))

/-- **Tags on the regular fibre are tags on the fibre over the pairs**, with the rank bounded by the sums of the ranks
of the two blocks and the grades moving the pairs. -/
theorem pair_tag_families {G : Type} [_root_.Group G] [MulAction G J₀] {Gy : L → Type} [∀ y, Fintype (Gy y)]
    [∀ y, DecidableEq (Gy y)]
    (Tf : ∀ y, Gy y → ∀ a c : J₀ × Bool, Matrix (R.Idx (.letter y) a c) (R.Idx (.letter y) a c) ℂ)
    (M : L → ℕ) (grOf : ∀ y, Gy y → G) (tagged : L → Prop)
    (hadj : ∀ y g a c, (Tf y g a c)ᴴ = Tf y g a c) (hidem : ∀ y g a c, Tf y g a c * Tf y g a c = Tf y g a c)
    (horth : ∀ y g h a c, g ≠ h → Tf y g a c * Tf y h a c = 0) (hsum : ∀ y a c, ∑ g, Tf y g a c = 1)
    (hrank : ∀ y g (a c : J₀), (Tf y g (a, false) (c, false)).rank + (Tf y g (a, false) (c, true)).rank ≤ M y)
    (hshift : ∀ y, tagged y → ∀ g (a c : J₀) s, Tf y g (a, false) (c, s) ≠ 0 → c = grOf y g • a) :
    TagFamilies R.pairFibre Gy (fun y g => R.liftPair (Tf y g)) M grOf tagged where
  adjoint y g a b := by
    rw [← R.liftPair_conjTranspose]
    exact R.liftPair_congr _ _ (hadj y g) a b
  idem y g a b := by
    rw [← R.liftPair_mul]
    exact R.liftPair_congr _ _ (hidem y g) a b
  orth y g h a b hgh := by
    rw [← R.liftPair_mul, R.liftPair_congr _ _ (fun a c => horth y g h a c hgh), R.liftPair_zero]
  sum y a b := by
    rw [← R.liftPair_sum, R.liftPair_congr _ _ (fun a c => by rw [hsum y a c]), R.liftPair_one]
  rank y g a b := (rank_liftPair_le R (Tf y g) a b).trans (hrank y g a b)
  shift y hy g a b hne := by
    by_contra hc
    apply hne
    have h0 : ∀ s, Tf y g (a, false) (b, s) = 0 := fun s => by
      by_contra h
      exact hc (hshift y hy g a b s h)
    show blockDiagonal' (fun s => Tf y g (a, false) (b, s)) = 0
    rw [show (fun s => Tf y g (a, false) (b, s)) = fun _ => 0 from funext h0]
    exact blockDiagonal'_zero

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
