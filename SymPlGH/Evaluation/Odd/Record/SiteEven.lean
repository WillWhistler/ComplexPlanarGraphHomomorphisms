module

public import SymPlGH.Evaluation.Odd.Record.Verification

/-!
# Even tensors between words of sites

Lemma 15.16 and Theorem 15.22 (a collection
of even tensors).

A tensor between two words of sites is even when it commutes with the parity operators
(`SiteEven`: its nonzero entries join coordinates of equal parity; then it commutes with the parity
operators, `SiteEven.comm`). The structure maps (`siteMul`, `siteUnit`, `siteSwap`, the identity) are even,
evenness is kept by products, Kronecker products, conjugate transposes, sums and scalars, and the
graded density of a homogeneous spinor is even.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open SymPlGH.Evaluation.Odd.Overlap (SiteAlphabet WordSiteIdx SiteMatrix siteKron siteAdj
  siteSwap siteMul siteUnit parityOp sgn wordParity siteParity siteAppendEquiv)

variable {S : SiteAlphabet}

/-- **An even tensor**: its nonzero entries join coordinates of equal parity. -/
def SiteEven {X Y : List (Fin S.types)} (M : SiteMatrix ℂ S X Y) : Prop :=
  ∀ y x, M y x ≠ 0 → wordParity S y = wordParity S x

/-- **An even tensor commutes with the parity operators.** -/
theorem SiteEven.comm {X Y : List (Fin S.types)} {M : SiteMatrix ℂ S X Y} (hM : SiteEven M) :
    M * parityOp (S := S) X = parityOp (S := S) Y * M := by
  ext y x
  change ∑ z, M y z * parityOp (S := S) X z x = ∑ z, parityOp (S := S) Y y z * M z x
  simp only [parityOp, Matrix.diagonal_apply, mul_ite, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases hne : M y x = 0
  · simp [hne]
  · rw [hM y x hne, mul_comm]

/-- The word parity of a split index is the sum of the parities of its parts. -/
theorem wordParity_append : ∀ (X X' : List (Fin S.types)) (x : WordSiteIdx S (X ++ X')),
    wordParity S x = wordParity S (siteAppendEquiv S X X' x).1 + wordParity S (siteAppendEquiv S X X' x).2
  | [], X', x => by simp [siteAppendEquiv, wordParity]
  | t :: X, X', ⟨a, x⟩ => by
    have := wordParity_append X X' x
    show siteParity S a + wordParity S x = (siteParity S a + wordParity S (siteAppendEquiv S X X' x).1) +
      wordParity S (siteAppendEquiv S X X' x).2
    rw [this, add_assoc]

end SymPlGH.Evaluation.Odd.Record
