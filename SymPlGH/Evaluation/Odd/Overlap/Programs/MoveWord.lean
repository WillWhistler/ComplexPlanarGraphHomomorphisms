module

public import SymPlGH.Evaluation.Odd.Overlap.Programs.GradedMoves
public import SymPlGH.Evaluation.Odd.Overlap.Programs.SiteKronLaws

@[expose] public section

attribute [local simp] Function.swap

/-!
# Moving an even vector past a word

Theorem 15.22 (pin convention: at one step one free leg per point per code is kept,
fed by the iterated COPY to every occurrence; moving a block past a wire contributes zero sign exponent,
because the total parity at a nonzero block density is even).

`moveRight p X W : p X W → X p W` carries a letter right past a word (the adjoint of `moveLeft`); it is a
member of every actual collection. For a single-site vector `v` supported on even matrix units,
`moveRight (v ⊗ 1) = 1_X ⊗ (v ⊗ 1)` (`moveRight_even`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Pins

open Matrix Moves KronLaws
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable {L : ExactFieldPresentation} {S : SiteAlphabet} (conj : L.K →+* L.K)

/-- A letter carried right past a word: `p X W → X p W`. -/
def moveRight (p : Fin S.types) (X W : List (Fin S.types)) : SiteTensor L S (p :: (X ++ W)) (X ++ p :: W) :=
  siteAdj conj (moveLeft X p W : SiteTensor L S _ _)

/-- Moving an even site right past a word is actual. -/
theorem moveRight_mem {conj : L.K →+* L.K} (C : ActualCollection L S conj) (p : Fin S.types)
    (X W : List (Fin S.types)) : moveRight conj p X W ∈ C.actual (p :: (X ++ W)) (X ++ p :: W) :=
  C.adj_mem _ (C.moveLeft_mem X p W)

/-- Signs are fixed by the conjugation. -/
theorem sgn_conj (e : ZMod 2) : conj (sgn L.K e) = sgn L.K e := by
  unfold sgn; split_ifs <;> simp

/-- **Moving an even single-site vector right past a word.** -/
theorem moveRight_even (p : Fin S.types) (X W : List (Fin S.types)) (v : SiteTensor L S [] [p])
    (hv : ∀ E, v (E, ()) () ≠ 0 → siteParity S E = 0) :
    mulM (B := WordSiteIdx S (p :: (X ++ W))) (moveRight conj p X W)
        (siteKron v (1 : SiteTensor L S (X ++ W) (X ++ W))) =
      siteKron (1 : SiteTensor L S X X) (siteKron v (1 : SiteTensor L S W W)) := by
  unfold mulM
  ext z w
  rw [Matrix.mul_apply, Finset.sum_eq_single (moveIdx X p W z)]
  · simp only [moveRight, siteAdj, moveLeft, signedPerm, Matrix.transpose_apply, Matrix.map_apply,
      Matrix.of_apply, ↓reduceIte, sgn_conj]
    rw [moveIdx_eq, moveExp_eq]
    simp only [siteKron, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
    change sgn L.K _ * (v ((siteAppendEquiv S X (p :: W) z).2.1, ()) () * _) =
      _ * (v ((siteAppendEquiv S X (p :: W) z).2.1, ()) () * _)
    by_cases hc : v ((siteAppendEquiv S X (p :: W) z).2.1, ()) () = 0
    · simp [hc]
    · rw [hv _ hc, zero_mul]
      simp only [Matrix.one_apply, siteAppendEquiv.eq_1, siteAppendEquiv.eq_2, Equiv.trans_apply,
        Equiv.prodAssoc_symm_apply]
      split_ifs <;> simp_all [sgn, Equiv.symm_apply_eq, Prod.ext_iff]
  · intro y _ hy
    simp only [moveRight, siteAdj, moveLeft, signedPerm, Matrix.transpose_apply, Matrix.map_apply,
      Matrix.of_apply, hy, ↓reduceIte, map_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

end Pins

end SymPlGH.Evaluation.Odd.Overlap
