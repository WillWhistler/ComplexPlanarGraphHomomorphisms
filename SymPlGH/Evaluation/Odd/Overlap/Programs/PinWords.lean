module

public import SymPlGH.Evaluation.Odd.Overlap.Programs.ResolvedRecords

/-!
# Words of pins

Theorem 15.22 (pin convention: one free leg per point per code is kept, fed by
the iterated COPY to every occurrence, the counit closing an unused variable; the closure satisfies
the table lemma on the product code), Lemma 12.1.

A word of slots carries at each slot a type `t` and a variable `i`; at labels `z` the slot holds the
point of `t` chosen by the label `z i` (`pinsOf`). Pins are even, so a graded move of one slot past
a word acts without sign on a product of pins (`moveLeft_even`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Resolved

open Matrix Moves KronLaws
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable {L : ExactFieldPresentation} {S : SiteAlphabet}

/-- **A letter with an even vector carried left past a word** acts without sign. -/
theorem moveLeft_even (U : List (Fin S.types)) (t : Fin S.types) (W : List (Fin S.types))
    (A : SiteTensor L S [] U) (v : SiteTensor L S [] [t]) (B : SiteTensor L S [] W)
    (hv : ∀ E, v (E, ()) () ≠ 0 → siteParity S E = 0) :
    Moves.mulM (B := WordSiteIdx S (U ++ t :: W)) (moveLeft U t W : SiteTensor L S _ _)
        (siteKron A (siteKron v B)) =
      siteKron v (siteKron A B) := by
  unfold Moves.mulM
  ext y u
  let x0 : WordSiteIdx S (U ++ t :: W) := (siteAppendEquiv S U (t :: W)).symm
    ((siteAppendEquiv S U W y.2).1, (y.1, (siteAppendEquiv S U W y.2).2))
  have hx0 : moveIdx U t W x0 = y := by
    rw [moveIdx_eq]
    simp only [x0, Equiv.apply_symm_apply, Prod.mk.eta, Equiv.symm_apply_apply]
  rw [Matrix.mul_apply, Finset.sum_eq_single x0]
  · simp only [moveLeft, signedPerm, Matrix.of_apply, hx0, ↓reduceIte]
    rw [moveExp_eq]
    simp only [siteKron, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, x0, Equiv.apply_symm_apply]
    change sgn L.K _ * (A _ _ * (v ((y.1, ()) : WordSiteIdx S [t]) () * B _ _)) =
      v ((y.1, ()) : WordSiteIdx S [t]) () * (A _ _ * B _ _)
    by_cases hc : v ((y.1, ()) : WordSiteIdx S [t]) () = 0
    · simp [hc]
    · have := hv _ hc
      simp only [this, zero_mul, sgn, ↓reduceIte, one_mul]
      change A ((siteAppendEquiv S U W) y.2).1 () * (v (y.1, ()) () * B ((siteAppendEquiv S U W) y.2).2 ()) =
        v (y.1, ()) () * (A ((siteAppendEquiv S U W) y.2).1 () * B ((siteAppendEquiv S U W) y.2).2 ())
      ring
  · intro x _ hx
    simp only [moveLeft, signedPerm, Matrix.of_apply]
    have : y ≠ moveIdx U t W x := by
      intro h
      apply hx
      apply moveIdx_injective U t W
      rw [hx0, h]
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

variable {conj : L.K →+* L.K} {m : Fin S.types → ℕ}

/-- The point of type `t` chosen by a label (the unit at a type without points). -/
def pinVal (q : (t : Fin S.types) → Fin (m t) → SiteTensor L S [] [t]) (t : Fin S.types)
    (l : Fin (labelCount m)) : SiteTensor L S [] [t] :=
  if h : 0 < m t then q t (pointOf m l t h) else siteUnit t

/-- **The pins of a word of slots** with types `ts` and variables `pos`, at the labels `z`. -/
def pinsOf (q : (t : Fin S.types) → Fin (m t) → SiteTensor L S [] [t]) {n : ℕ}
    (z : Fin n → Fin (labelCount m)) : (ts : List (Fin S.types)) → List (Fin n) → SiteTensor L S [] ts
  | [], _ => (1 : SiteTensor L S [] [])
  | t :: ts, [] => siteKron (siteUnit t) (pinsOf q z ts [])
  | t :: ts, i :: pos => siteKron (pinVal q t (z i)) (pinsOf q z ts pos)

/-- **The pin-evaluation functions** of arity `n`: multiples of the values of members of `P` on the
pins of a word of slots (Lemma 12.1 on the product code). -/
def pinFunctions (P : ActualCollection L S conj) (q : (t : Fin S.types) → Fin (m t) → SiteTensor L S [] [t])
    (n : ℕ) : Set ((Fin n → Fin (labelCount m)) → L.K) :=
  {f | ∃ (ts : List (Fin S.types)) (pos : List (Fin n)) (_ : pos.length = ts.length)
    (g : SiteTensor L S ts []) (_ : g ∈ P.actual ts []) (c : L.K),
      ∀ z, f z = c * (g * pinsOf q z ts pos) () ()}

end Resolved

end SymPlGH.Evaluation.Odd.Overlap
