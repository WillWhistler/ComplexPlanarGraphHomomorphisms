module

public import SymPlGH.Evaluation.Odd.Overlap.PairClaim.InputsBasic

/-!
# Inserting a site into a block word

See Lemma 15.21 and Theorem 15.22.

The tensor product of the units of the other sites with the identity of the site at a position `p`
(`insertM w p`) is an actual tensor from the site to the word; it carries the vector of a site operator
`x` to the graded identification of its embedding `embedAt w p x` (`opOf_insertM`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace PairWord

open Matrix
open scoped Kronecker
open PlanarCounting.Statement (ExactFieldPresentation)
open GradedDensity (SpinIdx tot)
open _root_.SymPlGH.Evaluation.Odd.Overlap.Structure

attribute [local instance high] SymPlGH.Evaluation.Odd.Overlap.Structure.instDecidableEqSpinIdx

variable {S : SiteAlphabet}

/-- The tensor product of the units of the sites of a word. -/
def unitsW : (w : List (Fin S.types)) → SiteMatrix ℂ S [] w
  | [] => 1
  | t :: w => siteKron (siteUnit (𝕜 := ℂ) t) (unitsW w)

/-- **The insertion of the site at a position**: the identity there and the units elsewhere. -/
def insertM : (w : List (Fin S.types)) → (p : Fin w.length) →
    Matrix (WordSiteIdx S w) (WordSiteIdx S [w[p]]) ℂ
  | t :: w, ⟨0, _⟩ => siteKron (1 : SiteMatrix ℂ S [t] [t]) (unitsW w)
  | t :: w, ⟨p + 1, h⟩ => siteKron (siteUnit (𝕜 := ℂ) t) (insertM w ⟨p, Nat.lt_of_succ_lt_succ h⟩)

/-- The unit vector of each word is an actual map. -/
theorem unitsW_mem {L : ExactFieldPresentation} {conj : L.K →+* L.K} (C : ActualCollection L S conj) :
    ∀ w : List (Fin S.types), unitsW w ∈ CActual C [] w
  | [] => CActual.one_mem C []
  | t :: w => CActual.kron_mem C (CActual.siteUnit_mem C t) (unitsW_mem C w)

/-- The insertion of a site into a word at position `p` is actual. -/
theorem insertM_mem {L : ExactFieldPresentation} {conj : L.K →+* L.K} (C : ActualCollection L S conj) :
    ∀ (w : List (Fin S.types)) (p : Fin w.length), Set.Mem (CActual C [w[p]] w) (insertM w p)
  | t :: w, ⟨0, _⟩ => CActual.kron_mem C (CActual.one_mem C [t]) (unitsW_mem C w)
  | t :: w, ⟨p + 1, h⟩ => CActual.kron_mem C (CActual.siteUnit_mem C t)
      (insertM_mem C w ⟨p, Nat.lt_of_succ_lt_succ h⟩)

/-- The unit vector of a word is the pure vector of identities. -/
theorem unitsW_apply : ∀ (w : List (Fin S.types)) (y : WordSiteIdx S w),
    unitsW w y () = pureVec w (fun _ => 1) y
  | [], y => rfl
  | t :: w, y => by
    change siteUnit (𝕜 := ℂ) t (y.1, ()) () * unitsW w y.2 () =
      (1 : SiteMat S t) y.1.1 y.1.2 * pureVec w (fun _ => 1) y.2
    rw [unitsW_apply w y.2, Matrix.one_apply]
    rfl

/-- The operator of the pure vector of identities is the identity. -/
theorem opOf_ones (w : List (Fin S.types)) :
    opOf (pureVec w (fun _ => (1 : SiteMat S _))) = 1 := by
  rw [opOf_pureVec]
  exact LabelledProd.prod_eq_one _ _ fun p => LabelledProd.embedAt_one w p

/-- Entries of a site Kronecker product applied to a vector. -/
theorem kron_mulVec {X Y X' Y' : List (Fin S.types)} (A : SiteMatrix ℂ S X Y)
    (B : SiteMatrix ℂ S X' Y') (v : WordSiteIdx S (X ++ X') → ℂ) (y : WordSiteIdx S (Y ++ Y')) :
    (siteKron A B *ᵥ v) y = ∑ x, ∑ x', A (siteAppendEquiv S Y Y' y).1 x *
      B (siteAppendEquiv S Y Y' y).2 x' * v ((siteAppendEquiv S X X').symm (x, x')) := by
  rw [mulVec, dotProduct, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (siteAppendEquiv S X X') _ _ fun z => ?_
  simp [siteKron]

/-- Splitting off a single first letter sends a site index to its head and tail. -/
theorem sae_single (t : Fin S.types) (w : List (Fin S.types)) (y : WordSiteIdx S (t :: w)) :
    siteAppendEquiv S [t] w y = ((y.1, ()), y.2) := rfl

/-- Joining a one-letter index with the empty tail recovers it. -/
theorem sae_single_symm (t : Fin S.types) (z : WordSiteIdx S [t]) :
    (siteAppendEquiv S [t] []).symm (z, ()) = z :=
  (Equiv.symm_apply_eq _).2 rfl

/-- Joining the empty head with a tail recovers the tail. -/
theorem sae_nil_symm (w : List (Fin S.types)) (z : WordSiteIdx S w) :
    (siteAppendEquiv S [] w).symm ((), z) = z :=
  (Equiv.symm_apply_eq _).2 rfl

/-- **The reading of the insertion.** -/
theorem opOf_insertM : ∀ (w : List (Fin S.types)) (p : Fin w.length) (x : SiteMat S w[p]),
    opOf (insertM w p *ᵥ vecOf x) = embedAt w p x
  | t :: w, ⟨0, h⟩, x => by
    have e : insertM (t :: w) ⟨0, h⟩ *ᵥ vecOf x =
        fun y : WordSiteIdx S (t :: w) => (x : SiteMat S t) y.1.1 y.1.2 * pureVec w (fun _ => 1) y.2 := by
      funext y
      change (siteKron (1 : SiteMatrix ℂ S [t] [t]) (unitsW w) *ᵥ vecOf x) y = _
      rw [kron_mulVec, sae_single]
      simp only [Fintype.univ_punit, Finset.sum_singleton]
      rw [Fintype.sum_eq_single (y.1, ())]
      · rw [Matrix.one_apply_eq, one_mul, unitsW_apply, mul_comm]
        erw [sae_single_symm]
        rfl
      · intro z hz
        rw [Matrix.one_apply_ne (Ne.symm hz)]; simp
    rw [e, opOf_cons, opOf_ones, twistUp_one, Matrix.mul_one]
    exact (embedAt_cons_zero t (x : SiteMat S t)).symm
  | t :: w, ⟨p + 1, h⟩, x => by
    have e : insertM (t :: w) ⟨p + 1, h⟩ *ᵥ vecOf x =
        fun y : WordSiteIdx S (t :: w) => (1 : SiteMat S t) y.1.1 y.1.2 *
          (insertM w ⟨p, Nat.lt_of_succ_lt_succ h⟩ *ᵥ vecOf x) y.2 := by
      funext y
      change (siteKron (siteUnit (𝕜 := ℂ) t) (insertM w ⟨p, Nat.lt_of_succ_lt_succ h⟩) *ᵥ vecOf x) y = _
      rw [kron_mulVec, sae_single]
      simp only [Fintype.univ_punit, Finset.sum_singleton, mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      simp only [siteUnit, Matrix.of_apply, Matrix.one_apply]
      erw [sae_nil_symm]
      ring
    rw [e, opOf_cons, opOf_insertM w ⟨p, Nat.lt_of_succ_lt_succ h⟩ x, one_kronecker_one, Matrix.one_mul]
    exact (embedAt_cons_succ t ⟨p, Nat.lt_of_succ_lt_succ h⟩ x).symm

end PairWord

end SymPlGH.Evaluation.Odd.Overlap
