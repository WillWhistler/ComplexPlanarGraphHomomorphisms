module

public import SymPlGH.Evaluation.Odd.Overlap.Coordinates.WordMonomial
public import SymPlGH.Evaluation.Odd.Overlap.Coordinates.CosetQuadratic

/-!
# The coordinates of (Section 15)

Theorem 15.22 (the coordinates: `D`, with its commutator, written as an
orthogonal sum of hyperbolic pairs, the nontrivial scalars having bounded root orders).

`coordinateStatement : Structure.CoordinateStatement`. The modulus is `M = 2L` with
`L = 2 ∏_t |D_t|`. Every site gets its basis of shifts and clocks and its coordinates
(`exists_siteCoords`). On a word, the graded products of basis elements are, in the new bases,
word monomials, and the map from tuples of basis elements to pairs (shift, character of the
coordinate group) is injective (`exists_wordMonomials`), hence bijective by counting:
`|D_w| = N² = |H_w| · |Ĥ_w|`. So the modulus property of a spinor holds for every monomial of
the coordinate group, and `StabCoset.exists_cosetQuadratic` gives coset support and quadratic
phase.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace ShiftClock

open Matrix
open GradedDensity (SpinIdx idxList)
open Structure

variable {S : SiteAlphabet} {G : ∀ t, GroupBasis S t}

/-- The number of basis indices of `t :: w` is the dimension of the site `t` times the number of
    basis indices of `w`. -/
theorem card_wordIdx : ∀ w : List (Fin S.types),
    Fintype.card (WordIdx G w) = Fintype.card (SpinIdx S w) ^ 2
  | [] => by simp [WordIdx]
  | t :: w => by
    have h1 : Fintype.card (WordIdx G (t :: w)) =
        Fintype.card (G t).D * Fintype.card (WordIdx G w) := by
      simp only [WordIdx, Fintype.card_pi]
      exact Fin.prod_univ_succ (n := w.length) (fun p => Fintype.card (G (t :: w)[p]).D)
    rw [h1, card_wordIdx w, (G t).card]
    change S.spin t ^ 2 * _ = Fintype.card (Fin (S.spin t) × SpinIdx S w) ^ 2
    rw [Fintype.card_prod, Fintype.card_fin]
    ring

variable {M : ℕ} [NeZero M] (C : ∀ t, SiteCoords (G t).u (sitePar S t) (G t).deg M)

/-- The coordinates of a word identify its index tuples with its coordinate group. -/
def wordEquiv (w : List (Fin S.types)) : SpinIdx S w ≃ wordH C w :=
  Equiv.ofBijective (fun a => ⟨wordCoord C w a, (mem_wordH C w _).mpr ⟨a, rfl⟩⟩)
    ⟨fun a b h => wordCoord_injective C w (congrArg Subtype.val h),
      fun z => by
        obtain ⟨a, ha⟩ := (mem_wordH C w z).mp z.2
        exact ⟨a, Subtype.ext ha⟩⟩

/-- `wordH C w` is finite. -/
instance wordH_fintype (w : List (Fin S.types)) : Fintype (wordH C w) :=
  Fintype.ofEquiv _ (wordEquiv C w)

/-- Equality on `wordH C w` is decidable. -/
instance wordH_decEq (w : List (Fin S.types)) : DecidableEq (wordH C w) := Classical.decEq _

/-- The coordinate equivalence of a word sends a spin index to its word coordinates. -/
theorem wordEquiv_val (w : List (Fin S.types)) (a : SpinIdx S w) :
    (wordEquiv C w a : ℕ → ZMod M) = wordCoord C w a := rfl

/-- The character `z ↦ ζ^{L z}` of the coordinate group. -/
def charOf (H : AddSubgroup (ℕ → ZMod M)) (L : (ℕ → ZMod M) →+ ZMod M) : AddChar H ℂ where
  toFun z := ex M (L z)
  map_zero_eq_one' := by simp [ex_zero]
  map_add_eq_mul' a b := by simp [ex_add]

/-- **The expectation of a word monomial is the monomial expectation on the coordinate group.** -/
theorem dot_wmon (w : List (Fin S.types)) {X : Matrix (SpinIdx S w) (SpinIdx S w) ℂ}
    {s : ℕ → ZMod M} {κ : ℂ} {L : (ℕ → ZMod M) →+ ZMod M} (hX : WMon C w X s κ L)
    (hs : s ∈ wordH C w) (v : SpinIdx S w → ℂ) :
    star v ⬝ᵥ (X *ᵥ v) =
      κ * StabCoset.amp (fun z => v ((wordEquiv C w).symm z)) ⟨s, hs⟩ (charOf (wordH C w) L) := by
  classical
  set e := wordEquiv C w
  simp only [dotProduct, mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold StabCoset.amp
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv e _ _ (fun b => ?_)
  -- the only row is `a₀` with `coord a₀ = coord b + s`
  set a₀ := e.symm (e b + ⟨s, hs⟩)
  have ha₀ : wordCoord C w a₀ = wordCoord C w b + s := by
    rw [← wordEquiv_val, Equiv.apply_symm_apply]; rfl
  rw [Finset.sum_eq_single a₀]
  · rw [hX, if_true_of ha₀]
    simp only [Equiv.symm_apply_apply, charOf, AddChar.coe_mk, a₀, ← wordEquiv_val, Pi.star_apply,
      e]
    ring
  · intro a _ ha
    rw [hX, if_false_of (fun h => ha (wordCoord_injective C w (h.trans ha₀.symm))), zero_mul,
      mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The squared norm of a spinor equals the stabiliser norm of its reindexed coordinates. -/
theorem nrm_eq (w : List (Fin S.types)) (v : SpinIdx S w → ℂ) :
    star v ⬝ᵥ v = StabCoset.nrm (fun z => v ((wordEquiv C w).symm z)) := by
  unfold StabCoset.nrm
  exact Fintype.sum_equiv (wordEquiv C w) _ _ (fun b => by simp)

end ShiftClock

end SymPlGH.Evaluation.Odd.Overlap
