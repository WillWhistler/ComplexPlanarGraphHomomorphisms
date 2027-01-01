module

public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.SlotPaired
public import SymPlGH.Util.SharedFacts
public import SymPlGH.Evaluation.Ordinary.Record.Strands.GaugeParity

/-!
# Helpers for the refined blocks

See Theorem 15.22.

Sums over valid index lists are sums over index tuples (`sum_indexLists`); the transport has
algebraic entries (`transportMat_alg`) and keeps total parities (`tot_of_blockT`); a zero block
spinor gives one zero record (`zero_block`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Structure

namespace SlotAlg

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open GradedDensity (SpinIdx idxList tot)

section Words

variable {S : SiteAlphabet}

/-- A sum over valid index lists is a sum over spin indices. -/
theorem sum_indexLists (u : List (Fin S.types)) (g : List ℕ → ℂ) :
    ∑ ℓ ∈ indexLists S u, g ℓ = ∑ a : SpinIdx S u, g (idxList a) := by
  classical
  have himg : (Finset.univ.image fun a : SpinIdx S u => idxList a) = indexLists S u := by
    ext ℓ
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, rfl⟩; exact idxList_mem a
    · intro h; exact exists_of_mem h
  rw [← himg, Finset.sum_image fun a _ b _ h => idxList_injective h]

/-- Summing against the indicator of equal index lists picks out one index. -/
theorem sumIdx_eq (u : List (Fin S.types)) (g : SpinIdx S u → ℂ) (b0 : SpinIdx S u) :
    (∑ b : SpinIdx S u, if idxList b = idxList b0 then g b else 0) = g b0 := by
  rw [Finset.sum_eq_single b0]
  · rw [ite_of rfl]
  · intro b _ hb; rw [ite_of_not (fun h => hb (idxList_injective h))]
  · simp

/-- Summing against the indicator of an invalid index list gives zero. -/
theorem sumIdx_zero (u : List (Fin S.types)) (g : SpinIdx S u → ℂ) {ℓ : List ℕ}
    (hℓ : ℓ ∉ indexLists S u) : (∑ b : SpinIdx S u, if idxList b = ℓ then g b else 0) = 0 :=
  Finset.sum_eq_zero fun b _ => by
    rw [ite_of_not (fun h : idxList b = ℓ => hℓ (h ▸ idxList_mem b))]

/-- Changing one entry of an index within range gives an index. -/
theorem exists_idx_set (u : List (Fin S.types)) (z0 : SpinIdx S u) (i : ℕ) (hi : i < u.length)
    (v : ℕ) (hv : v < S.spin u[i]) : ∃ a : SpinIdx S u, idxList a = (idxList z0).set i v := by
  apply exists_of_mem
  have hm := (Factor.mem_validLists u _).mp (idxList_mem z0)
  rw [Factor.mem_validLists]
  refine ⟨by rw [List.length_set]; exact hm.1, fun j hj ht => ?_⟩
  rw [List.getElem_set]
  split_ifs with h
  · subst h; exact hv
  · exact hm.2 j (by rwa [List.length_set] at hj) ht

/-- A nonzero vector on a word forces positive spins. -/
theorem pos_spin_of_ne {u : List (Fin S.types)} {v : SpinIdx S u → ℂ} (hv : v ≠ 0)
    (q : Fin u.length) : 0 < S.spin u[q] := by
  obtain ⟨a, -⟩ := Function.ne_iff.mp hv
  have hm := (Factor.mem_validLists u _).mp (idxList_mem a)
  have := hm.2 q.val (by rw [hm.1]; exact q.isLt) q.isLt
  exact Nat.lt_of_le_of_lt (Nat.zero_le _) this

end Words

/-- The conjugate of an algebraic number is algebraic. -/
alias alg_star := SymPlGH.Shared.isAlgebraic_star

/-- Products of algebraic numbers are algebraic. -/
theorem alg_mul {x y : ℂ} (hx : IsAlgebraic ℚ x) (hy : IsAlgebraic ℚ y) : IsAlgebraic ℚ (x * y) :=
  ShiftClock.mem_algNum.mp (mul_mem (ShiftClock.mem_algNum.mpr hx) (ShiftClock.mem_algNum.mpr hy))

/-- Finite sums of algebraic numbers are algebraic. -/
theorem alg_sum {ι : Type} (s : Finset ι) (g : ι → ℂ) (h : ∀ i ∈ s, IsAlgebraic ℚ (g i)) :
    IsAlgebraic ℚ (∑ i ∈ s, g i) :=
  ShiftClock.mem_algNum.mp (sum_mem fun i hi => ShiftClock.mem_algNum.mpr (h i hi))

/-- Every sign is algebraic. -/
alias alg_sgn := SymPlGH.Evaluation.Ordinary.sgn_algebraic

/-- The complex embedding of a field element is algebraic. -/
theorem alg_emb (L : ExactFieldPresentation) (x : L.K) : IsAlgebraic ℚ (L.complexEmbedding x) := by
  have : FiniteDimensional ℚ L.K := LinearEquiv.finiteDimensional L.coordinates.symm
  exact (Algebra.IsAlgebraic.isAlgebraic x).algHom L.complexEmbedding.toRatAlgHom

variable {S : SiteAlphabet} {L : ExactFieldPresentation} {conj : L.K →+* L.K}
  {C : ActualCollection L S conj} {F : ∀ t, SiteFactorization C t} (Z : SiteSplit C F)

/-- The entries of the transport matrix are algebraic. -/
theorem transportMat_alg : ∀ (w : List (Fin S.types)) (y : SpinIdx Z.S' (fw Z w))
    (a : SpinIdx S w), IsAlgebraic ℚ (transportMat Z w y a)
  | [], _, _ => by show IsAlgebraic ℚ 1; exact isAlgebraic_one
  | t :: w, y, a => by
    simp only [transportMat, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      Matrix.conjTranspose_apply, id]
    exact alg_mul (alg_star (Z.algebraic t _ _)) (transportMat_alg w _ _)

/-- The entries of the block transport are algebraic. -/
theorem blockT_alg {π : List ℕ} (w : List (Fin S.types)) (z : SpinIdx Z.S' (relabelWord π (fw Z w)))
    (a : SpinIdx S w) : IsAlgebraic ℚ (blockT Z π w z a) := by
  unfold blockT
  rw [Matrix.mul_apply]
  refine alg_sum _ _ fun y _ => alg_mul ?_ (transportMat_alg Z w y a)
  unfold reorderMat
  split_ifs
  · exact alg_sgn _
  · exact isAlgebraic_zero

/-- The transport of a block keeps total parities. -/
theorem tot_of_blockT {π : List ℕ} {w : List (Fin S.types)}
    (hπ : π.Perm (List.range (fw Z w).length)) {z : SpinIdx Z.S' (relabelWord π (fw Z w))}
    {a : SpinIdx S w} (h : blockT Z π w z a ≠ 0) : tot z = tot a := by
  obtain ⟨hT1, -⟩ := blockT_unitary Z hπ
  have hg := blockT_grading Z hπ (w := w)
  have hc : blockT Z π w * wordGrading w =
      wordGrading (relabelWord π (fw Z w)) * blockT Z π w := by
    rw [← hg, Matrix.mul_assoc, Matrix.mul_assoc, hT1, Matrix.mul_one]
  have he := congrFun (congrFun hc z) a
  unfold wordGrading at he
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at he
  have : Algebra.Super.sgn (tot a) = Algebra.Super.sgn (tot z) := by
    have := mul_left_cancel₀ h (he.trans (mul_comm _ _))
    exact this
  exact (sgn_injective this).symm

/-- **A zero block spinor gives one zero record.** -/
theorem zero_block (spinors : SpinorList L S) (paired : Fin Z.S'.types → Bool)
    (G : (f : Fin Z.S'.types) → paired f = false → GroupBasis Z.S' f) (k : Fin spinors.size)
    (h0 : cSpinor spinors k = 0) : Nonempty (BlockOut spinors Z paired G k) := by
  refine ⟨{
    recs := [⟨Z.refinement.factorWord (spinors.sites k), fun _ => 0,
      List.range (Z.refinement.factorWord (spinors.sites k)).length⟩]
    scalar := 0
    scalar_alg := isAlgebraic_zero
    good := ?_
    nodup := by simpa using List.nodup_range
    cover := fun p => by simp
    law := fun x => ?_ }⟩
  · intro r hr
    rw [List.mem_singleton] at hr
    subst hr
    refine ⟨fun _ _ => isAlgebraic_zero, fun _ _ => rfl, fun _ _ _ _ h => absurd rfl h, ?_,
      Or.inl fun _ _ => rfl⟩
    apply List.ext_getElem?
    intro i
    by_cases hi : i < (Z.refinement.factorWord (spinors.sites k)).length
    · simp [hi]
    · rw [List.getElem?_eq_none (by simpa using hi), List.getElem?_eq_none (by simpa using hi)]
  · rw [zero_mul, sum_indexLists]
    refine Finset.sum_eq_zero fun a _ => ?_
    have := congrFun h0 a
    simp only [cSpinor, Pi.zero_apply] at this
    rw [this, zero_mul]

end SlotAlg

end Structure

end SymPlGH.Evaluation.Odd.Overlap
