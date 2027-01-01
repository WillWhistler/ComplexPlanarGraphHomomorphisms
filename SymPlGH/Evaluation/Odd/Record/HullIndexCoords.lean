module

public import SymPlGH.Evaluation.Odd.Record.HullTables

/-!
# The stored vector of a block read by its overlap

Theorem 15.20 and Lemma 15.24 (the normalized
representatives).

For a block form `F = c · blkProd bl` and a unit vector `T` on the letters of a group, the pairing of the density of
`T` with the marginal of the density of `F` at the group is the squared norm of `F` only when the block of the group is
a nonzero multiple of `T` (`overlap_of_margPair`); so two unit vectors with that pairing have the same density
(`spinorDensity_eq_of_margPair`). A product of unit blocks has squared norm one (`nsq_blkProd_of_unit`), and a
homogeneous vector of the letters at some positions is homogeneous at those positions of the word
(`homogAt_of_homogeneous`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

namespace HullProduct

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (sgn SiteMatrix WordSiteIdx siteAdj)
open scoped BigOperators

variable {L : ExactFieldPresentation} {R : RecordDatum L} {G : VGens R}

/-- The squared norm of a multiple of a vector. -/
theorem nsq_mul {p : ℕ} (spin : Fin p → ℕ) (b : List (Fin p)) (κ : ℂ) (φ : List ℕ → ℂ) :
    nsq spin b (fun L => κ * φ L) = κ * star κ * nsq spin b φ := by
  unfold nsq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [star_mul']
  ring

/-- **The block of a group read by a unit vector of maximal pairing** (Section 15): if the pairing of the density of a
unit vector `T` with the marginal at the group `B` of the density of a block form `F` is the squared norm of `F`, the
block of `B` is a nonzero multiple of `T`. -/
theorem overlap_of_margPair (hspin : ∀ a, 0 < G.spin a) {n : ℕ} {ps : List (List ℕ)} (hB : Built n ps)
    (U : List (Fin G.pieces)) (hU : U.length = n) (bl₁ bl₂ : List ((List ℕ → ℂ) × List ℕ))
    (B : (List ℕ → ℂ) × List ℕ) (hbl : (bl₁ ++ B :: bl₂).map Prod.snd = ps)
    (hhom : ∀ B' ∈ bl₁ ++ B :: bl₂, HomogAt G.spin G.parity U B'.2 B'.1) (c : ℂ) (F : List ℕ → ℂ)
    (hF : ∀ s : WordIdx G.spin U, F (wordIdxNats s) =
      c * blkProd (wordProfile G.parity U) (bl₁ ++ B :: bl₂) (wordIdxNats s))
    (hnF : nsq G.spin U F ≠ 0) (T : List ℕ → ℂ) (ht1 : nsq G.spin (maskW G U (maskOf n B.2)) T = 1)
    (hpair : (siteAdj (starRingEnd ℂ) (spinorDensity (spin := G.spin) (parity := G.parity)
        (maskW G U (maskOf n B.2)) fun w => T (wordIdxNats w)) *
      ((VDiag.maskD G U (maskOf n B.2)).omega *
        spinorDensity (spin := G.spin) (parity := G.parity) U fun s => F (wordIdxNats s))) () () =
      nsq G.spin U F) :
    ∃ ov : ℂ, ov ≠ 0 ∧ ∀ w : WordIdx G.spin (maskW G U (maskOf n B.2)),
      B.1 (wordIdxNats w) = ov * T (wordIdxNats w) := by
  have hM := maskD_density_blockForm hspin hB U hU bl₁ bl₂ B hbl hhom c F hF
  have hp : (c * star c * ((bl₁ ++ bl₂).map fun B' => nsq G.spin (lettersAt (G := G) U B'.2) B'.1).prod) *
      ((∑ w : WordIdx G.spin (maskW G U (maskOf n B.2)), star (T (wordIdxNats w)) * B.1 (wordIdxNats w)) *
        star (∑ w : WordIdx G.spin (maskW G U (maskOf n B.2)), star (T (wordIdxNats w)) * B.1 (wordIdxNats w))) =
      nsq G.spin U F := by
    rw [← hpair, hM, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, pairing_spinorDensity]
  have htr : (c * star c * ((bl₁ ++ bl₂).map fun B' => nsq G.spin (lettersAt (G := G) U B'.2) B'.1).prod) *
      nsq G.spin (maskW G U (maskOf n B.2)) B.1 = nsq G.spin U F := by
    rw [← trS_maskD_spinorDensity U (maskOf n B.2) F, hM, trS_smul, trS_spinorDensity]
  have hμ : c * star c * ((bl₁ ++ bl₂).map fun B' => nsq G.spin (lettersAt (G := G) U B'.2) B'.1).prod ≠ 0 :=
    fun h0 => hnF (by rw [← htr, h0, zero_mul])
  have hov := mul_left_cancel₀ hμ (hp.trans htr.symm)
  refine ⟨_, fun h0 => hnF ?_, eq_mul_of_overlap T B.1 ht1 hov⟩
  rw [← hp, h0, zero_mul, mul_zero]

/-- **A product of unit blocks on a built family has squared norm one.** -/
theorem nsq_blkProd_of_unit (hspin : ∀ a, 0 < G.spin a) {n : ℕ} {ps : List (List ℕ)} (hB : Built n ps)
    (U : List (Fin G.pieces)) (hU : U.length = n) (tl : List ((List ℕ → ℂ) × List ℕ)) (htl : tl.map Prod.snd = ps)
    (hhom : ∀ B ∈ tl, HomogAt G.spin G.parity U B.2 B.1)
    (hunit : ∀ B ∈ tl, nsq G.spin (lettersAt (G := G) U B.2) B.1 = 1) :
    nsq G.spin U (blkProd (wordProfile G.parity U) tl) = 1 := by
  cases tl with
  | nil =>
    have hps : ps = [] := by rw [← htl]; rfl
    subst hps
    have hn := (hB.perm).length_eq
    simp only [List.flatMap_nil, List.length_nil, List.length_range] at hn
    have hU0 : U = [] := List.eq_nil_of_length_eq_zero (hU.trans hn.symm)
    subst hU0
    unfold nsq
    simp [blkProd, invSum, sgn]
  | cons B tl' =>
    have hM := maskD_density_blockForm hspin hB U hU [] tl' B (by simpa using htl) (by simpa using hhom) 1
      (blkProd (wordProfile G.parity U) (B :: tl')) (fun s => by rw [one_mul]; rfl)
    have htr := congrArg (trS (maskW G U (maskOf n B.2))) hM
    rw [trS_maskD_spinorDensity, trS_smul, trS_spinorDensity] at htr
    have hBm : B.2 ∈ ps := by rw [← htl]; exact List.mem_map_of_mem List.mem_cons_self
    have hsorted := hB.sorted B.2 hBm
    have hlt : ∀ q ∈ B.2, q < U.length := fun q hq => hU ▸ hB.lt B.2 hBm q hq
    rw [← hU, maskW_maskOf G U B.2 hsorted hlt, hunit B List.mem_cons_self] at htr
    have hprod : (tl'.map fun B' => nsq G.spin (lettersAt (G := G) U B'.2) B'.1).prod = 1 := by
      refine List.prod_eq_one fun x hx => ?_
      obtain ⟨B', hB', rfl⟩ := List.mem_map.mp hx
      exact hunit B' (List.mem_cons_of_mem _ hB')
    rw [htr]
    simp [hprod]

/-- **A homogeneous vector of the letters at some positions is homogeneous at those positions of the word.** -/
theorem homogAt_of_homogeneous (U : List (Fin G.pieces)) (pos : List ℕ) (hlt : ∀ q ∈ pos, q < U.length)
    (φ : List ℕ → ℂ)
    (hφ : Spinor.Homogeneous G.parity (fun w : WordIdx G.spin (lettersAt (G := G) U pos) => φ (wordIdxNats w))) :
    HomogAt G.spin G.parity U pos φ := by
  obtain ⟨e, he⟩ := hφ
  refine ⟨e, fun s hs => ?_⟩
  obtain ⟨w, hw⟩ := (exists_wordIdx_iff G.spin _ _).2 (valid_lettersAt U (valid_nats G.spin s) pos hlt)
  have h1 := he w (by show φ (wordIdxNats w) ≠ 0; rw [hw]; exact hs)
  rw [spinParity_eq_parL, hw] at h1
  rw [← h1]
  clear h1 hw hs he w
  induction pos with
  | nil => rfl
  | cons q pos ih =>
    have hq := hlt q List.mem_cons_self
    rw [lettersAt_cons_of_lt G U q pos hq, List.map_cons, List.map_cons, List.sum_cons]
    have e : parL G.parity (U[q] :: lettersAt (G := G) U pos)
        ((wordIdxNats s).getD q 0 :: pos.map fun q => (wordIdxNats s).getD q 0) =
        G.parity U[q] ((wordIdxNats s).getD q 0) +
          parL G.parity (lettersAt (G := G) U pos) (pos.map fun q => (wordIdxNats s).getD q 0) := by
      unfold parL
      rw [List.zipWith_cons_cons, List.sum_cons]
    rw [e, ih fun x hx => hlt x (List.mem_cons_of_mem _ hx)]
    congr 1
    simp [wordProfile, hq]

end HullProduct

end SymPlGH.Evaluation.Odd.Record
