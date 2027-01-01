module

public import SymPlGH.Evaluation.Odd.Record.HullMarginal
public import SymPlGH.Util.SharedFacts

/-!
# The marginals of a product of homogeneous blocks on a built family

See Section 15.

On a built family of groups (`Built`), the density of a product of homogeneous blocks with the Koszul sign
(`blkProd`) is read by the plain marginal at the positions of one block (`VDiag.maskD`) as the product of the squared
norms of the other blocks times the density of the block on its own letters (`maskD_density_blkProd`). The kept
letters of the mask of a list of increasing positions are the letters at those positions (`maskW_maskOf`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

namespace HullProduct

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (sgn SiteMatrix WordSiteIdx)
open scoped BigOperators

variable {L : ExactFieldPresentation} {R : RecordDatum L} (G : VGens R)

/-! ## The letters at a list of positions -/

/-- The letters of `U` at `q :: pos`, with `q` in range, are the letter at `q` followed by the letters at `pos`. -/
theorem lettersAt_cons_of_lt (U : List (Fin G.pieces)) (q : ℕ) (pos : List ℕ) (hq : q < U.length) :
    lettersAt (G := G) U (q :: pos) = U[q] :: lettersAt (G := G) U pos := by
  simp [lettersAt, List.getElem?_eq_getElem hq]

/-- The entries of the letters of `U` at positions in range are the letters of `U` at the positions. -/
theorem getElem?_lettersAt (U : List (Fin G.pieces)) : ∀ (pos : List ℕ), (∀ q ∈ pos, q < U.length) →
    ∀ i : ℕ, (lettersAt (G := G) U pos)[i]? = (pos[i]?).bind fun q : ℕ => U[q]?
  | [], _, i => by simp [lettersAt]
  | q :: pos, h, i => by
    have hq : q < U.length := h q (by simp)
    rw [lettersAt_cons_of_lt G U q pos hq]
    cases i with
    | zero => simp [List.getElem?_eq_getElem hq]
    | succ i => simpa using getElem?_lettersAt U pos (fun x hx => h x (by simp [hx])) i

/-- The letters of `U` at positions in range are one per position. -/
theorem length_lettersAt (U : List (Fin G.pieces)) : ∀ (pos : List ℕ), (∀ q ∈ pos, q < U.length) →
    (lettersAt (G := G) U pos).length = pos.length
  | [], _ => rfl
  | q :: pos, h => by
    rw [lettersAt_cons_of_lt G U q pos (h q (by simp)), List.length_cons, List.length_cons,
      length_lettersAt U pos (fun x hx => h x (by simp [hx]))]

/-- The profile of the letters at a list of positions is the profile of the word at those positions. -/
theorem wordProfile_lettersAt (U : List (Fin G.pieces)) (pos : List ℕ) (h : ∀ q ∈ pos, q < U.length) (i : ℕ)
    (hi : i < pos.length) (x : ℕ) :
    wordProfile G.parity (lettersAt (G := G) U pos) i x = wordProfile G.parity U (pos.getD i 0) x := by
  rw [wordProfile_eq, wordProfile_eq, getElem?_lettersAt (G := G) U pos h i, List.getD_eq_getElem _ _ hi,
    List.getElem?_eq_getElem hi]
  rfl

/-- **The kept letters of the mask of a list of increasing positions are the letters at those positions.** -/
theorem maskW_maskOf : ∀ (U : List (Fin G.pieces)) (pos : List ℕ), pos.Pairwise (· < ·) →
    (∀ q ∈ pos, q < U.length) → maskW G U (maskOf U.length pos) = lettersAt (G := G) U pos
  | [], pos, _, h => by
    have hpos : pos = [] := List.eq_nil_iff_forall_not_mem.mpr fun q hq => absurd (h q hq) (by simp)
    subst hpos
    rfl
  | a :: U, pos, hs, h => by
    by_cases h0 : 0 ∈ pos
    · obtain ⟨tl, rfl⟩ : ∃ tl, pos = 0 :: tl := by
        cases pos with
        | nil => exact absurd h0 List.not_mem_nil
        | cons x tl =>
          rcases List.mem_cons.mp h0 with e | e
          · exact ⟨tl, by rw [← e]⟩
          · have := (List.pairwise_cons.mp hs).1 0 e
            omega
      have htl0 : 0 ∉ tl := fun e => absurd ((List.pairwise_cons.mp hs).1 0 e) (lt_irrefl 0)
      have htl : ∀ q ∈ tl, q ≠ 0 := fun q hq e => htl0 (e ▸ hq)
      change maskW G (a :: U) (maskOf (U.length + 1) (0 :: tl)) = _
      rw [maskOf_succ_true _ tl htl0]
      change a :: maskW G U (maskOf U.length (tl.map (· - 1))) = _
      rw [maskW_maskOf U (tl.map (· - 1)) (sorted_map_pred (List.pairwise_cons.mp hs).2 htl) (fun q hq => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
        have := h x (by simp [hx])
        have := htl x hx
        simp at *
        omega), ← lettersAt_cons_shift a U tl htl]
      simp [lettersAt]
    · have hpos : ∀ q ∈ pos, q ≠ 0 := fun q hq e => h0 (e ▸ hq)
      change maskW G (a :: U) (maskOf (U.length + 1) pos) = _
      rw [maskOf_succ_false _ pos h0]
      change maskW G U (maskOf U.length (pos.map (· - 1))) = _
      rw [maskW_maskOf U (pos.map (· - 1)) (sorted_map_pred hs hpos) (fun q hq => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
        have := h x hx
        have := hpos x hx
        simp at *
        omega), ← lettersAt_cons_shift a U pos hpos]

/-! ## The site density of a block on its own letters -/

/-- **The site density of a block on its own letters**, at row and column index lists of those letters. -/
def densB (U : List (Fin G.pieces)) (B : (List ℕ → ℂ) × List ℕ) (r c : List ℕ) : ℂ :=
  sgn ℂ (siteSignL (wordProfile G.parity (lettersAt (G := G) U B.2)) (List.range B.2.length) r c) *
    (B.1 r * star (B.1 c))

/-- Reading a list at every index below its length gives the list. -/
alias map_getD_range := SymPlGH.Shared.map_getD_range

/-- The density of a block on the word profile is the block density at the entries of the rows and columns at its
positions. -/
theorem densL_eq_densB (U : List (Fin G.pieces)) (B : (List ℕ → ℂ) × List ℕ) (hB : ∀ q ∈ B.2, q < U.length)
    (r c : List ℕ) :
    densL (wordProfile G.parity U) B r c =
      densB G U B (B.2.map fun q => r.getD q 0) (B.2.map fun q => c.getD q 0) := by
  unfold densL densB
  have hcoord : ∀ (x : List ℕ) (i : ℕ), i < B.2.length →
      (B.2.map fun q => x.getD q 0).getD i 0 = x.getD (B.2.getD i 0) 0 := by
    intro x i hi
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getD_eq_getElem _ _ hi]
  have hs := siteSignL_map (wordProfile G.parity U) (wordProfile G.parity (lettersAt (G := G) U B.2))
    (fun i => B.2.getD i 0) r c (B.2.map fun q => r.getD q 0) (B.2.map fun q => c.getD q 0)
    (List.range B.2.length) (fun i hi => by
      have hi' := List.mem_range.mp hi
      rw [hcoord r i hi', hcoord c i hi', wordProfile_lettersAt (G := G) U B.2 hB i hi',
        wordProfile_lettersAt (G := G) U B.2 hB i hi']
      exact ⟨rfl, rfl⟩)
  rw [map_getD_range] at hs
  rw [hs]

/-- On the diagonal the Koszul exponent of a site coordinate vanishes. -/
theorem siteSignL_diag (P : ℕ → ℕ → ZMod 2) : ∀ (pos r : List ℕ), siteSignL P pos r r = 0
  | [], _ => rfl
  | q :: pos, r => by
    rw [siteSignL, siteSignL_diag P pos r]
    have h : ∀ x : ZMod 2, x + x = 0 := by decide
    simp [h]

/-- The trace of the block density is the squared norm of the block at the letters of its positions. -/
theorem trBlock_densB (U : List (Fin G.pieces)) (B : (List ℕ → ℂ) × List ℕ) :
    trBlock U (densB G U B, B.2) = nsq G.spin (lettersAt (G := G) U B.2) B.1 := by
  unfold trBlock nsq densB
  refine Finset.sum_congr rfl fun t _ => ?_
  dsimp only
  rw [siteSignL_diag]
  simp [sgn, mul_comm]

/-! ## The marginal theorem -/

/-- The density of a spinor is the site vector of its signed coordinates. -/
theorem spinorDensity_eq_siteVec (U : List (Fin G.pieces)) (F : List ℕ → ℂ) :
    spinorDensity (spin := G.spin) (parity := G.parity) U (fun s => F (wordIdxNats s)) =
      siteVec U fun r c =>
        sgn ℂ (siteSignL (wordProfile G.parity U) (List.range U.length) r c) * (F r * star (F c)) := by
  ext y u
  rw [VerificationData.spinorDensity_eq_opCoordsOf]
  simp only [VerificationData.opCoordsOf, Matrix.of_apply, siteVec, Matrix.vecMulVec_apply, Pi.star_apply]
  congr 2
  rw [← signExp_siteIdx G.spin G.parity (spinorDensity.rowOf y) (spinorDensity.colOf y), siteIdx_rowOf_colOf]

/-- **The marginal of the density of a product of homogeneous blocks on a built family at one of its blocks**: the
product of the squared norms of the other blocks times the density of the block on its own letters (Section 15). -/
theorem maskD_density_blkProd (hspin : ∀ a, 0 < G.spin a) {n : ℕ} {ps : List (List ℕ)} (hB : Built n ps)
    (U : List (Fin G.pieces)) (hU : U.length = n) (bl₁ bl₂ : List ((List ℕ → ℂ) × List ℕ))
    (b : (List ℕ → ℂ) × List ℕ) (hbl : (bl₁ ++ b :: bl₂).map Prod.snd = ps)
    (hhom : ∀ B ∈ bl₁ ++ b :: bl₂, HomogAt G.spin G.parity U B.2 B.1) :
    (VDiag.maskD G U (maskOf n b.2)).omega *
        spinorDensity (spin := G.spin) (parity := G.parity) U
          (fun s => blkProd (wordProfile G.parity U) (bl₁ ++ b :: bl₂) (wordIdxNats s)) =
      ((bl₁ ++ bl₂).map fun B => nsq G.spin (lettersAt (G := G) U B.2) B.1).prod •
        spinorDensity (spin := G.spin) (parity := G.parity) (maskW G U (maskOf n b.2))
          (fun t => b.1 (wordIdxNats t)) := by
  subst hU
  set bl := bl₁ ++ b :: bl₂ with hbl_def
  have hlt : ∀ B ∈ bl, ∀ q ∈ B.2, q < U.length := by
    intro B hB' q hq
    have hmem : B.2 ∈ ps := hbl ▸ List.mem_map_of_mem hB'
    exact hB.lt _ hmem q hq
  have hsorted : ∀ B ∈ bl, B.2.Pairwise (· < ·) := by
    intro B hB'
    exact hB.sorted _ (hbl ▸ List.mem_map_of_mem hB')
  -- the density as a product of block site densities
  have hdens : spinorDensity (spin := G.spin) (parity := G.parity) U
      (fun s => blkProd (wordProfile G.parity U) bl (wordIdxNats s)) =
      siteVec U (blockFun (bl.map fun B => (densB G U B, B.2))) := by
    rw [spinorDensity_eq_siteVec]
    ext y u
    simp only [siteVec, Matrix.of_apply]
    rw [density_blkProd G.spin G.parity hspin hB U rfl bl hbl hhom (spinorDensity.rowOf y) (spinorDensity.colOf y)]
    unfold blockFun
    rw [List.map_map]
    refine congrArg List.prod (List.map_congr_left fun B hB' => ?_)
    exact densL_eq_densB G U B (hlt B hB') _ _
  rw [hdens]
  ext y u
  rw [maskD_omega_apply, Matrix.smul_apply, smul_eq_mul]
  have hperm : (bl.map fun B => (densB G U B, B.2)).Perm
      ((densB G U b, b.2) :: (bl₁ ++ bl₂).map fun B => (densB G U B, B.2)) := by
    rw [hbl_def, List.map_append, List.map_cons, List.map_append]
    exact List.perm_middle
  rw [show blockFun (bl.map fun B => (densB G U B, B.2)) =
      blockFun ((densB G U b, b.2) :: (bl₁ ++ bl₂).map fun B => (densB G U B, B.2)) from
    funext fun r => funext fun c => blockFun_perm hperm r c]
  have hb : b ∈ bl := by rw [hbl_def]; simp
  have hW : maskW G U (maskOf U.length b.2) = lettersAt (G := G) U b.2 := maskW_maskOf G U b.2 (hsorted b hb) (hlt b hb)
  have hlenW : (maskW G U (maskOf U.length b.2)).length = b.2.length := by
    rw [hW, length_lettersAt (G := G) U b.2 (hlt b hb)]
  have hpos : (((densB G U b, b.2) :: (bl₁ ++ bl₂).map fun B => (densB G U B, B.2)).flatMap Prod.snd).Perm
      (List.range U.length) := by
    have e : ((densB G U b, b.2) :: (bl₁ ++ bl₂).map fun B => (densB G U B, B.2)).flatMap Prod.snd =
        (b :: (bl₁ ++ bl₂)).flatMap Prod.snd := by
      simp only [List.flatMap_cons, List.flatMap_map]
    rw [e]
    have hp2 : (bl.flatMap Prod.snd).Perm ((b :: (bl₁ ++ bl₂)).flatMap Prod.snd) :=
      List.Perm.flatMap_right _ (by rw [hbl_def]; exact List.perm_middle)
    exact hp2.symm.trans (by rw [flatMap_snd_eq hbl]; exact hB.perm)
  rw [margSum_blockFun U (densB G U b, b.2) ((bl₁ ++ bl₂).map fun B => (densB G U B, B.2)) hpos
    (fun B hB' => by
      rcases List.mem_cons.mp hB' with rfl | hB'
      · exact hsorted b hb
      · obtain ⟨B₁, hB₁, rfl⟩ := List.mem_map.mp hB'
        exact hsorted B₁ (by rw [hbl_def]; rcases List.mem_append.mp hB₁ with h | h <;> simp [h]))
    _ _ (by rw [length_nats, hlenW]) (by rw [length_nats, hlenW])]
  rw [List.map_map]
  congr 1
  · exact congrArg List.prod (List.map_congr_left fun B _ => trBlock_densB G U B)
  · rw [spinorDensity_eq_siteVec]
    simp only [siteVec, Matrix.of_apply]
    unfold densB
    rw [← hW, ← hlenW]

end HullProduct

end SymPlGH.Evaluation.Odd.Record
