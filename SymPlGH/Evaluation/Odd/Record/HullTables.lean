module

public import SymPlGH.Evaluation.Odd.Record.HullPlacement

@[expose] public section

attribute [local simp] Function.swap

/-!
# The blocks of a product read by the overlap with stored unit vectors

See Section 13.

The density of a multiple of a spinor is the squared modulus times its density (`spinorDensity_smul`), so the marginal
of the density of a block form at one block is the block density times the squared modulus of the scalar and the
squared norms of the other blocks (`maskD_density_blockForm`). The pairing of the densities of two vectors of a word is
the squared modulus of their overlap (`pairing_spinorDensity`). A vector whose overlap with a unit vector has squared
modulus its squared norm is the overlap times the unit vector (`eq_mul_of_overlap`). Blocks that are fixed multiples of
the blocks of another list on the same positions give a fixed multiple of its product (`PropBlocks.blkProd_mul`). The
density of a multiple of a spinor is the density of the spinor times the ratio of the squared norms
(`spinorDensity_eq_ratio`). The traces in place preserve the trace (`sum_margSum_diag`, `trS_maskD_spinorDensity`).
If the pairing of the density of a stored unit vector with the marginal at every group equals the squared norm, the
spinor is a fixed multiple of the product of the stored vectors (`exists_mul_tableProduct`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

namespace HullProduct

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (sgn SiteMatrix WordSiteIdx siteAdj)
open scoped BigOperators

variable {L : ExactFieldPresentation} {R : RecordDatum L} {G : VGens R}

/-! ## Densities of multiples and marginals of block forms -/

/-- **The marginal of the density of a block form at one of its blocks**: the density of the block times the squared
modulus of the scalar and the squared norms of the other blocks. -/
theorem maskD_density_blockForm (hspin : ∀ a, 0 < G.spin a) {n : ℕ} {ps : List (List ℕ)} (hB : Built n ps)
    (U : List (Fin G.pieces)) (hU : U.length = n) (bl₁ bl₂ : List ((List ℕ → ℂ) × List ℕ))
    (b : (List ℕ → ℂ) × List ℕ) (hbl : (bl₁ ++ b :: bl₂).map Prod.snd = ps)
    (hhom : ∀ B ∈ bl₁ ++ b :: bl₂, HomogAt G.spin G.parity U B.2 B.1) (c : ℂ) (F : List ℕ → ℂ)
    (hF : ∀ s : WordIdx G.spin U, F (wordIdxNats s) =
      c * blkProd (wordProfile G.parity U) (bl₁ ++ b :: bl₂) (wordIdxNats s)) :
    (VDiag.maskD G U (maskOf n b.2)).omega *
        spinorDensity (spin := G.spin) (parity := G.parity) U (fun s => F (wordIdxNats s)) =
      (c * star c * ((bl₁ ++ bl₂).map fun B => nsq G.spin (lettersAt (G := G) U B.2) B.1).prod) •
        spinorDensity (spin := G.spin) (parity := G.parity) (maskW G U (maskOf n b.2))
          (fun t => b.1 (wordIdxNats t)) := by
  have e : (fun s : WordIdx G.spin U => F (wordIdxNats s)) =
      fun s => c * blkProd (wordProfile G.parity U) (bl₁ ++ b :: bl₂) (wordIdxNats s) := funext hF
  rw [e, spinorDensity_smul c (fun s => blkProd (wordProfile G.parity U) (bl₁ ++ b :: bl₂) (wordIdxNats s)),
    ← Complex.star_def, Matrix.mul_smul, maskD_density_blkProd G hspin hB U hU bl₁ bl₂ b hbl hhom, smul_smul]

/-! ## The pairing of two densities -/

/-- A sum over the site indices of a word is the double sum over the row and column indices. -/
theorem sum_siteIdx_eq (J : List (Fin G.pieces)) (f : WordIdx G.spin J → WordIdx G.spin J → ℂ) :
    ∑ y : WordSiteIdx (pieceSites G.spin G.parity) J,
        f (spinorDensity.rowOf (spin := G.spin) (parity := G.parity) y)
          (spinorDensity.colOf (spin := G.spin) (parity := G.parity) y) =
      ∑ r : WordIdx G.spin J, ∑ c : WordIdx G.spin J, f r c := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (siteIdxEquiv (spin := G.spin) (parity := G.parity) J) _ _ fun y => rfl

/-- **The pairing of the densities of two vectors of a word** is the squared modulus of their overlap. -/
theorem pairing_spinorDensity (J : List (Fin G.pieces)) (t g : List ℕ → ℂ) :
    (siteAdj (starRingEnd ℂ) (spinorDensity (spin := G.spin) (parity := G.parity) J fun w => t (wordIdxNats w)) *
        spinorDensity (spin := G.spin) (parity := G.parity) J fun w => g (wordIdxNats w)) () () =
      (∑ w : WordIdx G.spin J, star (t (wordIdxNats w)) * g (wordIdxNats w)) *
        star (∑ w : WordIdx G.spin J, star (t (wordIdxNats w)) * g (wordIdxNats w)) := by
  rw [Matrix.mul_apply]
  simp only [siteAdj, Matrix.map_apply, Matrix.transpose_apply]
  rw [VerificationData.spinorDensity_eq_opCoordsOf, VerificationData.spinorDensity_eq_opCoordsOf]
  simp only [VerificationData.opCoordsOf, Matrix.of_apply, Matrix.vecMulVec_apply, Pi.star_apply]
  have e : ∀ y : WordSiteIdx (pieceSites G.spin G.parity) J,
      (starRingEnd ℂ) (sgn ℂ (spinorDensity.signExp y) *
          (t (wordIdxNats (spinorDensity.rowOf (spin := G.spin) (parity := G.parity) y)) *
            star (t (wordIdxNats (spinorDensity.colOf (spin := G.spin) (parity := G.parity) y))))) *
        (sgn ℂ (spinorDensity.signExp y) *
          (g (wordIdxNats (spinorDensity.rowOf (spin := G.spin) (parity := G.parity) y)) *
            star (g (wordIdxNats (spinorDensity.colOf (spin := G.spin) (parity := G.parity) y))))) =
        (star (t (wordIdxNats (spinorDensity.rowOf (spin := G.spin) (parity := G.parity) y))) *
            g (wordIdxNats (spinorDensity.rowOf (spin := G.spin) (parity := G.parity) y))) *
          star (star (t (wordIdxNats (spinorDensity.colOf (spin := G.spin) (parity := G.parity) y))) *
            g (wordIdxNats (spinorDensity.colOf (spin := G.spin) (parity := G.parity) y))) := by
    intro y
    have hs := sgn_mul_self_one (𝕜 := ℂ) (spinorDensity.signExp (spin := G.spin) (parity := G.parity) y)
    have hc : (starRingEnd ℂ) (sgn ℂ (spinorDensity.signExp (spin := G.spin) (parity := G.parity) y)) =
        sgn ℂ (spinorDensity.signExp (spin := G.spin) (parity := G.parity) y) := star_sgn_eq_sgn _
    rw [map_mul, hc, map_mul]
    simp only [Complex.star_def, map_mul, Complex.conj_conj]
    linear_combination (t (wordIdxNats (spinorDensity.colOf (spin := G.spin) (parity := G.parity) y)) *
      (starRingEnd ℂ) (t (wordIdxNats (spinorDensity.rowOf (spin := G.spin) (parity := G.parity) y))) *
      g (wordIdxNats (spinorDensity.rowOf (spin := G.spin) (parity := G.parity) y)) *
      (starRingEnd ℂ) (g (wordIdxNats (spinorDensity.colOf (spin := G.spin) (parity := G.parity) y)))) * hs
  rw [Finset.sum_congr rfl fun y _ => e y]
  rw [sum_siteIdx_eq J fun r c => star (t (wordIdxNats r)) * g (wordIdxNats r) *
    star (star (t (wordIdxNats c)) * g (wordIdxNats c))]
  rw [star_sum, Finset.sum_mul_sum]

/-! ## Equality in the overlap with a unit vector -/

/-- `star z * z` is the squared norm of `z`. -/
theorem star_mul_self_eq (z : ℂ) : star z * z = ((Complex.normSq z : ℝ) : ℂ) := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj]

/-- **A vector whose overlap with a unit vector has squared modulus its squared norm** is the overlap times the unit
vector (equality in the Cauchy–Schwarz inequality). -/
theorem eq_mul_of_overlap {J : List (Fin G.pieces)} (t g : List ℕ → ℂ) (ht : nsq G.spin J t = 1)
    (hov : (∑ w : WordIdx G.spin J, star (t (wordIdxNats w)) * g (wordIdxNats w)) *
        star (∑ w : WordIdx G.spin J, star (t (wordIdxNats w)) * g (wordIdxNats w)) = nsq G.spin J g) :
    ∀ w : WordIdx G.spin J, g (wordIdxNats w) =
      (∑ w' : WordIdx G.spin J, star (t (wordIdxNats w')) * g (wordIdxNats w')) * t (wordIdxNats w) := by
  set κ := ∑ w' : WordIdx G.spin J, star (t (wordIdxNats w')) * g (wordIdxNats w') with hκ
  have hsum : ∑ w : WordIdx G.spin J, star (g (wordIdxNats w) - κ * t (wordIdxNats w)) *
      (g (wordIdxNats w) - κ * t (wordIdxNats w)) = 0 := by
    have hexp : ∀ w : WordIdx G.spin J, star (g (wordIdxNats w) - κ * t (wordIdxNats w)) *
        (g (wordIdxNats w) - κ * t (wordIdxNats w)) =
          star (g (wordIdxNats w)) * g (wordIdxNats w) -
            κ * (star (g (wordIdxNats w)) * t (wordIdxNats w)) -
            star κ * (star (t (wordIdxNats w)) * g (wordIdxNats w)) +
            κ * star κ * (star (t (wordIdxNats w)) * t (wordIdxNats w)) := fun w => by
      simp only [star_sub, star_mul']
      ring
    rw [Finset.sum_congr rfl fun w _ => hexp w, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    have h1 : ∑ w : WordIdx G.spin J, star (g (wordIdxNats w)) * t (wordIdxNats w) = star κ := by
      rw [hκ, star_sum]
      exact Finset.sum_congr rfl fun w _ => by rw [star_mul', star_star, mul_comm]
    unfold nsq at ht hov
    rw [h1, ← hκ, ht, ← hov]
    ring
  have hzero : ∀ w : WordIdx G.spin J, g (wordIdxNats w) - κ * t (wordIdxNats w) = 0 := by
    simp_rw [star_mul_self_eq] at hsum
    rw [← Complex.ofReal_sum, Complex.ofReal_eq_zero] at hsum
    intro w
    have := (Finset.sum_eq_zero_iff_of_nonneg fun w _ => Complex.normSq_nonneg _).mp hsum w (Finset.mem_univ w)
    exact Complex.normSq_eq_zero.mp this
  intro w
  exact sub_eq_zero.mp (hzero w)

/-! ## Products of proportional blocks -/

/-- Two lists of blocks on the same positions, every block of the first a fixed multiple of the corresponding block of
the second at the restrictions of every basis tuple of `U`. -/
def PropBlocks (U : List (Fin G.pieces)) (bl tl : List ((List ℕ → ℂ) × List ℕ)) : Prop :=
  List.Forall₂ (fun B T => B.2 = T.2 ∧ ∃ κ : ℂ, ∀ s : WordIdx G.spin U,
    B.1 (B.2.map fun q => (wordIdxNats s).getD q 0) = κ * T.1 (T.2.map fun q => (wordIdxNats s).getD q 0)) bl tl

/-- Proportional families of blocks have the same positions. -/
theorem PropBlocks.map_snd {U : List (Fin G.pieces)} :
    ∀ {bl tl : List ((List ℕ → ℂ) × List ℕ)}, PropBlocks U bl tl → bl.map Prod.snd = tl.map Prod.snd
  | _, _, .nil => rfl
  | _, _, .cons h hrest => by
    rw [List.map_cons, List.map_cons, h.1, PropBlocks.map_snd hrest]

/-- Proportional families of blocks have products that differ by a scalar. -/
theorem PropBlocks.prod {U : List (Fin G.pieces)} :
    ∀ {bl tl : List ((List ℕ → ℂ) × List ℕ)}, PropBlocks U bl tl → ∃ κ : ℂ, ∀ s : WordIdx G.spin U,
      (bl.map fun B => B.1 (B.2.map fun q => (wordIdxNats s).getD q 0)).prod =
        κ * (tl.map fun T => T.1 (T.2.map fun q => (wordIdxNats s).getD q 0)).prod
  | _, _, .nil => ⟨1, fun _ => by simp⟩
  | _, _, .cons h hrest => by
    obtain ⟨κ₁, hκ₁⟩ := h.2
    obtain ⟨κ₂, hκ₂⟩ := PropBlocks.prod hrest
    refine ⟨κ₁ * κ₂, fun s => ?_⟩
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, hκ₁ s, hκ₂ s]
    ring

/-- **Blocks that are fixed multiples of the blocks of another list on the same positions** give a fixed multiple of
its product. -/
theorem PropBlocks.blkProd_mul {U : List (Fin G.pieces)} (P : ℕ → ℕ → ZMod 2)
    {bl tl : List ((List ℕ → ℂ) × List ℕ)} (h : PropBlocks U bl tl) :
    ∃ κ : ℂ, ∀ s : WordIdx G.spin U, SymPlGH.Evaluation.Odd.Record.blkProd P bl (wordIdxNats s) =
      κ * SymPlGH.Evaluation.Odd.Record.blkProd P tl (wordIdxNats s) := by
  obtain ⟨κ, hκ⟩ := h.prod
  refine ⟨κ, fun s => ?_⟩
  have hflat : bl.flatMap Prod.snd = tl.flatMap Prod.snd := by
    rw [flatMap_snd_eq h.map_snd, flatMap_snd_eq rfl]
  unfold SymPlGH.Evaluation.Odd.Record.blkProd
  rw [hflat, hκ s]
  ring

/-! ## The density of a multiple by the ratio of the squared norms -/

/-! ## Traces of states and of marginals -/

/-- The trace of a state of a word: the sum of its diagonal coordinates. -/
def trS (J : List (Fin G.pieces)) (M : SiteMatrix ℂ (pieceSites G.spin G.parity) [] J) : ℂ :=
  ∑ r : WordIdx G.spin J, M (siteIdx (parity := G.parity) r r) ()

/-- The site trace commutes with scalars. -/
theorem trS_smul (J : List (Fin G.pieces)) (μ : ℂ) (M : SiteMatrix ℂ (pieceSites G.spin G.parity) [] J) :
    trS J (μ • M) = μ * trS J M := by
  unfold trS
  simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]

/-- **The trace of the density of a vector is its squared norm.** -/
theorem trS_spinorDensity (J : List (Fin G.pieces)) (g : List ℕ → ℂ) :
    trS J (spinorDensity (spin := G.spin) (parity := G.parity) J fun w => g (wordIdxNats w)) = nsq G.spin J g := by
  unfold trS nsq
  rw [spinorDensity_eq_siteVec G J g]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [siteVec, Matrix.of_apply, rowOf_siteIdx, colOf_siteIdx, siteSignL_diag]
  simp [sgn, mul_comm]

/-- **The traces in place preserve the trace.** -/
theorem sum_margSum_diag : ∀ (U : List (Fin G.pieces)) (m : List Bool) (f : List ℕ → List ℕ → ℂ),
    ∑ r : WordIdx G.spin (maskW G U m), margSum (G := G) U m f (wordIdxNats r) (wordIdxNats r) =
      ∑ s : WordIdx G.spin U, f (wordIdxNats s) (wordIdxNats s)
  | [], m, f => by
    cases m <;> rfl
  | a :: U, true :: m, f => by
    change ∑ r : Fin (G.spin a) × WordIdx G.spin (maskW G U m),
        margSum (G := G) U m (fun r' c' => f (r.1.val :: r') (r.1.val :: c')) (wordIdxNats r.2) (wordIdxNats r.2) =
      ∑ s : Fin (G.spin a) × WordIdx G.spin U, f (s.1.val :: wordIdxNats s.2) (s.1.val :: wordIdxNats s.2)
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ => sum_margSum_diag U m fun r' c' => f (i.val :: r') (i.val :: c')
  | a :: U, false :: m, f => by
    change ∑ r : WordIdx G.spin (maskW G U m), ∑ i : Fin (G.spin a),
        margSum (G := G) U m (fun r' c' => f (i.val :: r') (i.val :: c')) (wordIdxNats r) (wordIdxNats r) =
      ∑ s : Fin (G.spin a) × WordIdx G.spin U, f (s.1.val :: wordIdxNats s.2) (s.1.val :: wordIdxNats s.2)
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ => sum_margSum_diag U m fun r' c' => f (i.val :: r') (i.val :: c')
  | a :: U, [], f => by
    change ∑ r : WordIdx G.spin (maskW G U []), ∑ i : Fin (G.spin a),
        margSum (G := G) U [] (fun r' c' => f (i.val :: r') (i.val :: c')) (wordIdxNats r) (wordIdxNats r) =
      ∑ s : Fin (G.spin a) × WordIdx G.spin U, f (s.1.val :: wordIdxNats s.2) (s.1.val :: wordIdxNats s.2)
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ => sum_margSum_diag U [] fun r' c' => f (i.val :: r') (i.val :: c')

/-- **The trace of a marginal is the trace of the state.** -/
theorem trS_maskD (U : List (Fin G.pieces)) (m : List Bool) (f : List ℕ → List ℕ → ℂ) :
    trS (maskW G U m) ((VDiag.maskD G U m).omega * siteVec U f) =
      ∑ s : WordIdx G.spin U, f (wordIdxNats s) (wordIdxNats s) := by
  unfold trS
  refine (Finset.sum_congr rfl fun r _ => ?_).trans (sum_margSum_diag U m f)
  rw [maskD_omega_apply, rowOf_siteIdx, colOf_siteIdx]

/-- **The trace of the marginal of the density of a spinor is its squared norm.** -/
theorem trS_maskD_spinorDensity (U : List (Fin G.pieces)) (m : List Bool) (F : List ℕ → ℂ) :
    trS (maskW G U m) ((VDiag.maskD G U m).omega *
      spinorDensity (spin := G.spin) (parity := G.parity) U fun s => F (wordIdxNats s)) = nsq G.spin U F := by
  rw [spinorDensity_eq_siteVec G U F, trS_maskD]
  unfold nsq
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [siteSignL_diag]
  simp [sgn, mul_comm]

/-! ## The blocks read by the overlap with stored unit vectors -/

/-- Reading a valid index list at positions in range gives a valid index list of the letters at those positions. -/
theorem valid_lettersAt (U : List (Fin G.pieces)) {L : List ℕ} (hL : Valid G.spin U L) :
    ∀ pos : List ℕ, (∀ q ∈ pos, q < U.length) →
      Valid G.spin (lettersAt (G := G) U pos) (pos.map fun q => L.getD q 0)
  | [], _ => by simp [lettersAt]
  | q :: pos, h => by
    have hq := h q (by simp)
    rw [lettersAt_cons_of_lt G U q pos hq, List.map_cons]
    refine List.Forall₂.cons ?_ (valid_lettersAt U hL pos fun x hx => h x (by simp [hx]))
    obtain ⟨hlen, hget⟩ := List.forall₂_iff_get.mp hL
    have hqL : q < L.length := by rw [hlen]; exact hq
    rw [List.getD_eq_getElem _ _ hqL]
    exact hget q hqL hq

/-- A pointwise relation between two lists implies every weaker relation that holds on its pairs. -/
theorem forall₂_imp_mem {α β : Type} {R S : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → (∀ a ∈ l₁, ∀ b, R a b → S a b) → List.Forall₂ S l₁ l₂
  | _, _, .nil, _ => .nil
  | _, _, .cons h hrest, hRS =>
    .cons (hRS _ (by simp) _ h) (forall₂_imp_mem hrest fun a ha b hab => hRS a (by simp [ha]) b hab)

/-- **A stored unit vector reading the marginal of a block form at a group is proportional to its block**
(Section 15): if the pairing of the density of a unit vector `T` with the marginal of the density of `F` at the group
of a block `B` is the squared norm of `F`, then `B` is a fixed multiple of `T` at every index of the word. -/
theorem propBlock_of_marginal (hspin : ∀ a, 0 < G.spin a) {n : ℕ} {ps : List (List ℕ)} (hB : Built n ps)
    (U : List (Fin G.pieces)) (hU : U.length = n) (bl₁ bl₂ : List ((List ℕ → ℂ) × List ℕ))
    (B : (List ℕ → ℂ) × List ℕ) (hbl : (bl₁ ++ B :: bl₂).map Prod.snd = ps)
    (hhom : ∀ B' ∈ bl₁ ++ B :: bl₂, HomogAt G.spin G.parity U B'.2 B'.1) (c : ℂ) (F : List ℕ → ℂ)
    (hF : ∀ s : WordIdx G.spin U, F (wordIdxNats s) =
      c * blkProd (wordProfile G.parity U) (bl₁ ++ B :: bl₂) (wordIdxNats s))
    (hnF : nsq G.spin U F ≠ 0) (T : (List ℕ → ℂ) × List ℕ) (h2 : B.2 = T.2)
    (ht1 : nsq G.spin (maskW G U (maskOf n B.2)) T.1 = 1)
    (hpair : (siteAdj (starRingEnd ℂ) (spinorDensity (spin := G.spin) (parity := G.parity) (maskW G U (maskOf n B.2))
          fun w => T.1 (wordIdxNats w)) *
        ((VDiag.maskD G U (maskOf n B.2)).omega *
          spinorDensity (spin := G.spin) (parity := G.parity) U fun s => F (wordIdxNats s))) () () =
        nsq G.spin U F) :
    ∃ κ : ℂ, ∀ s : WordIdx G.spin U,
      B.1 (B.2.map fun q => (wordIdxNats s).getD q 0) = κ * T.1 (T.2.map fun q => (wordIdxNats s).getD q 0) := by
  set J := maskW G U (maskOf n B.2)
  set μ := c * star c * ((bl₁ ++ bl₂).map fun B' => nsq G.spin (lettersAt (G := G) U B'.2) B'.1).prod
  have hM := maskD_density_blockForm hspin hB U hU bl₁ bl₂ B hbl hhom c F hF
  set ov := ∑ w : WordIdx G.spin J, star (T.1 (wordIdxNats w)) * B.1 (wordIdxNats w)
  have hp : μ * (ov * star ov) = nsq G.spin U F := by
    rw [← hpair, hM, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, pairing_spinorDensity]
  have htr : μ * nsq G.spin J B.1 = nsq G.spin U F := by
    rw [← trS_maskD_spinorDensity U (maskOf n B.2) F, hM, trS_smul, trS_spinorDensity]
  have hμ : μ ≠ 0 := fun h0 => hnF (by rw [← htr, h0, zero_mul])
  have hov : ov * star ov = nsq G.spin J B.1 := mul_left_cancel₀ hμ (hp.trans htr.symm)
  have heq := eq_mul_of_overlap T.1 B.1 ht1 hov
  refine ⟨ov, fun s => ?_⟩
  have hsorted := hB.sorted B.2 (hbl ▸ List.mem_map_of_mem (by simp))
  have hlt : ∀ q ∈ B.2, q < U.length := fun q hq =>
    hU ▸ hB.lt B.2 (hbl ▸ List.mem_map_of_mem (by simp)) q hq
  have hval := valid_lettersAt U (valid_nats G.spin s) B.2 hlt
  rw [← maskW_maskOf G U B.2 hsorted hlt] at hval
  obtain ⟨w, hw⟩ := (exists_wordIdx_iff G.spin _ _).2 (hU ▸ hval)
  rw [← h2, ← hw]
  exact heq w

/-- **The blocks of a block form read by the overlap with stored unit vectors** (Section 15): if the pairing of the
density of a stored unit vector with the marginal of the density of `F` at a group is the squared norm of `F`, for
every group, then `F` is a fixed multiple of the product of the stored vectors. -/
theorem exists_mul_tableProduct (hspin : ∀ a, 0 < G.spin a) {n : ℕ} {ps : List (List ℕ)} (hB : Built n ps)
    (U : List (Fin G.pieces)) (hU : U.length = n) (F : List ℕ → ℂ) (s₀ : WordIdx G.spin U)
    (hs₀ : F (wordIdxNats s₀) ≠ 0) (c : ℂ) (bl : List ((List ℕ → ℂ) × List ℕ)) (hbl : bl.map Prod.snd = ps)
    (hhom : ∀ B ∈ bl, HomogAt G.spin G.parity U B.2 B.1)
    (hF : ∀ s : WordIdx G.spin U, F (wordIdxNats s) = c * blkProd (wordProfile G.parity U) bl (wordIdxNats s))
    (tl : List ((List ℕ → ℂ) × List ℕ))
    (htl : List.Forall₂ (fun B T => B.2 = T.2 ∧ nsq G.spin (maskW G U (maskOf n B.2)) T.1 = 1 ∧
      (siteAdj (starRingEnd ℂ) (spinorDensity (spin := G.spin) (parity := G.parity) (maskW G U (maskOf n B.2))
          fun w => T.1 (wordIdxNats w)) *
        ((VDiag.maskD G U (maskOf n B.2)).omega *
          spinorDensity (spin := G.spin) (parity := G.parity) U fun s => F (wordIdxNats s))) () () =
        nsq G.spin U F) bl tl) :
    ∃ κ : ℂ, ∀ s : WordIdx G.spin U, F (wordIdxNats s) = κ * blkProd (wordProfile G.parity U) tl (wordIdxNats s) := by
  have hnF : nsq G.spin U F ≠ 0 := nsq_ne_zero G.spin F s₀ hs₀
  have hprop : PropBlocks U bl tl := by
    refine forall₂_imp_mem htl fun B hB' T hBT => ⟨hBT.1, ?_⟩
    obtain ⟨bl₁, bl₂, rfl⟩ := List.append_of_mem hB'
    exact propBlock_of_marginal hspin hB U hU bl₁ bl₂ B hbl hhom c F hF hnF T hBT.1 hBT.2.1 hBT.2.2
  obtain ⟨κ, hκ⟩ := hprop.blkProd_mul (wordProfile G.parity U)
  exact ⟨c * κ, fun s => by rw [hF s, hκ s, mul_assoc]⟩

end HullProduct

end SymPlGH.Evaluation.Odd.Record
