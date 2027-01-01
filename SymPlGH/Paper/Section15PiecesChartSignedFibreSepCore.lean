module

public import SymPlGH.Evaluation.Symmetric.SeparabilityFibre
public import SymPlGH.Paper.Section15PiecesT2_1572Coords

/-!
# The reading of the separability diagram, in coordinates (Lemma 15.72, Step 8)

The separability diagram `D = m (1 ⊗ m c) (m^* u ⊗ 1)` of an algebra with product `m`, unit `u` and passage `c`,
read in signed coordinates, is the separability operator: with the reading `M` of the product, `U` of the unit and the
signed exchange read through a splitting `σ` of the coordinates of a product, the matrix
`M (1 ⊗ M Sw) (M^* U ⊗ 1)` (the two products of the three strands read through two splittings `α`, `β` of one triple
product, associative with `σ`, and the unit strand through a splitting `ε` onto a point) is, in a numbering `E` of the
coordinates, the expression `m (1 ⊗ m F) (assoc) (m^* u ⊗ ·)` of `FinSuperStarAlgebra.sep_mulVec_eq`, with
`F = superFlipFin γ γ` the super flip of the parity `γ = (-1)^{par}`.

* `superSwap_eq_superFlipFin`: the signed exchange is the super flip of the diagonal parity, through a numbering;
* `sepDiagramCore_mulVec`: **the reading of the separability diagram** in the numbered coordinates.

Paper: Lemma 15.72 (Step 8, the calculus of the lifts: the bundle of `Z` is read as the projection onto the span of the
units of the summands); Lemma 15.63 (Step 3, the centre: `Z = |G| m (m ⊗ 1)(1 ⊗ c)(𝔴 ⊗ 1)`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.Algebra.SuperStar SymPlGH.Algebra.SuperStar.FinSuperStarAlgebra
open SymPlGH.Evaluation.Symmetric OrderedCoordinateMatrix
open scoped Kronecker BigOperators

variable {S0 S1 S2 S3 : Type} [Fintype S0] [DecidableEq S0] [Fintype S1] [DecidableEq S1] [Fintype S2]
  [DecidableEq S2] [Fintype S3] [DecidableEq S3]

theorem sign_zmod2 (a b : ZMod 2) :
    (-1 : ℂ) ^ (a * b).val = (1 / 2 : ℂ) * (1 + (-1) ^ a.val + (-1) ^ b.val - (-1) ^ a.val * (-1) ^ b.val) := by
  have h0 : (0 : ZMod 2).val = 0 := rfl
  have h1 : (1 : ZMod 2).val = 1 := rfl
  have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases h a with rfl | rfl <;> rcases h b with rfl | rfl <;> norm_num [h0, h1]

/-- **The signed exchange is the super flip of the diagonal parity** through a numbering of the coordinates. -/
theorem superSwap_eq_superFlipFin (par : S1 → ZMod 2) {N : ℕ} (E : S1 ≃ Fin N) :
    superSwap par par = (superFlipFin ((parityOpS par).submatrix E.symm E.symm)
      ((parityOpS par).submatrix E.symm E.symm)).submatrix (E.prodCongr E) (E.prodCongr E) := by
  set G := (parityOpS par).submatrix E.symm E.symm with hG
  have hGe : ∀ a b : S1, G (E a) (E b) = if a = b then (-1 : ℂ) ^ (par a).val else 0 := fun a b => by
    simp [hG, parityOpS, Matrix.diagonal_apply]
  have hK : ∀ a b a' b' : S1,
      ((1 / 2 : ℂ) • (1 + G ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ) + (1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ G - G ⊗ₖ G))
        (E a, E b) (E a', E b') = if a = a' ∧ b = b' then (-1 : ℂ) ^ (par a * par b).val else 0 := by
    intro a b a' b'
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.kroneckerMap_apply,
      hGe, Prod.mk.injEq, E.injective.eq_iff, smul_eq_mul]
    by_cases ha : a = a' <;> by_cases hb : b = b'
    · subst ha hb
      simp only [and_self, ite_true, _root_.mul_one, _root_.one_mul]
      rw [sign_zmod2]
      try ring
    · simp [ha, hb]
    · simp [ha, hb]
    · simp [ha, hb]
  ext ⟨p1, p2⟩ ⟨r1, r2⟩
  simp only [Matrix.submatrix_apply, Equiv.prodCongr_apply, Prod.map]
  rw [superFlipFin, Matrix.mul_apply, Finset.sum_eq_single (E p2, E p1)]
  · rw [ofEquiv, Matrix.of_apply, if_pos (by simp [Equiv.prodComm_apply]), _root_.one_mul, hK]
    simp only [superSwap, Matrix.of_apply]
    by_cases h2 : p2 = r1 <;> by_cases h1 : p1 = r2
    · subst h2 h1; simp
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
  · rintro ⟨w1, w2⟩ _ hw
    have hne : ¬ ((E p1, E p2) = (Equiv.prodComm (Fin N) (Fin N)) (w1, w2)) := by
      intro h
      apply hw
      simp only [Equiv.prodComm_apply, Prod.swap, Prod.mk.injEq] at h
      rw [h.1, h.2]
    rw [ofEquiv, Matrix.of_apply, if_neg hne, MulZeroClass.zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

variable (par : S1 → ZMod 2) (σ : S2 ≃ S1 × S1) (α : S3 ≃ S1 × S2) (β : S3 ≃ S2 × S1) (ε : S1 ≃ S0 × S1)
  (o : S0) (Mm : Matrix S1 S2 ℂ) (U : Matrix S1 S0 ℂ) {N : ℕ} (E : S1 ≃ Fin N)

/-- The reading of the separability diagram in the signed coordinates: `M (1 ⊗ M Sw)(M^* U ⊗ 1)`, the three strands
read through the splittings `α`, `β`, and the unit strand through `ε`. -/
def sepDiagramCore : Matrix S1 S1 ℂ :=
  Mm * ((1 : Matrix S1 S1 ℂ) ⊗ₖ (Mm * (superSwap par par).submatrix σ σ)).submatrix σ α *
    ((Mmᴴ * U) ⊗ₖ (1 : Matrix S1 S1 ℂ)).submatrix β ε

/-- The numbering of the coordinates of a product. -/
abbrev pairNum : S2 ≃ Fin N × Fin N := σ.trans (E.prodCongr E)

set_option maxHeartbeats 800000 in
/-- **The reading of the separability diagram** in a numbering `E`: when `ε` puts every coordinate beside the point
`o` and the splittings `α`, `β` of the triple product are associative with `σ`, it is
`m (1 ⊗ m F)(assoc)(m^* u ⊗ ·)` with `m = M` numbered, `u` the numbered column of `U` at `o` and `F` the super flip
of the numbered parity. -/
theorem sepDiagramCore_mulVec (ho : ∀ s : S0, s = o) (hε : ∀ x, ε x = (o, x))
    (hassoc : ∀ t, ((σ (β t).1).1, ((σ (β t).1).2, (β t).2)) = ((α t).1, σ (α t).2)) (z : Fin N → ℂ) :
    (sepDiagramCore par σ α β ε Mm U).submatrix E.symm E.symm *ᵥ z =
      Mm.submatrix E.symm (pairNum σ E).symm *ᵥ
        (((1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ (Mm.submatrix E.symm (pairNum σ E).symm *
          superFlipFin ((parityOpS par).submatrix E.symm E.symm) ((parityOpS par).submatrix E.symm E.symm))) *ᵥ
        (ofEquiv (Equiv.prodAssoc _ _ _) *ᵥ
          vecTensor ((Mm.submatrix E.symm (pairNum σ E).symm)ᴴ *ᵥ fun n => U (E.symm n) o) z)) := by
  have hsw := superSwap_eq_superFlipFin par E
  set F := superFlipFin ((parityOpS par).submatrix E.symm E.symm) ((parityOpS par).submatrix E.symm E.symm)
  have hεs : ∀ x, ε.symm (o, x) = x := fun x => by rw [Equiv.symm_apply_eq, hε]
  -- the unit strand
  set c : S2 → ℂ := fun s => (Mmᴴ * U) s o with hc
  have hP1 : ∀ x : S1 → ℂ, ((Mmᴴ * U) ⊗ₖ (1 : Matrix S1 S1 ℂ)).submatrix β ε *ᵥ x =
      fun t => c (β t).1 * x (β t).2 := by
    intro x
    have hx : x ∘ ε.symm = vecTensor (fun _ : S0 => (1 : ℂ)) x := by
      funext ⟨s0, s1⟩
      rw [ho s0]
      simp [vecTensor, hεs]
    have hc1 : (Mmᴴ * U) *ᵥ (fun _ : S0 => (1 : ℂ)) = c := by
      funext s
      simp only [mulVec, dotProduct, mul_one, hc]
      exact Finset.sum_eq_single o (fun s' _ hs => absurd (ho s') hs) (fun h => absurd (Finset.mem_univ o) h)
    rw [Matrix.submatrix_mulVec_equiv, hx, kron_mulVec_vecTensor, one_mulVec, hc1]
    rfl
  -- the left-hand side
  rw [Matrix.submatrix_mulVec_equiv, Matrix.submatrix_mulVec_equiv]
  unfold sepDiagramCore
  rw [← mulVec_mulVec, ← mulVec_mulVec, hP1, Matrix.submatrix_mulVec_equiv]
  set v := (Mm.submatrix E.symm (pairNum σ E).symm)ᴴ *ᵥ fun n => U (E.symm n) o with hvdef
  have hv : ∀ n1 q1 : Fin N, v (n1, q1) = c (σ.symm (E.symm n1, E.symm q1)) := by
    intro n1 q1
    simp only [hvdef, hc, mulVec, dotProduct, Matrix.conjTranspose_apply, Matrix.submatrix_apply, Matrix.mul_apply,
      pairNum, Equiv.symm_trans_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map]
    exact Fintype.sum_equiv E.symm _ _ (fun n => rfl)
  have hg : ofEquiv (Equiv.prodAssoc (Fin N) (Fin N) (Fin N)) *ᵥ vecTensor v z =
      fun k => v (k.1, k.2.1) * z k.2.2 := by
    funext k
    rw [SymPlGH.Tensor.Symmetry.ofEquiv_mulVec_apply]
    rfl
  have hF : ∀ p' p : S2, F (pairNum σ E p') (pairNum σ E p) = superSwap par par (σ p') (σ p) := by
    intro p' p
    rw [hsw]
    simp [pairNum]
  rw [hg]
  congr 1
  refine congrArg _ ?_
  funext s2
  simp only [Function.comp_apply, Equiv.symm_symm]
  have hβ : ∀ p : S2, β (α.symm ((σ s2).1, p)) = (σ.symm ((σ s2).1, (σ p).1), (σ p).2) := by
    intro p
    have h := hassoc (α.symm ((σ s2).1, p))
    simp only [Equiv.apply_symm_apply, Prod.mk.injEq] at h
    have h3 : (β (α.symm ((σ s2).1, p))).2 = (σ p).2 := congrArg Prod.snd h.2
    have h2 : (σ (β (α.symm ((σ s2).1, p))).1).2 = (σ p).1 := congrArg Prod.fst h.2
    refine Prod.ext_iff.mpr ⟨?_, h3⟩
    apply σ.injective
    rw [Equiv.apply_symm_apply]
    exact Prod.ext_iff.mpr ⟨h.1, h2⟩
  -- the left-hand side at `s2`
  have hL : (((1 : Matrix S1 S1 ℂ) ⊗ₖ (Mm * (superSwap par par).submatrix σ σ)) *ᵥ
      ((fun t => c (β t).1 * z (E (β t).2)) ∘ α.symm)) (σ s2) =
      ∑ p, (∑ p', Mm (σ s2).2 p' * superSwap par par (σ p') (σ p)) *
        (c (σ.symm ((σ s2).1, (σ p).1)) * z (E (σ p).2)) := by
    simp only [mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type,
      Function.comp_apply, Matrix.mul_apply, Matrix.submatrix_apply, ite_mul, _root_.one_mul, MulZeroClass.zero_mul]
    rw [Finset.sum_eq_single (σ s2).1 (fun x _ hx => Finset.sum_eq_zero fun y _ => if_neg (Ne.symm hx))
      (fun h => absurd (Finset.mem_univ _) h)]
    simp only [ite_true, hβ]
  -- the right-hand side at `s2`
  have hR : (((1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ (Mm.submatrix E.symm (pairNum σ E).symm * F)) *ᵥ
      (fun k : Fin N × Fin N × Fin N => v (k.1, k.2.1) * z k.2.2)) (pairNum σ E s2) =
      ∑ q : Fin N × Fin N, (∑ q', Mm (σ s2).2 ((pairNum σ E).symm q') * F q' q) *
        (c (σ.symm ((σ s2).1, E.symm q.1)) * z q.2) := by
    simp only [mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type,
      Matrix.mul_apply, Matrix.submatrix_apply, ite_mul, _root_.one_mul, MulZeroClass.zero_mul, pairNum,
      Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map, hv, Equiv.symm_apply_apply]
    rw [Finset.sum_eq_single (E (σ s2).1) (fun x _ hx => Finset.sum_eq_zero fun y _ =>
      Finset.sum_eq_zero fun w _ => if_neg (Ne.symm hx)) (fun h => absurd (Finset.mem_univ _) h)]
    simp only [ite_true, E.symm_apply_apply]
  rw [hL, hR]
  -- reindex the right-hand side by `π = (E × E) ∘ σ`
  rw [← Fintype.sum_equiv (pairNum σ E) _ _ (fun p => rfl)]
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  · rw [← Fintype.sum_equiv (pairNum σ E) _ _ (fun p' => rfl)]
    refine Finset.sum_congr rfl fun p' _ => ?_
    rw [Equiv.symm_apply_apply, hF]
  · simp [pairNum]

end SymPlGH.Paper.Section15Steps
