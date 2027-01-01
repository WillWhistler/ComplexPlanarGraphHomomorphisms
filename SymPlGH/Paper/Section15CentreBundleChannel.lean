module

public import SymPlGH.Paper.Section15StepsLiftsSecondWayActions

/-!
# Lemma 15.69, the first count: the map of the slices of the bundle of the centre, read through `ψ`

The labels of the bundle of the centre act on the dual leg through `ψ : X^♮ ⊗_𝒩 H → H ⊗ X` followed by the free
reading of the lists, the object acting at the junction (the action of Lemma 15.68 with the second leg omitted). The
map `K ↦ Σ_t ς_t K ς_t^*` of these slices is computed without a basis of the bundle: the free reading drops out
against the balance (`free_sandwich`), the leg is cut at the place, a matrix `K` of the leg acts on the cut leg as the
contraction with a vector of the host (`B_z`), and the host action carried by `ψ` (Lemma 15.43(iv)) moves it past the
lift, so that the `(a, a')` block of `ψ (1 ⊗ B_z) ψ^*` is `B_{s_{a a'} z}` (`psi_block_hostAct`), `s` the blocks of
the passage of the host through the object.

* `free_sandwich`: `ψ F (1 ⊗ K) F^* ψ^* = ψ (1 ⊗ K') ψ^*` for the free reading `F` carrying `1 ⊗ K` to `1 ⊗ K'`;
* `psi_block_hostAct`: the blocks of `ψ (1 ⊗ B_z) ψ^*`;
* `slices_channel_through_psi`: **the map of the slices** is `Σ_{a, a'} Z_a B_{s_{a a'} z} Z_{a'}^*`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Matrix Kronecker

section Generic

variable {L Gh Xo Vt Eh : Type} [Fintype L] [DecidableEq L] [Fintype Gh] [DecidableEq Gh] [Fintype Xo]
  [DecidableEq Xo] [Fintype Vt] [DecidableEq Vt] [Fintype Eh] [DecidableEq Eh]

/-- The blocks of `ψ ψ^*` at two points of the object. -/
theorem psiRowOf_mul_adj (ψ : Matrix (Gh × Xo) (L × Gh) ℂ) (a a' : Xo) :
    psiRowOf ψ a * (psiRowOf ψ a')ᴴ = Matrix.of fun h h' => (ψ * ψᴴ) (h, a) (h', a') := by
  ext h h'
  simp only [psiRowOf, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]

/-- **The blocks of `ψ (1 ⊗ B_z) ψ^*`**: if `ψ_a (1 ⊗ B_z) = Σ_k B_{s_{ak} z} ψ_k`, `ψ ψ^* = Q ⊗ 1` and `B_z Q = B_z`,
then `ψ_a (1 ⊗ B_z) ψ_{a'}^* = B_{s_{a a'} z}`. -/
theorem psi_block_hostAct (ψ : Matrix (Gh × Xo) (L × Gh) ℂ) (Q : Matrix Gh Gh ℂ) (B : (Eh → ℂ) → Matrix Gh Gh ℂ)
    (s : Xo → Xo → Matrix Eh Eh ℂ)
    (hfwd : ∀ a z, psiRowOf ψ a * ((1 : Matrix L L ℂ) ⊗ₖ B z) = ∑ k, B (s a k *ᵥ z) * psiRowOf ψ k)
    (hrange : ψ * ψᴴ = Q ⊗ₖ (1 : Matrix Xo Xo ℂ)) (hBQ : ∀ z, B z * Q = B z) (a a' : Xo) (z : Eh → ℂ) :
    psiRowOf ψ a * ((1 : Matrix L L ℂ) ⊗ₖ B z) * (psiRowOf ψ a')ᴴ = B (s a a' *ᵥ z) := by
  have hb : ∀ k, psiRowOf ψ k * (psiRowOf ψ a')ᴴ = if k = a' then Q else 0 := by
    intro k
    rw [psiRowOf_mul_adj, hrange]
    ext h h'
    by_cases hk : k = a' <;> simp [Matrix.kroneckerMap_apply, hk]
  rw [hfwd, Matrix.sum_mul]
  simp only [Matrix.mul_assoc, hb]
  rw [Finset.sum_eq_single a' (fun k _ hk => by simp [hk]) (by simp)]
  simp [hBQ]

/-- The slices `ς_l = Act(·, (l, ·))` of an action `Act : V → L ⊗ V` of the labels `l`. -/
def actSlices (Act : Matrix Vt (L × Vt) ℂ) (l : L) : Matrix Vt Vt ℂ := Matrix.of fun v v' => Act v (l, v')

/-- **The map of the slices of an action** is `K ↦ Act (1 ⊗ K) Act^*`. -/
theorem actSlices_channel (Act : Matrix Vt (L × Vt) ℂ) (K : Matrix Vt Vt ℂ) :
    ∑ l, actSlices Act l * K * (actSlices Act l)ᴴ = Act * ((1 : Matrix L L ℂ) ⊗ₖ K) * Actᴴ := by
  have hAK : ∀ v l u', (Act * ((1 : Matrix L L ℂ) ⊗ₖ K)) v (l, u') = ∑ u, Act v (l, u) * K u u' := by
    intro v l u'
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single l
      (fun l' _ hl => Finset.sum_eq_zero fun u _ => by simp [Matrix.kroneckerMap_apply, hl]) (by simp)]
    simp [Matrix.kroneckerMap_apply]
  ext v v'
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [hAK, Matrix.mul_apply, actSlices, Matrix.of_apply, Matrix.conjTranspose_apply]

/-- **The free reading drops out**: if the free reading `F` carries `1 ⊗ K` to `1 ⊗ K'`, `F F^*` is a self-adjoint
balance `Bal` and `ψ Bal = ψ`, then `ψ F (1 ⊗ K) F^* ψ^* = ψ (1 ⊗ K') ψ^*`. -/
theorem free_sandwich (ψ : Matrix (Gh × Xo) (L × Gh) ℂ) (F : Matrix (L × Gh) (L × Vt) ℂ) (Bal : Matrix (L × Gh) (L × Gh) ℂ)
    (K : Matrix Vt Vt ℂ) (K' : Matrix Gh Gh ℂ)
    (hF : F * ((1 : Matrix L L ℂ) ⊗ₖ K) = ((1 : Matrix L L ℂ) ⊗ₖ K') * F) (hFF : F * Fᴴ = Bal)
    (hBal : Balᴴ = Bal) (hψ : ψ * Bal = ψ) :
    ψ * F * ((1 : Matrix L L ℂ) ⊗ₖ K) * Fᴴ * ψᴴ = ψ * ((1 : Matrix L L ℂ) ⊗ₖ K') * ψᴴ := by
  have hψ' : Bal * ψᴴ = ψᴴ := by
    have := congrArg Matrix.conjTranspose hψ
    rwa [Matrix.conjTranspose_mul, hBal] at this
  calc ψ * F * ((1 : Matrix L L ℂ) ⊗ₖ K) * Fᴴ * ψᴴ
      = ψ * ((1 : Matrix L L ℂ) ⊗ₖ K') * (F * Fᴴ) * ψᴴ := by
        rw [Matrix.mul_assoc ψ F, hF]; simp only [Matrix.mul_assoc]
    _ = ψ * ((1 : Matrix L L ℂ) ⊗ₖ K') * ψᴴ := by rw [hFF, Matrix.mul_assoc _ Bal, hψ']

/-- **`ψ (1 ⊗ K') ψ^*` read on the host**: with the cut `ψ (1 ⊗ Q) = ψ` and `Q K' Q = r B_z`, it is
`r ψ (1 ⊗ B_z) ψ^*`. -/
theorem psi_cut_sandwich (ψ : Matrix (Gh × Xo) (L × Gh) ℂ) (Q K' Bz : Matrix Gh Gh ℂ) (r : ℂ) (hQ : Qᴴ = Q)
    (hψQ : ψ * ((1 : Matrix L L ℂ) ⊗ₖ Q) = ψ) (hK : Q * K' * Q = r • Bz) :
    ψ * ((1 : Matrix L L ℂ) ⊗ₖ K') * ψᴴ = r • (ψ * ((1 : Matrix L L ℂ) ⊗ₖ Bz) * ψᴴ) := by
  have hψQ' : ((1 : Matrix L L ℂ) ⊗ₖ Q) * ψᴴ = ψᴴ := by
    have := congrArg Matrix.conjTranspose hψQ
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hQ] at this
  have hk : ((1 : Matrix L L ℂ) ⊗ₖ Q) * ((1 : Matrix L L ℂ) ⊗ₖ K') * ((1 : Matrix L L ℂ) ⊗ₖ Q) =
      (1 : Matrix L L ℂ) ⊗ₖ (Q * K' * Q) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]
  calc ψ * ((1 : Matrix L L ℂ) ⊗ₖ K') * ψᴴ
      = ψ * ((1 : Matrix L L ℂ) ⊗ₖ Q) * ((1 : Matrix L L ℂ) ⊗ₖ K') * (((1 : Matrix L L ℂ) ⊗ₖ Q) * ψᴴ) := by
        rw [hψQ, hψQ']
    _ = ψ * ((1 : Matrix L L ℂ) ⊗ₖ (Q * K' * Q)) * ψᴴ := by
        rw [← hk]; simp only [Matrix.mul_assoc]
    _ = r • (ψ * ((1 : Matrix L L ℂ) ⊗ₖ Bz) * ψᴴ) := by
        rw [hK, Matrix.kronecker_smul, Matrix.mul_smul, Matrix.smul_mul]

/-- **`ψ (1 ⊗ B_z) ψ^*` in blocks**: its `((h, a), (h', a'))` entry is that of `B_{s_{a a'} z}`. -/
theorem psi_hostAct_sandwich (ψ : Matrix (Gh × Xo) (L × Gh) ℂ) (Q : Matrix Gh Gh ℂ) (B : (Eh → ℂ) → Matrix Gh Gh ℂ)
    (s : Xo → Xo → Matrix Eh Eh ℂ)
    (hfwd : ∀ a z, psiRowOf ψ a * ((1 : Matrix L L ℂ) ⊗ₖ B z) = ∑ k, B (s a k *ᵥ z) * psiRowOf ψ k)
    (hrange : ψ * ψᴴ = Q ⊗ₖ (1 : Matrix Xo Xo ℂ)) (hBQ : ∀ z, B z * Q = B z) (z : Eh → ℂ) :
    ψ * ((1 : Matrix L L ℂ) ⊗ₖ B z) * ψᴴ = Matrix.of fun p p' => B (s p.2 p'.2 *ᵥ z) p.1 p'.1 := by
  ext ⟨h, a⟩ ⟨h', a'⟩
  have e := congrFun (congrFun (psi_block_hostAct ψ Q B s hfwd hrange hBQ a a' z) h) h'
  rw [Matrix.of_apply, ← e]
  simp only [psiRowOf, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]

end Generic

end SymPlGH.Paper.Section15Steps
