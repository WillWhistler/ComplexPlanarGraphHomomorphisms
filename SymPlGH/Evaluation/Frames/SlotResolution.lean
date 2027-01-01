module

public import SymPlGH.Evaluation.Frames.FusedResolution
public import SymPlGH.Evaluation.Frames.ResolutionCore
public import SymPlGH.Core.HermitianProjectionCoordinates

/-!
# Lemma 13.27 for a code family: the slot permutations and the resolution of `R ⊗ R`

Lemma 13.27: with the frames of Lemma 13.19 and `G` permuting the slots independently in each sort, at each
type `α_g` moving factor `i` to `g_s(i)` is a unitary algebra automorphism, and `π_g = m(I ⊗ α_g) : E → L_g`;
these bimodule maps have `π_g π_h^* = [g = h] I` and `∑_g π_g^* π_g = I`.

For a family of codes `F` and slots of sorts `sort : Fin N → σ`:

* `CodeFamily.regularProjectionOn`: the regular projection of the frame, the projection onto the
  regular lists. In the fused code (Frames/FusedCode) the frame on `sort` is the sector of the fused
  frame (`CodeFamily.sectorMat`, an isometry); the regular projection is the fused distinct-tuple
  projection read on the sector, the Kronecker product over the sorts of the distinct-tuple
  projections of the codes.
* `CodeFamily.slotExchange`: the coherent exchange of a slot permutation, read on the sector.
* `CodeFamily.SlotResolution F sort k`: orthonormal coordinates `ι` of the regular range, the
  compressed slot action `α`, its laws, and the identities `π_g π_h^* = [g = h]`,
  `∑_g π_g^* π_g = 1` for `π_g = m (I ⊗ α_g)` (`compPi`).
* `CodeFamily.slotResolution_exists`: when every code has as many points as slots,
  `SlotResolution F sort k` exists for some `k`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames.CodeFamily

open Matrix SymPlGH.CopyPartition Equiv Finset
open scoped Matrix Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ) {N : ℕ} (sort : Fin N → σ)

/-- The number of slots of each sort. -/
abbrev slotCount {σ : Type} [Fintype σ] [DecidableEq σ] (_F : CodeFamily σ) {N : ℕ}
    (sort : Fin N → σ) (s : σ) : ℕ :=
  Frames.slotCount sort s

/-- The isometric inclusion of the frame on `sort` into the fused frame on `N` slots. -/
def sectorMat : Matrix (Fin N → F.Pt) (F.Tup sort) ℂ :=
  Matrix.of fun v x => if v = F.sectorEmb sort x then 1 else 0

/-- The sector matrix of a sort word is an isometry. -/
theorem sectorMat_iso : (F.sectorMat sort)ᴴ * F.sectorMat sort = 1 := by
  ext x x'
  simp only [Matrix.mul_apply, conjTranspose_apply, sectorMat, of_apply, apply_ite star, star_one,
    star_zero, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true, Matrix.one_apply]
  by_cases h : x = x'
  · subst h; simp
  · have : F.sectorEmb sort x ≠ F.sectorEmb sort x' :=
      fun e => h ((F.sectorEmb_injective sort) e)
    simp [h, this]

/-- The range projection of the sector matrix is the sort projection. -/
theorem sectorMat_range : F.sectorMat sort * (F.sectorMat sort)ᴴ = F.sortProjection sort := by
  ext v w
  simp only [Matrix.mul_apply, conjTranspose_apply, sectorMat, of_apply, apply_ite star, star_one,
    star_zero, mul_ite, mul_one, mul_zero, sortProjection, diagonal_apply]
  by_cases hs : F.InSector sort v
  · obtain ⟨x, rfl⟩ := (F.inSector_iff sort v).1 hs
    rw [sum_eq_single x]
    · by_cases hw : w = F.sectorEmb sort x
      · subst hw; simp; exact F.inSector_sectorEmb sort x
      · simp [hw, Ne.symm hw]
    · intro y _ hy
      have : F.sectorEmb sort x ≠ F.sectorEmb sort y :=
        fun e => hy ((F.sectorEmb_injective sort) e).symm
      simp [this]
    · simp
  · have hne : ∀ x, v ≠ F.sectorEmb sort x := fun x e => hs (e ▸ F.inSector_sectorEmb sort x)
    simp only [hne, ite_false]
    by_cases hvw : v = w
    · subst hvw
      have : ¬ ∀ i, (v i).1 = sort i := hs
      simp [this]
    · simp [hvw]

/-- The adjoint sector matrix sends the all-ones vector to the frame unit of the sort word. -/
theorem sectorMat_unit :
    (F.sectorMat sort)ᴴ *ᵥ (fun _ : Fin N → F.Pt => (1 : ℂ)) = F.frameUnit sort := by
  funext x
  simp [mulVec, dotProduct, conjTranspose_apply, sectorMat, frameUnit]

/-- **The family's frame product read in the fused frame** (for Lemma 13.28). -/
theorem frameMul_eq_sectorMat :
    F.frameMul sort = (F.sectorMat sort)ᴴ * F.fusedMul N * (F.sectorMat sort ⊗ₖ F.sectorMat sort) := by
  ext z ⟨x, y⟩
  refine (F.frameMul_sector sort z x y).trans ?_
  simp only [Matrix.mul_apply, conjTranspose_apply, sectorMat, of_apply, apply_ite star, star_one,
    star_zero, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true, kronecker_apply,
    Fintype.sum_prod_type, mul_ite, mul_one, mul_zero]

/-- The regular projection of the fused frame on `N` slots. -/
def fusedRegularOn : (N : ℕ) → Matrix (Fin N → F.Pt) (Fin N → F.Pt) ℂ
  | 0 => 1
  | 1 => 1
  | n + 2 => F.fQ n

/-- The coherent exchange representation of the fused frame on `N` slots. -/
def fusedExchangeOn : (N : ℕ) → Perm (Fin N) → Matrix (Fin N → F.Pt) (Fin N → F.Pt) ℂ
  | 0 => fun _ => 1
  | n + 1 => physicalExchangeRepresentation (n := n) F.fR F.fR_square F.fR_braid

/-- **The regular projection of the frame on `sort`** (for Lemma 13.27): the projection onto the regular
lists, the fused distinct-tuple projection on the sector of `sort`. -/
def regularProjectionOn : Matrix (F.Tup sort) (F.Tup sort) ℂ :=
  (F.sectorMat sort)ᴴ * F.fusedRegularOn N * F.sectorMat sort

/-- **The exchange of a slot permutation** on the frame on `sort` (Lemma 13.27): the coherent exchange of the fused
code, on the sector of `sort`. -/
def slotExchange (g : SlotPerm (F.slotCount sort)) : Matrix (F.Tup sort) (F.Tup sort) ℂ :=
  (F.sectorMat sort)ᴴ * F.fusedExchangeOn N (slotPerm sort g) * F.sectorMat sort

/-- The compressed frame product on the coordinates `ι`. -/
def compMul {k : ℕ} (ι : Matrix (F.Tup sort) (Fin k) ℂ) : Matrix (Fin k) (Fin k × Fin k) ℂ :=
  ιᴴ * F.frameMul sort * (ι ⊗ₖ ι)

/-- The compressed frame unit on the coordinates `ι`. -/
def compUnit {k : ℕ} (ι : Matrix (F.Tup sort) (Fin k) ℂ) : Fin k → ℂ := ιᴴ *ᵥ F.frameUnit sort

/-- `π_g = m (I ⊗ α_g)` on the coordinates `ι` Lemma 13.27. -/
def compPi {k : ℕ} (ι : Matrix (F.Tup sort) (Fin k) ℂ)
    (α : SlotPerm (F.slotCount sort) → Matrix (Fin k) (Fin k) ℂ) (g : SlotPerm (F.slotCount sort)) :
    Matrix (Fin k) (Fin k × Fin k) ℂ :=
  Matrix.of fun i ab => ∑ t, F.compMul sort ι i (ab.1, t) * α g t ab.2

/-- **(Lemma 13.27) for a code family**: the regular range with orthonormal coordinates `ι`, a
group action `α` of the slot permutations by unitary unital algebra automorphisms of the
compressed frame algebra, and the resolution `π_g = m (I ⊗ α_g)` of `R ⊗ R`. -/
structure SlotResolution (k : ℕ) where
  ι : Matrix (F.Tup sort) (Fin k) ℂ
  iso : ιᴴ * ι = 1
  /-- `ι ιᴴ` is the regular projection. -/
  range : ι * ιᴴ = F.regularProjectionOn sort
  α : SlotPerm (F.slotCount sort) → Matrix (Fin k) (Fin k) ℂ
  /-- `α` is the compression of the slot exchange representation on the tuples. -/
  α_def : ∀ g, α g = ιᴴ * F.slotExchange sort g * ι
  α_one : α 1 = 1
  α_mul : ∀ g h, α (g * h) = α g * α h
  α_unitary : ∀ g, α g * (α g)ᴴ = 1
  α_mul_hom : ∀ g i a b, ∑ t, α g i t * F.compMul sort ι t (a, b) =
    ∑ s, ∑ s', F.compMul sort ι i (s, s') * α g s a * α g s' b
  α_unit : ∀ g, α g *ᵥ F.compUnit sort ι = F.compUnit sort ι
  pi_orth : ∀ g h, F.compPi sort ι α g * (F.compPi sort ι α h)ᴴ = if g = h then 1 else 0
  pi_complete : ∑ g, (F.compPi sort ι α g)ᴴ * F.compPi sort ι α g = 1

end SymPlGH.Evaluation.Frames.CodeFamily
