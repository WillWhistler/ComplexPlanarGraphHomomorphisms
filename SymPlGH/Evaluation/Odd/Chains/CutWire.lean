module

public import SymPlGH.Evaluation.Odd.Chains.BimRange
public import SymPlGH.Evaluation.Odd.Chains.BimEnd
public import SymPlGH.Evaluation.Odd.Chains.BimPositions
public import SymPlGH.Evaluation.Odd.Chains.BimImageRange

/-!
# The cut wire `M = pW` and its endomorphism algebra (Lemma 15.16)

See Lemma 15.16 (`M := pW` is an invertible `A`-`N` bimodule; with
`a := q / h_R`, `d := a^(-1/2) ev_M : Mᵛ M → K`; the rank of `z_c` is constant in every block).

For a bimodule `W` over the reference and a central self-adjoint idempotent `z` of the reference:

* `cutObj W z`: the range of the left action of `z` on `W` (`rangeObj` of `unitLeft z`), with its
  isometric inclusion `cutι`;
* `unitLeft_cutObj`: `z` acts as the identity on the left of `M = zW` (the field `M_supp` of the
  one-shore data);
* `trace_cutObj_right`: the right trace of `M` is `Tr_W(l(z) r(k))`;
* `cutEnd W z c := BimCat.dualEnd M c`, `E_p = M Mᵛ`, with its snakes, the normalisation of `d` and
  the laws of a special dagger Frobenius algebra when `Tr_W(l(z) r(k)) = a τ(k)` for all `k` and
  `c̄ c = a` (Lemma 15.16: `z` has the rank fraction `a` in every block of the right action).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory Matrix MulOpposite
open SymPlGH.Decision.Spaces.Pair

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

namespace BimCat

variable (z : K) (hz : ∀ a, z * a = a * z)

/-- The unit endomorphism of a central idempotent is idempotent. -/
theorem centralUnit_idem (hidem : z * z = z) :
    centralUnit (F := F) z hz ≫ centralUnit z hz = centralUnit z hz := by
  apply mat_injective
  rw [mat_comp, mat_centralUnit, ← map_mul, hidem]

/-- The unit endomorphism of a self-adjoint central element is self-adjoint. -/
theorem adj_centralUnit (hstar : star z = z) : adj (centralUnit (F := F) z hz) = centralUnit z hz := by
  apply mat_injective
  rw [mat_adj, mat_centralUnit]
  have h := (F.regular).left_star z
  change F.leftMat (star z) = (F.leftMat z)ᴴ at h
  rw [← h, hstar]

variable (W : BimCat F) (hidem : z * z = z) (hstar : star z = z)

/-- The left action of `z` on `W`, a self-adjoint idempotent map of bimodules. -/
abbrev cutProj : W ⟶ W := unitLeft (centralUnit (F := F) z hz) W

include hidem in
/-- The cut projection of the wire is idempotent. -/
theorem cutProj_idem : cutProj z hz W ≫ cutProj z hz W = cutProj z hz W :=
  unitLeft_idem' (centralUnit_idem z hz hidem) W

include hstar in
/-- The cut projection of the wire is self-adjoint. -/
theorem cutProj_sa : adj (cutProj z hz W) = cutProj z hz W := by
  have h := unitLeft_adjoint (d := bimMonoidalDagger (F := F)) (centralUnit z hz) W
  change adj (cutProj z hz W) = unitLeft (adj (centralUnit (F := F) z hz)) W at h
  rw [h, adj_centralUnit z hz hstar]

/-- **The cut wire `M = zW`**: the range of the left action of `z`. -/
def cutObj : BimCat F :=
  rangeObj (cutProj z hz W) (cutProj_idem z hz W hidem) (cutProj_sa z hz W hstar)

/-- The isometric inclusion `M → W`. -/
def cutι : cutObj z hz W hidem hstar ⟶ W :=
  rangeι (cutProj z hz W) (cutProj_idem z hz W hidem) (cutProj_sa z hz W hstar)

/-- The inclusion of the cut wire is an isometry. -/
theorem cutι_iso : cutι z hz W hidem hstar ≫ adj (cutι z hz W hidem hstar) = 𝟙 _ :=
  rangeι_iso _ _ _

/-- The range projection of the inclusion of the cut wire is the cut projection. -/
theorem cutι_range : adj (cutι z hz W hidem hstar) ≫ cutι z hz W hidem hstar = cutProj z hz W :=
  rangeι_range _ _ _

/-- **`z` acts as the identity on the left of `M = zW`.** -/
theorem unitLeft_cutObj :
    unitLeft (centralUnit (F := F) z hz) (cutObj z hz W hidem hstar) = 𝟙 _ := by
  apply mat_injective
  rw [mat_unitLeft, mat_id]
  have spec := range_spec (cutProj z hz W) (cutProj_idem z hz W hidem) (cutProj_sa z hz W hstar)
  have vq := range_vH_q (cutProj z hz W) (cutProj_idem z hz W hidem) (cutProj_sa z hz W hstar)
  change (isoMat (mat (cutProj z hz W)))ᴴ * W.bim.left z * isoMat (mat (cutProj z hz W)) = 1
  rw [← mat_unitLeft z hz W, vq, spec.1]

/-- **The right trace of the cut wire** is `Tr_W(l(z) r(k))`. -/
theorem trace_cutObj_right (k : K) :
    ((cutObj z hz W hidem hstar).bim.right (op k)).trace = (W.bim.left z * W.bim.right (op k)).trace := by
  have spec := range_spec (cutProj z hz W) (cutProj_idem z hz W hidem) (cutProj_sa z hz W hstar)
  change ((isoMat (mat (cutProj z hz W)))ᴴ * W.bim.right (op k) * isoMat (mat (cutProj z hz W))).trace = _
  rw [Matrix.trace_mul_cycle, spec.2, mat_unitLeft]

/-- **The cut endomorphism algebra `E_p = M Mᵛ`** with `d = c⁻¹ ev_M` and unit `c coev_M`. -/
abbrev cutEnd (c : ℂ) : EndAlgebra (bimMonoidalDagger (F := F)) :=
  (cutObj z hz W hidem hstar).dualEnd c

variable {z hz W hidem hstar}

/-- The duality data of the cut wire scaled by a nonzero `c` satisfies the snake identity. -/
theorem cutEnd_snake {c : ℂ} (hc : c ≠ 0) : (cutEnd z hz W hidem hstar c).Snake :=
  dualEnd_snake hc

/-- The duality data of the cut wire scaled by a nonzero `c` satisfies the dual snake identity. -/
theorem cutEnd_snakeDual {c : ℂ} (hc : c ≠ 0) : (cutEnd z hz W hidem hstar c).SnakeDual :=
  dualEnd_snakeDual hc

/-- The scaled evaluation of the cut wire is normalized when its trace is `a` times the reference
    trace and `|c|² = a`. -/
theorem cutEnd_evNorm {a c : ℂ} (htr : ∀ k : K, (W.bim.left z * W.bim.right (op k)).trace = a * F.τ k)
    (hca : star c * c = a) (hc : c ≠ 0) : (cutEnd z hz W hidem hstar c).EvNorm :=
  dualEnd_evNorm (fun k => by rw [trace_cutObj_right]; exact htr k) hca hc

/-- **The laws of `E_p`** (Lemma 15.16), from the rank fraction of `z` on `W`. -/
theorem cutEnd_laws {a c : ℂ} (htr : ∀ k : K, (W.bim.left z * W.bim.right (op k)).trace = a * F.τ k)
    (hca : star c * c = a) (hc : c ≠ 0) : (cutEnd z hz W hidem hstar c).Laws :=
  dualEnd_laws (fun k => by rw [trace_cutObj_right]; exact htr k) hca hc

end BimCat

end SymPlGH.Evaluation.Odd.Chains
