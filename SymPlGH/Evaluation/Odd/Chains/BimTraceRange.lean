module

public import SymPlGH.Evaluation.Odd.Chains.BimImageRange

@[expose] public section

attribute [local simp] Function.swap

/-!
# A projection lies under the range of an isometry when the traces agree (Lemma 15.16)

See Lemma 15.16: the corner `p F(V ⊗ Vᵛ) p` lies in the image of the chart `F(G)` by a dimension count.

* `comp_adj_comp_of_trace`: for an isometry `G : Z → E` and a self-adjoint idempotent `Q` of `E`,
  `Q G* G = Q` as soon as `Tr(G Q G*) = Tr(Q)` (`Tr(Q) - Tr(G Q G*) = ‖(1 - G* G) Q‖²`);
* `cornerUnit_comp_adj_comp_of_trace`: for `Q = l(p) r(p)` the corner of a position, `G Q_E G* = Q_Z`
  by naturality, so the condition is `Tr_E(l(p) r(p)) = Tr_Z(l(p) r(p))`: the corners of `E` and of
  `Z` at `p` have the same dimension.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory Matrix
open scoped ComplexOrder

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

namespace BimCat

/-- **A self-adjoint idempotent lies under the range of an isometry when the traces agree.** -/
theorem comp_adj_comp_of_trace {E Z : BimCat F} (G : Z ⟶ E) (hG : G ≫ adj G = 𝟙 Z) (Q : E ⟶ E)
    (hQa : adj Q = Q) (hQi : Q ≫ Q = Q) (htr : (mat (G ≫ Q ≫ adj G)).trace = (mat Q).trace) :
    Q ≫ adj G ≫ G = Q := by
  have hg : (mat G)ᴴ * mat G = 1 := by
    have h := congrArg mat hG
    simpa only [mat_comp, mat_adj, mat_id] using h
  have hq : (mat Q)ᴴ = mat Q := by
    have h := congrArg mat hQa
    simpa only [mat_adj] using h
  have hqq : mat Q * mat Q = mat Q := by
    have h := congrArg mat hQi
    simpa only [mat_comp] using h
  apply mat_injective
  simp only [mat_comp, mat_adj] at htr ⊢
  set g := mat G
  set q := mat Q
  set π := g * gᴴ with hπdef
  have hπ : π * π = π := by
    rw [hπdef, Matrix.mul_assoc, ← Matrix.mul_assoc gᴴ, hg, Matrix.one_mul]
  have hπa : πᴴ = π := by
    rw [hπdef, conjTranspose_mul, conjTranspose_conjTranspose]
  let D := q - π * q
  have hDa : Dᴴ = q - q * π := by
    simp only [D, conjTranspose_sub, conjTranspose_mul, hq, hπa]
  have hD : Dᴴ * D = q - q * π * q := by
    rw [hDa]
    simp only [D, Matrix.sub_mul, Matrix.mul_sub, hqq]
    have e1 : q * π * (π * q) = q * π * q := by
      rw [← Matrix.mul_assoc (q * π) π q, Matrix.mul_assoc q π π, hπ]
    have e2 : q * (π * q) = q * π * q := (Matrix.mul_assoc q π q).symm
    rw [e1, e2]
    abel
  have htD : (Dᴴ * D).trace = 0 := by
    rw [hD, Matrix.trace_sub, Matrix.mul_assoc, Matrix.trace_mul_comm q, Matrix.mul_assoc, hqq,
      ← htr, hπdef, Matrix.mul_assoc gᴴ, Matrix.trace_mul_comm gᴴ (q * g), Matrix.trace_mul_comm (g * gᴴ) q,
      Matrix.mul_assoc, sub_self]
  have h0 := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp htD
  have h1 : q - π * q = 0 := h0
  rw [sub_eq_zero] at h1
  exact h1.symm

/-- **The corner of a position lies in the range of an isometry when the corners have the same
trace** (Lemma 15.16): for `Q_X = l(p) r(p)` on `X`, `G Q_E G* = Q_Z` by naturality. -/
theorem cornerUnit_comp_adj_comp_of_trace {E Z : BimCat F} (G : Z ⟶ E) (hG : G ≫ adj G = 𝟙 Z)
    (p : 𝟙_ (BimCat F) ⟶ 𝟙_ (BimCat F))
    (hQa : adj (unitLeft p E ≫ unitRight p E) = unitLeft p E ≫ unitRight p E)
    (hQi : (unitLeft p E ≫ unitRight p E) ≫ (unitLeft p E ≫ unitRight p E) =
      unitLeft p E ≫ unitRight p E)
    (htr : (mat (unitLeft p Z ≫ unitRight p Z)).trace = (mat (unitLeft p E ≫ unitRight p E)).trace) :
    unitLeft p E ≫ unitRight p E ≫ adj G ≫ G = unitLeft p E ≫ unitRight p E := by
  have hnat : G ≫ (unitLeft p E ≫ unitRight p E) ≫ adj G = unitLeft p Z ≫ unitRight p Z := by
    have h1 := unitLeft_natural p G
    have h2 := unitRight_natural p G
    calc G ≫ (unitLeft p E ≫ unitRight p E) ≫ adj G =
        ((G ≫ unitLeft p E) ≫ unitRight p E) ≫ adj G := by simp only [Category.assoc]
      _ = unitLeft p Z ≫ unitRight p Z ≫ G ≫ adj G := by
        rw [← h1]; simp only [Category.assoc]; rw [← reassoc_of% h2]
      _ = unitLeft p Z ≫ unitRight p Z := by rw [hG, Category.comp_id]
  have h := comp_adj_comp_of_trace G hG _ hQa hQi (by rw [hnat, htr])
  simpa only [Category.assoc] using h

end BimCat

end SymPlGH.Evaluation.Odd.Chains
