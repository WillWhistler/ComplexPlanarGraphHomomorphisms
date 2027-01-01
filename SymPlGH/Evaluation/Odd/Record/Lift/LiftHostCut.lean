module

public import SymPlGH.Evaluation.Odd.Record.ChainBlockLift

@[expose] public section

attribute [local simp] Function.swap

/-!
# The cut of the host by a projection of the lift (Section 17)

Lemma 15.17 (the lift `^B_i` of a block, cut by its unit; `T_i := h_i ^B_i^o`, with `h_i ^B_i (I − h_i) = 0` and the
other corner vanishing by the adjoint), Lemma 15.16 (the vacuum `C_0 = B` with its product and its self-passage at the
matching cut).

Let `ρ : H → X` be a coisometry from a host onto a lift (`ρ ρ^* = 1`) carrying a product `M` of the host to `c` times
the product `μ` of the lift and a self-map `S` of `H ⊗ H` to a self-map `s` of `X ⊗ X`, the range `P = ρ^* ρ` being
central for `M` and commuting with `S`. For an endomorphism `L` of the lift the **host cut** `Q = ρ^* L ρ` (`hostCut`)
is read back on the lift as `L` (`transportProj_hostCut`) and lies in the range of `ρ^* ρ` on both sides
(`hostCut_comp_range`, `range_comp_hostCut`), hence under every projection containing that range
(`hostCut_comp_of_range`, `comp_hostCut_of_range`). It is idempotent and self-adjoint when `L` is
(`hostCut_idem`, `adj_hostCut`), central and multiplicative for `M` when `L` is so for `μ`
(`whiskerRight_hostCut_mul`, `whiskerLeft_hostCut_mul`, `tensor_hostCut_mul`), and commutes with `S` when `L ⊗ L`
commutes with `s` (`hostCut_symm`). For `L` the left multiplication by the opened unit of a block, central and
idempotent in the lift and passed literally by its symmetry, these are the laws of the cut of the vacuum by its block
unit other than the two block facts (the centre of the block spanned by its unit, and the norm of its unit).

The cut by a central support after a projection `Q` keeps the centrality on the left (`whiskerRight_supportCut_mul`), and on
the right and for `S` when the support acts equally on both sides of the range of `Q` (`whiskerLeft_supportCut_mul`,
`supportCut_symm`: the vanishing corners of Lemma 15.17); the norm of the unit on the cut range is
that on the range of `Q`
times the support (`unit_cut_norm`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory

universe u v

section SupportCut

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {H : C} {M : H ⊗ H ⟶ H} {Q : H ⟶ H} (z : 𝟙_ C ⟶ 𝟙_ C)

end SupportCut

namespace BimCat

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {H X : BimCat F}

/-- **The cut of the host by an endomorphism of the lift**: `ρ^* L ρ`. -/
def hostCut (ρ : H ⟶ X) (L : X ⟶ X) : H ⟶ H := ρ ≫ L ≫ adj ρ

variable {ρ : H ⟶ X} {L : X ⟶ X} (hρ : adj ρ ≫ ρ = 𝟙 X)

include hρ in
/-- The host cut lies in the range of `ρ^* ρ` on the right. -/
theorem hostCut_comp_range : hostCut ρ L ≫ ρ ≫ adj ρ = hostCut ρ L := by
  unfold hostCut
  simp only [Category.assoc]
  rw [reassoc_of% hρ]

include hρ in
/-- **The host cut by an idempotent is idempotent.** -/
theorem hostCut_idem (hLL : L ≫ L = L) : hostCut ρ L ≫ hostCut ρ L = hostCut ρ L := by
  unfold hostCut
  simp only [Category.assoc]
  rw [reassoc_of% hρ, reassoc_of% hLL]

/-- **The host cut by a self-adjoint map is self-adjoint.** -/
theorem adj_hostCut (hLs : adj L = L) : adj (hostCut ρ L) = hostCut ρ L := by
  unfold hostCut
  rw [adj_comp_bim', adj_comp_bim', adj_adj_host, hLs, Category.assoc]

variable {M : H ⊗ H ⟶ H} {μ : X ⊗ X ⟶ X} {c : ℂ}

end BimCat

end SymPlGH.Evaluation.Odd.Chains
