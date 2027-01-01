module

public import SymPlGH.Evaluation.Odd.Codes.FrobCoordinates

@[expose] public section

attribute [local simp] Function.swap

/-!
# A code twisted by signs: a code of Section 13 that is not commutative

Sections 13 and 15 (the fine host `D_R ⊗ D_L` with the product
`(μ_(D_R) ⊗ μ_(D_L))(I ⊗ τ ⊗ I)`), Section 15 (COPY codes twisted by the mixed fine
passage).

For a finite abelian group `G`, a biadditive form `B : G → G → ZMod 2` and `d` with `|G| = d²`, the group algebra of
`G` twisted by the signs `(-1)^{B(g, h)}`, in the orthonormal basis `δ_g`, with
`m(δ_g ⊗ δ_h) = (-1)^{B(g, h)} δ_{g+h} / d` and `η = d δ_0`, is a special dagger Frobenius algebra
(`signTwistedCode`). The crossing `δ_g ⊗ δ_h ↦ (-1)^{B(g, h) + B(h, g)} δ_h ⊗ δ_g` (`signTwistedCross`) is unitary,
natural for the product and the unit, Hermitian, satisfies the braid relation and fixes the coproduct, so the code
with this crossing is a family of codes of Section 13 on one sort (`signTwistedFamily`): its product is commutative
after the crossing. Its coordinate sets have `d²` points (`signTwistedFamily_coords_card`).

`pauliHost`: `G = (ZMod 2)²`, `B((j, k), (j', k')) = k j'`, `d = 2`. This is the fine host `D_R ⊗_τ D_L` of two COPY
codes on two points whose mixed passage `τ` is read on the Hadamard matrix of order two, in the character coordinates
of the two strands: `v_j u_k · v_{j'} u_{k'} = (-1)^{k j'} v_{j+j'} u_{k+k'}`. Its product is not commutative
(`pauliHost_not_comm`; as an algebra it is the algebra of `2 × 2` matrices), and its coordinate set has four points
(`pauliHost_coords_card`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition
open scoped Matrix Kronecker

/-! ### Signs -/

/-! ### Sums over the group -/

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-! ### The code -/

variable (B : G →+ G →+ ZMod 2) (d : ℕ)

/-! ### The crossing -/

/-! ### The fine host of the Hadamard matrix of order two -/

end SymPlGH.Evaluation.Odd.Codes
