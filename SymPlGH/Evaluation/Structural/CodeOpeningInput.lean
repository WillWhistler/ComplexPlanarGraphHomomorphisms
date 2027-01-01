module

public import SymPlGH.Evaluation.Symmetric.Passage

/-!
# The code as an input of the first opening

See Section 17. The code
`K = vec D` is the range of the actual projection `P_K` on the pair `C = V V`. On an alphabet
whose generated maps contain `P_K` and carry a passage (the cable of the four-cycle), `K` is a
commutative special dagger Frobenius algebra with product `√d P_K m_C (P_K ⊗ P_K)` and unit
`vec I / √d`; its self-passage is the restricted cable; it is involutive, fixes the coproduct,
and the vacuum `e_0` passes by both point flips (Lemma 17.6). These are the laws of a
pointed code assumed by the coordinate rule of Section 13, stated on matrices of the pair.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Structural

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix
open scoped Matrix Kronecker

/-- The strand. -/
abbrev strand : Word Unit := .letter ()
/-- The pair `C = V V` carrying the code. -/
abbrev pair : Word Unit := .tensor strand strand

/-- **The pointed code of the first opening** (Lemma 17.6). -/
structure CodeOpeningInput {F : Alphabet Unit} (T : Passage F) where
  /-- The projection `P_K` onto the code. -/
  code : Mat F.dim pair pair
  code_mem : code ∈ F.homSpan pair pair
  code_idem : code * code = code
  code_adjoint : codeᴴ = code
  /-- The product `μ_K`. -/
  mul : Mat F.dim (.tensor pair pair) pair
  mul_mem : mul ∈ F.homSpan (.tensor pair pair) pair
  mul_support : code * mul * (code ⊗ₖ code) = mul
  /-- The unit `η_K = vec I / √d`. -/
  unit : Mat F.dim .empty pair
  unit_mem : unit ∈ F.homSpan .empty pair
  unit_support : code * unit = unit
  mul_assoc : mul * (mul ⊗ₖ code) =
    mul * (code ⊗ₖ mul) * ofEquiv (Equiv.prodAssoc (Index F.dim pair) (Index F.dim pair) (Index F.dim pair))
  unit_mul : mul * (unit ⊗ₖ code) * ofEquiv (Equiv.uniqueProd (Index F.dim pair) Unit).symm = code
  mul_unit : mul * (code ⊗ₖ unit) * ofEquiv (Equiv.prodUnique (Index F.dim pair) Unit).symm = code
  /-- The product is commutative for the literal flip of the two pair factors (`D` is a
  commutative algebra). -/
  mul_comm : mul * ofEquiv (Equiv.prodComm (Index F.dim pair) (Index F.dim pair)) = mul
  special : mul * mulᴴ = code
  frobenius : (mul ⊗ₖ code) *
      ofEquiv (Equiv.prodAssoc (Index F.dim pair) (Index F.dim pair) (Index F.dim pair)).symm *
      (code ⊗ₖ mulᴴ) = mulᴴ * mul
  /-- The self-passage restricted to `K ⊗ K` is involutive (Lemma 17.6 cabled). -/
  self_involutive : T.c pair pair * T.c pair pair * (code ⊗ₖ code) = code ⊗ₖ code
  /-- Commutativity: `μ_K c_(K,K) = μ_K` (Lemma 17.6). -/
  self_mul : mul * T.c pair pair * (code ⊗ₖ code) = mul
  /-- The self-passage fixes the coproduct (the diagonal lemma of Lemma 17.6). -/
  self_comul : T.c pair pair * mulᴴ = mulᴴ
  /-- The vacuum `e_0 = vec P_0 / √d`. -/
  point : Mat F.dim .empty pair
  point_mem : point ∈ F.homSpan .empty pair
  point_support : code * point = point
  /-- The vacuum is a copied state, `Δ e_0 = e_0 ⊗ e_0`. -/
  point_copy : mulᴴ * point = (point ⊗ₖ point) * ofEquiv (Equiv.prodUnique Unit Unit).symm
  /-- The counit of the vacuum is one, `ε e_0 = 1`. -/
  point_counit : unitᴴ * point = 1
  /-- The vacuum passes `K` by both point flips Lemma 17.6. -/
  point_flip_left : T.c pair pair * (point ⊗ₖ code) = (code ⊗ₖ point) * ofEquiv
    (Equiv.prodComm Unit (Index F.dim pair))
  point_flip_right : T.c pair pair * (code ⊗ₖ point) = (point ⊗ₖ code) * ofEquiv
    (Equiv.prodComm (Index F.dim pair) Unit)
  /-- The reader `ρ(vec X ⊗ v) = X v` Lemma 17.6, the adjacent cap of the operator pair with
  the strand, restricted to `K`. -/
  reader : Mat F.dim (.tensor pair strand) strand
  reader_mem : reader ∈ F.homSpan (.tensor pair strand) strand
  reader_support : reader * (code ⊗ₖ 1) = reader
  /-- Transparency: the double passage of the strand around `K` is the identity Lemma 17.6. -/
  transparent : T.c pair strand * T.c strand pair * (1 ⊗ₖ code) = 1 ⊗ₖ code

end SymPlGH.Evaluation.Structural
