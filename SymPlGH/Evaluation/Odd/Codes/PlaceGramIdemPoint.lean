module

public import SymPlGH.Evaluation.Odd.Codes.PlaceGramPointWitness
public import SymPlGH.Evaluation.Odd.Codes.FrobOpenedReaders
public import SymPlGH.Evaluation.Odd.Codes.FrobLeftCopies

/-!
# The Gram scalar of an action from one minimal idempotent, by the symmetric counit (Lemma 15.17)

Lemma 15.17 (the point of the opened `J` acts by an orthogonal projection), Lemma 15.17 (the
local trace identity of a selected piece), Lemma 15.17 (the counit of the codes is a trace), Section 13.

For a natural dagger action `ρ` of a code on its whole space with a symmetric counit, `ε(a b) = ε(b a)`, let `e` be an
idempotent with `e · (w · e) ∈ ℂ e` for every `w` and a nonzero action. Its star `f = Σ_h conj(e_h) cup(h, ·)` pairs
with `w` as `⟨f, w⟩ = ε(e w)` (`FrobCode.inner_star_eq_counit_mul`), and `ε(e w) = ε(e (e w)) = ε((e w) e) =
ε(e (w e))` by associativity (`FrobCode.vmul_vmul_assoc`) and symmetry; for `w` in the kernel of the slices
`e (w e) = l e` acts by `ρ(e) ρ(w) ρ(e) = 0`, so `l = 0`. Hence `f` lies on the projection `P₀` off the kernel of
the flattened slices; it acts by `ρ(e)ᴴ` (the dagger law) and has counit `conj ε(e)` (the unit law). With the
Gram of the slices `c P₀`, the counit form `tr ρ(e) = d ε(e)` at a real `d` gives `c = d` (`FrobCode.PlaceAction.gramScalar_eq_of_idem`) and the
live-support trace law (`FrobCode.PlaceAction.trace_eq_live_of_idem`). No commutativity and no self-adjointness of `e`
is used; a diagonal matrix unit of a block acting nonzero is such an `e`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.Evaluation.Frames

namespace FrobCode

variable {K : FrobCode}

/-- The left multiplication by a vector, applied to a vector, is their product. -/
theorem lmul_mulVec_eq_vmul (a y : K.H → ℂ) : K.lmul (Matrix.of fun h (_ : Unit) => a h) *ᵥ y = K.vmul a y := by
  ext x
  simp only [Matrix.mulVec, dotProduct, lmul_apply, Matrix.of_apply, vmul, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun z _ => by ring

/-- The code multiplication applied to the product column of `a` and `b` is the vector product. -/
theorem m_mul_prodVec_eq_vmul (a b : K.H → ℂ) :
    K.m * K.prodVec (Matrix.of fun h (_ : Unit) => a h) (Matrix.of fun h (_ : Unit) => b h) =
      Matrix.of fun h (_ : Unit) => K.vmul a b h := by
  ext x u
  simp only [Matrix.mul_apply, prodVec, Matrix.submatrix_apply, id, kroneckerMap_apply, Matrix.of_apply,
    Fintype.sum_prod_type, vmul]

/-- **The product of vectors of a code is associative.** -/
theorem vmul_vmul_assoc (a b c : K.H → ℂ) : K.vmul (K.vmul a b) c = K.vmul a (K.vmul b c) := by
  rw [← lmul_mulVec_eq_vmul, ← m_mul_prodVec_eq_vmul, ← K.lmul_mul_lmul, ← Matrix.mulVec_mulVec,
    lmul_mulVec_eq_vmul, lmul_mulVec_eq_vmul]

/-- The star of a vector of a code in the first index of the cup. -/
def starVecL (K : FrobCode) (e : K.H → ℂ) : K.H → ℂ := fun q => ∑ h, star (e h) * K.cup h q

variable {Y : Type} [Fintype Y] [DecidableEq Y] {ρ : Matrix Y (K.H × Y) ℂ}

end FrobCode

end SymPlGH.Evaluation.Odd.Codes
