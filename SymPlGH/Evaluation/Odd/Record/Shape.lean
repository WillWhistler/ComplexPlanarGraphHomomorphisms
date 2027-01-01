module

public import SymPlGH.Evaluation.Odd.Record.Entry

/-!
# The record of a shaped expression at the root

Lemma 13.27 (at the root `ε = π_1` and `σ = π_1^*`),
Lemma 15.18 (the states before the caps; `F(z) = ζ_α(t_final(z))`) and
Lemma 15.24 (with `u` the tree state inside the perimeter and `v` the
full noncrossing cup state, the caps give `F(z) = ζ_α(v^* u)`).

For a closed expression `e = t ; c` with a tree state `t` and a cap system `c` (Lemma 15.18,
`RecordShape`), the labels of `e` are a slot permutation `k` on the root edge and the labels of
`t` and `c`. The root reads the term at `σ(h) = m^*(h) = π_1^*(h)`; since `π_k π_1^* = [k = 1]`,
the record vanishes unless `k = 1`, and then it is the reading at the root of the composite of
the two terms (`recordOf_comp`).

* `pi_one`: `π_1 = m`.
* `resolution_mulVec_comul`: `Π_k m^*(h) = [k = 1] m^*(h)`.
* `rootValue`: the element `x ↦ ∑_{a,b} M(x; a, b) m^*(h)(a, b)` of `R` read from a closed map.
* `recordOf_comp`: the record of `t ; c` at `(k, ℓ_t, ℓ_c)` is `0` for `k ≠ 1` and
  `∑_i ζ_α(i) rootValue(c_{ℓ_c} ∘ t_{ℓ_t})(i)` for `k = 1`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L)

/-- **`π_1 = m`** (Lemma 13.27: the identity permutation acts trivially). -/
theorem pi_one (laws : R.Laws) : R.pi 1 = R.mul := by
  ext i ab
  simp [RecordDatum.pi, laws.slotAction_one, Matrix.one_apply]

/-- `m^* = π_1^*`. -/
theorem comul_eq_adj_pi_one (laws : R.Laws) : R.comul = R.adj (R.pi 1) := by
  rw [R.pi_one laws]
  rfl

/-- **`π_k m^* = [k = 1]`** (Lemma 13.27, `π_g π_h^* = [g = h] I` with `σ = π_1^*`). -/
theorem pi_mul_comul (laws : R.Laws) (k : R.Perms) :
    R.pi k * R.comul = if k = 1 then 1 else 0 := by
  rw [R.comul_eq_adj_pi_one laws]
  exact laws.pi_orth k 1

/-- **`Π_k m^* = [k = 1] m^*`** on the root edge. -/
theorem resolution_mul_comul (laws : R.Laws) (k : R.Perms) :
    R.resolution k * R.comul = if k = 1 then R.comul else 0 := by
  unfold resolution
  rw [Matrix.mul_assoc, R.pi_mul_comul laws k]
  split_ifs with hk
  · subst hk
    rw [Matrix.mul_one, R.comul_eq_adj_pi_one laws]
  · rw [Matrix.mul_zero]

/-- The element of `R` read from a closed map at the root section `σ(h) = m^*(h)`. -/
def rootValue (M : Matrix (R.Reg × WordIdx R.letterDim []) ((R.Reg × R.Reg) × WordIdx R.letterDim [])
    L.K) : R.Reg → L.K :=
  fun i => ∑ q : R.Reg × R.Reg, M (i, ()) (q, ()) * (R.comul *ᵥ R.root) q

/-- The root reading through `rootValue`. -/
theorem readRoot_eq
    (M : Matrix (R.Reg × WordIdx R.letterDim []) ((R.Reg × R.Reg) × WordIdx R.letterDim []) L.K) :
    Expr.readRoot R.comul R.root R.reading M = ∑ i, R.reading i * R.rootValue M i := by
  simp only [Expr.readRoot, LinearMap.coe_mk, AddHom.coe_mk, rootValue, Matrix.mulVec,
    dotProduct, Fintype.sum_prod_type]

/-- The root reading of a resolved closed map. -/
theorem rootValue_resolve (laws : R.Laws) (k : R.Perms)
    (M : Matrix (R.Reg × WordIdx R.letterDim []) ((R.Reg × R.Reg) × WordIdx R.letterDim []) L.K) :
    R.rootValue (Expr.resolve (R.resolution k) M) = if k = 1 then R.rootValue M else 0 := by
  have entry : ∀ i q, Expr.resolve (R.resolution k) M (i, ()) (q, ()) =
      ∑ q', M (i, ()) (q', ()) * R.resolution k q' q := by
    intro i q
    simp only [Expr.resolve, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_unique,
      Matrix.kroneckerMap_apply, Matrix.one_apply_eq, mul_one]
  have vec : R.resolution k *ᵥ (R.comul *ᵥ R.root) =
      if k = 1 then R.comul *ᵥ R.root else 0 := by
    rw [Matrix.mulVec_mulVec, R.resolution_mul_comul laws k]
    split_ifs <;> simp
  funext i
  have h1 : R.rootValue (Expr.resolve (R.resolution k) M) i =
      ∑ q', M (i, ()) (q', ()) * (R.resolution k *ᵥ (R.comul *ᵥ R.root)) q' := by
    simp only [rootValue, entry, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum,
      mul_assoc]
    refine (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans ?_
    exact Finset.sum_comm
  rw [h1, vec]
  split_ifs
  · rfl
  · simp

end RecordDatum

/-- **The record of a shaped expression** (Lemmas 15.24 and 13.27): the
record of `t ; c` at the labels `(k, ℓ_t, ℓ_c)` vanishes unless the root label is the identity,
and is then the central reading of the composite of the two terms at the root. -/
theorem RecordDatum.recordOf_comp {L : ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws)
    {w : List (Fin R.letters)} (t : Expr R.signature [] w) (c : Expr R.signature w [])
    (k : R.Perms) (ℓt : Expr.Labels R.Perms R.readerCount t)
    (ℓc : Expr.Labels R.Perms R.readerCount c) :
    R.recordOf laws (Expr.comp t c) (k, ℓt, ℓc) =
      if k = 1 then
        ∑ i, R.reading i * R.rootValue (compNode (R.regAlgebra laws)
          (Expr.term (R.regAlgebra laws) R.letterDim (R.refPassage laws) R.signatureMat
            R.resolution R.readerCount R.wordReader c ℓc)
          (Expr.term (R.regAlgebra laws) R.letterDim (R.refPassage laws) R.signatureMat
            R.resolution R.readerCount R.wordReader t ℓt)) i
      else 0 := by
  have h := R.rootValue_resolve laws k (compNode (R.regAlgebra laws)
    (Expr.term (R.regAlgebra laws) R.letterDim (R.refPassage laws) R.signatureMat
      R.resolution R.readerCount R.wordReader c ℓc)
    (Expr.term (R.regAlgebra laws) R.letterDim (R.refPassage laws) R.signatureMat
      R.resolution R.readerCount R.wordReader t ℓt))
  change Expr.readRoot R.comul R.root R.reading (Expr.resolve (R.resolution k) _) = _
  rw [R.readRoot_eq, h]
  split_ifs <;> simp

end SymPlGH.Evaluation.Odd.Record
