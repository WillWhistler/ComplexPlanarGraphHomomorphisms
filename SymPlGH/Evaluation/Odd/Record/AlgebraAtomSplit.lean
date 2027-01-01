module

public import SymPlGH.Evaluation.Odd.Record.UnitComponents
public import SymPlGH.Evaluation.Odd.Record.UnitVerification
public import SymPlGH.Evaluation.Odd.Record.MoveLeftPassage
public import SymPlGH.Evaluation.Odd.Record.DatumExpect

/-!
# An algebra of central multiplications splits on its minimal idempotents

Lemma 15.17 (the uncut closed diagrams act by central multiplications;
their commutative finite-dimensional adjoint algebra is reduced, so over the record field it is a product of finite
field extensions), Theorem 15.1 and Lemma 15.24 (the field splits the centre).

A central idempotent of the reference is self-adjoint (`RecordDatum.star_eq_of_centralIdem`, by positivity). A
minimal idempotent of a commutative adjoint-closed algebra of central multiplications of the reference is one of its
components (`RecordDatum.eq_supp_of_minimal`). When the field of the record splits the centre (every atom of the centre
has every central element a scalar on it), every element of the algebra is a scalar on each minimal idempotent
(`RecordDatum.prod_eq_smul_of_minimal_algebra`): a component is the unit of a field of the algebra, and a central atom
below it reads that field into the record field.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **A central idempotent of the reference is self-adjoint** (Lemma 15.17: positivity). With `f = e e^*`, the
difference `e − f` has `(e − f)^*(e − f) = 0`. -/
theorem star_eq_of_centralIdem (laws : R.Laws) {e : R.Reg → L.K} (he : R.IsCentral e) (hee : R.prod e e = e) :
    R.star e = e := by
  have hsc : R.IsCentral (R.star e) := R.star_central laws he
  have hsi : R.prod (R.star e) (R.star e) = R.star e := by rw [← star_prod laws, hee]
  set f := R.prod e (R.star e) with hf
  have hfc : R.IsCentralIdem f := prod_central_idem laws ⟨he, hee⟩ ⟨hsc, hsi⟩
  have hfs : R.star f = f := by rw [hf, star_prod laws, star_star laws]
  have h1 : R.prod (R.star e) e = f := prod_comm_of_central hsc e
  have h2 : R.prod (R.star e) f = f := by
    rw [hf, ← R.prod_assoc laws, h1, hf, R.prod_assoc laws, hsi]
  have h3 : R.prod f e = f := by
    rw [hf, R.prod_assoc laws, h1, hf, ← R.prod_assoc laws, hee]
  have h4 : R.prod f f = f := hfc.2
  have hA : R.adj (R.leftMul e - R.leftMul f) * (R.leftMul e - R.leftMul f) = 0 := by
    rw [adj_sub, adj_leftMul' laws, adj_leftMul' laws, hfs, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      leftMul_mul_leftMul laws, leftMul_mul_leftMul laws, leftMul_mul_leftMul laws, leftMul_mul_leftMul laws,
      h1, h2, h3, h4, sub_self]
  have h0 : R.leftMul e - R.leftMul f = 0 := adj_mul_self_eq_zero laws hA
  have hef : e = f := leftMul_injective laws (sub_eq_zero.mp h0)
  calc R.star e = R.star f := by rw [← hef]
    _ = f := hfs
    _ = e := hef.symm

variable (laws : R.Laws) {A : Subalgebra L.K (Matrix R.Reg R.Reg L.K)} (hA : A ≤ centralMul laws)

include laws hA in
/-- An element whose left multiplication lies in an algebra of central multiplications is central. -/
theorem isCentral_of_leftMul_mem {e : R.Reg → L.K} (he : R.leftMul e ∈ A) : R.IsCentral e := by
  obtain ⟨x, hx, hex⟩ := hA he
  rwa [leftMul_injective laws hex]

include hA in
/-- **A minimal idempotent of an algebra of central multiplications is one of its components** (Section 15): it is the
sum of its products with the components, each of them zero or the whole component. -/
theorem eq_supp_of_minimal (S : R.AlgebraComponents A) {e : R.Reg → L.K} (he : R.leftMul e ∈ A)
    (hee : R.prod e e = e) (h0 : e ≠ 0)
    (hmin : ∀ z, R.leftMul z ∈ A → R.star z = z → R.prod z z = z → R.prod e z = z → z = 0 ∨ z = e) :
    ∃ u, S.supp u = e := by
  classical
  have hec : R.IsCentral e := isCentral_of_leftMul_mem laws hA he
  have hLee : R.leftMul e * R.leftMul e = R.leftMul e := by rw [leftMul_mul_leftMul laws, hee]
  by_contra hno
  push Not at hno
  have hzero : ∀ u, R.prod (S.supp u) e = 0 := by
    intro u
    rcases S.mul_idem_eq_zero_or hA u he hLee with h | h
    · exact leftMul_injective laws (by rw [← leftMul_mul_leftMul laws, h, leftMul_zero])
    · exfalso
      have hue : R.prod (S.supp u) e = S.supp u :=
        leftMul_injective laws (by rw [← leftMul_mul_leftMul laws, h])
      have hle : R.prod e (S.supp u) = S.supp u := by rw [prod_comm_of_central hec, hue]
      rcases hmin (S.supp u) (S.mem u) (S.star_eq u) (S.idem u) hle with h' | h'
      · exact S.ne_zero u h'
      · exact hno u h'
  apply h0
  calc e = R.prod (∑ u, S.supp u) e := by rw [S.sum_eq, R.prod_unit_left' laws]
    _ = ∑ u, R.prod (S.supp u) e := prod_sum_left (R := R) _ _ _
    _ = 0 := Finset.sum_eq_zero fun u _ => hzero u

include hA in
/-- **Every element of an algebra of central multiplications is a scalar on its minimal idempotents** when the field
splits the centre (Section 15): the minimal idempotent is a component, a field of the algebra, and an
atom of the centre below it reads that field into the record field. -/
theorem prod_eq_smul_of_minimal_algebra (hstar : ∀ M ∈ A, R.adj M ∈ A)
    (hsplit : ∀ a, R.IsAtomIdem a → R.MinimalCentral a) {e : R.Reg → L.K} (he : R.leftMul e ∈ A)
    (hee : R.prod e e = e) (h0 : e ≠ 0)
    (hmin : ∀ z, R.leftMul z ∈ A → R.star z = z → R.prod z z = z → R.prod e z = z → z = 0 ∨ z = e)
    {z : R.Reg → L.K} (hz : R.leftMul z ∈ A) : ∃ c : L.K, R.prod e z = c • e := by
  let S : R.AlgebraComponents A := Classical.choice (exists_algebraComponents laws hA hstar)
  obtain ⟨u, hu⟩ := eq_supp_of_minimal laws hA S he hee h0 hmin
  have hec : R.IsCentral e := isCentral_of_leftMul_mem laws hA he
  obtain ⟨a, ha, hae⟩ := exists_atom_le laws ⟨hec, hee⟩ h0
  have hae' : R.prod a (S.supp u) = a := by rw [hu]; exact hae
  obtain ⟨c, hc⟩ := S.mul_eq_smul_of_minimal hA u ha.2.1 hae' (hsplit a ha) hz
  refine ⟨c, leftMul_injective laws ?_⟩
  rw [← leftMul_mul_leftMul laws, leftMul_smul, ← hu]
  exact hc

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
