module

public import SymPlGH.Hardness.Ordinary.Chart.FactorAlgebra
public import SymPlGH.Problem.OppositeDiamondClassProjector

/-!
# The grid hypotheses of the factor form from the saturated duals

Lemmas 32.3 and 35.4: as `T = D(E)`, the
ratio of two rows in one `T`-class is constant on the `E`-classes; rows
in one `H'`-class have a ratio constant on every `F`-class
of columns; two rows in one `F`-class have a ratio constant on every
`H'`-class of columns.

`cross_of_dual`: for a symmetric Hadamard `H`, `i D(Y) j` and `a Y b` give
`H(i, a) H(j, b) = H(i, b) H(j, a)`. `gridHadamard_of_duals`: in a label of
the colours by `O × S × M × A` in which the twins `E`, the support `F`, its
dual `G = D(F)` and `O = D(E)` are the coordinate equalities, with
`E ≤ D(D(E))`, `G ≤ D(F)` and `F ≤ D(G)`, the core read in the label
satisfies `GridHadamard`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Chart

open SymPlGH.TwoSorted SymPlGH.Core
open scoped BigOperators Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Every entry of a complex Hadamard matrix has unit modulus. -/
theorem unit_of_hadamard {H : Matrix ι ι ℂ} (hd : H.IsHadamard) (a b : ι) :
    star (H a b) * H a b = 1 :=
  Unitary.star_mul_self_of_mem (hd.apply_mem a b)

/-- The cross relation of a dual pair. -/
theorem cross_of_dual (H : Matrix ι ι ℂ) (hd : H.IsHadamard) (hs : ∀ a b, H a b = H b a)
    (Y : Setoid ι) {i j a b : ι} (hij : (hadamardColumnDual H hd Y).r i j) (hab : Y.r a b) :
    H i a * H j b = H i b * H j a := by
  have e := hij a b hab
  simp only [diamondColumnPhase] at e
  rw [hs a j, hs a i, hs b j, hs b i] at e
  -- `e : H j a * star (H i a) = H j b * star (H i b)`
  have ua := unit_of_hadamard hd i a
  have ub := unit_of_hadamard hd i b
  calc H i a * H j b = H i a * H j b * (star (H i b) * H i b) := by rw [ub, mul_one]
    _ = H i a * H i b * (H j b * star (H i b)) := by ring
    _ = H i a * H i b * (H j a * star (H i a)) := by rw [e]
    _ = H i b * H j a * (star (H i a) * H i a) := by ring
    _ = H i b * H j a := by rw [ua, mul_one]

variable {O S M A : Type} [Fintype O] [Fintype S] [Fintype M] [Fintype A]
  [DecidableEq O] [DecidableEq S] [DecidableEq M] [DecidableEq A]

/-- **The grid hypotheses from the saturated duals.** -/
theorem gridHadamard_of_duals (H : Matrix ι ι ℂ) (hd : H.IsHadamard) (hs : ∀ a b, H a b = H b a)
    (label : ι ≃ O × S × M × A) (E F G Q : Setoid ι)
    (hE : ∀ u v, E.r u v ↔ (label u).1 = (label v).1 ∧ (label u).2.1 = (label v).2.1 ∧
      (label u).2.2.1 = (label v).2.2.1)
    (hF : ∀ u v, F.r u v ↔ (label u).1 = (label v).1 ∧ (label u).2.1 = (label v).2.1)
    (hG : ∀ u v, G.r u v ↔ (label u).1 = (label v).1 ∧ (label u).2.2.1 = (label v).2.2.1)
    (hQ : ∀ u v, Q.r u v ↔ (label u).1 = (label v).1)
    (dE : E ≤ hadamardColumnDual H hd Q) (dG : G ≤ hadamardColumnDual H hd F)
    (dF : F ≤ hadamardColumnDual H hd G) :
    FactorAlgebra.GridHadamard (fun u v => H (label.symm u) (label.symm v)) := by
  have card : (Fintype.card ι : ℂ) =
      Fintype.card O * Fintype.card S * Fintype.card M * Fintype.card A := by
    rw [Fintype.card_congr label]
    simp only [Fintype.card_prod]; push_cast; ring
  refine ⟨fun u v => unit_of_hadamard hd _ _, fun u v => hs _ _, fun u u' => ?_, ?_, ?_, ?_⟩
  · have hrow := congrFun (congrFun hd.mul_conjTranspose (label.symm u)) (label.symm u')
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero] at hrow
    rw [← card, Equiv.sum_comp label.symm (fun v => H (label.symm u) v * star (H (label.symm u') v))]
    rw [hrow]
    simp only [EmbeddingLike.apply_eq_iff_eq]
  · intro i p x a a' k r y b r' y' b'
    have hu : E.r (label.symm (i, p, x, a)) (label.symm (i, p, x, a')) := by
      rw [hE]; simp
    have hw : Q.r (label.symm (k, r, y, b)) (label.symm (k, r', y', b')) := by
      rw [hQ]; simp
    exact cross_of_dual H hd hs Q (dE hu) hw
  · intro i p p' x a a' k r y b y' b'
    have hu : G.r (label.symm (i, p, x, a)) (label.symm (i, p', x, a')) := by
      rw [hG]; simp
    have hw : F.r (label.symm (k, r, y, b)) (label.symm (k, r, y', b')) := by
      rw [hF]; simp
    exact cross_of_dual H hd hs F (dG hu) hw
  · intro i p x x' a a' k r y b r' b'
    have hu : F.r (label.symm (i, p, x, a)) (label.symm (i, p, x', a')) := by
      rw [hF]; simp
    have hw : G.r (label.symm (k, r, y, b)) (label.symm (k, r', y, b')) := by
      rw [hG]; simp
    exact cross_of_dual H hd hs G (dF hu) hw

end SymPlGH.Hardness.Ordinary.Chart
