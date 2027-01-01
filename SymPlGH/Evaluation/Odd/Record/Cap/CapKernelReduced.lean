module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapKernelBend
public import SymPlGH.Evaluation.Odd.Record.Cap.CapKernelRoot

@[expose] public section

attribute [local simp] Function.swap

/-!
# The reduced operator of a cap layer summed over the columns of the root

Lemma 15.23 (`M_z` is obtained by closing `T_1` and `T_2` of `t_j(z) t_j(z)^*` by the
positive partial trace: with `s_z : T_1^v T_2^v → Y` formed by contracting `T_1^v T_1` and `T_2 T_2^v` with
the positive bends, `M_z = s_z s_z^*`).

For a map `X` from the unit into the words `(l u₀) r` of a cap layer, the reduced operators of the passed states
`X L_h e_s` summed over the columns of `L_h` are the bent operator `Ccap · sandwich_{l^v r^v}(X L_h X^*) · Ccap^*`
read in `ℂ` (`sum_reducedOperator_passedState`): `X L_h X^* = Σ_s (X L_h e_s)(X L_h e_s)^*` for the self-adjoint
idempotent `L_h` (`mul_rootMat_mul_adj_apply`), and the bent operator is the partial trace over `l` and `r` with the
reference passed across `l` (`capsAround_sandwich_apply`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Odd.Overlap
open PlanarCounting.Statement (ExactFieldPresentation)

section Abstract

variable {K : Type} [CommRing K] (conj : K →+* K) {Λ A B C S : Type} [Fintype Λ] [Fintype A] [Fintype C]
  [Fintype S]

/-- The square of a passed state summed over a family, in the order of the coordinates of the partial trace. -/
theorem sum_passed_mul_conj (cl : Matrix (A × Λ) (Λ × A) K) (V : S → Λ → A → B → C → K) (g g' : Λ) (y y' : B) :
    ∑ s, ∑ a, ∑ c, (∑ h, ∑ x, cl (a, g) (h, x) * V s h x y c) * conj (∑ h, ∑ x, cl (a, g') (h, x) * V s h x y' c) =
      ∑ x, ∑ x', ∑ z, ∑ h, ∑ h', ∑ a,
        cl (a, g) (h, x) * (∑ s, V s h x y z * conj (V s h' x' y' z)) * conj (cl (a, g') (h', x')) := by
  classical
  simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  simp only [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (show (S × A × C × Λ × A × Λ × A) ≃ (A × A × C × Λ × Λ × A × S) from
    ⟨fun t => (t.2.2.2.2.2.2, t.2.2.2.2.1, t.2.2.1, t.2.2.2.2.2.1, t.2.2.2.1, t.2.1, t.1),
      fun u => (u.2.2.2.2.2.2, u.2.2.2.2.2.1, u.2.2.1, u.2.2.2.2.1, u.2.1, u.2.2.2.1, u.1),
      fun t => rfl, fun u => rfl⟩) _ _ fun t => ?_
  simp only [Equiv.coe_fn_mk]
  ring

end Abstract

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

include laws in
/-- **`X L_h X^*` is the sum over the columns of `L_h` of the squares of `X` applied to them**, for the
self-adjoint idempotent `L_h`. -/
theorem mul_rootMat_mul_adj_apply (hself : R.star R.root = R.root) {V : Type} [Fintype V]
    (X : Matrix V (R.Reg × WordIdx R.letterDim []) L.K) (p p' : V) :
    (X * R.rootMat * R.adj X) p p' = ∑ s, (X *ᵥ R.rootStart s) p * R.conj ((X *ᵥ R.rootStart s) p') := by
  have h : X * R.rootMat * R.adj X = (X * R.rootMat) * R.adj (X * R.rootMat) := by
    rw [R.adj_mul, adj_rootMat laws hself, ← Matrix.mul_assoc, Matrix.mul_assoc X R.rootMat R.rootMat,
      rootMat_mul_rootMat laws]
  rw [h, Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Fintype.sum_unique]
  simp only [RecordDatum.adj, Matrix.map_apply, Matrix.transpose_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    rootStart_eq_col]

/-- The passed state of a cap layer in the coordinates of the layer. -/
theorem passedState_apply (l u r : List (Fin R.letters)) (v : R.Reg × WordIdx R.letterDim ((l ++ u) ++ r) → L.K)
    (a : WordIdx R.letterDim l) (g : R.Reg) (y : WordIdx R.letterDim u) (c : WordIdx R.letterDim r) :
    R.passedState laws l u r v (a, (g, y), c) =
      L.complexEmbedding (∑ h, ∑ x, (wordPassage (R.refPassage laws) l).c (a, g) (h, x) *
        v (h, (R.layerWordEquiv l u r).symm ((x, y), c))) := by
  classical
  simp only [passedState, Matrix.mulVec, dotProduct, passFirst, Matrix.of_apply, Fintype.sum_prod_type]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single y (fun y₁ _ hy => by simp [Ne.symm hy]) (by simp)]
  simp only [↓reduceIte, mul_one]
  rfl

/-- **The reduced operators of a cap layer summed over the columns of `L_h`** (Lemma 15.23): for a map `X` from
the unit into the words of the layer, `Σ_s M(X L_h e_s) = Ccap · sandwich_{l^v r^v}(X L_h X^*) · Ccap^*`, read in
`ℂ`. -/
theorem sum_reducedOperator_passedState (hs : R.Snake) (hb : R.StandardBends) (hself : R.star R.root = R.root)
    (l u r : List (Fin R.letters))
    (X : Matrix (R.Reg × WordIdx R.letterDim ((l ++ u) ++ r)) (R.Reg × WordIdx R.letterDim []) L.K)
    (b b' : R.Reg × WordIdx R.letterDim u) :
    ∑ s, reducedOperator (R.passedState laws l u r (X *ᵥ R.rootStart s)) b b' =
      L.complexEmbedding ((R.capsAround l u r * R.sandwich laws (R.revDual l) (R.revDual r)
        (X * R.rootMat * R.adj X) * R.adj (R.capsAround l u r)) b b') := by
  obtain ⟨g, y⟩ := b
  obtain ⟨g', y'⟩ := b'
  rw [capsAround_sandwich_apply laws hs hb l u r]
  simp only [mul_rootMat_mul_adj_apply laws hself]
  rw [← sum_passed_mul_conj R.conj (wordPassage (R.refPassage laws) l).c
    (fun s h x y c => (X *ᵥ R.rootStart s) (h, (R.layerWordEquiv l u r).symm ((x, y), c))) g g' y y']
  simp only [reducedOperator, Matrix.of_apply, passedState_apply laws, map_sum, map_mul, laws.conj_embedding,
    starRingEnd_apply, star_sum, star_mul']

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
