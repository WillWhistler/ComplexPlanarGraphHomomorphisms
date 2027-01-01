module

public import SymPlGH.Evaluation.Odd.Record.PartialTraceBend
public import SymPlGH.Evaluation.Odd.Record.Cap.CapKernelBetween

@[expose] public section

attribute [local simp] Function.swap

/-!
# The bent reduced operator of a cap layer

See Section 15. The caps of `l^v l` and of `r r^v` placed around an operator `G` on the words
`(l u₀) r` of a cap layer, with the reference passed across `l^v` (`capBend`, `Ccap · sandwich_{l^v r^v} G · Ccap^*`),
give the partial trace over `l` and `r` of `G` with its reference passed across `l` (`capBend_apply`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

variable (R) in
/-- The coordinates of the bent word of a cap layer. -/
def bentEquiv (l u r : List (Fin R.letters)) :
    WordIdx R.letterDim (R.revDual l ++ (((l ++ u) ++ r) ++ R.revDual r)) ≃
      WordIdx R.letterDim (R.revDual l) × (((WordIdx R.letterDim l × WordIdx R.letterDim u) × WordIdx R.letterDim r) ×
        WordIdx R.letterDim (R.revDual r)) :=
  (appendEquiv R.letterDim (R.revDual l) _).trans (Equiv.prodCongr (Equiv.refl _)
    ((appendEquiv R.letterDim ((l ++ u) ++ r) (R.revDual r)).trans (Equiv.prodCongr
      ((appendEquiv R.letterDim (l ++ u) r).trans (Equiv.prodCongr (appendEquiv R.letterDim l u) (Equiv.refl _)))
      (Equiv.refl _))))

variable (R) in
/-- The coordinates of the words of a cap layer. -/
def layerWordEquiv (l u r : List (Fin R.letters)) :
    WordIdx R.letterDim ((l ++ u) ++ r) ≃ (WordIdx R.letterDim l × WordIdx R.letterDim u) × WordIdx R.letterDim r :=
  (appendEquiv R.letterDim (l ++ u) r).trans (Equiv.prodCongr (appendEquiv R.letterDim l u) (Equiv.refl _))

variable (R) in
/-- **The caps around a cap layer**: the cap of `l^v l`, the identity of `u₀` and the cap of `r r^v`, acting as the
identity on the reference. -/
def capsAround (l u r : List (Fin R.letters)) :
    Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim
        (R.revDual l ++ (((l ++ u) ++ r) ++ R.revDual r)))
      L.K :=
  Matrix.of fun p q => (if p.1 = q.1 then 1 else 0) *
    (R.capMat l (R.bentEquiv l u r q.2).1 (R.bentEquiv l u r q.2).2.1.1.1 *
      (if (R.bentEquiv l u r q.2).2.1.1.2 = p.2 then 1 else 0) *
      R.conj (R.cupMat r (R.bentEquiv l u r q.2).2.1.2 (R.bentEquiv l u r q.2).2.2))

set_option maxHeartbeats 400000 in
/-- **The bent reduced operator is the partial trace** of the operator with its reference passed across `l`. -/
theorem capsAround_sandwich_apply (hs : R.Snake) (hb : R.StandardBends) (l u r : List (Fin R.letters))
    (G : Matrix (R.Reg × WordIdx R.letterDim ((l ++ u) ++ r)) (R.Reg × WordIdx R.letterDim ((l ++ u) ++ r)) L.K)
    (g g' : R.Reg) (y y' : WordIdx R.letterDim u) :
    (R.capsAround l u r * R.sandwich laws (R.revDual l) (R.revDual r) G * R.adj (R.capsAround l u r)) (g, y) (g', y') =
      ∑ x, ∑ x', ∑ z, ∑ s, ∑ s', ∑ a, (wordPassage (R.refPassage laws) l).c (a, g) (s, x) *
        G (s, (R.layerWordEquiv l u r).symm ((x, y), z)) (s', (R.layerWordEquiv l u r).symm ((x', y'), z)) *
          R.conj ((wordPassage (R.refPassage laws) l).c (a, g') (s', x')) := by
  classical
  set cl := (wordPassage (R.refPassage laws) l).c
  set Pv := wordPassage (R.refPassage laws) (R.revDual l)
  set bE := R.bentEquiv l u r
  set wE := R.layerWordEquiv l u r
  have hc : ∀ p q, Pv.c p q = R.conj (Pv.cinv q p) := by
    intro p q
    have h : Pv.cinv = R.adj Pv.c := R.wordPassage_cinv_eq_adj laws (R.revDual l)
    rw [h]
    simp [RecordDatum.adj, R.conj_conj laws]
  have hcap : ∀ a a', ∑ yb, R.capMat l yb a * R.conj (R.capMat l yb a') = if a = a' then 1 else 0 := by
    intro a a'
    have h := cupMat_isometry hs hb l a a'
    calc _ = R.conj (∑ yb, R.cupMat l a yb * R.conj (R.cupMat l a' yb)) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun yb _ => ?_
          rw [capMat_eq_conj hb, capMat_eq_conj hb, map_mul, R.conj_conj laws]
      _ = _ := by rw [h]; split_ifs <;> simp
  have hcup : ∀ z z', ∑ zb, R.conj (R.cupMat r z zb) * R.conj (R.conj (R.cupMat r z' zb)) =
      if z = z' then 1 else 0 := by
    intro z z'
    have h := cupMat_isometry hs hb r z z'
    calc _ = R.conj (∑ zb, R.cupMat r z zb * R.conj (R.cupMat r z' zb)) := by
          rw [map_sum]
          exact Finset.sum_congr rfl fun zb _ => by rw [map_mul]
      _ = _ := by rw [h]; split_ifs <;> simp
  have hS : ∀ (h h' : R.Reg) xb x y0 z zb xb' x' y0' z' zb',
      R.sandwich laws (R.revDual l) (R.revDual r) G (h, bE.symm (xb, (((x, y0), z), zb)))
        (h', bE.symm (xb', (((x', y0'), z'), zb'))) =
      ∑ y₁, ∑ s, ∑ s', Pv.cinv (h, xb) (y₁, s) *
        (G (s, wE.symm ((x, y0), z)) (s', wE.symm ((x', y0'), z')) * if zb = zb' then 1 else 0) *
          Pv.c (y₁, s') (h', xb') := by
    intro h h' xb x y0 z zb xb' x' y0' z' zb'
    simp only [sandwich, bE, wE, bentEquiv, layerWordEquiv, Matrix.submatrix_apply, Equiv.prodCongr_apply,
      Equiv.coe_refl, Prod.map, id, Equiv.symm_trans_apply, Equiv.prodCongr_symm, Equiv.refl_symm,
      Equiv.apply_symm_apply, R.loopMap_apply, extendRight, Matrix.of_apply]
    rfl
  rw [← partialTrace_eq_bend_natural R.conj cl Pv.cinv Pv.c hc (R.capMat l) (fun z zb => R.conj (R.cupMat r z zb))
    (capMat_cinv_bend laws l) hcap hcup
    (fun s x y z s' x' y' z' => G (s, wE.symm ((x, y), z)) (s', wE.symm ((x', y'), z'))) g g' y y']
  rw [← bend_entries_abstract R.conj (R.capMat l) (fun z zb => R.conj (R.cupMat r z zb)) Pv.cinv Pv.c
    (fun s x y z s' x' y' z' => G (s, wE.symm ((x, y), z)) (s', wE.symm ((x', y'), z')))
    (fun g y h t => R.capsAround l u r (g, y) (h, bE.symm t))
    (fun g y h t => by
      simp only [capsAround, Matrix.of_apply, bE, Equiv.apply_symm_apply]
      by_cases hg : g = h <;> simp [hg])
    (fun h t h' t' => R.sandwich laws (R.revDual l) (R.revDual r) G (h, bE.symm t) (h', bE.symm t'))
    (fun h t h' t' => by
      obtain ⟨xb, ⟨⟨x, y0⟩, z⟩, zb⟩ := t
      obtain ⟨xb', ⟨⟨x', y0'⟩, z'⟩, zb'⟩ := t'
      exact hS h h' xb x y0 z zb xb' x' y0' z' zb')
    g g' y y']
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, RecordDatum.adj, Matrix.map_apply, Matrix.transpose_apply]
  conv_lhs => enter [2, h']; rw [← bE.symm.sum_comp]
  conv_lhs => enter [2, h', 2, t', 1, 2, h]; rw [← bE.symm.sum_comp]
  simp only [Fintype.sum_prod_type]

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
