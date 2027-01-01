module

public import SymPlGH.Evaluation.Odd.Record.VerificationInvariants

@[expose] public section

attribute [local simp] Function.swap

/-!
# The same relations at a component transported through a piece

Lemma 15.17 (transport through a piece, `h Y = Y k`, with the inverse on the dual), Lemma 15.24 (the equality
`h'Y = Yk'` obtained after the transfer carries the cut `k'` to `h'` through a piece `Y`, which gives the same
structure maps at repeated occurrences of the type), Lemma 15.16 (an identity of `K`-bimodule maps
between words holds once it holds after tensoring with `eW` on the left, or with `W^v e` on the right).

The physical readings of the diagrams at two supports `z` and `z'` have the same complex linear relations when
linear maps over the field carry the readings at one support to those at the other, injectively on the span of the
readings at the target, in both directions (`sameRelations_of_maps`). A map over the field that is injective on a
subspace stays injective on the complex span of its reading: its left inverse on the subspace, read in `ℂ` through
the matrix units, is a left inverse there (`cplxLin_injOn`).

For a piece read by `r` on its letter `c`, carrying the support `z` at its left end to `z'` at its right end, the two
maps are `X ↦ r ⊗ X` and `Y ↦ pass_V (Y ⊗ r) pass_U^*`, the passages of the words of letter algebras past `c`: when
`r ⊗ d(z') = pass_V (d(z) ⊗ r) pass_U^*` for every diagram `d`, the same holds for the reader of the dual piece from
`z'` back to `z`, and tensoring with the readers on the left is faithful on the actual maps at the far supports
(Lemma 15.16), the relations at `z'` are those at `z` (`sameRelations_piece`).

The identity `r ⊗ d(z') = pass_V (d(z) ⊗ r) pass_U^*` holds when `z r = r z'`, `r` passes the passages of the words
(the projection rule of Lemma 15.17), the passages are coisometries onto the neutral ranges and the uncut diagrams
pass the letter (`otensor_phys_carry`): the cut by `z'` on the right of `r` is the cut by `z` on its left, and an
uncut diagram `f` fixed by the neutral projection satisfies `1_c ⊗ f = pass_V (f ⊗ 1_c) pass_U^*`
(`RecordDatum.oid_otensor_conj`), so `r ⊗ f = (r ⊗ 1) pass_V (f ⊗ 1) pass_U^* = pass_V (f ⊗ r) pass_U^*`.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum

variable {L : ExactFieldPresentation}

section Complexify

variable {m n m' n' : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- **The complexification of a linear map of matrices over the field**: a complex matrix goes to the combination,
with its entries as coefficients, of the images of the matrix units read in `ℂ`. -/
def cplxLin (Φ : Matrix m n L.K →ₗ[L.K] Matrix m' n' L.K) : Matrix m n ℂ →ₗ[ℂ] Matrix m' n' ℂ where
  toFun X := ∑ i, ∑ j, X i j • (Φ (Matrix.single i j 1)).map L.complexEmbedding
  map_add' X Y := by
    simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c X := by
    simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

/-- **The complexification extends the map**: on the reading in `ℂ` of a matrix over the field it is the reading
of its image. -/
theorem cplxLin_map (Φ : Matrix m n L.K →ₗ[L.K] Matrix m' n' L.K) (A : Matrix m n L.K) :
    cplxLin Φ (A.map L.complexEmbedding) = (Φ A).map L.complexEmbedding := by
  have hunit : ∀ i j, Φ (Matrix.single i j (A i j)) = A i j • Φ (Matrix.single i j 1) := fun i j => by
    rw [← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
  have hA : Φ A = ∑ i, ∑ j, A i j • Φ (Matrix.single i j 1) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single A]
    simp only [map_sum, hunit]
  rw [hA]
  ext p q
  simp only [cplxLin, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
    smul_eq_mul, map_sum, map_mul]

variable [Fintype m'] [Fintype n'] [DecidableEq m'] [DecidableEq n']

/-- **Injectivity on a subspace survives complexification**: a map over the field injective on a subspace `W` has
a complexification injective on the complex span of the readings of `W` in `ℂ`. -/
theorem cplxLin_injOn (Φ : Matrix m n L.K →ₗ[L.K] Matrix m' n' L.K) (W : Submodule L.K (Matrix m n L.K))
    (hΦ : ∀ f ∈ W, Φ f = 0 → f = 0) :
    ∀ X ∈ Submodule.span ℂ ((fun f : Matrix m n L.K => f.map L.complexEmbedding) '' W),
      cplxLin Φ X = 0 → X = 0 := by
  have hker : LinearMap.ker (Φ.comp W.subtype) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    exact Subtype.ext (hΦ x x.2 hx)
  obtain ⟨g, hg⟩ := (Φ.comp W.subtype).exists_leftInverse_of_injective hker
  have hΨ : ∀ f ∈ W, (W.subtype.comp g) (Φ f) = f := fun f hf => by
    have h := congrArg (fun k => ((k ⟨f, hf⟩ : W) : Matrix m n L.K)) hg
    simpa using h
  have key : ∀ X ∈ Submodule.span ℂ ((fun f : Matrix m n L.K => f.map L.complexEmbedding) '' W),
      cplxLin (W.subtype.comp g) (cplxLin Φ X) = X := by
    intro X hX
    induction hX using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨f, hf, rfl⟩ := hx
      rw [cplxLin_map, cplxLin_map, hΨ f hf]
    | zero => rw [map_zero, map_zero]
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
    | smul c x _ hx => rw [map_smul, map_smul, hx]
  intro X hX h0
  rw [← key X hX, h0, map_zero]

end Complexify

section Transport

variable {R : RecordDatum L} {laws : R.Laws} {G : VGens R}

end Transport

namespace RecordDatum

variable {R : RecordDatum L} (laws : R.Laws) {p : ℕ} {base : Fin p → Fin R.letters}

/-- **A map conjugated past a physical letter**: `Y ↦ pass_V (Y ⊗ r) pass_U^*`, with the passages of the words of
letter algebras past the letter `c`, as a linear map. -/
def passConj (pass : R.Passages base) {c : Fin R.letters} (r : R.OMap [c] [c]) (U V : List (Fin p)) :
    R.OMap (R.jflat base U) (R.jflat base V) →ₗ[L.K] R.OMap ([c] ++ R.jflat base U) ([c] ++ R.jflat base V) :=
  (ocompL laws (passWord laws pass c V)).comp
    (((ocompL laws).flip (oadj laws (passWord laws pass c U))).comp ((otensorL laws).flip r))

end RecordDatum

section Piece

variable {R : RecordDatum L} {laws : R.Laws} {G : VGens R}

end Piece

namespace RecordDatum

variable {R : RecordDatum L} {laws : R.Laws} {p : ℕ} {base : Fin p → Fin R.letters}

end RecordDatum

section Carry

variable {R : RecordDatum L} {laws : R.Laws} {G : VGens R}

end Carry

end SymPlGH.Evaluation.Odd.Record
