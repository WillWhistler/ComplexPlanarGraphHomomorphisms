module

public import SymPlGH.Evaluation.Ordinary.ProbeStatePerm
public import SymPlGH.Evaluation.Ordinary.ProbePasses
public import SymPlGH.Evaluation.Ordinary.ProbeNatural
public import SymPlGH.Evaluation.Ordinary.ProbeLaws
public import SymPlGH.Evaluation.Ordinary.ClassCodeOpening
public import SymPlGH.Evaluation.Frames.KinRealization
public import SymPlGH.Evaluation.Frames.WordIntertwine

@[expose] public section

attribute [local simp] Function.swap

/-!
# The aggregate probe is generated and transparent

Section 43 (the aggregate `P_zero` projects onto opposite grades by Lemma 17.8, and the
bicharacter calculation of Lemma 17.16 gives trivial double braiding on opposite-grade pairs), Theorem 17.5 and
Lemma 17.8.

The aggregate probe `P_zero` of an ordinary sheet is the pinching `E_D(X) = Σ_a P_a X P_a` by the atoms of the
code (`pinchChannel`), an orthogonal projection whose columns are the vectors of the commutant `D'` of the code.
It is the code projection `P_K` turned by one cup and one cap and scaled by `d` (`pinch_eq_turn`): the code
projection is symmetric when the code is transpose-closed (`codePK_symm`), and the turn of a generated map of
the pair is generated (`pairTurn_unbend`, `pairTurn_mem`), so the probe is generated (`pinch_generated`). The
double passage of a strand around the pair fixes `V ⊗ vec(Y)` for every `Y` commuting with the code
(`Structural.doublePass_cols`), and the transposed columns of the probe lie in `D'`, so it fixes `V ⊗ P_zero`
(`pinch_transparent`). Hence the range of the probe is transparent to every range, and the double crossing of
the pair is trivial on `P_zero ⊗ P_zero` (`lift_pinch_symm`, by `CodeOpeningCoordinates.double_cross_of_strand`).
This holds without naturality of the four-cycle for the individual atoms. The probe is symmetric under
reversal, `P_zero((x, y), (w, u)) = P_zero((u, w), (y, x))` (`pinch_reverse`): it is its own mate under the
nested cup of the pair (`pinch_mate_entries`). With the flat diagonal `P_a(x, x) = 1 / s` of the atoms, the
contraction of `P_zero` with COPY on one strand is `s⁻¹` (`copy_contract_apply`, `pinch_copy_isometry`), so
`J = √s (P_zero ⊗ 1)(1 ⊗ Δ)` is an isometry into the range of `P_zero ⊗ 1` (`pinchJ`, `pinchJ_cut`,
`pinchJ_isometry`): the pinch isometry of Lemma 43.6, with no grades.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Frames SymPlGH.FiniteType
open scoped BigOperators Matrix Kronecker

section Code

variable {n : ℕ} (D : TriangleData n) (C : CodeAtoms (Fin n))

/-- The entries of the code projection: `P_K((i, j), (k, l)) = Σ_a P_a(i, j) P_a(l, k) / d`. -/
theorem codePK_apply (p q : Fin n × Fin n) :
    codePK C p q = (∑ a, C.P a p.1 p.2 * C.P a q.2 q.1) / C.d := by
  simp only [codePK, codeIso, Matrix.mul_apply, conjTranspose_apply, star_div₀, Complex.star_def,
    Complex.conj_ofReal]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hc : (starRingEnd ℂ) (C.P a q.1 q.2) = C.P a q.2 q.1 := atom_conj C a q.1 q.2
  rw [hc, ← sqrt_d_sq C]
  field_simp

/-- **The code projection is symmetric** when the code is transpose-closed. -/
theorem codePK_symm (htr : ∀ a, (C.P a)ᵀ ∈ C.code) (p q : Fin n × Fin n) :
    codePK C p q = codePK C q p := by
  rw [codePK_apply, codePK_apply]
  congr 1
  refine (Equiv.sum_comp (atomTranspose htr) _).symm.trans (Finset.sum_congr rfl fun a _ => ?_)
  have e := atomTranspose_spec htr a
  have e1 : C.P (atomTranspose htr a) p.1 p.2 = C.P a p.2 p.1 := by
    rw [← e, transpose_apply]
  have e2 : C.P (atomTranspose htr a) q.2 q.1 = C.P a q.1 q.2 := by
    rw [← e, transpose_apply]
  rw [e1, e2, mul_comm]

/-- **The turn of a map of the pair** by one cup and one cap: `(x, z), (j, l) ↦ M (j, x) (l, z)`. -/
def pairTurn (M : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ :=
  Matrix.of fun p q => M (q.1, p.1) (q.2, p.2)

/-- **The turn is the map with a cup inserted on the right and a cap closed on the left.** -/
theorem pairTurn_unbend (M : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) :
    pairTurn M =
      ofEquiv (Equiv.uniqueProd (Fin n × Fin n) Unit) *
        ((evM (Equiv.refl (Fin n)) ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)) *
          ((ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n × Fin n)))ᴴ *
            (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n))) *
              (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (M ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))) *
                (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n)))ᴴ) *
                  (ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n × Fin n)) *
                    (((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ coevM (Equiv.refl (Fin n))) *
                      (ofEquiv (Equiv.prodUnique (Fin n × Fin n) Unit))ᴴ))))))) := by
  simp only [ofEquiv_adj, WordOpening.one_kronecker_ofEquiv]
  ext ⟨b, m⟩ ⟨j, l⟩
  simp only [pairTurn, Matrix.of_apply, Matrix.mul_apply,
    Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, ofEquiv_apply, coevM, evM,
    Equiv.refl_apply, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, Equiv.prodCongr_apply,
    Equiv.prodUnique_symm_apply, Prod.map, Prod.mk.injEq,
    ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp
  rw [Finset.sum_eq_single b (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
  rw [Finset.sum_eq_single m (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
  simp only [true_and, ite_true]
  rw [Finset.sum_eq_single j (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
  rw [Finset.sum_eq_single m (fun x _ hx => by simp [hx]) (by simp)]
  simp

/-- **The turn of a generated map of the pair is generated.** -/
theorem pairTurn_mem {PK : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ}
    {M : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ} (hM : M ∈ (codeAlphabet D PK).homSpan pair pair) :
    pairTurn M ∈ (codeAlphabet D PK).homSpan pair pair := by
  have cup : coevM (Equiv.refl (Fin n)) ∈ (codeAlphabet D PK).homSpan .empty pair :=
    (codeDuals D PK).coev_mem ()
  have cap : evM (Equiv.refl (Fin n)) ∈ (codeAlphabet D PK).homSpan pair .empty :=
    (codeDuals D PK).ev_mem ()
  have g1 := (codeAlphabet D PK).adjoint_mem ((codeAlphabet D PK).read_mem (.unitR pair))
  have g2 := (codeAlphabet D PK).tensor_mem ((codeAlphabet D PK).one_mem pair) cup
  have g3 := (codeAlphabet D PK).read_mem (.assoc strand strand pair)
  have g4 := (codeAlphabet D PK).tensor_mem ((codeAlphabet D PK).one_mem strand)
    ((codeAlphabet D PK).adjoint_mem ((codeAlphabet D PK).read_mem (.assoc strand strand strand)))
  have g5 := (codeAlphabet D PK).tensor_mem ((codeAlphabet D PK).one_mem strand)
    ((codeAlphabet D PK).tensor_mem hM ((codeAlphabet D PK).one_mem strand))
  have g6 := (codeAlphabet D PK).tensor_mem ((codeAlphabet D PK).one_mem strand)
    ((codeAlphabet D PK).read_mem (.assoc strand strand strand))
  have g7 := (codeAlphabet D PK).adjoint_mem ((codeAlphabet D PK).read_mem (.assoc strand strand pair))
  have g8 := (codeAlphabet D PK).tensor_mem cap ((codeAlphabet D PK).one_mem pair)
  have g9 := (codeAlphabet D PK).read_mem (.unitL pair)
  have h := (codeAlphabet D PK).comp_mem ((codeAlphabet D PK).comp_mem ((codeAlphabet D PK).comp_mem
    ((codeAlphabet D PK).comp_mem ((codeAlphabet D PK).comp_mem ((codeAlphabet D PK).comp_mem
    ((codeAlphabet D PK).comp_mem ((codeAlphabet D PK).comp_mem g1 g2) g3) g4) g5) g6) g7) g8) g9
  rw [pairTurn_unbend]
  exact h

/-- **The aggregate probe is the turned code projection**, scaled by `d`. -/
theorem pinch_eq_turn (htr : ∀ a, (C.P a)ᵀ ∈ C.code) :
    pinchChannel C = (C.d : ℂ) • pairTurn (codePK C) := by
  ext ⟨x, z⟩ ⟨j, l⟩
  rw [pinchChannel_apply, Matrix.smul_apply, smul_eq_mul, pairTurn, Matrix.of_apply, codePK_symm C htr]

/-- **The aggregate probe is generated** by the code alphabet. -/
theorem pinch_generated (htr : ∀ a, (C.P a)ᵀ ∈ C.code) :
    pinchChannel C ∈ (codeAlphabet D (codePK C)).homSpan pair pair := by
  rw [pinch_eq_turn C htr]
  exact Submodule.smul_mem _ _ (pairTurn_mem D ((codeAlphabet D (codePK C)).gen_mem (.inr .code)))

/-- **The double passage of a strand around the pair fixes `V ⊗ P_zero`** (Theorem 17.5 on the
commutant): the transposed columns of the probe commute with the code. -/
theorem pinch_transparent (coef : EndRailCoefficients D C) (htr : ∀ a, (C.P a)ᵀ ∈ C.code) :
    (pairCross D (codePK C) * strandCross D (codePK C)) *
        ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ pinchChannel C) =
      (1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ pinchChannel C :=
  doublePass_cols D (codePK C) C coef (pinchChannel C) fun q _X hX =>
    probeComm_comm (probeComm_transpose htr (pinchColumn_mem C q)) hX

/-- **The aggregate probe is symmetric under reversal** (Section 43: it is self-dual by reversal):
`P_zero((x, y), (w, u)) = P_zero((u, w), (y, x))`. -/
theorem pinch_reverse (x y u w : Fin n) :
    pinchChannel C (x, y) (w, u) = pinchChannel C (u, w) (y, x) := by
  rw [pinchChannel_apply, pinchChannel_apply, codePK_apply, codePK_apply]
  congr 2
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

/-- The reversal symmetry of the aggregate probe in the pairing of the pair with its dual: the entry
condition for the probe to be its own mate under the nested cup of the pair. -/
theorem pinch_mate_entries (p q : Fin n × Fin n) :
    pinchChannel C p (((codeDuals D (codePK C)).equiv pair).symm q) =
      pinchChannel C q ((codeDuals D (codePK C)).equiv pair p) :=
  pinch_reverse C p.1 p.2 q.1 q.2

/-- **The contraction of the second strand with COPY**: `((1 ⊗ Δ*) α (M ⊗ 1) α⁻¹ (1 ⊗ Δ))((x, y), (x', y'))`
is `M((x, y), (x', y))` if `y = y'` and `0` otherwise. -/
theorem copy_contract_apply (M : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) (x y x' y' : Fin n) :
    ((((((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (copyMatrix (Fin n))ᴴ) *
        ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n))) * (M ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))) *
        ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n)).symm) *
        ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ copyMatrix (Fin n))) (x, y) (x', y') =
      if y = y' then M (x, y) (x', y') else 0 := by
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.conjTranspose_apply,
    copyMatrix, ofEquiv_apply, Fintype.sum_prod_type, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply,
    ite_and, mul_ite, ite_mul, mul_one, one_mul, mul_zero,
    zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const_zero,
    Finset.sum_ite_irrel]
  split_ifs <;> simp_all


/-- **The coisometry law of the pinch isometry for the aggregate probe** (for Theorem 43.9): with the flat diagonal
`P_a(x, x) = 1 / s` (Theorem 17.5) and `Σ_a P_a = 1`, `s (1 ⊗ Δ*) α (P_zero ⊗ 1) α⁻¹ (1 ⊗ Δ) = 1`. -/
theorem pinch_copy_isometry (hdiag : ∀ a x, C.P a x x = 1 / C.s) :
    (C.s : ℂ) • ((((((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (copyMatrix (Fin n))ᴴ) *
        ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n))) * (pinchChannel C ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))) *
        ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n)).symm) *
        ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ copyMatrix (Fin n))) = 1 := by
  have hs : (C.s : ℂ) ≠ 0 := by
    have : 0 < C.s := Fintype.card_pos_iff.mpr ⟨C.vac⟩
    exact_mod_cast this.ne'
  have hd : (C.d : ℂ) ≠ 0 := by exact_mod_cast C.d_pos.ne'
  ext ⟨x, y⟩ ⟨x', y'⟩
  rw [Matrix.smul_apply, copy_contract_apply, Matrix.one_apply]
  by_cases hy : y = y'
  · subst hy
    have hsum : ∑ a, C.P a x x' = if x = x' then 1 else 0 := by
      rw [← Matrix.sum_apply, C.total, Matrix.one_apply]
    rw [ite_eq_left rfl, pinchChannel_apply, codePK_apply]
    simp only [hdiag]
    rw [← Finset.mul_sum, hsum, smul_eq_mul]
    by_cases hx : x = x'
    · subst hx
      simp only [ite_true]
      field_simp
    · simp [hx]
  · simp [hy]


/-- **The pinch isometry of the aggregate probe**: `J = √s (P_zero ⊗ 1) α⁻¹ (1 ⊗ Δ)`. -/
def pinchJ : Matrix ((Fin n × Fin n) × Fin n) (Fin n × Fin n) ℂ :=
  ((Real.sqrt C.s : ℝ) : ℂ) • (((pinchChannel C ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *
    ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n)).symm) * ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ copyMatrix (Fin n)))

/-- `J` lands in the range of `P_zero ⊗ 1`. -/
theorem pinchJ_cut : (pinchChannel C ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * pinchJ C = pinchJ C := by
  unfold pinchJ
  rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← mul_kronecker_mul, (pinch_orth C).idempotent,
    Matrix.one_mul]

/-- **`J` is an isometry** under the flat diagonal. -/
theorem pinchJ_isometry (hdiag : ∀ a x, C.P a x x = 1 / C.s) : (pinchJ C)ᴴ * pinchJ C = 1 := by
  have hs : star ((Real.sqrt C.s : ℝ) : ℂ) * ((Real.sqrt C.s : ℝ) : ℂ) = (C.s : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    norm_cast
  unfold pinchJ
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hs]
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, (pinch_orth C).hermitian, ofEquiv_adj,
    Equiv.symm_symm]
  have hPP : (pinchChannel C ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *
      (pinchChannel C ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) = pinchChannel C ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) := by
    rw [← mul_kronecker_mul, (pinch_orth C).idempotent, Matrix.one_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (pinchChannel C ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))
    (pinchChannel C ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)), hPP]
  have h := pinch_copy_isometry C hdiag
  simp only [Matrix.mul_assoc] at h
  exact h

end Code

section Lift

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)) (hdiag : ∀ a, L.core a a = 1)
  (scale : L.scale = 1) (frt : OrdinaryFRT M)

/-- **The aggregate probe of an ordinary sheet is generated** by the code alphabet of its first opening. -/
theorem lift_pinch_generated :
    pinchChannel (liftAtoms L frt) ∈
      (codeAlphabet (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt))).homSpan pair pair :=
  pinch_generated (triangleDataOfLift L hdiag) (liftAtoms L frt) (transpose_mem_code (liftCodeModel L frt))

/-- **The double crossing of the pair is trivial on `P_zero ⊗ P_zero`** for an ordinary sheet
(Section 43 and Lemma 17.8): the aggregate probe is a generated self-adjoint idempotent whose range is transparent. -/
theorem lift_pinch_symm :
    (liftTypedFamily L hdiag scale frt).passage.c pair pair *
        (liftTypedFamily L hdiag scale frt).passage.c pair pair *
        ((pinchChannel (liftAtoms L frt) : Word.Mat
            (codeAlphabet (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt))).dim pair pair) ⊗ₖ
          (pinchChannel (liftAtoms L frt) : Word.Mat
            (codeAlphabet (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt))).dim pair pair)) =
      (pinchChannel (liftAtoms L frt) : Word.Mat
          (codeAlphabet (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt))).dim pair pair) ⊗ₖ
        (pinchChannel (liftAtoms L frt) : Word.Mat
          (codeAlphabet (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt))).dim pair pair) :=
  CodeOpeningCoordinates.double_cross_of_strand (Φ := liftTypedFamily L hdiag scale frt)
    (lift_pinch_generated L hdiag frt) (pinch_orth _).idempotent (pinch_orth _).hermitian
    (pinch_transparent (triangleDataOfLift L hdiag) (liftAtoms L frt)
      (endRailCoefficients_of_lift L hdiag scale frt (liftCodeModel L frt))
      (transpose_mem_code (liftCodeModel L frt)))

end Lift

end SymPlGH.Evaluation.Ordinary
