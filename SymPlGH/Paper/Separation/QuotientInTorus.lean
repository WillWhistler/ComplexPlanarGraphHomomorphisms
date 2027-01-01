module

public import SymPlGH.Paper.BitVectors.SampleGrid
public import SymPlGH.Paper.IsingTorus.Torus

/-!
# Lemma 22.6: the quotient by the top part lies in the torus

Let the block `B` (reduced, zero-free, with invertible quotient) not be `#P`-hard, let
`z ↦ Π(z)` be a monomial parametrisation of its Ising torus, `B(z)` the block deformed along it
(`dressedLaurentFamily`), and `U`, `z₀`, `P`, `P'` as in Lemma 22.4 (`FixedTopProjections`).

* `zpow_sum_of_units`, `torusCharacter_monomialTable`: a character of a table of Laurent
  monomials is a Laurent monomial.
* `map_mem_isingTorus`, `const_mem_isingTorus`: the torus is carried along field maps and
  contains the constant tables.
* `quotientInTorus`: Lemma 22.6. The entrywise quotient `B(z₀) / P B(z₀)` is a point of the
  complex Ising torus; for every scalar function `c` with `P B(z) = c(z) P B(z₀)` (Lemma 22.5),
  `B(z) / P B(z)` is a point of the torus wherever `c(z) ≠ 0`; and for every frame of bit
  vectors of Lemma 21.3 there is a sample `z*` of `U` with `c(z*) ≠ 0` at which every parameter
  `η_j` of `B(z*) / P B(z*)` differs from `1` and from `-1`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.TwoSorted
open SymPlGH.TwoSorted.TwinPhaseCompletionData
open PlanarHom.Boolean (Cube)
open SymPlGH SymPlGH.Core SymPlGH.Bridge
open scoped Classical Matrix BigOperators

section Characters

theorem zpow_sum_of_units {I G : Type*} [Fintype I] [CommGroup G] (u : G) (k : I → ℤ) :
    u ^ (∑ p, k p) = ∏ p, u ^ k p := by
  induction (Finset.univ : Finset I) using Finset.induction_on with
  | empty => simp
  | @insert i S missing ih =>
      rw [Finset.prod_insert missing, Finset.sum_insert missing, zpow_add, ih]

/-- A character of a table of Laurent monomials is a Laurent monomial. -/
theorem torusCharacter_monomialTable {I T G : Type*} [Fintype I] [Fintype T] [CommGroup G]
    (γ : I → ℤ) (u : T → G) (E : I → T → ℤ) :
    torusCharacter γ (fun p => ∏ t, u t ^ E p t) = ∏ t, u t ^ (∑ p, γ p * E p t) := by
  change (∏ p, (∏ t, u t ^ E p t) ^ γ p) = _
  simp_rw [← Finset.prod_zpow, ← zpow_mul]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [zpow_sum_of_units]
  exact Finset.prod_congr rfl fun p _ => by rw [mul_comm]

end Characters

variable {F : ExactFieldPresentation} {l r q : ℕ} (D : TwinPhaseCompletionData F l r q q)
local notation "Dom" => crossDomains l r

/-- A field map carries the Ising torus over one field into the Ising torus over the other. -/
theorem map_mem_isingTorus {s t : Fin 2} {K L : Type*} [Field K] [Field L] (φ : K →+* L)
    {N : Dom s × Dom t → Kˣ} (h : N ∈ isingTorus D s t K) :
    (fun p => Units.map φ.toMonoidHom (N p)) ∈ isingTorus D s t L := by
  intro γ hγ
  have one : torusCharacter γ N = 1 := h γ hγ
  change (∏ p, (Units.map φ.toMonoidHom (N p)) ^ γ p) = 1
  simp_rw [← map_zpow, ← map_prod]
  change Units.map φ.toMonoidHom (torusCharacter γ N) = 1
  rw [one, map_one]

/-- The constant tables with a nonzero value lie in the Ising torus. -/
theorem const_mem_isingTorus {s t : Fin 2} {K : Type*} [Field K] (a : Kˣ) :
    (fun _ : Dom s × Dom t => a) ∈ isingTorus D s t K := by
  intro γ hγ
  change (∏ p, a ^ γ p) = 1
  rw [← zpow_sum_of_units, hγ.1, zpow_zero]

variable {T : Type} [Fintype T]

/-- A table of complex Laurent monomials, read on the two shores. -/
def complexMonomialTable (exponent : Fin l → Fin r → T → ℤ) (z : T → ℂ) (live : ∀ t, z t ≠ 0) :
    Dom 0 × Dom 1 → ℂˣ := fun p =>
  ∏ t, Units.mk0 (z t) (live t) ^
    exponent ((leftDomainEquiv l r).symm p.1) ((rightDomainEquiv l r).symm p.2) t

/-- If every algebraic point of a monomial family satisfies the relations, the exponents of
each coordinate are killed by every relation. -/
theorem relation_exponentSum_eq_zero (exponent : Fin l → Fin r → T → ℤ)
    (legal : ∀ z : T → Qbarˣ, D.RespectsActualCrossRelations (laurentDresser exponent z))
    {γ : Dom 0 × Dom 1 → ℤ} (hγ : γ ∈ isingRelationLattice D 0 1) (t : T) :
    ∑ p, γ p * exponent ((leftDomainEquiv l r).symm p.1) ((rightDomainEquiv l r).symm p.2) t = 0 := by
  let two : Qbarˣ := Units.mk0 2 two_ne_zero
  let w : T → Qbarˣ := Pi.mulSingle t two
  have one := legal w γ hγ.2
  have read : laurentDresser exponent w = fun p => ∏ t', w t' ^
      exponent ((leftDomainEquiv l r).symm p.1) ((rightDomainEquiv l r).symm p.2) t' := rfl
  rw [read, torusCharacter_monomialTable, Finset.prod_eq_single t (fun t' _ ne => by
    simp only [w, Pi.mulSingle_eq_of_ne ne, one_zpow]) (fun h => absurd (Finset.mem_univ t) h)] at one
  simp only [w, Pi.mulSingle_eq_same] at one
  set k := ∑ p, γ p * exponent ((leftDomainEquiv l r).symm p.1) ((rightDomainEquiv l r).symm p.2) t
  have inQbar : ((2 : ℚ) : Qbar) ^ k = 1 := by
    have h := congrArg Units.val one
    rw [Units.val_zpow_eq_zpow_val, Units.val_one] at h
    simpa [two] using h
  have inQ : (2 : ℚ) ^ k = 1 := by
    apply (algebraMap ℚ Qbar).injective
    rw [map_zpow₀, map_one]
    simpa using inQbar
  exact (zpow_eq_one_iff_right₀ (by norm_num) (by norm_num)).mp inQ

/-- The complex points of a monomial family whose algebraic points satisfy the relations lie
in the complex Ising torus. -/
theorem complexMonomialTable_mem_isingTorus (exponent : Fin l → Fin r → T → ℤ)
    (legal : ∀ z : T → Qbarˣ, D.RespectsActualCrossRelations (laurentDresser exponent z))
    (z : T → ℂ) (live : ∀ t, z t ≠ 0) :
    complexMonomialTable exponent z live ∈ isingTorus D 0 1 ℂ := by
  intro γ hγ
  unfold complexMonomialTable
  rw [torusCharacter_monomialTable]
  exact Finset.prod_eq_one fun t _ => by
    rw [relation_exponentSum_eq_zero D exponent legal hγ t, zpow_zero]

theorem complexMonomialTable_apply (exponent : Fin l → Fin r → T → ℤ) (z : T → ℂ)
    (live : ∀ t, z t ≠ 0) (i : Fin l) (j : Fin r) :
    (complexMonomialTable exponent z live (leftDomainEquiv l r i, rightDomainEquiv l r j) : ℂ) =
      ∏ t, z t ^ exponent i j t := by
  unfold complexMonomialTable
  simp only [Equiv.symm_apply_apply, Units.coe_prod, Units.val_zpow_eq_zpow_val, Units.val_mk0]

theorem cubeCoordinateProduct_self {K : Type} [CommMonoid K] {d : ℕ} (η : Fin d → K)
    (s : Cube d) : cubeCoordinateProduct η s s = 1 := by
  simp [cubeCoordinateProduct]

theorem cubeCoordinateProduct_flip {K : Type} [CommMonoid K] {d : ℕ} (η : Fin d → K)
    (s : Cube d) (h : Fin d) :
    cubeCoordinateProduct η (Function.update s h (!s h)) s = η h := by
  unfold cubeCoordinateProduct
  rw [Finset.prod_eq_single h]
  · simp
  · intro j _ ne
    simp [Function.update_of_ne ne]
  · intro absent
    exact absurd (Finset.mem_univ h) absent

/-- A nonempty open set of tuples contains a sample with nonzero coordinates at which finitely
many nonconstant Laurent monomials, times nonzero constants, have squares different from `1`. -/
theorem exists_sample_square_ne_one {U : Set (T → ℂ)} (openU : IsOpen U) {z₀ : T → ℂ}
    (inside : z₀ ∈ U) {H : Type} [Fintype H] (κ : H → ℂ) (κLive : ∀ h, κ h ≠ 0)
    (a : H → T → ℤ) (nonconstant : ∀ h, a h ≠ 0) :
    ∃ z ∈ U, IsGaussianRationalPoint z ∧ (∀ t, z t ≠ 0) ∧
      ∀ h, (κ h * ∏ t, z t ^ a h t) ^ 2 ≠ 1 := by
  obtain ⟨re, im, reInfinite, imInfinite, reRat, imRat, reNonzero, box⟩ :=
    exists_rationalComplexBox_of_isOpen openU inside
  let v (t : T) : ℝ := (imInfinite t).nonempty.some
  have hv (t : T) : v t ∈ im t := (imInfinite t).nonempty.some_mem
  let side (t : T) : Set ℂ := (fun u : ℝ => (u : ℂ) + Complex.I * (v t : ℂ)) '' re t
  have sideInfinite (t : T) : (side t).Infinite := by
    refine (reInfinite t).image fun u _ u' _ eq => ?_
    have h : (u : ℂ) = (u' : ℂ) := add_right_cancel eq
    exact Complex.ofReal_injective h
  let pos (h : H) : T →₀ ℕ := Finsupp.equivFunOnFinite.symm fun t => (2 * a h t).toNat
  let neg (h : H) : T →₀ ℕ := Finsupp.equivFunOnFinite.symm fun t => (-(2 * a h t)).toNat
  let p (h : H) : MvPolynomial T ℂ :=
    MvPolynomial.C (κ h ^ 2) * MvPolynomial.monomial (pos h) 1 - MvPolynomial.monomial (neg h) 1
  have evalMonomial (s : T →₀ ℕ) (z : T → ℂ) :
      MvPolynomial.eval z (MvPolynomial.monomial s 1) = ∏ t, z t ^ s t := by
    rw [MvPolynomial.eval_monomial, one_mul, Finsupp.prod_fintype]
    intro t
    exact pow_zero _
  have evalP (h : H) (z : T → ℂ) (live : ∀ t, z t ≠ 0) (one : (κ h * ∏ t, z t ^ a h t) ^ 2 = 1) :
      MvPolynomial.eval z (p h) = 0 := by
    simp only [p, map_sub, map_mul, MvPolynomial.eval_C, evalMonomial]
    have split (t : T) : z t ^ (2 * a h t) =
        z t ^ (pos h t) / z t ^ (neg h t) := by
      simp only [pos, neg, Finsupp.coe_equivFunOnFinite_symm]
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (live t), Int.toNat_sub_toNat_neg]
    have negLive : ∏ t, z t ^ (neg h t) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun t _ => pow_ne_zero _ (live t)
    have square : (κ h * ∏ t, z t ^ a h t) ^ 2 =
        κ h ^ 2 * ((∏ t, z t ^ (pos h t)) / ∏ t, z t ^ (neg h t)) := by
      rw [mul_pow, ← Finset.prod_div_distrib, ← Finset.prod_pow]
      congr 1
      refine Finset.prod_congr rfl fun t _ => ?_
      rw [← split t, ← zpow_natCast, ← zpow_mul, mul_comm]
      rfl
    rw [square, mul_div_assoc', div_eq_one_iff_eq negLive] at one
    rw [one, sub_self]
  have pLive (h : H) : p h ≠ 0 := by
    intro zero
    have coefficient := congrArg (fun f : MvPolynomial T ℂ => f.coeff (pos h)) zero
    obtain ⟨t, ht⟩ := Function.ne_iff.mp (nonconstant h)
    have differ : neg h ≠ pos h := by
      intro same
      have := congrArg (fun s : T →₀ ℕ => s t) same
      simp only [pos, neg, Finsupp.coe_equivFunOnFinite_symm] at this
      have : a h t = 0 := by omega
      exact ht this
    simp only [p, MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial,
      differ, differ.symm, ↓reduceIte, mul_one, sub_zero] at coefficient
    exact pow_ne_zero 2 (κLive h) (by simpa using coefficient)
  have productLive : (∏ h, p h) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun h _ => pLive h
  by_contra none
  push Not at none
  apply productLive
  apply MvPolynomial.funext_set side sideInfinite
  intro x hx
  have pick (t : T) : ∃ u ∈ re t, (u : ℂ) + Complex.I * (v t : ℂ) = x t := hx t (Set.mem_univ t)
  choose u hu read using pick
  have xRead : x = fun t => (u t : ℂ) + Complex.I * (v t : ℂ) := funext fun t => (read t).symm
  have xU : x ∈ U := xRead ▸ box u v hu hv
  have xSample : IsGaussianRationalPoint x := xRead ▸
    isGaussianRationalPoint_of_rational (fun t => reRat t (hu t)) (fun t => imRat t (hv t))
  have xLive (t : T) : x t ≠ 0 := by
    intro zero
    have reZero : (x t).re = 0 := by rw [zero, Complex.zero_re]
    rw [← read t] at reZero
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul, one_mul, sub_self, add_zero] at reZero
    exact reNonzero t (reZero ▸ hu t)
  obtain ⟨h, one⟩ := none x xU xSample xLive
  rw [map_zero, map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ h) (evalP h x xLive one)

private theorem numberedQbarTopProjection''
    {X X' I J : Type} [Fintype X] [Fintype X']
    (H : Matrix X X Qbar) (e : X' ≃ X)
    (C : GramComponentPhaseChart (H.map qbarComplexEmbedding) I)
    {G : Matrix X' X' ℂ} (C' : GramComponentPhaseChart G J)
    (numbered : (H.map qbarComplexEmbedding).submatrix e e = G) :
    ((qbarGramTopProjection H).map qbarComplexEmbedding).submatrix e e =
      C'.componentTopProjection := by
  let reindexed : GramComponentPhaseChart G I := numbered ▸ C.reindex e
  have read : reindexed.componentTopProjection = C.componentTopProjection.submatrix e e :=
    C.reindex_topProjection e numbered
  rw [← C.componentTopProjection_eq_qbar H, ← read]
  exact reindexed.componentTopProjection_eq_of_support_phase C' (fun _ _ => Iff.rfl)
    (fun _ _ _ => rfl)

private theorem chartTop' {m : ℕ} {Y : Type} [Fintype Y] [Nonempty Y] {H : Matrix Y Y ℂ}
    (C : GramComponentPhaseChart H (Fin m)) : IsTopEigenprojection H C.componentTopProjection := by
  rw [← chartTopMatrix_eq]
  exact isTopEigenprojection_chartTopMatrix C

set_option backward.isDefEq.respectTransparency false in
/-- At every sample of `U` the top part `P B(z)` has no zero entry. -/
theorem fixedTopProjections_topPart_ne_zero [Nonempty (Fin l)] [Nonempty (Fin r)]
    (exponent : Fin l → Fin r → T → ℤ)
    (legal : ∀ z : T → Qbarˣ, D.RespectsActualCrossRelations (laurentDresser exponent z))
    (reduced : D.HasReducedCore) (zeroFree : ∀ i j, D.core i j ≠ 0)
    (invertible : IsUnit (Matrix.of (fun i j => F.complexEmbedding (D.core i j))))
    (notHard : ¬ IsTuringHard D.originalPresentation.symmetricBlockPresentation)
    {avoid : MvPolynomial T ℂ} (X : FixedTopProjections (D.dressedLaurentFamily exponent) avoid)
    {z : T → ℂ} (inside : z ∈ X.U) (sample : IsGaussianRationalPoint z) (i : Fin l) (j : Fin r) :
    (X.left * D.dressedLaurentFamily exponent z) i j ≠ 0 := by
  obtain ⟨w, rfl⟩ := exists_qbarPoint_of_isGaussianRationalPoint sample (X.live _ inside)
  obtain ⟨_, _, L, _, _, _, live, _⟩ :=
    exists_dressedLaurentCharts D exponent legal reduced zeroFree invertible notHard w
  have same : L.componentTopProjection = X.left := (chartTop' L).unique (X.leftTop _ inside sample)
  rw [← same]
  exact live i j

set_option backward.isDefEq.respectTransparency false in
/-- **Lemma 22.6 (the quotient by the top part lies in the torus).** Let the reduced zero-free
block with invertible quotient not be `#P`-hard, let `z ↦ Π(z)` be a monomial parametrisation
of the tables satisfying its saturated relations, `B(z)` the block deformed along it, and
`U`, `z₀`, `P` the data of Lemma 22.4 for `B(z)`. Then the entrywise quotient
`B(z₀) / P B(z₀)` is a point of the complex Ising torus. For every scalar function `c` with
`P B(z) = c(z) P B(z₀)` at every `z` with nonzero coordinates (Lemma 22.5), `B(z) / P B(z)` is a
point of the torus wherever `c(z) ≠ 0`. And for every frame of bit vectors of Lemma 21.3
there is a sample `z*` of `U` with `c(z*) ≠ 0` at which, in every expression
`B(z*) / P B(z*) = κ ∏_j η_j ^ [s_j(x) ≠ s'_j(y)]` in these bit vectors, every parameter `η_j`
differs from `1` and from `-1`. -/
theorem quotientInTorus_core [Nonempty (Fin l)] [Nonempty (Fin r)]
    (exponent : Fin l → Fin r → T → ℤ)
    (complete : ∀ N : Dom 0 × Dom 1 → Qbarˣ, D.RespectsActualCrossRelations N ↔
      ∃ z : T → Qbarˣ, N = laurentDresser exponent z)
    (reduced : D.HasReducedCore) (zeroFree : ∀ i j, D.core i j ≠ 0)
    (invertible : IsUnit (Matrix.of (fun i j => F.complexEmbedding (D.core i j))))
    (notHard : ¬ IsTuringHard D.originalPresentation.symmetricBlockPresentation)
    {avoid : MvPolynomial T ℂ} (X : FixedTopProjections (D.dressedLaurentFamily exponent) avoid) :
    (∃ Q ∈ isingTorus D 0 1 ℂ, ∀ i j, (Q (leftDomainEquiv l r i, rightDomainEquiv l r j) : ℂ) =
        D.dressedLaurentFamily exponent X.z₀ i j /
          (X.left * D.dressedLaurentFamily exponent X.z₀) i j) ∧
    ∀ c : (T → ℂ) → ℂ, (∀ z : T → ℂ, (∀ t, z t ≠ 0) →
        X.left * D.dressedLaurentFamily exponent z =
          c z • (X.left * D.dressedLaurentFamily exponent X.z₀)) →
      (∀ z : T → ℂ, (∀ t, z t ≠ 0) → c z ≠ 0 →
        ∃ Q ∈ isingTorus D 0 1 ℂ, ∀ i j, (Q (leftDomainEquiv l r i, rightDomainEquiv l r j) : ℂ) =
          D.dressedLaurentFamily exponent z i j / (X.left * D.dressedLaurentFamily exponent z) i j) ∧
      ∀ G : D.DressedCoreGridFrame, ∃ zs ∈ X.U, IsGaussianRationalPoint zs ∧ c zs ≠ 0 ∧
        ∀ (κ : ℂ) (η : Fin G.dimension → ℂ),
          (∀ i j, D.dressedLaurentFamily exponent zs i j /
              (X.left * D.dressedLaurentFamily exponent zs) i j =
            κ * cubeCoordinateProduct η (G.leftClass (D.quotientClass (leftDomainEquiv l r i).val)).2
              (G.rightClass (D.quotientClass (rightDomainEquiv l r j).val)).2) →
          ∀ h, η h ≠ 1 ∧ η h ≠ -1 := by
  let e := leftDomainEquiv l r
  let f := rightDomainEquiv l r
  let emb := qbarComplexEmbedding
  let A := D.dressedLaurentFamily exponent
  let _ : Nonempty (Dom 0) := ⟨e (Classical.choice inferInstance)⟩
  let _ : Nonempty (Dom 1) := ⟨f (Classical.choice inferInstance)⟩
  have legal (z : T → Qbarˣ) : D.RespectsActualCrossRelations (laurentDresser exponent z) :=
    (complete _).mpr ⟨z, rfl⟩
  obtain ⟨seed, base, target, generic, saturated, baseRead, quotientRead, -, reads⟩ :=
    exists_sampleTopQuotient D exponent legal reduced zeroFree invertible notHard X
  let N := laurentDresser exponent seed
  let H := D.dressedCrossTable N * exactCrossAdjoint (D.dressedCrossTable N)
  let P := qbarGramTopProjection H
  have hA0 : A X.z₀ = D.numberedDressedMatrix N := by
    rw [← generic]
    exact D.dressedLaurentFamily_exact exponent seed
  obtain ⟨_, _, L, _, -, -, -, -⟩ :=
    D.exists_numberedDressedCharts N (legal seed) reduced zeroFree invertible notHard
  have leftTop := X.leftTop _ X.mem X.sample
  change IsTopEigenprojection (A X.z₀ * (A X.z₀)ᴴ) X.left at leftTop
  rw [hA0] at leftTop
  have Lsame : L.componentTopProjection = X.left := (chartTop' L).unique leftTop
  obtain ⟨C, -, -, physical, -⟩ :=
    D.exists_dressedGramPhysicalChart_core N (legal seed) reduced zeroFree notHard false
  change GramComponentPhaseChart (H.map qbarComplexEmbedding) (Fin C.count) at physical
  have leftRead : (P.map emb).submatrix e e = X.left := by
    rw [← Lsame]
    exact numberedQbarTopProjection'' H e physical L (D.numberedDressedLeftGram_eq N)
  have readLeft (Y : Matrix (Dom 0) (Dom 1) Qbar) :
      ((P * Y).map emb).submatrix e f = X.left * (Y.map emb).submatrix e f := by
    rw [Matrix.map_mul, ← Matrix.submatrix_mul_equiv _ _ e e f, leftRead]
  obtain ⟨a₀, scalar⟩ := (reads seed).2
  -- the block, the top part at `z₀`, and the monomials, entry by entry
  let nat (i : Fin l) (j : Fin r) : ℂ := emb (F.intoQbar (D.nativeTable (e i).val (f j).val))
  have Aentry (z : T → ℂ) (i : Fin l) (j : Fin r) :
      A z i j = nat i j * ∏ t, z t ^ exponent i j t := by
    simp [A, nat, emb, e, f, dressedLaurentFamily, finiteLaurentRowTable, numberedDressedMatrix,
      dressedCrossTable]
  have topAt (i : Fin l) (j : Fin r) :
      (X.left * A X.z₀) i j = emb a₀ * emb (base (e i, f j)) := by
    have h : ((P * D.dressedCrossTable N).map emb).submatrix e f i j =
        ((a₀ • (P * D.dressedCrossTable 1)).map emb).submatrix e f i j := by rw [scalar]
    rw [readLeft] at h
    rw [hA0]
    change (X.left * ((D.dressedCrossTable N).map emb).submatrix e f) i j = _
    rw [h]
    simp only [Matrix.submatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
    rw [← baseRead (e i, f j)]
  have topLive (i : Fin l) (j : Fin r) : (X.left * A X.z₀) i j ≠ 0 :=
    fixedTopProjections_topPart_ne_zero D exponent legal reduced zeroFree invertible notHard X
      X.mem X.sample i j
  have a₀Live : emb a₀ ≠ 0 := by
    have h := topLive (Classical.choice inferInstance) (Classical.choice inferInstance)
    rw [topAt] at h
    exact left_ne_zero_of_mul h
  have baseLive (p : Dom 0 × Dom 1) : emb (base p : Qbar) ≠ 0 :=
    (map_ne_zero emb).mpr (base p).ne_zero
  have targetAt (i : Fin l) (j : Fin r) :
      emb (target (e i, f j) : Qbar) = nat i j / emb (base (e i, f j)) := by
    rw [quotientRead (e i, f j), map_div₀]
    simp [nat, emb, dressedCrossTable]
  have live₀ := X.live _ X.mem
  let Q₀ : Dom 0 × Dom 1 → ℂˣ := (fun _ => Units.mk0 (emb a₀) a₀Live)⁻¹ *
    (fun p => Units.map emb.toMonoidHom (target p)) * complexMonomialTable exponent X.z₀ live₀
  have Q₀mem : Q₀ ∈ isingTorus D 0 1 ℂ :=
    Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ (const_mem_isingTorus D _))
      (map_mem_isingTorus D emb (mem_isingTorus_of_respectsActualCrossRelations D saturated)))
      (complexMonomialTable_mem_isingTorus D exponent legal _ live₀)
  have Q₀read (i : Fin l) (j : Fin r) :
      (Q₀ (e i, f j) : ℂ) = nat i j * (∏ t, X.z₀ t ^ exponent i j t) / (X.left * A X.z₀) i j := by
    simp only [Q₀, Pi.mul_apply, Pi.inv_apply, Units.val_mul, Units.val_inv_eq_inv_val,
      Units.val_mk0, e, f, complexMonomialTable_apply]
    change (emb a₀)⁻¹ * emb (target (e i, f j) : Qbar) * _ = _
    rw [targetAt, topAt]
    have := baseLive (e i, f j)
    field_simp
  refine ⟨⟨Q₀, Q₀mem, fun i j => ?_⟩, fun c line => ?_⟩
  · change _ = A X.z₀ i j / (X.left * A X.z₀) i j
    rw [Q₀read, Aentry]
  have quotRead (z : T → ℂ) (live : ∀ t, z t ≠ 0) (i : Fin l) (j : Fin r) :
      A z i j / (X.left * A z) i j =
        nat i j * (∏ t, z t ^ exponent i j t) / (c z * (X.left * A X.z₀) i j) := by
    rw [Aentry, line z live, Matrix.smul_apply, smul_eq_mul]
  have natLive (i : Fin l) (j : Fin r) : nat i j ≠ 0 := by
    intro zero
    have h := (Q₀ (e i, f j)).ne_zero
    rw [Q₀read, zero, zero_mul, zero_div] at h
    exact h rfl
  have monoLive (z : T → ℂ) (live : ∀ t, z t ≠ 0) (i : Fin l) (j : Fin r) :
      (∏ t, z t ^ exponent i j t) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun t _ => zpow_ne_zero _ (live t)
  refine ⟨fun z live cLive => ?_, fun G => ?_⟩
  · let Qz : Dom 0 × Dom 1 → ℂˣ := Q₀ * complexMonomialTable exponent z live *
      (complexMonomialTable exponent X.z₀ live₀)⁻¹ * (fun _ => Units.mk0 (c z) cLive)⁻¹
    refine ⟨Qz, ?_, fun i j => ?_⟩
    · exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ Q₀mem
        (complexMonomialTable_mem_isingTorus D exponent legal _ live))
        (Subgroup.inv_mem _ (complexMonomialTable_mem_isingTorus D exponent legal _ live₀)))
        (Subgroup.inv_mem _ (const_mem_isingTorus D _))
    · simp only [Qz, Pi.mul_apply, Pi.inv_apply, Units.val_mul, Units.val_inv_eq_inv_val,
        Units.val_mk0]
      change (Q₀ (e i, f j) : ℂ) * (complexMonomialTable exponent z live (e i, f j) : ℂ) *
        (complexMonomialTable exponent X.z₀ live₀ (e i, f j) : ℂ)⁻¹ * (c z)⁻¹ =
          A z i j / (X.left * A z) i j
      simp only [e, f, complexMonomialTable_apply]
      rw [Q₀read, quotRead z live]
      have := monoLive X.z₀ live₀ i j
      have := topLive i j
      field_simp
  -- the parameters in the frame `G`
  let lb (i : Fin l) := (G.leftClass (D.quotientClass (e i).val)).2
  let rb (j : Fin r) := (G.rightClass (D.quotientClass (f j).val)).2
  have leftOnto (s : Cube G.dimension) : ∃ i : Fin l, lb i = s := by
    let k := G.leftClass.symm ((G.leftClass (D.quotientClass (e (Classical.choice inferInstance)).val)).1, s)
    obtain ⟨x, hx⟩ := D.quotientClass_surjective reduced 0 k
    refine ⟨e.symm x, ?_⟩
    change (G.leftClass (D.quotientClass (e (e.symm x)).val)).2 = s
    rw [Equiv.apply_symm_apply]
    rw [show D.quotientClass x.val = k from hx]
    simp [k]
  let j₀ : Fin r := Classical.choice inferInstance
  let s₀ := rb j₀
  obtain ⟨i₀, hi₀⟩ := leftOnto s₀
  choose ih hih using fun h : Fin G.dimension => leftOnto (Function.update s₀ h (!s₀ h))
  let a (h : Fin G.dimension) (t : T) : ℤ := exponent (ih h) j₀ t - exponent i₀ j₀ t
  have nonconstant (h : Fin G.dimension) : a h ≠ 0 := by
    intro zero
    obtain ⟨w, hw⟩ := (complete G.quotient).mp G.quotientRelations
    have q₁ := G.quotientGrid (e (ih h)) (f j₀)
    have q₀ := G.quotientGrid (e i₀) (f j₀)
    change _ = _ * cubeCoordinateProduct _ (lb (ih h)) (rb j₀) at q₁
    change _ = _ * cubeCoordinateProduct _ (lb i₀) (rb j₀) at q₀
    rw [hih, cubeCoordinateProduct_flip] at q₁
    rw [hi₀, cubeCoordinateProduct_self, mul_one] at q₀
    have same : G.quotient (e (ih h), f j₀) = G.quotient (e i₀, f j₀) := by
      rw [hw]
      unfold laurentDresser
      simp only [e, f, Equiv.symm_apply_apply]
      refine Finset.prod_congr rfl fun t _ => ?_
      have ht := congrFun zero t
      simp only [a, Pi.zero_apply, sub_eq_zero] at ht
      rw [ht]
    rw [same, q₀] at q₁
    have one : (G.parameter h : Qbar) = 1 := by
      have scaleLive := G.scale.ne_zero
      have := q₁.symm
      rw [mul_eq_left₀ scaleLive] at this
      exact this
    exact G.strict h (by rw [one, one_pow])
  let κ (h : Fin G.dimension) : ℂ :=
    nat (ih h) j₀ / nat i₀ j₀ * ((X.left * A X.z₀) i₀ j₀ / (X.left * A X.z₀) (ih h) j₀)
  have κLive (h : Fin G.dimension) : κ h ≠ 0 :=
    mul_ne_zero (div_ne_zero (natLive _ _) (natLive _ _)) (div_ne_zero (topLive _ _) (topLive _ _))
  obtain ⟨zs, inside, sample, zsLive, square⟩ :=
    exists_sample_square_ne_one X.isOpen X.mem κ κLive a nonconstant
  have cLive : c zs ≠ 0 := by
    intro zero
    have h := fixedTopProjections_topPart_ne_zero D exponent legal reduced zeroFree invertible
      notHard X inside sample i₀ j₀
    rw [line zs zsLive, zero, zero_smul] at h
    exact h rfl
  refine ⟨zs, inside, sample, cLive, fun κ' η shape h => ?_⟩
  have s₁ := shape (ih h) j₀
  have s₀' := shape i₀ j₀
  change _ = κ' * cubeCoordinateProduct η (lb (ih h)) (rb j₀) at s₁
  change _ = κ' * cubeCoordinateProduct η (lb i₀) (rb j₀) at s₀'
  rw [hih, cubeCoordinateProduct_flip] at s₁
  rw [hi₀, cubeCoordinateProduct_self, mul_one] at s₀'
  rw [quotRead zs zsLive] at s₁ s₀'
  have mono : (∏ t, zs t ^ exponent (ih h) j₀ t) =
      (∏ t, zs t ^ a h t) * ∏ t, zs t ^ exponent i₀ j₀ t := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [← zpow_add₀ (zsLive t)]
    simp only [a, sub_add_cancel]
  have ηRead : η h = κ h * ∏ t, zs t ^ a h t := by
    have κ'Live : κ' ≠ 0 := by
      intro zero
      rw [zero] at s₀'
      have := monoLive zs zsLive i₀ j₀
      have := topLive i₀ j₀
      have := natLive i₀ j₀
      have : nat i₀ j₀ * (∏ t, zs t ^ exponent i₀ j₀ t) / (c zs * (X.left * A X.z₀) i₀ j₀) ≠ 0 := by
        positivity
      exact this s₀'
    have := monoLive zs zsLive i₀ j₀
    have := topLive i₀ j₀
    have := topLive (ih h) j₀
    have := natLive i₀ j₀
    rw [mono] at s₁
    rw [← s₀'] at s₁
    simp only [κ]
    field_simp at s₁ ⊢
    linear_combination (-1 : ℂ) * s₁
  constructor
  · intro one
    apply square h
    rw [← ηRead, one, one_pow]
  · intro one
    apply square h
    rw [← ηRead, one]
    norm_num

end SymPlGH.Paper
