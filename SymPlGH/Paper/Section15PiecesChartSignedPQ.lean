module

public import SymPlGH.Algebra.SuperStar.MatrixChartParity

/-!
# A graded-simple standard algebra of dimension `r²` read as `End(ℂ^{p|q})`

Lemma 15.72(ii) (in the signed coordinates at `e` the algebra of a cut piece is `End(S)`, `S = ℂ^{p|q}`,
`p + q = r`; the closure of an operator is the trace of its matrix). For a graded-simple finite `*`-superalgebra `A`
with the standard trace and `dim A = r²`, `r > 0`:

* `pqPar p q`, `pqGrading p q`: the parities of `ℂ^{p|q}` (the first `p` vectors even) and the grading
  `J = diag(1_p, -1_q)`;
* `PQChart A p q`: **a unitary chart of `A` as `End(ℂ^{p|q})`**: a linear isomorphism `Φ` from the matrices of
  `ℂ^{p|q}` onto the coordinates of `A` carrying the matrix product, the adjoint, the identity and `X ↦ J X J` to the
  product, the star, the unit and the parity of `A`, and the trace form `tr(X^* Y)` to the inner product;
* `exists_pqChart`: **such a chart exists, with `p + q = r`** (`exists_matrixChart`: the queer type has the dimension
  `2 k²`, which is not a square);
* `PQChart.trace_functional`: **a trace on `A` is a multiple of the matrix trace**, `r f(Φ X) = f(1) tr X`;
* `exists_fiber_equiv`: two parity functions on sets of one size with the same sum of signs differ by a bijection;
* `exists_pqChart_ab`: **the split of the coordinates**: when the parity of `A` is diagonal for the parities `par` of
  an index set `S ≃ Fin (dim A)`, there is a bijection `S ≃ Sp × Sp` with `Sp = Fin p ⊕ Fin q`, adding the parities
  (`End(ℂ^{p|q}) = S ⊗ Sᵛ`: the even part has dimension `p² + q²`, the odd part `2pq`), together with a chart.

Paper: Lemma 15.72(ii) (\[Joz88, Theorem (2.6)\], \[Wal64\]; `r²` is not twice a square; the closures are traces).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.Algebra.SuperStar SymPlGH.Algebra.Super FinSuperStarAlgebra

/-! ### The super space `ℂ^{p|q}` -/

/-- **The parities of `ℂ^{p|q}`**: the first `p` basis vectors are even, the last `q` odd. -/
def pqPar (p q : ℕ) : Fin p ⊕ Fin q → ZMod 2 := Sum.elim (fun _ => 0) (fun _ => 1)

/-- **The grading `J = diag(1_p, -1_q)` of `ℂ^{p|q}`.** -/
abbrev pqGrading (p q : ℕ) : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ := gradingOp (pqPar p q)

/-- The sign of a parity is `2 [par = 0] - 1`. -/
theorem sgn_eq_two_ind_sub_one (c : ZMod 2) : sgn c = 2 * (if c = 0 then (1 : ℂ) else 0) - 1 := by
  rcases zmod2_cases c with rfl | rfl
  · simp [sgn]; norm_num
  · simp [sgn, show (1 : ZMod 2) ≠ 0 by decide]

/-- The sum of the signs of a parity function is twice the number of even points minus the number of points. -/
theorem sum_sgn_eq_card {S : Type} [Fintype S] (f : S → ZMod 2) :
    ∑ s, sgn (f s) = 2 * (Fintype.card {s // f s = 0} : ℂ) - Fintype.card S := by
  simp only [sgn_eq_two_ind_sub_one, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one, Fintype.card_subtype, Finset.sum_boole]

/-- **Two parity functions on sets of one size with the same sum of signs differ by a bijection.** -/
theorem exists_fiber_equiv {S T : Type} [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]
    (f : S → ZMod 2) (g : T → ZMod 2) (hc : Fintype.card S = Fintype.card T)
    (hs : ∑ s, sgn (f s) = ∑ t, sgn (g t)) : ∃ e : S ≃ T, ∀ s, g (e s) = f s := by
  rw [sum_sgn_eq_card, sum_sgn_eq_card, hc] at hs
  have h0 : Fintype.card {s // f s = 0} = Fintype.card {t // g t = 0} := by
    have : (Fintype.card {s // f s = 0} : ℂ) = Fintype.card {t // g t = 0} := by
      have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
      have := congrArg (· + (Fintype.card T : ℂ)) hs
      simp only [sub_add_cancel] at this
      exact mul_left_cancel₀ h2 this
    exact_mod_cast this
  have hone : ∀ {U : Type} [Fintype U] [DecidableEq U] (h : U → ZMod 2),
      Fintype.card {u // h u = 1} = Fintype.card U - Fintype.card {u // h u = 0} := by
    intro U _ _ h
    have e : {u // h u = 1} ≃ {u // ¬ h u = 0} := Equiv.subtypeEquivRight fun u => by
      rcases zmod2_cases (h u) with h' | h' <;> simp [h']
    rw [Fintype.card_congr e, Fintype.card_subtype_compl]
  have hcf : ∀ c : ZMod 2, Fintype.card {s // f s = c} = Fintype.card {t // g t = c} := by
    intro c
    rcases zmod2_cases c with rfl | rfl
    · exact h0
    · rw [hone, hone, h0, hc]
  exact ⟨Equiv.ofFiberEquiv (f := f) (g := g) fun c => Fintype.equivOfCardEq (hcf c),
    fun s => Equiv.ofFiberEquiv_map _ s⟩

/-- A parity function on `Fin s` is the parity of `ℂ^{p|q}` through a bijection, `p` and `q` the numbers of even and
odd points. -/
theorem exists_pq_equiv {s : ℕ} (par : Fin s → ZMod 2) :
    ∃ p q : ℕ, p + q = s ∧ ∃ e : Fin s ≃ Fin p ⊕ Fin q, ∀ i, pqPar p q (e i) = par i := by
  let e : Fin s ≃ Fin (Fintype.card {i // par i = 0}) ⊕ Fin (Fintype.card {i // ¬ par i = 0}) :=
    (Equiv.sumCompl fun i => par i = 0).symm.trans (Equiv.sumCongr (Fintype.equivFin _) (Fintype.equivFin _))
  refine ⟨_, _, ?_, e, fun i => ?_⟩
  · have := Fintype.card_congr e
    simpa [Fintype.card_sum] using this.symm
  · by_cases h : par i = 0
    · simp [e, Equiv.sumCompl, h, pqPar]
    · rcases zmod2_cases (par i) with h' | h'
      · exact absurd h' h
      · simp [e, Equiv.sumCompl, pqPar, h']

/-! ### The chart -/

/-- **A unitary chart of `A` as `End(ℂ^{p|q})`**: a linear isomorphism from the matrices of `ℂ^{p|q}` onto the
coordinates of `A` carrying the matrix product, the adjoint, the identity and `X ↦ J X J` to the product, the star,
the unit and the parity of `A`, and the trace form `tr(X^* Y)` to the inner product of the coordinates. -/
structure PQChart (A : FinSuperStarAlgebra) (p q : ℕ) where
  Φ : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ ≃ₗ[ℂ] (Fin A.N → ℂ)
  mul : ∀ X Y, A.mul (Φ X) (Φ Y) = Φ (X * Y)
  adj : ∀ X, A.sstar (Φ X) = Φ Xᴴ
  one : Φ 1 = A.u
  parity : ∀ X, A.γ *ᵥ Φ X = Φ (pqGrading p q * X * pqGrading p q)
  inner_eq : ∀ X Y, star (Φ X) ⬝ᵥ Φ Y = (Xᴴ * Y).trace

theorem star_matCoords_dot {s : ℕ} (M N : Matrix (Fin s) (Fin s) ℂ) :
    star (matCoords M) ⬝ᵥ matCoords N = (Mᴴ * N).trace := by
  simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply, matCoords, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Matrix.conjTranspose_apply]
  exact Finset.sum_comm

/-- The trace of a matrix read through a bijection of the indices. -/
theorem pqTrace_submatrix_equiv {m n : Type} [Fintype m] [Fintype n] (X : Matrix n n ℂ) (e : m ≃ n) :
    (X.submatrix e e).trace = X.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  exact Equiv.sum_comp e (fun i => X i i)

/-- **A matrix chart, read on `ℂ^{p|q}`.** -/
def MatrixChart.toPQ {A : FinSuperStarAlgebra} {s : ℕ} {par : Fin s → ZMod 2} (ch : MatrixChart A s par)
    {p q : ℕ} (e : Fin s ≃ Fin p ⊕ Fin q) (he : ∀ i, pqPar p q (e i) = par i) : PQChart A p q where
  Φ :=
    { toFun := fun X => ch.c *ᵥ matCoords (X.submatrix e e)
      invFun := fun x => Matrix.of fun a b => (ch.cᴴ *ᵥ x) (e.symm a, e.symm b)
      map_add' := fun X Y => by
        rw [← Matrix.mulVec_add]; rfl
      map_smul' := fun c X => by
        rw [RingHom.id_apply, ← Matrix.mulVec_smul]; rfl
      left_inv := fun X => by
        ext a b
        simp only [Matrix.of_apply, Matrix.mulVec_mulVec, ch.iso, Matrix.one_mulVec, matCoords,
          Matrix.submatrix_apply, Equiv.apply_symm_apply]
      right_inv := fun x => by
        have h : matCoords ((Matrix.of fun a b => (ch.cᴴ *ᵥ x) (e.symm a, e.symm b)).submatrix e e) =
            ch.cᴴ *ᵥ x := by
          funext ab
          simp [matCoords]
        change ch.c *ᵥ matCoords _ = x
        rw [h, Matrix.mulVec_mulVec, ch.coiso, Matrix.one_mulVec] }
  mul X Y := by
    change A.mul (ch.c *ᵥ matCoords (X.submatrix e e)) (ch.c *ᵥ matCoords (Y.submatrix e e)) =
      ch.c *ᵥ matCoords ((X * Y).submatrix e e)
    rw [ch.mul, Matrix.submatrix_mul_equiv]
  adj X := by
    change A.sstar (ch.c *ᵥ matCoords (X.submatrix e e)) = ch.c *ᵥ matCoords (Xᴴ.submatrix e e)
    have hinner : ∀ M N : Matrix (Fin s) (Fin s) ℂ,
        star (ch.c *ᵥ matCoords M) ⬝ᵥ (ch.c *ᵥ matCoords N) = (Mᴴ * N).trace := by
      intro M N
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, ch.iso, Matrix.one_mulVec,
        star_matCoords_dot]
    have hτ : ∀ N : Matrix (Fin s) (Fin s) ℂ, A.τ (ch.c *ᵥ matCoords N) = N.trace := by
      intro N
      have := hinner 1 N
      rw [ch.unit, Matrix.conjTranspose_one, Matrix.one_mul] at this
      exact this
    -- both sides have the same inner products with every chart vector
    set a := A.sstar (ch.c *ᵥ matCoords (X.submatrix e e))
    set b := ch.c *ᵥ matCoords (Xᴴ.submatrix e e)
    have hall : ∀ N : Matrix (Fin s) (Fin s) ℂ, star a ⬝ᵥ (ch.c *ᵥ matCoords N) =
        star b ⬝ᵥ (ch.c *ᵥ matCoords N) := by
      intro N
      have h1 : star a ⬝ᵥ (ch.c *ᵥ matCoords N) = ((X.submatrix e e) * N).trace := by
        change FinSuperStarAlgebra.inner a _ = _
        rw [inner_eq_τ, sstar_sstar, ch.mul, hτ]
      rw [h1, hinner, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_conjTranspose]
    have hsurj : ∀ z : Fin A.N → ℂ, ∃ N : Matrix (Fin s) (Fin s) ℂ, ch.c *ᵥ matCoords N = z := by
      intro z
      refine ⟨Matrix.of fun i j => (ch.cᴴ *ᵥ z) (i, j), ?_⟩
      have : matCoords (Matrix.of fun i j => (ch.cᴴ *ᵥ z) (i, j)) = ch.cᴴ *ᵥ z := by
        funext ij; rfl
      rw [this, Matrix.mulVec_mulVec, ch.coiso, Matrix.one_mulVec]
    funext k
    obtain ⟨N, hN⟩ := hsurj (Pi.single k 1)
    have := hall N
    rw [hN, dotProduct_single, dotProduct_single, mul_one, mul_one] at this
    simpa using congrArg star this
  one := by
    change ch.c *ᵥ matCoords ((1 : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ).submatrix e e) = A.u
    rw [Matrix.submatrix_one_equiv, ch.unit]
  parity X := by
    change A.γ *ᵥ (ch.c *ᵥ matCoords (X.submatrix e e)) =
      ch.c *ᵥ matCoords ((pqGrading p q * X * pqGrading p q).submatrix e e)
    have hG : (pqGrading p q).submatrix e e = gradingOp par := by
      rw [pqGrading, gradingOp, Matrix.submatrix_diagonal_equiv, gradingOp]
      congr 1
      funext i
      simp [he i]
    rw [ch.parity, ← Matrix.submatrix_mul_equiv _ _ _ e, ← Matrix.submatrix_mul_equiv _ _ _ e, hG]
  inner_eq X Y := by
    change star (ch.c *ᵥ matCoords (X.submatrix e e)) ⬝ᵥ (ch.c *ᵥ matCoords (Y.submatrix e e)) = _
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, ch.iso, Matrix.one_mulVec,
      star_matCoords_dot, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, pqTrace_submatrix_equiv]

/-- **A graded-simple standard algebra of dimension `r²` is `End(ℂ^{p|q})` with `p + q = r`**, by a unitary chart
(Lemma 15.72(ii); the queer type `M_k ⊗ Cl_1` has the dimension `2 k²`, not a square). -/
theorem exists_pqChart {A : FinSuperStarAlgebra} (hA : A.GradedSimple) (hstd : A.Standard) {r : ℕ} (hr : 0 < r)
    (hN : A.N = r ^ 2) : ∃ p q : ℕ, p + q = r ∧ Nonempty (PQChart A p q) := by
  obtain ⟨par, ⟨ch⟩⟩ := exists_matrixChart hA hstd hr hN
  obtain ⟨p, q, hpq, e, he⟩ := exists_pq_equiv par
  exact ⟨p, q, hpq, ⟨MatrixChart.toPQ ch e he⟩⟩

/-- **A trace on `A` is read through a chart as a multiple of the matrix trace**: `(p + q) f(Φ X) = f(1) tr X`. -/
theorem PQChart.trace_functional {A : FinSuperStarAlgebra} {p q : ℕ} (ch : PQChart A p q)
    (f : (Fin A.N → ℂ) →ₗ[ℂ] ℂ) (hf : ∀ x y, f (A.mul x y) = f (A.mul y x))
    (X : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) :
    ((p + q : ℕ) : ℂ) * f (ch.Φ X) = f A.u * X.trace := by
  let e : Fin (p + q) ≃ Fin p ⊕ Fin q := finSumFinEquiv.symm
  let g : Matrix (Fin (p + q)) (Fin (p + q)) ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun Y => f (ch.Φ (Y.submatrix e.symm e.symm))
      map_add' := fun Y Z => by
        change f (ch.Φ (Y.submatrix e.symm e.symm + Z.submatrix e.symm e.symm)) = _
        rw [map_add, map_add]
      map_smul' := fun c Y => by
        change f (ch.Φ (c • Y.submatrix e.symm e.symm)) = _
        rw [map_smul, map_smul, smul_eq_mul, RingHom.id_apply, smul_eq_mul] }
  have hg : ∀ Y Z, g (Y * Z) = g (Z * Y) := by
    intro Y Z
    change f (ch.Φ ((Y * Z).submatrix e.symm e.symm)) = f (ch.Φ ((Z * Y).submatrix e.symm e.symm))
    rw [← Matrix.submatrix_mul_equiv _ _ _ e.symm, ← Matrix.submatrix_mul_equiv _ _ _ e.symm, ← ch.mul,
      ← ch.mul, hf]
  have h := trace_functional_eq g hg (X.submatrix e e)
  have h1 : g (X.submatrix e e) = f (ch.Φ X) := by
    change f (ch.Φ ((X.submatrix e e).submatrix e.symm e.symm)) = _
    rw [Matrix.submatrix_submatrix]
    simp
  have h2 : g 1 = f A.u := by
    change f (ch.Φ ((1 : Matrix (Fin (p + q)) (Fin (p + q)) ℂ).submatrix e.symm e.symm)) = _
    rw [Matrix.submatrix_one_equiv, ch.one]
  rw [h1, h2, pqTrace_submatrix_equiv] at h
  exact h

/-! ### The split of the coordinates -/

/-- **The coordinates of a graded-simple standard algebra of dimension `r²` split as `Sp × Sp`** (`End(ℂ^{p|q}) =
S ⊗ Sᵛ`; the even part has dimension `p² + q²`, the odd part `2pq`): when the parity of `A` is the diagonal of the
signs of the parities `par` of an index set `S ≃ Fin (dim A)`, there are `p + q = r`, a chart of `A` as `End(ℂ^{p|q})`
and a bijection `S ≃ Sp × Sp`, `Sp = Fin p ⊕ Fin q`, with `par s = |a| + |b|` at `s ↦ (a, b)`. -/
theorem exists_pqChart_ab {A : FinSuperStarAlgebra} (hA : A.GradedSimple) (hstd : A.Standard) {r : ℕ}
    (hr : 0 < r) (hN : A.N = r ^ 2) {S : Type} [Fintype S] [DecidableEq S] (par : S → ZMod 2) (E : S ≃ Fin A.N)
    (hγ : A.γ = Matrix.diagonal fun k => sgn (par (E.symm k))) :
    ∃ p q : ℕ, p + q = r ∧ Nonempty (PQChart A p q) ∧
      ∃ ab : S ≃ (Fin p ⊕ Fin q) × (Fin p ⊕ Fin q), ∀ s, par s = pqPar p q (ab s).1 + pqPar p q (ab s).2 := by
  obtain ⟨par', ⟨ch⟩⟩ := exists_matrixChart hA hstd hr hN
  obtain ⟨p, q, hpq, e, he⟩ := exists_pq_equiv par'
  have htr := ch.trace_γ
  rw [hγ, Matrix.trace_diagonal, sq, Finset.sum_mul_sum] at htr
  have hS : ∑ s, sgn (par s) = ∑ ij : Fin r × Fin r, sgn (par' ij.1 + par' ij.2) := by
    rw [← Equiv.sum_comp E.symm, htr, Fintype.sum_prod_type]
    simp only [sgn_add]
  have hc : Fintype.card S = Fintype.card (Fin r × Fin r) := by
    rw [Fintype.card_congr E, Fintype.card_fin, hN, Fintype.card_prod, Fintype.card_fin, sq]
  obtain ⟨σ, hσ⟩ := exists_fiber_equiv par (fun ij : Fin r × Fin r => par' ij.1 + par' ij.2) hc hS
  refine ⟨p, q, hpq, ⟨MatrixChart.toPQ ch e he⟩, σ.trans (Equiv.prodCongr e e), fun s => ?_⟩
  simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, he]
  exact (hσ s).symm

end SymPlGH.Paper.Section15Steps
