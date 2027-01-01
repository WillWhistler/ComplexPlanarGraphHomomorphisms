module

public import SymPlGH.Paper.TwinsAllGraphs
public import SymPlGH.Paper.OrderEightFamily.CoresE

/-!
# Twins on all graphs: the matrix of order eight and the matrices with a core `E_j`

Section 50.6, paragraph *All graphs*, and Section 50.9, *The cores `E_j` are not of group type*.

Let `D` be a matrix of order eight with entries in `{±1, ±i}` and a core `E_j`. Its rows are
orthogonal, and the square of the row of `100` of `E_j` is not a row, so that for the label
`a = 100` the vector `D_a ∘ conj D_0 ∘ D_a` is a multiple of no row. The step *Entries that are
roots of unity* of Section 8.6 then applies to `D`, and, since every degree of the bundled
`K_{4,4}` is `8`, to `D^±`, `bip(D)` and `bip(D^±)`: their problems on all graphs are hard over
every exact presentation of their entries (`isAllGraphsHard_twinMatrix_of_hasCore_coreE`,
`isAllGraphsHard_bipMatrix_of_hasCore_coreE`, `isAllGraphsHard_bipTwin_of_hasCore_coreE`). In
particular this holds for the thirty-two matrices (`family_twin_isAllGraphsHard`), among them
`C = C^{1,0,0,0}`.

Over `ℚ(i)` the four problems of `C`, `C^±`, `bip(C)` and `bip(C^±)`, with the matrices
`orderEight`, `orderEightTwin` and the bipartite doubles `orderEightDouble`,
`orderEightTwinDouble`, are hard on all graphs, and the last two on bipartite multigraphs
(`orderEight_allGraphs_hard`).
-/

@[expose] public section

namespace SymPlGH.Paper.OrderEightFamily

open SymPlGH.Statement SymPlGH.Problem.GraphMatrix SymPlGH.Paper.OrderEight SymPlGH.Paper.AllGraphs
open scoped ComplexConjugate

/-! ### Normalised rows and three rows -/

/-- If the rows of a complex matrix of fourth roots of unity normalised at `o` are not closed under
the entrywise product, some product `X_u ∘ conj X_o ∘ X_v` is a multiple of no row. -/
theorem rowFailure_of_not_rowsClosed {m : ℕ} (X : Matrix (Fin m) (Fin m) ℂ)
    (hroot : ∀ a b, X a b ^ 4 = 1) (o : Fin m) (h : ¬ RowsClosed X o) :
    ∃ a b x : Fin m, ∀ (y : Fin m) (l : ℂ), ¬ ∀ c, X a c * conj (X b c) * X x c = l * X y c := by
  unfold RowsClosed at h
  push Not at h
  obtain ⟨u, v, huv⟩ := h
  refine ⟨u, o, v, fun w l hl => ?_⟩
  have hl' : ∀ c, X u c * X o c ^ 3 * X v c = l * X w c := fun c => by
    rw [← conj_eq_pow_three (hroot o c)]; exact hl c
  obtain ⟨c, hc⟩ := huv w
  exact hc (normalisedAt_mul_of_rowMultiple hroot o u v w l hl' c)

/-! ### Matrices with a core `E_j` -/

section Core

variable {C : Type} [Fintype C] {M : Matrix C C ℂ} {o : C} {j : ZMod 4}

/-- The hypotheses of the step on roots of unity for a matrix with entries in `{±1, ±i}` and a core
`E_j`, numbered by `e`. -/
theorem rootHyps_of_hasCore_coreE (hent : ∀ x y, IsFourthRoot (M x y))
    (h : HasCore M o (coreE j)) (e : C ≃ Fin 8) :
    (∀ a b, M (e.symm a) (e.symm b) ^ 4 = 1) ∧
      (∀ a b, ∑ c, M (e.symm a) (e.symm c) * conj (M (e.symm b) (e.symm c)) =
        if a = b then ((8 : ℕ) : ℂ) else 0) ∧
      ∃ a b x : Fin 8, ∀ (y : Fin 8) (l : ℂ), ¬ ∀ c,
        M (e.symm a) (e.symm c) * conj (M (e.symm b) (e.symm c)) * M (e.symm x) (e.symm c) =
          l * M (e.symm y) (e.symm c) := by
  have hroot : ∀ a b, M (e.symm a) (e.symm b) ^ 4 = 1 := fun a b => isFourthRoot_pow_four (hent _ _)
  refine ⟨hroot, fun a b => ?_, ?_⟩
  · split_ifs with hab
    · subst hab
      simp only [isFourthRoot_mul_conj (hent _ _), Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
    · rw [e.symm.sum_comp (fun c => M (e.symm a) c * conj (M (e.symm b) c))]
      exact orthogonal_of_hasCore_coreE hent h (e.symm.injective.ne hab)
  · refine rowFailure_of_not_rowsClosed (fun a b => M (e.symm a) (e.symm b)) hroot (e o) ?_
    intro hcl
    apply not_rowsClosed_of_hasCore_coreE h
    intro u v
    obtain ⟨w, hw⟩ := hcl (e u) (e v)
    refine ⟨e.symm w, fun c => ?_⟩
    have := hw (e c)
    simp only [rowNormalised, Equiv.symm_apply_apply] at this ⊢
    exact this

/-- **`D^±` is hard on all graphs.** For a matrix `D` with entries in `{±1, ±i}` and a core `E_j`,
in a numbering `e` of its colours, and every numbering `κ` of the sixteen colours of `D^±`, every
exact presentation of the entries of `D^±` has a problem on all graphs that is hard under adaptive
exact reductions. -/
theorem isAllGraphsHard_twinMatrix_of_hasCore_coreE {n : ℕ} (hent : ∀ x y, IsFourthRoot (M x y))
    (h : HasCore M o (coreE j)) (e : C ≃ Fin 8) (κ : Fin n ≃ Bool × Fin 8) :
    IsAllGraphsHard (fun i k => twinMatrix (fun a b => M (e.symm a) (e.symm b)) (κ i) (κ k)) := by
  obtain ⟨hr, ho, hf⟩ := rootHyps_of_hasCore_coreE hent h e
  exact isAllGraphsHard_twinMatrix_of_complex _ (by norm_num) hr ho hf κ

/-- **`bip(D)` is hard on all graphs**, for `D` as in `isAllGraphsHard_twinMatrix_of_hasCore_coreE`
and every numbering `τ` of the sixteen colours of `bip(D)`. -/
theorem isAllGraphsHard_bipMatrix_of_hasCore_coreE {n : ℕ} (hent : ∀ x y, IsFourthRoot (M x y))
    (h : HasCore M o (coreE j)) (e : C ≃ Fin 8) (τ : Fin n ≃ Bool × Fin 8) :
    IsAllGraphsHard (fun i k => bipMatrix (fun a b => M (e.symm a) (e.symm b)) (τ i) (τ k)) := by
  obtain ⟨hr, ho, hf⟩ := rootHyps_of_hasCore_coreE hent h e
  exact isAllGraphsHard_bipMatrix_of_complex _ (by norm_num) hr ho hf τ

/-- **`bip(D^±)` is hard on all graphs**, for `D` as in
`isAllGraphsHard_twinMatrix_of_hasCore_coreE`, every numbering `ν` of the colours of `D^±` and
every numbering `τ` of the thirty-two colours of `bip(D^±)`. -/
theorem isAllGraphsHard_bipTwin_of_hasCore_coreE {n m : ℕ} (hent : ∀ x y, IsFourthRoot (M x y))
    (h : HasCore M o (coreE j)) (e : C ≃ Fin 8) (ν : Fin m ≃ Bool × Fin 8)
    (τ : Fin n ≃ Bool × Fin m) :
    IsAllGraphsHard (fun i k => bipMatrix
      (fun u v => twinMatrix (fun a b => M (e.symm a) (e.symm b)) (ν u) (ν v)) (τ i) (τ k)) := by
  obtain ⟨hr, ho, hf⟩ := rootHyps_of_hasCore_coreE hent h e
  exact isAllGraphsHard_bipTwin_of_complex _ (by norm_num) hr ho hf ν τ

end Core

/-! ### The thirty-two matrices -/

/-- **The thirty-two matrices with twins and bipartised are hard on all graphs**: for each matrix
`N = C^{ε,j,k,l}` of the family, the problems of `N^±`, `bip(N)` and `bip(N^±)` on all graphs are
hard over every exact presentation of their entries, in all numberings of their colours. -/
theorem family_twin_isAllGraphsHard (e : ZMod 2) (j : ZMod 4) (k l : ZMod 2) {n n' n'' m : ℕ}
    (κ : Fin n ≃ Bool × Fin 8) (τ : Fin n' ≃ Bool × Fin 8) (ν : Fin m ≃ Bool × Fin 8)
    (τ' : Fin n'' ≃ Bool × Fin m) :
    IsAllGraphsHard (fun i i' => twinMatrix (family e j k l) (κ i) (κ i')) ∧
      IsAllGraphsHard (fun i i' => bipMatrix (family e j k l) (τ i) (τ i')) ∧
      IsAllGraphsHard (fun i i' =>
        bipMatrix (fun u v => twinMatrix (family e j k l) (ν u) (ν v)) (τ' i) (τ' i')) := by
  have hent : ∀ x y, IsFourthRoot (family e j k l x y) := fun _ _ => isFourthRoot_cpow _
  exact ⟨isAllGraphsHard_twinMatrix_of_hasCore_coreE hent (family_hasCore e j k l)
      (Equiv.refl _) κ,
    isAllGraphsHard_bipMatrix_of_hasCore_coreE hent (family_hasCore e j k l) (Equiv.refl _) τ,
    isAllGraphsHard_bipTwin_of_hasCore_coreE hent (family_hasCore e j k l) (Equiv.refl _) ν τ'⟩

/-! ### The matrix of order eight over `ℚ(i)` -/

/-- The complex matrix of order eight is the member `C^{1,0,0,0}` of the family. -/
theorem orderEightComplex_eq_family : orderEightComplex = family 0 0 0 0 := by
  funext a b
  have hexp : familyExponent 0 0 0 0 a b = exponent a b := by
    revert a b; decide
  simp only [orderEightComplex, orderEight, ipow, map_pow, toComplex_gaussI, family, ofExponents,
    cpow, hexp]

/-- The numbering of the sixteen colours of `C^± = C ⊗ [[1, -1], [-1, 1]]` as a sign and a colour
of `C`. -/
def orderEightTwinNumbering : Fin 16 ≃ Bool × Fin 8 :=
  (finProdFinEquiv : Fin 8 × Fin 2 ≃ Fin 16).symm.trans
    ((Equiv.prodComm _ _).trans (Equiv.prodCongr finTwoEquiv (Equiv.refl _)))

theorem twinSign_eq_twinSgn (s t : Fin 2) :
    twinSign s t = twinSgn (finTwoEquiv s) * twinSgn (finTwoEquiv t) := by
  fin_cases s <;> fin_cases t <;> simp [twinSign, twinSgn, finTwoEquiv]

theorem orderEightTwin_eq (i i' : Fin 16) :
    orderEightTwin i i' = twinMatrix orderEight (orderEightTwinNumbering i)
      (orderEightTwinNumbering i') := by
  simp only [orderEightTwin, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kronecker,
    Matrix.kroneckerMap_apply, twinMatrix, orderEightTwinNumbering, Equiv.trans_apply,
    Equiv.prodComm_apply, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply, Prod.fst_swap,
    Prod.snd_swap, twinSign_eq_twinSgn]
  ring

/-- The numbering of the colours of a bipartite double: the first shore is `false`. -/
def doubleNumbering (a : ℕ) : Fin (a + a) ≃ Bool × Fin a :=
  finSumFinEquiv.symm.trans (Equiv.boolProdEquivSum (Fin a)).symm

theorem blockTable_eq_bipMatrix {R : Type} [Zero R] {a : ℕ} (B : Fin a → Fin a → R)
    (i i' : Fin (a + a)) :
    SymPlGH.Paper.blockTable (Matrix.of B) (finSumFinEquiv.symm i) (finSumFinEquiv.symm i') =
      bipMatrix B (doubleNumbering a i) (doubleNumbering a i') := by
  simp only [doubleNumbering, Equiv.trans_apply]
  generalize finSumFinEquiv.symm i = u
  generalize finSumFinEquiv.symm i' = u'
  rcases u with u | u <;> rcases u' with u' | u' <;> rfl

/-- **The four problems of the matrix of order eight are hard on all graphs, over `ℚ(i)`.** The
problems of `C`, of `C^±` (sixteen colours), of `bip(C)` and of `bip(C^±)` (sixteen and thirty-two
colours) on all graphs, loops and parallel edges allowed, are hard under adaptive exact reductions;
so are those of `bip(C)` and `bip(C^±)` on bipartite multigraphs. -/
theorem orderEight_allGraphs_hard :
    GraphMatrixStructuredTuringHard (gaussianGraphPresentation 8) orderEight ∧
      GraphMatrixStructuredTuringHard ((gaussianGraphPresentation 8).graphDomain 16)
        orderEightTwin ∧
      GraphMatrixStructuredTuringHard ((gaussianGraphPresentation 8).graphDomain (8 + 8))
        orderEightDouble.interaction.table ∧
      BipartiteGraphMatrixStructuredTuringHard ((gaussianGraphPresentation 8).graphDomain (8 + 8))
        orderEightDouble.interaction.table ∧
      GraphMatrixStructuredTuringHard ((gaussianGraphPresentation 8).graphDomain (16 + 16))
        orderEightTwinDouble.interaction.table ∧
      BipartiteGraphMatrixStructuredTuringHard
        ((gaussianGraphPresentation 8).graphDomain (16 + 16))
        orderEightTwinDouble.interaction.table := by
  set P := gaussianGraphPresentation 8
  have hX : ∀ a b, toComplex.toRingHom (orderEight a b) = family 0 0 0 0 a b := fun a b => by
    rw [← orderEightComplex_eq_family]; rfl
  have hent : ∀ x y, IsFourthRoot (family 0 0 0 0 x y) := fun _ _ => isFourthRoot_cpow _
  obtain ⟨hr, ho, hf⟩ := rootHyps_of_hasCore_coreE hent (family_hasCore 0 0 0 0) (Equiv.refl _)
  simp only [Equiv.refl_symm, Equiv.refl_apply] at hr ho hf
  obtain ⟨hrK, hhK⟩ := rootHyps_of_complex (family 0 0 0 0) (by norm_num) hr ho
    (K := P.K) orderEight toComplex.toRingHom hX
  have hfK := rowFailure_of_complex (family 0 0 0 0) (by norm_num) hr (K := P.K) orderEight
    toComplex.toRingHom hX hf
  have hDouble : orderEightDouble.interaction.table =
      fun i i' => bipMatrix orderEight (doubleNumbering 8 i) (doubleNumbering 8 i') := by
    funext i i'; exact blockTable_eq_bipMatrix orderEight i i'
  have hTwin : orderEightTwin =
      fun i i' => twinMatrix orderEight (orderEightTwinNumbering i) (orderEightTwinNumbering i') := by
    funext i i'; exact orderEightTwin_eq i i'
  have hTwinDouble : orderEightTwinDouble.interaction.table =
      fun i i' => bipMatrix (fun u v => twinMatrix orderEight (orderEightTwinNumbering u)
        (orderEightTwinNumbering v)) (doubleNumbering 16 i) (doubleNumbering 16 i') := by
    funext i i'
    rw [← hTwin]
    exact blockTable_eq_bipMatrix orderEightTwin i i'
  refine ⟨rootHadamard_graphMatrixHard (N := 4) P orderEight (by norm_num) hrK hhK hfK, ?_, ?_, ?_,
    ?_, ?_⟩
  · rw [hTwin]
    exact rootHadamard_twinMatrix_graphMatrixHard P orderEight (by norm_num) hrK hhK hfK _
  · rw [hDouble]
    exact rootHadamard_bipMatrix_graphMatrixHard P orderEight (by norm_num) hrK hhK (Or.inl hfK) _
  · rw [hDouble]
    exact rootHadamard_bipMatrix_bipartiteGraphMatrixHard P orderEight (by norm_num) hrK hhK
      (Or.inl hfK) _
  · rw [hTwinDouble]
    exact rootHadamard_bipTwin_graphMatrixHard P orderEight (by norm_num) hrK hhK (Or.inl hfK) _ _
  · rw [hTwinDouble]
    exact rootHadamard_bipTwin_bipartiteGraphMatrixHard P orderEight (by norm_num) hrK hhK
      (Or.inl hfK) _ _

end SymPlGH.Paper.OrderEightFamily
