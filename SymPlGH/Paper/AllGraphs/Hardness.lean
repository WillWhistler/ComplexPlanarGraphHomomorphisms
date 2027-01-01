module

public import SymPlGH.Paper.AllGraphs.GadgetSubstitutionProgram
public import SymPlGH.Paper.AllGraphs.TwinnedGadget
public import SymPlGH.Problem.GraphMatrixBG.GraphMatrixBGUnconditionalHardSource
public import SymPlGH.Problem.GraphMatrix.GraphMatrixPresentedFieldEmbeddingHardness
public import SymPlGH.Problem.GraphMatrix.GraphMatrixSymmetricSupportBGWitness

/-!
# The twinned double of a real Hadamard matrix is hard on all graphs

Let `H` be a real Hadamard matrix that fails the group condition of Goldberg,
Grohe, Jerrum and Thurley. On all graphs, loops and parallel edges allowed, the
problem of the twinned double `M(H)`, the bipartite double of `H^±`, is hard
under adaptive exact reductions, over every exact presentation of its entries.

The proof substitutes the gadget `K_{4,4}`, two terminals on one side, for every
edge. Its gadget matrix is an integer matrix, symmetric and nonnegative, with a
positive diagonal entry and a nonzero `2 × 2` minor in one connected support
component. By the theorem of Bulatov and Grohe on nonnegative matrices it is
hard over the rational numbers, hence over every presented field, and the
gadget carries the hardness back to `M(H)`.

For the Paley matrix of order twelve, which fails the group condition since
`12` is not a power of two, the problem of its twinned double on `48` colours is
hard on all graphs, although it is computed in polynomial time on planar graphs.
-/

@[expose] public section

namespace SymPlGH.Paper.AllGraphs

open SymPlGH.Statement SymPlGH.Problem.GraphMatrix SymPlGH.Paper.Example
  SymPlGH.Paper.RealHadamard
open scoped BigOperators

/-- The field of rational numbers as an exact presentation, with no palette. -/
noncomputable def rationalGraphPresentation (n : ℕ) : Presentation n where
  K := ℚ
  field := inferInstance
  algebra := inferInstance
  dimension := 1
  coordinates := (LinearEquiv.piUnique ℚ (fun _ : Fin 1 => ℚ)).symm
  intoQbar := algebraMap ℚ Qbar
  palette := { left := [], right := [] }

theorem graphMatrixStructuredTuringHard_congr {d n : ℕ} (P : Presentation d)
    {M M' : Fin n → Fin n → P.K} (h : M = M')
    (hM : GraphMatrixStructuredTuringHard (P.graphDomain n) M) :
    GraphMatrixStructuredTuringHard (P.graphDomain n) M' := h ▸ hM

/-- **Rational hardness transferred to every presented field.** A rational
matrix that is hard over the rational presentation is hard over every exact
presentation, read through the rational numbers. -/
theorem graphMatrixStructuredTuringHard_of_rational {d n : ℕ} (P : Presentation d)
    (N : Fin n → Fin n → ℚ)
    (hN : GraphMatrixStructuredTuringHard ((rationalGraphPresentation n).graphDomain n) N) :
    GraphMatrixStructuredTuringHard (P.graphDomain n) (fun i j => (N i j : P.K)) := by
  have h := graphMatrixStructuredTuringHard_of_embeddedSource
    ((rationalGraphPresentation n).graphDomain n) (P.graphDomain n)
    (Algebra.ofId ℚ P.K) N hN
  have heq : (fun i j => (Algebra.ofId ℚ P.K) (N i j)) = fun i j => (N i j : P.K) := by
    funext i j
    simp
  exact graphMatrixStructuredTuringHard_congr P heq h

/-- **Bulatov and Grohe for an integer matrix.** A symmetric nonnegative
integer matrix with a positive diagonal entry at `r` and a nonzero minor on
`{r, s}` with `N r s ≠ 0` is hard on all graphs over every exact presentation. -/
theorem graphMatrixStructuredTuringHard_of_integer_minor {d n : ℕ} (P : Presentation d)
    (N : Fin n → Fin n → ℤ) (hsymm : ∀ i j, N i j = N j i) (hnonneg : ∀ i j, 0 ≤ N i j)
    (r s : Fin n) (hrr : N r r ≠ 0) (hrs : N r s ≠ 0)
    (hminor : N r r * N s s - N r s * N s r ≠ 0) :
    GraphMatrixStructuredTuringHard (P.graphDomain n) (fun i j => (N i j : P.K)) := by
  let Nq : Fin n → Fin n → ℚ := fun i j => (N i j : ℚ)
  have hsource : GraphMatrixStructuredTuringHard
      ((rationalGraphPresentation n).graphDomain n) Nq := by
    have hmem : s ∈ symmetricSupportComponent Nq r :=
      Relation.ReflTransGen.single (show Nq r s ≠ 0 by simpa [Nq] using hrs)
    have hroot := symmetricSupportComponent_root Nq r
    have hbad := symmetricSupport_nonbipartite_rankTwo_of_diagonal_minor Nq r r s r s
      (by simpa [Nq] using hrr) hroot hmem hroot hmem
      (by simpa [Nq] using (show ((N r r * N s s - N r s * N s r : ℤ) : ℚ) ≠ 0 by
        exact_mod_cast hminor))
    exact bgRealizedAdaptiveHardSource_core (rationalGraphPresentation n) Nq (Rat.castHom ℝ)
      Rat.cast_injective
      (fun i j => by show ((N i j : ℤ) : ℚ) = ((N j i : ℤ) : ℚ); rw [hsymm i j])
      (fun i j => by
        show (0 : ℝ) ≤ (((N i j : ℤ) : ℚ) : ℝ)
        exact_mod_cast hnonneg i j) r hbad
  have h := graphMatrixStructuredTuringHard_of_rational P Nq hsource
  simpa [Nq] using h

variable {q : ℕ}

theorem k44_gadgetMatrix_twinned {K : Type*} [CommRing K] {n : ℕ}
    (H : Matrix (Fin q) (Fin q) ℤ) (e : Fin n ≃ Colour q) (i j : Fin n) :
    gadgetMatrix (fun i j => (twinnedDouble H (e i) (e j) : K)) k44 i j =
      (twinnedK44 H (e i) (e j) : K) := by
  rw [k44_gadgetMatrix]
  unfold twinnedK44
  push_cast
  refine Fintype.sum_equiv e _ _ fun x => ?_
  refine Fintype.sum_equiv e _ _ fun y => ?_
  unfold twinnedFourSum
  push_cast
  congr 1
  exact Fintype.sum_equiv e _ _ fun c => rfl

/-- **The twinned double is hard on all graphs.** For a real Hadamard matrix `H`
that fails the group condition, and any numbering `e` of the colours of its
twinned double `M(H)` (the bipartite double of `H^±`), the problem of `M(H)` on
all graphs is hard under adaptive exact reductions, over every exact
presentation. -/
theorem twinnedDouble_graphMatrixHard {H : Matrix (Fin q) (Fin q) ℤ} (hH : IsRealHadamard H)
    (hgc : ¬ GroupCondition H) {d n : ℕ} (P : Presentation d) (e : Fin n ≃ Colour q) :
    GraphMatrixStructuredTuringHard (P.graphDomain n)
      (fun i j => (twinnedDouble H (e i) (e j) : P.K)) := by
  apply graphMatrixStructuredTuringHard_of_gadget (P.graphDomain n) _ k44
  obtain ⟨a, b, haa, hab, hminor⟩ := exists_twinnedK44_minor hH hgc
  have hN := graphMatrixStructuredTuringHard_of_integer_minor P
    (fun i j => twinnedK44 H (e i) (e j)) (fun i j => twinnedK44_comm H _ _)
    (fun i j => twinnedK44_nonneg H _ _) (e.symm a) (e.symm b)
    (by simpa using haa.ne') (by simpa using hab.ne') (by simpa using hminor)
  have heq : gadgetMatrix (fun i j => (twinnedDouble H (e i) (e j) : P.K)) k44 =
      fun i j => (twinnedK44 H (e i) (e j) : P.K) := by
    funext i j
    exact k44_gadgetMatrix_twinned H e i j
  exact graphMatrixStructuredTuringHard_congr P heq.symm hN

/-- **The example of order `48` is hard on all graphs.** The twinned double of
the Paley matrix of order twelve, on `48` colours in any numbering, defines a
problem that is hard on all graphs under adaptive exact reductions, over every
exact presentation. -/
theorem paley_twinnedDouble_graphMatrixHard {d : ℕ} (P : Presentation d)
    (e : Fin 48 ≃ Colour 12) :
    GraphMatrixStructuredTuringHard (P.graphDomain 48)
      (fun i j => (twinnedDouble paley (e i) (e j) : P.K)) :=
  twinnedDouble_graphMatrixHard paley_isRealHadamard not_groupCondition_paley P e

end SymPlGH.Paper.AllGraphs
