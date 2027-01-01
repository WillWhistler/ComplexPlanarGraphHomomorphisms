module

public import SymPlGH.Paper.AllGraphs.RealPartPresentation
public import SymPlGH.Paper.Section32CrossingTest

/-!
# Theorem 2.5 in full: the nonnegative dichotomy on all graphs, for any number field

`bgRealizedAdaptiveHardSource_full` states the hardness half of the theorem of Bulatov and Grohe
(Theorem 2.5) for a matrix over the number field of any exact presentation, with nonnegativity read
through an embedding of that field in `ℂ`: if the matrix is symmetric, its entries are sent to
nonnegative real numbers, and some block has rank at least two and a support that is not
bipartite, then the problem of the matrix on all graphs is hard under adaptive exact reductions.
No real embedding of the field is assumed. `bgRealizedAdaptiveHardSource_full_qbar` is the same
statement with the embedding through `Qbar` of the presentation and any embedding of `Qbar` in `ℂ`.

The proof passes to the subfield of the elements sent to real numbers (`realPartPresentation`),
which has an injective real realization, and carries the hardness back by the inclusion; support
components, their bipartiteness and the ranks of their blocks are kept by the inclusion.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.AllGraphs

open SymPlGH.Statement SymPlGH.Problem.GraphMatrix SymPlGH.Paper.CrossingTestNonPSD

/-- **Theorem 2.5 (the nonnegative dichotomy on all graphs, hardness half)**, in full: for every
exact presentation `P` (a number field containing the entries) and every embedding `j` of its
field in `ℂ`, a symmetric matrix over the field whose entries `j` sends to nonnegative real numbers,
with a block of rank at least two whose support is not bipartite, is hard on all graphs. -/
theorem bgRealizedAdaptiveHardSource_full {d n : ℕ} (P : Presentation d)
    (M : Fin n → Fin n → P.K) (j : P.K →+* ℂ) (hsymm : ∀ a b, M a b = M b a)
    (hnonneg : ∀ a b, ∃ r : ℝ, 0 ≤ r ∧ j (M a b) = r) (root : Fin n)
    (hbad : ¬ IsBipartiteSymmetricSupportComponent M root ∧
      2 ≤ (symmetricPrincipalSupportMatrix M root).rank) :
    GraphMatrixStructuredTuringHard (P.graphDomain n) M := by
  let Q := realPartPresentation P j n
  have hmem : ∀ a b, M a b ∈ realPart j := fun a b => by
    obtain ⟨r, _, hr⟩ := hnonneg a b
    exact mem_realPart.mpr (by rw [hr]; exact Complex.ofReal_im r)
  let M' : Fin n → Fin n → realPart j := fun a b => ⟨M a b, hmem a b⟩
  let f : realPart j →+* P.K := SubringClass.subtype (realPart j)
  have hf : Function.Injective f := Subtype.val_injective
  have hinj := realPartRealize_injective j
  have hsymm' : ∀ a b, M' a b = M' b a := fun a b => Subtype.ext (hsymm a b)
  have hnonneg' : ∀ a b, 0 ≤ realPartRealize j (M' a b) := fun a b => by
    obtain ⟨r, hr0, hr⟩ := hnonneg a b
    rw [realPartRealize_apply]
    change 0 ≤ (j (M a b)).re
    rw [hr, Complex.ofReal_re]
    exact hr0
  have hbip : ¬ IsBipartiteSymmetricSupportComponent M' root :=
    fun h => hbad.1 ((isBipartite_map_iff f hf M' root).mpr h)
  have hrank : 2 ≤ (symmetricPrincipalSupportMatrix M' root).rank :=
    le_of_le_of_eq hbad.2 (rank_principal_map f hf M' root)
  have hQ : GraphMatrixStructuredTuringHard (Q.graphDomain n) M' :=
    bgRealizedAdaptiveHardSource_core Q M' (realPartRealize j) hinj hsymm' hnonneg' root
      ⟨hbip, hrank⟩
  exact graphMatrixStructuredTuringHard_of_embeddedSource (Q.graphDomain n) (P.graphDomain n)
    (realPart j).val M' hQ

/-- **Theorem 2.5 ((AG*): the nonnegative dichotomy on all graphs).** The printed statement: `SymPlGH.Paper.AllGraphs.bgRealizedAdaptiveHardSource_full`. -/
alias _root_.SymPlGH.Problem.GraphMatrix.bgRealizedAdaptiveHardSource := SymPlGH.Paper.AllGraphs.bgRealizedAdaptiveHardSource_full

/-- **Theorem 2.5**, in full, with nonnegativity read through the embedding of the presentation's
field in `Qbar` followed by any embedding `ι` of `Qbar` in `ℂ`. -/
theorem bgRealizedAdaptiveHardSource_full_qbar {d n : ℕ} (P : Presentation d)
    (M : Fin n → Fin n → P.K) (ι : Qbar →+* ℂ) (hsymm : ∀ a b, M a b = M b a)
    (hnonneg : ∀ a b, ∃ r : ℝ, 0 ≤ r ∧ ι (P.intoQbar (M a b)) = r) (root : Fin n)
    (hbad : ¬ IsBipartiteSymmetricSupportComponent M root ∧
      2 ≤ (symmetricPrincipalSupportMatrix M root).rank) :
    GraphMatrixStructuredTuringHard (P.graphDomain n) M :=
  bgRealizedAdaptiveHardSource_full P M (ι.comp P.intoQbar) hsymm hnonneg root hbad

end SymPlGH.Paper.AllGraphs
