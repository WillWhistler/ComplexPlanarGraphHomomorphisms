module

public import SymPlGH.Paper.Section35IsotropicDiamondComplex
public import SymPlGH.Paper.Section35MiddleMatrices
public import SymPlGH.Paper.Section35Coordinates

/-!
# Lemma 35.4, its last sentence: the matrices `Σ⁰_{gg'}` are graded

* `lemma_35_4_graded`: under the hypotheses of Lemma 35.4, the factorisation of Lemma 35.3 holds with every matrix
  `Σ⁰_{gg'}` graded: for all bit vectors `s, s'` the Walsh support of `u ↦ Σ⁰_{gg'}(s, u) conj(Σ⁰_{gg'}(s', u))`
  consists of vectors of weight `|s + s'|`.
* `lemma_35_4_full`: **Lemma 35.4**, the diamond of `N^{(z)}` (`lemma_35_4`) with its last sentence.
-/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.IsotropicDiamond

open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open SymPlGH.Hardness.Ordinary SymPlGH.Hardness.Ordinary.Chart
open scoped BigOperators

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}

/-- **Lemma 35.4, last sentence.** If the problem is not `#P`-hard (with unit diagonal and order `m ≥ 2`) and `X`
is an extremal pump, then in the factorisation of Lemma 35.3,
`H(a, a') = mid_{gg'}(X, X') U⁰_{gX;g'}(k) U⁰_{g'X';g}(k')` with
`mid_{gg'}((p, s), (p', s')) = β_{gg'}(p, s) V⁰_{gg'}(p, p') Σ⁰_{gg'}(s, s') β_{g'g}(p', s')`, every matrix
`Σ⁰_{gg'}` is graded. -/
theorem lemma_35_4_graded (hdiag : ∀ a, L.core a a = 1) (hord : 2 ≤ L.order)
    (nh : ¬ IsTuringHard P) (hX : IsExtremalPump P L X) :
    ∃ F : FactorForm P L X,
      (∀ u v, L.core u v = F.mid (F.label u).1 (F.label v).1 ((F.label u).2.1, (F.label u).2.2.1)
          ((F.label v).2.1, (F.label v).2.2.1) *
        F.U (F.label u).1 ((F.label u).2.1, (F.label u).2.2.1) (F.label u).2.2.2 (F.label v).1 *
        F.U (F.label v).1 ((F.label v).2.1, (F.label v).2.2.1) (F.label v).2.2.2 (F.label u).1) ∧
      ∀ g g', IsGraded (F.B g g') := by
  obtain ⟨F, hfac, -, -, -, -, -, -, -, -, -, -, -, hgr⟩ :=
    SymPlGH.Paper.Coordinates.lemma_35_3 hdiag nh hX
  exact ⟨F, hfac, hgr⟩

/-- **Lemma 35.4 (the diamond of `N^{(z)}`)**, all of it: the diamond of `N^{(z)}` at every complex `z`
(`lemma_35_4`), and every matrix `Σ⁰_{gg'}` of Lemma 35.3 is graded (`lemma_35_4_graded`). -/
theorem lemma_35_4_full (hdiag : ∀ a, L.core a a = 1) (hord : 2 ≤ L.order)
    (nh : ¬ IsTuringHard P) (hX : IsExtremalPump P L X) :
    type_of% (lemma_35_4 hdiag hord nh hX) ∧ type_of% (lemma_35_4_graded hdiag hord nh hX) :=
  ⟨lemma_35_4 hdiag hord nh hX, lemma_35_4_graded hdiag hord nh hX⟩

end SymPlGH.Paper.IsotropicDiamond
