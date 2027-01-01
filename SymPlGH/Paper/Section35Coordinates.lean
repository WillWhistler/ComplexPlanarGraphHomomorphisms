module

public import SymPlGH.Hardness.Ordinary.Chart.ChartTop
public import SymPlGH.Hardness.Ordinary.Chart.ChartInputsProof
public import SymPlGH.Hardness.Ordinary.Chart.KroneckerFrame
public import SymPlGH.Hardness.Ordinary.Chart.AssembleClosed
public import SymPlGH.Hardness.Ordinary.Chart.DiagonalTest
public import SymPlGH.Hardness.Ordinary.Chart.Separation
public import SymPlGH.Hardness.Ordinary.OrdinaryNecessityClosed
public import SymPlGH.Paper.DualEulerian

/-!
# Coordinates of the extremal pump (Lemmas 35.3, 35.6, 35.6 and 35.8)

Lemmas 35.3, 35.6, 35.6 and 35.8 of the paper, at a host whose problem is not `#P`-hard, for an
extremal pump `X`, with the standing unit diagonal of the core.

* `factorForm`: Lemma 35.3, the factor form of the core in the coordinates `(g, p, s, k)`.
* `triangleSlices_commute`: the triangle slices of the core commute.
* `hiddenLaw`: Lemma 35.6, for every factor form a hidden law (characters on the hidden labels)
  with the outer, residual and bit classes of the factor form.
* `nonempty_hiddenLaw`: Lemma 35.6, existence form.
* `gramTransitive`: the Gram test of every diagonal middle block, used in Lemma 35.6.
* `diagonalHiddenLaw`: Lemma 35.6, after a change of signs that depends on the position only,
  `C_gg((p, s), (p', s')) = V_g(p, p') i^{|s + s'|}`.
* `columnSeparation`: Lemma 35.8, the squares separate.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Coordinates

open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open SymPlGH.Hardness.Ordinary SymPlGH.Hardness.Ordinary.Chart
open scoped Matrix

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}

/-- **Lemma 35.3** (residual labels and bits separate): an extremal pump has the factor form
`U(a, a') = β V⁰ G⁰ β' u u'` of `FactorForm`, with unimodular factors, orthogonal rows, a row of
ones in each `u` and graded `G⁰`. -/
theorem factorForm (hdiag : ∀ a, L.core a a = 1) (nh : ¬ IsTuringHard P)
    (hX : IsExtremalPump P L X) : Nonempty (FactorForm P L X) :=
  exists_factorForm actual_nonnegative_class_theorem hdiag nh hX
    (chartInputs_of crossedTestsStatement (kroneckerInputs actual_nonnegative_class_theorem) P L
      hdiag nh X hX)

/-- **Lemma 35.3** as `FactorFormTheorem`. -/
theorem factorFormTheorem : FactorFormTheorem :=
  factorFormTheorem_of_tests actual_nonnegative_class_theorem crossedTestsStatement
    (kroneckerInputs actual_nonnegative_class_theorem)

/-- The triangle slices of the core commute (Theorem 33.4). -/
theorem triangleSlices_commute (hdiag : ∀ a, L.core a a = 1) (nh : ¬ IsTuringHard P)
    (c d : Fin L.order) :
    Commute ((SymPlGH.Evaluation.Parity.triangleDataOfLift L hdiag).U c)
      ((SymPlGH.Evaluation.Parity.triangleDataOfLift L hdiag).U d) := by
  obtain ⟨Top, hT, univ⟩ := Channel.exists_top_universalAt crossedTestsStatement
    SymPlGH.Hardness.Sorted.Cycles.Extract.matchgateExtraction
    (fun _ C => SymPlGH.Hardness.Sorted.Cycles.cut_binaries C) P L hdiag nh
  exact Channel.triangleSlices_commute_of_top L hdiag Top hT univ c d

/-- **Lemma 35.6** (the hidden labels are characters): for every factor form of an extremal pump
there is a hidden law, `U(a, a') = C_gg'(X, X') U_g(k, g') U_g'(k', g)` after a change of signs and
a renumbering of the hidden labels inside each position, with the outer labels `g`, residual
labels `p` and bits `s` of the factor form (the same classes); the `U_g` are the character
tables of abelian group laws `*_g` with identity `g` and `g *_g' (g' *_g l) = l`. -/
theorem hiddenLaw (hdiag : ∀ a, L.core a a = 1) (nh : ¬ IsTuringHard P)
    (hX : IsExtremalPump P L X) (F : FactorForm P L X) :
    ∃ H : HiddenLaw P L X, H.h = F.h ∧ H.s = F.s ∧ H.e = F.e ∧ SameClasses H.label F :=
  ⟨hiddenLawOfFactorForm hdiag (triangleSlices_commute hdiag nh) F
      (commonActiveTheorem P L hdiag nh X hX F), rfl, rfl, rfl,
    fun _ _ => ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩⟩

/-- **Lemma 35.6**, existence form. -/
theorem nonempty_hiddenLaw (hdiag : ∀ a, L.core a a = 1) (nh : ¬ IsTuringHard P)
    (hX : IsExtremalPump P L X) : Nonempty (HiddenLaw P L X) := by
  obtain ⟨F⟩ := factorForm hdiag nh hX
  obtain ⟨H, -⟩ := hiddenLaw hdiag nh hX F
  exact ⟨H⟩

/-- The nonnegative class property of every real, nonnegative, symmetric even gadget value
(Lemma 31.2(a)). -/
theorem nonnegativeClass (nh : ¬ IsTuringHard P) :
    ∀ Y : Matrix (Fin L.order) (Fin L.order) ℝ, (∃ T ∈ Lib P L 0 0, ∃ c : ℂ, c ≠ 0 ∧
      (res P L T).map P.field.complexEmbedding = c • Y.map Complex.ofRealHom) →
        (∀ i j, 0 ≤ Y i j) → (∀ i j, Y i j = Y j i) →
          PlanarHom.Structures.NonnegativeClass Y :=
  class_actual_nonneg_theorem P L nh

/-- The Gram test of the diagonal middle blocks (Lemma 35.6). -/
theorem gramTransitive (nh : ¬ IsTuringHard P) (hX : IsExtremalPump P L X) (H : HiddenLaw P L X)
    (i : Fin H.h) (p : Fin H.s) : GramTransitive (H.ρ i) (H.blockG i p) :=
  H.gramTransitive_blockG hX.1.2 (nonnegativeClass nh) i p

/-- **Lemma 35.6** (the middle matrices `C_gg`): after a further change of signs that depend on
the position only, the hidden law has `C_gg((p, s), (p', s')) = V_g(p, p') i^{|s + s'|}` with
`V_g` symmetric, unimodular, of orthogonal rows and unit diagonal. -/
theorem diagonalHiddenLaw (hdiag : ∀ a, L.core a a = 1) (nh : ¬ IsTuringHard P)
    (hX : IsExtremalPump P L X) (H : HiddenLaw P L X) :
    ∃ D : DiagonalHiddenLaw P L X, ∃ (σ : Fin H.h → Fin H.s × Cube H.e → ℂ)
      (hσ : ∀ i Z, σ i Z = 1 ∨ σ i Z = -1), D.toHiddenLaw = H.signGauge σ hσ :=
  exists_diagonalHiddenLaw H hdiag hX.1.2 (nonnegativeClass nh)

/-- **Lemma 35.6**, existence form. -/
theorem nonempty_diagonalHiddenLaw (hdiag : ∀ a, L.core a a = 1) (nh : ¬ IsTuringHard P)
    (hX : IsExtremalPump P L X) : Nonempty (DiagonalHiddenLaw P L X) := by
  obtain ⟨H⟩ := nonempty_hiddenLaw hdiag nh hX
  obtain ⟨D, -⟩ := diagonalHiddenLaw hdiag nh hX H
  exact ⟨D⟩

/-- **Lemma 35.8** (the squares separate): for the middle matrices of every diagonal hidden law,
`(C_gg'(X, (p', s')) C_gg'(X₁, (p', s'₁)))² = (C_gg'(X, (p', s'₁)) C_gg'(X₁, (p', s')))²`. -/
theorem columnSeparation (hdiag : ∀ a, L.core a a = 1) (nh : ¬ IsTuringHard P)
    (hX : IsExtremalPump P L X) (D : DiagonalHiddenLaw P L X) : ColumnSeparation D :=
  separation_of D hdiag hX
    (binaryTorsion_of L SymPlGH.Structure.Rectangular.scalarInsertion
      SymPlGH.Structure.Rectangular.p96Binary p97 gridStructure nh)

end SymPlGH.Paper.Coordinates
