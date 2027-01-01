module

public import SymPlGH.Hardness.Ordinary.Chart.ToChart
public import SymPlGH.Hardness.Ordinary.Chart.FactorHidden

/-!
# The separated chart from the factor form (Theorem 35.1)

Sections 34 and 35. From the factor form
of the saturated chart with the common active matrix, commuting
triangle slices, the planar nonnegative theorem for actual class
binaries and the separation of the middle blocks, the selected
pump has a separated chart (`exists_separatedChart_of_factorForm`). The chart
keeps the outer, residual and active classes of the factor form, and its
gauge is that of the hidden law of the factor form times a sign constant on
the classes of `E`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Chart

open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open SymPlGH.Hardness.Ordinary SymPlGH.Evaluation.Parity
open scoped BigOperators Matrix ComplexConjugate

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}

/-- The outer, residual and active classes of a labelling agree with those of
the factor form. -/
def SameClasses {h s e : ℕ} (label : Fin L.order ≃ Fin h × Fin s × Cube e × Fin h)
    (F : FactorForm P L X) : Prop :=
  ∀ u v, ((label u).1 = (label v).1 ↔ (F.label u).1 = (F.label v).1) ∧
    ((label u).2.1 = (label v).2.1 ↔ (F.label u).2.1 = (F.label v).2.1) ∧
    ((label u).2.2.1 = (label v).2.2.1 ↔ (F.label u).2.2.1 = (F.label v).2.2.1)

/-- With unit diagonal and commuting triangle slices, the hidden law of a factor form with a common
    active matrix has the off-diagonal factor form. -/
theorem FactorForm.off_diagonal_factor (hdiag : ∀ a, L.core a a = 1)
    (comm : ∀ c d, Commute ((triangleDataOfLift L hdiag).U c) ((triangleDataOfLift L hdiag).U d))
    (F : FactorForm P L X) (hcom : CommonActiveMatrix X F.label) :
    OffDiagonalFactor (hiddenLawOfFactorForm hdiag comm F hcom) := by
  intro i j
  refine ⟨fun Z => F.γ i j Z, fun W => F.γ j i W, F.A i j, F.B i j, fun Z => F.γ_unit i j Z,
    fun W => F.γ_unit j i W, F.A_unit i j, F.B_unit i j, F.B_graded i j, fun Z W => ?_⟩
  change F.middle i j Z W = _
  simp only [FactorForm.middle]
  ring

/-- **(Theorem 35.1)**: the separated chart, from the factor form. -/
theorem exists_separatedChart_of_factorForm (hdiag : ∀ a, L.core a a = 1)
    (comm : ∀ c d, Commute ((triangleDataOfLift L hdiag).U c) ((triangleDataOfLift L hdiag).U d))
    (F : FactorForm P L X) (hcom : CommonActiveMatrix X F.label)
    (hX : ∃ T ∈ Lib P L 0 0, ∃ c : ℂ, c ≠ 0 ∧
      (res P L T).map P.field.complexEmbedding = c • X.map Complex.ofRealHom)
    (nn : ∀ a b, 0 ≤ X a b)
    (hI1 : ∀ Y : Matrix (Fin L.order) (Fin L.order) ℝ, (∃ T ∈ Lib P L 0 0, ∃ c : ℂ, c ≠ 0 ∧
      (res P L T).map P.field.complexEmbedding = c • Y.map Complex.ofRealHom) →
        (∀ i j, 0 ≤ Y i j) → (∀ i j, Y i j = Y j i) →
          PlanarHom.Structures.NonnegativeClass Y)
    (hsep : ∀ D : DiagonalHiddenLaw P L X, ColumnSeparation D) :
    ∃ C : SeparatedChart P L X, SameClasses C.label F ∧
      ∃ σ : Fin L.order → ℂ, (∀ u, σ u = 1 ∨ σ u = -1) ∧
        (∀ u v, (F.label u).1 = (F.label v).1 → (F.label u).2.1 = (F.label v).2.1 →
          (F.label u).2.2.1 = (F.label v).2.2.1 → σ u = σ v) ∧
        ∀ u, C.gauge u = (hiddenLawOfFactorForm hdiag comm F hcom).gauge u * σ u := by
  set H := hiddenLawOfFactorForm hdiag comm F hcom
  obtain ⟨D, σ', hσ', hD⟩ := exists_diagonalHiddenLaw H hdiag hX hI1
  have hF : OffDiagonalFactor D.toHiddenLaw := hD ▸ HiddenLaw.OffDiagonalFactor.signGauge
    (F.off_diagonal_factor hdiag comm hcom) σ' hσ'
  -- classes of `D`
  have hcls : SameClasses D.label F := by
    have h0 : SameClasses (H.signGauge σ' hσ').label F := fun u v => ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩
    have : ∀ K : HiddenLaw P L X, K = H.signGauge σ' hσ' → SameClasses K.label F := by
      rintro K rfl; exact h0
    exact this D.toHiddenLaw hD
  have hgauge : ∀ u, D.gauge u = H.gauge u * σ' (H.label u).1 ((H.label u).2.1, (H.label u).2.2.1) := by
    intro u
    have := congrArg (fun K : HiddenLaw P L X => K.gauge u) hD
    exact this
  -- separation, residual form, fusion
  obtain ⟨perm, hperm1, hres⟩ := D.residualForm hF (hsep D)
  set sc : ℂ := (triangleDataOfLift L hdiag).scale
  have hsc : sc ≠ 0 := (triangleDataOfLift L hdiag).scale_ne_zero
  have comm' : ∀ c d, Commute (SymPlGH.ProjectingSpider.triangleSlice L.core sc c)
      (SymPlGH.ProjectingSpider.triangleSlice L.core sc d) := comm
  have hchar := D.res_character hres sc hsc comm'
  have hfus : ∀ i j k, IsQuadPhase (D.fv i j k D.p₀) := fun i j k =>
    (D.fusion_of_comm hres sc hsc comm' i j k).2 D.p₀
  have hdiam : ∀ u v, realDiam L.core X u = realDiam L.core X v ↔
      (D.label u).1 = (D.label v).1 ∧ (D.label u).2.2.1 = (D.label v).2.2.1 := by
    intro u v
    rw [F.diam_twin u v, (hcls u v).1, (hcls u v).2.2]
  refine ⟨DiagonalHiddenLaw.toSeparatedChart hperm1 hres hchar hfus nn hdiam, ?_,
    fun u => σ' (H.label u).1 ((H.label u).2.1, (H.label u).2.2.1), fun u => hσ' _ _, ?_, hgauge⟩
  · intro u v
    simp only [DiagonalHiddenLaw.toSeparatedChart, DiagonalHiddenLaw.shiftLabel]
    exact hcls u v
  · intro u v h1 h2 h3
    have e1 : (H.label u).1 = (H.label v).1 := h1
    have e2 : (H.label u).2.1 = (H.label v).2.1 := h2
    have e3 : (H.label u).2.2.1 = (H.label v).2.2.1 := h3
    simp only [e1, e2, e3]

/-- **(Lemma 34.6)** as a theorem: at the selected pump every factor form has the
common active matrix. -/
def CommonActiveTheorem : Prop :=
  ∀ {q : ℕ} (P : Presentation q) (L : OrdLift P), (∀ a, L.core a a = 1) → ¬ IsTuringHard P →
    ∀ X, IsExtremalPump P L X → ∀ F : FactorForm P L X, CommonActiveMatrix X F.label

/-- **(for Theorem 35.1)** (Theorem 33.4 with T64(a)): at a nonhard lift with normalized
diagonal the triangle slices commute. -/
def TriangleCommuteTheorem : Prop :=
  ∀ {q : ℕ} (P : Presentation q) (L : OrdLift P) (hdiag : ∀ a, L.core a a = 1),
    ¬ IsTuringHard P → ∀ c d, Commute ((triangleDataOfLift L hdiag).U c)
      ((triangleDataOfLift L hdiag).U d)

/-- **The planar nonnegative theorem for actual class binaries** (for Theorem 35.1): real
nonnegative symmetric class matrices of even actual binaries
are in the nonnegative class of Liu–Meng Theorem 1.1. -/
def ClassActualNonnegTheorem : Prop :=
  ∀ {q : ℕ} (P : Presentation q) (L : OrdLift P), ¬ IsTuringHard P →
    ∀ Y : Matrix (Fin L.order) (Fin L.order) ℝ, (∃ T ∈ Lib P L 0 0, ∃ c : ℂ, c ≠ 0 ∧
      (res P L T).map P.field.complexEmbedding = c • Y.map Complex.ofRealHom) →
        (∀ i j, 0 ≤ Y i j) → (∀ i j, Y i j = Y j i) → PlanarHom.Structures.NonnegativeClass Y

/-- **(Lemma 35.8)** as a theorem: at the selected pump every diagonal hidden law
has column separation. -/
def ColumnSeparationTheorem : Prop :=
  ∀ {q : ℕ} (P : Presentation q) (L : OrdLift P), (∀ a, L.core a a = 1) → 2 ≤ L.order →
    ¬ IsTuringHard P → ∀ X, IsExtremalPump P L X → ∀ D : DiagonalHiddenLaw P L X, ColumnSeparation D

/-- **(Theorem 35.1)** (`SeparatedChartTheorem`) from the factor form (3.4(f)),
the common active matrix (3.4(i)), commuting triangles (3.2(d)), the planar
nonnegative theorem (2.2) and the separation of the middle blocks (3.6(f)). -/
theorem separatedChartTheorem_of (hFF : FactorFormTheorem) (hCA : CommonActiveTheorem)
    (hTC : TriangleCommuteTheorem) (hI1 : ClassActualNonnegTheorem)
    (hCS : ColumnSeparationTheorem) : SeparatedChartTheorem := by
  intro q P L hdiag hord nh X hX
  obtain ⟨F⟩ := hFF P L hdiag hord nh X hX
  obtain ⟨C, -⟩ := exists_separatedChart_of_factorForm hdiag (hTC P L hdiag nh) F
    (hCA P L hdiag nh X hX F) hX.1.2 hX.1.1.1 (hI1 P L nh) (hCS P L hdiag hord nh X hX)
  exact ⟨C⟩

end SymPlGH.Hardness.Ordinary.Chart
