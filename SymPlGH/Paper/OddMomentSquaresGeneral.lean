module

public import SymPlGH.Paper.OddMomentSquaresPrinted
public import SymPlGH.Paper.OddMomentBalancedCups
public import SymPlGH.Paper.OddMomentEnvelopeDuals
public import SymPlGH.Decision.Spaces.Pair.CentralUnits
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.RetractDuality

/-!
# Lemma 43.6, squares reduce, for a family whose scalars have several minimal projections

The family of Lemma 43.6 is a family of maps between strings, closed under composition, juxtaposition, adjoints,
linear combinations and the ranges of its projections: a linear monoidal dagger category `C` with faithful positive
functionals (`rows`), finite-dimensional spaces of maps, ranges of projections and orthogonal sums. It is generated,
as to its wires, by wires `P` (`GeneratedByWires`): every wire is carried isometrically into an orthogonal sum of
strings of the wires `P`. The maps of the empty string, the scalars, may have several minimal projections.

* **Duals.** A wire carried isometrically into a wire with a dual has a dual (`exists_pair_of_isometry`): the mate
  of the projection of the range is an idempotent of the dual, whose range, split through the range of its image
  projection, is the dual of the range (`pairOfRetract`, by the restricted snakes `retract_zig`, `retract_zag`). So every wire of the family has a dual
  (`exists_pair_of_generated`), and by the step *Balanced cups* balanced cups (`balancedStandardPairs`), with which
  the mate of a unitary map is unitary.
* **The setting.** The wires `Z_P` and their duals with the balanced cups and the passages of the duals are central
  letters with central cups (`centralWithDuals`, `withDualsDuals`); with the scalars commuting with every wire on
  both sides being the numbers they are a setting of central wires (`genSetup`).
* **Lemma 43.6** (`squares_reduce_family`): the three clauses of the print, by `squares_reduce_printed_of_setting`,
  whose exchangeable wire is read on each minimal projection of the scalars.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.OddMoment

open CategoryTheory MonoidalCategory
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Tensor.Symmetry
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Pair
open SymPlGH.Decision.Spaces.Sharp

universe u v


section Family

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- **The dual of a retract**: for a pair `P` of `X`, a retract `(i, p)` of `X` with idempotent `e = p i`, and a
retract `(a, b)` of the dual with idempotent the mate of `e`, the cups `s (p ⊗ b)` and the caps `(a ⊗ i) r^*`. -/
def pairOfRetract {X Y W : C} (P : ConjugatePair d X) (i : Y ⟶ X) (p : X ⟶ Y) (hip : i ≫ p = 𝟙 Y)
    (a : W ⟶ P.dual) (b : P.dual ⟶ W) (hab : a ≫ b = 𝟙 W) (hba : b ≫ a = rmate P P (p ≫ i)) :
    ConjugatePair d Y where
  dual := W
  s := P.s ≫ (p ⊗ₘ b)
  r := d.adjoint ((a ⊗ₘ i) ≫ d.adjoint P.r)
  zig := by
    rw [d.adjoint_adjoint]
    exact SymPlGH.Evaluation.Odd.Detectors.Alpha.retract_zig P.s (d.adjoint P.r) i p a b P.zig hab
      (by rw [hba]; exact (Sph.cup_rmate P P (p ≫ i)).symm)
  zag := by
    rw [d.adjoint_adjoint]
    exact SymPlGH.Evaluation.Odd.Detectors.Alpha.retract_zag P.s (d.adjoint P.r) i p a b P.zag hip
      (by rw [hba]; exact (Sph.cup_rmate P P (p ≫ i)).symm)

/-- **A wire carried isometrically into a wire with a dual has a dual** (Section 43, step *Balanced cups*: the range
of a projection has cups): the mate of the projection of the range is an idempotent of the dual; it splits through
the range of its image projection. -/
theorem exists_pair_of_isometry (rows : ∀ A : C, d.toComplexDagger.RowState A)
    [∀ A B : C, FiniteDimensional ℂ (A ⟶ B)] (ranges : HasProjectionRanges d.toComplexDagger) {X Y : C}
    (P : ConjugatePair d X) (ι : Y ⟶ X) (hι : ι ≫ d.adjoint ι = 𝟙 Y) : Nonempty (ConjugatePair d Y) := by
  set e' := rmate P P (d.adjoint ι ≫ ι)
  have he : (d.adjoint ι ≫ ι) ≫ (d.adjoint ι ≫ ι) = d.adjoint ι ≫ ι := by
    rw [Category.assoc, reassoc_of% hι]
  have he' : e' ≫ e' = e' := by rw [← Sph.rmate_comp, he]
  obtain ⟨q, hqq, hqs, h1, h2⟩ := exists_imageProjection (rows P.dual) e' he'
  obtain ⟨W, a, b₀, hab₀, hba₀⟩ := ranges P.dual q hqq hqs
  have haq : a ≫ q = a := by rw [← hba₀, ← Category.assoc, hab₀, Category.id_comp]
  have hae : a ≫ e' = a := by rw [← haq, Category.assoc, h2, haq]
  refine ⟨pairOfRetract P ι (d.adjoint ι) hι a (e' ≫ b₀) ?_ ?_⟩
  · rw [← Category.assoc, hae, hab₀]
  · rw [Category.assoc, hba₀, h1]

/-- The pair of a string of self-dual wires: the nested pairs. -/
def listPair {Γ : Type} (Pc : Γ → C) (selfDual : ∀ p, ExactPairing (Pc p) (Pc p)) :
    ∀ w : List Γ, ConjugatePair d (listObj Pc w)
  | [] => ConjugatePair.ofExactPairing (X := 𝟙_ C) (𝟙_ C)
  | q :: w => (letI := selfDual q; ConjugatePair.ofExactPairing (X := Pc q) (Pc q)).tensorPair (listPair Pc selfDual w)

variable (d) in
/-- **The family is generated, as to its wires, by the wires `P`**: every wire is carried isometrically into an
orthogonal sum of strings of the wires `P`. -/
def GeneratedByWires {Γ : Type} (Pc : Γ → C) : Prop :=
  ∀ X : C, ∃ (n : ℕ) (w : Fin n → List Γ) (S : C) (_ : OrthDecomp d S n (fun j => listObj Pc (w j)))
    (ι : X ⟶ S), ι ≫ d.adjoint ι = 𝟙 X

/-- **Every wire of a family generated by self-dual wires has a dual** (Section 43, step *Balanced cups*): the
wires `P` by hypothesis, the strings the nested cups, the orthogonal sums the sums of the cups, and the ranges the
cups of `exists_pair_of_isometry`. -/
theorem exists_pair_of_generated (rows : ∀ A : C, d.toComplexDagger.RowState A)
    [∀ A B : C, FiniteDimensional ℂ (A ⟶ B)] (ranges : HasProjectionRanges d.toComplexDagger)
    (sums : HasOrthSums d) {Γ : Type} (Pc : Γ → C) (selfDual : ∀ p, ExactPairing (Pc p) (Pc p))
    (hgen : GeneratedByWires d Pc) (X : C) : Nonempty (ConjugatePair d X) := by
  obtain ⟨n, w, S, O, ι, hι⟩ := hgen X
  obtain ⟨Sb, ⟨O'⟩⟩ := sums n (fun j => (listPair (d := d) Pc selfDual (w j)).dual)
  exact exists_pair_of_isometry rows ranges (ConjugatePair.directSum (fun j => listPair Pc selfDual (w j)) O O') ι hι

/-- **The setting of central wires** of a family whose scalars commuting with every wire on both sides are the
numbers. -/
def genSetup (rows : ∀ A : C, d.toComplexDagger.RowState A) (fin : ∀ A B : C, FiniteDimensional ℂ (A ⟶ B))
    (ne : 𝟙 (𝟙_ C) ≠ 0)
    (hcu : ∀ f : 𝟙_ C ⟶ 𝟙_ C, IsCentralUnit f → ∃ c : ℂ, f = c • 𝟙 _)
    {Λ : Type} {Zl : Λ → C} (Z : CentralLetters Zl d) (Q : CentralDuals Z) : PairSetup d Zl where
  Z := Z
  Q := Q
  rows := rows
  fin := fin
  ne := ne
  hcu := fun f hf => hcu f (isCentralUnit_of_crossing hf)

/-- **Lemma 43.6, squares reduce**, for a family in which every wire has a dual: the clauses of the print with
the balanced cups of the step *Balanced cups* (`squares_reduce_family`). -/
theorem squares_reduce_of_duals (rows : ∀ A : C, d.toComplexDagger.RowState A)
    (fin : ∀ A B : C, FiniteDimensional ℂ (A ⟶ B)) (ranges : HasProjectionRanges d.toComplexDagger)
    (sums : HasOrthSums d) (ne : 𝟙 (𝟙_ C) ≠ 0)
    (hcu : ∀ f : 𝟙_ C ⟶ 𝟙_ C, IsCentralUnit f → ∃ c : ℂ, f = c • 𝟙 _)
    (hpair : ∀ X : C, Nonempty (ConjugatePair d X))
    {Γ : Type} [Fintype Γ] [LinearOrder Γ] (Pc : Γ → C) (selfDual : ∀ p, ExactPairing (Pc p) (Pc p))
    {Λ : Type} {Zl : Λ → C} (Z : CentralLetters Zl d) (lt : Γ → Λ)
    (hPD : PairData d Pc (fun p => Zl (lt p))) (sz : C → ℕ) (hszt : ∀ X Y : C, sz (X ⊗ Y) ≤ sz X * sz Y)
    (hhom : ∀ X : C, Module.finrank ℂ (𝟙_ C ⟶ X) ≤ sz X) :
    ∃ S : StandardPairs d,
      SquaresReducePrinted (genSetup rows fin ne hcu (centralWithDuals Z S) (withDualsDuals Z S)) (Sum.map lt lt)
        sums Pc Sum.inl := by
  have : ∀ A B : C, FiniteDimensional ℂ (A ⟶ B) := fin
  let S := balancedStandardPairs d rows ranges sums hpair
  exact ⟨S, squares_reduce_printed_of_setting (genSetup rows fin ne hcu (centralWithDuals Z S) (withDualsDuals Z S))
    (Sum.map lt lt) sums Pc Sum.inl hPD selfDual sz hszt hhom⟩

/-- **Lemma 43.6, squares reduce**, for a family of maps between strings closed under composition, juxtaposition,
adjoints, linear combinations and the ranges of its projections (`rows`, `fin`, `ranges`, `sums`), whose scalars
may have several minimal projections, the scalars that commute with every wire on both sides being the numbers
(`hcu`). Let the family be generated, as to its wires, by finitely many wires `P` (`Pc`, `hgen`), each dual to
itself by cups of the family that satisfy the two zigzag identities (`selfDual`), any two of which can be reordered
by a unitary map. For each `P` let there be a wire `Z_P` (`Zl (lt P)`) that every wire passes by unitary maps with
which all maps of the family commute, two of the wires `Z` passing each other twice trivially (`Z`), and an isometry
`P P → Z_P P` (`hPD`); the wires have sizes bounding their vectors (`sz`, the dimension). Let `Y` be the sum of the
wires `Z_P` and their duals, with balanced cups (`S`, `centralWithDuals Z S`). Then the three clauses (a) to (c) of
the print hold (`SquaresReducePrinted`); the exchangeable wire of (a) is read on each minimal projection of the
scalars. -/
theorem squares_reduce_family (rows : ∀ A : C, d.toComplexDagger.RowState A)
    (fin : ∀ A B : C, FiniteDimensional ℂ (A ⟶ B)) (ranges : HasProjectionRanges d.toComplexDagger)
    (sums : HasOrthSums d) (ne : 𝟙 (𝟙_ C) ≠ 0)
    (hcu : ∀ f : 𝟙_ C ⟶ 𝟙_ C, IsCentralUnit f → ∃ c : ℂ, f = c • 𝟙 _)
    {Γ : Type} [Fintype Γ] [LinearOrder Γ] (Pc : Γ → C) (selfDual : ∀ p, ExactPairing (Pc p) (Pc p))
    (hgen : GeneratedByWires d Pc) {Λ : Type} {Zl : Λ → C} (Z : CentralLetters Zl d) (lt : Γ → Λ)
    (hPD : PairData d Pc (fun p => Zl (lt p))) (sz : C → ℕ) (hszt : ∀ X Y : C, sz (X ⊗ Y) ≤ sz X * sz Y)
    (hhom : ∀ X : C, Module.finrank ℂ (𝟙_ C ⟶ X) ≤ sz X) :
    ∃ S : StandardPairs d,
      SquaresReducePrinted (genSetup rows fin ne hcu (centralWithDuals Z S) (withDualsDuals Z S)) (Sum.map lt lt)
        sums Pc Sum.inl := by
  have : ∀ A B : C, FiniteDimensional ℂ (A ⟶ B) := fin
  exact squares_reduce_of_duals rows fin ranges sums ne hcu
    (exists_pair_of_generated rows ranges sums Pc selfDual hgen) Pc selfDual Z lt hPD sz hszt hhom

end Family

end SymPlGH.Paper.OddMoment
