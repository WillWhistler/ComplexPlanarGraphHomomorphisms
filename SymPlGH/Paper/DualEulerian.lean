module

public import SymPlGH.Hardness.Ordinary.OrdinaryNecessityClosed
public import SymPlGH.Evaluation.Parity.BTwoEntries
public import SymPlGH.Hardness.Ordinary.Channel.WordBridge
public import SymPlGH.Problem.SelectorPresentation
public import SymPlGH.Problem.SelectorEvenAdaptiveTransport
public import SymPlGH.Problem.TruthTableAdaptiveEmbedding

@[expose] public section

attribute [local simp] Function.swap

/-!
# The Hadamard factor has a dual, and Eulerian graphs

`slices_commute_of_notHard`: at an ordinary lift of a presentation that is
not hard, with unit diagonal core `H`, the triangle slices of `H` commute
(the theorem that `H` has a dual, assembled from the top channel level
`exists_top_universalAt` and `triangleSlices_commute_of_top`).

The consequence for Eulerian graphs. Let `U` be a symmetric Hadamard matrix
with unit diagonal and entries roots of unity. The matrix
`U ⊗ [[1, -1], [-1, 1]]` (`selectorPresentation U`) is an ordinary sheet
with core `U`, twin classes of size two and phases `±1` (`selectorLift`). On
a plane graph its value is `2^|V|` times the value of `U` if every degree is
even and `0` otherwise (`selectorPresentation_value_eq_evenValue`). Hence if
the slices of `U` do not commute, the problem of `U ⊗ [[1, -1], [-1, 1]]` is
hard (`selectorPresentation_isTuringHard_of_noDual`), and so is the problem
of `U` on plane graphs all of whose degrees are even: every counting problem
has a structured adaptive reduction to the even-degree value of `U`
(`evenStructuredHard_of_noDual`).
-/

noncomputable section

namespace SymPlGH.Paper.DualEulerian

open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Hardness.Ordinary SymPlGH.Hardness.Ordinary.Channel SymPlGH.Evaluation.Parity
open SymPlGH PlanarHom.Complexity
open scoped Matrix

/-- **The Hadamard factor has a dual**: at an ordinary lift of a presentation
that is not hard, with unit diagonal core, the triangle slices of the core
commute. -/
theorem slices_commute_of_notHard {q : ℕ} (P : Presentation q) (L : OrdLift P)
    (hdiag : ∀ a, L.core a a = 1) (nh : ¬ IsTuringHard P) (c d : Fin L.order) :
    Commute (slice L.core c) (slice L.core d) := by
  obtain ⟨Top, hT, univ⟩ := exists_top_universalAt crossedTestsStatement
    SymPlGH.Hardness.Sorted.Cycles.Extract.matchgateExtraction
    (fun _ C => SymPlGH.Hardness.Sorted.Cycles.cut_binaries C) P L hdiag nh
  have h := triangleSlices_commute_of_top L hdiag Top hT univ c d
  have hc : slice L.core c = (triangleDataOfLift L hdiag).scale •
    (triangleDataOfLift L hdiag).U c :=
    TriangleBridge.slice_eq_smul (triangleDataOfLift L hdiag) c
  have hd : slice L.core d = (triangleDataOfLift L hdiag).scale •
    (triangleDataOfLift L hdiag).U d :=
    TriangleBridge.slice_eq_smul (triangleDataOfLift L hdiag) d
  rw [hc, hd]
  exact (h.smul_left _).smul_right _

variable {m : ℕ} (U : Presentation m)

/-- The complex matrix of a presentation. -/
def complexMatrix : Matrix (Fin m) (Fin m) ℂ :=
  fun a b => U.field.complexEmbedding (U.interaction.table a b)

/-- The pairs with a given first coordinate, read by their second coordinate. -/
def fibreEquivBool (a : Fin m) : {p : Fin m × Bool // p.1 = a} ≃ Bool where
  toFun p := p.1.2
  invFun b := ⟨(a, b), rfl⟩
  left_inv p := Subtype.ext (Prod.ext p.2.symm rfl)
  right_inv _ := rfl

/-- Every twin class of the selector colours has two colours. -/
theorem selector_card_fibre (a : Fin m) :
    Fintype.card {x : Fin (m * 2) // (selectorColourEquiv m x).1 = a} = 2 := by
  rw [Fintype.card_congr ((selectorColourEquiv m).subtypeEquiv fun _ => Iff.rfl :
    {x : Fin (m * 2) // (selectorColourEquiv m x).1 = a} ≃ {p : Fin m × Bool // p.1 = a}),
    Fintype.card_congr (fibreEquivBool a), Fintype.card_bool]

theorem selectorSign_sq (b : Bool) : (selectorSign b : ℂ) ^ 2 = 1 := by
  cases b <;> simp [selectorSign]

theorem complexEmbedding_selectorSign (b : Bool) :
    U.field.complexEmbedding (selectorSign b) = (selectorSign b : ℂ) := by
  cases b <;> simp [selectorSign]

/-- **`U ⊗ [[1, -1], [-1, 1]]` is an ordinary sheet with core `U`**, for a
symmetric matrix `U` with entries roots of unity and `U Uᴴ = m I`: twin
classes `{(a, false), (a, true)}`, phases `±1`, scale one. -/
def selectorLift (hm : 0 < m) (hroot : ∀ a b, ∃ n, 0 < n ∧ complexMatrix U a b ^ n = 1)
    (hhad : complexMatrix U * (complexMatrix U)ᴴ = (m : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)) :
    OrdLift (selectorPresentation U) where
  order := m
  order_pos := hm
  rowClass x := (selectorColourEquiv m x).1
  colClass x := (selectorColourEquiv m x).1
  rowSize := 2
  colSize := 2
  rowSize_pos := two_pos
  colSize_pos := two_pos
  row_card a := selector_card_fibre a
  col_card a := selector_card_fibre a
  scale := 1
  scale_ne_zero := one_ne_zero
  rowPhase x := selectorSign (selectorColourEquiv m x).2
  colPhase x := selectorSign (selectorColourEquiv m x).2
  core := complexMatrix U
  rowPhase_torsion x := ⟨2, two_pos, selectorSign_sq _⟩
  colPhase_torsion x := ⟨2, two_pos, selectorSign_sq _⟩
  core_torsion := hroot
  hadamard := hhad
  entry x y := by
    change U.field.complexEmbedding
      (U.interaction.table (selectorColourEquiv m x).1 (selectorColourEquiv m y).1 *
        selectorSign (selectorColourEquiv m x).2 * selectorSign (selectorColourEquiv m y).2) = _
    rw [map_mul, map_mul, complexEmbedding_selectorSign, complexEmbedding_selectorSign]
    simp only [complexMatrix]
    ring
  class_eq := rfl
  phase_eq := rfl
  core_symmetric := by
    ext a b
    simp only [Matrix.transpose_apply, complexMatrix, U.interaction.symmetric]

/-- **Without a dual, `U ⊗ [[1, -1], [-1, 1]]` is hard**: for a symmetric
Hadamard matrix `U` with unit diagonal and entries roots of unity whose
slices do not all commute, the problem of the nonbipartite twinned matrix
`U ⊗ [[1, -1], [-1, 1]]` is hard. -/
theorem selectorPresentation_isTuringHard_of_noDual
    (hroot : ∀ a b, ∃ n, 0 < n ∧ complexMatrix U a b ^ n = 1)
    (hhad : complexMatrix U * (complexMatrix U)ᴴ = (m : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ))
    (hdiag : ∀ a, U.interaction.table a a = 1)
    (nodual : ¬ ∀ c d, Commute (slice (complexMatrix U) c) (slice (complexMatrix U) d)) :
    IsTuringHard (selectorPresentation U) := by
  by_contra nh
  apply nodual
  intro c d
  have hm : 0 < m := Fin.pos c
  have hdiagL : ∀ a, (selectorLift U hm hroot hhad).core a a = 1 := fun a => by
    change U.field.complexEmbedding (U.interaction.table a a) = 1
    exact (congrArg U.field.complexEmbedding (hdiag a)).trans (map_one _)
  exact slices_commute_of_notHard _ (selectorLift U hm hroot hhad) hdiagL nh c d

/-- **Hardness on plane graphs with all degrees even**: every counting
problem has a structured adaptive reduction to the value of `U` on plane
graphs all of whose degrees are even. -/
def EvenStructuredHard {q : ℕ} (P : Presentation q) : Prop :=
  ∀ problem : CountingProblem,
    Nonempty (Reduction.Exact.StructuredAdaptiveFiniteQuery
      bitstringEncoding evenGHBits.toFinEncoding natBitEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding problem.count (evenValue P))

/-- Hardness of `P ⊗ [[1, -1], [-1, 1]]` is hardness of `P` on plane graphs
with all degrees even. -/
theorem evenStructuredHard_of_selector {q : ℕ} (P : Presentation q)
    (h : IsTuringHard (selectorPresentation P)) : EvenStructuredHard P := fun problem =>
  (structuredAdaptive_selector_iff_even P ([] : List Bool)).mp
    ((isTuringHard_iff_structuredGHAdaptive (selectorPresentation P)).mp h problem)

/-- **The problem of a symmetric Hadamard matrix without a dual on Eulerian
plane graphs**: if the slices of `U` (symmetric, unit diagonal, entries
roots of unity, `U Uᴴ = m I`) do not all commute, then the value of
`U ⊗ [[1, -1], [-1, 1]]` on a plane graph is `2^|V|` times the value of `U`
when every degree is even and `0` otherwise, this problem is hard, and the
problem of `U` on plane graphs with all degrees even is hard. -/
theorem evenStructuredHard_of_noDual
    (hroot : ∀ a b, ∃ n, 0 < n ∧ complexMatrix U a b ^ n = 1)
    (hhad : complexMatrix U * (complexMatrix U)ᴴ = (m : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ))
    (hdiag : ∀ a, U.interaction.table a a = 1)
    (nodual : ¬ ∀ c d, Commute (slice (complexMatrix U) c) (slice (complexMatrix U) d)) :
    (∀ input : PlaneGraphInput, value (selectorPresentation U) input =
      if GraphCode.EvenDegree input.val (Classical.choose input.property) then
        (2 : U.field.K) ^ input.val.vertices * value U input else 0) ∧
      IsTuringHard (selectorPresentation U) ∧ EvenStructuredHard U :=
  have h := selectorPresentation_isTuringHard_of_noDual U hroot hhad hdiag nodual
  ⟨selectorPresentation_value_eq_evenValue U, h, evenStructuredHard_of_selector U h⟩

end SymPlGH.Paper.DualEulerian
