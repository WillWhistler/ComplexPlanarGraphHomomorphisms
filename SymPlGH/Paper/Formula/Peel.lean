module

public import SymPlGH.Paper.Formula.OrdinaryFormula
public import SymPlGH.Paper.Formula.SortedEvaluation
public import SymPlGH.Structure.Closed

/-!
# Peel the positive part: hard, or one sheet and the evaluation formula

Section 20 and Theorem 4.1. For a zero-free block, in
either mode, either the block is `#P`-hard, or the structural reduction
returns one sheet (a periodic lift) with transfers both ways, and the value
of the block on every plane input is the evaluation formula on the
unchanged graph: a scalar per edge, a local factor per vertex, the value of
the sheet on the same graph, and one signed Ising sum per bit
(`ordinary_hard_or_formula`, `sorted_hard_or_formula`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Formula

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Structure SymPlGH.Structure.Grid
open SymPlGH.Assembly SymPlGH.Core SymPlGH.Problem
open scoped BigOperators

/-- **Peel the positive part, ordinary mode** (Theorem B and Theorem 4.1). A zero-free symmetric
block `P` is `#P`-hard, or
there is a sheet `P₀` with transfers both ways such that on every plane
multigraph the value of `P` is a scalar `c` per edge, times a local factor
`r(deg v)` per vertex, times the value of `P₀` on the same graph, times one
Ising sum with coupling `κ_ν` and sign insertions at `{v : b(deg v)_ν = 1}`
per bit `ν`. -/
theorem ordinary_hard_or_formula {q : ℕ} (P : Presentation q) (hq : 0 < q)
    (zeroFree : ∀ i j, P.interaction.table i j ≠ 0) :
    IsTuringHard P ∨ ∃ (m : ℕ) (P₀ : Presentation m), (EdgeProblem.ordinary P₀).IsSheet ∧
      Transfers (.ordinary P) (.ordinary P₀) ∧
      ∃ (c : ℂ) (R : ℕ → ℂ) (Axis : Type) (_ : Fintype Axis) (κ : Axis → ℂ)
        (b : ℕ → Axis → Bool), ∀ input : PlaneGraphInput,
        P.field.complexEmbedding (value P input) =
          c ^ input.val.edges.length *
            (∏ v, R ((input.val.toGraph (Classical.choose input.property)).degree v)) *
            P₀.field.complexEmbedding (value P₀ input) *
            ∏ ν, siteInsertedIsingSum (input.val.toGraph (Classical.choose input.property))
              (fun _ => κ ν)
              (fun v => b ((input.val.toGraph (Classical.choose input.property)).degree v) ν) := by
  obtain ⟨P', zf, sp, toSpecial, J, hJ, γ, formula⟩ := ordinary_evaluation_formula P hq zeroFree
  by_cases hard : IsTuringHard P
  · exact Or.inl hard
  right
  have notHard' : ¬ IsTuringHard (EdgeProblem.ordinary P').member.2 :=
    toSpecial.not_hard hard
  have pass := m1Pass_of_notHard rectangularRank SymPlGH.Structure.Rectangular.profileNecessity
    (.ordinary P') ⟨hq, hq⟩ zf sp
    notHard'
  obtain ⟨k, power⟩ := exists_liftPower (EdgeProblem.ordinary P').entry hq hq zf sp
  let I : OrdinaryLift.Input q := ⟨P', hq, zf, sp, pass.2, k, power⟩
  have toLift : Transfers (.ordinary P') (.ordinary I.lift) :=
    ⟨I.fp_of_lift, ordinaryLiftReverse I⟩
  obtain ⟨G0, mode⟩ := EdgeProblem.hasPresentation_of_hasGrid
    (gridStructure _ (I.lifted pass.1) (toLift.not_hard notHard'))
  let G := G0.absorb
  have ordinary : G.IsOrdinary := G0.absorb_isOrdinary mode
  have sheet := EdgeProblem.zeroSheet_isSheet (.ordinary I.lift) G (I.lifted pass.1) ordinary
  have toSheet : Transfers (.ordinary I.lift) (EdgeProblem.zeroSheet (.ordinary I.lift) G) :=
    ⟨zeroSheetForward _ G (I.lifted pass.1) ordinary G0.absorb_reduced,
      zeroSheetReverse _ G (I.lifted pass.1) ordinary G0.absorb_reduced⟩
  obtain ⟨R, hR⟩ := formula pass k power G ordinary
  exact ⟨_, ordinaryZeroSheet I.lift G, sheet, (toSpecial.trans toLift).trans toSheet, _, R,
    G.Axis, inferInstance, _, leftCharacter G, hR⟩

/-- Reindexing both shores of a two-shore sum. -/
theorem sortedSum_equiv {X X' Y Y' : Type} [Fintype X] [Fintype X'] [Fintype Y] [Fintype Y']
    (input : SymPlGH.TwoSorted.PlaneInput) (e : X ≃ X') (e' : Y ≃ Y') (T : X' → Y' → ℂ) :
    sortedSum input (fun x y => T (e x) (e' y)) = sortedSum input T := by
  unfold sortedSum
  refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl _) e) _ _ fun σL => ?_
  exact Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl _) e') _ _ fun σR => rfl

/-- The complex value of the zero sheet of a sorted edge as a two-shore sum
over the rows and columns of word zero. -/
theorem sorted_zeroSheet_value {l r : ℕ} (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K)
    (G : GridPresentation (EdgeProblem.entry (.sorted F B)))
    (input : SymPlGH.TwoSorted.PlaneInput) :
    F.complexEmbedding (SymPlGH.TwoSorted.bareValue (SymPlGH.TwoSorted.unmarkedPresentation F
        (fun i j => B (EdgeProblem.zeroRow (S := .sorted F B) G i)
          (EdgeProblem.zeroCol (S := .sorted F B) G j))) input) =
      sortedSum input (fun (i : {i // G.leftWord i = fun _ => false})
        (j : {j // G.rightWord j = fun _ => false}) => EdgeProblem.entry (.sorted F B) i j) := by
  let S : EdgeProblem := .sorted F B
  let rows : Fin (EdgeProblem.zeroRowCount (S := S) G) ≃
      {i : Fin S.rows // G.leftWord i = fun _ => false} :=
    Equiv.ofBijective (fun i => ⟨EdgeProblem.zeroRow (S := S) G i,
        EdgeProblem.zeroRow_word (S := S) G i⟩)
      ⟨fun i j h => EdgeProblem.zeroRow_injective (S := S) G (congrArg Subtype.val h), fun x => by
        obtain ⟨i, hi⟩ := EdgeProblem.zeroRow_onto (S := S) G x.1 x.2
        exact ⟨i, Subtype.ext hi⟩⟩
  let cols : Fin (EdgeProblem.zeroColCount (S := S) G) ≃
      {j : Fin S.cols // G.rightWord j = fun _ => false} :=
    Equiv.ofBijective (fun j => ⟨EdgeProblem.zeroCol (S := S) G j,
        EdgeProblem.zeroCol_word (S := S) G j⟩)
      ⟨fun i j h => EdgeProblem.zeroCol_injective (S := S) G (congrArg Subtype.val h), fun y => by
        obtain ⟨j, hj⟩ := EdgeProblem.zeroCol_onto (S := S) G y.1 y.2
        exact ⟨j, Subtype.ext hj⟩⟩
  rw [complex_bareValue]
  exact sortedSum_equiv input rows cols
    (fun (i : {i // G.leftWord i = fun _ => false}) (j : {j // G.rightWord j = fun _ => false}) =>
      EdgeProblem.entry (.sorted F B) i j)

/-- **Peel the positive part, sorted mode** (Theorem B and Theorem 4.1). A zero-free rectangular
block `A` is `#P`-hard, or there
is a sheet `A₀` with transfers both ways such that on every bipartite plane
input with specified shores the value of `A` is a scalar `c` per edge, times
a local factor `R_s(deg v)` per vertex of shore `s`, times the value of `A₀`
on the same graph, times one Ising sum with coupling `κ_ν` and sign
insertions at `{v : b_{s_v}(deg v)_ν = 1}` per bit `ν`. -/
theorem sorted_hard_or_formula {l r : ℕ} (F : ExactFieldPresentation) (A : Fin l → Fin r → F.K)
    (hl : 0 < l) (hr : 0 < r) (zeroFree : ∀ x y, A x y ≠ 0) :
    IsTuringHard (EdgeProblem.sorted F A).member.2 ∨
      ∃ (l₀ r₀ : ℕ) (A₀ : Fin l₀ → Fin r₀ → F.K), (EdgeProblem.sorted F A₀).IsSheet ∧
        Transfers (.sorted F A) (.sorted F A₀) ∧
        ∃ (c : ℂ) (RL RR : ℕ → ℂ) (Axis : Type) (_ : Fintype Axis) (κ : Axis → ℂ)
          (bL bR : ℕ → Axis → Bool), ∀ input : SymPlGH.TwoSorted.PlaneInput,
          F.complexEmbedding (SymPlGH.TwoSorted.bareValue
              (SymPlGH.TwoSorted.unmarkedPresentation F A) input) =
            c ^ input.val.edges.length *
              (∏ v, Sum.elim (fun _ => RL) (fun _ => RR) v ((sortedGraph input).degree v)) *
              F.complexEmbedding (SymPlGH.TwoSorted.bareValue
                (SymPlGH.TwoSorted.unmarkedPresentation F A₀) input) *
              ∏ ν, siteInsertedIsingSum (sortedGraph input) (fun _ => κ ν)
                (fun v => Sum.elim (fun _ => bL) (fun _ => bR) v
                  ((sortedGraph input).degree v) ν) := by
  obtain ⟨B, zf, sp, toSpecial, J, hJ, γ, formula⟩ :=
    sorted_evaluation_formula F A hl hr zeroFree
  by_cases hard : IsTuringHard (EdgeProblem.sorted F A).member.2
  · exact Or.inl hard
  right
  have notHard' := toSpecial.not_hard hard
  have pass := m1Pass_of_notHard rectangularRank SymPlGH.Structure.Rectangular.profileNecessity
    (.sorted F B) ⟨hl, hr⟩ zf sp
    notHard'
  obtain ⟨k, power⟩ := exists_liftPower (EdgeProblem.sorted F B).entry hl hr zf sp
  let I : SortedLift.Input l r := ⟨F, B, hl, hr, zf, sp, pass.2⟩
  obtain ⟨lifted, toLift, -⟩ := sortedLift_atPower I k power pass.1
  obtain ⟨G0, mode⟩ := EdgeProblem.hasPresentation_of_hasGrid
    (gridStructure _ lifted (toLift.not_hard notHard'))
  let G := G0.absorb
  have mode' : (I.lift k).InMode G := EdgeProblem.inMode_absorb G0 mode
  have sheet := EdgeProblem.zeroSheet_isSheet (I.lift k) G lifted mode'
  have toSheet : Transfers (I.lift k) (EdgeProblem.zeroSheet (I.lift k) G) :=
    ⟨zeroSheetForward _ G lifted mode' G0.absorb_reduced,
      zeroSheetReverse _ G lifted mode' G0.absorb_reduced⟩
  obtain ⟨RL, RR, hR⟩ := formula pass k power G
  let A₀ := fun i j => (I.liftPres k 0).block (EdgeProblem.zeroRow (S := I.lift k) G i)
    (EdgeProblem.zeroCol (S := I.lift k) G j)
  have sheet' : (EdgeProblem.sorted F A₀).IsSheet := sheet
  have toSheet' : Transfers (.sorted F A) (.sorted F A₀) := (toSpecial.trans toLift).trans toSheet
  refine ⟨_, _, A₀, sheet', toSheet', transport (finiteRationalPrimeCharacter J) γ
    G.scale / G.scale,
    RL, RR, G.Axis, inferInstance, fun ν => transport (finiteRationalPrimeCharacter J) γ (G.axis ν),
    leftCharacter G, rightCharacter G, fun input => ?_⟩
  rw [hR input]
  congr 2
  exact (sorted_zeroSheet_value F (I.liftPres k 0).block G input).symm

end SymPlGH.Paper.Formula
