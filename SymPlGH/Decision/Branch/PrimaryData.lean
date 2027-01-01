module

public import SymPlGH.Structure.Primary.MomentLaws
public import SymPlGH.Core.Finite.FiniteGroupCopyQuadraticCoset
public import SymPlGH.Assembly.Sheet
public import SymPlGH.Decision.Branch.PrimCert
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The data of Lemma 45.1 at a sorted sheet

Lemma 45.1(b). In the sorted case these checks are run first. A
failed test rules out physical FRT. At success the reduction of Theorem 11.1 gives one cyclic datum.
`PrimaryData F B` is the outcome of the
calculation of Lemma 45.1 at the sorted edge `B`: a dephased lift `D` with
external scalar `κ`, the split of the core into the character table `A`
of an odd abelian group `G` and a complex Hadamard table `C` of two-power
order, the moment laws of the normalized moments (`MomentLaws`), and the
quadratic test (`g_j` quadratic on its coset), in the form of the
inputs of `exists_paidCyclicEntrance_of_momentLaws` without finiteness,
together with `quadraticLeft` and `quadraticRight`: the odd part of every
normalized moment, raised to the two-power `2^t`, is zero or a quadratic
phase on a coset (`GroupCopyEasyMark`).

`PrimaryDataOf S` asks it of a sorted sheet and nothing of an ordinary one.

`CertMatches w P` says that the outcome `P` is the one described by the certificate
`w` (`PrimCert`): the sizes, periods, classes and split are those of `w`; the
two-power table is `ζ^{cExp}` with `ζ = exp(2πi/2^t)`; for every shore and exponent
`j` below the period, `moments` is `none` exactly when the class moments at `j` vanish
identically, and otherwise `b_j` is the class moment at the class `bLoc`, and at every
two-power label `x` the entry of `moments` is `none` exactly when the column `x`
vanishes, and `some e` when `(W(a,x)/b_j)^p` is `ζ^e` at every nonzero `W(a,x)`,
`p ≡ 0` modulo the odd period and `p ≡ 1` modulo `2^t`. The moments `W` are the
class moments themselves: the normalized moments divide by a moment of the support
chosen by `Classical.choose`, which no certificate can name
(`normalizedMomentAt_eq_div`).
-/

@[expose] public section

namespace SymPlGH.Decision.Branch

open PlanarCounting.Statement SymPlGH.TwoSorted SymPlGH.Assembly

/-- **The outcome of Lemma 45.1** at a sorted edge `B`. -/
structure PrimaryData {l r : ℕ} (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K) where
  q : ℕ
  m : ℕ
  n : ℕ
  D : TwinPhaseCompletionData F l r q q
  κ : F.K
  κ_ne : κ ≠ 0
  factor : ∀ x y, B x y = κ * (D.leftPhase x * D.core (D.leftClass x) (D.rightClass y) * D.rightPhase y)
  A : Matrix (Fin m) (Fin m) F.K
  C : Matrix (Fin n) (Fin n) F.K
  row : Fin q ≃ Fin m × Fin n
  column : Fin q ≃ Fin m × Fin n
  G : Type
  [group : CommGroup G]
  [fintype : Fintype G]
  positive : 0 < q
  oddPeriod : ℕ
  oddPeriodOdd : Odd oddPeriod
  t : ℕ
  tensor : ∀ i j, D.core i j = A (row i).1 (column j).1 * C (row i).2 (column j).2
  outerRoots : ∀ i j, A i j ^ oddPeriod = 1
  innerRoots : ∀ i j, C i j ^ (2 ^ t : ℕ) = 1
  hadC : (C.map F.complexEmbedding).IsHadamard
  oddRows : Fin m ≃ G
  oddColumns : Fin m ≃ (G →* ℂˣ)
  odd : Odd (Nat.card G)
  read : ∀ i j, F.complexEmbedding (A i j) = (oddColumns j (oddRows i) : ℂ)
  parentPeriod : D.period ∣ oddPeriod * 2 ^ t
  roots : ∀ side d i, D.normalizedMomentAt side d i = 0 ∨
    D.normalizedMomentAt side d i ^ (oddPeriod * 2 ^ t) = 1
  laws : D.MomentLaws row column oddRows oddColumns oddPeriod t
  wide : 1 < oddPeriod
  quadraticLeft : ∀ (d : ℕ) (b : Fin n),
    SymPlGH.Core.GroupCopyEasyMark (fun a : Additive G =>
      F.complexEmbedding (D.normalizedMomentAt false d (row.symm (oddRows.symm a.toMul, b))) ^ (2 ^ t))
  quadraticRight : ∀ (d : ℕ) (b : Fin n),
    SymPlGH.Core.GroupCopyEasyMark (fun a : Additive (G →* ℂˣ) =>
      F.complexEmbedding (D.normalizedMomentAt true d (column.symm (oddColumns.symm a.toMul, b))) ^ (2 ^ t))

attribute [instance] PrimaryData.group PrimaryData.fintype

/-- Lemma 45.1 passes at a sorted sheet (no condition in ordinary mode). -/
def PrimaryDataOf : EdgeProblem → Prop
  | .ordinary _ => True
  | .sorted F B => Nonempty (PrimaryData F B)

/-- `ζ = exp(2πi/2^t)`. -/
noncomputable def zetaTwo (t : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / (2 ^ t : ℕ))

/-- The class moments of the dephased datum (`false` rows, `true` columns). -/
noncomputable def classMom {l r q : ℕ} {F : ExactFieldPresentation} (D : TwinPhaseCompletionData F l r q q)
    (side : Bool) (j : ℕ) (i : Fin q) : F.K :=
  if side then classMoment D.rightClass D.rightPhase i j else classMoment D.leftClass D.leftPhase i j

/-- **The outcome `P` is the one described by the certificate `w`.** -/
def CertMatches {l r : ℕ} {F : ExactFieldPresentation} {B : Fin l → Fin r → F.K} (w : PrimCert)
    (P : PrimaryData F B) : Prop :=
  P.q = w.q ∧ P.m = w.m ∧ P.n = w.n ∧ P.t = w.t ∧ P.oddPeriod = w.oddPeriod ∧
  P.D.period = w.period ∧ P.D.couponExponent = w.couponExponent ∧
  (∀ x : Fin l, (P.D.leftClass x).val = w.leftClass.getD x 0) ∧
  (∀ y : Fin r, (P.D.rightClass y).val = w.rightClass.getD y 0) ∧
  (∀ i : Fin P.q, ((P.row i).1.val, (P.row i).2.val) = w.rowSplit.getD i (0, 0)) ∧
  (∀ j : Fin P.q, ((P.column j).1.val, (P.column j).2.val) = w.colSplit.getD j (0, 0)) ∧
  (∀ x y : Fin P.n, F.complexEmbedding (P.C x y) = zetaTwo P.t ^ ((w.cExp.getD x []).getD y 0)) ∧
  ∀ (side : Bool) (j : ℕ), j < w.period →
    let k := if side then 1 else 0
    let sp := if side then P.column.symm else P.row.symm
    (((w.moments.getD k []).getD j none = none) ↔ ∀ i, classMom P.D side j i = 0) ∧
    ∀ f, (w.moments.getD k []).getD j none = some f →
      ∃ i₀ : Fin P.q, (w.bLoc.getD k []).getD j none = some i₀.val ∧ classMom P.D side j i₀ ≠ 0 ∧
        ∀ x : Fin P.n,
          ((f.getD x none = none) ↔ ∀ a, classMom P.D side j (sp (a, x)) = 0) ∧
          ∀ e, f.getD x none = some e → ∀ a, classMom P.D side j (sp (a, x)) ≠ 0 →
            ∀ p, P.oddPeriod ∣ p → p ≡ 1 [MOD 2 ^ P.t] →
              F.complexEmbedding ((classMom P.D side j (sp (a, x)) / classMom P.D side j i₀) ^ p) =
                zetaTwo P.t ^ e

/-- **The normalized moments are the class moments divided by a moment of the
support** (`1` when the moments vanish identically). -/
theorem normalizedMomentAt_eq_div {l r q : ℕ} {F : ExactFieldPresentation}
    (D : TwinPhaseCompletionData F l r q q) (side : Bool) (j : ℕ) :
    ∃ ρ : F.K, ρ ≠ 0 ∧ (∀ i, D.normalizedMomentAt side j i = classMom D side (j % D.period) i / ρ) ∧
      ((∃ i, classMom D side (j % D.period) i ≠ 0) →
        ∃ i₀, classMom D side (j % D.period) i₀ ≠ 0 ∧ ρ = classMom D side (j % D.period) i₀) := by
  cases side
  · refine ⟨D.leftResidueDivisor (D.degreeResidue j), D.leftResidueDivisor_ne_zero _, fun i => rfl,
      fun h => ?_⟩
    exact D.leftResidueDivisor_eq_reference_of_active (D.degreeResidue j) h
  · refine ⟨D.rightResidueDivisor (D.degreeResidue j), D.rightResidueDivisor_ne_zero _, fun i => rfl,
      fun h => ?_⟩
    exact D.rightResidueDivisor_eq_reference_of_active (D.degreeResidue j) h

end SymPlGH.Decision.Branch
