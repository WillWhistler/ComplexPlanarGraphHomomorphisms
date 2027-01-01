module

public import SymPlGH.Problem.Paid.PaidMarkedRankSelection
public import SymPlGH.Problem.Paid.PaidRatioFirstPinchedAtlas
public import SymPlGH.Problem.Paid.PaidStationaryFineAtlas

/-!
# Stationary fine chart in a marked query bank

The stationary return, the opposite diamond, and both code masks
adjoin to the given language with its original unary marks. The
two charts read the same oriented primitive and the original
quotient colours.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData.PaidQuotientPump

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.GHStatement SymPlGH.TypedPendant
open PlanarHom.Complexity PlanarHom.FiniteLanguageAliases
open PlanarHom.PrescribedDomains PlanarHom.HomogeneousSourceOrientation
open PlanarHom.Boolean (Cube tensor)
open SymPlGH.Core Matrix Filter
open scoped Classical Matrix Topology

variable {F : ExactFieldPresentation} {l r q u : ℕ}
  {D : TwinPhaseCompletionData F l r q q} {tag : Fin 2}

local notation "Dom" => crossDomains l r
local notation "Colour" => Fin (l+r)

/-- Numbering and strict tensor values on the equal-row quotient
of a full diagonal return. -/
structure StrictReturnChart (S : Matrix (Fin q) (Fin q) ℝ) (a : Fin q) where
  Fine : Type
  finite : Fintype Fine
  blockCount : ℕ
  table : Matrix Fine Fine ℝ
  quotient : Fin q → Fine
  block : Fine → Fin blockCount
  onto : Function.Surjective quotient
  ontoBlock : Function.Surjective block
  unit : letI := finite; IsUnit table
  body : S = table.submatrix quotient quotient
  rows : ∀ i j, S i = S j ↔ quotient i = quotient j
  support : ∀ i j, S i j ≠ 0 ↔ block (quotient i) = block (quotient j)
  dimension : Fin blockCount → ℕ
  number : ∀ b, {i : Fine // block i = b} ≃ Cube (dimension b)
  parameters : ∀ b, Fin (dimension b) → ℝ
  strict : ∀ b i, 0 < parameters b i ∧ parameters b i < 1
  metric : ∀ b (i j : {v : Fine // block v = b}),
    table i.val j.val = S a a * tensor (parameters b) (number b i) (number b j)

/-- The paid extension of the original selected pump. Its return
and opposite diamond use one actual finite language with the
original marks, and include both exact adjoining masks. -/
structure MarkedStationaryFineAtlas (X : D.PaidQuotientPump tag) (a : Fin q)
    (scalar : F.Kˣ) (U : Fin u → Colour → F.K) (T : Fin u → Fin 2 → Prop) where
  stationary : D.PaidQuotientPump tag
  opposite : D.PaidQuotientPump (1-tag)
  keepOriginal : Fin X.payment.count ↪ Fin stationary.payment.count
  keptOriginal : ∀ i, stationary.payment.tables (keepOriginal i) = X.payment.tables i ∧
    stationary.payment.policy (keepOriginal i) = X.payment.policy i
  keepStationary : Fin stationary.payment.count ↪ Fin opposite.payment.count
  keptStationary : ∀ i, opposite.payment.tables (keepStationary i) = stationary.payment.tables i ∧
    opposite.payment.policy (keepStationary i) = stationary.payment.policy i
  access : opposite.MarkedAccess U T
  full : ∀ i, 0 < stationary.real_table i i
  fullOpposite : ∀ i, 0 < opposite.real_table i i
  ratio : stationary.ratio a = X.ratio a
  oppositeRatio : opposite.ratio a = stationary.ratio a
  rank : stationary.real_table.rank = X.real_table.rank
  preserveTwins : ∀ i j, stationary.real_table i = stationary.real_table j ↔ X.real_table i = X.real_table j
  preserveSupport : ∀ i j, stationary.real_table i j ≠ 0 ↔ X.real_table i j ≠ 0
  H : Matrix (Fin q) (Fin q) ℂ
  hadamard : H.IsHadamard
  oriented : ∀ i j, H i j = F.complexEmbedding (D.orientedCore tag i j / (scalar : F.K))
  fixed : doubleDiamondStep H stationary.real_table = stationary.real_table
  diamond : opposite.real_table = realOppositeDiamond H stationary.real_table
  supportCode : Setoid (Fin q)
  twinCode : Setoid (Fin q)
  supportRead : ∀ i j, stationary.real_table i j ≠ 0 ↔ supportCode.r i j
  twinRead : ∀ i j, stationary.real_table i = stationary.real_table j ↔ twinCode.r i j
  oppositeSupportRead : ∀ i j, opposite.real_table i j ≠ 0 ↔ (hadamardColumnDual H hadamard twinCode).r i j
  oppositeTwinRead : ∀ i j, opposite.real_table i = opposite.real_table j ↔
      (hadamardColumnDual H hadamard supportCode).r i j
  firstWidth : opposite.supportWidth a * stationary.twinWidth a = q
  secondWidth : stationary.supportWidth a * opposite.twinWidth a = q
  crossing : ∀ i j k m, classFourCycle H twinCode (hadamardColumnDual H hadamard twinCode) i j k m =
    if twinCode.r i k ∧ (hadamardColumnDual H hadamard twinCode).r j m then (q : ℂ)^2 else 0
  rowCode : Fin opposite.payment.count
  columnCode : Fin opposite.payment.count
  rowAt : opposite.payment.policy rowCode tag tag
  columnAt : opposite.payment.policy columnCode (1-tag) (1-tag)
  rowRead : ∀ i j : Dom tag, opposite.payment.tables rowCode i.val j.val =
    if twinCode.r (D.quotientClass i.val) (D.quotientClass j.val) then 1 else 0
  columnRead : ∀ i j : Dom (1-tag), opposite.payment.tables columnCode i.val j.val =
    if (hadamardColumnDual H hadamard twinCode).r (D.quotientClass i.val) (D.quotientClass j.val) then 1 else 0
  chart : StrictReturnChart stationary.real_table a
  oppositeChart : StrictReturnChart opposite.real_table a
  fineAtlas : StationaryFineHadamardAtlas H oppositeChart.table
    chart.quotient chart.block oppositeChart.quotient oppositeChart.block
    chart.dimension chart.number chart.parameters
    (fun b => Function.surjInv chart.onto ((chart.number b).symm (fun _ => false)).val)

end SymPlGH.TwoSorted.TwinPhaseCompletionData.PaidQuotientPump
