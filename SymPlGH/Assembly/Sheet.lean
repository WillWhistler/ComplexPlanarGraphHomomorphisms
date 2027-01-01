module

public import SymPlGH.Problem.Twin.TwinSplitGramCertificate
public import SymPlGH.Problem.TwoSorted.TwoSortedBareBridgeTransport
public import SymPlGH.Problem.TwoSorted.TwoSortedBlock
public import SymPlGH.Problem.Induction

/-!
# Edge problems and periodic lifts

The two modes of Section 2 and the periodic lift of the
equation of a sheet. A sorted problem is carried by its rectangular edge. Its
public form is the symmetric block of that edge.
-/

@[expose] public section

namespace SymPlGH.Assembly

open PlanarCounting.Statement SymPlGH.GHStatement

/-- A fixed edge in ordinary or in sorted mode. -/
inductive EdgeProblem : Type 1
  | ordinary {q : ℕ} (P : Presentation q)
  | sorted {l r : ℕ} (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K)

/-- The public problem of an edge. -/
def EdgeProblem.member : EdgeProblem → GHMember
  | .ordinary (q := q) P => ⟨q, P⟩
  | .sorted (l := l) (r := r) F B =>
      ⟨l + r, (SymPlGH.TwoSorted.unmarkedPresentation F B).symmetricBlockPresentation⟩

/-- The periodic lift `D x y = c β x β' y H (a x) (b y)`:
classes of one common positive size on each shore, torsion phases and a
complex Hadamard core with torsion entries. -/
structure PeriodicLift {l r : ℕ} (D : Fin l → Fin r → ℂ) where
  order : ℕ
  order_pos : 0 < order
  rowClass : Fin l → Fin order
  colClass : Fin r → Fin order
  rowSize : ℕ
  colSize : ℕ
  rowSize_pos : 0 < rowSize
  colSize_pos : 0 < colSize
  row_card : ∀ a, Fintype.card {x // rowClass x = a} = rowSize
  col_card : ∀ b, Fintype.card {y // colClass y = b} = colSize
  scale : ℂ
  scale_ne_zero : scale ≠ 0
  rowPhase : Fin l → ℂ
  colPhase : Fin r → ℂ
  core : Matrix (Fin order) (Fin order) ℂ
  rowPhase_torsion : ∀ x, ∃ n, 0 < n ∧ rowPhase x ^ n = 1
  colPhase_torsion : ∀ y, ∃ n, 0 < n ∧ colPhase y ^ n = 1
  core_torsion : ∀ a b, ∃ n, 0 < n ∧ core a b ^ n = 1
  hadamard : core * core.conjTranspose = (order : ℂ) • (1 : Matrix (Fin order) (Fin order) ℂ)
  entry : ∀ x y, D x y = scale * rowPhase x * colPhase y * core (rowClass x) (colClass y)
  /-- An optional full period for this choice. By default use twice the product of the orders. -/
  fullPeriod : Option {n : ℕ // 2 ≤ n ∧ Even n ∧ (∀ x, rowPhase x ^ n = 1) ∧
      (∀ y, colPhase y ^ n = 1) ∧ (∀ a b, core a b ^ n = 1)} := none

/-- In ordinary mode both shores carry the same data and the core is
symmetric. -/
structure OrdinaryLift {q : ℕ} (D : Fin q → Fin q → ℂ) extends PeriodicLift D where
  class_eq : rowClass = colClass
  phase_eq : rowPhase = colPhase
  core_symmetric : core.transpose = core

/-- The edge is a periodic lift in its own mode. -/
def EdgeProblem.IsSheet : EdgeProblem → Prop
  | .ordinary P =>
      Nonempty (OrdinaryLift fun x y => P.field.complexEmbedding (P.interaction.table x y))
  | .sorted F B => Nonempty (PeriodicLift fun x y => F.complexEmbedding (B x y))

end SymPlGH.Assembly
