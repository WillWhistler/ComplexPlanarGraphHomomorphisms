module

public import SymPlGH.Paper.Section15StepsComponentsJoined
public import SymPlGH.Evaluation.Odd.Structure.ShoreVacuumProducers
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreCodeCables

@[expose] public section

/-!
# The fine code data whose self-passages are those of the shores

At the matrices `M` of the shores of a support pair, the fine family of Lemma 15.16 carries the self-passages `R_L`,
`R_R` of the shores (`M.family`). From any fine code datum `d` at the fine palette of `M`, the datum `withShoreSelf M d`
keeps the charts, the codes and the mixed passages of `d` and takes the self-passages of the fine family of the
shores; these have checkerboard blocks (`family_blocksRL`, `family_blocksRR`), and the passages of a native family
have every half braid. So a fine code datum whose self-passages are those of the shores exists
(`exists_shoreSelfPassages`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Cast

variable {q l r : ℕ} {Pq : Presentation l r} {Rq : ResiduePalette Pq} {A : Type} [Fintype A] [DecidableEq A]

/-- A native exchange of a carrier through itself, carried to an equal site and an equal chart. -/
def castSelfExchange {s s' : Fin 1 → Bool} {J J' : Matrix (Fin 1 → Fin l ⊕ Fin r) A ℂ} (hs : s = s') (hJ : J = J')
    (x : NativeProbeExchange Rq Pq.field.complexEmbedding s s J J) :
    NativeProbeExchange Rq Pq.field.complexEmbedding s' s' J' J' :=
  hs ▸ hJ ▸ x

theorem castSelfExchange_exchange {s s' : Fin 1 → Bool} {J J' : Matrix (Fin 1 → Fin l ⊕ Fin r) A ℂ} (hs : s = s')
    (hJ : J = J') (x : NativeProbeExchange Rq Pq.field.complexEmbedding s s J J) :
    (castSelfExchange hs hJ x).exchange = x.exchange := by
  subst hs
  subst hJ
  rfl

end Cast

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite charts)
  (d : FineCodeData M.X charts.right charts.left)

/-- The exchanges of the fine family with the self-passages of the shores. -/
def shoreSelfExchange : ∀ i j : Bool, type_of% (d.F.exchange i j)
  | false, false => castSelfExchange (M.family_site d false) (M.family_chart_eq d false) (M.family.exchange false false)
  | true, true => castSelfExchange (M.family_site d true) (M.family_chart_eq d true) (M.family.exchange true true)
  | false, true => d.F.exchange false true
  | true, false => d.F.exchange true false

/-- **The fine family with the self-passages of the shores**: the charts of `d`, the self-passages of the fine family
of the shores and the mixed passages of `d`. -/
def shoreSelfFamily : NativeNeutralProbeFamily M.X.palette (FineProbeLabel pair.rightSupport pair.leftSupport) where
  shore := d.F.shore
  chart := d.F.chart
  isometry := d.F.isometry
  wire := d.F.wire
  copy := d.F.copy
  exchange := shoreSelfExchange M d

theorem shoreSelfFamily_self (c : Bool) :
    ((shoreSelfFamily M d).exchange c c).exchange = (M.family.exchange c c).exchange := by
  cases c
  · exact castSelfExchange_exchange _ _ _
  · exact castSelfExchange_exchange _ _ _

instance fineProbeLabel_nonempty : ∀ b : Bool, Nonempty (FineProbeLabel pair.rightSupport pair.leftSupport b)
  | false => inferInstanceAs (Nonempty pair.rightSupport)
  | true => inferInstanceAs (Nonempty pair.leftSupport)

/-- **The fine code datum with the self-passages of the shores**: the codes, the charts and the mixed passages of
`d`, and the self-passages `R_L`, `R_R` of the fine family of the shores. -/
def withShoreSelf : FineCodeData M.X charts.right charts.left where
  F := shoreSelfFamily M d
  shore := d.shore
  chartL := d.chartL
  chartR := d.chartR
  real := d.real
  blocksL := by
    rw [shoreSelfFamily_self]
    exact M.family_blocksRL
  blocksR := by
    rw [shoreSelfFamily_self]
    exact M.family_blocksRR
  twist := d.twist
  back := d.back
  braid i j k := (shoreSelfFamily M d).half_braid i j k M.X.mirror M.X.edge M.X.left M.X.right M.X.conj M.X.keep
    M.X.finite
  E := d.E
  native := d.native
  common := d.common
  D := d.D
  one := d.one
  sizes := d.sizes
  code := d.code
  root := d.root
  line := d.line
  vacuum := d.vacuum
  vacuumState := d.vacuumState
  uniformState := d.uniformState

theorem withShoreSelf_shoreSelfPassages : ShoreSelfPassages M (withShoreSelf M d) :=
  shoreSelfFamily_self M d

/-- **A fine code datum whose self-passages are those of the shores exists** at the matrices of the shores. -/
theorem exists_shoreSelfPassages : ∃ d : FineCodeData M.X charts.right charts.left, ShoreSelfPassages M d := by
  obtain ⟨d⟩ := M.X.nonempty_fineCodeData charts.right charts.rightForm charts.left charts.leftForm
  exact ⟨withShoreSelf M d, withShoreSelf_shoreSelfPassages M d⟩

end SymPlGH.Paper.Section15Steps
