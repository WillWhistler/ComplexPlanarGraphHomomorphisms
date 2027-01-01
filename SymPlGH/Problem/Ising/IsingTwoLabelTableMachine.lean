module

public import SymPlGH.Problem.Ising.IsingTwoLabelPublic

/-!
# Costed two-label Ising interpolation table

Each inner row makes one planar label-zero and label-one thickening
query to the fixed rational FKT machine. The outer table recovers the
first weight for each second-weight node, then recovers the second
weight. Both loop counts are the original unary edge count plus one.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.Complexity
open PairProjectionMachines

local instance (K : Type) : DecidableEq K := Classical.decEq K

abbrev IsingTwoLabelTableMachine.baseContext :=
  BitEncoding.unaryNat.prod MixedCode.encoding
open IsingTwoLabelTableMachine

abbrev outerContext :=
  baseContext.prod BitEncoding.nat

abbrev innerContext :=
  outerContext.prod BitEncoding.nat

/-- One grid point, with both binary indices capped by the supplied
unary source edge count. -/
def isingTwoLabelInnerRow
    (field : ExactFieldPresentation)
    (p : ((ℕ × MixedCode) × ℕ) × ℕ) : field.K × field.K :=
  let count := p.1.1.1
  let graph := p.1.1.2
  let outer := min count p.1.2
  let inner := min count p.2
  ((2 : field.K) ^ inner,
    (algebraMap ℚ field.K)
      (PlanarHom.FKTIsingMachines.value (2 : ℚ)
        ((graph.parallelLabel 0 inner).parallelLabel 1 outer)))

/-- Each inner row of the two-label table is polynomial-time computable. -/
theorem fp_isingTwoLabelInnerRow
    (field : ExactFieldPresentation) :
    FP innerContext
      ((numberFieldEncoding field.planarHomBasis).prod
        (numberFieldEncoding field.planarHomBasis))
      (isingTwoLabelInnerRow field) := by
  have ho : FP innerContext outerContext Prod.fst :=
    fp_fst outerContext BitEncoding.nat
  have hb : FP innerContext baseContext (fun p => p.1.1) :=
    ho.comp (fp_fst baseContext BitEncoding.nat)
  have hn : FP innerContext BitEncoding.unaryNat
      (fun p => p.1.1.1) :=
    hb.comp (fp_fst BitEncoding.unaryNat MixedCode.encoding)
  have hg : FP innerContext MixedCode.encoding
      (fun p => p.1.1.2) :=
    hb.comp (fp_snd BitEncoding.unaryNat MixedCode.encoding)
  have hj : FP innerContext BitEncoding.nat
      (fun p => p.1.2) :=
    ho.comp (fp_snd baseContext BitEncoding.nat)
  have hi : FP innerContext BitEncoding.nat Prod.snd :=
    fp_snd outerContext BitEncoding.nat
  have houter : FP innerContext BitEncoding.unaryNat
      (fun p => min p.1.1.1 p.1.2) :=
    (hn.pair hj).comp ⟨PlanarHom.BoundedUnaryMachines.computer⟩
  have hinner : FP innerContext BitEncoding.unaryNat
      (fun p => min p.1.1.1 p.2) :=
    (hn.pair hi).comp ⟨PlanarHom.BoundedUnaryMachines.computer⟩
  have hnode : FP innerContext (numberFieldEncoding field.planarHomBasis)
      (fun p => (2 : field.K) ^ min p.1.1.1 p.2) :=
    hinner.comp (PlanarHom.FixedPowerMachines.fp_power
      field.planarHomBasis (2 : field.K))
  have hfirst : FP innerContext MixedCode.encoding
      (fun p => p.1.1.2.parallelLabel 0 (min p.1.1.1 p.2)) :=
    (hinner.pair hg).comp (PlanarHom.MixedParallelMachines.fp_parallelLabel 0)
  have hquery : FP innerContext MixedCode.encoding
      (fun p =>
        (p.1.1.2.parallelLabel 0 (min p.1.1.1 p.2)).parallelLabel 1
          (min p.1.1.1 p.1.2)) :=
    (houter.pair hfirst).comp
      (PlanarHom.MixedParallelMachines.fp_parallelLabel 1)
  have hanswer : FP innerContext (numberFieldEncoding field.planarHomBasis)
      (fun p => (algebraMap ℚ field.K)
        (PlanarHom.FKTIsingMachines.value (2 : ℚ)
          ((p.1.1.2.parallelLabel 0 (min p.1.1.1 p.2)).parallelLabel 1
            (min p.1.1.1 p.1.2)))) :=
    (hquery.comp fp_rationalIsingTwo_raw).comp
      (PlanarHom.FixedFieldPolynomialMachines.fp_ratCast field.planarHomBasis)
  exact (hnode.pair hanswer).congr (fun _ => rfl)

/-- The original source edge count is reused for every inner table. -/
def isingTwoLabelInnerTable
    (field : ExactFieldPresentation)
    (p : (ℕ × MixedCode) × ℕ) : List (field.K × field.K) :=
  (List.range p.1.1).map (fun inner =>
    isingTwoLabelInnerRow field (p, inner))

/-- The inner two-label table is polynomial-time computable. -/
theorem fp_isingTwoLabelInnerTable
    (field : ExactFieldPresentation) :
    FP outerContext
      ((numberFieldEncoding field.planarHomBasis).prod
        (numberFieldEncoding field.planarHomBasis)).list
      (isingTwoLabelInnerTable field) := by
  have hb : FP outerContext baseContext Prod.fst :=
    fp_fst baseContext BitEncoding.nat
  have hn : FP outerContext BitEncoding.unaryNat
      (fun p => p.1.1) :=
    hb.comp (fp_fst BitEncoding.unaryNat MixedCode.encoding)
  have hrange : FP outerContext BitEncoding.nat.list
      (fun p => List.range p.1.1) :=
    hn.comp PlanarHom.UnaryArithmeticMachines.fp_range
  have htable := ((fp_id outerContext).pair hrange).comp
    (PlanarHom.ListContextMachines.fp_mapWithContext outerContext
      BitEncoding.nat
      ((numberFieldEncoding field.planarHomBasis).prod
        (numberFieldEncoding field.planarHomBasis))
      (isingTwoLabelInnerRow field)
      (fp_isingTwoLabelInnerRow field))
  exact htable.congr (fun _ => rfl)

/-- Recover the first weight at one second-weight node. -/
def isingTwoLabelOuterRow
    (field : ExactFieldPresentation) (first : field.K)
    (p : (ℕ × MixedCode) × ℕ) : field.K × field.K :=
  ((2 : field.K) ^ min p.1.1 p.2,
    PlanarHom.MaterializedPolynomialInterpolationMachines.recover first
      (isingTwoLabelInnerTable field p))

/-- Each outer row of the two-label table is polynomial-time computable. -/
theorem fp_isingTwoLabelOuterRow
    (field : ExactFieldPresentation) (first : field.K) :
    FP outerContext
      ((numberFieldEncoding field.planarHomBasis).prod
        (numberFieldEncoding field.planarHomBasis))
      (isingTwoLabelOuterRow field first) := by
  have hb : FP outerContext baseContext Prod.fst :=
    fp_fst baseContext BitEncoding.nat
  have hn : FP outerContext BitEncoding.unaryNat
      (fun p => p.1.1) :=
    hb.comp (fp_fst BitEncoding.unaryNat MixedCode.encoding)
  have hi : FP outerContext BitEncoding.nat Prod.snd :=
    fp_snd baseContext BitEncoding.nat
  have he : FP outerContext BitEncoding.unaryNat
      (fun p => min p.1.1 p.2) :=
    (hn.pair hi).comp ⟨PlanarHom.BoundedUnaryMachines.computer⟩
  have hnode : FP outerContext (numberFieldEncoding field.planarHomBasis)
      (fun p => (2 : field.K) ^ min p.1.1 p.2) :=
    he.comp (PlanarHom.FixedPowerMachines.fp_power
      field.planarHomBasis (2 : field.K))
  have hvalue : FP outerContext (numberFieldEncoding field.planarHomBasis)
      (fun p =>
        PlanarHom.MaterializedPolynomialInterpolationMachines.recover first
          (isingTwoLabelInnerTable field p)) :=
    (fp_isingTwoLabelInnerTable field).comp
      (PlanarHom.MaterializedPolynomialInterpolationMachines.fp_recover
        field.planarHomBasis first)
  exact (hnode.pair hvalue).congr (fun _ => rfl)

/-- Materialize the outer table from the original two-label source word. -/
def isingTwoLabelOuterTable
    (field : ExactFieldPresentation) (first : field.K)
    (graph : MixedCode) : List (field.K × field.K) :=
  let count := graph.edges.length + 1
  (List.range count).map (fun outer =>
    isingTwoLabelOuterRow field first ((count, graph), outer))

/-- The outer two-label table is polynomial-time computable. -/
theorem fp_isingTwoLabelOuterTable
    (field : ExactFieldPresentation) (first : field.K) :
    FP MixedCode.encoding
      ((numberFieldEncoding field.planarHomBasis).prod
        (numberFieldEncoding field.planarHomBasis)).list
      (isingTwoLabelOuterTable field first) := by
  let edge := BitEncoding.nat.prod (BitEncoding.nat.prod BitEncoding.nat)
  have hcount : FP MixedCode.encoding BitEncoding.unaryNat
      (fun graph => graph.edges.length + 1) :=
    ((MixedCode.fp_edges.comp
      (PlanarHom.ListUnaryLengthMachine.fp_length edge)).comp
      PlanarHom.UnaryArithmeticMachines.fp_succ)
  have hcontext : FP MixedCode.encoding baseContext
      (fun graph => (graph.edges.length + 1, graph)) :=
    hcount.pair (fp_id MixedCode.encoding)
  have hrange : FP MixedCode.encoding BitEncoding.nat.list
      (fun graph => List.range (graph.edges.length + 1)) :=
    hcount.comp PlanarHom.UnaryArithmeticMachines.fp_range
  have htable := (hcontext.pair hrange).comp
    (PlanarHom.ListContextMachines.fp_mapWithContext baseContext
      BitEncoding.nat
      ((numberFieldEncoding field.planarHomBasis).prod
        (numberFieldEncoding field.planarHomBasis))
      (isingTwoLabelOuterRow field first)
      (fp_isingTwoLabelOuterRow field first))
  exact htable.congr (fun _ => rfl)

/-- The nested rational-FKT table has a standard polynomial-time TM2
program in the fixed exact field. -/
theorem fp_isingTwoLabelRecover
    (field : ExactFieldPresentation) (first second : field.K) :
    FP MixedCode.encoding (numberFieldEncoding field.planarHomBasis)
      (fun graph =>
        PlanarHom.MaterializedPolynomialInterpolationMachines.recover second
          (isingTwoLabelOuterTable field first graph)) :=
  (fp_isingTwoLabelOuterTable field first).comp
    (PlanarHom.MaterializedPolynomialInterpolationMachines.fp_recover
      field.planarHomBasis second)

end SymPlGH.GHStatement
