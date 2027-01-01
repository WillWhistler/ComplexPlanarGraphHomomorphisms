module

public import SymPlGH.Problem.Binary.BinaryAffineChartFibre
public import SymPlGH.Problem.Nonplanar.NonplanarMultiSum
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuPolynomialAffineParityConversion
public import SymPlGH.Bridge.PresentationComplexEmbedding

/-!
# A realized full-support projection of an affine Boolean support

A coordinate chart selects literal ports of the input row. Each
projected word has exactly one supported extension. The sum over the
other ports realizes its value, and affine phases on the retained
ports pull back through the original support equations.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open SymPlGH.Statement SymPlGH.Problem SymPlGH.Core
open scoped Classical BigOperators

variable {K : Type} [Field K] {f : Statement.Signature K 2}

/-- The selected ports of a chart word retain the literal input bits. -/
theorem BinaryAffineCoordinateChart.word_restrict (chart : BinaryAffineCoordinateChart f)
    (word : Fin chart.dimension → Fin 2) :
    chart.word (binaryWordBits word) ∘ chart.ports = word := by
  apply (binaryWordBitsEquiv chart.dimension).injective
  funext index
  change binaryWordBits (chart.word (binaryWordBits word)) (chart.ports index) = binaryWordBits word index
  rw [chart.bits_word, chart.selected]

/-- A supported word is the unique chart extension of its literal
selected-port restriction. -/
theorem BinaryAffineCoordinateChart.word_of_nonzero (chart : BinaryAffineCoordinateChart f)
    (word : Fin f.arity → Fin 2) (nonzero : f.table word ≠ 0) :
    chart.word (binaryWordBits (word ∘ chart.ports)) = word := by
  obtain ⟨x, hx⟩ := (chart.support_iff word).mp nonzero
  have selected : binaryWordBits (word ∘ chart.ports) = x := by
    funext i
    have values := congrFun hx (chart.ports i)
    rw [chart.selected] at values
    exact values.symm
  rw [selected]
  apply (binaryWordBitsEquiv f.arity).injective
  exact (chart.bits_word x).trans hx

/-- The full-support ordered signature on the selected source ports. -/
def BinaryAffineCoordinateChart.projectedSignature (chart : BinaryAffineCoordinateChart f) : Statement.Signature K 2 :=
  ⟨chart.dimension, fun word => f.table (chart.word (binaryWordBits word))⟩

/-- The projected signature of an affine coordinate chart is nonzero everywhere. -/
theorem BinaryAffineCoordinateChart.projected_nonzero (chart : BinaryAffineCoordinateChart f)
    (word : Fin chart.dimension → Fin 2) : chart.projectedSignature.table word ≠ 0 :=
  (chart.supportEquiv (binaryWordBits word)).property

/-- The projected signature agrees with the original signature at the all-zero word. -/
@[simp] theorem BinaryAffineCoordinateChart.projected_vacuum (chart : BinaryAffineCoordinateChart f) :
    chart.projectedSignature.table (fun _ => 0) = f.table (fun _ => 0) := by
  have zeroBits : binaryWordBits (fun _ : Fin chart.dimension => 0) = 0 := by
    funext i
    simp [binaryWordBits]
  change f.table (chart.word (binaryWordBits (fun _ => 0))) = _
  rw [zeroBits, chart.word_zero]

/-- The affine coordinate projection is a realized right table.
It is obtained by summing a fixed complement of the selected ports. -/
theorem BinaryAffineCoordinateChart.projected_realizable (chart : BinaryAffineCoordinateChart f)
    (L : WeightedLanguage K 2) (actual : NonplanarRealizable L f.arity f.table) :
    NonplanarRealizable L chart.dimension chart.projectedSignature.table := by
  classical
  let picked := Set.range chart.ports
  let omitted := {i : Fin f.arity // i ∉ picked}
  let count := Fintype.card omitted
  let selected : Fin chart.dimension ≃ picked := Equiv.ofInjective _ chart.ports.injective
  let remaining : Fin count ≃ omitted := (Fintype.equivFin omitted).symm
  let order : Fin (chart.dimension + count) ≃ Fin f.arity :=
    finSumFinEquiv.symm.trans ((Equiv.sumCongr selected remaining).trans (Equiv.sumCompl (· ∈ picked)))
  have orderFirst (i : Fin chart.dimension) : order (Fin.castAdd count i) = chart.ports i := by
    have number : finSumFinEquiv (Sum.inl i : Fin chart.dimension ⊕ Fin count) = Fin.castAdd count i := rfl
    dsimp [order]
    rw [← number, Equiv.symm_apply_apply]
    rfl
  let ordered (word : Fin (chart.dimension + count) → Fin 2) : K := f.table (word ∘ order.symm)
  have orderedActual : NonplanarRealizable L (chart.dimension + count) ordered := actual.reindex order.symm
  have summed : NonplanarRealizable L chart.dimension (nonplanarSumSuffix ordered) := orderedActual.sum_suffix L
  suffices tableEq : nonplanarSumSuffix ordered = chart.projectedSignature.table from tableEq ▸ summed
  funext front
  let full := chart.word (binaryWordBits front)
  let tail (i : Fin count) := full (order (Fin.natAdd chart.dimension i))
  have complete : Fin.append front tail = full ∘ order := by
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro port
      simp only [Fin.append_left, Function.comp_apply, orderFirst]
      exact (congrFun (chart.word_restrict front) port).symm
    · intro port
      simp only [Fin.append_right, Function.comp_apply, tail]
  change (∑ rest : Fin count → Fin 2, ordered (Fin.append front rest)) = f.table full
  rw [Finset.sum_eq_single_of_mem tail (Finset.mem_univ _)]
  · unfold ordered
    rw [complete]
    congr 1
    funext i
    simp
  · intro other _ different
    let supplied := Fin.append front other ∘ order.symm
    change f.table supplied = 0
    by_contra nonzero
    have frontEq : supplied ∘ chart.ports = front := by
      funext port
      change Fin.append front other (order.symm (chart.ports port)) = front port
      rw [← orderFirst port, Equiv.symm_apply_apply, Fin.append_left]
    have exactWord := chart.word_of_nonzero supplied nonzero
    rw [frontEq] at exactWord
    apply different
    funext port
    have atTail := congrFun exactWord (order (Fin.natAdd chart.dimension port))
    simpa only [full, supplied, Function.comp_apply, Equiv.symm_apply_apply, Fin.append_right, tail] using atTail.symm

/-- A nonzero global complement eigenvalue is retained by the
realized full-support projection. -/
theorem BinaryAffineCoordinateChart.projected_complement (chart : BinaryAffineCoordinateChart f)
    (sign : K) (nonzero : sign ≠ 0)
    (covariant : ∀ word, f.table (fun i => word i + 1) = sign * f.table word)
    (word : Fin chart.dimension → Fin 2) :
    chart.projectedSignature.table (fun i => word i + 1) = sign * chart.projectedSignature.table word := by
  let full := chart.word (binaryWordBits word)
  let flipped : Fin f.arity → Fin 2 := fun i => full i + 1
  have inSupport : f.table flipped ≠ 0 := by
    show f.table (fun i => full i + 1) ≠ 0
    rw [covariant]
    exact mul_ne_zero nonzero (chart.projected_nonzero word)
  have selected : flipped ∘ chart.ports = fun i => word i + 1 := by
    funext i
    exact congrArg (· + 1) (congrFun (chart.word_restrict word) i)
  have read := chart.word_of_nonzero flipped inSupport
  rw [selected] at read
  change f.table (chart.word (binaryWordBits (fun i => word i + 1))) = sign * f.table full
  rw [read]
  exact covariant full

/-- Affinity over the complex embedding of the projected full-support
table reflects to the source table with its original affine support. -/
theorem BinaryAffineCoordinateChart.projected_affine_reflect
    (chart : BinaryAffineCoordinateChart f) (embed : K →+* ℂ)
    (support : IsBinaryAffineSupport f)
    (affine : IsCFGWBinaryAffine Complex.I (chart.projectedSignature.map embed)) :
    IsCFGWBinaryAffine Complex.I (f.map embed) := by
  obtain ⟨rows, exactRows⟩ := support
  obtain ⟨scalar, projectedRows, terms, exactPhase⟩ := affine
  change List ((Fin chart.dimension → ZMod 2) × ZMod 2) at projectedRows
  change List (AffineParityCoefficientTerm chart.dimension) at terms
  refine ⟨scalar, rows, affineParityTermsOnPorts chart.ports terms, ?_⟩
  intro word
  change (Fin f.arity → Fin 2) at word
  change embed (f.table word) =
    if BinaryAffineSupport rows word then
      scalar * fourthPhase Complex.I (affineCoefficientRawExponent
        (affineParityTermsOnPorts chart.ports terms) (binaryWordBits word))
    else 0
  by_cases nonzero : f.table word ≠ 0
  · have projected := exactPhase (word ∘ chart.ports)
    change embed (f.table (chart.word (binaryWordBits (word ∘ chart.ports)))) =
      if BinaryAffineSupport projectedRows (word ∘ chart.ports) then
        scalar * fourthPhase Complex.I (affineCoefficientRawExponent terms (binaryWordBits (word ∘ chart.ports)))
      else 0 at projected
    rw [chart.word_of_nonzero word nonzero] at projected
    have projectedSupport : BinaryAffineSupport projectedRows (word ∘ chart.ports) := by
      by_contra outside
      rw [ite_eq_right outside] at projected
      exact nonzero ((map_eq_zero embed).mp projected)
    rw [ite_eq_left projectedSupport] at projected
    rw [ite_eq_left ((exactRows word).mp nonzero), affineParityTermsOnPorts_rawExponent]
    exact projected
  · rw [ite_eq_right (fun inside => nonzero ((exactRows word).mpr inside)), not_ne_iff.mp nonzero, map_zero]

end SymPlGH.GHStatement
