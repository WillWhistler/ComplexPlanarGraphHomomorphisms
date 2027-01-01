module

public import SymPlGH.Problem.Projecting.ProjectingMomentFiniteFrame
public import SymPlGH.Problem.EulerianQuadraticMomentEvaluation
public import SymPlGH.Problem.Twin.TwinSplitMomentGauge
public import SymPlGH.Problem.SelectorEvenProgramRecovery
public import SymPlGH.Problem.Induction
public import PlanarHom.RadialPottsMachinePrimitives

/-!
# The finite CSP frame branch of a projecting twin quotient

The original symmetric interaction contracts to its normalized twin
quotient. On an even graph the fixed degree writer prints its actual
even moment at each original vertex. The paid reverse face compiler
reaches the marked projected block. An odd degree contributes a zero
moment at its vertex.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.ProjectingSpider

open PlanarCounting.Statement SymPlGH.ConjugateInterpolation
open SymPlGH.GHStatement (TwinSplitDatum FiniteDegreeWeightPalette evenGHBits)
open PlanarHom.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Core
open scoped Classical BigOperators Matrix

set_option backward.isDefEq.respectTransparency false

variable {n q p : ℕ} {original : SymPlGH.GHStatement.Presentation n}
    (D : TwinSplitDatum original q)
    (block : Matrix (Fin q) (Fin q) original.field.K)

/-- The fixed left palette contains the actual even moments once per
residue and the right palette is empty. -/
abbrev projectingTwinMomentBlock (p : ℕ) : SymPlGH.TwoSorted.Presentation q q :=
  ⟨original.field,block,List.ofFn (fun s : Fin p => fun c => D.moment c (2*s.val)),[]⟩

abbrev momentBlockAt (period : ℕ) := projectingTwinMomentBlock D block period
abbrev Half := (⟨original.field,D.quotient⟩ : SymPlGH.GHStatement.Presentation q)
abbrev EvenInput := SymPlGH.GHStatement.EvenPlaneInput

def degreeWeight (c : Fin q) (degree : ℕ) : original.field.K :=
  D.moment c (2*(degree/2%p))

def momentPalette (positive : 0 < p) :
    FiniteDegreeWeightPalette (Half D) (degreeWeight (original := original) (p := p) D)
        (momentBlockAt D block p).leftFields.length where
  unary := (momentBlockAt D block p).leftFields.get
  label degree := ⟨degree/2%p,by
    simpa only [projectingTwinMomentBlock,List.length_ofFn] using Nat.mod_lt (degree/2) positive⟩
  agrees := by
    intro colour degree
    simp [degreeWeight]

private theorem momentPalette_label_fp (positive : 0 < p) :
    FP BitEncoding.unaryNat BitEncoding.nat (fun degree => ((momentPalette D block positive).label degree).val) :=
  PlanarHom.RadialPotts.Numeric.fp_mod
    (PlanarHom.RadialPotts.Numeric.fp_div
      PlanarHom.UnaryNatConversionMachine.fp_conversion (fp_const _ _ 2)) (fp_const _ _ p)

/-- Write one actual moment label at every vertex and retain the
public graph's ordered edge occurrences. -/
def projectingTwinEvenMomentInput (positive : 0 < p) (x : EvenInput) :
    EvenPlaneInput (momentBlockAt D block p).leftFields.length := by
  let palette := momentPalette D block positive
  let word := palette.mixedCode x.val
  have original_valid := palette.mixedCode_planarValid x.val
  refine ⟨word,⟨⟨⟨?_,original_valid.1.2⟩,original_valid.2⟩,?_⟩⟩
  · intro e mem
    have old := original_valid.1.1 e mem
    exact ⟨old.1,old.2.1,by omega⟩
  · intro v
    have old := x.property v
    rw [SymPlGH.GHStatement.GraphCode.degree_eq_mixedDegree] at old
    exact old

/-- The one-label physical degree writer has the same word at the two
identical binary tables. The refined even-source proof adds no bits. -/
theorem projectingTwinEvenMomentInput_fp (positive : 0 < p) :
    FP evenGHBits (evenSourceBits (momentBlockAt D block p).leftFields.length)
      (projectingTwinEvenMomentInput D block positive) := by
  have writer := (momentPalette D block positive).mixedCode_publicFP (momentPalette_label_fp D block positive)
  exact (FP.transportInput (Subtype.val : EvenInput → PlaneGraphInput) (fun _ => rfl) writer).transportOutput
    (fun _ => rfl)

private theorem evenDegreeWeight_eq
    (powers : ∀ i, D.amplitude i ^ (2*p) = 1) (c : Fin q) (degree : ℕ) (even : Even degree) :
    degreeWeight (p := p) D c degree = D.moment c degree := by
  obtain ⟨k,rfl⟩ := even_iff_exists_two_mul.mp even
  have half : 2*k/2 = k := by omega
  simp only [degreeWeight,half,TwinSplitDatum.moment]
  apply Finset.sum_congr rfl
  intro i _
  have same : D.amplitude i ^ (2*(k%p)) = D.amplitude i ^ (2*k) := by
    have split : 2*k = 2*(k%p) + (2*p)*(k/p) := by
      conv_lhs => rw [← Nat.mod_add_div k p]
      ring
    conv_rhs => rw [split,pow_add,pow_mul (D.amplitude i) (2*p) (k/p),powers i,one_pow,mul_one]
  rw [same]

/-- The original vertex moment equals the corresponding freely
placed mark on the same even graph. -/
theorem projectingTwinEvenMomentInput_value (positive : 0 < p)
    (powers : ∀ i, D.amplitude i ^ (2*p) = 1) (x : EvenInput) :
    evenPlainValue D.quotient.table (momentBlockAt D block p).leftFields.get (fun _ => 1)
      (projectingTwinEvenMomentInput D block positive x) = SymPlGH.GHStatement.value original x.val := by
  let allocation := momentPalette D block positive
  let raw := allocation.mixedCode x.val
  have valid := allocation.mixedCode_valid x.val
  have aliases :
      evenPlainValue D.quotient.table (momentBlockAt D block p).leftFields.get (fun _ => 1)
        (projectingTwinEvenMomentInput D block positive x) =
      raw.evaluate valid (fun _ : Fin 1 => D.quotient.table) allocation.unary (fun _ => 1) := by
    change raw.evaluate (projectingTwinEvenMomentInput D block positive x).property.1.1
      (plainTables D.quotient.table) allocation.unary (fun _ => 1) = _
    unfold MixedCode.evaluate
    apply Finset.sum_congr rfl
    intro colouring _
    have edges : raw.edges.map (MixedCode.binaryValue raw.vertices 2 (plainTables D.quotient.table) colouring) =
        raw.edges.map (MixedCode.binaryValue raw.vertices 1 (fun _ => D.quotient.table) colouring) := by
      apply List.map_congr_left
      intro e mem
      have h : e.1 < raw.vertices ∧ e.2.1 < raw.vertices ∧ e.2.2 < 1 := valid.1 e mem
      have htwo : e.1 < raw.vertices ∧ e.2.1 < raw.vertices ∧ e.2.2 < 2 :=
        ⟨h.1,h.2.1,by omega⟩
      simp only [MixedCode.binaryValue,dite_eq_left h,dite_eq_left htwo,plainTables]
    rw [edges]
  rw [aliases,allocation.mixedCode_value,D.value_eq_degreeWeighted_quotient]
  unfold SymPlGH.GHStatement.degreeWeightedValue SymPlGH.GHStatement.degreeWeightedGraphValue
  apply Finset.sum_congr rfl
  intro colouring _
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  apply Finset.prod_congr rfl
  intro v _
  exact evenDegreeWeight_eq D powers _ _ (x.property v)

variable (P : ProjectingHalf q) (B : Matrix (Fin q) (Fin q) ℂ)
    (conjugate : original.field.K →+* original.field.K)
    (compatible : ∀ a, original.field.complexEmbedding (conjugate a) = star (original.field.complexEmbedding a))
    (read_half : Matrix.map D.quotient.table original.field.complexEmbedding = P.H)
    (triangle : TriangleLaw P.H B) (unitary : Bᴴ * B = 1)
    (readBlock : block.map original.field.complexEmbedding = P.scale • B)

end SymPlGH.ProjectingSpider
