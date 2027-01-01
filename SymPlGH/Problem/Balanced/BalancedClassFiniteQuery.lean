module

public import SymPlGH.Problem.Balanced.BalancedColourPullback
public import SymPlGH.Problem.ConstantDomainClassPalette

/-!
# Costed class evaluation for balanced charged occurrences

The writer uses the same ordered graph and its original typed
placements. The recovery programs divide by the uniform colour
fibre factor, using the unary vertex count in the mixed code.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.Complexity.MixedCode

open PlanarHom.PrescribedDomains
open PlanarHom.Complexity.PairProjectionMachines
open SymPlGH.Reduction.Exact
open scoped Classical

variable {K : Type} [Field K] [Algebra ℚ K]
variable {q b u dt n dimension : ℕ}

/-- A balanced source uses a well-formed plane graph and its
literal ordered edge incidences. -/
def BalancedPlaneValid (charge : Fin n → ℤ) (g : MixedCode) : Prop :=
  ∃ valid : g.PlanarValid n 0, BinaryChargeBalanced g valid.1 charge

/-- One query on the same graph with the charged physical palette
evaluates the quotient colour palette on the balanced promise. -/
def uniformChargedColourPullbackStructuredFiniteQuery
    {C I : Type} [Fintype C] [Fintype I]
    (basis : Module.Basis (Fin dimension) ℚ K)
    (projection : C → I) (amplitude : C → Kˣ) (charge : Fin n → ℤ)
    (width : ℕ) (positive : 0 < width) (fibres : ∀ i, Nat.card {x // projection x = i} = width)
    (Y : Fin n → Matrix I I K) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (BalancedPlaneValid charge))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (PlanarValid n 0))
      (numberFieldEncoding basis).toFinEncoding (numberFieldEncoding basis).toFinEncoding
      (fun g : {g // BalancedPlaneValid charge g} =>
        totalEvaluation Y (fun l : Fin 0 => l.elim0) (fun _ => 1) g.val)
      (fun g : {g : MixedCode // g.PlanarValid n 0} =>
        totalEvaluation (binaryChargedColourPullback projection amplitude charge Y)
          (fun l : Fin 0 => l.elim0) (fun _ => 1) g.val) := by
  let field := numberFieldEncoding basis
  have power : FP (encoding.prod field.list) field
      (fun pair : MixedCode × List K => (width : K) ^ pair.1.vertices) :=
    ((fp_fst encoding field.list).comp fp_vertices).comp
      (PlanarHom.FixedPowerMachines.fp_power basis (width : K))
  have answer : FP (encoding.prod field.list) field (fun pair : MixedCode × List K => pair.2.sum) :=
    (fp_snd encoding field.list).comp (PlanarHom.MaterializedFieldListMachines.fp_sum basis)
  have divide : FP (encoding.prod field.list) field
      (fun pair : MixedCode × List K => pair.2.sum / (width : K) ^ pair.1.vertices) :=
    (answer.pair power).comp (PlanarHom.FixedFieldArithmetic.fp_division basis)
  apply sourceCertifiedBatchFiniteQuery encoding encoding field field
    (BalancedPlaneValid charge) (PlanarValid n 0)
    (totalEvaluation Y (fun l : Fin 0 => l.elim0) (fun _ => 1))
    (totalEvaluation (binaryChargedColourPullback projection amplitude charge Y)
      (fun l : Fin 0 => l.elim0) (fun _ => 1))
    (fun g => [g]) (fun g answers => answers.sum / (width : K) ^ g.vertices)
    (PlanarHom.FisherCodeMachines.fp_singleton encoding) divide
  · intro g hg query member
    obtain rfl := List.mem_singleton.mp member
    exact hg.choose
  · intro g hg
    obtain ⟨valid, balance⟩ := hg
    simp only [List.map_singleton, List.sum_cons, List.sum_nil, add_zero]
    rw [totalEvaluation_valid _ _ _ _ valid.1, totalEvaluation_valid _ _ _ _ valid.1,
      evaluate_uniformChargedColourPullback g valid.1 projection amplitude charge Y balance width fibres]
    let _ : CharZero K := Algebra.charZero_of_charZero ℚ K
    exact mul_div_cancel_left₀ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr positive.ne'))

/-- Restrict to the original typed tag, retaining all edge labels.
The balanced promise makes the charged pullbacks evaluate the
ordinary class interactions with exact field recovery. -/
def constantDomainChargedClassStructuredFiniteQuery
    {I : Type} [Fintype I]
    (basis : Module.Basis (Fin dimension) ℚ K)
    (M : Fin b → Matrix (Fin q) (Fin q) K) (U : Fin u → Fin q → K)
    (D : Fin dt → Set (Fin q))
    (B : Fin b → Fin dt → Fin dt → Prop) (T : Fin u → Fin dt → Prop)
    (labels : Fin n → Fin b) (tag : Fin dt) (placed : ∀ l, B (labels l) tag tag)
    (classOf : D tag → I) (amplitude : D tag → Kˣ) (charge : Fin n → ℤ)
    (width : ℕ) (positive : 0 < width) (fibres : ∀ i, Nat.card {x // classOf x = i} = width)
    (Y : Fin n → Matrix I I K)
    (reads : ∀ l (i j : D tag), M (labels l) i.val j.val =
      binaryChargedColourPullback classOf amplitude charge Y l i j) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (BalancedPlaneValid charge))
      (SymPlGH.BitEncoding.restrict encoding.toFinEncoding (EncodedGraph B T))
      (numberFieldEncoding basis).toFinEncoding (numberFieldEncoding basis).toFinEncoding
      (fun g : {g // BalancedPlaneValid charge g} =>
        totalEvaluation Y (fun l : Fin 0 => l.elim0) (fun _ => 1) g.val)
      (fun g : {g : MixedCode // EncodedGraph B T g} =>
        totalEvaluation M (extendedUnaries U D) (fun _ => 1) g.val) := by
  have domain := constantDomainStructuredFiniteQuery basis M U D B T labels tag placed
  have values : (fun l (i j : D tag) => M (labels l) i.val j.val :
      Fin n → Matrix (D tag) (D tag) K) = binaryChargedColourPullback classOf amplitude charge Y := by
    funext l i j
    exact reads l i j
  rw [values] at domain
  exact domain.comp
    (uniformChargedColourPullbackStructuredFiniteQuery basis classOf amplitude charge width positive fibres Y)

end PlanarHom.Complexity.MixedCode
