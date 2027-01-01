module

public import SymPlGH.Core.SupportedRegularCoefficientTrace
public import SymPlGH.Core.FrobeniusRegularMetric
public import SymPlGH.Core.SplitMatrixAlgebraRegularTrace

/-!
# Physical pairing in the exact split

The physical point metric is the trace of the represented adjoint
product. The exact regular trace identifies its block weights as
the matrix sizes, with the split itself taken over the coefficient
field.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical Matrix

variable {K X H : Type*} [Field K] [Algebra K ℂ]
  [Fintype X] [DecidableEq X] [Fintype H] [DecidableEq H]

local notation "emb" => algebraMap K ℂ

variable {P : Matrix X X ℂ} {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
variable (laws : SupportedUnitalProduct P m η)
variable (E : Matrix X H ℂ) (iso : Eᴴ*E=1) (range : E*Eᴴ=P)
variable (m₀ : Matrix X (X × X) K) (mRead : m₀.map (algebraMap K ℂ) = m)
  (η₀ : Matrix X Unit K) (ηRead : η₀.map (algebraMap K ℂ) = η)
variable (P₀ : Matrix X X K) (readP : P₀.map (algebraMap K ℂ) = P) (idem : P₀*P₀=P₀)

local notation "B" => supportedRegularCoefficientAlgebra laws E iso range m₀ mRead η₀ ηRead
local notation "point" => laws.pointChart E iso range

variable {r : ℕ} (d : Fin r → ℕ)
variable (chart : supportedRegularCoefficientAlgebra laws E iso range m₀ mRead η₀ ηRead ≃ₐ[K]
  ∀ i : Fin r, Matrix (Fin (d i)) (Fin (d i)) K)

include readP idem in
set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 80000 in
/-- The complex operator trace reads the algebraic split trace with
one factor of the matrix size on each block. -/
theorem supportedRegularCoefficientRepresentation_trace_split (a : B) :
    a.val.val.trace = ∑ i, (d i : ℂ) * ((chart a i).map emb).trace := by
  let B' : Subalgebra K (SupportedRegularAlgebra laws E iso range) := B
  let : AddCommGroup B' := (Subalgebra.toRing B').toAddCommGroup
  let : Module K B' := inferInstance
  let D := ∀ i : Fin r, Matrix (Fin (d i)) (Fin (d i)) K
  let e : B' ≃ₐ[K] D := chart
  have conjugate : e.toLinearEquiv.conj (Algebra.lmul K B' a) = Algebra.lmul K D (e a) := by
    apply LinearMap.ext
    intro b
    change e (a * e.symm b) = e a * b
    rw [map_mul,e.apply_symm_apply]
  have arithmetic :
      LinearMap.trace K B' (Algebra.lmul K B' a) = ∑ i, (d i : K) * (e a i).trace := by
    rw [← LinearMap.trace_conj' (Algebra.lmul K B' a) e.toLinearEquiv,conjugate]
    exact splitMatrixAlgebra_regularTrace_overField d (e a)
  have source := supportedRegularCoefficientRepresentation_trace laws E iso range
    m₀ mRead η₀ ηRead P₀ readP idem a
  change a.val.val.trace = emb (LinearMap.trace K B' (Algebra.lmul K B' a)) at source
  rw [source,arithmetic,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul,map_natCast]
  exact congrArg ((d i : ℂ) * ·) (AddMonoidHom.map_trace emb (e a i))

include readP idem in
/-- An adjoint-compatible split over the coefficient field gives
the block-size-weighted physical inner product. -/
theorem supportedRegularCoefficientPoint_pairing_split
    (dagger : SpecialDaggerFrobeniusMatrix m η P)
    (unitNorm : (ηᴴ*η) () () = P.trace)
    (conjugate : K →+* K) (readConj : ∀ c, emb (conjugate c) = star (emb c))
    (compatible : ∀ (x y : B), y.val.val = x.val.valᴴ → ∀ i,
      (chart y i).map emb = ((chart x i).map emb)ᴴ)
    (a b : B) :
    ((point a.val).valᴴ * (point b.val).val) () () =
      ∑ i, (d i : ℂ) * (((chart a i).map emb)ᴴ * (chart b i).map emb).trace := by
  obtain ⟨adj,read⟩ := supportedRegularCoefficientRepresentation_adjoint_closed
    laws E iso range m₀ mRead η₀ ηRead dagger conjugate readConj a
  change adj.val.val = a.val.valᴴ at read
  have pair := frobeniusRegularEval_pairing_trace P E iso range laws.output laws.left_input
    laws.right_input dagger laws.unitSupport unitNorm a.val b.val
  change ((point a.val).valᴴ * (point b.val).val) () () = (a.val.valᴴ * b.val.val).trace at pair
  rw [pair,← read]
  change (adj*b : B).val.val.trace = _
  rw [supportedRegularCoefficientRepresentation_trace_split laws E iso range m₀ mRead η₀ ηRead
    P₀ readP idem d chart]
  simp only [map_mul,Pi.mul_apply,Matrix.map_mul,compatible a adj read]

end SymPlGH.CopyPartition
