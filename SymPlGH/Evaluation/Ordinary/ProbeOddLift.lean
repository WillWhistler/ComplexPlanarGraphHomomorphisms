module

public import SymPlGH.Evaluation.Ordinary.ProbeOddRange
public import SymPlGH.Evaluation.Ordinary.ProbePairTwoControl
public import SymPlGH.Evaluation.Ordinary.ClassLineCharge
public import SymPlGH.Evaluation.Ordinary.ProjPassesCalc

@[expose] public section

attribute [local simp] Function.swap

/-!
# The pinching passes the range of the odd chart; the dual state has the adjoint transport

Lemma 17.7.

* The maps passed by a projection are closed under scalars (`ProjPasses.smul'`). If the pinching
  passes a map `g` of the pair, the passage of the probe over the pair commutes with `g` on the
  probe, in the blocks of the strands (`pwb_comm_of_projPasses`). Applied to the range projection
  of the odd chart this is the invariance used for the odd passage (`ProbeOddLines`).
* The cable of the strand past the pair is self-conjugate under the exchange of its two strands
  (`wordCable_pair_star`, from `conj R((d,e),(a,b)) = R((d,a),(e,b))`). So the conjugate of a state
  with its strands exchanged (`pairDual`) has the adjoint transport
  (`probeTransport_pairDual`, `transportMatrix_pairDual`). This is the dual line read on `Xᵛ`.
-/

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Evaluation.Parity SymPlGH.Assembly
open SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Frames SymPlGH.Decision.Spaces Word
open OrderedCoordinateMatrix Matrix ChannelProjection
open scoped BigOperators Matrix Kronecker

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

section Abstract

variable {n : ℕ} {D : TriangleData n} {PK : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ}
  {E : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ}

/-- The maps passed by a projection are closed under scalars. -/
theorem ProjPasses.smul' {X Y : Word Unit} {g : Matrix (cI D PK Y) (cI D PK X) ℂ}
    (hg : ProjPasses D PK E g) (c : ℂ) : ProjPasses D PK E (c • g) := by
  intro y x' q x₀
  have h := hg y x' q x₀
  have e1 : ∑ k : Fin n × Fin n, ∑ y₀ : cI D PK Y, cpair D PK Y (y, x') (k, y₀) * E k q *
      (c • g) y₀ x₀ = c * ∑ k : Fin n × Fin n, ∑ y₀ : cI D PK Y,
        cpair D PK Y (y, x') (k, y₀) * E k q * g y₀ x₀ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y₀ _ => ?_
    simp only [Matrix.smul_apply, smul_eq_mul]
    ring
  have e2 : ∑ x₁ : cI D PK X, (c • g) y x₁ * ∑ k : Fin n × Fin n,
      cpair D PK X (x₁, x') (k, x₀) * E k q = c * ∑ x₁ : cI D PK X, g y x₁ *
        ∑ k : Fin n × Fin n, cpair D PK X (x₁, x') (k, x₀) * E k q := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    simp only [Matrix.smul_apply, smul_eq_mul]
    ring
  rw [e1, e2, h]

/-- **The pair passes a map commuting with the passage over the pair on the range of the
pinching**, in the blocks of the strands. -/
theorem pwb_comm_of_projPasses {C : CodeAtoms (Fin n)}
    {g : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ}
    (hg : ProjPasses D PK (pinchChannel C) (X := pair) (Y := pair) g) (p q' : Fin n × Fin n) :
    ∑ q, g q q' • (probeBlock D PK p.2 q.2 * probeBlock D PK p.1 q.1 * pinchChannel C) =
      ∑ p', g p p' • (probeBlock D PK p'.2 q'.2 * probeBlock D PK p'.1 q'.1 * pinchChannel C) := by
  ext x' q
  have h := hg p x' q q'
  have hw : ∀ a b : Fin n × Fin n, probeBlock D PK a.2 b.2 * probeBlock D PK a.1 b.1 =
      probeWordBlock D PK pair a b := fun a b => (probeWordBlock_pair a b).symm
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hw, Matrix.mul_apply]
  simp only [probeWordBlock] at *
  rw [← Finset.sum_comm] at h
  calc ∑ q₀, g q₀ q' * ∑ k, cpair D PK pair (p, x') (k, q₀) * pinchChannel C k q
      = ∑ q₀, ∑ k, cpair D PK pair (p, x') (k, q₀) * pinchChannel C k q * g q₀ q' := by
        refine Finset.sum_congr rfl fun q₀ _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
    _ = _ := h

/-- The conjugate of a state of the pair with its strands exchanged. -/
def pairDual (t : Fin n × Fin n → ℂ) : Fin n × Fin n → ℂ := fun p => star (t (p.2, p.1))

/-- **The cable of the strand past the pair is self-conjugate under the exchange of the two
strands.** -/
theorem wordCable_pair_star (y₁ y₂ i j x₁ x₂ : Fin n) :
    wordCable D PK pair ((y₁, y₂), i) (j, (x₁, x₂)) =
      star (wordCable D PK pair ((y₂, y₁), j) (i, (x₂, x₁))) := by
  show ∑ f, fourCycle D (y₁, f) (j, x₁) * fourCycle D (y₂, i) (f, x₂) =
    star (∑ f, fourCycle D (y₂, f) (i, x₂) * fourCycle D (y₁, j) (f, x₁))
  rw [star_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [star_mul', four_star_swap, four_star_swap, mul_comm]

section Dual

variable {c : (Fin n × Fin n) × Fin n → Fin n × (Fin n × Fin n) → ℂ}
  (hc : ∀ y₁ y₂ i j x₁ x₂ : Fin n, c ((y₁, y₂), i) (j, (x₁, x₂)) = star (c ((y₂, y₁), j) (i, (x₂, x₁))))
include hc

/-- The cable passage of the dual state is the conjugate of the cable passage. -/
theorem cableW_pairDual (t : Fin n × Fin n → ℂ) (y : Fin n × Fin n) (a' a : Fin n) :
    cableW c (pairDual t) (y, a') a = star (cableW c t ((y.2, y.1), a) a') := by
  obtain ⟨y₁, y₂⟩ := y
  simp only [cableW, pairDual, star_sum, star_mul', Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => ?_
  rw [hc y₁ y₂ a' a x₂ x₁]

/-- **The dual state has the adjoint transport.** -/
theorem probeTransport_pairDual (t : Fin n × Fin n → ℂ) (X : Matrix (Fin n) (Fin n) ℂ) :
    probeTransport c (pairDual t) X = probeTransportAdj c t X := by
  ext a' b'
  rw [probeTransport_entry]
  simp only [cableW_pairDual hc, star_star]
  unfold probeTransportAdj
  simp only [Matrix.sum_apply, Matrix.mul_apply, transpose_apply, map_apply, cableBlock, Matrix.of_apply,
    Finset.sum_mul]
  refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun y => ?_
  simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [Prod.swap]

/-- The transport matrix of the dual state is the adjoint of the transport matrix. -/
theorem transportMatrix_pairDual (t : Fin n × Fin n → ℂ) :
    transportMatrix c (pairDual t) = (transportMatrix c t)ᴴ := by
  apply pair_ext
  intro V
  rw [transportMatrix_mulVec, transportMatrix_adj_mulVec, probeTransport_pairDual hc]

end Dual

end Abstract

end SymPlGH.Evaluation.Ordinary
