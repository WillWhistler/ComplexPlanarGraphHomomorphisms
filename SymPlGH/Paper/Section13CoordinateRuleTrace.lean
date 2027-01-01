module

public import SymPlGH.Paper.Section13CoordinateRule

/-!
# The coordinate rule preserves the trace form

The realization of the literal code category of a label wire constructed for the coordinate rule
(`exists_injective_linearPhysicalRule`) preserves the trace form `tr (f^* g)`: on one point it is a
conjugation by isometries, and at width at least two the realization `g` of a literal map `M`
satisfies `M ⊗ Q = U_Y (Q ⊗ g) U_X^*` for the opening `U` of words (a partial isometry with
`U^* U = O ⊗ 1`) and a nonzero multiplicity projection `Q` below the regular summand `O`, so that
`tr (M^* M') tr Q = tr (g^* g') tr Q`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.CoordinateRule

open Matrix SymPlGH.CopyPartition SymPlGH.Decision.Spaces OrderedCoordinateMatrix
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeOpeningCoordinates
open SymPlGH.Evaluation.Frames.WordOpening SymPlGH.Evaluation.Structural
  SymPlGH.Evaluation.Symmetric
open scoped Matrix Kronecker ComplexOrder

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {Kin : CodeOpeningInput Φ.passage}

/-- **A physical rule preserves the trace form** when `tr ((phys M)^* (phys M')) = tr (M^* M')` for
any two generated literal maps with the same source and target. -/
def PreservesTraceForm {k : ℕ} {x₀ : Fin k} (D : PhysicalRule Kin k x₀) : Prop :=
  ∀ {X Y : Word Bool} (M M' : Word.Mat (fun _ => k) X Y)
    (hM : M ∈ (ordinary k (CodeGen k) (codeGenRead x₀)).homSpan X Y)
    (hM' : M' ∈ (ordinary k (CodeGen k) (codeGenRead x₀)).homSpan X Y),
    ((D.phys M hM)ᴴ * D.phys M' hM').trace = (Mᴴ * M').trace

/-- Conjugation by two isometries preserves the trace form. -/
theorem trace_conj_isometry {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [DecidableEq β] [DecidableEq δ]
    (U : Matrix α β ℂ) (V : Matrix γ δ ℂ) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (M M' : Matrix β δ ℂ) :
    ((U * M * Vᴴ)ᴴ * (U * M' * Vᴴ)).trace = (Mᴴ * M').trace := by
  have expand : (U * M * Vᴴ)ᴴ * (U * M' * Vᴴ) = V * (Mᴴ * M') * Vᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul]
  rw [expand, Matrix.trace_mul_cycle, hV, Matrix.one_mul]

/-- A nonzero Hermitian idempotent has nonzero trace. -/
theorem trace_ne_zero_of_projection {α : Type} [Fintype α] [DecidableEq α] {Q : Matrix α α ℂ}
    (herm : Qᴴ = Q) (idem : Q * Q = Q) (live : Q ≠ 0) : Q.trace ≠ 0 := by
  intro zero
  apply live
  have gram : (Qᴴ * Q).trace = 0 := by rw [herm, idem, zero]
  exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp gram

namespace CopyCoordinates

open CodeOpeningCoordinates.CopyCoordinates

variable {B : CodeOpeningCoordinates.CopyCoordinates Kin} {n : ℕ} {hk : B.k = n + 2}
  {G : Word Bool → Word Bool → Type} {t : ∀ {X Y : Word Bool},
    G X Y → Word.Mat (fun _ => n + 2) X Y}
  {a₀ x₀ : Fin (n + 2)}

/-- **The physical coordinates preserve the trace form** at width at least two. -/
theorem physCoord_trace (D : B.RealizationData hk t a₀ x₀) {X Y : Word Bool}
    {M M' : Word.Mat (fun _ => n + 2) X Y} (hM : M ∈ (ordinary (n + 2) G t).homSpan X Y)
    (hM' : M' ∈ (ordinary (n + 2) G t).homSpan X Y) :
    ((D.physCoord M hM)ᴴ * D.physCoord M' hM').trace = (Mᴴ * M').trace := by
  have flip := (B.reindex (n + 2) hk).codeFamily.selfPorts_flip ()
  have hQ := pointMultiplicity_ne_zero (B.kinR hk) _ _ _ _ _ flip a₀ x₀ D.slot
  obtain ⟨herm, idem, left, right⟩ := D.multiplicity_laws
  set Q := B.kinMultiplicity hk a₀ x₀
  set g := D.physCoord M hM
  set g' := D.physCoord M' hM'
  have e₁ := (D.physCoord_spec M hM).2.kron_eq right
  have e₂ := (D.physCoord_spec M' hM').2.kron_eq right
  have projX := (wordOpen_projections (B.kinR hk) ((B.reindex (n + 2) hk).codeFamily.selfPorts_square ())
    ((B.reindex (n + 2) hk).codeFamily.selfPorts_braid ())
    ((B.reindex (n + 2) hk).codeFamily.selfPorts_adjoint ())
    ((B.reindex (n + 2) hk).codeFamily.selfPorts_fix ())
    ((B.reindex (n + 2) hk).codeFamily.selfPorts_natural ()) X).1
  have projY := (wordOpen_projections (B.kinR hk) ((B.reindex (n + 2) hk).codeFamily.selfPorts_square ())
    ((B.reindex (n + 2) hk).codeFamily.selfPorts_braid ())
    ((B.reindex (n + 2) hk).codeFamily.selfPorts_adjoint ())
    ((B.reindex (n + 2) hk).codeFamily.selfPorts_fix ())
    ((B.reindex (n + 2) hk).codeFamily.selfPorts_natural ()) Y).1
  set U := wordOpen (B.kinR hk) ((B.reindex (n + 2) hk).codeFamily.selfPorts_square ())
    ((B.reindex (n + 2) hk).codeFamily.selfPorts_braid ())
    ((B.reindex (n + 2) hk).codeFamily.selfPorts_adjoint ())
    ((B.reindex (n + 2) hk).codeFamily.selfPorts_fix ())
    ((B.reindex (n + 2) hk).codeFamily.selfPorts_natural ())
  set O := B.kinO hk
  replace projX : (U X)ᴴ * U X = O ⊗ₖ (1 : Matrix (Word.Index (fun _ : Bool => n + 2) X)
      (Word.Index (fun _ : Bool => n + 2) X) ℂ) := projX
  replace projY : (U Y)ᴴ * U Y = O ⊗ₖ (1 : Matrix (Word.Index (fun _ : Bool => n + 2) Y)
      (Word.Index (fun _ : Bool => n + 2) Y) ℂ) := projY
  -- the literal side
  have lit : ((M ⊗ₖ Q)ᴴ * (M' ⊗ₖ Q)).trace = (Mᴴ * M').trace * Q.trace := by
    rw [Matrix.conjTranspose_kronecker, herm, ← Matrix.mul_kronecker_mul, idem,
      Matrix.trace_kronecker]
  -- the physical side
  have middle : (Q ⊗ₖ g)ᴴ * (O ⊗ₖ (1 : Matrix (Word.Index (fun _ : Bool => n + 2) Y)
      (Word.Index (fun _ : Bool => n + 2) Y) ℂ)) * (Q ⊗ₖ g') = Q ⊗ₖ (gᴴ * g') := by
    rw [Matrix.conjTranspose_kronecker, herm, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, right, idem]
  have phys : ((M ⊗ₖ Q)ᴴ * (M' ⊗ₖ Q)).trace = Q.trace * (gᴴ * g').trace := by
    rw [e₁, e₂]
    have expand : (U Y * (Q ⊗ₖ g) * (U X)ᴴ)ᴴ * (U Y * (Q ⊗ₖ g') * (U X)ᴴ) =
        U X * ((Q ⊗ₖ g)ᴴ * ((U Y)ᴴ * U Y) * (Q ⊗ₖ g')) * (U X)ᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [expand, projY, middle, Matrix.trace_mul_cycle, projX, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, left, Matrix.trace_kronecker]
  have tQ := trace_ne_zero_of_projection herm idem hQ
  have := lit.symm.trans phys
  rw [mul_comm] at this
  exact (mul_left_cancel₀ tQ this).symm

end CopyCoordinates

/-- **The coordinate rule with the trace form.** Every copy basis of the code of a label wire
carries a physical rule realizing its literal code category (the diagrams of a finite set with its
copying tensor, its basis vectors and the exchange, by realisable maps of the wire, respecting
composition, juxtaposition and adjoints and carrying the exchange to the self-passage) that is
linear, injective and preserves the trace form `tr (f^* g)`. -/
theorem exists_injective_linearPhysicalRule_trace (B : CodeOpeningCoordinates.CopyCoordinates Kin) :
    ∃ (x₀ : Fin B.k) (D : PhysicalRule Kin B.k x₀), D.IsLinear ∧ IsInjective D ∧
      PreservesTraceForm D := by
  obtain ⟨a, ha⟩ := B.exists_point_eq
  suffices h : ∀ k (hk : B.k = k), ∃ (x₀ : Fin k) (D : PhysicalRule Kin k x₀), D.IsLinear ∧
    IsInjective D ∧ PreservesTraceForm D from
    h _ rfl
  intro k hk
  match k, hk with
  | 0, hk => exact (Fin.cast hk a).elim0
  | 1, hk =>
    refine ⟨0, B.lineRule hk, B.lineRule_isLinear hk,
      CopyCoordinates.lineRule_isInjective B hk, ?_⟩
    intro X Y M M' _ _
    exact trace_conj_isometry _ _ (B.kinIota_isometry Y) (B.kinIota_isometry X) M M'
  | n + 2, hk =>
    have point : Kin.point = (B.reindex (n + 2) hk).e (Fin.cast hk a) := by
      rw [ha]
      change B.e a = B.e (Fin.cast hk.symm (Fin.cast hk a))
      simp
    obtain ⟨x₀, slot⟩ := WordOpening.exists_slotPoint_ne_zero (B.kinR hk)
      ((B.reindex (n + 2) hk).codeFamily.selfPorts_square ())
      ((B.reindex (n + 2) hk).codeFamily.selfPorts_braid ())
      ((B.reindex (n + 2) hk).codeFamily.selfPorts_adjoint ())
      ((B.reindex (n + 2) hk).codeFamily.selfPorts_fix ())
      ((B.reindex (n + 2) hk).codeFamily.selfPorts_natural ())
      ((B.reindex (n + 2) hk).codeFamily.selfPorts_flip ()) (Fin.cast hk a)
    let D := CodeOpeningCoordinates.CopyCoordinates.realization_data B hk x₀
      (Fin.cast hk a) point slot
    refine ⟨x₀, D.rule, CodeOpeningCoordinates.CopyCoordinates.RealizationData.rule_isLinear D,
      CopyCoordinates.rule_isInjective D, ?_⟩
    intro X Y M M' hM hM'
    change ((B.kinIota hk Y * D.physCoord M hM * (B.kinIota hk X)ᴴ)ᴴ *
      (B.kinIota hk Y * D.physCoord M' hM' * (B.kinIota hk X)ᴴ)).trace = _
    rw [trace_conj_isometry _ _ (B.kinIota_isometry Y) (B.kinIota_isometry X)]
    exact CopyCoordinates.physCoord_trace D hM hM'

end SymPlGH.Paper.CoordinateRule
