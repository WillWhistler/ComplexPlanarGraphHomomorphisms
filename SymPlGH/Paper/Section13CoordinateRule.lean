module

public import SymPlGH.Evaluation.Frames.PhysicalLinear
public import SymPlGH.Evaluation.Frames.IntertwinedRays

/-!
# The coordinate rule in both directions

The coordinate rule (Theorem 13.16) realizes the literal code category of a label wire,
the diagrams of a finite set with its copying tensor, its basis vectors and the exchange, by the
realisable maps on strings of the wire: for every copy basis of the code there is a physical rule
`D` that respects composition, juxtaposition and adjoints and carries the exchange to the
self-passage (`CopyCoordinates.exists_codeRealization_copy`), and it can be taken linear
(`CopyCoordinates.exists_linearPhysicalRule`).

This file adds the converse. The realization is injective (`PhysicalRule.IsInjective`): on one
point it is a conjugation by an isometry, and at width at least two the realization of a literal
map `M` is the physical map `g` with `(M ⊗ Q) U_X = U_Y (Q ⊗ g)` for the opening `U` of words and
a nonzero multiplicity projection `Q` below the regular summand, so that `M ⊗ Q = U_Y (Q ⊗ g) U_X^*`
and `g` determines `M` (`RealizationData.physCoord_injective`). Hence every copy basis carries a
linear injective physical rule (`exists_injective_linearPhysicalRule`), and for such a rule a linear
relation holds among literal maps if and only if it holds among their realizations
(`PhysicalRule.relation_iff`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.CoordinateRule

open Matrix SymPlGH.CopyPartition SymPlGH.Decision.Spaces OrderedCoordinateMatrix
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeOpeningCoordinates
open SymPlGH.Evaluation.Frames.WordOpening SymPlGH.Evaluation.Structural
  SymPlGH.Evaluation.Symmetric
open scoped Matrix Kronecker

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {Kin : CodeOpeningInput Φ.passage}

/-- **An injective physical rule**: two generated literal maps with the same realization are equal.
    -/
def IsInjective {k : ℕ} {x₀ : Fin k} (D : PhysicalRule Kin k x₀) : Prop :=
  ∀ {X Y : Word Bool} (M M' : Word.Mat (fun _ => k) X Y)
    (hM : M ∈ (ordinary k (CodeGen k) (codeGenRead x₀)).homSpan X Y)
    (hM' : M' ∈ (ordinary k (CodeGen k) (codeGenRead x₀)).homSpan X Y),
    D.phys M hM = D.phys M' hM' → M = M'

namespace CopyCoordinates

open CodeOpeningCoordinates.CopyCoordinates

/-- Conjugation by two isometries is injective. -/
theorem conj_injective {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ]
    [Fintype δ] [DecidableEq β]
    [DecidableEq δ] (U : Matrix α β ℂ) (V : Matrix γ δ ℂ) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    {M M' : Matrix β δ ℂ} (h : U * M * Vᴴ = U * M' * Vᴴ) : M = M' := by
  have key : ∀ A : Matrix β δ ℂ, A = Uᴴ * (U * A * Vᴴ) * V := by
    intro A
    calc A = (Uᴴ * U) * A * (Vᴴ * V) := by rw [hU, hV, Matrix.one_mul, Matrix.mul_one]
      _ = Uᴴ * (U * A * Vᴴ) * V := by simp only [Matrix.mul_assoc]
  rw [key M, key M', h]

/-- The rule on one point is injective: it is the conjugation `M ↦ ι_Y M ι_X^*` by the copy-basis
isometry. -/
theorem lineRule_isInjective (B : CodeOpeningCoordinates.CopyCoordinates Kin) (hk : B.k = 1) :
    IsInjective (B.lineRule hk) := by
  intro X Y M M' _ _ h
  change B.kinIota hk Y * M * (B.kinIota hk X)ᴴ = B.kinIota hk Y * M' * (B.kinIota hk X)ᴴ at h
  exact conj_injective _ _ (B.kinIota_isometry Y) (B.kinIota_isometry X) h

variable {B : CodeOpeningCoordinates.CopyCoordinates Kin} {n : ℕ} {hk : B.k = n + 2}
  {G : Word Bool → Word Bool → Type} {t : ∀ {X Y : Word Bool},
    G X Y → Word.Mat (fun _ => n + 2) X Y}
  {a₀ x₀ : Fin (n + 2)}

/-- **The physical map determines the literal map** (the converse of the coordinate rule at width at
least two): `M ⊗ Q = U_Y (Q ⊗ g) U_X^*` with `Q ≠ 0`, so two literal maps with the same intertwined
physical map are equal. -/
theorem physCoord_injective (D : B.RealizationData hk t a₀ x₀) {X Y : Word Bool}
    {M M' : Word.Mat (fun _ => n + 2) X Y} (hM : M ∈ (ordinary (n + 2) G t).homSpan X Y)
    (hM' : M' ∈ (ordinary (n + 2) G t).homSpan X Y) (h : D.physCoord M hM = D.physCoord M' hM') :
    M = M' := by
  have flip := (B.reindex (n + 2) hk).codeFamily.selfPorts_flip ()
  have hQ := pointMultiplicity_ne_zero (B.kinR hk) _ _ _ _ _ flip a₀ x₀ D.slot
  have right := D.multiplicity_laws.2.2.2
  have e₁ := (D.physCoord_spec M hM).2.kron_eq right
  have e₂ := (D.physCoord_spec M' hM').2.kron_eq right
  rw [h] at e₁
  exact kron_right_injective hQ (e₁.trans e₂.symm)

/-- The rule of width at least two is injective. -/
theorem rule_isInjective (D : B.RealizationData hk (codeGenRead x₀) a₀ x₀) :
    IsInjective D.rule := by
  intro X Y M M' hM hM' h
  change B.kinIota hk Y * D.physCoord M hM * (B.kinIota hk X)ᴴ =
    B.kinIota hk Y * D.physCoord M' hM' * (B.kinIota hk X)ᴴ at h
  exact physCoord_injective D hM hM'
    (conj_injective _ _ (B.kinIota_isometry Y) (B.kinIota_isometry X) h)

end CopyCoordinates

/-- **The coordinate rule, both directions** (Theorem 13.16): every copy basis of the
code of a label wire carries a physical rule realizing its literal code category (the diagrams of a
finite set, its copying tensor, its basis vectors and the exchange, by realisable maps of the wire,
respecting composition, juxtaposition and adjoints and carrying the exchange to the self-passage)
that is linear and injective. -/
theorem exists_injective_linearPhysicalRule (B : CodeOpeningCoordinates.CopyCoordinates Kin) :
    ∃ (x₀ : Fin B.k) (D : PhysicalRule Kin B.k x₀), D.IsLinear ∧ IsInjective D := by
  obtain ⟨a, ha⟩ := B.exists_point_eq
  suffices h : ∀ k (hk : B.k = k), ∃ (x₀ : Fin k) (D : PhysicalRule Kin k x₀), D.IsLinear ∧
    IsInjective D from
    h _ rfl
  intro k hk
  match k, hk with
  | 0, hk => exact (Fin.cast hk a).elim0
  | 1, hk => exact ⟨0, B.lineRule hk, B.lineRule_isLinear hk,
    CopyCoordinates.lineRule_isInjective B hk⟩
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
    exact ⟨x₀, D.rule, CodeOpeningCoordinates.CopyCoordinates.RealizationData.rule_isLinear D,
      CopyCoordinates.rule_isInjective D⟩

section Relations

variable {k : ℕ} {x₀ : Fin k} (D : PhysicalRule Kin k x₀)

/-- A linear rule carries the zero map to zero. -/
theorem phys_zero (hD : D.IsLinear) {X Y : Word Bool}
    (hz : (0 : Word.Mat (fun _ => k) X Y) ∈ (ordinary k (CodeGen k) (codeGenRead x₀)).homSpan X Y) :
    D.phys (0 : Word.Mat (fun _ => k) X Y) hz = 0 :=
  (D.phys_congr (zero_smul ℂ (0 : Word.Mat (fun _ => k) X Y)).symm hz
    (Submodule.smul_mem _ 0 hz)).trans
    ((hD.2 0 0 hz).trans (zero_smul ℂ _))

/-- A linear rule carries a finite linear combination of generated literal maps to the same
combination of their realizations. -/
theorem phys_sum (hD : D.IsLinear) {X Y : Word Bool} {ι : Type} (s : Finset ι) (c : ι → ℂ)
    (M : ι → Word.Mat (fun _ => k) X Y) (hM : ∀ i,
      M i ∈ (ordinary k (CodeGen k) (codeGenRead x₀)).homSpan X Y)
    (hsum : (∑ i ∈ s, c i • M i) ∈ (ordinary k (CodeGen k) (codeGenRead x₀)).homSpan X Y) :
    D.phys (∑ i ∈ s, c i • M i) hsum = ∑ i ∈ s, c i • D.phys (M i) (hM i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hz := Submodule.zero_mem ((ordinary k (CodeGen k) (codeGenRead x₀)).homSpan X Y)
    exact (D.phys_congr (Finset.sum_empty) hsum hz).trans
      ((phys_zero D hD hz).trans Finset.sum_empty.symm)
  | insert j s hj ih =>
    have hs : (∑ i ∈ s, c i • M i) ∈ (ordinary k (CodeGen k) (codeGenRead x₀)).homSpan X Y :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hM i)
    have hcm := Submodule.smul_mem ((ordinary k (CodeGen k) (codeGenRead x₀)).homSpan
      X Y) (c j) (hM j)
    have hadd := Submodule.add_mem _ hcm hs
    refine (D.phys_congr (Finset.sum_insert hj) hsum hadd).trans ((hD.1 _ _ hcm hs).trans ?_)
    refine (congrArg₂ (· + ·) (hD.2 (c j) (M j) (hM j)) (ih hs)).trans ?_
    rw [Finset.sum_insert hj]

/-- **A linear relation holds among literal maps if and only if it holds among their realizations**,
for a linear injective physical rule. -/
theorem relation_iff (hD : D.IsLinear) (hinj : IsInjective D) {X Y : Word Bool}
    {ι : Type} (s : Finset ι)
    (c : ι → ℂ) (M : ι → Word.Mat (fun _ => k) X Y)
    (hM : ∀ i, M i ∈ (ordinary k (CodeGen k) (codeGenRead x₀)).homSpan X Y) :
    ∑ i ∈ s, c i • D.phys (M i) (hM i) = 0 ↔ ∑ i ∈ s, c i • M i = 0 := by
  have hsum : (∑ i ∈ s, c i • M i) ∈ (ordinary k (CodeGen k) (codeGenRead x₀)).homSpan X Y :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hM i)
  have hz := Submodule.zero_mem ((ordinary k (CodeGen k) (codeGenRead x₀)).homSpan X Y)
  rw [← phys_sum D hD s c M hM hsum]
  constructor
  · intro h
    exact hinj _ _ hsum hz (h.trans (phys_zero D hD hz).symm)
  · intro h
    exact (D.phys_congr h hsum hz).trans (phys_zero D hD hz)

end Relations

end SymPlGH.Paper.CoordinateRule
