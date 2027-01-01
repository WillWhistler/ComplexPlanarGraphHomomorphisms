module

public import SymPlGH.Problem.Dressed.DressedLaurentSamples

/-!
# The top projection of a Gram matrix with a phase chart

`IsTopEigenprojection G P` says that `P` is the orthogonal projection on the
eigenspace of the largest eigenvalue of `G`: `P` is self-adjoint and
idempotent, and its fixed vectors are the eigenvectors of `G` for an
eigenvalue `top ≥ ‖μ‖` for every eigenvalue `μ`. Such a projection is unique.

A Gram phase chart (support on components, unit phases `ψ_x`, equal row sums
of the moduli) has as its top projection the matrix with the entries
`ψ_x ψ̄_y / |O|` on each component `O` and zero elsewhere.

For a dressed block at a point of its torus, when the problem is not
`#P`-hard, the Gram matrix on either shore has constant diagonal, its entries
on a component have phases `ψ_x ψ̄_y` that are roots of unity, and its top
projection has the entries `ψ_x ψ̄_y / |O|` (`dressedGram_rootsOfUnity_topProjection`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.TwoSorted
open SymPlGH.TwoSorted.TwinPhaseCompletionData
open SymPlGH.Core SymPlGH.Bridge
open SymPlGH.Statement (qbarComplexPhase qbarComplexPhase_embed)
open scoped Classical Matrix

/-- `P` is the orthogonal projection on the eigenspace of the largest
eigenvalue of `G`. -/
def IsTopEigenprojection {X : Type*} [Fintype X] (G P : Matrix X X ℂ) : Prop :=
  P * P = P ∧ Pᴴ = P ∧ ∃ top : ℝ, (∃ v : X → ℂ, v ≠ 0 ∧ G *ᵥ v = (top : ℂ) • v) ∧
    (∀ (μ : ℂ) (v : X → ℂ), v ≠ 0 → G *ᵥ v = μ • v → ‖μ‖ ≤ top) ∧
    ∀ v : X → ℂ, G *ᵥ v = (top : ℂ) • v ↔ P *ᵥ v = v

/-- The orthogonal projection on the top eigenspace is unique. -/
theorem IsTopEigenprojection.unique {X : Type*} [Fintype X] {G P Q : Matrix X X ℂ}
    (hP : IsTopEigenprojection G P) (hQ : IsTopEigenprojection G Q) : P = Q := by
  obtain ⟨idemP, adjP, a, ⟨v, hv, eigv⟩, boundP, fixP⟩ := hP
  obtain ⟨idemQ, adjQ, b, ⟨w, hw, eigw⟩, boundQ, fixQ⟩ := hQ
  have ab : a ≤ b := by
    have h := boundQ (a : ℂ) v hv eigv
    rw [Complex.norm_real, Real.norm_eq_abs] at h
    exact (le_abs_self a).trans h
  have ba : b ≤ a := by
    have h := boundP (b : ℂ) w hw eigw
    rw [Complex.norm_real, Real.norm_eq_abs] at h
    exact (le_abs_self b).trans h
  have same : a = b := le_antisymm ab ba
  subst same
  have fixed (u : X → ℂ) : P *ᵥ u = u ↔ Q *ᵥ u = u := (fixP u).symm.trans (fixQ u)
  have QP : Q * P = P := by
    apply Matrix.ext_iff_mulVec.mpr
    intro u
    rw [← Matrix.mulVec_mulVec]
    apply (fixed (P *ᵥ u)).mp
    rw [Matrix.mulVec_mulVec, idemP]
  have PQ : P * Q = Q := by
    apply Matrix.ext_iff_mulVec.mpr
    intro u
    rw [← Matrix.mulVec_mulVec]
    apply (fixed (Q *ᵥ u)).mpr
    rw [Matrix.mulVec_mulVec, idemQ]
  calc P = Pᴴ := adjP.symm
    _ = (Q * P)ᴴ := by rw [QP]
    _ = P * Q := by rw [Matrix.conjTranspose_mul, adjP, adjQ]
    _ = Q := PQ

/-- The explicit matrix with entries `ψ_x ψ̄_y / |O|` on each component `O`
of a Gram phase chart, and zero between components. -/
def chartTopMatrix {X I : Type} [Fintype X] {H : Matrix X X ℂ} (C : GramComponentPhaseChart H I) :
    Matrix X X ℂ := fun x y =>
  if C.component x = C.component y then
    C.phase x * star (C.phase y) /
      ((Finset.univ.filter fun w => C.component w = C.component x).card : ℂ)
  else 0

theorem chartTopMatrix_eq {X I : Type} [Fintype X] {H : Matrix X X ℂ}
    (C : GramComponentPhaseChart H I) : chartTopMatrix C = C.componentTopProjection := by
  ext x y
  unfold chartTopMatrix GramComponentPhaseChart.componentTopProjection GramComponentPhaseChart.fibre
  by_cases h : C.component x = C.component y
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

/-- The top projection of a matrix with a Gram phase chart has the entries
`ψ_x ψ̄_y / |O|` on each component `O` and zero elsewhere; the largest
eigenvalue is the common row sum of the moduli. -/
theorem isTopEigenprojection_chartTopMatrix {X I : Type} [Fintype X] [Nonempty X]
    {H : Matrix X X ℂ} (C : GramComponentPhaseChart H I) :
    IsTopEigenprojection H (chartTopMatrix C) := by
  rw [chartTopMatrix_eq]
  refine ⟨C.componentTopProjection_idempotent, C.componentTopProjection_adjoint, C.cap,
    C.exists_atCap, fun μ v hv eig => C.norm_eigenvalue_le μ v hv eig, fun v => ⟨fun eig =>
      C.componentTopProjection_eq_self_of_atCap v eig, fun fix => ?_⟩⟩
  have h := C.componentTopProjection_range_atCap v
  rwa [fix] at h

variable {F : ExactFieldPresentation} {l r c d : ℕ} (D : TwinPhaseCompletionData F l r c d)
local notation "Dom" => crossDomains l r

/-- **Gram phases and top projection at a torus point.** Suppose the reduced
zero-free block is not `#P`-hard and `N` is an algebraic point of its torus.
On either shore, the Gram matrix `H` of the dressed block has a phase chart
(`H x y = ψ_x ‖H x y‖ ψ̄_y`, with `H x y ≠ 0` exactly within components), a
positive constant diagonal, products `ψ_x ψ̄_y` of finite order within each
component, and top projection equal to the matrix `ψ_x ψ̄_y / |O|` inside each
component `O`, zero across components. -/
theorem dressedGram_rootsOfUnity_topProjection [Nonempty (Dom 0)] [Nonempty (Dom 1)]
    (N : Dom 0 × Dom 1 → Qbarˣ) (relations : D.RespectsActualCrossRelations N)
    (reduced : D.HasReducedCore) (zeroFree : ∀ i j, D.core i j ≠ 0)
    (notHard : ¬ IsTuringHard D.originalPresentation.symmetricBlockPresentation) (side : Bool) :
    let H := (D.dressedGramOn N side).map qbarComplexEmbedding
    ∃ (k : ℕ) (P : GramComponentPhaseChart H (Fin k)) (diagonal : ℝ),
      0 < diagonal ∧ (∀ x, H x x = (diagonal : ℂ)) ∧
      (∀ x y, H x y = P.phase x * (‖H x y‖ : ℂ) * star (P.phase y)) ∧
      (∀ x y, H x y ≠ 0 ↔ P.component x = P.component y) ∧
      (∀ x y, P.component x = P.component y → IsOfFinOrder (P.phase x * star (P.phase y))) ∧
      IsTopEigenprojection H (chartTopMatrix P) := by
  intro H
  obtain ⟨C, _, _, P, _, _, _, _, _, _⟩ :=
    D.exists_dressedGramPhysicalChart_core N relations reduced zeroFree notHard side
  obtain ⟨diagonal, positive, read⟩ :=
    D.dressedRows_gram_positiveDiagonal N relations reduced zeroFree notHard side
  have gram : D.dressedRows N side * (D.dressedRows N side)ᴴ = H := D.dressedRows_gram N side
  have nonempty : Nonempty (Dom (crossCapRoot side)) := by cases side <;> assumption
  refine ⟨C.count, P, diagonal, positive, fun x => by rw [← gram]; exact read x, P.phased,
    P.support, fun x y same => ?_, isTopEigenprojection_chartTopMatrix P⟩
  obtain ⟨phase, phaseRead, torsion⟩ := D.exists_dressedComponentPhaseGauge_finiteOrder reduced
    zeroFree notHard N relations side P
  have live : H x y ≠ 0 := (P.support x y).mpr same
  have finite : IsOfFinOrder (qbarComplexEmbedding (qbarComplexPhase (D.dressedGramOn N side x y))) := by
    rw [phaseRead, ite_eq_left same]
    exact qbarComplexEmbedding.toMonoidHom.isOfFinOrder (Units.isOfFinOrder_val.mpr (torsion x y same))
  rw [qbarComplexPhase_embed] at finite
  change IsOfFinOrder (H x y / (‖H x y‖ : ℂ)) at finite
  have normLive : (‖H x y‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr live)
  have eq : H x y / (‖H x y‖ : ℂ) = P.phase x * star (P.phase y) := by
    have ph : H x y = P.phase x * (‖H x y‖ : ℂ) * star (P.phase y) := P.phased x y
    rw [div_eq_iff normLive, mul_right_comm (P.phase x)]
    exact ph
  rwa [eq] at finite

end SymPlGH.Paper
