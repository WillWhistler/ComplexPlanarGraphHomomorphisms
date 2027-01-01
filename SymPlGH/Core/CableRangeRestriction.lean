module

public import SymPlGH.Evaluation.Frames.Transport
public import SymPlGH.Core.MixedProbeCableUnitary
public import SymPlGH.Core.Checkerboard.CheckerboardReturnCovariance
public import SymPlGH.Core.Matrix.MatrixHostCentralizer
public import SymPlGH.Core.SuccessivePassageUnitarity

/-!
# Restriction of a cable to an actual range with two transparent anchors

Sections 14 and 13: a unitary
passage `h : U ⊗ A → A ⊗ U` with a transparent state `η` of `A` (`h(u ⊗ η) = η ⊗ u`) and a transparent
state `ξ` of `U` (`h(ξ ⊗ a) = a ⊗ ξ`), and an orthogonal projection `P` on `A` fixing `η`: at finite
type (finitely many rays of the powers of the transported projection), `h (I ⊗ P) = (P ⊗ I) h`. For
`P = θ θ*` with `θ` an isometry this restricts `h` to the range of `θ`.

For the mixed cable `c` of a passage `f` of a code through a carrier natural for the COPY of the code,
both anchors are present: the identity of `End(X)` and the unit of the code.

* `passage_commutes_of_twoAnchors`, `restriction_of_twoAnchors`;
* `mixedCable_identityAnchor`, `mixedCable_unitAnchor`.
-/

@[expose] public section

noncomputable section
set_option linter.unusedSectionVars false

namespace SymPlGH.CopyPartition

open SymPlGH.Evaluation.Frames
open ChannelProjection (entries)
open scoped Matrix Kronecker

variable {U A Y : Type} [Fintype U] [DecidableEq U] [Fintype A] [DecidableEq A] [Fintype Y] [DecidableEq Y]

/-- **The restriction to the range of an isometry** (Section 13): with `P = θ θ*`, the passage maps
`U ⊗ ran θ` into `ran θ ⊗ U`, so `h (I ⊗ θ) = (θ ⊗ I) r` with `r := (θ* ⊗ I) h (I ⊗ θ)`. -/
theorem restriction_of_commuting (h : Matrix (A × U) (U × A) ℂ) (θ : Matrix A Y ℂ) (θiso : θᴴ * θ = 1)
    (commute : h * ((1 : Matrix U U ℂ) ⊗ₖ (θ * θᴴ)) = ((θ * θᴴ) ⊗ₖ (1 : Matrix U U ℂ)) * h) :
    h * ((1 : Matrix U U ℂ) ⊗ₖ θ) =
      (θ ⊗ₖ (1 : Matrix U U ℂ)) * ((θᴴ ⊗ₖ (1 : Matrix U U ℂ)) * h * ((1 : Matrix U U ℂ) ⊗ₖ θ)) := by
  have split : ((1 : Matrix U U ℂ) ⊗ₖ θ) = ((1 : Matrix U U ℂ) ⊗ₖ (θ * θᴴ)) * ((1 : Matrix U U ℂ) ⊗ₖ θ) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_assoc, θiso, Matrix.mul_one]
  calc h * ((1 : Matrix U U ℂ) ⊗ₖ θ) = h * ((1 : Matrix U U ℂ) ⊗ₖ (θ * θᴴ)) * ((1 : Matrix U U ℂ) ⊗ₖ θ) := by
        rw [Matrix.mul_assoc, ← split]
    _ = ((θ * θᴴ) ⊗ₖ (1 : Matrix U U ℂ)) * h * ((1 : Matrix U U ℂ) ⊗ₖ θ) := by rw [commute]
    _ = _ := by
        rw [show (θ * θᴴ) ⊗ₖ (1 : Matrix U U ℂ) = (θ ⊗ₖ (1 : Matrix U U ℂ)) * (θᴴ ⊗ₖ (1 : Matrix U U ℂ)) by
          rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]]
        simp only [Matrix.mul_assoc]

variable {X : Type} [Fintype X] [DecidableEq X]

omit [DecidableEq Y] in
private theorem kronecker_swap_reindex (P : Matrix A A ℂ) :
    (P ⊗ₖ (1 : Matrix U U ℂ)).submatrix (Equiv.prodComm U A) (Equiv.prodComm U A) =
      (1 : Matrix U U ℂ) ⊗ₖ P := by
  ext ⟨u, a⟩ ⟨u', a'⟩
  simp [mul_comm]

/-- **Two transparent anchors, read through the inverse passage**: as `passage_commutes_of_twoAnchors`,
with the finite type of the transported projection read as the normalized trace over the passing
carrier of `h* (P ⊗ I) h`, the carrier then standing first. -/
theorem passage_commutes_of_twoAnchors_inverse [Nonempty U] (h : Matrix (A × U) (U × A) ℂ)
    (iso : hᴴ * h = 1) (coiso : h * hᴴ = 1) (η : A → ℂ) (ηLive : η ≠ 0) (ξ : U → ℂ) (ξLive : ξ ≠ 0)
    (firstAnchor : ∀ x : U → ℂ, h *ᵥ tensorVec x η = tensorVec η x)
    (secondAnchor : ∀ a : A → ℂ, h *ᵥ tensorVec ξ a = tensorVec a ξ)
    (P : Matrix A A ℂ) (projection : IsOrthProjection P) (fixed : P *ᵥ η = η)
    (finite : FinitePowerRays ((Fintype.card U : ℂ)⁻¹ •
      traceFirstFactor (hᴴ * (P ⊗ₖ (1 : Matrix U U ℂ)) * h))) :
    h * ((1 : Matrix U U ℂ) ⊗ₖ P) = (P ⊗ₖ (1 : Matrix U U ℂ)) * h := by
  let e₁ := Equiv.prodComm A U
  let e₂ := Equiv.prodComm U A
  let g : Matrix (A × U) (U × A) ℂ := hᴴ.submatrix e₁ e₂
  obtain ⟨gIso, gCoiso⟩ := reindexPassage_unitary e₁ e₂ hᴴ
    (by rw [Matrix.conjTranspose_conjTranspose]; exact coiso)
    (by rw [Matrix.conjTranspose_conjTranspose]; exact iso)
  have inv1 : ∀ x : U → ℂ, hᴴ *ᵥ tensorVec η x = tensorVec x η := fun x => by
    rw [← firstAnchor x, Matrix.mulVec_mulVec, iso, Matrix.one_mulVec]
  have inv2 : ∀ a : A → ℂ, hᴴ *ᵥ tensorVec a ξ = tensorVec ξ a := fun a => by
    rw [← secondAnchor a, Matrix.mulVec_mulVec, iso, Matrix.one_mulVec]
  have gApply : ∀ (v : U × A → ℂ) (p : A × U),
      (g *ᵥ v) p = (hᴴ *ᵥ (fun q : A × U => v (q.2, q.1))) (p.2, p.1) := by
    intro v p
    simp only [Matrix.mulVec, dotProduct, g, Matrix.submatrix_apply]
    exact Fintype.sum_equiv e₂ _ _ (fun _ => rfl)
  have gAnchor : ∀ (x : U → ℂ) (a : A → ℂ) (w : U → ℂ) (c : A → ℂ),
      hᴴ *ᵥ tensorVec c w = tensorVec w c → g *ᵥ tensorVec w c = tensorVec c w := by
    intro x a w c hw
    funext ⟨b, y⟩
    rw [gApply]
    have swap : (fun q : A × U => tensorVec w c (q.2, q.1)) = tensorVec c w := by
      funext ⟨b', y'⟩
      simp [tensorVec, mul_comm]
    rw [swap, hw]
    simp [tensorVec, mul_comm]
  obtain ⟨u₀⟩ := ‹Nonempty U›
  have T : RangeTransport g η η P :=
    ⟨gIso, gCoiso, fun x => gAnchor x η x η (inv1 x), projection, fixed⟩
  have range : transportedRange g P = (hᴴ * (P ⊗ₖ (1 : Matrix U U ℂ)) * h).submatrix e₁ e₁ := by
    unfold transportedRange
    have gAdj : gᴴ = h.submatrix e₂ e₁ := by
      simp only [g, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_conjTranspose]
    rw [gAdj, ← kronecker_swap_reindex P]
    show hᴴ.submatrix e₁ e₂ * (P ⊗ₖ (1 : Matrix U U ℂ)).submatrix e₂ e₂ * h.submatrix e₂ e₁ = _
    rw [Matrix.submatrix_mul_equiv hᴴ (P ⊗ₖ (1 : Matrix U U ℂ)) e₁ e₂ e₂,
      Matrix.submatrix_mul_equiv _ h e₁ e₂ e₁]
  have readP : transportedProjection g P =
      (Fintype.card U : ℂ)⁻¹ • traceFirstFactor (hᴴ * (P ⊗ₖ (1 : Matrix U U ℂ)) * h) := by
    unfold transportedProjection
    rw [range]
    congr 1
  rw [← readP] at finite
  have same := T.projection_eq_of_anchor ηLive finite ξLive (fun a => gAnchor ξ a ξ a (inv2 a))
  have whole := T.range_eq_kronecker ηLive finite
  rw [same, range] at whole
  have inner : hᴴ * (P ⊗ₖ (1 : Matrix U U ℂ)) * h = (1 : Matrix U U ℂ) ⊗ₖ P := by
    have := congrArg (fun M => M.submatrix e₁.symm e₁.symm) whole
    simp only [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id] at this
    rw [this, ← kronecker_swap_reindex P]
    rfl
  calc h * ((1 : Matrix U U ℂ) ⊗ₖ P) = h * (hᴴ * (P ⊗ₖ (1 : Matrix U U ℂ)) * h) := by rw [inner]
    _ = (P ⊗ₖ (1 : Matrix U U ℂ)) * h := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, coiso, Matrix.one_mul]

/-- The identity of the matrix host is a transparent state of the mixed cable of a COPY-natural
passage. -/
theorem mixedCable_identityAnchor {f : Matrix (X × U) (U × X) ℂ} (blocks : CheckerboardBlockProjections f)
    (x : U → ℂ) : mixedProbePassage f f *ᵥ tensorVec x (entries (1 : Matrix X X ℂ)) =
      tensorVec (entries (1 : Matrix X X ℂ)) x := by
  funext ⟨⟨u, v⟩, j⟩
  have core (i : U) : ∑ a : X, ∑ b : X, mixedProbePassage f f ((u, v), j) (i, (a, b)) *
      (if a = b then (1 : ℂ) else 0) = if i = j then (if u = v then 1 else 0) else 0 := by
    have step : ∑ a : X, ∑ b : X, mixedProbePassage f f ((u, v), j) (i, (a, b)) *
        (if a = b then (1 : ℂ) else 0) = (∑ k, passageBlock f k i * passageBlock f k j) u v := by
      have inner : ∀ a : X, ∑ b : X, mixedProbePassage f f ((u, v), j) (i, (a, b)) *
          (if a = b then (1 : ℂ) else 0) = mixedProbePassage f f ((u, v), j) (i, (a, a)) := fun a => by
        rw [Finset.sum_eq_single a (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
        simp
      rw [Finset.sum_congr rfl fun a _ => inner a]
      simp only [mixedProbePassage_apply, Matrix.sum_apply, Matrix.mul_apply]
      rw [Finset.sum_comm]
    rw [step]
    simp only [blocks.rowProduct]
    by_cases e : i = j
    · subst e
      simp only [ite_true]
      rw [blocks.columnSum, Matrix.one_apply]
    · simp [e]
  calc (mixedProbePassage f f *ᵥ tensorVec x (entries (1 : Matrix X X ℂ))) ((u, v), j)
      = ∑ i, x i * ∑ a : X, ∑ b : X, mixedProbePassage f f ((u, v), j) (i, (a, b)) *
          (if a = b then (1 : ℂ) else 0) := by
        simp only [Matrix.mulVec, dotProduct, tensorVec, Fintype.sum_prod_type, entries, Matrix.one_apply,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ =>
          Finset.sum_congr rfl fun b _ => by ring
    _ = ∑ i, x i * (if i = j then (if u = v then (1 : ℂ) else 0) else 0) :=
        Finset.sum_congr rfl fun i _ => by rw [core i]
    _ = _ := by
        rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp)]
        simp [tensorVec, entries, Matrix.one_apply, mul_comm]

/-- The unit of the code is a transparent state of the mixed cable of a COPY-natural passage. -/
theorem mixedCable_unitAnchor {f : Matrix (X × U) (U × X) ℂ} (blocks : CheckerboardBlockProjections f)
    (z : X × X → ℂ) : mixedProbePassage f f *ᵥ tensorVec (fun _ : U => (1 : ℂ)) z =
      tensorVec z (fun _ : U => (1 : ℂ)) := by
  funext ⟨⟨u, v⟩, j⟩
  have sumI : ∀ a b : X, ∑ i : U, mixedProbePassage f f ((u, v), j) (i, (a, b)) =
      if u = a ∧ b = v then 1 else 0 := by
    intro a b
    simp only [mixedProbePassage_apply]
    rw [Finset.sum_comm]
    have col : ∀ k, ∑ i, passageBlock f k i u a * passageBlock f k j b v = (if u = a then 1 else 0) *
        passageBlock f k j b v := by
      intro k
      rw [← Finset.sum_mul]
      congr 1
      rw [← Matrix.sum_apply, blocks.rowSum, Matrix.one_apply]
    simp only [col, ← Finset.mul_sum]
    rw [← Matrix.sum_apply, blocks.columnSum, Matrix.one_apply]
    by_cases e₁ : u = a <;> by_cases e₂ : b = v <;> simp [e₁, e₂]
  simp only [Matrix.mulVec, dotProduct, tensorVec, Fintype.sum_prod_type, mul_one, one_mul]
  rw [Finset.sum_comm]
  calc ∑ a : X, ∑ i : U, ∑ b : X, mixedProbePassage f f ((u, v), j) (i, (a, b)) * z (a, b)
      = ∑ a : X, ∑ b : X, (∑ i : U, mixedProbePassage f f ((u, v), j) (i, (a, b))) * z (a, b) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ => (Finset.sum_mul _ _ _).symm
    _ = z (u, v) := by
        simp only [sumI, ite_and, ite_mul, one_mul, zero_mul]
        rw [Finset.sum_eq_single u (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
        rw [Finset.sum_eq_single v (fun b _ hb => by simp [hb]) (by simp)]
        simp

end SymPlGH.CopyPartition
