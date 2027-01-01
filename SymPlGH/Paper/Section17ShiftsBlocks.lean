module

public import SymPlGH.Paper.Section17TrlBijection
public import SymPlGH.Evaluation.Ordinary.ProbeOddPlace

/-!
# Lemma 17.8(ii): the entries of the passage through a colour wire and through the odd wire

Lemma 17.8(ii) on the commutant `𝒜′ = probeComm` of the grades, with the inner product
`⟨X, Z⟩ = Σ conj(X a b) Z a b` of matrices. The passage of two colour wires through one colour wire
moves `vec X ⊗ e_a` to `Σ_a' e_a' ⊗ vec(P_a'a X)`, with `P_a'a X = passBlock strand a' a X`; the
passage through the odd wire, `(ι* ⊗ 1) c (1 ⊗ ι)` for the isometric chart `ι = probeRefChart` of the
odd wire on two colour wires, moves it to `Σ_a' e_a' ⊗ vec(V_a'a X)` with
`V_a'a X = chartPassBlock ι a' a X` (`chartPassBlock_eq_passage`).

* `entries_passBlock_strand'`, `entries_chartPassBlock_odd`: in the coordinates `vec`, `P_a'a` is the
  block `M_a'(a)` of the passage of the pair over a strand and `V_a'a` the odd block `N_a'a`
  (`probeStrands`).
* `shifts_blocks`: Lemma 17.8(ii) as printed. Both passages map `vec(𝒜′)` beside the wire onto the
  wire beside `vec(𝒜′)`; the `P_a'a` are orthogonal projections of `𝒜′` whose rows and columns sum to
  the identity; every `V_a'a` keeps `𝒜′` and is a partial isometry of `𝒜′` with initial and final
  projection `P_a'a`: `V_a'a* V_a'a = P_a'a`, and `V_a'a` has an adjoint `W` on `𝒜′` with
  `V_a'a W = P_a'a`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.OddMoment

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Structural
open SymPlGH.Assembly SymPlGH.FiniteType SymPlGH.ChannelProjection
open scoped Matrix Kronecker

section Coordinates

variable {n : ℕ} {D : TriangleData n} {C : CodeAtoms (Fin n)}

theorem entries_injective' {X Z : Matrix (Fin n) (Fin n) ℂ} (h : entries X = entries Z) : X = Z :=
  Matrix.ext fun i j => congrFun h (i, j)

/-- The inner product of matrices is the inner product of their coordinates. -/
theorem hs_eq_dotProduct (X Z : Matrix (Fin n) (Fin n) ℂ) :
    ∑ a, ∑ b, star (X a b) * Z a b = star (entries X) ⬝ᵥ entries Z := by
  rw [dotProduct, Fintype.sum_prod_type]
  rfl

theorem star_mulVec_dotProduct_pair (A : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) (v w : Fin n × Fin n → ℂ) :
    star (A *ᵥ v) ⬝ᵥ w = star v ⬝ᵥ (Aᴴ *ᵥ w) := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]

/-- **The passage through a colour wire in coordinates**: `vec(P_a'a X) = M_a'(a) vec X`. -/
theorem entries_passBlock_strand' (v v₀ : Fin n) (Z : Matrix (Fin n) (Fin n) ℂ) :
    entries (passBlock (D := D) (C := C) strand v v₀ Z) = probeBlock D (codePK C) v v₀ *ᵥ entries Z := by
  funext p
  rfl

/-- The passage through the pair in coordinates: the first strand first. -/
theorem entries_passBlock_pair (p₁ p₂ q₁ q₂ : Fin n) (Z : Matrix (Fin n) (Fin n) ℂ) :
    entries (passBlock (D := D) (C := C) pair ((p₁, p₂) : cI D (codePK C) pair) (q₁, q₂) Z) =
      (probeBlock D (codePK C) p₂ q₂ * probeBlock D (codePK C) p₁ q₁) *ᵥ entries Z := by
  rw [passBlock_tensor (D := D) (C := C) strand strand p₁ q₁ p₂ q₂ Z, entries_passBlock_strand',
    entries_passBlock_strand', Matrix.mulVec_mulVec]

/-- **The passage through a word in a chart, in coordinates**, for the pair: the odd blocks. -/
theorem entries_chartPassBlock_pair (S : StrandFamily (Fin n × Fin n) n)
    (hM : S.M = probeBlock D (codePK C)) (J : Matrix (Fin n × Fin n) (Fin n) ℂ) (y x : Fin n)
    (Z : Matrix (Fin n) (Fin n) ℂ) :
    entries (chartPassBlock (D := D) (C := C) (V := pair) J y x Z) = S.odd J y x *ᵥ entries Z := by
  have e : entries (chartPassBlock (D := D) (C := C) (V := pair) J y x Z) =
      ∑ w, ∑ w₀, (star (J w y) * J w₀ x) • entries (passBlock (D := D) (C := C) pair w w₀ Z) := by
    funext k
    simp only [chartPassBlock, entries, Matrix.sum_apply, Matrix.smul_apply, Finset.sum_apply,
      Pi.smul_apply]
    rfl
  rw [e, StrandFamily.odd, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun w₀ _ => ?_
  obtain ⟨w₁, w₂⟩ := w
  obtain ⟨w₃, w₄⟩ := w₀
  rw [Matrix.smul_mulVec]
  congr 1
  exact (entries_passBlock_pair w₁ w₂ w₃ w₄ Z).trans (by rw [StrandFamily.pwb, hM])

end Coordinates

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y)) (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1)
  (frt : OrdinaryFRT M) {r₀ : ℕ} (hr₀ : Odd r₀) (hrh₀ : r₀ < L.period) (hW₀ : ∃ a, liftMoment L a r₀ ≠ 0)

/-- The odd blocks of the passage through the odd wire, in coordinates. -/
theorem entries_chartPassBlock_odd (y x : Fin L.order) (Z : Matrix (Fin L.order) (Fin L.order) ℂ) :
    entries (chartPassBlock (D := triangleDataOfLift L hdiag) (C := liftAtoms L frt) (V := pair)
        (probeRefChart L hdiag r₀) y x Z) =
      (probeStrands L hdiag scale frt).odd (probeRefChart L hdiag r₀) y x *ᵥ entries Z :=
  entries_chartPassBlock_pair (probeStrands L hdiag scale frt) rfl _ y x Z

/-- A matrix whose coordinates are fixed by the projection `E` onto `vec(𝒜′)` lies in `𝒜′`. -/
theorem mem_probeComm_of_pinch {v : Fin L.order × Fin L.order → ℂ}
    (hv : pinchChannel (liftAtoms L frt) *ᵥ v = v) :
    (Matrix.of fun i j => v (i, j)) ∈ probeComm (liftAtoms L frt) := by
  have h := pinch_mulVec (C := liftAtoms L frt) (Matrix.of fun i j => v (i, j))
  have hv' : entries (Matrix.of fun i j => v (i, j)) = v := rfl
  rw [hv', hv] at h
  have e : (Matrix.of fun i j => v (i, j)) = ∑ a, (liftAtoms L frt).P a * (Matrix.of fun i j => v (i, j)) *
      (liftAtoms L frt).P a := entries_injective' (hv'.trans h)
  rw [e]
  exact pinch_mem_probeComm _

include scale hr₀ hrh₀ hW₀ in
/-- **Lemma 17.8(ii)**: the passages of two colour wires through one colour wire and through the odd
wire map `vec(𝒜′)` beside the wire onto the wire beside `vec(𝒜′)`; written there as
`vec X ⊗ e_a ↦ Σ_a' e_a' ⊗ vec(P_a'a X)` and `vec X ⊗ e_a ↦ Σ_a' e_a' ⊗ vec(V_a'a X)`, the `P_a'a`
are orthogonal projections of `𝒜′`, for the inner product of matrices, whose rows and columns sum to
the identity, and every `V_a'a` is a partial isometry of `𝒜′` with initial and final projection
`P_a'a`: `V_a'a* V_a'a = P_a'a = V_a'a V_a'a*`. -/
theorem shifts_blocks :
    -- the passages map `vec(𝒜′)` beside the wire onto the wire beside `vec(𝒜′)`
    (∀ ks ∈ [[WireKind.colour], [WireKind.odd]],
      cpairM (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) (groupWord ks) *
          (pinchChannel (liftAtoms L frt) ⊗ₖ
            (groupChart L hdiag frt (r₀ := r₀) ks * (groupChart L hdiag frt (r₀ := r₀) ks)ᴴ)) =
        ((groupChart L hdiag frt (r₀ := r₀) ks * (groupChart L hdiag frt (r₀ := r₀) ks)ᴴ) ⊗ₖ
            pinchChannel (liftAtoms L frt)) *
          cpairM (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) (groupWord ks) ∧
      (∀ w, ((groupChart L hdiag frt (r₀ := r₀) ks * (groupChart L hdiag frt (r₀ := r₀) ks)ᴴ) ⊗ₖ
            pinchChannel (liftAtoms L frt)) *ᵥ w = w →
        ∃ u, (pinchChannel (liftAtoms L frt) ⊗ₖ
            (groupChart L hdiag frt (r₀ := r₀) ks * (groupChart L hdiag frt (r₀ := r₀) ks)ᴴ)) *ᵥ u = u ∧
          cpairM (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) (groupWord ks) *ᵥ u = w)) ∧
    -- the entries through the colour wire keep `𝒜′` and are orthogonal projections
    (∀ a' a : Fin L.order, ∀ X ∈ probeComm (liftAtoms L frt),
      passBlock (D := triangleDataOfLift L hdiag) (C := liftAtoms L frt) strand a' a X ∈
        probeComm (liftAtoms L frt)) ∧
    (∀ a' a : Fin L.order, ∀ X ∈ probeComm (liftAtoms L frt),
      passBlock (D := triangleDataOfLift L hdiag) (C := liftAtoms L frt) strand a' a
          (passBlock (D := triangleDataOfLift L hdiag) (C := liftAtoms L frt) strand a' a X) =
        passBlock (D := triangleDataOfLift L hdiag) (C := liftAtoms L frt) strand a' a X) ∧
    (∀ a' a : Fin L.order, ∀ X ∈ probeComm (liftAtoms L frt), ∀ Z ∈ probeComm (liftAtoms L frt),
      ∑ i, ∑ j, star (passBlock (D := triangleDataOfLift L hdiag) (C := liftAtoms L frt) strand a' a X i j) *
          Z i j =
        ∑ i, ∑ j, star (X i j) *
          passBlock (D := triangleDataOfLift L hdiag) (C := liftAtoms L frt) strand a' a Z i j) ∧
    -- rows and columns sum to the identity
    (∀ a' : Fin L.order, ∀ X ∈ probeComm (liftAtoms L frt),
      ∑ a : Fin L.order, passBlock (D := triangleDataOfLift L hdiag) (C := liftAtoms L frt) strand a' a X = X) ∧
    (∀ a : Fin L.order, ∀ X ∈ probeComm (liftAtoms L frt),
      ∑ a' : Fin L.order, passBlock (D := triangleDataOfLift L hdiag) (C := liftAtoms L frt) strand a' a X = X) ∧
    -- the entries through the odd wire keep `𝒜′`
    (∀ a' a : Fin L.order, ∀ X ∈ probeComm (liftAtoms L frt),
      chartPassBlock (D := triangleDataOfLift L hdiag) (C := liftAtoms L frt) (V := pair)
        (probeRefChart L hdiag r₀) a' a X ∈ probeComm (liftAtoms L frt)) ∧
    -- `V_a'a* V_a'a = P_a'a`
    (∀ a' a : Fin L.order, ∀ X ∈ probeComm (liftAtoms L frt), ∀ Z ∈ probeComm (liftAtoms L frt),
      ∑ i, ∑ j, star (chartPassBlock (D := triangleDataOfLift L hdiag) (C := liftAtoms L frt) (V := pair)
          (probeRefChart L hdiag r₀) a' a X i j) *
        chartPassBlock (D := triangleDataOfLift L hdiag) (C := liftAtoms L frt) (V := pair)
          (probeRefChart L hdiag r₀) a' a Z i j =
      ∑ i, ∑ j, star (passBlock (D := triangleDataOfLift L hdiag) (C := liftAtoms L frt) strand a' a X i j) *
          Z i j) ∧
    -- `V_a'a` has an adjoint `W` on `𝒜′`, and `V_a'a W = P_a'a`
    (∀ a' a : Fin L.order, ∃ W : Matrix (Fin L.order) (Fin L.order) ℂ → Matrix (Fin L.order) (Fin L.order) ℂ,
      (∀ X ∈ probeComm (liftAtoms L frt), W X ∈ probeComm (liftAtoms L frt)) ∧
      (∀ X ∈ probeComm (liftAtoms L frt), ∀ Z ∈ probeComm (liftAtoms L frt),
        ∑ i, ∑ j, star (chartPassBlock (D := triangleDataOfLift L hdiag) (C := liftAtoms L frt) (V := pair)
            (probeRefChart L hdiag r₀) a' a X i j) * Z i j =
          ∑ i, ∑ j, star (X i j) * W Z i j) ∧
      ∀ X ∈ probeComm (liftAtoms L frt),
        chartPassBlock (D := triangleDataOfLift L hdiag) (C := liftAtoms L frt) (V := pair)
            (probeRefChart L hdiag r₀) a' a (W X) =
          passBlock (D := triangleDataOfLift L hdiag) (C := liftAtoms L frt) strand a' a X) := by
  let S := probeStrands L hdiag scale frt
  have hJ := probeRefChart_oddChart L hdiag hW₀
  have hinv := probeRefChart_rangeInvariant L hdiag scale frt hr₀ hrh₀ hW₀
  have rays := oddRangeRays_lift L hdiag scale frt hr₀ hrh₀ hW₀
  have hP : ∀ X ∈ probeComm (liftAtoms L frt), S.P *ᵥ entries X = entries X :=
    fun X hX => pinch_mulVec_of_mem hX
  have eP : ∀ (a' a : Fin L.order) (X : Matrix (Fin L.order) (Fin L.order) ℂ),
      entries (passBlock (D := triangleDataOfLift L hdiag) (C := liftAtoms L frt) strand a' a X) =
        S.M a' a *ᵥ entries X := fun a' a X => entries_passBlock_strand' a' a X
  have eV : ∀ (a' a : Fin L.order) (X : Matrix (Fin L.order) (Fin L.order) ℂ),
      entries (chartPassBlock (D := triangleDataOfLift L hdiag) (C := liftAtoms L frt) (V := pair) (probeRefChart L hdiag r₀) a' a X) =
        S.odd (probeRefChart L hdiag r₀) a' a *ᵥ entries X := fun a' a X => entries_chartPassBlock_odd L hdiag scale frt a' a X
  refine ⟨?_, fun a' a X hX => passBlock_mem_commutant L hdiag scale frt strand a' a hX, ?_, ?_, ?_, ?_,
    fun a' a X hX => chartPassBlock_mem L hdiag scale frt (V := pair) (probeRefChart L hdiag r₀) a' a hX, ?_, ?_⟩
  · intro ks hks
    have h := groupPassage_maps_onto_and_commutes_translations (N := 0) L hdiag scale frt hr₀ hrh₀ hW₀ ks
    exact ⟨h.1, h.2.1⟩
  · intro a' a X _
    refine entries_injective' ?_
    rw [eP, eP, Matrix.mulVec_mulVec, S.M_idem]
  · intro a' a X _ Z _
    rw [hs_eq_dotProduct, hs_eq_dotProduct, eP, eP, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
      S.M_herm]
  · intro a' X _
    refine entries_injective' ?_
    have e : entries (∑ a : Fin L.order, passBlock (D := triangleDataOfLift L hdiag) (C := liftAtoms L frt) strand a' a X) =
        ∑ a : Fin L.order, entries (passBlock (D := triangleDataOfLift L hdiag) (C := liftAtoms L frt) strand a' a X) := by
      funext k
      simp only [entries, Matrix.sum_apply, Finset.sum_apply]
    rw [e]
    simp_rw [eP]
    rw [← Matrix.sum_mulVec, S.row_sum, Matrix.one_mulVec]
  · intro a X _
    refine entries_injective' ?_
    have e : entries (∑ a' : Fin L.order, passBlock (D := triangleDataOfLift L hdiag) (C := liftAtoms L frt) strand a' a X) =
        ∑ a' : Fin L.order, entries (passBlock (D := triangleDataOfLift L hdiag) (C := liftAtoms L frt) strand a' a X) := by
      funext k
      simp only [entries, Matrix.sum_apply, Finset.sum_apply]
    rw [e]
    simp_rw [eP]
    rw [← Matrix.sum_mulVec, S.col_sum, Matrix.one_mulVec]
  · intro a' a X _ Z hZ
    rw [hs_eq_dotProduct, hs_eq_dotProduct, eV, eV, eP, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
      Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, S.M_herm, Matrix.mulVec_mulVec, ← hP Z hZ,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, S.odd_gram hJ hinv]
  · intro a' a
    refine ⟨fun X => Matrix.of fun i j => ((S.P * (S.odd (probeRefChart L hdiag r₀) a' a)ᴴ) *ᵥ entries X) (i, j), fun X _ => ?_,
      fun X hX Z _ => ?_, fun X hX => ?_⟩
    · refine mem_probeComm_of_pinch L frt ?_
      change S.P *ᵥ ((S.P * (S.odd (probeRefChart L hdiag r₀) a' a)ᴴ) *ᵥ entries X) = _
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, S.P_idem]
    · rw [hs_eq_dotProduct, hs_eq_dotProduct, eV]
      change star (S.odd (probeRefChart L hdiag r₀) a' a *ᵥ entries X) ⬝ᵥ entries Z =
        star (entries X) ⬝ᵥ ((S.P * (S.odd (probeRefChart L hdiag r₀) a' a)ᴴ) *ᵥ entries Z)
      rw [star_mulVec_dotProduct_pair, ← Matrix.mulVec_mulVec]
      conv_lhs => rw [← hP X hX]
      rw [star_mulVec_dotProduct_pair, S.P_herm]
    · refine entries_injective' ?_
      rw [eV, eP]
      change S.odd (probeRefChart L hdiag r₀) a' a *ᵥ ((S.P * (S.odd (probeRefChart L hdiag r₀) a' a)ᴴ) *ᵥ entries X) = _
      rw [Matrix.mulVec_mulVec, ← S.oddH_P, ← Matrix.mul_assoc,
        probe_odd_range L hdiag scale frt hr₀ hrh₀ hW₀ rays a' a, ← Matrix.mulVec_mulVec, hP X hX]

end SymPlGH.Paper.OddMoment
