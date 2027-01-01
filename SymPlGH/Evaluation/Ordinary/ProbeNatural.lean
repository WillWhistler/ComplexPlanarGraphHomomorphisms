module

public import SymPlGH.Evaluation.Ordinary.ProbeChargeGroup
public import SymPlGH.Evaluation.Structural.CodeNatural

/-!
# The aggregate probe is natural for the passage of the pair over a strand

Lemma 17.8 (by COPY naturality and unitarity the `M_y(x)` are projections whose rows and columns
resolve `I_E`) with Lemma 17.6. The pinching `P_zero` is an
orthogonal projection of the pair fixing the cup (`pinch_orth`, `pinch_cupVec`), and it is placed;
by the transport of ranges (Lemma 13.1 and Corollary 13.2) the crossing of the pair over a strand
commutes with it (`pairCross_pinch`). So the blocks of the passage of the pair over a strand
preserve the aggregate probe.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Evaluation.Parity SymPlGH.Assembly
open SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Frames SymPlGH.Decision.Spaces Word
open OrderedCoordinateMatrix Matrix ChannelProjection
open scoped BigOperators Matrix Kronecker

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {n : ℕ} (C : CodeAtoms (Fin n))

/-- Entrywise formula for the pinching channel as a sum over the code atoms. -/
theorem pinch_entry' (p m : Fin n × Fin n) :
    pinchChannel C p m = ∑ a, C.P a p.1 m.1 * C.P a m.2 p.2 := by
  obtain ⟨i, j⟩ := p
  exact pinch_entry i j m

/-- **The pinching is an orthogonal projection.** -/
theorem pinch_orth : IsOrthProjection (pinchChannel C) := by
  constructor
  · apply Matrix.toLin'.injective
    refine LinearMap.ext fun v => ?_
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec]
    have hv : v = entries (Matrix.of fun i j => v (i, j)) := rfl
    rw [hv, pinch_mulVec, pinch_mulVec_of_mem (pinch_mem_probeComm _)]
  · ext p q
    simp only [Matrix.conjTranspose_apply, pinch_entry', star_sum, star_mul', atom_conj]

/-- The pinching fixes the cup. -/
theorem pinch_cupVec : pinchChannel C *ᵥ (cupVec : Fin n × Fin n → ℂ) = cupVec := by
  have e : (cupVec : Fin n × Fin n → ℂ) = entries (1 : Matrix (Fin n) (Fin n) ℂ) := by
    funext p
    simp [cupVec, entries, Matrix.one_apply]
  rw [e, pinch_mulVec_of_mem one_mem_probeComm]

/-- **The crossing of the pair over a strand commutes with the aggregate probe** (Lemma 17.6 for
`P_zero`), when the closed compression has finite type. -/
theorem pairCross_pinch [NeZero n] (D : TriangleData n)
    (PK : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)
    (rays : FinitePowerRays (closeOuter (pairCross D PK *
      (pinchChannel C ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * (pairCross D PK)ᴴ))) :
    pairCross D PK * (pinchChannel C ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) =
      ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ pinchChannel C) * pairCross D PK :=
  transport_of_ranges (pairCross D PK)
    (crossing_isometry (codeAlphabet D PK) (codeCross D PK)
      (fun ℓ ℓ' => structuralCross_unitary D ℓ ℓ') pair strand)
    cupVec_ne_zero (crossing_cup D PK) Structural.eta_ne_zero (crossing_unit D PK) (pinch_orth C)
    (pinch_cupVec C) rays

section Lift

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y))

/-- **On an ordinary sheet the crossing of the pair over a strand commutes with the aggregate
probe.** -/
theorem lift_pairCross_pinch (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1)
    (frt : OrdinaryFRT M) :
    pairCross (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) *
        (pinchChannel (liftAtoms L frt) ⊗ₖ (1 : Matrix (Fin L.order) (Fin L.order) ℂ)) =
      ((1 : Matrix (Fin L.order) (Fin L.order) ℂ) ⊗ₖ pinchChannel (liftAtoms L frt)) *
        pairCross (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) := by
  have : NeZero L.order := ⟨L.order_pos.ne'⟩
  obtain ⟨FK⟩ := code_pk_place L (liftCodeModel L frt)
  have Pp : PlacedRectangular (classLibrary L) (RingHom.id ℂ)
      (rectOf L.order (X := pair) (Y := pair) (pinchChannel (liftAtoms L frt))) :=
    (pinchPlace (liftAtoms L frt) FK).congr (by ext y x; rfl)
  have rays := finitePowerRays_closeOuter (triangleDataOfLift L hdiag)
    (pinchChannel (liftAtoms L frt)) L.order_pos (fun _ _ hf => classLibrary_star L scale hf)
    (unit_mem L) (wire_mem L) (copy_mem L) (four_mem L) ⟨Pp⟩
    (pullLibrary_finite (M.map ι) L.row_card L.rowSize_pos ((ordinaryFRT_map_iff M ι).mpr frt) 4)
  exact pairCross_pinch (liftAtoms L frt) (triangleDataOfLift L hdiag) _ rays

end Lift

section Inner

variable {C} {D : TriangleData n} {PK : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ}

end Inner

end SymPlGH.Evaluation.Ordinary
