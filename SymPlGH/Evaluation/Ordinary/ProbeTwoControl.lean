module

public import SymPlGH.Evaluation.Ordinary.ProbeBlocks
public import SymPlGH.Evaluation.Ordinary.ProbeCommute
public import SymPlGH.Evaluation.Ordinary.ProbeTransportUnitary

@[expose] public section

attribute [local simp] Function.swap

/-!
# The two-control test for the transport of a field on one strand

See Section 17. On an ordinary sheet, the blocks of the
passage of the pair over a strand, the aggregate probe and the transport of a placed unit state of
one strand form the data of the two-control test (`letterTwoControl`): the blocks are self-adjoint
idempotents commuting with the probe (by its naturality, `lift_pairCross_pinch`) whose rows resolve
the identity, and the transport is a unitary of the probe (`transport_pinch_laws`). The row identity
(5.5) is the passage of the probe past the state (`letter_rowId`). So, given that the closed
operator `B` of the test has finite type (`B² = q B`), the transport commutes with every block on
the probe (`letter_transport_commutes`), which is the commutation of the transport with the passage.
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

/-- A projection natural for the crossing commutes with every block. -/
theorem probeBlock_comm_of_natural {Q : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ}
    (hQ : pairCross D PK * (Q ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) =
      ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ Q) * pairCross D PK) (y x : Fin n) :
    probeBlock D PK y x * Q = Q * probeBlock D PK y x := by
  ext a b
  have h := congrFun (congrFun hQ (y, a)) (b, x)
  have hL : (pairCross D PK * (Q ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))) (y, a) (b, x) =
      ∑ c, pairCross D PK (y, a) (c, x) * Q c b := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_eq_single x]
    · simp [Matrix.kroneckerMap_apply]
    · intro x₀ _ hx₀
      simp [Matrix.kroneckerMap_apply, Matrix.one_apply, hx₀]
    · simp
  have hR : (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ Q) * pairCross D PK) (y, a) (b, x) =
      ∑ c, Q a c * pairCross D PK (y, c) (b, x) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single y]
    · simp [Matrix.kroneckerMap_apply]
    · intro y₀ _ hy₀
      simp [Matrix.kroneckerMap_apply, Matrix.one_apply, Ne.symm hy₀]
    · simp
  rw [hL, hR] at h
  simp only [Matrix.mul_apply, probeBlock]
  exact h

/-- **The row identity on pair coordinates.** -/
theorem letter_rowId {C : CodeAtoms (Fin n)} {w : Fin n → ℂ}
    {Tf : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hm : ProbeMoves (D := D) (PK := PK) C (.letter ()) w Tf)
    {Tm : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ}
    (hTm : ∀ X, Tm *ᵥ entries X = entries (Tf X)) (y : Fin n) :
    (∑ x : Fin n, w x • probeBlock D PK y x) * pinchChannel C = w y • (Tm * pinchChannel C) := by
  apply pair_ext
  intro V
  rw [← Matrix.mulVec_mulVec, pinch_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
    pinch_mulVec, hTm]
  funext x'
  have h := hm _ (pinch_mem_probeComm V) y x'
  simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Pi.smul_apply, entries]
  rw [← h]
  simp only [Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [cpair_letter]
  ring

end Abstract

section Lift

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y))

/-- The probe blocks of the lift are idempotent. -/
theorem lift_probeBlock_idem (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1)
    (frt : OrdinaryFRT M) (y x : Fin L.order) :
    probeBlock (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) y x *
      probeBlock (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) y x =
      probeBlock (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) y x := by
  rw [probeBlock_col (fun hg => lift_natR L hdiag scale frt hg) y y x, ite_eq_left rfl]

/-- The probe blocks of the lift in a fixed row are orthogonal. -/
theorem lift_probeBlock_orth (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1)
    (frt : OrdinaryFRT M) (y x z : Fin L.order) (hxz : x ≠ z) :
    probeBlock (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) y z *
      probeBlock (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) y x = 0 :=
  proj_orth_of_sum (probeBlock (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) y)
    (lift_probeBlock_idem L hdiag scale frt y)
    (probeBlock_conjTranspose (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) y)
    (probeBlock_row_sum y) hxz

/-- **The data of the two-control test for a placed unit state of one strand.** -/
def letterTwoControl (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1) (frt : OrdinaryFRT M)
    {t : Fin L.order → ℂ} (ht : ∑ x, star (t x) * t x = 1)
    (hT : Nonempty (PlacedRectangular (classLibrary L) (RingHom.id ℂ)
      (rectOf L.order (X := .empty) (Y := .letter ())
        (Matrix.of fun x _ => t x : Matrix (Fin L.order) Unit ℂ)))) :
    TwoControl (ι := Fin L.order × Fin L.order) (X := Fin L.order) where
  P := pinchChannel (liftAtoms L frt)
  M := probeBlock (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt))
  T := transportMatrix (wordCable (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt))
    (.letter ())) t
  P_idem := (pinch_orth (liftAtoms L frt)).idempotent
  P_herm := (pinch_orth (liftAtoms L frt)).hermitian
  M_idem := lift_probeBlock_idem L hdiag scale frt
  M_herm := probeBlock_conjTranspose (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt))
  M_P := probeBlock_comm_of_natural (lift_pairCross_pinch L hdiag scale frt)
  row_orth := lift_probeBlock_orth L hdiag scale frt
  row_sum := probeBlock_row_sum
  T_P := (transport_pinch_laws (letterState_probeLaws L hdiag scale frt ht hT)
    (liftAtoms_transpose L frt)).1
  Tstar_P := (transport_pinch_laws (letterState_probeLaws L hdiag scale frt ht hT)
    (liftAtoms_transpose L frt)).2.1
  iso := (transport_pinch_laws (letterState_probeLaws L hdiag scale frt ht hT)
    (liftAtoms_transpose L frt)).2.2.1
  coiso := (transport_pinch_laws (letterState_probeLaws L hdiag scale frt ht hT)
    (liftAtoms_transpose L frt)).2.2.2

/-- **The commutation of the transport with the passage for a field on one strand, given the finite type of the closed
two-control operator**: the transport commutes with every block of the passage of the probe over a strand. -/
theorem letter_transport_commutes (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1)
    (frt : OrdinaryFRT M) {t : Fin L.order → ℂ} (ht : ∑ x, star (t x) * t x = 1)
    (hT : Nonempty (PlacedRectangular (classLibrary L) (RingHom.id ℂ)
      (rectOf L.order (X := .empty) (Y := .letter ())
        (Matrix.of fun x _ => t x : Matrix (Fin L.order) Unit ℂ))))
    (hB : (letterTwoControl L hdiag scale frt ht hT).B * (letterTwoControl L hdiag scale frt ht hT).B =
      (Fintype.card (Fin L.order) : ℂ) • (letterTwoControl L hdiag scale frt ht hT).B)
    (y x : Fin L.order) :
    (letterTwoControl L hdiag scale frt ht hT).T *
        ((letterTwoControl L hdiag scale frt ht hT).M y x * (letterTwoControl L hdiag scale frt ht hT).P) =
      (letterTwoControl L hdiag scale frt ht hT).M y x *
        ((letterTwoControl L hdiag scale frt ht hT).T * (letterTwoControl L hdiag scale frt ht hT).P) := by
  obtain ⟨y₀, hy₀⟩ : ∃ y₀, t y₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : ∑ x, star (t x) * t x = 0 := Finset.sum_eq_zero fun x _ => by rw [hall x, mul_zero]
    rw [h0] at ht
    exact zero_ne_one ht
  have hm := probeMoves_of_laws (D := triangleDataOfLift L hdiag) (PK := codePK (liftAtoms L frt))
    (liftAtoms_transpose L frt) (.letter ()) ht (letterState_probeLaws L hdiag scale frt ht hT)
  have hrow : ∀ y, (∑ x, t x • (letterTwoControl L hdiag scale frt ht hT).M y x) *
      (letterTwoControl L hdiag scale frt ht hT).P =
      t y • ((letterTwoControl L hdiag scale frt ht hT).T *
        (letterTwoControl L hdiag scale frt ht hT).P) :=
    fun y => letter_rowId hm (transportMatrix_mulVec _ t) y
  exact TwoControl.transport_commutes_blocks (letterTwoControl L hdiag scale frt ht hT) t y₀ hy₀
    hrow hB y x

end Lift

end SymPlGH.Evaluation.Ordinary
