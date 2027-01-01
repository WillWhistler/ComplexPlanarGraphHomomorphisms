module

public import SymPlGH.Evaluation.Ordinary.ProbeOrder
public import SymPlGH.Evaluation.Ordinary.ClassCodeRays

/-!
# Finite order of the transports of the placed states of an ordinary sheet

See Section 17. The transport matrix of a placed state is
the channel of its passage read with both pairs of ports exchanged, which is the mirror image of its
placement (`reversePlace2`); followed by the placed aggregate probe it is an actual operator of the
pair, so at finite raw type its powers lie on finitely many rays. Hence the transport of every
placed unit state of one strand or of the even pair has finite order on the aggregate probe
(`letterProbeLetter_finite_order`, `pairProbeLetter_finite_order`).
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

section Abstract

variable {n : ℕ} {Lib : OrderedTensorLibrary (Fin n) ℂ}

local notation "PR" => PlacedRectangular Lib (RingHom.id ℂ)

/-- **The transport followed by the aggregate probe is placed** wherever the channel of the passage
and the code projection are. -/
def transportPinchPlace (C : CodeAtoms (Fin n)) {Y : Type} [Fintype Y] [DecidableEq Y]
    (c : Y × Fin n → Fin n × Y → ℂ) (t : Y → ℂ)
    (P : PR ((cableChannel c t).submatrix (finTwoArrowEquiv (Fin n)) (finTwoArrowEquiv (Fin n))))
    (FK : PR (rectOf n (X := pair) (Y := pair) (codePK C))) :
    PR ((transportMatrix c t * pinchChannel C).submatrix (finTwoArrowEquiv (Fin n))
      (finTwoArrowEquiv (Fin n))) :=
  let e := finTwoArrowEquiv (Fin n)
  let PT : PR ((transportMatrix c t).submatrix e e) := (reversePlace2 P).congr (by ext y x; rfl)
  ((pinchPlace C FK).series PT).congr (Matrix.submatrix_mul_equiv _ _ e e e)

/-- **A placed transport has finite order on the aggregate probe.** -/
theorem transport_finite_order [NeZero n] (C : CodeAtoms (Fin n)) {Y : Type} [Fintype Y]
    [DecidableEq Y] {c : Y × Fin n → Fin n × Y → ℂ} {t : Y → ℂ}
    (hK : KrausProbeLaws C (cableBlock c t)) (transpose : ∀ a, (C.P a)ᵀ ∈ C.code)
    (P : PR ((cableChannel c t).submatrix (finTwoArrowEquiv (Fin n)) (finTwoArrowEquiv (Fin n))))
    (FK : PR (rectOf n (X := pair) (Y := pair) (codePK C)))
    (finite : (projectiveRay ℂ '' Lib.values 4).Finite) :
    ∃ m, 0 < m ∧ ∀ X ∈ probeComm C, (probeTransportₗ c t ^ m) X = X := by
  refine finite_order_of_rays (T := probeTransportₗ c t)
    (fun X hX => probeTransport_mem hK transpose hX)
    (fun X hX h0 => probeTransport_inj hK transpose hX h0) (probeTransport_one hK)
    (transportMatrix c t * pinchChannel C) (fun X hX => ?_)
    ((transportPinchPlace C c t P FK).finite_pairPowerRays _ finite)
  rw [← Matrix.mulVec_mulVec, pinch_mulVec_of_mem hX, transportMatrix_mulVec]
  rfl

end Abstract

section Lift

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y))

/-- The channel of the passage of a placed state of one strand is placed. -/
theorem letterChannel_placed (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1)
    {t : Fin L.order → ℂ}
    (hT : Nonempty (PlacedRectangular (classLibrary L) (RingHom.id ℂ)
      (rectOf L.order (X := .empty) (Y := .letter ())
        (Matrix.of fun x _ => t x : Matrix (Fin L.order) Unit ℂ))))
    (PK : Matrix (Fin L.order × Fin L.order) (Fin L.order × Fin L.order) ℂ) :
    Nonempty (PlacedRectangular (classLibrary L) (RingHom.id ℂ)
      ((cableChannel (wordCable (triangleDataOfLift L hdiag) PK (.letter ())) t).submatrix
        (finTwoArrowEquiv (Fin L.order)) (finTwoArrowEquiv (Fin L.order)))) := by
  have hstar : ∀ m f, f ∈ (classLibrary L).values m →
      (fun y => star (f y)) ∈ (classLibrary L).values m :=
    fun _ _ hf => classLibrary_star L scale hf
  let tv : Matrix (Fin L.order) Unit ℂ := Matrix.of fun x _ => t x
  obtain ⟨F0⟩ := exists_placed_read_wordState (triangleDataOfLift L hdiag) (.letter ()) tv
    L.order_pos hstar (unit_mem L) (wire_mem L) (copy_mem L) (four_mem L)
    hT (wordStateWDiagram (triangleDataOfLift L hdiag) (.letter ()) tv)
  have hcab : (wordCableS (triangleDataOfLift L hdiag) (.letter ()) tv (.letter ()) :
      Matrix (Index (fun _ : Unit => L.order) (.letter ()) × Fin L.order)
        (Fin L.order × Index (fun _ : Unit => L.order) (.letter ())) ℂ) =
      wordCable (triangleDataOfLift L hdiag) PK (.letter ()) :=
    wordCableS_eq _ _ _ _ (.letter ())
  have F := F0.congr (by rw [read_wordStateWDiagram, hcab]; rfl :
    rectOf L.order ((wordStateAlphabet (triangleDataOfLift L hdiag) (.letter ()) tv).read'
        (wordStateWDiagram (triangleDataOfLift L hdiag) (.letter ()) tv)) =
      rectOf L.order (X := .letter ()) (Y := .tensor (.letter ()) (.letter ()))
        (Matrix.of (cableW (wordCable (triangleDataOfLift L hdiag) PK (.letter ())) t)))
  exact ⟨letterChannelPlace _ t F (conjPlace hstar F)⟩

/-- The channel of the passage of a placed state of the even pair is placed. -/
theorem pairChannel_placed (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1)
    {t : Fin L.order × Fin L.order → ℂ}
    (hT : Nonempty (PlacedRectangular (classLibrary L) (RingHom.id ℂ)
      (rectOf L.order (X := .empty) (Y := Structural.pair)
        (Matrix.of fun x _ => t x : Matrix (Fin L.order × Fin L.order) Unit ℂ))))
    (PK : Matrix (Fin L.order × Fin L.order) (Fin L.order × Fin L.order) ℂ) :
    Nonempty (PlacedRectangular (classLibrary L) (RingHom.id ℂ)
      ((cableChannel (wordCable (triangleDataOfLift L hdiag) PK pair) t).submatrix
        (finTwoArrowEquiv (Fin L.order)) (finTwoArrowEquiv (Fin L.order)))) := by
  have hstar : ∀ m f, f ∈ (classLibrary L).values m →
      (fun y => star (f y)) ∈ (classLibrary L).values m :=
    fun _ _ hf => classLibrary_star L scale hf
  obtain ⟨F0⟩ := exists_placed_read_state (triangleDataOfLift L hdiag)
    (Matrix.of fun x _ => t x) L.order_pos hstar
    (unit_mem L) (wire_mem L) (copy_mem L) (four_mem L) hT
    (stateWDiagram (triangleDataOfLift L hdiag) (Matrix.of fun x _ => t x))
  have F := F0.congr (by rw [read_stateWDiagram])
  exact ⟨(stateChannelPlace (triangleDataOfLift L hdiag) t F (conjPlace hstar F)).congr rfl⟩

/-- **The transport of a placed state of one strand has finite order on the aggregate probe**
(Lemma 17.8). -/
theorem letterProbeLetter_finite_order (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1)
    (frt : OrdinaryFRT M) {t : Fin L.order → ℂ} (ht : ∑ x, star (t x) * t x = 1)
    (hT : Nonempty (PlacedRectangular (classLibrary L) (RingHom.id ℂ)
      (rectOf L.order (X := .empty) (Y := .letter ())
        (Matrix.of fun x _ => t x : Matrix (Fin L.order) Unit ℂ)))) :
    ∃ m, 0 < m ∧ ∀ X ∈ probeComm (liftAtoms L frt),
      ((letterProbeLetter L hdiag scale frt ht hT).transport ^ m) X = X := by
  have : NeZero L.order := ⟨L.order_pos.ne'⟩
  obtain ⟨P⟩ := letterChannel_placed L hdiag scale hT (codePK (liftAtoms L frt))
  obtain ⟨FK⟩ := code_pk_place L (liftCodeModel L frt)
  exact transport_finite_order (liftAtoms L frt) (letterState_probeLaws L hdiag scale frt ht hT)
    (liftAtoms_transpose L frt) P FK
    (pullLibrary_finite (M.map ι) L.row_card L.rowSize_pos ((ordinaryFRT_map_iff M ι).mpr frt) 4)

/-- **The transport of a placed state of the even pair has finite order on the aggregate probe**
(for Lemma 17.8). -/
theorem pairProbeLetter_finite_order (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1)
    (frt : OrdinaryFRT M) {t : Fin L.order × Fin L.order → ℂ} (ht : ∑ x, star (t x) * t x = 1)
    (hT : Nonempty (PlacedRectangular (classLibrary L) (RingHom.id ℂ)
      (rectOf L.order (X := .empty) (Y := Structural.pair)
        (Matrix.of fun x _ => t x : Matrix (Fin L.order × Fin L.order) Unit ℂ)))) :
    ∃ m, 0 < m ∧ ∀ X ∈ probeComm (liftAtoms L frt),
      ((pairProbeLetter L hdiag scale frt ht hT).transport ^ m) X = X := by
  have : NeZero L.order := ⟨L.order_pos.ne'⟩
  obtain ⟨P⟩ := pairChannel_placed L hdiag scale hT (codePK (liftAtoms L frt))
  obtain ⟨FK⟩ := code_pk_place L (liftCodeModel L frt)
  exact transport_finite_order (liftAtoms L frt) (pairState_probeLaws L hdiag scale frt ht hT)
    (liftAtoms_transpose L frt) P FK
    (pullLibrary_finite (M.map ι) L.row_card L.rowSize_pos ((ordinaryFRT_map_iff M ι).mpr frt) 4)

end Lift

end SymPlGH.Evaluation.Ordinary
