module

public import SymPlGH.Evaluation.Ordinary.ProbeOddRows
public import SymPlGH.Evaluation.Ordinary.ProbeThetaRays
public import SymPlGH.Evaluation.Ordinary.ProbeOrderLift
public import SymPlGH.Evaluation.Ordinary.ClassFieldPassage

@[expose] public section

attribute [local simp] Function.swap

/-!
# The two-control test for a state of the pair

Lemmas 17.7 and 17.8, on an ordinary sheet. For a
placed unit state `t` of the pair, the blocks of the passage of the probe over a strand, the
aggregate probe and the transport of `t` form the data of the two-control test (`pairTwoControl`);
its closed operator has finite type (`pair_hB`: the transport is placed as the mirror image of the
placed channel of the passage). So one good row makes the transport commute with every block on
the probe (`pair_transport_commutes_of_good`), and then with the transport of every state the probe
passes (`pair_transport_commute_all_of_good`).

A placed unit state of the pair with nonzero sum is anchored by `η ⊗ η`, so the blocks of its
passage lie in the code (Lemma 17.7) and it is transparent through the probe
(`pairState_transparent`); its row identity has `T = 1` (`pair_transparent_row`). These are the
reference states of the good rows of `ProbeOddRows`.
-/

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Evaluation.Parity SymPlGH.Assembly
open SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Frames SymPlGH.Decision.Spaces Word
open OrderedCoordinateMatrix Matrix ChannelProjection
open scoped BigOperators Matrix Kronecker

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y))

/-- **The data of the two-control test for a placed unit state of the pair.** -/
def pairTwoControl (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1) (frt : OrdinaryFRT M)
    {t : Fin L.order × Fin L.order → ℂ} (ht : ∑ x, star (t x) * t x = 1)
    (hT : Nonempty (PlacedRectangular (classLibrary L) (RingHom.id ℂ)
      (rectOf L.order (X := .empty) (Y := Structural.pair)
        (Matrix.of fun x _ => t x : Matrix (Fin L.order × Fin L.order) Unit ℂ)))) :
    TwoControl (ι := Fin L.order × Fin L.order) (X := Fin L.order) where
  P := pinchChannel (liftAtoms L frt)
  M := probeBlock (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt))
  T := transportMatrix (wordCable (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) pair) t
  P_idem := (pinch_orth (liftAtoms L frt)).idempotent
  P_herm := (pinch_orth (liftAtoms L frt)).hermitian
  M_idem := lift_probeBlock_idem L hdiag scale frt
  M_herm := probeBlock_conjTranspose (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt))
  M_P := probeBlock_comm_of_natural (lift_pairCross_pinch L hdiag scale frt)
  row_orth := lift_probeBlock_orth L hdiag scale frt
  row_sum := probeBlock_row_sum
  T_P := (transport_pinch_laws (pairState_probeLaws L hdiag scale frt ht hT)
    (liftAtoms_transpose L frt)).1
  Tstar_P := (transport_pinch_laws (pairState_probeLaws L hdiag scale frt ht hT)
    (liftAtoms_transpose L frt)).2.1
  iso := (transport_pinch_laws (pairState_probeLaws L hdiag scale frt ht hT)
    (liftAtoms_transpose L frt)).2.2.1
  coiso := (transport_pinch_laws (pairState_probeLaws L hdiag scale frt ht hT)
    (liftAtoms_transpose L frt)).2.2.2

/-- The transport matrix of a placed state of the pair is placed: the mirror image of the placed
channel of its passage. -/
theorem pairTransport_placed (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1)
    {t : Fin L.order × Fin L.order → ℂ}
    (hT : Nonempty (PlacedRectangular (classLibrary L) (RingHom.id ℂ)
      (rectOf L.order (X := .empty) (Y := Structural.pair)
        (Matrix.of fun x _ => t x : Matrix (Fin L.order × Fin L.order) Unit ℂ))))
    (PK : Matrix (Fin L.order × Fin L.order) (Fin L.order × Fin L.order) ℂ) :
    Nonempty (PlacedRectangular (classLibrary L) (RingHom.id ℂ)
      (rectOf L.order (X := pair) (Y := pair)
        (transportMatrix (wordCable (triangleDataOfLift L hdiag) PK pair) t))) := by
  obtain ⟨P⟩ := pairChannel_placed L hdiag scale hT PK
  exact ⟨(reversePlace2 P).congr (by ext y x; rfl)⟩

/-- **The closed two-control operator of a placed unit state of the pair has the cup as an
eigenvector of eigenvalue `q`.** -/
theorem pair_B_cupVec (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1) (frt : OrdinaryFRT M)
    {t : Fin L.order × Fin L.order → ℂ} (ht : ∑ x, star (t x) * t x = 1)
    (hT : Nonempty (PlacedRectangular (classLibrary L) (RingHom.id ℂ)
      (rectOf L.order (X := .empty) (Y := Structural.pair)
        (Matrix.of fun x _ => t x : Matrix (Fin L.order × Fin L.order) Unit ℂ)))) :
    (pairTwoControl L hdiag scale frt ht hT).B *ᵥ cupVec =
      (Fintype.card (Fin L.order) : ℂ) • cupVec := by
  have laws := pairState_probeLaws L hdiag scale frt ht hT
  have h1 : probeTransport (wordCable (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt))
      pair) t 1 = 1 := probeTransport_one laws
  have hT1 : (pairTwoControl L hdiag scale frt ht hT).T *ᵥ cupVec = cupVec := by
    change transportMatrix _ t *ᵥ cupVec = cupVec
    rw [cupVec_eq_entries]
    exact (transportMatrix_mulVec _ t 1).trans (congrArg entries h1)
  have hTs1 : (pairTwoControl L hdiag scale frt ht hT).Tᴴ *ᵥ cupVec = cupVec := by
    change (transportMatrix _ t)ᴴ *ᵥ cupVec = cupVec
    rw [cupVec_eq_entries]
    have := probeTransportAdj_transport laws (liftAtoms_transpose L frt) (one_mem_probeComm)
    rw [h1] at this
    exact (transportMatrix_adj_mulVec 1).trans (congrArg entries this)
  have hM : ∀ y x, (pairTwoControl L hdiag scale frt ht hT).M y x *ᵥ cupVec =
      if x = y then cupVec else 0 := fun y x => probeBlock_cupVec _ y x
  unfold TwoControl.B
  rw [Matrix.sum_mulVec]
  have e : ∀ y, (∑ x, (pairTwoControl L hdiag scale frt ht hT).M y x *
      (pairTwoControl L hdiag scale frt ht hT).T * (pairTwoControl L hdiag scale frt ht hT).M y x *
      (pairTwoControl L hdiag scale frt ht hT).Tᴴ * (pairTwoControl L hdiag scale frt ht hT).M y x)
        *ᵥ cupVec = cupVec := by
    intro y
    rw [Matrix.sum_mulVec, Finset.sum_eq_single y]
    · simp only [← Matrix.mulVec_mulVec, hM, ite_true, hTs1, hT1]
    · intro x _ hx
      simp only [← Matrix.mulVec_mulVec, hM, hx, ite_false, Matrix.mulVec_zero]
    · simp
  simp only [e, Finset.sum_const, Finset.card_univ]
  rw [Nat.cast_smul_eq_nsmul]

/-- **The closed two-control operator of a placed unit state of the pair satisfies `B² = q B`.** -/
theorem pair_hB (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1) (frt : OrdinaryFRT M)
    {t : Fin L.order × Fin L.order → ℂ} (ht : ∑ x, star (t x) * t x = 1)
    (hT : Nonempty (PlacedRectangular (classLibrary L) (RingHom.id ℂ)
      (rectOf L.order (X := .empty) (Y := Structural.pair)
        (Matrix.of fun x _ => t x : Matrix (Fin L.order × Fin L.order) Unit ℂ)))) :
    (pairTwoControl L hdiag scale frt ht hT).B * (pairTwoControl L hdiag scale frt ht hT).B =
      (Fintype.card (Fin L.order) : ℂ) • (pairTwoControl L hdiag scale frt ht hT).B := by
  have : NeZero L.order := ⟨L.order_pos.ne'⟩
  have hq : (0 : ℝ) < (Fintype.card (Fin L.order) : ℝ) := by
    rw [Fintype.card_fin]; exact_mod_cast L.order_pos
  have rays := theta_rays (triangleDataOfLift L hdiag)
    (transportMatrix (wordCable (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) pair) t)
    L.order_pos (fun _ _ hf => classLibrary_star L scale hf) (unit_mem L) (wire_mem L) (copy_mem L)
    (four_mem L) (pairTransport_placed L hdiag scale hT (codePK (liftAtoms L frt)))
    (pullLibrary_finite (M.map ι) L.row_card L.rowSize_pos ((ordinaryFRT_map_iff M ι).mpr frt) 4)
  have h := sq_eq_smul_of_rays (TwoControl.B_posSemidef (pairTwoControl L hdiag scale frt ht hT))
    hq cupVec_ne_zero (by rw [pair_B_cupVec]; push_cast; rfl) rays
  rw [h]
  push_cast
  rfl

/-- **The commutation of the transport with the passage for a state of the pair from one good row**: its transport
commutes with every block of the passage of the probe over a strand. -/
theorem pair_transport_commutes_of_good (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1)
    (frt : OrdinaryFRT M) {t : Fin L.order × Fin L.order → ℂ} (ht : ∑ x, star (t x) * t x = 1)
    (hT : Nonempty (PlacedRectangular (classLibrary L) (RingHom.id ℂ)
      (rectOf L.order (X := .empty) (Y := Structural.pair)
        (Matrix.of fun x _ => t x : Matrix (Fin L.order × Fin L.order) Unit ℂ))))
    (y₀ : Fin L.order)
    (hgood : ∀ x, (pairTwoControl L hdiag scale frt ht hT).M y₀ x *
      (pairTwoControl L hdiag scale frt ht hT).T * (pairTwoControl L hdiag scale frt ht hT).M y₀ x *
      (pairTwoControl L hdiag scale frt ht hT).Tᴴ * (pairTwoControl L hdiag scale frt ht hT).M y₀ x *
      (pairTwoControl L hdiag scale frt ht hT).P =
        (pairTwoControl L hdiag scale frt ht hT).M y₀ x * (pairTwoControl L hdiag scale frt ht hT).P)
    (y x : Fin L.order) :
    (pairTwoControl L hdiag scale frt ht hT).T *
        ((pairTwoControl L hdiag scale frt ht hT).M y x * (pairTwoControl L hdiag scale frt ht hT).P) =
      (pairTwoControl L hdiag scale frt ht hT).M y x *
        ((pairTwoControl L hdiag scale frt ht hT).T * (pairTwoControl L hdiag scale frt ht hT).P) :=
  TwoControl.transport_commutes_blocks_of_good _ y₀ hgood (pair_hB L hdiag scale frt ht hT) y x

/-- **Lemma 17.8 for a state of the pair from one good row**: its transport commutes on the aggregate
probe with the transport of every state that the probe passes. -/
theorem pair_transport_commute_all_of_good (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1)
    (frt : OrdinaryFRT M) {t : Fin L.order × Fin L.order → ℂ} (ht : ∑ x, star (t x) * t x = 1)
    (hT : Nonempty (PlacedRectangular (classLibrary L) (RingHom.id ℂ)
      (rectOf L.order (X := .empty) (Y := Structural.pair)
        (Matrix.of fun x _ => t x : Matrix (Fin L.order × Fin L.order) Unit ℂ))))
    (y₀ : Fin L.order)
    (hgood : ∀ x, (pairTwoControl L hdiag scale frt ht hT).M y₀ x *
      (pairTwoControl L hdiag scale frt ht hT).T * (pairTwoControl L hdiag scale frt ht hT).M y₀ x *
      (pairTwoControl L hdiag scale frt ht hT).Tᴴ * (pairTwoControl L hdiag scale frt ht hT).M y₀ x *
      (pairTwoControl L hdiag scale frt ht hT).P =
        (pairTwoControl L hdiag scale frt ht hT).M y₀ x * (pairTwoControl L hdiag scale frt ht hT).P)
    {Z : Word Unit} {g : cI (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) Z → ℂ}
    {Tg : Matrix (Fin L.order) (Fin L.order) ℂ → Matrix (Fin L.order) (Fin L.order) ℂ}
    (hg : ProbeMoves (D := triangleDataOfLift L hdiag) (PK := codePK (liftAtoms L frt))
      (liftAtoms L frt) Z g Tg) (hne : ∃ y, g y ≠ 0)
    {X : Matrix (Fin L.order) (Fin L.order) ℂ} (hX : X ∈ probeComm (liftAtoms L frt)) :
    probeTransport (wordCable (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) pair) t
        (Tg X) =
      Tg (probeTransport (wordCable (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt))
        pair) t X) :=
  transport_commute_of_blocks (pairTwoControl L hdiag scale frt ht hT).M_P
    (pair_transport_commutes_of_good L hdiag scale frt ht hT y₀ hgood) (transportMatrix_mulVec _ t)
    (fun _ hY => probeTransport_mem (pairState_probeLaws L hdiag scale frt ht hT)
      (liftAtoms_transpose L frt) hY) hg hne hX

/-- **A placed unit state of the pair with nonzero sum lies in the code** (Lemma 17.7, anchored by
`η ⊗ η`): the blocks of its passage are code elements. -/
theorem pairState_blocks_mem_code (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1)
    (frt : OrdinaryFRT M) {t : Fin L.order × Fin L.order → ℂ} (ht : ∑ x, star (t x) * t x = 1)
    (hs : ∑ x, t x ≠ 0)
    (hT : Nonempty (PlacedRectangular (classLibrary L) (RingHom.id ℂ)
      (rectOf L.order (X := .empty) (Y := Structural.pair)
        (Matrix.of fun x _ => t x : Matrix (Fin L.order × Fin L.order) Unit ℂ))))
    (y : Fin L.order × Fin L.order) :
    cableBlock (wordCable (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) pair) t y ∈
      (liftAtoms L frt).code := by
  set D := triangleDataOfLift L hdiag
  have : NeZero L.order := ⟨L.order_pos.ne'⟩
  have hstar : ∀ m f, f ∈ (classLibrary L).values m →
      (fun y => star (f y)) ∈ (classLibrary L).values m :=
    fun _ _ hf => classLibrary_star L scale hf
  obtain ⟨F0⟩ := exists_placed_read_state D (Matrix.of fun x _ => t x) L.order_pos hstar
    (unit_mem L) (wire_mem L) (copy_mem L) (four_mem L) hT
    (stateWDiagram D (Matrix.of fun x _ => t x))
  have F := F0.congr (by rw [read_stateWDiagram])
  have fin4 := pullLibrary_finite (M.map ι) L.row_card L.rowSize_pos
    ((ordinaryFRT_map_iff M ι).mpr frt) 4
  have member := stateChannel_mem D hstar ht hs F fin4
  have h := stateKraus_mem_code L hdiag (liftCodeModel L frt) ht member y
  have e : cableBlock (wordCable D (codePK (liftAtoms L frt)) pair) t y =
      adjacentKraus (stateKraus D t) y := by
    ext i j
    rw [stateKraus_apply]
    rfl
  rw [e]
  exact h

/-- **A placed unit state of the pair with nonzero sum is transparent through the aggregate
probe.** -/
theorem pairState_transparent (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1)
    (frt : OrdinaryFRT M) {t : Fin L.order × Fin L.order → ℂ} (ht : ∑ x, star (t x) * t x = 1)
    (hs : ∑ x, t x ≠ 0)
    (hT : Nonempty (PlacedRectangular (classLibrary L) (RingHom.id ℂ)
      (rectOf L.order (X := .empty) (Y := Structural.pair)
        (Matrix.of fun x _ => t x : Matrix (Fin L.order × Fin L.order) Unit ℂ))))
    {X : Matrix (Fin L.order) (Fin L.order) ℂ} (hX : X ∈ probeComm (liftAtoms L frt)) :
    probeTransport (wordCable (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) pair) t X =
      X :=
  probeTransport_eq_self_of_code (pairState_probeLaws L hdiag scale frt ht hT)
    (liftAtoms_transpose L frt) (pairState_blocks_mem_code L hdiag scale frt ht hs hT) hX

/-- **The row identity of a state of the pair on the probe**, for a placed unit state. -/
theorem pair_row (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1)
    (frt : OrdinaryFRT M) {t : Fin L.order × Fin L.order → ℂ} (ht : ∑ x, star (t x) * t x = 1)
    (hT : Nonempty (PlacedRectangular (classLibrary L) (RingHom.id ℂ)
      (rectOf L.order (X := .empty) (Y := Structural.pair)
        (Matrix.of fun x _ => t x : Matrix (Fin L.order × Fin L.order) Unit ℂ))))
    (p : Fin L.order × Fin L.order) :
    ∑ q, t q • ((pairTwoControl L hdiag scale frt ht hT).M p.2 q.2 *
        (pairTwoControl L hdiag scale frt ht hT).M p.1 q.1 * (pairTwoControl L hdiag scale frt ht hT).P) =
      t p • ((pairTwoControl L hdiag scale frt ht hT).T * (pairTwoControl L hdiag scale frt ht hT).P) :=
  pair_rowId (probeMoves_of_laws (liftAtoms_transpose L frt) pair ht
    (pairState_probeLaws L hdiag scale frt ht hT)) (transportMatrix_mulVec _ t) p

/-- **The row identity of a transparent state of the pair**: `T = 1` on the probe. -/
theorem pair_transparent_row (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1)
    (frt : OrdinaryFRT M) {t : Fin L.order × Fin L.order → ℂ} (ht : ∑ x, star (t x) * t x = 1)
    (hs : ∑ x, t x ≠ 0)
    (hT : Nonempty (PlacedRectangular (classLibrary L) (RingHom.id ℂ)
      (rectOf L.order (X := .empty) (Y := Structural.pair)
        (Matrix.of fun x _ => t x : Matrix (Fin L.order × Fin L.order) Unit ℂ))))
    (p : Fin L.order × Fin L.order) :
    ∑ q, t q • (probeBlock (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) p.2 q.2 *
        probeBlock (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) p.1 q.1 *
        pinchChannel (liftAtoms L frt)) =
      t p • (1 * pinchChannel (liftAtoms L frt)) := by
  have h := pair_row L hdiag scale frt ht hT p
  have e : transportMatrix (wordCable (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) pair) t *
      pinchChannel (liftAtoms L frt) = 1 * pinchChannel (liftAtoms L frt) := by
    apply pair_ext
    intro V
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, pinch_mulVec, Matrix.one_mulVec]
    exact (transportMatrix_mulVec _ t _).trans
      (congrArg entries (pairState_transparent L hdiag scale frt ht hs hT (pinch_mem_probeComm V)))
  exact h.trans (congrArg (t p • ·) e)

end SymPlGH.Evaluation.Ordinary
