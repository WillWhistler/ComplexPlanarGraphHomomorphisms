module

public import SymPlGH.Problem.Native.NativeMarkedSourcePacket
public import SymPlGH.Problem.Marked.MarkedOrderedCable
public import SymPlGH.Problem.CurrentCodeMapBankChargedTrace
public import SymPlGH.Problem.CurrentCodeMapBankShore
public import SymPlGH.Problem.Marked.MarkedSupportedSerialPowers
public import SymPlGH.Problem.Marked.MarkedSupportedChoi
public import SymPlGH.Evaluation.Frames.Transport

/-!
# Realisability for the passage of a label wire through a wire

Let a label wire be given by an isometric chart `J` on one leg, and let it pass a wire `X` (a packet
on a word of legs) by a realisable passage `h` (`LabelPacketPassage`: block projections, and a placed
operator reading `h` in the charts `J` and the chart of the packet). Let
`T = successiveCablePassage h h`, the passage applied to both factors of the matrices of the label
wire. This file proves that everything the restriction argument for `T` uses is realisable at four
legs of the label wire:

* the identity of the label wire is realisable (`LabelPacketPassage.wire_mem_bank`);
* `T` itself is realisable from the two legs of the label wire and the packet to the packet and the
  two legs (`LabelPacketPassage.cable_mem_bank`);
* for a realisable `Q` at four legs of the label wire, the transported projection of `Q` by `T` (the
  normalised partial trace over `X` of `T (Q ⊗ 1) Tᴴ`) is realisable at four legs
  (`LabelPacketPassage.transportedProjection_mem_bank`), and so its powers lie on finitely many
  lines when the rays at four legs are finite (`LabelPacketPassage.finitePowerRays_transportedProjection`);
* the map whose Choi operator is realisable is realisable, and so is any multiple of it by a
  positive rational number (`mem_bank_of_adjacentChoi`, `ratio_smul_mem_bank`).

The genuine adjoint of a placed operator needs the mirror of the palette with conjugation of the
coefficient field (`BankAdjointData`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Evaluation.Frames
open scoped Matrix Kronecker

variable {l r b : ℕ} {P : Presentation l r} {R : ResiduePalette P}

local notation "site[" side "]" => (fun _ : Fin 1 => side)

/-- The mirror of the palette together with a conjugation of the coefficient field read as complex
conjugation: the data under which the adjoint of a realisable map is realisable. -/
structure BankAdjointData (R : ResiduePalette P) where
  mirror : MarkedMirrorPlacement R
  edge : ∀ i j, P.field.complexEmbedding (P.block i j ^ (mirror.period - 1)) = star (P.field.complexEmbedding (P.block i j))
  left : ∀ m i, P.field.complexEmbedding (P.leftFields.get (mirror.leftLabel m) i) = star (P.field.complexEmbedding (P.leftFields.get m i))
  right : ∀ m j, P.field.complexEmbedding (P.rightFields.get (mirror.rightLabel m) j) = star (P.field.complexEmbedding (P.rightFields.get m j))
  conj : P.field.K →+* P.field.K
  compatible : ∀ z, P.field.complexEmbedding (conj z) = star (P.field.complexEmbedding z)

/-- The adjoint of a realisable map is realisable, between the exchanged words, currents and charts. -/
theorem BankAdjointData.adjoint_mem (Mi : BankAdjointData R) {a c : ℕ} {I' J' : Type}
    [Fintype I'] [Fintype J'] {u : Fin a → Bool} {v : Fin c → Bool}
    {p : Fin a → R.PortCurrent} {q : Fin c → R.PortCurrent}
    {A : Matrix (Fin a → Fin l ⊕ Fin r) I' ℂ} {B : Matrix (Fin c → Fin l ⊕ Fin r) J' ℂ} {M : Matrix J' I' ℂ}
    (h : M ∈ R.currentCodeMapBank u v p q A B) : Mᴴ ∈ R.currentCodeMapBank v u q p B A :=
  R.currentCodeMapBank_adjoint Mi.mirror Mi.edge Mi.left Mi.right Mi.conj Mi.compatible h

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  {u : Fin b → Bool} {p : Fin b → R.PortCurrent} {embed : P.field.K →+* ℂ}

/-- **A passage of a label wire through a packet.** The label wire is read in the isometric chart
`J` on one leg of the shore `side`; the passage is an operator `X ⊗ I ← I ⊗ X` whose blocks form a
magic unitary, placed from the leg and the packet to the packet and the leg, at the currents of the
packet, with a nonzero scalar of the coefficient field. -/
structure LabelPacketPassage (A : NativePacketCut R embed u p X) (side : Bool)
    (J : Matrix (Fin 1 → Fin l ⊕ Fin r) I ℂ) where
  operator : Matrix (X × I) (I × X) ℂ
  blocks : CheckerboardBlockProjections operator
  placed : MarkedRectangularOperator R (Fin.append site[side] u) (Fin.append u site[side])
    (Fin.append 0 p) (Fin.append p 0)
  scale : P.field.Kˣ
  read : placed.table.map embed = embed (scale : P.field.K) •
    (orderedProductChart A.chart J * operator * (orderedProductChart J A.chart)ᴴ)

/-- A passage of a label wire is unitary. -/
theorem LabelPacketPassage.unitary {A : NativePacketCut R embed u p X} {side : Bool}
    {J : Matrix (Fin 1 → Fin l ⊕ Fin r) I ℂ} (W : LabelPacketPassage A side J) :
    W.operatorᴴ * W.operator = 1 ∧ W.operator * W.operatorᴴ = 1 :=
  W.blocks.unitary

/-- The identity of a packet is realisable, by its projector. -/
theorem NativePacketCut.one_mem_bank (A : NativePacketCut R P.field.complexEmbedding u p X) :
    (1 : Matrix X X ℂ) ∈ R.currentCodeMapBank u u p p A.chart A.chart :=
  ⟨A.projector, A.projectorScale, A.projectorScale.ne_zero, by rw [A.projectorRead, Matrix.mul_one]⟩

private theorem pairCurrents :
    Fin.append (0 : Fin 1 → R.PortCurrent) (0 : Fin 1 → R.PortCurrent) = 0 := by
  funext z
  fin_cases z <;> rfl

omit [Fintype I] in
private theorem sum_one_diagonal (y x : I) :
    ∑ k : X, (1 : Matrix (I × X) (I × X) ℂ) (y, k) (x, k) = ((Fintype.card X : ℂ) • (1 : Matrix I I ℂ)) y x := by
  simp only [Matrix.one_apply, Prod.mk.injEq, Matrix.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases e : y = x
  · simp [e]
  · simp [e]

namespace LabelPacketPassage

variable {A : NativePacketCut R P.field.complexEmbedding u p X} {side : Bool} {J : Matrix (Fin 1 → Fin l ⊕ Fin r) I ℂ}
  (W : LabelPacketPassage A side J)

local notation "pair" => orderedProductChart J J
local notation "word" => neutralChannelWord side

/-- The passage is realisable from the leg and the packet to the packet and the leg. -/
theorem mem_bank : W.operator ∈ R.currentCodeMapBank (Fin.append site[side] u) (Fin.append u site[side])
    (Fin.append 0 p) (Fin.append p 0) (orderedProductChart J A.chart) (orderedProductChart A.chart J) :=
  ⟨W.placed, W.scale, W.scale.ne_zero, W.read⟩

include W in
/-- **The identity of the label wire is realisable**: the passage followed by its adjoint is the
identity of the leg and the packet, and closing the packet leaves the size of the packet times the
identity of the leg. -/
theorem wire_mem_bank [Nonempty X] (Mi : BankAdjointData R) (iso : Jᴴ * J = 1) :
    (1 : Matrix I I ℂ) ∈ R.currentCodeMapBank site[side] site[side] 0 0 J J := by
  have back := Mi.adjoint_mem W.mem_bank
  have both := R.currentCodeMapBank_series (B := orderedProductChart A.chart J)
    (by convert orderedProductChart_isometry A.chart J A.isometry iso) W.mem_bank back
  rw [W.unitary.1] at both
  have closed := R.currentCodeMapBank_traceLastCharged A.isometry both
  have shape : (Matrix.of fun y x => ∑ k : X, (1 : Matrix (I × X) (I × X) ℂ) (y, k) (x, k)) =
      (Fintype.card X : ℂ) • (1 : Matrix I I ℂ) := by
    ext y x
    exact sum_one_diagonal y x
  rw [shape] at closed
  have scaled := R.currentCodeMapBank_invNatSmul closed (Fintype.card_ne_zero (α := X))
  rwa [smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_smul] at scaled

/-- **The passage applied to both factors is realisable**, given the realisable identity of the
label wire: from the two legs of the label wire and the packet to the packet and the two legs. -/
theorem cable_mem_bank_of_wire (iso : Jᴴ * J = 1)
    (wire : (1 : Matrix I I ℂ) ∈ R.currentCodeMapBank site[side] site[side] 0 0 J J) :
    successiveCablePassage W.operator W.operator ∈ R.currentCodeMapBank (Fin.append word u)
      (Fin.append u word) (Fin.append 0 p) (Fin.append p 0)
      (orderedProductChart pair A.chart) (orderedProductChart A.chart pair) := by
  have cable := R.currentCodeMapBank_orderedCable iso iso A.isometry W.operator W.operator wire wire
    W.mem_bank W.mem_bank
  rw [pairCurrents] at cable
  exact cable

/-- **The passage applied to both factors is realisable**: from the two legs of the label wire and
the packet to the packet and the two legs. -/
theorem cable_mem_bank [Nonempty X] (Mi : BankAdjointData R) (iso : Jᴴ * J = 1) :
    successiveCablePassage W.operator W.operator ∈ R.currentCodeMapBank (Fin.append word u)
      (Fin.append u word) (Fin.append 0 p) (Fin.append p 0)
      (orderedProductChart pair A.chart) (orderedProductChart A.chart pair) :=
  W.cable_mem_bank_of_wire iso (W.wire_mem_bank Mi iso)

omit [DecidableEq I] in
/-- The transported projection by the mirrored cable is the normalised trace over the packet of
`T (Q ⊗ 1) Tᴴ`. -/
theorem transportedProjection_eq (T : Matrix (X × (I × I)) ((I × I) × X) ℂ)
    (Q : Matrix (I × I) (I × I) ℂ) :
    transportedProjection (T.submatrix Prod.swap Prod.swap) Q =
      (Fintype.card X : ℂ)⁻¹ • traceFirstFactor (T * (Q ⊗ₖ (1 : Matrix X X ℂ)) * Tᴴ) := by
  unfold transportedProjection
  congr 1
  have swapOne : ((1 : Matrix X X ℂ) ⊗ₖ Q) =
      (Q ⊗ₖ (1 : Matrix X X ℂ)).submatrix (Equiv.prodComm X (I × I)) (Equiv.prodComm X (I × I)) := by
    ext ⟨x, a⟩ ⟨x', a'⟩
    simp [Matrix.kroneckerMap_apply, mul_comm]
  have range : transportedRange (T.submatrix Prod.swap Prod.swap) Q =
      (T * (Q ⊗ₖ (1 : Matrix X X ℂ)) * Tᴴ).submatrix (Equiv.prodComm (I × I) X)
        (Equiv.prodComm (I × I) X) := by
    unfold transportedRange
    rw [swapOne, Matrix.conjTranspose_submatrix]
    change T.submatrix (Equiv.prodComm (I × I) X) (Equiv.prodComm X (I × I)) *
        (Q ⊗ₖ (1 : Matrix X X ℂ)).submatrix (Equiv.prodComm X (I × I)) (Equiv.prodComm X (I × I)) *
        Tᴴ.submatrix (Equiv.prodComm X (I × I)) (Equiv.prodComm (I × I) X) = _
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  rw [range]
  ext a a'
  rfl

variable [Nonempty X]

/-- **The transported projection of a realisable map is realisable** at four legs of the label wire:
for `Q` realisable at four legs, `T (Q ⊗ 1) Tᴴ` is realisable on the packet and the two legs, closing
the packet gives its partial trace, and dividing by the size of the packet keeps it realisable. -/
theorem transportedProjection_mem_bank (Mi : BankAdjointData R) (iso : Jᴴ * J = 1)
    {Q : Matrix (I × I) (I × I) ℂ} (placed : Q ∈ R.currentCodeMapBank word word 0 0 pair pair) :
    transportedProjection ((successiveCablePassage W.operator W.operator).submatrix Prod.swap Prod.swap) Q ∈
      R.currentCodeMapBank word word 0 0 pair pair := by
  set T := successiveCablePassage W.operator W.operator
  have cable : T ∈ _ := W.cable_mem_bank Mi iso
  have pairIso := orderedProductChart_isometry J J iso iso
  have cutIso := orderedProductChart_isometry (orderedProductChart J J) A.chart pairIso A.isometry
  have tensor := R.currentCodeMapBank_parallel placed A.one_mem_bank
  have first := R.currentCodeMapBank_series (B := orderedProductChart pair A.chart)
    (by convert cutIso) tensor cable
  have second := R.currentCodeMapBank_series (B := orderedProductChart pair A.chart)
    (by convert cutIso) (Mi.adjoint_mem cable) first
  have closed := R.currentCodeMapBank_traceFirstCharged A.isometry second
  have scaled := R.currentCodeMapBank_invNatSmul closed (Fintype.card_ne_zero (α := X))
  rw [transportedProjection_eq]
  exact scaled

end LabelPacketPassage

section FourLegs

variable {side : Bool} {J : Matrix (Fin 1 → Fin l ⊕ Fin r) I ℂ}

local notation "pair" => orderedProductChart J J
local notation "word" => neutralChannelWord side

/-- **A realisable map at four legs has its powers on finitely many lines** when the rays at the
boundary of four legs are finite. -/
theorem finitePowerRays_of_mem_bank (iso : Jᴴ * J = 1)
    (finite : (ResidueBoundaryGadget.rays R (operatorContour word word)).Finite)
    {M : Matrix (I × I) (I × I) ℂ} (placed : M ∈ R.currentCodeMapBank word word 0 0 pair pair) :
    FinitePowerRays M := by
  obtain ⟨G, s, live, table⟩ := placed
  exact G.finite_serialPowerRays_of_supportedRead P.field.complexEmbedding pair
    (by convert orderedProductChart_isometry J J iso iso) M (P.field.complexEmbedding s) ((map_ne_zero _).mpr live)
    table finite

/-- The transported projection of a realisable map has its powers on finitely many lines. -/
theorem LabelPacketPassage.finitePowerRays_transportedProjection [Nonempty X]
    {A : NativePacketCut R P.field.complexEmbedding u p X} (W : LabelPacketPassage A side J) (Mi : BankAdjointData R)
    (iso : Jᴴ * J = 1)
    (finite : (ResidueBoundaryGadget.rays R (operatorContour word word)).Finite)
    {Q : Matrix (I × I) (I × I) ℂ} (placed : Q ∈ R.currentCodeMapBank word word 0 0 pair pair) :
    FinitePowerRays
      (transportedProjection ((successiveCablePassage W.operator W.operator).submatrix Prod.swap Prod.swap) Q) :=
  finitePowerRays_of_mem_bank iso finite (W.transportedProjection_mem_bank Mi iso placed)

omit [Fintype I] [DecidableEq I] in
/-- Four quarter turns of the Choi reshuffle are the identity. -/
theorem adjacentChoiOperator_four (Θ : Matrix (I × I) (I × I) ℂ) :
    adjacentChoiOperator (adjacentChoiOperator (adjacentChoiOperator (adjacentChoiOperator Θ))) = Θ := by
  ext ⟨a, b⟩ ⟨c, d⟩
  rfl

omit [DecidableEq I] in
/-- **The map whose Choi operator is realisable is realisable**, for a label wire with real basis
vectors: three more quarter turns bring the Choi operator back to the map. -/
theorem mem_bank_of_adjacentChoi (real : ∀ x v, star (J x v) = J x v)
    {Θ Q' : Matrix (I × I) (I × I) ℂ} (choi : adjacentChoiOperator Θ = Q')
    (placed : Q' ∈ R.currentCodeMapBank word word 0 0 pair pair) :
    Θ ∈ R.currentCodeMapBank word word 0 0 pair pair := by
  rw [← adjacentChoiOperator_four Θ, choi]
  exact R.currentCodeMapBank_adjacentChoi J real (R.currentCodeMapBank_adjacentChoi J real
    (R.currentCodeMapBank_adjacentChoi J real placed))

end FourLegs

/-- **A positive rational multiple of a realisable map is realisable.** -/
theorem ratio_smul_mem_bank {a c : ℕ} {I' J' : Type} [Fintype I'] [Fintype J']
    {u : Fin a → Bool} {v : Fin c → Bool} {p : Fin a → R.PortCurrent} {q : Fin c → R.PortCurrent}
    {A : Matrix (Fin a → Fin l ⊕ Fin r) I' ℂ} {B : Matrix (Fin c → Fin l ⊕ Fin r) J' ℂ} {M : Matrix J' I' ℂ}
    (h : M ∈ R.currentCodeMapBank u v p q A B) {n d : ℕ} (hn : n ≠ 0) (hd : d ≠ 0) :
    ((n : ℂ) / (d : ℂ)) • M ∈ R.currentCodeMapBank u v p q A B := by
  obtain ⟨G, s, hs, table⟩ := h
  have cast (k : ℕ) (hk : k ≠ 0) : (k : P.field.K) ≠ 0 := by
    intro zero
    have e := congrArg P.field.complexEmbedding zero
    rw [map_natCast, map_zero] at e
    exact hk (by exact_mod_cast e)
  let t : P.field.K := (n : P.field.K) / (d : P.field.K)
  have tLive : t ≠ 0 := div_ne_zero (cast n hn) (cast d hd)
  have tRead : P.field.complexEmbedding t = (n : ℂ) / (d : ℂ) := by
    simp only [t, map_div₀, map_natCast]
  refine ⟨G, s * t⁻¹, mul_ne_zero hs (inv_ne_zero tLive), ?_⟩
  rw [table, ← tRead, Matrix.mul_smul, Matrix.smul_mul, smul_smul, map_mul, map_inv₀, mul_assoc,
    inv_mul_cancel₀ ((map_ne_zero _).mpr tLive), mul_one]

omit [DecidableEq I] in
/-- **The map whose Choi operator is realisable at four legs, and its multiple by `n / d`, are
realisable**, for a label wire with real basis vectors. -/
theorem choi_and_ratio_mem_bank {side : Bool} {J : Matrix (Fin 1 → Fin l ⊕ Fin r) I ℂ}
    (real : ∀ x v, star (J x v) = J x v) {Θ Q' : Matrix (I × I) (I × I) ℂ}
    (choi : adjacentChoiOperator Θ = Q')
    (placed : Q' ∈ R.currentCodeMapBank (neutralChannelWord side) (neutralChannelWord side) 0 0
      (orderedProductChart J J) (orderedProductChart J J))
    {n d : ℕ} (hn : n ≠ 0) (hd : d ≠ 0) :
    Θ ∈ R.currentCodeMapBank (neutralChannelWord side) (neutralChannelWord side) 0 0
        (orderedProductChart J J) (orderedProductChart J J) ∧
      ((n : ℂ) / (d : ℂ)) • Θ ∈ R.currentCodeMapBank (neutralChannelWord side) (neutralChannelWord side) 0 0
        (orderedProductChart J J) (orderedProductChart J J) :=
  have member := mem_bank_of_adjacentChoi real choi placed
  ⟨member, ratio_smul_mem_bank member hn hd⟩

end SymPlGH.TwoSorted
