module

public import SymPlGH.Problem.Native.NativeChargedWholeTransport
public import SymPlGH.Problem.NativePacket.NativePacketMate
public import SymPlGH.Problem.CurrentTransportBankChart
public import SymPlGH.Even.Direct.EntranceRechart
public import SymPlGH.Problem.Native.NativeOwnerBankChart

/-!
# Transport a bank current through a packet passage with port currents

A physical passage of a marked source packet, read from the right
through its genuine mirror, is an old word passage whose ports carry
the currents of the packet. The native twirl transports every current
of the bank of its shore to a current of the same bank, and the cable
of the passage and its inverse restrict to the two current charts
(Section 14). Recharting the packet by another orthonormal chart of the
same range (`NativePacketPassage.rechart`) gives the same statement in
the new coordinates.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.Core SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Kronecker


section OldWord

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {u : Fin n → Bool} {p : Fin n → R.PortCurrent}
  {X I : Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
  {side : Bool} {colour : I ↪ (Fin l ⊕ Fin r)}

/-- A physical passage of a packet, read from the right through its genuine mirror, is an old
word passage whose ports carry the currents of the packet (Section 14: the passage
`u : X ⊗ A → A ⊗ X`, the inverse of the packet passage). -/
def NativePacketPassage.chargedOldWord {A : NativePacketCut R embed u p X}
    (W : NativePacketPassage A side colour) (control : CheckerboardEncoderControl R side colour embed) :
    NativeChargedOldWordPassage R side colour embed u p X where
  chart := A.chart
  chartIso := A.isometry
  wire := A.projector
  wireScale := A.projectorScale
  wireRead := A.projectorRead
  passage := W.operatorᴴ
  iso := by rw [Matrix.conjTranspose_conjTranspose]; exact W.unitary.2
  coiso := by rw [Matrix.conjTranspose_conjTranspose]; exact W.unitary.1
  copyNatural := secondProbeExchange_adjoint_copyNatural W.operator W.unitary.1 W.unitary.2
    ((matrixPassNatural_copyProduct_iff W.operator).2 W.blocks.rowProduct) W.blocks.rowSum
  placed := W.placed.adjoint control.mirror
  passageScale := Units.map control.conjugate.toMonoidHom W.scale
  passageRead := by
    rw [W.placed.table_map_adjoint control.mirror embed control.edge control.left control.right, W.read,
      Matrix.conjTranspose_smul]
    change _ = embed (control.conjugate (W.scale : P.field.K)) • _
    rw [control.compatible]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

end OldWord

section Bank

variable {l r b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I X : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype X] [DecidableEq X] [Nonempty X]
  {side : Bool} {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ} {word : Fin b → Bool}
  {C : NativeUniformCodeModel R side colour embed}

local notation "Atom" => Fin C.split.blockCount
local notation "η" => (1 : I → ℂ)
local notation "Id" => (1 : Matrix X X ℂ)
local notation "cable[" A "]" => mixedProbePassage A (oppositeProbePassage A)

/-- **Transport of a bank current through a charged old word** (Section 14): every current
`M` of the bank of the shore is carried by the cable of the old word onto a current `N` of the same
bank; in the selected charts of the two bank entries, the cable and its inverse restrict to a unitary
`β`, which keeps the marked vacuum and intertwines the decoders. -/
theorem NativeBankShoreData.exists_chargedBankTransport (D : NativeBankShoreData C)
    (current : Fin b → R.PortCurrent)
    (old : NativeChargedOldWordPassage R side colour embed word current X) (M : D.Label) :
    ∃ (N : D.Label) (β : Matrix (Atom × X) (X × Atom) ℂ),
      let JM := C.carriedAtomProbeChart (ActualCurrentBank.selected M).representative D.root
      let JN := C.carriedAtomProbeChart (ActualCurrentBank.selected N).representative D.root
      cable[old.passage] * (Id ⊗ₖ JM) = (JN ⊗ₖ Id) * β ∧
      cable[old.passage]ᴴ * (JN ⊗ₖ Id) = (Id ⊗ₖ JM) * βᴴ ∧
      βᴴ * β = 1 ∧ β * βᴴ = 1 ∧
      β * cornerRegisterEmbedding (sourceVacuum (X := X) D.root) =
        cornerRegisterEmbedding (targetVacuum (X := X) D.root) ∧
      old.passage * (Id ⊗ₖ ((coordinateCopy (C := I))ᴴ * JM)) =
        (((coordinateCopy (C := I))ᴴ * JN) ⊗ₖ Id) * β := by
  let control := D.control
  let input := ActualCurrentBank.selected M
  let A := old.passage
  let J := old.chart
  let V := input.representative
  let rawScale := (control.wireScale : P.field.K)^2 * (old.passageScale : P.field.K) * (old.passageScale : P.field.K)
  have rawLive : rawScale ≠ 0 := mul_ne_zero (mul_ne_zero
    (pow_ne_zero _ control.wireScale.ne_zero) old.passageScale.ne_zero) old.passageScale.ne_zero
  obtain ⟨L,readL⟩ := exists_placedChargedOldCarrierCable colour control.complete J old.chartIso A current
    control.wire old.placed embed control.wireScale old.passageScale control.readWire old.passageRead
  have edge (x y) := embed.injective ((control.edge x y).trans (control.compatible _).symm)
  have left (i x) := embed.injective ((control.left i x).trans (control.compatible _).symm)
  have right (i x) := embed.injective ((control.right i x).trans (control.compatible _).symm)
  obtain ⟨barIso,barELive,barLLive,Lbar,Ebar,readEbar,readLbar⟩ :=
    exists_conjugatedChargedMixedProbeResources colour J old.chartIso A (oppositeProbePassage A)
      current L old.wire control.mirror embed control.conjugate control.compatible edge left right
      old.wireScale rawScale old.wireScale.ne_zero rawLive old.wireRead readL
  let S := secondProbeExchange A
  obtain ⟨sIso,sCoiso⟩ :=
    reindexPassage_unitary (Equiv.prodComm X I) (Equiv.prodComm I X) A old.iso old.coiso
  have proj := passageBlock_projection_of_copyNatural S sCoiso old.copyNatural
  have herm (z i : I) := (proj z i).1
  have idem (z i : I) := (proj z i).2
  have rows (z : I) : (∑ i, passageBlock S z i) = 1 := by
    simpa only [fun i => (idem z i).eq, ite_true] using passageBlock_rowResolution S sCoiso herm z z
  have columns := passageBlock_columnUnit S sIso herm rows
  obtain ⟨W,β,wIso,wCoiso,wUnit,_,outputChannel,⟨π,components⟩,
      ⟨Q,q,qLive,readQ⟩,slide,bIso,bCoiso,inverse,vacuum,decoder⟩ :=
    C.exists_nativeBasedCurrentTransportCharged D.root D.line D.typed control.complete D.finiteHost D.finiteSite
      V input.iso input.coiso input.unit input.channel D.classes D.size D.sizeLive D.sizes D.average
      input.componentPermutation input.components A old.iso old.coiso herm idem rows columns old.copyNatural
      (J.map (starRingEnd ℂ)) barIso (-current) Ebar Lbar control.mirror control.conjugate control.compatible
      control.edge control.left control.right (control.conjugate (old.wireScale : P.field.K))
      (control.conjugate rawScale) barELive barLLive readEbar readLbar
  let output : NativeBasedCurrentPlacement C D.root D.classes :=
    ⟨W,wIso,wCoiso,wUnit,π,components,outputChannel,Q,Units.mk0 q qLive,readQ⟩
  let N := ActualCurrentBank.label output
  let target := ActualCurrentBank.selected N
  have marked : C.split.codeAtom D.root *ᵥ η = η := (D.line D.root).trans (ite_eq_left rfl)
  obtain ⟨chart,uIso,uCoiso,_,_,_,_⟩ :=
    output.chartChange_sameRange target marked (ActualCurrentBank.selected_range N).symm
  let prior := C.carriedAtomProbeChart W D.root
  let K := C.carriedAtomProbeChart target.representative D.root
  let U := Kᴴ * prior
  change K * U = prior at chart
  change Uᴴ * U = 1 at uIso
  change U * Uᴴ = 1 at uCoiso
  let Qm := U ⊗ₖ Id
  have lift : (K ⊗ₖ Id) * Qm = prior ⊗ₖ Id := by
    first | rw [show Qm = U ⊗ₖ Id from rfl, ← Matrix.mul_kronecker_mul, chart, Matrix.mul_one] | (rw [show Qm = U ⊗ₖ Id from rfl, ← Matrix.mul_kronecker_mul, chart]; dsimp only; rw [Matrix.mul_one])
  have qIso : Qmᴴ * Qm = 1 := by
    rw [show Qm = U ⊗ₖ Id from rfl, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, uIso, Matrix.one_mul, Matrix.one_kronecker_one]
  have qCoiso : Qm * Qmᴴ = 1 := by
    rw [show Qm = U ⊗ₖ Id from rfl, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, uCoiso, Matrix.one_mul, Matrix.one_kronecker_one]
  have priorK : prior ⊗ₖ Id = (K ⊗ₖ Id) * Qm := lift.symm
  have kBack : K ⊗ₖ Id = (prior ⊗ₖ Id) * Qmᴴ := by
    rw [priorK, Matrix.mul_assoc, qCoiso, Matrix.mul_one]
  have rootCol (a : Atom) : U a D.root = if a = D.root then 1 else 0 := by
    obtain ⟨_,_,_,_,diag,fixed,_⟩ :=
      output.chartChange_sameRange target marked (ActualCurrentBank.selected_range N).symm
    by_cases eq : a = D.root
    · subst a
      simpa only [ite_true] using fixed
    · exact (diag a D.root eq).trans (ite_eq_right eq).symm
  refine ⟨N, Qm * β, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change cable[A] * (Id ⊗ₖ C.carriedAtomProbeChart V D.root) = (K ⊗ₖ Id) * (Qm * β)
    rw [← Matrix.mul_assoc, lift]
    exact slide
  · change cable[A]ᴴ * (K ⊗ₖ Id) = (Id ⊗ₖ C.carriedAtomProbeChart V D.root) * (Qm * β)ᴴ
    rw [kBack, ← Matrix.mul_assoc, inverse, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qmᴴ, qIso, Matrix.one_mul, bIso]
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc Qm, ← Matrix.mul_assoc β, bCoiso, Matrix.one_mul, qCoiso]
  · have mark : Qm * cornerRegisterEmbedding (targetVacuum (X := X) D.root) =
        cornerRegisterEmbedding (targetVacuum (X := X) D.root) := by
      ext ⟨a,d⟩ x
      change (∑ p : Atom × X, Qm (a,d) p * (if p = (D.root,x) then 1 else 0)) =
        (if (a,d) = (D.root,x) then 1 else 0)
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      change U a D.root * (Id) d x = _
      rw [rootCol, Matrix.one_apply]
      by_cases eq : a = D.root <;> simp [eq]
    let inputVacuum : Matrix (X × Atom) X ℂ := cornerRegisterEmbedding (sourceVacuum (X := X) D.root)
    let outputVacuum : Matrix (Atom × X) X ℂ := cornerRegisterEmbedding (targetVacuum (X := X) D.root)
    have through : β * inputVacuum = outputVacuum := vacuum
    change (Qm * β) * inputVacuum = outputVacuum
    calc
      (Qm * β) * inputVacuum = Qm * (β * inputVacuum) := Matrix.mul_assoc Qm β inputVacuum
      _ = Qm * outputVacuum := congrArg (Qm * ·) through
      _ = outputVacuum := mark
  · have decLift : (((coordinateCopy (C := I))ᴴ * K) ⊗ₖ Id) * Qm = ((coordinateCopy (C := I))ᴴ * prior) ⊗ₖ Id := by
      first | rw [show Qm = U ⊗ₖ Id from rfl, ← Matrix.mul_kronecker_mul, Matrix.mul_assoc, chart, Matrix.mul_one] | (rw [show Qm = U ⊗ₖ Id from rfl, ← Matrix.mul_kronecker_mul, Matrix.mul_assoc, chart]; dsimp only; rw [Matrix.mul_one])
    change A * (Id ⊗ₖ ((coordinateCopy (C := I))ᴴ * C.carriedAtomProbeChart V D.root)) =
      (((coordinateCopy (C := I))ᴴ * K) ⊗ₖ Id) * (Qm * β)
    rw [← Matrix.mul_assoc, decLift]
    exact decoder

end Bank

end SymPlGH.TwoSorted
