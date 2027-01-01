module

public import SymPlGH.Problem.Native.NativeMarkedSourceOneWrap
public import SymPlGH.Problem.Native.NativeIdentityBankLabel
public import SymPlGH.Problem.CurrentTransportBankChart
public import SymPlGH.Problem.Checkerboard.CheckerboardIdentityCurrent
public import SymPlGH.Problem.Native.NativeBankPayments
public import SymPlGH.Problem.Native.NativeCurrentVacuumTransport
public import SymPlGH.Core.Checkerboard.CheckerboardMixedIdentityAnchor

/-!
# Genuine right identity currents at distinct sources

The right identity label supplies the same occupied code on each
source path. The two different source crossings give its original
left passage. Its marked vacuum and reflected cap use the original
bank chart and are transparent to the left strand.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeBankShoreData

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.TwoSorted.NativeBankShoreData
open scoped Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  {leftColour rightColour : I ↪ Fin l ⊕ Fin r} {embed : P.field.K →+* ℂ}
  {C : NativeUniformCodeModel R true rightColour embed}
  (DR : NativeBankShoreData C) (leftControl : CheckerboardEncoderControl R false leftColour embed)

local notation "Colour" => Fin l ⊕ Fin r
local notation "Atom" => Fin C.split.blockCount
local notation "site[" side "]" => (fun _ : Fin 1 => side)
local notation "word" => neutralChannelWord true
local notation "Sources" => PlacedCheckerboardSource (P := P) (I := I) R false true leftColour rightColour embed
local notation "J₀" => (emptyPacketChart : Matrix (Fin 0 → Colour) Unit ℂ)
local notation "E[" root "]" => (Matrix.of fun a (_ : Unit) => (Pi.single root 1 : Atom → ℂ) a)

private theorem appendZero {K : Type} [Zero K] (n m : ℕ) :
    Fin.append (0 : Fin n → K) (0 : Fin m → K) = 0 := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · exact Fin.append_left _ _ j
  · exact Fin.append_right _ _ j

/-- The common occupied cut for the right identity current at each source. -/
def rightIdentityCut : NativePacketCut R embed word 0 Atom where
  chart := C.physicalCarriedAtomChart DR.identityBankLabel.selected.representative DR.root
  isometry := by
    let M := DR.identityBankLabel.selected
    let K := physicalPinChart (physicalChannelNumbering rightColour)
    let J := C.carriedAtomProbeChart M.representative DR.root
    change (K * J)ᴴ * (K * J) = 1
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc Jᴴ, ← Matrix.mul_assoc Kᴴ K,
      physicalPinChart_isometry, Matrix.one_mul, C.carriedAtomProbeChart_isometry _ M.iso M.coiso]
  gauge := DR.labelGauge
  projector := DR.identityBankLabel.selected.projector
  projectorScale := DR.identityBankLabel.selected.projectorScale
  projectorRead := DR.identityBankLabel.selected.projectorRead

private def rightIdentityPassageOfReflected {side : Bool} {colour : I ↪ Colour}
    (T : Matrix (Atom × I) (I × Atom) ℂ) (blocks : CheckerboardBlockProjections T)
    (backward : MarkedRectangularOperator R (Fin.append word site[side]) (Fin.append site[side] word) 0 0)
    (s : P.field.Kˣ)
    (read : let H := physicalPinChart (singleHostNumbering colour)
      backward.table.map embed = embed (s : P.field.K) •
        (orderedProductChart H (rightIdentityCut DR).chart * Tᴴ *
          (orderedProductChart (rightIdentityCut DR).chart H)ᴴ)) :
    NativePacketPassage (rightIdentityCut DR) side colour where
  operator := T
  blocks := blocks
  placed := (backward.adjoint DR.control.mirror).castWordsAndCurrents rfl rfl
    (appendZero 1 2).symm (appendZero 2 1).symm
  scale := Units.map DR.control.conjugate.toMonoidHom s
  read := by
    rw [table_castWordsAndCurrents, backward.table_map_adjoint DR.control.mirror embed
      DR.control.edge DR.control.left DR.control.right, read, Matrix.conjTranspose_smul,
      ← DR.control.compatible]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rfl

include leftControl in
private theorem mixed_identity_blocks_and_vacuum (a b : PlacedCheckerboardSource (P := P) (I := I) R true false rightColour
    leftColour embed)
    (T : Matrix (Atom × I) (I × Atom) ℂ)
    (table : T = restrictProbePassage
      (C.carriedAtomProbeChart DR.identityBankLabel.selected.representative DR.root)
      (mixedProbePassage (checkerboardSourceCrossing a.matrix) (checkerboardSourceCrossing b.matrix))) :
    CheckerboardBlockProjections T ∧
      ∀ j i, passageBlock T j i * E[DR.root] = if j = i then E[DR.root] else 0 := by
  let M := DR.identityBankLabel.selected
  let J := C.carriedAtomProbeChart M.representative DR.root
  let F := leftKrausFactor M.representative (C.codeAtomMatrix.submatrix Prod.swap id)
  obtain ⟨lift,blocks,_⟩ := C.checkerboard_mixed_source_restriction DR.control a.hadamard b.hadamard
    DR.finiteHost F Nat.one_pos M.channel (C.carriedCurrent_absorption M.representative)
    J (C.carriedAtomProbeChart_isometry _ M.iso M.coiso _) (C.carriedCurrent_fullRank DR.root _ M.iso M.coiso).2
    a.placed b.placed leftControl.wire M.projector a.scale b.scale leftControl.wireScale M.projectorScale
    a.read b.read leftControl.table_map_wireProjection M.projectorRead
  have anchor (j i : I) := checkerboardCodeAnchor_mixedPassage a.hadamard b.hadamard J T
    (fun z y => by rw [table]; exact (lift z y).symm) j i
  let A := checkerboardCodeAnchor J
  let c := (C.codeAtomLength DR.root)⁻¹
  have live : c ≠ 0 := inv_ne_zero (C.atomChartLength_live DR.root)
  have entry (k : Atom) : A () k = if k = DR.root then c else 0 := by
    have qLive : (Fintype.card I : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [A, J, checkerboardCodeAnchor, checkerboardHostCounit, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply, one_mul,
      C.carriedCurrent_rowSum DR.root M.representative M.unit DR.line]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ qLive, one_mul]
  have marked (j i : I) : T (DR.root,j) (i,DR.root) = if j = i then 1 else 0 := by
    have h := congrArg (fun H : Matrix Unit Atom ℂ => H () DR.root) (anchor j i)
    change (A * passageBlock T j i) () DR.root = ((if j = i then A else 0) : Matrix Unit Atom ℂ) () DR.root at h
    rw [Matrix.mul_apply, Finset.sum_eq_single DR.root] at h
    · apply mul_left_cancel₀ live
      simpa only [entry, ite_true, Matrix.ite_apply, Matrix.zero_apply, mul_ite, mul_one, mul_zero,
        passageBlock, Matrix.submatrix_apply] using h
    · intro k _ away
      simp [entry, away]
    · simp
  have closed : CheckerboardBlockProjections T := table.symm ▸ blocks
  have forward := currentTransport_vacuum T DR.root DR.root closed.unitary.1 marked
  refine ⟨closed,?_⟩
  intro j i
  ext k ⟨⟩
  have h := congrArg (fun M : Matrix (Atom × I) I ℂ => M (k,j) i) forward
  have sourceEntry (x : I × Atom) :
      cornerRegisterEmbedding (F := ℂ) (sourceVacuum (X := I) DR.root) x i =
        if x = (i,DR.root) then 1 else 0 := rfl
  have targetEntry : cornerRegisterEmbedding (F := ℂ) (targetVacuum (X := I) DR.root) (k,j) i =
      if k = DR.root ∧ j = i then 1 else 0 := by
    change (if (k,j) = (DR.root,i) then (1 : ℂ) else 0) = _
    simp only [Prod.mk.injEq]
  rw [Matrix.mul_apply, Finset.sum_eq_single (i, DR.root)] at h
  · rw [sourceEntry, ite_eq_left rfl, mul_one, targetEntry] at h
    rw [Matrix.mul_apply, Finset.sum_eq_single DR.root]
    · rw [show E[DR.root] DR.root () = 1 from Pi.single_eq_same _ _, mul_one]
      change T (k,j) (i,DR.root) = _
      rw [h]
      by_cases same : j = i <;> simp [same, Pi.single_apply]
    · intro j _ away
      simp [Pi.single_eq_of_ne away]
    · simp
  · intro k _ away
    rw [sourceEntry, ite_eq_right away, mul_zero]
  · simp

omit [Nonempty I] in
private theorem right_identity_vacuum_read
    (G : MarkedRectangularOperator R Fin.elim0 word 0 0) (s : P.field.Kˣ)
    (unnormalized : ∀ y x, embed (G.table y x) = embed (s : P.field.K) *
      C.unnormalizedPhysicalAtomChart DR.identityBankLabel.selected.representative DR.root y DR.root) :
    G.table.map embed = (embed (s : P.field.K) * (DR.labelGauge : ℂ)) •
      ((rightIdentityCut DR).chart * E[DR.root] * J₀ᴴ) := by
  let J := (rightIdentityCut DR).chart
  let α := C.codeAtomLength DR.root
  have scaled : C.unnormalizedPhysicalAtomChart DR.identityBankLabel.selected.representative DR.root = α • J :=
    Matrix.mul_smul _ _ _
  ext y x
  have col : (J * E[DR.root]) y () = J y DR.root := by
    change (J *ᵥ (Pi.single DR.root 1 : Atom → ℂ)) y = _
    rw [Matrix.mulVec_single_one]
    rfl
  rw [Matrix.map_apply, unnormalized, scaled, Matrix.smul_apply, Matrix.smul_apply, Matrix.mul_apply,
    Fintype.sum_unique, col]
  change embed (s : P.field.K) * (α * J y DR.root) = (embed (s : P.field.K) * α) * (J y DR.root * star 1)
  rw [star_one, mul_one, mul_assoc]

private theorem identity_own_blocks :
    let J := C.carriedAtomProbeChart DR.identityBankLabel.selected.representative DR.root
    CheckerboardBlockProjections (checkerboardCurrentOppositePassage (Real.sqrt (Fintype.card I : ℝ) : ℂ) J) := by
  intro J
  let x := DR.identityBankLabel
  let M := x.selected
  let M₀ := Classical.choose DR.exists_identityBankPlacement
  let s : ℂ := Real.sqrt (Fintype.card I : ℝ)
  have pure : M₀.representative = 1 := Classical.choose_spec DR.exists_identityBankPlacement
  have same : M.occupiedRange = M₀.occupiedRange := ActualCurrentBank.selected_range x
  have fixed : C.split.codeAtom DR.root *ᵥ (1 : I → ℂ) = 1 :=
    (DR.line DR.root).trans (ite_eq_left rfl)
  obtain ⟨_,_,_,projector,_,_,_⟩ := M.chartChange_sameRange M₀ fixed same
  obtain ⟨p,atoms⟩ := C.carriedCurrent_atomPermutation_of_channel DR.control DR.finiteHost DR.root fixed M
  obtain ⟨rightIso,leftIso,range⟩ := C.carriedAtomProbeChart_sameLiftRange_of_components
    DR.root DR.finiteSite M.representative M.iso p atoms DR.classes DR.size DR.sizeLive DR.sizes DR.average
    M.componentPermutation M.components
  have square : star s * s = (Fintype.card I : ℂ) := by
    rw [show star s = s from Complex.conj_ofReal _]
    change (Real.sqrt (Fintype.card I : ℝ) : ℂ) * (Real.sqrt (Fintype.card I : ℝ) : ℂ) = _
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  refine checkerboardCurrentOppositePassage_blocks s J leftIso rightIso range (fun a b => ?_)
  let K := C.carriedAtomProbeChart (1 : Matrix I I ℂ) DR.root
  have gram : J * Jᴴ = K * Kᴴ := by
    rw [pure] at projector
    exact projector
  have norm : star (J (a,b)) ⬝ᵥ J (a,b) = star (K (a,b)) ⬝ᵥ K (a,b) := by
    have h := congrArg (fun M : Matrix (I × I) (I × I) ℂ => M (a,b) (a,b)) gram
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Pi.star_apply, mul_comm] using h
  change (star (J (a,b)) ⬝ᵥ J (a,b)) = 0 ∨ star s * s * (star (J (a,b)) ⬝ᵥ J (a,b)) = 1
  rw [norm, square]
  exact C.identityCurrent_rowNorm DR.root DR.line DR.typed DR.control.complete DR.finiteSite a b

include DR leftControl in
/-- Fix the right identity current for a named ordered pair of
original checkerboard sources. Its occupied chart is the original
identity bank chart for every pair; its left passage is the
restriction of the mixed cable of the two mirrored crossings and its
right passage is the own passage of the identity chart. -/
theorem exists_rightIdentitySourcePath {U : Type} (source : U → Sources) (a b : U) :
    ∃ T : (Σ A : NativeMarkedSourcePacket source a b word 0 Atom, NativeEndpointVacuum A),
      T.1.cut = DR.rightIdentityCut ∧
      T.1.left.operator = restrictProbePassage
        (C.carriedAtomProbeChart DR.identityBankLabel.selected.representative DR.root)
        (mixedProbePassage (checkerboardSourceCrossing ((source a).mirrorSource leftControl).matrix)
          (checkerboardSourceCrossing ((source b).mirrorSource leftControl).matrix)) ∧
      T.1.right.operator = checkerboardCurrentOppositePassage (Real.sqrt (Fintype.card I : ℝ) : ℂ)
        (C.carriedAtomProbeChart DR.identityBankLabel.selected.representative DR.root) := by
  let x := DR.identityBankLabel
  let M := x.selected
  let J := C.carriedAtomProbeChart M.representative DR.root
  let a' := (source a).mirrorSource leftControl
  let b' := (source b).mirrorSource leftControl
  let L := restrictProbePassage J (mixedProbePassage (checkerboardSourceCrossing a'.matrix)
    (checkerboardSourceCrossing b'.matrix))
  let V := checkerboardCurrentOppositePassage (Real.sqrt (Fintype.card I : ℝ) : ℂ) J
  let K := rightIdentityCut DR
  have fixed_line : C.split.codeAtom DR.root *ᵥ (1 : I → ℂ) = 1 :=
    (DR.line DR.root).trans (ite_eq_left rfl)
  obtain ⟨perm,atoms⟩ := C.carriedCurrent_atomPermutation_of_channel DR.control DR.finiteHost
    DR.root fixed_line M
  obtain ⟨old,oldChart,oldPass,cube⟩ := C.exists_bankCurrent_asOldPassage DR.control leftControl.complete
    DR.finiteHost DR.finiteSite DR.size DR.sizeLive DR.sizes DR.average M perm atoms a' b'
    leftControl.wire leftControl.wireScale leftControl.table_map_wireProjection
  change old.passage = Lᴴ at oldPass
  have leftRead := old.passageRead
  rw [oldChart, oldPass] at leftRead
  obtain ⟨G,e,ownRead⟩ := C.exists_markedBankOwnPassage DR.control M
  obtain ⟨leftBlocks,transparent⟩ := DR.mixed_identity_blocks_and_vacuum leftControl a' b' L rfl
  let left : NativePacketPassage K false leftColour := DR.rightIdentityPassageOfReflected L leftBlocks
    old.placed old.passageScale leftRead
  let right : NativePacketPassage K true rightColour := DR.rightIdentityPassageOfReflected V
    DR.identity_own_blocks G e ownRead
  have handed (f : Sources) : ((f.mirrorSource leftControl).mirrorSource DR.control).matrix = f.matrix :=
    Matrix.conjTranspose_conjTranspose f.matrix
  have originalCube : successiveCablePassage L V * (checkerboardSourceCrossing (source a).matrix ⊗ₖ
        (1 : Matrix Atom Atom ℂ)) = ((1 : Matrix Atom Atom ℂ) ⊗ₖ checkerboardSourceCrossing (source b).matrix) *
      successiveCablePassage V L := by
    change OldCarrierSourceCube old.passage V (checkerboardSourceCrossing (a'.mirrorSource DR.control).matrix)
      (checkerboardSourceCrossing (b'.mirrorSource DR.control).matrix) at cube
    rw [OldCarrierSourceCube, oldPass, Matrix.conjTranspose_conjTranspose, handed (source a), handed (source b)] at cube
    exact cube
  let packet : NativeMarkedSourcePacket source a b word 0 Atom := ⟨K,left,right,originalCube⟩
  obtain ⟨vac,s,vacRead⟩ := C.exists_markedBankVacuum DR.control DR.typed DR.line M
  let w := E[DR.root]
  have norm : wᴴ * w = 1 := by
    ext ⟨⟩ ⟨⟩
    rw [Matrix.one_apply_eq, Matrix.mul_apply, Finset.sum_eq_single DR.root]
    · simp [w]
    · intro j _ off
      simp [w, Pi.single_eq_of_ne off]
    · simp
  let z := Units.map DR.control.conjugate.toMonoidHom s * DR.atomSizeUnit
  have state := DR.right_identity_vacuum_read vac s vacRead
  have capRead : (vac.adjoint DR.control.mirror).table.map embed =
      (embed (z : P.field.K) * (K.gauge⁻¹ : ℂˣ)) • (J₀ * wᴴ * K.chartᴴ) := by
    have scalar : embed (z : P.field.K) * (K.gauge⁻¹ : ℂˣ) = star (embed (s : P.field.K) * (K.gauge : ℂ)) := by
      change embed (DR.control.conjugate (s : P.field.K) * (DR.atomSizeUnit : P.field.K)) *
        (↑(DR.labelGauge⁻¹) : ℂ) = star (embed (s : P.field.K) * (DR.labelGauge : ℂ))
      rw [map_mul, DR.control.compatible, ← DR.labelGauge_sq, Units.val_inv_eq_inv_val, mul_assoc _ (_ * _) _,
        mul_inv_cancel_right₀ DR.labelGauge.ne_zero, star_mul,
        show star (DR.labelGauge : ℂ) = (DR.labelGauge : ℂ) from Complex.conj_ofReal _]
      exact mul_comm _ _
    rw [vac.table_map_adjoint DR.control.mirror embed DR.control.edge DR.control.left DR.control.right,
      state, Matrix.conjTranspose_smul, scalar]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rfl
  exact ⟨⟨packet,⟨w,norm,vac,s,state,vac.adjoint DR.control.mirror,z,capRead,
    transparent⟩⟩,rfl,rfl,rfl⟩

/-- Use the same fixed identity label for every endpoint path. -/
def rightIdentitySourcePath {U : Type} (source : U → Sources) (a b : U) :
    Σ A : NativeMarkedSourcePacket source a b word 0 Atom, NativeEndpointVacuum A :=
  Classical.choose (DR.exists_rightIdentitySourcePath leftControl source a b)

/-- Changing the endpoints does not change the original bank chart. -/
theorem rightIdentitySourcePath_cut {U : Type} (source : U → Sources) (a b : U) :
    (DR.rightIdentitySourcePath leftControl source a b).1.cut = DR.rightIdentityCut :=
  (Classical.choose_spec (DR.exists_rightIdentitySourcePath leftControl source a b)).1

/-- The left passage of the right identity current on the path `a → b`: the restriction to the identity chart of
the mixed cable of the mirrored crossings at `a` and `b`. -/
theorem rightIdentitySourcePath_left {U : Type} (source : U → Sources) (a b : U) :
    (DR.rightIdentitySourcePath leftControl source a b).1.left.operator = restrictProbePassage
      (C.carriedAtomProbeChart DR.identityBankLabel.selected.representative DR.root)
      (mixedProbePassage (checkerboardSourceCrossing ((source a).mirrorSource leftControl).matrix)
        (checkerboardSourceCrossing ((source b).mirrorSource leftControl).matrix)) :=
  (Classical.choose_spec (DR.exists_rightIdentitySourcePath leftControl source a b)).2.1

/-- The right passage of the right identity current on every path: the own passage of the identity chart. -/
theorem rightIdentitySourcePath_right {U : Type} (source : U → Sources) (a b : U) :
    (DR.rightIdentitySourcePath leftControl source a b).1.right.operator =
      checkerboardCurrentOppositePassage (Real.sqrt (Fintype.card I : ℝ) : ℂ)
        (C.carriedAtomProbeChart DR.identityBankLabel.selected.representative DR.root) :=
  (Classical.choose_spec (DR.exists_rightIdentitySourcePath leftControl source a b)).2.2

end SymPlGH.TwoSorted.NativeBankShoreData
