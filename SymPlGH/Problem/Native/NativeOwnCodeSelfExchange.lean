module

public import SymPlGH.Problem.Native.NativeCoherentProbeExchange
public import SymPlGH.Problem.Native.NativeAtomReaderCoordinates
public import SymPlGH.Problem.Native.NativeReferenceResidual
public import SymPlGH.Problem.Native.NativeAdjointCodeExchange

/-!
# The self exchange of the original maximal code

The original own probe's vacuum row and matched atom column
identify its self cable on each copied diagonal vector. Its
placed adjoint has the same diagonal and both unit flips,
so the cofacial rigidity proof gives the involution.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.CopyPartition
open SymPlGH.ChannelProjection (entries)
open SymPlGH.TwoSorted.MarkedRectangularOperator Matrix
open scoped Classical Matrix

namespace NativeProbeExchange

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {emb : P.field.K →+* ℂ}
  {I C : Type} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C] [Nonempty C]
  {side : Bool} {colour : I ↪ Fin l ⊕ Fin r}
  {u : Fin n → Bool} {J : Matrix (Fin n → Fin l ⊕ Fin r) C ℂ}
  (V : NativeProbePlacement R colour emb side u J)
  (X : NativeProbeExchange R emb u u J J)
  (control : CheckerboardEncoderControl R side colour emb)

local notation "Delta" => (coordinateCopy (C := C))

include V control in
set_option maxRecDepth 1800 in
/-- The paid self passage and its adjoint have the same
cofacial diagonal anchors, hence are the same exchange. -/
theorem selfExchange_of_copiedDiagonal
    (fixed : X.exchangeᴴ * Delta = Delta)
    (finite : (ResidueBoundaryGadget.rays R (operatorContour (Fin.append u u) (Fin.append u u))).Finite) :
    X.exchangeᴴ = X.exchange ∧ X.exchange * X.exchange = 1 ∧ X.exchange * Delta = Delta := by
  have diagonal : X.exchange * Delta = Delta := by
    have keep := congrArg (X.exchange * ·) fixed
    rw [← Matrix.mul_assoc,X.coiso,Matrix.one_mul] at keep
    exact keep.symm
  have column (c : C) : (Delta).col c = Pi.single (c,c) (1 : ℂ) := by
    funext p
    simp [coordinateCopy,Matrix.col_apply,Pi.single_apply]
  have anchors (d : C) : X.exchange *ᵥ Pi.single (d,d) 1 =
      (X.adjoint control).exchange *ᵥ Pi.single (d,d) 1 := by
    rw [X.adjoint_exchange,← column,← Matrix.col_mul_eq_mulVec_col,← Matrix.col_mul_eq_mulVec_col,
      diagonal,fixed]
  have same := (X.eq_of_cofacialPlacedAnchors (X.adjoint control) V.chartIso V.chartIso
    V.reversedWord V.chartDual V.copy V.copyScale V.copyLive V.copyRead
    control.mirror control.conjugate control.compatible control.edge control.left control.right
    finite id anchors).1
  have self : X.exchangeᴴ = X.exchange := same.symm
  exact ⟨self,by simpa only [self] using X.coiso,diagonal⟩

end NativeProbeExchange

namespace NativeUniformCodeModel

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {emb : P.field.K →+* ℂ}
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  {side : Bool} {colour : I ↪ Fin l ⊕ Fin r}
  (C : NativeUniformCodeModel R side colour emb)
  (root : Fin C.split.blockCount)

local notation "Atom" => Fin C.split.blockCount
local notation "host" => neutralChannelWord side
local notation "J" => C.physicalCodeAtomProbeChart root
local notation "B" => C.codeAtomProbeChart root

variable (V : NativeProbePlacement R colour emb side (neutralChannelWord side)
    (C.physicalCodeAtomProbeChart root))
  (control : CheckerboardEncoderControl R side colour emb)

local notation "ProbeBlock" => passageBlock V.passage
local notation "atomProj" => C.split.codeAtom

omit [Nonempty I] in
private theorem matched_vacuum_block
    (vacuumRead : ∀ a, ProbeBlock root a = atomProj a)
    (vacuumFilter : ∀ g a, ProbeBlock g a * atomProj a = if g = root then atomProj a else 0)
    (a b : Atom) :
    passageBlock V.matrixPassage b a *ᵥ entries (atomProj a) = if b = a then entries (atomProj a) else 0 := by
  change passageBlock (mixedProbePassage V.passage V.passage) b a *ᵥ entries (atomProj a) = _
  rw [mixedProbePassage_block_mulVec,mixedProbeBlock_apply]
  simp only [vacuumFilter,ite_mul,zero_mul,Finset.sum_ite_eq, Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [vacuumRead,C.split.codeAtom_mul]
  by_cases same : b = a
  · subst b; simp
  · simp only [same,Ne.symm same,ite_false]
    rfl

omit [Nonempty I] in
private theorem selfCable_diagonalColumn
    (E : Matrix (Atom × Atom) (Atom × Atom) ℂ)
    (slide : ∀ b a, passageBlock V.matrixPassage b a * B = B * passageBlock E b a)
    (matched : ∀ a b, passageBlock V.matrixPassage b a *ᵥ entries (atomProj a) =
      if b = a then entries (atomProj a) else 0)
    (a b : Atom) :
    passageBlock E b a *ᵥ Pi.single a 1 = if b = a then (Pi.single a 1 : Atom → ℂ) else 0 := by
  let v : Atom → ℂ := Pi.single a 1
  let w := if b = a then v else 0
  have state : entries (atomProj a) = C.codeAtomLength root • (B *ᵥ v) := by
    rw [show v = Pi.single a 1 from rfl,Matrix.mulVec_single_one]
    exact C.codeAtomProbeChart_scaled root a
  have newTarget : (if b = a then entries (atomProj a) else 0) = C.codeAtomLength root • (B *ᵥ w) := by
    by_cases same : b = a <;> simp only [w,same,ite_true,ite_false,Matrix.mulVec_zero,smul_zero,state]
  have h : C.codeAtomLength root • (B *ᵥ (passageBlock E b a *ᵥ v)) =
      C.codeAtomLength root • (B *ᵥ w) := by
    calc
      _ = passageBlock V.matrixPassage b a *ᵥ entries (atomProj a) := by
        rw [state,Matrix.mulVec_smul,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,slide]
      _ = _ := (matched a b).trans newTarget
  have clear := (smul_right_injective (M := (I × I) → ℂ) (C.atomChartLength_live root)) h
  have both := congrArg (Bᴴ *ᵥ ·) clear
  simpa only [Matrix.mulVec_mulVec,← Matrix.mul_assoc,C.codeAtomProbeChart_isometry root,
    Matrix.one_mul,Matrix.one_mulVec] using both

omit [Nonempty I] in
private theorem selfCable_copiedDiagonal
    (E : Matrix (Atom × Atom) (Atom × Atom) ℂ)
    (col : ∀ a b, passageBlock E b a *ᵥ Pi.single a 1 =
      if b = a then (Pi.single a 1 : Atom → ℂ) else 0) :
    E * coordinateCopy (C := Atom) = coordinateCopy := by
  ext ⟨z,b⟩ a
  have read := congrFun (col a b) z
  rw [Matrix.mulVec_single_one] at read
  change E (z,b) (a,a) = (if b = a then Pi.single a 1 else (0 : Atom → ℂ)) z at read
  rw [Matrix.mul_apply]
  simp only [coordinateCopy,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq, Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  by_cases same : b = a <;> simpa [same,Pi.single_apply] using read

include control in
set_option maxRecDepth 1850 in
/-- The two matched original atom reads identify the copied
diagonal of the exact self cable at the original probe. -/
theorem exists_paidOwnCodeSelfExchange
    (vacuumRead : ∀ a, ProbeBlock root a = atomProj a)
    (vacuumFilter : ∀ g a, ProbeBlock g a * atomProj a = if g = root then atomProj a else 0)
    (finiteHost : (ResidueBoundaryGadget.rays R (operatorContour host host)).Finite)
    (finiteSelf : (ResidueBoundaryGadget.rays R (operatorContour (Fin.append host host)
        (Fin.append host host))).Finite) :
    ∃ X : NativeProbeExchange R emb host host J J,
      X.exchangeᴴ = restrictProbePassage B V.matrixPassage ∧
      X.exchangeᴴ = X.exchange ∧ X.exchange * X.exchange = 1 ∧
      X.exchange * coordinateCopy (C := Atom) = coordinateCopy := by
  let _ : Nonempty Atom := ⟨root⟩
  obtain ⟨X,exchange,slide⟩ := C.exists_nativeCoherentProbeExchange control.complete finiteHost
    root V control.wire control.wireScale control.wireScale.ne_zero control.readWire
    control.mirror control.conjugate control.compatible
    (fun x y => emb.injective ((control.edge x y).trans (control.compatible _).symm))
    (fun m x => emb.injective ((control.left m x).trans (control.compatible _).symm))
    (fun m x => emb.injective ((control.right m x).trans (control.compatible _).symm))
  have copied := C.selfCable_copiedDiagonal X.exchangeᴴ
    (C.selfCable_diagonalColumn root V X.exchangeᴴ slide (C.matched_vacuum_block root V vacuumRead vacuumFilter))
  exact ⟨X,exchange,X.selfExchange_of_copiedDiagonal V control copied finiteSelf⟩

end NativeUniformCodeModel
end SymPlGH.TwoSorted
