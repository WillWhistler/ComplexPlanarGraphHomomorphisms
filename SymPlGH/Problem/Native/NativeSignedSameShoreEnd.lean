module

public import SymPlGH.Problem.Native.NativeCodePowerPassage
public import SymPlGH.Problem.NativePacket.NativePacketAdjoint
public import SymPlGH.Problem.NativePacket.NativePacketHostPayments
public import SymPlGH.Problem.Native.NativeMatrixReaderNaturality
public import SymPlGH.Core.MixedProbeProjectedPoint

/-!
# The original same-shore matrix host through a signed packet

Two occurrences of the physical shore pass the same occupied
packet. The genuine adjoint moves the resulting matrix host
through that signed word and keeps the original field factor.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativePacketPassage

open SymPlGH CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator Matrix
open SymPlGH.ChannelProjection (entries)
open scoped Matrix Kronecker

variable {l r b : ℕ} {P : Presentation l r} {R : ResiduePalette P} {emb : P.field.K →+* ℂ}
  {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  {side : Bool} {colour : I ↪ Fin l ⊕ Fin r} {word : Fin b → Bool} {p : Fin b → R.PortCurrent}
  {A : NativePacketCut R emb word p X} (W : NativePacketPassage A side colour)
  (control : CheckerboardEncoderControl R side colour emb)

local notation "H" => control.hostPacketCut

/-- The order of the two sites is the order of the original host. -/
def sameShoreEnd : Matrix ((I × I) × X) (X × (I × I)) ℂ :=
  (successiveCablePassage W.operator W.operator)ᴴ

/-- The two original forward passages and the original wire
pay the same-shore host passage and its genuine adjoint. -/
def sameShoreEndPaid : (A.tensor ((H).tensor H)).PaidMap (((H).tensor H).tensor A) W.sameShoreEnd := by
  let pass := W.paid control
  let combined := pass.referenceThroughBundle pass
  have pay : (((H).tensor H).tensor A).gauge = (A.tensor ((H).tensor H)).gauge := by
    change (1*1)*A.gauge = A.gauge*(1*1)
    simp
  have ratio : emb (1 : P.field.K) =
      star ((((A.tensor ((H).tensor H)).gauge / (((H).tensor H).tensor A).gauge : ℂˣ)) : ℂ) *
        ((((A.tensor ((H).tensor H)).gauge / (((H).tensor H).tensor A).gauge : ℂˣ)) : ℂ) := by
    rw [pay]
    simp
  have body := combined.adjointOfGauge control.mirror control.conjugate control.compatible
    control.edge control.left control.right 1 ratio
  refine ⟨body.placed,body.scale,body.read.trans ?_⟩
  exact congrArg (fun m => (A.tensor ((H).tensor H)).multiplier (((H).tensor H).tensor A) body.scale •
    ((((H).tensor H).tensor A).chart * mᴴ * (A.tensor ((H).tensor H)).chartᴴ))
    (referenceBundlePass_eq W.operator W.operator)

/-- The second rail has adjoint site blocks on the actual
original signed packet basis. -/
def sameShoreCompanion : Matrix (I × X) (X × I) ℂ :=
  (secondProbeExchange W.operator).map (starRingEnd ℂ)

/-- The adjoint of a passage block of the same-shore companion is the corresponding passage block
    of the adjoint operator. -/
theorem sameShoreCompanion_adjointBlock (j i : X) :
    (passageBlock W.sameShoreCompanion j i)ᴴ = passageBlock W.operatorᴴ j i := by
  ext y x
  change star (star (W.operator (j,x) (y,i))) = star (W.operator (i,x) (y,j))
  rw [star_star]
  exact (congrArg (fun M : Matrix X X ℂ => M j i) (W.blocks.hermitian x y)).symm

/-- The same-shore end is the mixed probe passage of the adjoint operator and the companion. -/
theorem sameShoreEnd_eq_mixed :
    W.sameShoreEnd = mixedProbePassage W.operatorᴴ W.sameShoreCompanion := by
  have turn : oppositeProbePassage W.sameShoreCompanion = W.operatorᴴ := by
    ext ⟨j,x⟩ ⟨y,i⟩
    rfl
  rw [mixedProbePassage,turn,Matrix.conjTranspose_conjTranspose,sameShoreEnd]

/-- The same-shore companion is unitary. -/
theorem sameShoreCompanion_unitary :
    W.sameShoreCompanionᴴ * W.sameShoreCompanion = 1 ∧ W.sameShoreCompanion * W.sameShoreCompanionᴴ = 1 := by
  let U := secondProbeExchange W.operator
  have uIso : Uᴴ * U = 1 := by
    unfold U secondProbeExchange
    rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,W.unitary.1,Matrix.submatrix_one_equiv]
  have uCoiso : U * Uᴴ = 1 := by
    unfold U secondProbeExchange
    rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,W.unitary.2,Matrix.submatrix_one_equiv]
  have hAdj : (U.map (starRingEnd ℂ))ᴴ = Uᴴ.map (starRingEnd ℂ) := by ext x y; rfl
  change (U.map (starRingEnd ℂ))ᴴ * U.map (starRingEnd ℂ) = 1 ∧
    U.map (starRingEnd ℂ) * (U.map (starRingEnd ℂ))ᴴ = 1
  rw [hAdj,← Matrix.map_mul,← Matrix.map_mul,uIso,uCoiso]
  simp only [Matrix.map_one, map_zero, map_one, and_self]

/-- The same-shore end is unitary. -/
theorem sameShoreEnd_unitary :
    W.sameShoreEndᴴ * W.sameShoreEnd = 1 ∧ W.sameShoreEnd * W.sameShoreEndᴴ = 1 := by
  rw [sameShoreEnd,Matrix.conjTranspose_conjTranspose]
  have pair := successiveCablePassage_unitary W.operator W.operator W.unitary.1 W.unitary.2 W.unitary.1 W.unitary.2
  exact ⟨pair.2,pair.1⟩

/-- The physical site unit passes the first rail of the matrix host. -/
theorem sameShoreEnd_firstUnit (j i : X) :
    passageBlock W.operatorᴴ j i *ᵥ (1 : I → ℂ) = if j = i then 1 else 0 := by
  funext a
  change (∑ k : I, star (W.operator (i,k) (a,j)) * 1) =
    (if j = i then (1 : I → ℂ) else 0) a
  have read := congrArg (fun M : Matrix X X ℂ => M i j) (W.blocks.columnSum a)
  simp only [Matrix.sum_apply,passageBlock] at read
  rw [show (∑ k : I, star (W.operator (i,k) (a,j)) * 1) =
    star (∑ k : I, W.operator (i,k) (a,j)) by simp only [mul_one,star_sum],read]
  by_cases same : j = i
  · subst j
    simp
  · simp [same,Ne.symm same]

/-- The same physical unit passes the independent companion rail. -/
theorem sameShoreEnd_companionUnit (j i : X) :
    passageBlock W.sameShoreCompanion j i *ᵥ (1 : I → ℂ) = if j = i then 1 else 0 := by
  funext a
  change (∑ k : I, star (W.operator (j,a) (k,i)) * 1) =
    (if j = i then (1 : I → ℂ) else 0) a
  have read := congrArg (fun M : Matrix X X ℂ => M j i) (W.blocks.rowSum a)
  simp only [Matrix.sum_apply,passageBlock] at read
  rw [show (∑ k : I, star (W.operator (j,a) (k,i)) * 1) =
    star (∑ k : I, W.operator (j,a) (k,i)) by simp only [mul_one,star_sum],read]
  by_cases same : j = i <;> simp [same,Matrix.one_apply]

/-- The identity of the physical matrix host is transparent. -/
theorem sameShoreEnd_block_identity (j i : X) :
    passageBlock W.sameShoreEnd j i *ᵥ entries (1 : Matrix I I ℂ) =
      if j = i then entries (1 : Matrix I I ℂ) else 0 := by
  rw [W.sameShoreEnd_eq_mixed,mixedProbePassage_block_mulVec,mixedProbeBlock_apply]
  funext ⟨u,v⟩
  let C := W.sameShoreCompanion
  let L := W.operatorᴴ
  have cell (k : X) (m : I) : star (C (m,k) (i,u)) = L (u,k) (i,m) :=
    congrArg (fun M : Matrix I I ℂ => M u m) (W.sameShoreCompanion_adjointBlock k i)
  simp only [entries, Matrix.sum_apply, Matrix.mul_one]
  calc
    _ = (Cᴴ * C) (i,u) (j,v) := by
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply, passageBlock]
      rw [Finset.sum_comm (s := (Finset.univ : Finset I)) (t := (Finset.univ : Finset X))]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => by rw [cell]; rfl
    _ = _ := by
      rw [show Cᴴ * C = 1 from W.sameShoreCompanion_unitary.1]
      by_cases same : j = i
      · subst j
        simp [entries,Matrix.one_apply]
      · simp [same,Ne.symm same]

/-- Closing the two original middle rails composes matrices
in the same order as the original shore host product. -/
theorem sameShoreEnd_product :
    W.sameShoreEnd * ((1 : Matrix X X ℂ) ⊗ₖ (matrixHostProductMatrix : Matrix (I × I) ((I × I) × (I × I)) ℂ)) =
      ((matrixHostProductMatrix : Matrix (I × I) ((I × I) × (I × I)) ℂ) ⊗ₖ (1 : Matrix X X ℂ)) *
        successiveCarrierPassage W.sameShoreEnd W.sameShoreEnd := by
  rw [W.sameShoreEnd_eq_mixed]
  apply matrixHostProduct_naturalOf_middleCompanion W.operatorᴴ W.sameShoreCompanion
    W.operatorᴴ W.sameShoreCompanion
  intro k m
  ext u v
  let C := W.sameShoreCompanion
  let L := W.operatorᴴ
  have cell (j : X) (i : I) : star (C (v,m) (j,i)) = L (i,m) (j,v) :=
    congrArg (fun M : Matrix I I ℂ => M i v) (W.sameShoreCompanion_adjointBlock m j)
  calc
    _ = (C * Cᴴ) (u,k) (v,m) := by
      simp only [Matrix.sum_apply,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.conjTranspose_apply,passageBlock]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [cell]; rfl
    _ = _ := by
      rw [show C * Cᴴ = 1 from W.sameShoreCompanion_unitary.2]
      by_cases same : k = m <;> simp [same,Matrix.one_apply]

end SymPlGH.TwoSorted.NativePacketPassage
