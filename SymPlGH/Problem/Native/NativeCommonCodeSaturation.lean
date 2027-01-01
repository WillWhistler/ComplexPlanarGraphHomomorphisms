module

public import SymPlGH.Problem.NativeField.NativeFieldExpectation
public import SymPlGH.Problem.Native.NativeSaturatedReader

/-!
# Saturating a native channel by the common expectation

Compose the field channel after the common expectation. Its
initial return is that expectation. The final return is another
native anchored expectation with the same trace, so minimum
rank makes the two projections equal.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeUniformCodeModel

open SymPlGH
open SymPlGH.ChannelProjection (entries)
open scoped Matrix Classical ComplexOrder

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I : Type} [Fintype I] [DecidableEq I] {side : Bool}
  {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  (C : NativeUniformCodeModel R side colour embed)

local notation "hostWord[" s "]" => MarkedRectangularOperator.neutralChannelWord s

omit [DecidableEq I] in
private theorem eq_of_hermitianProj_absorbs_equalTrace
    (E F : Matrix (I×I) (I×I) ℂ)
    (eh : E.IsHermitian) (fh : F.IsHermitian) (ep : IsIdempotentElem E) (fp : IsIdempotentElem F)
    (EF : E*F = E) (FE : F*E = E) (trace : E.trace = F.trace) : E = F := by
  have gram : (F-E)ᴴ * (F-E) = F-E := by
    rw [Matrix.conjTranspose_sub,show Fᴴ=F from fh,show Eᴴ=E from eh,
      Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,fp.eq,ep.eq,EF,FE,sub_self,sub_zero]
  have psd : (F-E).PosSemidef := gram ▸ Matrix.posSemidef_conjTranspose_mul_self _
  have zero : (F-E).trace = 0 := by rw [Matrix.trace_sub,trace,sub_self]
  exact (sub_eq_zero.mp (psd.trace_eq_zero_iff.mp zero)).symm

/-- After composition with the common expectation, the native
channel and its mate both return to the common fixed algebra. -/
theorem common_code_saturation
    (complete : ∀ x, shoreSide x = side → x ∈ Set.range colour)
    (inhabited : Nonempty I)
    (finite : (ResidueBoundaryGadget.rays R (operatorContour hostWord[side] hostWord[side])).Finite)
    {T : Matrix (I×I) (I×I) ℂ}
    (native : NativeAnchoredChannel R hostWord[side] (physicalChannelNumbering colour) embed T)
    (mate : NativeAnchoredChannel R hostWord[side] (physicalChannelNumbering colour) embed Tᴴ) :
    let S := T*C.expectation
    NativeAnchoredChannel R hostWord[side] (physicalChannelNumbering colour) embed S ∧
      NativeAnchoredChannel R hostWord[side] (physicalChannelNumbering colour) embed Sᴴ ∧
      Sᴴ*S = C.expectation ∧ S*Sᴴ = C.expectation := by
  let e := C.expectation
  let S := T*e
  let covers := physicalChannelNumbering_complete colour complete
  have eh : eᴴ=e := C.member.2.1
  have ei : e*e=e := C.member.2.2.eq
  have source := NativeAnchoredChannel.initial_expectation covers inhabited finite native mate
  have retained : (Tᴴ*T)*e = e := (C.common _ source).2
  have fixed : S*e=S := by rw [show S = T*e from rfl,Matrix.mul_assoc,ei]
  have actual : NativeAnchoredChannel R hostWord[side] (physicalChannelNumbering colour) embed S :=
    NativeAnchoredChannel.series covers C.member.1 native
  have paired : Sᴴ = e*Tᴴ := by simp only [S,Matrix.conjTranspose_mul,eh]
  have adjoint : NativeAnchoredChannel R hostWord[side] (physicalChannelNumbering colour) embed Sᴴ := by
    rw [paired]
    exact NativeAnchoredChannel.series covers mate C.member.1
  have initial : Sᴴ*S=e := by
    calc
      _ = e * ((Tᴴ*T) * e) := by rw [paired]; simp only [S,Matrix.mul_assoc]
      _ = _ := by rw [retained,ei]
  let F := S*Sᴴ
  have fh : F.IsHermitian := Matrix.isHermitian_mul_conjTranspose_self _
  have fi : IsIdempotentElem F := by
    change (S*Sᴴ)*(S*Sᴴ) = S*Sᴴ
    calc
      _ = (S*(Sᴴ*S))*Sᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [initial,fixed]
  have member : F ∈ NativeAnchoredChannel.expectationFamily R hostWord[side]
      (physicalChannelNumbering colour) embed :=
    ⟨NativeAnchoredChannel.series covers adjoint actual,fh,fi⟩
  have EFin := C.common F member
  have traceEq : e.trace = F.trace := by
    rw [← initial,show F=S*Sᴴ from rfl,Matrix.trace_mul_comm Sᴴ S]
  exact ⟨actual,adjoint,initial,
    (eq_of_hermitianProj_absorbs_equalTrace e F eh fh C.member.2.2 fi EFin.1 EFin.2 traceEq).symm⟩

end SymPlGH.TwoSorted.NativeUniformCodeModel
