module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuPrimitiveTensorRealization
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuSignedAffineTensor
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPProductTypeRawValue
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuH2MChartClass
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuHadamardRightResources

/-!
# Chart parity in the Cai–Fu Hadamard basis

A bordered matchgate chart has one support parity. The right
Hadamard transform is a nonzero scalar multiple of the full
Hadamard sum, so chart parity yields the parity premise used in
Proposition 7.12.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Core.CaiFu
open SymPlGH.Core.Gaussian
open scoped Classical BigOperators Matrix

private theorem caiFuHadamardEntry_symm
    {F : Type} [Field F] (a b : Fin 2) :
    (booleanHadamardEntry a b : F) =
      booleanHadamardEntry b a := by
  fin_cases a <;> fin_cases b <;>
    simp [booleanHadamardEntry]

/-- The right Hadamard transform is the full transform times one
nonzero constant per port. -/
theorem caiFuRightHadamard_eq_scaledFull
    (P : Presentation 2)
    (sig : SymPlGH.Statement.Signature P.K 2)
    (output : Fin sig.arity → Fin 2) :
    (Holographic.rightSignature
      (caiFuHadamardMatrix (F := P.K)) sig).table output =
      ((2 : P.K)⁻¹) ^ sig.arity *
        caiFuFullHadamard sig.table output := by
  letI : CharZero P.K := algebraRat.charZero P.K
  simp only [Holographic.rightSignature,
    caiFuHadamardMatrix_inv, caiFuFullHadamard]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro input _
  have hprod :
      (∏ port : Fin sig.arity,
          (2 : P.K)⁻¹ *
            caiFuHadamardMatrix (output port) (input port)) =
        ((2 : P.K)⁻¹) ^ sig.arity *
          (∏ port : Fin sig.arity,
            booleanHadamardEntry (input port) (output port)) := by
    rw [Finset.prod_mul_distrib]
    simp only [Finset.prod_const, Finset.card_fin]
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
    apply Finset.prod_congr rfl
    intro port _
    exact caiFuHadamardEntry_symm (output port) (input port)
  rw [hprod]
  ring

end SymPlGH.Bridge
