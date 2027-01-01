module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuHadamardAffineClass
public import SymPlGH.Bridge.PresentationComplexEmbedding

/-!
# Affine recognition over the original number field

The right Hadamard coefficients are rational. Exact field embedding
commutes with the ordered transform, so the complex affine-class
equivalence applies directly to each presented original table.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Problem
open SymPlGH.GHStatement (IsCFGWBinaryAffine)
open scoped Matrix BigOperators

/-- The original-field right Hadamard table maps to the same ordered
complex table as transforming after the field embedding. -/
theorem caiFuRightHadamard_map
    {K L : Type} [Field K] [Field L] [CharZero K] [CharZero L]
    (embed : K →+* L) (sig : SymPlGH.Statement.Signature K 2) :
    (Holographic.rightSignature (caiFuHadamardMatrix (F := K)) sig).map embed =
      Holographic.rightSignature (caiFuHadamardMatrix (F := L)) (sig.map embed) := by
  apply congrArg (fun table : (Fin sig.arity → Fin 2) → L =>
    (⟨sig.arity, table⟩ : SymPlGH.Statement.Signature L 2))
  funext word
  change embed (∑ bits : Fin sig.arity → Fin 2,
    sig.table bits * ∏ i, (caiFuHadamardMatrix (F := K))⁻¹ (word i) (bits i)) =
    ∑ bits : Fin sig.arity → Fin 2,
      embed (sig.table bits) * ∏ i, (caiFuHadamardMatrix (F := L))⁻¹ (word i) (bits i)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro bits _
  rw [map_mul, map_prod]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  apply Finset.prod_congr rfl
  intro i _
  simp only [caiFuHadamardMatrix_inv, map_mul, map_inv₀, map_ofNat,
    caiFuHadamardMatrix, booleanHadamardEntry]
  split_ifs <;> simp

/-- The literal complex affine predicate is unchanged by the right
Hadamard change of basis carried out in the presentation field. -/
theorem caiFuRightHadamard_literalComplexAffine_iff
    (P : Presentation 2) (sig : SymPlGH.Statement.Signature P.K 2) :
    IsCFGWBinaryAffine Complex.I
      ((Holographic.rightSignature (caiFuHadamardMatrix (F := P.K)) sig).map (presentationComplexEmbedding P)) ↔
    IsCFGWBinaryAffine Complex.I (sig.map (presentationComplexEmbedding P)) := by
  let _ : CharZero P.K := algebraRat.charZero P.K
  rw [caiFuRightHadamard_map]
  exact caiFuAffine_rightHadamard_iff _

end SymPlGH.Bridge
