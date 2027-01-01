module

public import SymPlGH.Problem.Actual.ActualCrossTranspose
public import SymPlGH.Problem.Paid.PaidReturnSeries
public import SymPlGH.Core.AffinePolynomialFieldMap

/-!
# The typed actual cone contains the native Schur tests in its closure

A parallel specialization and a typed Gram preserve membership in
the conic polynomial closure on the original physical rectangle.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement SymPlGH.TypedPendant SymPlGH MvPolynomial
open scoped Classical Matrix

variable {F : ExactFieldPresentation} {l r c d : ℕ} (D : TwinPhaseCompletionData F l r c d)
local notation "Dom" => crossDomains l r

private theorem actualBinaryValue_mem_actualBinaryCone {s t : Fin 2} (G : ActualBipartiteBinary s t) :
    (fun ij : Dom s × Dom t => F.intoQbar (D.actualBinaryValue G ij.1.val ij.2.val)) ∈
      D.actualBinaryCone s t := by
  refine ⟨⟨1,G⟩,?_⟩
  funext p
  exact one_mul _

/-- Each constructive native binary test lies in the conic
polynomial closure at its original ordered shore pair. -/
theorem NativeSchurBinary.mem_actualBinaryConeClosure {s t : Fin 2}
    {A : Matrix (Fin (l+r)) (Fin (l+r)) F.K} (native : D.NativeSchurBinary s t A) :
    (fun ij : Dom s × Dom t => F.intoQbar (A ij.1.val ij.2.val)) ∈
      polynomialClosure (D.actualBinaryCone s t) := by
  induction native with
  | primitive different =>
    exact subset_polynomialClosure _ (D.nativeTable_mem_actualBinaryCone different)
  | actual G privateTag plane edges =>
    exact subset_polynomialClosure _ (D.actualBinaryValue_mem_actualBinaryCone
      ⟨_,_,G,privateTag,plane,edges⟩)
  | @hadamard p e G privateTag s t A plane edges scale specialization =>
    let H : ActualBipartiteBinary s t := ⟨p,e,G,privateTag,plane,edges⟩
    let rectangle : Dom s × Dom t → Qbar :=
      fun ij => F.intoQbar (D.actualBinaryValue H ij.1.val ij.2.val / (scale : F.K))
    have placed : rectangle ∈ D.actualBinaryCone s t := by
      refine ⟨⟨F.intoQbar (scale : F.K)⁻¹,H⟩,?_⟩
      funext ij
      change _ * _ = F.intoQbar (_ / (scale : F.K))
      rw [map_div₀, div_eq_mul_inv, map_inv₀, mul_comm]
    have power (k : ℕ) : (fun ij => rectangle ij ^ (k+1)) ∈ D.actualBinaryCone s t := by
      induction k with
      | zero => simpa only [zero_add,pow_one] using placed
      | succ k ih =>
        convert D.actualBinaryCone_parallel ih placed using 1
        funext ij
        exact pow_succ _ _
    let read (ij : Dom s × Dom t) : MvPolynomial (Fin (l+r) × Fin (l+r)) Qbar :=
      X (ij.1.val,ij.2.val)
    have readValue (f : Fin (l+r) × Fin (l+r) → Qbar) (ij : Dom s × Dom t) :
        polynomialTupleMap read f ij = f (ij.1.val,ij.2.val) := eval_X _
    have mapped := coefficientMap_mem_polynomialClosure F.intoQbar _ _ specialization
    have restricted := polynomialTupleMap_closure_image read _ ⟨_,mapped,rfl⟩
    rw [show (fun ij : Dom s × Dom t => F.intoQbar (A ij.1.val ij.2.val)) =
      polynomialTupleMap read (F.intoQbar ∘ fun ij => A ij.1 ij.2) from
        (funext fun ij => (readValue (F.intoQbar ∘ fun ij => A ij.1 ij.2) ij).symm)]
    apply polynomialClosure_mono _ restricted
    rintro _ ⟨_,⟨_,⟨k,rfl⟩,rfl⟩,rfl⟩
    convert power k using 1
    funext ij
    exact (readValue _ _).trans (map_pow _ _ _)
  | @gram s t A native ih =>
    have transpose := D.polynomialClosure_actualBinaryCone_transpose ih
    have product := D.polynomialClosure_actualBinaryCone_series ih transpose
    convert product using 1
    funext ij
    have read := restrictedSeriesTable_apply A Aᵀ (crossDomains l r t) ij.1.val ij.2.val
    change F.intoQbar (restrictedSeriesTable A Aᵀ _ _ _) =
      ∑ x : Dom t, F.intoQbar (A ij.1.val x.val) * F.intoQbar (A ij.2.val x.val)
    rw [read,map_sum]
    exact Finset.sum_congr rfl fun _ _ => map_mul _ _ _

end SymPlGH.TwoSorted.TwinPhaseCompletionData
