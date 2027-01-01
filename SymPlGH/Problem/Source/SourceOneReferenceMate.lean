module

public import SymPlGH.Problem.Native.NativePaidProbeMate
public import SymPlGH.Problem.Source.SourceOneIdentityReference

/-!
# The regular reference through the original signed dual cut
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical Matrix

variable {X C : Type} [Fintype X] [Fintype C] [DecidableEq X]

end SymPlGH.CopyPartition

namespace SymPlGH.TwoSorted

open SymPlGH.CopyPartition Matrix SymPlGH.TwoSorted.NativePacketCut.PaidMap
open scoped Classical Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {emb : P.field.K →+* ℂ}

/-- Reverse the original fine boundary and retain its occupied
index type. This is the chart of the actual marked mate. -/
def NativeReferenceChart.dual (A : NativeReferenceChart R emb) : NativeReferenceChart R emb :=
  ⟨A.width,A.shore ∘ Fin.rev,fun i => -A.currents i.rev,A.Label,A.finite,A.discrete,A.cut.dual⟩

namespace TypedMarkedReferenceComparison

variable {I U : Type} [Fintype I] [DecidableEq I]
  {side : Bool} {colour : I ↪ Fin l ⊕ Fin r}
  (control : CheckerboardEncoderControl R side colour emb)
  {A : NativeReferenceChart R emb} {O : Matrix A.Label A.Label ℂ} {a b : U}

end TypedMarkedReferenceComparison
end SymPlGH.TwoSorted
