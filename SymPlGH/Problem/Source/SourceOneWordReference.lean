module

public import SymPlGH.Problem.Source.SourceOneReferenceMate

/-!
# Read a shared regular reference at a printed word address
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false

namespace SymPlGH.TwoSorted.NativeSourceOneSegment

open SymPlGH.CopyPartition SymPlGH.NativeOwner Matrix
open scoped Classical Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {emb : P.field.K →+* ℂ} {I U : Type} [Fintype I] [DecidableEq I]
  {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : U → PlacedCheckerboardSource R false true lc rc emb} {one : U}
  (left : CheckerboardEncoderControl R false lc emb) (right : CheckerboardEncoderControl R true rc emb)

variable {A : NativeReferenceChart R emb} (O : Matrix A.Label A.Label ℂ)

local notation "Read" => TypedMarkedReferenceComparison
  (fun _ : U => A) (fun _ : U => A) (fun _ => O) one one

end SymPlGH.TwoSorted.NativeSourceOneSegment
