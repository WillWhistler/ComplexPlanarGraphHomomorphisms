module

public import SymPlGH.Problem.Native.NativeSignedCounterTape
public import SymPlGH.Problem.Source.SourceOneWordReference

/-!
# Exact counter coordinates on the emitted signed reference carrier
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false

namespace SymPlGH.TwoSorted.NativeSourceOneSegment

open SymPlGH.NativeOwner Matrix
open scoped Classical Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {emb : P.field.K →+* ℂ} {I U : Type} [Fintype I] [DecidableEq I]
  {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : U → PlacedCheckerboardSource R false true lc rc emb} {one : U}
  (left : CheckerboardEncoderControl R false lc emb) (right : CheckerboardEncoderControl R true rc emb)

local notation "Packet" => NativeSourceOneSegment sources one

variable (conjugate : P.field.K →+* P.field.K)
  (compatible : ∀ z : P.field.K, emb (conjugate z) = star (emb z))

end SymPlGH.TwoSorted.NativeSourceOneSegment
