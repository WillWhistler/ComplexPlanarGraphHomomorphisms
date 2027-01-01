module

public import SymPlGH.Problem.Native.NativeLiftedPaidColumn
public import SymPlGH.Problem.ExactReferencePort

/-!
# Exact reference ports from the original marked passage

The normalizing divisor comes from one occupied output column.
The two charts and the fine table are those of the very same
paid passage used in the signed word.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.TwoSorted.NativePacketCut

open SymPlGH.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.CopyPartition Matrix
open SymPlGH.TwoSorted.MarkedRectangularOperator (orderedProductChart)
open scoped Classical Kronecker Matrix

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {emb : P.field.K →+* ℂ} {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {u : Fin a → Bool} {v : Fin b → Bool} {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent}
  {A : NativePacketCut R emb u p X} {B : NativePacketCut R emb v q Y}
  (F : ExactFieldPresentation) (lift : P.field.K →+* F.K)
  (readLift : ∀ z, F.complexEmbedding (lift z) = emb z)
  (conjugate : F.K →+* F.K)
  (compatible : ∀ z, F.complexEmbedding (conjugate z) = star (F.complexEmbedding z))

local notation "Colour" => Fin l ⊕ Fin r
local notation "χ" => F.complexEmbedding

namespace PaidMap

variable {f : Matrix Y X ℂ} (paid : A.PaidMap B f)

end PaidMap

namespace PaidMap

variable {passage : Matrix (Y × X) (X × Y) ℂ} (paid : (A.tensor B).PaidMap (B.tensor A) passage)

end PaidMap
end SymPlGH.TwoSorted.NativePacketCut
