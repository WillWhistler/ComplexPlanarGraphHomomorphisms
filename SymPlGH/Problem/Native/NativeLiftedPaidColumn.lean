module

public import SymPlGH.Problem.FixedFieldBalancedChildProduct
public import SymPlGH.Problem.Native.NativeReferenceTensorField

/-!
# Normalize an original paid column after adjoining fixed chart entries
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.TwoSorted.NativePacketCut

open SymPlGH.Record (exactOpeningAdjoint exactOpeningAdjoint_map)
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator Matrix
open scoped Classical Matrix

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {emb : P.field.K →+* ℂ} {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {u : Fin a → Bool} {v : Fin b → Bool} {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent}
  {A : NativePacketCut R emb u p X} {B : NativePacketCut R emb v q Y}
  (F : ExactFieldPresentation) (lift : P.field.K →+* F.K)
  (readLift : ∀ z, F.complexEmbedding (lift z) = emb z)
  (conjugate : F.K →+* F.K)
  (compatible : ∀ z, F.complexEmbedding (conjugate z) = star (F.complexEmbedding z))

local notation "K" => P.field.K
local notation "Colour" => Fin l ⊕ Fin r

end SymPlGH.TwoSorted.NativePacketCut
