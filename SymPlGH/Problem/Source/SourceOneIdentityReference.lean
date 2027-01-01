module

public import SymPlGH.Problem.NativeSource.NativeSourceOnePassageTape
public import SymPlGH.Problem.Native.NativeThreeCodeBank

/-!
# The code passage on an original source-one padding bank
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.TwoSorted

open SymPlGH.CopyPartition Matrix
open scoped Classical Matrix

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {emb : P.field.K →+* ℂ} {I X U : Type} [Fintype I] [DecidableEq I]
  [Fintype X] [DecidableEq X] {lc rc : I ↪ Fin l ⊕ Fin r}
  {source : U → PlacedCheckerboardSource R false true lc rc emb}
  {u : Fin n → Bool} {p : Fin n → R.PortCurrent} {a b : U}

private theorem packetCut_eq {A B : NativePacketCut R emb u p X}
    (chart : A.chart = B.chart) (gauge : A.gauge = B.gauge)
    (projector : A.projector = B.projector) (scale : A.projectorScale = B.projectorScale) :
    A = B := by
  cases A
  cases B
  cases chart
  cases gauge
  cases projector
  cases scale
  rfl

namespace NativeBankShoreData

variable {D : FramedProductData P R}
  {lc rc : I ↪ Fin l ⊕ Fin r} [Nonempty I]
  {Q : NativeUniformCodeModel D.residuePalette true rc D.presentation.field.complexEmbedding}
  (DR : NativeBankShoreData Q)
  (left : CheckerboardEncoderControl D.residuePalette false lc D.presentation.field.complexEmbedding)
  (source : U → PlacedCheckerboardSource D.residuePalette false true lc rc D.presentation.field.complexEmbedding)

omit [Nonempty I] in
/-- The marked identity-bank lookup and the source padding use
the same original projector, gauge and ordered occupied chart. -/
theorem labelPacketCut_identity :
    DR.labelPacketCut DR.identityBankLabel = DR.rightIdentityCut := by
  apply packetCut_eq
  · exact DR.labelPacketCut_chart DR.identityBankLabel
  · rfl
  · rfl
  · rfl

variable {C : Type} [Fintype C] [DecidableEq C] [Nonempty C]
  (F : NativeRegularBankFactor D true rc U C)

end NativeBankShoreData
end SymPlGH.TwoSorted
