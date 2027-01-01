module

public import SymPlGH.Evaluation.Odd.Codes.FrobCodeFamily
public import SymPlGH.Evaluation.Frames.CarrierTensor
public import SymPlGH.Evaluation.Frames.CarrierUnit
public import SymPlGH.Core.ProbeHalfBraidCableNaturality
public import SymPlGH.Core.Physical.PhysicalRegularCentralPoints

/-!
# The unit carrier, the tensor of carriers and the maps of carriers for codes of (Section 13)

Lemma 13.19: through `Y` a unitary `c_Y : K_a Y → Y K_b` with the two passage laws is given, and for a word
one takes successive passages; the product law still holds, since in passing two factors through two letters
the middle two passages are disjoint. For a coupon `f : Y → V` of the same type, `I ⊗ f` is a bimodule map
exactly when `c_V(I ⊗ f) = (f ⊗ I)c_Y`.

For a family of codes of Section 13 (`FrobCodeFamily`):

* the literal exchange satisfies the passage laws of every code (`FrobPassLaws.literal`), so `ℂ` is a carrier
  (`FrobCodeFamily.Carrier.unitC`);
* the passage laws compose along two carriers (`FrobPassLaws.successiveCarrier`), so two carriers have their tensor
  product (`FrobCodeFamily.Carrier.tensor`): every code passes the first carrier and then the second;
* a matrix between two carriers is natural (`FrobCodeFamily.Carrier.Hom`) when it intertwines every block of every
  code passage.

For a family of COPY codes these are the unit carrier, the tensor and the natural maps of its carriers
(`CodeFamily.Carrier.unitC_toFrob`, `CodeFamily.Carrier.tensor_toFrob`, `CodeFamily.Carrier.Hom.toFrob`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
open scoped Kronecker

section Literal

variable {U V Y : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] [Fintype Y] [DecidableEq Y]

/-- **A passage with identity blocks followed by the literal exchange is natural for every code map.** -/
theorem literalExchange_passNatural {source : Matrix (Y × U) (U × Y) ℂ}
    (hs : ∀ w u, passageBlock source w u = if w = u then 1 else 0) (M : Matrix V U ℂ) :
    MatrixPassNatural source (coordinateCodeExchange (D := V) (X := Y)) M := by
  rw [matrixPassNatural_iff_block]
  intro v u
  simp only [coordinateCodeExchange_block, hs, smul_ite, smul_zero]
  rw [Finset.sum_ite_eq, Finset.sum_ite_eq']
  simp

/-- The literal exchange through two codes is the cable of the literal exchanges. -/
theorem passageBlock_successiveCablePassage_literal (w u : U × V) :
    passageBlock (successiveCablePassage (coordinateCodeExchange (D := U) (X := Y))
      (coordinateCodeExchange (D := V) (X := Y))) w u = if w = u then 1 else 0 := by
  obtain ⟨w₁, w₂⟩ := w
  obtain ⟨u₁, u₂⟩ := u
  rw [passageBlock_successiveCablePassage, coordinateCodeExchange_block, coordinateCodeExchange_block]
  by_cases h₁ : w₁ = u₁ <;> by_cases h₂ : w₂ = u₂ <;> simp [h₁, h₂]

/-- The passage across the empty cable has the identity block. -/
theorem passageBlock_unitCarrierPassage (w u : Unit) :
    passageBlock (unitCarrierPassage (H := Y)) w u = if w = u then 1 else 0 := by
  ext y y'
  simp [passageBlock, unitCarrierPassage, Matrix.one_apply]

end Literal

/-- **The literal exchange satisfies the passage laws of every code** (Lemma 13.19: `ℂ` is passed by every code by the
unit identification). -/
theorem FrobPassLaws.literal (K : FrobCode) (Y : Type) [Fintype Y] [DecidableEq Y] :
    FrobPassLaws K (coordinateCodeExchange (D := K.H) (X := Y)) where
  iso := literal_unitary.1
  coiso := literal_unitary.2
  support := literalExchange_passNatural (fun w u => coordinateCodeExchange_block w u) K.P
  mul := literalExchange_passNatural (fun w u => passageBlock_successiveCablePassage_literal w u) K.m
  unit := literalExchange_passNatural (fun w u => passageBlock_unitCarrierPassage w u) K.η

/-- The passages across the empty cable of two carriers are the passage across the empty cable of their product. -/
theorem successiveCarrierPassage_unitCarrierPassage (X Y : Type) [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] :
    successiveCarrierPassage (unitCarrierPassage (H := X)) (unitCarrierPassage (H := Y)) =
      unitCarrierPassage (H := X × Y) := by
  ext ⟨⟨x₁, y₁⟩, u₁⟩ ⟨u₀, x₀, y₀⟩
  rw [successiveCarrierPassage_apply]
  by_cases hx : x₁ = x₀ <;> by_cases hy : y₁ = y₀ <;> simp [unitCarrierPassage, hx, hy]

/-- **The passage laws compose along two carriers** (Lemma 13.19: for a word one takes successive passages,
and the product law still holds, since in passing two factors through two letters the middle two passages are
disjoint). -/
theorem FrobPassLaws.successiveCarrier {K : FrobCode} {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] {T : Matrix (X × K.H) (K.H × X) ℂ} {T' : Matrix (Y × K.H) (K.H × Y) ℂ}
    (h : FrobPassLaws K T) (h' : FrobPassLaws K T') : FrobPassLaws K (successiveCarrierPassage T T') where
  iso := (successiveCarrierPassage_unitary T T' h.iso h.coiso h'.iso h'.coiso).1
  coiso := (successiveCarrierPassage_unitary T T' h.iso h.coiso h'.iso h'.coiso).2
  support := MatrixPassNatural.successiveCarrier h.support h'.support
  mul := by
    have m := MatrixPassNatural.successiveCarrier h.mul h'.mul
    rwa [successiveCarrierPassage_successiveCablePassage] at m
  unit := by
    have u := MatrixPassNatural.successiveCarrier h.unit h'.unit
    rwa [successiveCarrierPassage_unitCarrierPassage] at u

namespace FrobCodeFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : FrobCodeFamily σ)

/-- **The unit carrier** (Lemma 13.19): `ℂ`, passed by every code by the literal exchange. -/
def Carrier.unitC : F.Carrier Unit where
  pass s := coordinateCodeExchange (D := (F.code s).H) (X := Unit)
  laws s := FrobPassLaws.literal (F.code s) Unit
  braid s t := probeHalfBraid_self_literal_literal (F.T s t)

variable {F} {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- **The tensor product of two carriers** (Lemma 13.19, successive passages): every code passes the first carrier and
then the second. -/
def Carrier.tensor (V : F.Carrier X) (V' : F.Carrier Y) : F.Carrier (X × Y) where
  pass s := successiveCarrierPassage (V.pass s) (V'.pass s)
  laws s := (V.laws s).successiveCarrier (V'.laws s)
  braid s t := (V.braid s t).successiveCarrier (V'.braid s t)

/-- The passage of a tensor of carriers is the successive passage of the factors. -/
theorem Carrier.tensor_pass (V : F.Carrier X) (V' : F.Carrier Y) (s : σ) :
    (V.tensor V').pass s = successiveCarrierPassage (V.pass s) (V'.pass s) := rfl

/-- The passage of the unit carrier is the coordinate exchange. -/
theorem Carrier.unitC_pass (s : σ) :
    (Carrier.unitC F).pass s = coordinateCodeExchange (D := (F.code s).H) (X := Unit) :=
  rfl

/-- **A map of carriers natural for the codes** (Lemma 13.19: `I ⊗ f` is a bimodule map exactly when
`c_V(I ⊗ f) = (f ⊗ I)c_Y`): it intertwines every block of every code passage. -/
def Carrier.Hom (V : F.Carrier X) (V' : F.Carrier Y) (M : Matrix Y X ℂ) : Prop :=
  ∀ s a b, passageBlock (V'.pass s) a b * M = M * passageBlock (V.pass s) a b

end FrobCodeFamily

end SymPlGH.Evaluation.Odd.Codes

namespace SymPlGH.Evaluation.Frames.CodeFamily

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Codes

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {X Y : Type} [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y]

/-- **A natural map of carriers of COPY codes is natural for their carriers of codes of Section 13.** -/
theorem Carrier.Hom.toFrob {V : F.Carrier X} {V' : F.Carrier Y} {M : Matrix Y X ℂ} (h : Carrier.Hom V V' M) :
    FrobCodeFamily.Carrier.Hom V.toFrob V'.toFrob M :=
  h

end SymPlGH.Evaluation.Frames.CodeFamily
