module

public import SymPlGH.Paper.Section14PlusRotLocalSim
public import SymPlGH.Paper.Section14PlusPartialDenLaws

/-!
# The summed term at the unit of a part (Lemma 14.36, with Lemma 14.43)

The summed term `plusPartDen` at the unit of a part, with the datum and the twists of the route: the summed term is
the left extension of it (`plusPartTerm_extend`), the twisted resolution sums to one (`plusPartDen_complete`), it is
multiplicative along a composite (`plusPartDen_comp`), and a part with no prescribed code gives the conjugate of its
value (`plusPartDen_free`), so one for a part of value one (`plusPartDen_one`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner

attribute [local instance] Classical.propDecidable

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)

set_option quotPrecheck false
set_option hygiene false

/-- The section of the field of the letters. -/
local notation "𝐟" => rangeSection (routeLetters X).K
/-- The conjugation of the field of the letters. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
/-- The lifted letters of the expansion. -/
local notation "𝐓𝐋" => routeLifted (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X)
/-- The readers of the untyped letters. -/
local notation "𝐫𝐝" => fun a => (plusRD X R ex).readerCount a
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X R ex (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a


local notation "𝐥" => plusLo X R ex
local notation "𝐛" => plusTDatum X R ex
local notation "𝐞" => plusRD X R ex
local notation "𝐀" => plusTwist X R ex
local notation "𝐡" => plusTD_laws X R ex
local notation "𝐦" => routeMat (plusCore X R ex) 𝐟 𝐜
local notation "𝐓ᵣ" => (𝐓𝐋).liftedReader 𝐫𝐝 𝐡𝐫
open SymPlGH.Evaluation.Odd.Record.RecordDatum

local notation "𝐇" => Equiv.Perm (ClassVariant D DL DR C)
local notation "𝐜𝐝" => ℕ → Option (Fin (textLabelCount (𝐛)))
/-- Value at the unit of a partial term with the datum and twists of the route. -/
abbrev plusPartDen (ρ : 𝐇) {u v : List (Fin (2 * (routeKeyData X R).names.length))}
    (e : Expr (𝐞).signature u v) (c : 𝐜𝐝) :=
  partDen (n := 2 * (routeKeyData X R).names.length) (𝐛) (𝐡) (𝐓𝐋).dim (𝐓𝐋).σ ((𝐓𝐋).passage (𝐡)) (𝐦) (𝐀) (𝐓ᵣ)
    (textLabelCode (𝐛)) (plusReaders_le X R ex) ρ e c

local notation "𝐃" => plusPartDen X R ex
local notation "𝐣" => plusPartTerm X R ex

theorem plusPartTerm_extend (ρ : 𝐇) {u v : List (Fin (2 * (routeKeyData X R).names.length))}
    (e : Expr (𝐞).signature u v) (c : 𝐜𝐝) :
    𝐣 ρ e c = leftExtend ((𝐛).regAlgebra (𝐡)) (𝐃 ρ e c) :=
  partTerm_eq_leftExtend (𝐛) (𝐡) (𝐓𝐋).dim (𝐓𝐋).σ ((𝐓𝐋).passage (𝐡)) (𝐦) (𝐀) (𝐓ᵣ)
    (textLabelCode (𝐛)) (plusReaders_le X R ex) ρ e c

theorem plusPartDen_complete (ρ : 𝐇) :
    ∑ g, (𝐛).conjResolution ((𝐀) ρ) g = 1 :=
  twistedResolution_complete (𝐡) (plusTwist_laws X R ex) ρ

theorem plusPartDen_comp (ρ : 𝐇) {u v w : List (Fin (2 * (routeKeyData X R).names.length))}
    (f : Expr (𝐞).signature u v) (g : Expr (𝐞).signature v w) (c : 𝐜𝐝) (h0 : c 0 = none) :
    𝐃 ρ (Expr.comp f g) c = 𝐃 ρ g (cArmR f c) * 𝐃 ρ f (cArmL f c) :=
  partDen_comp (𝐛) (𝐡) (𝐓𝐋).dim (𝐓𝐋).σ ((𝐓𝐋).passage (𝐡)) (𝐦) (𝐀) (𝐓ᵣ)
    (textLabelCode (𝐛)) (plusReaders_le X R ex) (plusPartDen_complete X R ex) ρ f g c h0

theorem plusPartDen_free (ρ : 𝐇) {u v : List (Fin (2 * (routeKeyData X R).names.length))} (e : Expr (𝐞).signature u v) :
    𝐃 ρ e (fun _ => none) =
      conjugate (wordPassageAt (𝐓𝐋).σ ((𝐓𝐋).passage (𝐡)) u (leftLift (𝐓𝐋).σ u ρ))
        (wordPassageAt (𝐓𝐋).σ ((𝐓𝐋).passage (𝐡)) v (leftLift (𝐓𝐋).σ v ρ)) (Expr.value (𝐓𝐋).dim (𝐦) e) :=
  partDen_free (𝐛) (𝐡) (𝐓𝐋).dim (𝐓𝐋).σ ((𝐓𝐋).passage (𝐡)) (𝐦) (𝐀) (𝐓ᵣ)
    (textLabelCode (𝐛)) (plusReaders_le X R ex) (plusPartDen_complete X R ex)
    ((𝐓𝐋).liftedReader_sum (𝐡) (𝐫𝐝) (𝐡𝐫)) ρ e

theorem plusPartDen_one (ρ : 𝐇) {u : List (Fin (2 * (routeKeyData X R).names.length))} {e : Expr (𝐞).signature u u}
    (he : Expr.value (𝐓𝐋).dim (𝐦) e = 1) :
    𝐃 ρ e (fun _ => none) = 1 :=
  partDen_free_one (𝐛) (𝐡) (𝐓𝐋).dim (𝐓𝐋).σ ((𝐓𝐋).passage (𝐡)) (𝐦) (𝐀) (𝐓ᵣ)
    (textLabelCode (𝐛)) (plusReaders_le X R ex) (plusPartDen_complete X R ex)
    ((𝐓𝐋).liftedReader_sum (𝐡) (𝐫𝐝) (𝐡𝐫)) ρ (g := e) he

end SymPlGH.Paper.Section14Record
