module

public import SymPlGH.Paper.Section14PlusKeyBaseGate
public import SymPlGH.Paper.Section14PlusKeyGateCups

/-! # Cup expressions in a subsignature -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs
open Matrix SymPlGH SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.Section14Record
open PlanarCounting.Statement (ExactFieldPresentation)
variable {L : ExactFieldPresentation} {R : RecordDatum L}
  {n : ℕ} {H : Type} [Group H] {T : LiftedLetters R n H} {S : CouponSignature n}

namespace GateValue
variable {C : GateData T S}


namespace FromSig
variable (C) {S₀ : CouponSignature n} (f : Fin S₀.coupons → Fin S.coupons)
  (hi : ∀ k, S.input (f k) = S₀.input k) (ho : ∀ k, S.output (f k) = S₀.output k)
  {u v : List (Fin n)}

theorem readAt (e : Expr S₀ u v) (hp : wordPerm T.σ u = wordPerm T.σ v) (j : ℕ) :
    FromSig C f hi ho (GateValue.readAt C f hi ho e hp j) := by
  unfold GateValue.readAt
  split
  · exact FromSig.of_eval C f hi ho e _ _ _
  · exact FromSig.ids C f hi ho []

theorem cups {ι : Type} {fa fb : ι → Fin n} (rc : ∀ x, Expr S₀ [] [fa x,fb x])
    (hr : ∀ x, wordPerm T.σ [] = wordPerm T.σ [fa x,fb x]) (xs : List ι) (ns : ℕ → ℕ) :
    FromSig C f hi ho (GateValue.cups C f hi ho rc hr xs ns) := by
  induction xs generalizing ns with
  | nil => exact FromSig.ids C f hi ho []
  | cons x xs ih =>
    exact (readAt C f hi ho (rc x) (hr x) (ns 0)).comp ((FromSig.ids C f hi ho [fa x]).tensor
      ((ih (fun k => ns (k+1))).tensor (FromSig.ids C f hi ho [fb x])))

end FromSig

end GateValue
end SymPlGH.Paper.StepsDiscs

namespace SymPlGH.Paper.Section14Record


open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.StepsDiscs
open SymPlGH.Paper.Section14Composite SymPlGH.Core SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute
open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.StepsDiscs.GateValue

attribute [local instance] Classical.propDecidable

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option quotPrecheck false
set_option hygiene false

local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐎" => Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
local notation "𝐫𝐝" => fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X (routeTyping X) (concExtra X)
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a
local notation "𝐦" => routeMatM (plusCore X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K)
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐏" => (plusTDatum X (routeTyping X) (concExtra X)).Perms
local notation "𝐌" => plusML X (routeTyping X) (concExtra X)
local notation "𝐌𝐋" => plusMLs X (routeTyping X) (concExtra X)
local notation "𝐀" => plusTwist X (routeTyping X) (concExtra X)
local notation "𝐚𝐜𝐭" => plusAct X (routeTyping X) (concExtra X)
local notation "𝐊𝐤" => (routeLetters X).K.K
local notation "𝐥𝐨" => plusLo X (routeTyping X) (concExtra X)
local notation "𝐒" => (𝐔).withMirrors.signature

local notation "𝐂" => plusKeyGD X
local notation "𝐇" => Equiv.Perm (ClassVariant D DL DR C)
local notation "𝐟𝐛" => fun x => 𝐥𝐨 (dualLetter x)
local notation "𝐫𝐜" => plusRC X (routeTyping X) (concExtra X)


namespace BaseGate
local notation "𝐢" => (𝐔).embedIdx
local notation "𝐢𝐧" => (𝐔).input_embedIdx
local notation "𝐨𝐮𝐭" => (𝐔).output_embedIdx

theorem readAt {u v : List (Fin (𝐔).letters)} (e : Expr (𝐔).signature u v)
    (hp : wordPerm (𝐓𝐋𝐔).σ u = wordPerm (𝐓𝐋𝐔).σ v) (j : ℕ) :
    BaseGate X (GateValue.readAt (𝐂) (𝐢) (𝐢𝐧) (𝐨𝐮𝐭) e hp j) := by
  unfold GateValue.readAt
  split
  · exact BaseGate.of_eval X e _ _ _
  · exact BaseGate.ids X []

theorem cups {ι : Type} {fa fb : ι → Fin (𝐔).letters} (rc : ∀ x, Expr (𝐔).signature [] [fa x,fb x])
    (hr : ∀ x, wordPerm (𝐓𝐋𝐔).σ [] = wordPerm (𝐓𝐋𝐔).σ [fa x,fb x]) (xs : List ι) (ns : ℕ → ℕ) :
    BaseGate X (GateValue.cups (𝐂) (𝐢) (𝐢𝐧) (𝐨𝐮𝐭) rc hr xs ns) :=
  FromSig.cups (𝐂) (𝐢) (𝐢𝐧) (𝐨𝐮𝐭) rc hr xs ns

end BaseGate


end SymPlGH.Paper.Section14Record
