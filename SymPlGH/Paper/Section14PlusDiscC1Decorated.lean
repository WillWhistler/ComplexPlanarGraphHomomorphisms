module

public import SymPlGH.Paper.Section14PlusDiscC1LocalOf
public import SymPlGH.Paper.Section14DiscTopWords

/-!
# The tensor products and the list of a disc of Rule 1 at decorated labels (Lemma 14.50, with Lemma 14.55)

On `Inv` a decorated labelling (Lemma 14.55, 'The map ρ') carries at every tensor product and composite the list its
arms force. So at the local labels of the arrangement of the body of a disc of Rule 1 read off a decorated labelling of
`comp Λ' e`, the tensor products of the arrangement compose (`c1TensorsAgree_plusDecorated`), and the list of the disc
is the product of the list of the arrangement and of `Λ'` (`c1Top_plusDecorated`): the facts `htens` and `hk` of
`c1Cond_iff_of_decode`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.MovingNames
open SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation SymPlGH.Paper.StepsDiscs SymPlGH.Paper.StepsRing
open SymPlGH.Paper.Section14Composite (Body)

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {R : RouteTyping} {ex : List PlusKey}

set_option quotPrecheck false
set_option hygiene false

/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)
/-- The readers of the untyped letters. -/
local notation "𝐫𝐝" => fun a => (plusRD X R ex).readerCount a

variable {ws : WordProgram} {c : CExpr (plusRD X R ex).signature} {E : Expr (plusRD X R ex).signature [] []}
  {ps : List ℕ} {hE : CExpr.expandVars (plusX X R ex) ws c = some (⟨[], [], E⟩, ps)} {words : List GroupWordNode}
  {dflt : (s : Fin (plusLayout (le_refl _) (plusX X R ex) ws hE words).starts) →
    Fin (((plusTDatum X R ex).sortFrame (le_refl _) Finset.univ).size
      ((plusLayout (le_refl _) (plusX X R ex) ws hE words).code s))}
  {S : CouponSignature (plusRD X R ex).letters}

/-- The tuples of the text. -/
local notation "𝒵" => Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) E
  (CExpr.selectOf (plusX X R ex) ws hE) j) →
  Fin (plusTDatum X R ex).slotWidth

/-- **A decorated labelling carries, on `Inv`, the lists its arms force along the right spine.** -/
theorem tensorSpine_of_plusDecorated : ∀ (r : Equiv.Perm (ClassVariant D DL DR C))
    {u v : List (Fin (plusRD X R ex).letters)}
    (e : Expr S u v) (lab : 𝒵 → Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) e),
    PlusDecorated ws hE words dflt r e lab → ∀ z, plusInv (le_refl _) (plusX X R ex) ws hE words z →
      tensorSpine (𝐓𝐋𝐔).σ (plusAct X R ex) r e (lab z)
  | r, _, _, .tensor _ g, lab, hd, z, hz =>
      ⟨hd.2.2 z hz, tensorSpine_of_plusDecorated r g (fun z => (lab z).2.2) hd.2.1 z hz⟩
  | _, _, _, .coupon _, _, _, _, _ => trivial
  | _, _, _, .id _, _, _, _, _ => trivial
  | _, _, _, .read _, _, _, _, _ => trivial
  | _, _, _, .comp _ _, _, _, _, _ => trivial

variable {W A' : Type}

/-- **The tensor products of the arrangement of the body of a disc of Rule 1 compose at decorated labels** (the fact
`htens` of `c1Cond_iff_of_decode`): on `Inv`, at the local labels read off a decorated labelling of `comp Λ' e` and any
numbers of the front. -/
theorem c1TensorsAgree_plusDecorated (r : Equiv.Perm (ClassVariant D DL DR C)) (b : Body W A')
    {u w v : List (Fin (plusRD X R ex).letters)} (Λ' : Expr S u w) (e : Expr S w v)
    (lab : 𝒵 → Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) (Expr.comp Λ' e))
    (hd : PlusDecorated ws hE words dflt r (Expr.comp Λ' e) lab) (tw : 𝒵 → TSel (𝐫𝐝)) (htw : ∀ z, (tw z).letters = v)
    (z : 𝒵) (hz : plusInv (le_refl _) (plusX X R ex) ws hE words z) :
    c1TensorsAgree (𝐓𝐋𝐔) (plusAct X R ex) r (c1FrontOf b e) (c1LocalOf b e (lab z).2.2 (tw z) (htw z)) :=
  c1TensorsAgree_c1LocalOf (𝐓𝐋𝐔) (plusAct X R ex) r b e _ _ _
    (tensorSpine_of_plusDecorated r e (fun z => (lab z).2.2) hd.2.1 z hz)

/-- **The list of a disc of Rule 1 at decorated labels** (the fact `hk` of `c1Cond_iff_of_decode`; the top
`g_Δ = g_{Δ₁} ⋯ g_{Δₘ} g_Λ`): on `Inv` the list of `comp Λ' e` is the product of the list of the arrangement of the
body at the local labels and of the list of `Λ'` moved by the twist of the composite. -/
theorem c1Top_plusDecorated (r : Equiv.Perm (ClassVariant D DL DR C)) (b : Body W A')
    {u w v : List (Fin (plusRD X R ex).letters)} (Λ' : Expr S u w) (e : Expr S w v)
    (lab : 𝒵 → Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) (Expr.comp Λ' e))
    (hd : PlusDecorated ws hE words dflt r (Expr.comp Λ' e) lab) (tw : 𝒵 → TSel (𝐫𝐝)) (htw : ∀ z, (tw z).letters = v)
    (z : 𝒵) (hz : plusInv (le_refl _) (plusX X R ex) ws hE words z) :
    (lab z).1 = (c1FrontOf b e).topList (c1LocalOf b e (lab z).2.2 (tw z) (htw z)) *
      plusAct X R ex (nodeTwist (𝐓𝐋𝐔).σ w v r) (Expr.top Λ' (lab z).2.1) :=
  c1Top_c1LocalOf (𝐓𝐋𝐔) (plusAct X R ex) r b Λ' e _ _ _ _ _ (hd.2.2 z hz)

end SymPlGH.Paper.Section14Record
