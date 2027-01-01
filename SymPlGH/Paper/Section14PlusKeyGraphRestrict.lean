module

public import SymPlGH.Paper.Section14PlusKeyGraph
public import SymPlGH.Paper.Section14DiscRoot

/-!
# Restricting graph-preserving labellings to a disc

Restriction and completion follow the same lifts as for decorated labellings.
A change of signature keeps the two words used to compute each coupon twist.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.MovingNames
open SymPlGH.Paper.Section14Composite
open SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation SymPlGH.Paper.StepsDiscs SymPlGH.Paper.StepsRing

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

attribute [local instance] SymPlGH.Evaluation.Odd.Record.Expr.labelsFintype

/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)
/-- The readers of the untyped letters. -/
local notation "𝐫𝐝" => fun a => (plusRD X R ex).readerCount a
/-- The tuples of positions of the text. -/
local notation "𝒵" => Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) E
  (CExpr.selectOf (plusX X R ex) ws hE) j) → Fin (plusTDatum X R ex).slotWidth

variable {ws : WordProgram} {c : CExpr (plusRD X R ex).signature} {E : Expr (plusRD X R ex).signature [] []}
  {ps : List ℕ} {hE : CExpr.expandVars (plusX X R ex) ws c = some (⟨[], [], E⟩, ps)} {words : List GroupWordNode}
  {op : Fin (plusTDatum X R ex).slotWidth → Fin (plusTDatum X R ex).slotWidth → Fin (plusTDatum X R ex).slotWidth →
      Fin (plusTDatum X R ex).slotWidth}

/-- A restriction preserves the graph laws at its own lift. -/
theorem plusDecOp_discAt {S : CouponSignature (plusRD X R ex).letters} {u' v' : List (Fin (plusRD X R ex).letters)}
    {e' : Expr S u' v'} {lab' : 𝒵 → Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) e'}
    {r r' : Equiv.Perm (ClassVariant D DL DR C)} {u v : List (Fin (plusRD X R ex).letters)} {e : Expr S u v}
    {lab : 𝒵 → Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) e} {p : List Step} {W : List (Fin (plusRD X R ex).letters)}
    {o : ℕ} (h : DiscAt (𝐓𝐋𝐔).σ e' lab' r e lab p W o r') (hdec : PlusDecOp ws hE words op r e lab) :
    PlusDecOp ws hE words op r' e' lab' := by
  induction h with
  | here r => exact hdec
  | compL _ ih => exact ih hdec.1
  | compR _ ih => exact ih hdec.2.1
  | tensL _ ih => exact ih hdec.1
  | tensR _ ih => exact ih hdec.2.1

/-- A graph-preserving labelling of a coupon cast along equal words is graph-preserving. -/
theorem plusDecOp_couponCast {S : CouponSignature (plusRD X R ex).letters} (r : Equiv.Perm (ClassVariant D DL DR C))
    (k : Fin S.coupons) {u v : List (Fin (plusRD X R ex).letters)} (hu : S.input k = u) (hv : S.output k = v)
    (lab : 𝒵 → (plusTDatum X R ex).Perms)
    (h : PlusDecOp ws hE words op r (Expr.coupon (S := S) k) lab) :
    PlusDecOp ws hE words op r (Expr.couponCast k hu hv)
      (fun z => Expr.couponCastLabel (readers := 𝐫𝐝) k hu hv (lab z)) := by
  subst hu hv
  exact h

section MapSig

variable {S S' : CouponSignature (plusRD X R ex).letters} (f : Fin S.coupons → Fin S'.coupons)
  (hin : ∀ k, S'.input (f k) = S.input k) (hout : ∀ k, S'.output (f k) = S.output k)

theorem plusDecOp_mapSig_comp (r : Equiv.Perm (ClassVariant D DL DR C)) {u v w : List (Fin (plusRD X R ex).letters)}
    (f₁ : Expr S u v) (g₁ : Expr S v w) (lab : 𝒵 → Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) (Expr.comp f₁ g₁))
    (hf : PlusDecOp ws hE words op r (Expr.mapSig f hin hout f₁)
      (fun z => Expr.labelsMap (plusTDatum X R ex).Perms (𝐫𝐝) f hin hout f₁ (lab z).2.1))
    (hg : PlusDecOp ws hE words op r (Expr.mapSig f hin hout g₁)
      (fun z => Expr.labelsMap (plusTDatum X R ex).Perms (𝐫𝐝) f hin hout g₁ (lab z).2.2))
    (hl : ∀ z, plusInv (le_refl _) (plusX X R ex) ws hE words z →
      (lab z).1 = Expr.top g₁ (lab z).2.2 * plusAct X R ex (nodeTwist (𝐓𝐋𝐔).σ v w r) (Expr.top f₁ (lab z).2.1)) :
    PlusDecOp ws hE words op r (Expr.mapSig f hin hout (Expr.comp f₁ g₁))
      (fun z => Expr.labelsMap (plusTDatum X R ex).Perms (𝐫𝐝) f hin hout (Expr.comp f₁ g₁) (lab z)) :=
  ⟨hf, hg, fun z hz => by
    change (lab z).1 = Expr.top (Expr.mapSig f hin hout g₁) (Expr.labelsMap _ _ f hin hout g₁ (lab z).2.2) *
      plusAct X R ex (nodeTwist (𝐓𝐋𝐔).σ v w r)
        (Expr.top (Expr.mapSig f hin hout f₁) (Expr.labelsMap _ _ f hin hout f₁ (lab z).2.1))
    rw [Expr.top_labelsMap, Expr.top_labelsMap]
    exact hl z hz⟩

theorem plusDecOp_mapSig_tensor (r : Equiv.Perm (ClassVariant D DL DR C))
    {u v u₂ v₂ : List (Fin (plusRD X R ex).letters)} (f₁ : Expr S u v) (g₁ : Expr S u₂ v₂)
    (lab : 𝒵 → Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) (Expr.tensor f₁ g₁))
    (hf : PlusDecOp ws hE words op (leftLift (𝐓𝐋𝐔).σ v₂ r) (Expr.mapSig f hin hout f₁)
      (fun z => Expr.labelsMap (plusTDatum X R ex).Perms (𝐫𝐝) f hin hout f₁ (lab z).2.1))
    (hg : PlusDecOp ws hE words op r (Expr.mapSig f hin hout g₁)
      (fun z => Expr.labelsMap (plusTDatum X R ex).Perms (𝐫𝐝) f hin hout g₁ (lab z).2.2))
    (hl : ∀ z, plusInv (le_refl _) (plusX X R ex) ws hE words z →
      (lab z).1 = Expr.top f₁ (lab z).2.1 *
        plusAct X R ex (nodeTwist (𝐓𝐋𝐔).σ u v (leftLift (𝐓𝐋𝐔).σ v₂ r)) (Expr.top g₁ (lab z).2.2)) :
    PlusDecOp ws hE words op r (Expr.mapSig f hin hout (Expr.tensor f₁ g₁))
      (fun z => Expr.labelsMap (plusTDatum X R ex).Perms (𝐫𝐝) f hin hout (Expr.tensor f₁ g₁) (lab z)) :=
  ⟨hf, hg, fun z hz => by
    change (lab z).1 = Expr.top (Expr.mapSig f hin hout f₁) (Expr.labelsMap _ _ f hin hout f₁ (lab z).2.1) *
      plusAct X R ex (nodeTwist (𝐓𝐋𝐔).σ u v (leftLift (𝐓𝐋𝐔).σ v₂ r))
        (Expr.top (Expr.mapSig f hin hout g₁) (Expr.labelsMap _ _ f hin hout g₁ (lab z).2.2))
    rw [Expr.top_labelsMap, Expr.top_labelsMap]
    exact hl z hz⟩

end MapSig

/-- **A graph-preserving labelling read along a map of coupon types keeping their words is graph-preserving.** -/
theorem plusDecOp_mapSig {S S' : CouponSignature (plusRD X R ex).letters} (f : Fin S.coupons → Fin S'.coupons)
    (hin : ∀ k, S'.input (f k) = S.input k) (hout : ∀ k, S'.output (f k) = S.output k) :
    ∀ (r : Equiv.Perm (ClassVariant D DL DR C)) {u v : List (Fin (plusRD X R ex).letters)} (e : Expr S u v)
      (lab : 𝒵 → Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) e),
      PlusDecOp ws hE words op r e lab →
        PlusDecOp ws hE words op r (Expr.mapSig f hin hout e)
          (fun z => Expr.labelsMap (plusTDatum X R ex).Perms (𝐫𝐝) f hin hout e (lab z))
  | r, _, _, .coupon k, lab, h => by
      have e1 : (fun z => Expr.labelsMap (plusTDatum X R ex).Perms (𝐫𝐝) f hin hout (Expr.coupon k) (lab z)) =
          fun z => Expr.couponCastLabel (readers := 𝐫𝐝) (f k) (hin k) (hout k) (lab z) :=
        funext fun z => Expr.labelsMap_coupon f hin hout k (lab z)
      rw [e1]
      refine plusDecOp_couponCast (ws := ws) (hE := hE) (words := words) (op := op)
        r (f k) (hin k) (hout k) lab ?_
      change CommOn4 (SlotWord4 (plusTDatum X R ex) op)
        (fun z => twSlotList (plusTau X R ex) (lab z)
          (nodeTwist (𝐓𝐋𝐔).σ (S'.input (f k)) (S'.output (f k)) r))
        (combineTuple op) (plusInv (le_refl _) (plusX X R ex) ws hE words)
      rw [hin k, hout k]
      exact h
  | _, _, _, .id _, _, h => h
  | _, _, _, .read _, _, h => h
  | r, _, _, .comp f₁ g₁, lab, h =>
      plusDecOp_mapSig_comp f hin hout r f₁ g₁ lab (plusDecOp_mapSig f hin hout r f₁ _ h.1)
        (plusDecOp_mapSig f hin hout r g₁ _ h.2.1) h.2.2
  | r, _, _, .tensor f₁ g₁, lab, h =>
      plusDecOp_mapSig_tensor f hin hout r f₁ g₁ lab (plusDecOp_mapSig f hin hout _ f₁ _ h.1)
        (plusDecOp_mapSig f hin hout r g₁ _ h.2.1) h.2.2

/-- **A graph-preserving labelling read in the signature with mirrors is graph-preserving** (the signature of Lemma 14.55). -/
theorem plusDecOp_toMirrors (r : Equiv.Perm (ClassVariant D DL DR C)) {u v : List (Fin (plusRD X R ex).letters)}
    (e : Expr (plusRD X R ex).signature u v) (lab : 𝒵 → Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) e)
    (h : PlusDecOp ws hE words op r e lab) :
    PlusDecOp ws hE words op r ((plusRD X R ex).toMirrors e)
      (fun z => (plusRD X R ex).labelsToMirrors e (lab z)) :=
  plusDecOp_mapSig _ _ _ r e lab h

/-- The completion of prescribed labels of the expansion. -/
local notation "𝐟𝐢𝐥𝐥" => SymPlGH.Evaluation.Odd.Record.fillL (𝐓𝐋𝐔).σ (textLabelCode (plusTDatum X R ex))
  (plusRD_readerCount_pos X R ex) (plusAct X R ex)

/-- A completed labelling has the graph laws when each coupon and reader has them. -/
theorem plusDecOp_fillL {S : CouponSignature (plusRD X R ex).letters} :
    ∀ (r : Equiv.Perm (ClassVariant D DL DR C)) {u v : List (Fin (plusRD X R ex).letters)} (e : Expr S u v)
      (pres : 𝒵 → ℕ → Option (Fin (textLabelCount (plusTDatum X R ex)))),
      (∀ (k : Fin S.coupons) (lab' : 𝒵 → Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) (Expr.coupon (S := S) k))
          (p : List Step) (W : List (Fin (plusRD X R ex).letters)) (o : ℕ) (r' : Equiv.Perm (ClassVariant D DL DR C)),
          DiscAt (𝐓𝐋𝐔).σ (Expr.coupon k) lab' r e (fun z => 𝐟𝐢𝐥𝐥 (pres z) r e) p W o r' →
            PlusDecOp ws hE words op r' (Expr.coupon k) lab') →
      (∀ (a : Fin (plusRD X R ex).letters) (lab' : 𝒵 → Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) (Expr.read (S := S) a))
          (p : List Step) (W : List (Fin (plusRD X R ex).letters)) (o : ℕ) (r' : Equiv.Perm (ClassVariant D DL DR C)),
          DiscAt (𝐓𝐋𝐔).σ (Expr.read a) lab' r e (fun z => 𝐟𝐢𝐥𝐥 (pres z) r e) p W o r' →
            PlusDecOp ws hE words op r' (Expr.read a) lab') →
      PlusDecOp ws hE words op r e (fun z => 𝐟𝐢𝐥𝐥 (pres z) r e)
  | r, _, _, .coupon k, _, hc, _ => hc k _ [] [] 0 r (DiscAt.here r)
  | r, _, _, .read a, _, _, hrd => hrd a _ [] [] 0 r (DiscAt.here r)
  | _, _, _, .id _, _, _, _ => fun _ _ => rfl
  | r, _, _, .comp f g, pres, hc, hrd =>
      ⟨plusDecOp_fillL r f (fun z i => pres z (i + 1))
          (fun k lab' _ W _ r' h => hc k lab' _ W _ r' (DiscAt.compL h))
          (fun a lab' _ W _ r' h => hrd a lab' _ W _ r' (DiscAt.compL h)),
        plusDecOp_fillL r g (fun z i => pres z (i + (1 + Expr.arity f)))
          (fun k lab' _ W _ r' h => hc k lab' _ W _ r' (DiscAt.compR h))
          (fun a lab' _ W _ r' h => hrd a lab' _ W _ r' (DiscAt.compR h)),
        fun _ _ => rfl⟩
  | r, _, _, .tensor (v' := v') f g, pres, hc, hrd =>
      ⟨plusDecOp_fillL (leftLift (𝐓𝐋𝐔).σ v' r) f (fun z i => pres z (i + 1))
          (fun k lab' _ _ _ r' h => hc k lab' _ _ _ r' (DiscAt.tensL h))
          (fun a lab' _ _ _ r' h => hrd a lab' _ _ _ r' (DiscAt.tensL h)),
        plusDecOp_fillL r g (fun z i => pres z (i + (1 + Expr.arity f)))
          (fun k lab' _ W _ r' h => hc k lab' _ W _ r' (DiscAt.tensR h))
          (fun a lab' _ W _ r' h => hrd a lab' _ W _ r' (DiscAt.tensR h)),
        fun _ _ => rfl⟩



end SymPlGH.Paper.Section14Record
