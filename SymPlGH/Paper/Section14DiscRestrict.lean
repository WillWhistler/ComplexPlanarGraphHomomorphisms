module

public import SymPlGH.Paper.Section14DiscTopWords
public import SymPlGH.Paper.Section14CompositeLemma
public import SymPlGH.Evaluation.Odd.Record.Even.EvenStripHandle
public import SymPlGH.Evaluation.Odd.Record.Row.RowMapSig

/-!
# The discs of `D⁺` as subexpressions of its expansion (Lemmas 14.43, 14.55)

A disc of the family of Lemma 14.43 stands in the term of the root at a position, a list of steps into the two arms of
composites and juxtapositions (`Term.sub`). Written out (`flatten`) and expanded, the term of the root is a closed
expression of `D⁺`, and the term of the disc expands to the subexpression at the same position, read at its own right
lift: a composite keeps the right lift of both arms, and in a juxtaposition `f ⊗ g` the left arm `f` is read at the
left lift of the output of `g` (Lemma 13.17). So the right lift of a disc is `leftLift σ W ρ` for the word `W` of the
outputs of the right arms beside it on its way from the root (`DiscAt.lift`).

* `DiscAt`: a labelled subexpression at a position, with its exterior word, the coordinate of its labels and its right
  lift; its labelling is the restriction of the labelling of the root;
* `exists_discAt`: **the term of a disc at a position expands to the subexpression at that position**, with the
  restricted labelling and the right lift `leftLift σ W ρ`;
* `plusDecorated_discAt`: the restriction of a decorated labelling to a disc is decorated at the right lift of the disc;
* `plusDecorated_toMirrors`: a decorated labelling read in the signature with mirrors is decorated.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.MovingNames
open SymPlGH.Paper.Section14Composite

/-! ## A labelled subexpression at a position -/

section Generic

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] (σ : Fin n → H) {G : Type} {readers : Fin n → ℕ}
  {Z : Type}

/-- **A disc at a position of a labelled expression** (Lemma 14.43; Lemma 13.17 for the lifts): the subexpression `e'`
with the labelling `lab'` stands in `e`, read at the right lift `r` with the labelling `lab`, at the position `p`; `W` is
the word of the outputs of the right arms of the juxtapositions passed on the way, `o` the coordinate of the labels of
`e'` among those of `e`, and `r'` the right lift of `e'`. The labelling `lab'` is the restriction of `lab`. -/
inductive DiscAt {u' v' : List (Fin n)} (e' : Expr S u' v') (lab' : Z → Expr.Labels G readers e') :
    H → ∀ {u v : List (Fin n)}, (e : Expr S u v) → (Z → Expr.Labels G readers e) → List Step → List (Fin n) → ℕ →
      H → Prop
  | here (r : H) : DiscAt e' lab' r e' lab' [] [] 0 r
  | compL {r r' : H} {u v w : List (Fin n)} {f : Expr S u v} {g : Expr S v w}
      {lab : Z → Expr.Labels G readers (Expr.comp f g)} {p : List Step} {W : List (Fin n)} {o : ℕ} :
      DiscAt e' lab' r f (fun z => (lab z).2.1) p W o r' →
        DiscAt e' lab' r (Expr.comp f g) lab (Step.compL :: p) W (o + 1) r'
  | compR {r r' : H} {u v w : List (Fin n)} {f : Expr S u v} {g : Expr S v w}
      {lab : Z → Expr.Labels G readers (Expr.comp f g)} {p : List Step} {W : List (Fin n)} {o : ℕ} :
      DiscAt e' lab' r g (fun z => (lab z).2.2) p W o r' →
        DiscAt e' lab' r (Expr.comp f g) lab (Step.compR :: p) W (o + (1 + Expr.arity f)) r'
  | tensL {r r' : H} {u v u₂ v₂ : List (Fin n)} {f : Expr S u v} {g : Expr S u₂ v₂}
      {lab : Z → Expr.Labels G readers (Expr.tensor f g)} {p : List Step} {W : List (Fin n)} {o : ℕ} :
      DiscAt e' lab' (leftLift σ v₂ r) f (fun z => (lab z).2.1) p W o r' →
        DiscAt e' lab' r (Expr.tensor f g) lab (Step.tens_l :: p) (W ++ v₂) (o + 1) r'
  | tensR {r r' : H} {u v u₂ v₂ : List (Fin n)} {f : Expr S u v} {g : Expr S u₂ v₂}
      {lab : Z → Expr.Labels G readers (Expr.tensor f g)} {p : List Step} {W : List (Fin n)} {o : ℕ} :
      DiscAt e' lab' r g (fun z => (lab z).2.2) p W o r' →
        DiscAt e' lab' r (Expr.tensor f g) lab (Step.tens_r :: p) W (o + (1 + Expr.arity f)) r'

variable {σ}

/-- **The right lift of a disc is the left lift past its exterior word** (Lemma 13.17). -/
theorem DiscAt.lift {u' v' : List (Fin n)} {e' : Expr S u' v'} {lab' : Z → Expr.Labels G readers e'} {r r' : H}
    {u v : List (Fin n)} {e : Expr S u v} {lab : Z → Expr.Labels G readers e} {p : List Step} {W : List (Fin n)}
    {o : ℕ} (h : DiscAt σ e' lab' r e lab p W o r') : r' = leftLift σ W r := by
  induction h with
  | here r => exact (leftLift_nil σ r).symm
  | compL _ ih => exact ih
  | compR _ ih => exact ih
  | tensL _ ih => rw [ih, leftLift_append]
  | tensR _ ih => exact ih

end Generic

/-! ## The term of a disc expands to the subexpression at its position -/

section Expansion

variable {P : PlusData} (Cat : PlusCatalogue P) (wsp : WordProgram) {H : Type} [Group H]
  (σ : Fin P.R.letters → H) {G : Type} {readers : Fin P.R.letters → ℕ} {Z : Type}

/-- **The term of a disc at a position expands to the subexpression at that position** (Lemma 14.43, written out and
expanded): when the term `t` of the root expands to `e`, the part `t'` of `t` at the position `p` expands to an
expression `e'` that stands in `e` at `p`, with the restricted labelling, at the right lift `leftLift σ W r` of the
exterior word `W` of the position. -/
theorem exists_discAt : ∀ (p : List Step) (t t' : Term Letter (Piece P)), t.sub p = some t' →
    ∀ (r : H) {u v : List (Fin P.R.letters)} (e : OExpr P.R.signature u v) (ps : List ℕ)
      (lab : Z → Expr.Labels G readers e),
      CExpr.expandVars P.X (Cat.plusProgram wsp) (flatten Cat wsp t) = some (⟨u, v, e⟩, ps) →
      ∃ (u' v' : List (Fin P.R.letters)) (e' : OExpr P.R.signature u' v') (ps' : List ℕ) (W : List (Fin P.R.letters))
        (o : ℕ) (lab' : Z → Expr.Labels G readers e'),
        CExpr.expandVars P.X (Cat.plusProgram wsp) (flatten Cat wsp t') = some (⟨u', v', e'⟩, ps') ∧
        DiscAt σ e' lab' r e lab p W o (leftLift σ W r)
  | [], t, t', hs, r, u, v, e, ps, lab, h => by
      simp only [Term.sub, Option.some.injEq] at hs
      subst hs
      refine ⟨u, v, e, ps, [], 0, lab, h, ?_⟩
      rw [leftLift_nil]
      exact DiscAt.here r
  | Step.compL :: p, .comp f g, t', hs, r, u, v, e, ps, lab, h => by
      obtain ⟨u₀, v₀, w₀, e₁, e₂, pf, pg, hf, -, hE, -⟩ := expandVars_comp_inv h
      cases hE
      obtain ⟨u', v', e', ps', W, o, lab', h', hd⟩ := exists_discAt p f t' hs r e₁ pf (fun z => (lab z).2.1) hf
      exact ⟨u', v', e', ps', W, o + 1, lab', h', DiscAt.compL hd⟩
  | Step.compR :: p, .comp f g, t', hs, r, u, v, e, ps, lab, h => by
      obtain ⟨u₀, v₀, w₀, e₁, e₂, pf, pg, -, hg, hE, -⟩ := expandVars_comp_inv h
      cases hE
      obtain ⟨u', v', e', ps', W, o, lab', h', hd⟩ := exists_discAt p g t' hs r e₂ pg (fun z => (lab z).2.2) hg
      exact ⟨u', v', e', ps', W, o + (1 + Expr.arity e₁), lab', h', DiscAt.compR hd⟩
  | Step.tens_l :: p, .tensor f g, t', hs, r, u, v, e, ps, lab, h => by
      obtain ⟨u₀, v₀, u₂, v₂, e₁, e₂, pf, pg, hf, -, hE, -⟩ := expandVars_tensor_inv h
      cases hE
      obtain ⟨u', v', e', ps', W, o, lab', h', hd⟩ :=
        exists_discAt p f t' hs (leftLift σ v₂ r) e₁ pf (fun z => (lab z).2.1) hf
      refine ⟨u', v', e', ps', W ++ v₂, o + 1, lab', h', ?_⟩
      rw [leftLift_append]
      exact DiscAt.tensL hd
  | Step.tens_r :: p, .tensor f g, t', hs, r, u, v, e, ps, lab, h => by
      obtain ⟨u₀, v₀, u₂, v₂, e₁, e₂, pf, pg, -, hg, hE, -⟩ := expandVars_tensor_inv h
      cases hE
      obtain ⟨u', v', e', ps', W, o, lab', h', hd⟩ := exists_discAt p g t' hs r e₂ pg (fun z => (lab z).2.2) hg
      exact ⟨u', v', e', ps', W, o + (1 + Expr.arity e₁), lab', h', DiscAt.tensR hd⟩
  | Step.compL :: _, .atom _, _, hs, _, _, _, _, _, _, _ => by simp [Term.sub] at hs
  | Step.compR :: _, .atom _, _, hs, _, _, _, _, _, _, _ => by simp [Term.sub] at hs
  | Step.tens_l :: _, .atom _, _, hs, _, _, _, _, _, _, _ => by simp [Term.sub] at hs
  | Step.tens_r :: _, .atom _, _, hs, _, _, _, _, _, _, _ => by simp [Term.sub] at hs
  | Step.compL :: _, .ident _, _, hs, _, _, _, _, _, _, _ => by simp [Term.sub] at hs
  | Step.compR :: _, .ident _, _, hs, _, _, _, _, _, _, _ => by simp [Term.sub] at hs
  | Step.tens_l :: _, .ident _, _, hs, _, _, _, _, _, _, _ => by simp [Term.sub] at hs
  | Step.tens_r :: _, .ident _, _, hs, _, _, _, _, _, _, _ => by simp [Term.sub] at hs
  | Step.tens_l :: _, .comp _ _, _, hs, _, _, _, _, _, _, _ => by simp [Term.sub] at hs
  | Step.tens_r :: _, .comp _ _, _, hs, _, _, _, _, _, _, _ => by simp [Term.sub] at hs
  | Step.compL :: _, .tensor _ _, _, hs, _, _, _, _, _, _, _ => by simp [Term.sub] at hs
  | Step.compR :: _, .tensor _ _, _, hs, _, _, _, _, _, _, _ => by simp [Term.sub] at hs

end Expansion

/-! ## Decorated labellings of discs -/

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
  {dflt : (s : Fin (plusLayout (le_refl _) (plusX X R ex) ws hE words).starts) →
    Fin (((plusTDatum X R ex).sortFrame (le_refl _) Finset.univ).size
      ((plusLayout (le_refl _) (plusX X R ex) ws hE words).code s))}

/-- **The restriction of a decorated labelling to a disc is decorated** at the right lift of the disc (Lemma 14.55, 'Its
value'): the decorations of a composite and of a juxtaposition contain those of their arms at their lifts. -/
theorem plusDecorated_discAt {S : CouponSignature (plusRD X R ex).letters} {u' v' : List (Fin (plusRD X R ex).letters)}
    {e' : Expr S u' v'} {lab' : 𝒵 → Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) e'}
    {r r' : Equiv.Perm (ClassVariant D DL DR C)} {u v : List (Fin (plusRD X R ex).letters)} {e : Expr S u v}
    {lab : 𝒵 → Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) e} {p : List Step} {W : List (Fin (plusRD X R ex).letters)}
    {o : ℕ} (h : DiscAt (𝐓𝐋𝐔).σ e' lab' r e lab p W o r') (hdec : PlusDecorated ws hE words dflt r e lab) :
    PlusDecorated ws hE words dflt r' e' lab' := by
  induction h with
  | here r => exact hdec
  | compL _ ih => exact ih hdec.1
  | compR _ ih => exact ih hdec.2.1
  | tensL _ ih => exact ih hdec.1
  | tensR _ ih => exact ih hdec.2.1

/-- A decorated labelling of a coupon cast along equal words is decorated. -/
theorem plusDecorated_couponCast {S : CouponSignature (plusRD X R ex).letters} (r : Equiv.Perm (ClassVariant D DL DR C))
    (k : Fin S.coupons) {u v : List (Fin (plusRD X R ex).letters)} (hu : S.input k = u) (hv : S.output k = v)
    (lab : 𝒵 → (plusTDatum X R ex).Perms)
    (h : PlusDecorated ws hE words dflt r (Expr.coupon (S := S) k) lab) :
    PlusDecorated ws hE words dflt r (Expr.couponCast k hu hv)
      (fun z => Expr.couponCastLabel (readers := 𝐫𝐝) k hu hv (lab z)) := by
  subst hu hv
  exact h

section MapSig

variable {S S' : CouponSignature (plusRD X R ex).letters} (f : Fin S.coupons → Fin S'.coupons)
  (hin : ∀ k, S'.input (f k) = S.input k) (hout : ∀ k, S'.output (f k) = S.output k)

theorem plusDecorated_mapSig_comp (r : Equiv.Perm (ClassVariant D DL DR C)) {u v w : List (Fin (plusRD X R ex).letters)}
    (f₁ : Expr S u v) (g₁ : Expr S v w) (lab : 𝒵 → Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) (Expr.comp f₁ g₁))
    (hf : PlusDecorated ws hE words dflt r (Expr.mapSig f hin hout f₁)
      (fun z => Expr.labelsMap (plusTDatum X R ex).Perms (𝐫𝐝) f hin hout f₁ (lab z).2.1))
    (hg : PlusDecorated ws hE words dflt r (Expr.mapSig f hin hout g₁)
      (fun z => Expr.labelsMap (plusTDatum X R ex).Perms (𝐫𝐝) f hin hout g₁ (lab z).2.2))
    (hl : ∀ z, plusInv (le_refl _) (plusX X R ex) ws hE words z →
      (lab z).1 = Expr.top g₁ (lab z).2.2 * plusAct X R ex (nodeTwist (𝐓𝐋𝐔).σ v w r) (Expr.top f₁ (lab z).2.1)) :
    PlusDecorated ws hE words dflt r (Expr.mapSig f hin hout (Expr.comp f₁ g₁))
      (fun z => Expr.labelsMap (plusTDatum X R ex).Perms (𝐫𝐝) f hin hout (Expr.comp f₁ g₁) (lab z)) :=
  ⟨hf, hg, fun z hz => by
    change (lab z).1 = Expr.top (Expr.mapSig f hin hout g₁) (Expr.labelsMap _ _ f hin hout g₁ (lab z).2.2) *
      plusAct X R ex (nodeTwist (𝐓𝐋𝐔).σ v w r)
        (Expr.top (Expr.mapSig f hin hout f₁) (Expr.labelsMap _ _ f hin hout f₁ (lab z).2.1))
    rw [Expr.top_labelsMap, Expr.top_labelsMap]
    exact hl z hz⟩

theorem plusDecorated_mapSig_tensor (r : Equiv.Perm (ClassVariant D DL DR C))
    {u v u₂ v₂ : List (Fin (plusRD X R ex).letters)} (f₁ : Expr S u v) (g₁ : Expr S u₂ v₂)
    (lab : 𝒵 → Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) (Expr.tensor f₁ g₁))
    (hf : PlusDecorated ws hE words dflt (leftLift (𝐓𝐋𝐔).σ v₂ r) (Expr.mapSig f hin hout f₁)
      (fun z => Expr.labelsMap (plusTDatum X R ex).Perms (𝐫𝐝) f hin hout f₁ (lab z).2.1))
    (hg : PlusDecorated ws hE words dflt r (Expr.mapSig f hin hout g₁)
      (fun z => Expr.labelsMap (plusTDatum X R ex).Perms (𝐫𝐝) f hin hout g₁ (lab z).2.2))
    (hl : ∀ z, plusInv (le_refl _) (plusX X R ex) ws hE words z →
      (lab z).1 = Expr.top f₁ (lab z).2.1 *
        plusAct X R ex (nodeTwist (𝐓𝐋𝐔).σ u v (leftLift (𝐓𝐋𝐔).σ v₂ r)) (Expr.top g₁ (lab z).2.2)) :
    PlusDecorated ws hE words dflt r (Expr.mapSig f hin hout (Expr.tensor f₁ g₁))
      (fun z => Expr.labelsMap (plusTDatum X R ex).Perms (𝐫𝐝) f hin hout (Expr.tensor f₁ g₁) (lab z)) :=
  ⟨hf, hg, fun z hz => by
    change (lab z).1 = Expr.top (Expr.mapSig f hin hout f₁) (Expr.labelsMap _ _ f hin hout f₁ (lab z).2.1) *
      plusAct X R ex (nodeTwist (𝐓𝐋𝐔).σ u v (leftLift (𝐓𝐋𝐔).σ v₂ r))
        (Expr.top (Expr.mapSig f hin hout g₁) (Expr.labelsMap _ _ f hin hout g₁ (lab z).2.2))
    rw [Expr.top_labelsMap, Expr.top_labelsMap]
    exact hl z hz⟩

end MapSig

/-- **A decorated labelling read along a map of coupon types keeping their words is decorated.** -/
theorem plusDecorated_mapSig {S S' : CouponSignature (plusRD X R ex).letters} (f : Fin S.coupons → Fin S'.coupons)
    (hin : ∀ k, S'.input (f k) = S.input k) (hout : ∀ k, S'.output (f k) = S.output k) :
    ∀ (r : Equiv.Perm (ClassVariant D DL DR C)) {u v : List (Fin (plusRD X R ex).letters)} (e : Expr S u v)
      (lab : 𝒵 → Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) e),
      PlusDecorated ws hE words dflt r e lab →
        PlusDecorated ws hE words dflt r (Expr.mapSig f hin hout e)
          (fun z => Expr.labelsMap (plusTDatum X R ex).Perms (𝐫𝐝) f hin hout e (lab z))
  | r, _, _, .coupon k, lab, ⟨p, hp⟩ => by
      have e1 : (fun z => Expr.labelsMap (plusTDatum X R ex).Perms (𝐫𝐝) f hin hout (Expr.coupon k) (lab z)) =
          fun z => Expr.couponCastLabel (readers := 𝐫𝐝) (f k) (hin k) (hout k) (lab z) :=
        funext fun z => Expr.labelsMap_coupon f hin hout k (lab z)
      rw [e1]
      refine plusDecorated_couponCast r (f k) (hin k) (hout k) lab ⟨p, fun z hz => ?_⟩
      change plusStored X R ex (lab z) (nodeTwist (𝐓𝐋𝐔).σ (S'.input (f k)) (S'.output (f k)) r) = _
      rw [hin k, hout k]
      exact hp z hz
  | _, _, _, .id _, _, h => h
  | _, _, _, .read _, _, h => h
  | r, _, _, .comp f₁ g₁, lab, h =>
      plusDecorated_mapSig_comp f hin hout r f₁ g₁ lab (plusDecorated_mapSig f hin hout r f₁ _ h.1)
        (plusDecorated_mapSig f hin hout r g₁ _ h.2.1) h.2.2
  | r, _, _, .tensor f₁ g₁, lab, h =>
      plusDecorated_mapSig_tensor f hin hout r f₁ g₁ lab (plusDecorated_mapSig f hin hout _ f₁ _ h.1)
        (plusDecorated_mapSig f hin hout r g₁ _ h.2.1) h.2.2

/-- **A decorated labelling read in the signature with mirrors is decorated** (the signature of Lemma 14.55). -/
theorem plusDecorated_toMirrors (r : Equiv.Perm (ClassVariant D DL DR C)) {u v : List (Fin (plusRD X R ex).letters)}
    (e : Expr (plusRD X R ex).signature u v) (lab : 𝒵 → Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) e)
    (h : PlusDecorated ws hE words dflt r e lab) :
    PlusDecorated ws hE words dflt r ((plusRD X R ex).toMirrors e)
      (fun z => (plusRD X R ex).labelsToMirrors e (lab z)) :=
  plusDecorated_mapSig _ _ _ r e lab h

end SymPlGH.Paper.Section14Record
