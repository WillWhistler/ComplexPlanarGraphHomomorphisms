module

public import SymPlGH.Paper.Section14PlusKeyFacts
public import SymPlGH.Even.Direct.Route.RouteStepFacts

/-!
# The top labels of the discs of the keys of the fold (proof of Lemma 14.36, Rule 1)

The top label of the disc of a key at a tuple is the label at the root of the restriction of the labelling of the root
to the position of the key (`plusKeyDisc_top`): the readers at the numbers of the front carry `1` at their root and the
composite of the expansion with them has the twist of a node with equal words. It depends on the position alone, not on
the station.

On `Inv`, at a disc of Rule 1, `comp Λ (T_{Δ₁} ⊗ ⋯ ⊗ T_{Δₘ})`, the decorations (Lemma 14.55) force the label at every
composite and juxtaposition from the labels of its arms, and an identity carries `1`. So the top label of the disc is
computed from the top labels of the discs of its body and the top label of its local tensor:
`g_Δ = g_{Δ₁} ⋯ g_{Δₘ} g_Λ`, each factor moved by the twist of its node (`bodyTopF`, `plusKey_rule1_top`).

* `subAt`, `DiscAt.subAt_eq`, `subAt_append`: the labelled subexpression at a position, and positions in a subexpression;
* `plusDecorated_idPorts_top`: an identity of ports carries `1` at its root on `Inv`;
* `plusDecorated_body_top`, `plusDecorated_rule1_top`: the top label of the expansion of a body and of a disc of Rule 1;
* `plusKeyDisc_top`: the top label of the disc of a key is the top label of the restriction of the root at its position;
* `plusKey_rule1_top`: **the top label of a key of Rule 1 from the top labels of the keys of the discs of its body**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record SymPlGH.Record.Direct SymPlGH.NativeOwner
open SymPlGH.Paper.StepsDiscs
open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.Paper.MovingNames SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit

/-! ## The labelled subexpression at a position -/

section SubAt

variable {n : ℕ} {S : CouponSignature n} {G Z : Type} {readers : Fin n → ℕ}

/-- **The labelled subexpression at a position** of a labelled expression; none when the position does not exist. -/
def subAt : {u v : List (Fin n)} → (e : Expr S u v) → (Z → Expr.Labels G readers e) → List Step →
    Option (Σ u' : List (Fin n), Σ v' : List (Fin n), Σ e' : Expr S u' v', Z → Expr.Labels G readers e')
  | _, _, e, lab, [] => some ⟨_, _, e, lab⟩
  | _, _, Evaluation.Odd.Record.Expr.comp f _, lab, Step.compL :: p => subAt f (fun z => (lab z).2.1) p
  | _, _, Evaluation.Odd.Record.Expr.comp _ g, lab, Step.compR :: p => subAt g (fun z => (lab z).2.2) p
  | _, _, Evaluation.Odd.Record.Expr.tensor f _, lab, Step.tens_l :: p => subAt f (fun z => (lab z).2.1) p
  | _, _, Evaluation.Odd.Record.Expr.tensor _ g, lab, Step.tens_r :: p => subAt g (fun z => (lab z).2.2) p
  | _, _, _, _, _ :: _ => none

theorem subAt_nil {u v : List (Fin n)} (e : Expr S u v) (lab : Z → Expr.Labels G readers e) :
    subAt e lab [] = some ⟨_, _, e, lab⟩ := by
  cases e <;> rfl

/-- **A position inside the subexpression at a position** is the concatenated position. -/
theorem subAt_append : ∀ (p q : List Step) {u v : List (Fin n)} (e : Expr S u v) (lab : Z → Expr.Labels G readers e),
    subAt e lab (p ++ q) = (subAt e lab p).bind fun x => subAt x.2.2.1 x.2.2.2 q
  | [], q, _, _, e, lab => by rw [List.nil_append, subAt_nil, Option.bind_some]
  | Step.compL :: p, q, _, _, e, lab => by
      cases e <;> simp only [List.cons_append, subAt, Option.bind_none]
      exact subAt_append p q _ _
  | Step.compR :: p, q, _, _, e, lab => by
      cases e <;> simp only [List.cons_append, subAt, Option.bind_none]
      exact subAt_append p q _ _
  | Step.tens_l :: p, q, _, _, e, lab => by
      cases e <;> simp only [List.cons_append, subAt, Option.bind_none]
      exact subAt_append p q _ _
  | Step.tens_r :: p, q, _, _, e, lab => by
      cases e <;> simp only [List.cons_append, subAt, Option.bind_none]
      exact subAt_append p q _ _

/-- The subexpression of a disc standing at a position is the subexpression at that position. -/
theorem DiscAt.subAt_eq {H' : Type} [Group H'] {σ' : Fin n → H'} {u' v' : List (Fin n)} {e' : Expr S u' v'}
    {lab' : Z → Expr.Labels G readers e'} {r r' : H'} {u v : List (Fin n)} {e : Expr S u v}
    {lab : Z → Expr.Labels G readers e} {p : List Step} {W : List (Fin n)} {o : ℕ}
    (hD : DiscAt σ' e' lab' r e lab p W o r') : subAt e lab p = some ⟨_, _, e', lab'⟩ := by
  induction hD with
  | here r => exact subAt_nil _ _
  | compL _ ih => exact ih
  | compR _ ih => exact ih
  | tensL _ ih => exact ih
  | tensR _ ih => exact ih

variable [One G]

/-- **The top label of a labelled subexpression at a tuple**, `1` for none. -/
def optTop : Option (Σ u' : List (Fin n), Σ v' : List (Fin n), Σ e' : Expr S u' v', Z → Expr.Labels G readers e') →
    Z → G
  | some x, z => Expr.top x.2.2.1 (x.2.2.2 z)
  | none, _ => 1

end SubAt

/-! ## The top of a body from the tops of its discs -/

section BodyTop

variable {W A : Type} (K : Kinds W A) {n : ℕ} {H : Type} [Group H] (σ : Fin n → H) {G : Type} [Monoid G]
  (act : H → G → G) (lo : W → Fin n)

/-- **The discs of a construction (C1) with their positions in the juxtaposition of its body.** -/
def bodyDiscPaths : Body W A → List (Disc W A × List Step)
  | .nil => []
  | .disc d r => (d, [Step.tens_l]) :: (bodyDiscPaths r).map fun x => (x.1, Step.tens_r :: x.2)
  | .leg _ r => (bodyDiscPaths r).map fun x => (x.1, Step.tens_r :: x.2)

/-- **The top label of the juxtaposition of a body from the top labels of its discs** at the right lift `r`
(Lemma 14.55): the product of the tops of the discs, from the left, each later factor moved by the twist of the node of
its left neighbour at its lift; the legs carry `1`. -/
def bodyTopF (r : H) : Body W A → List G → G
  | .nil, _ => 1
  | .disc d b, ts => ts.headD 1 *
      act (nodeTwist σ (d.port.map lo) ((d.front K).map lo) (leftLift σ ((b.front K).map lo) r)) (bodyTopF r b ts.tail)
  | .leg _ b, ts => bodyTopF r b ts

end BodyTop

/-! ## The tops of decorated expansions -/

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}

section Decorated

variable {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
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
  (Cat : PlusCatalogue (plusDataAt X R ex)) (ws' : WordProgram) {dimE : ℕ → ℕ}

/-- The tuples of positions of the text. -/
local notation "𝒵" => Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) E
  (CExpr.selectOf (plusX X R ex) ws hE) j) → Fin (plusTDatum X R ex).slotWidth

/-- Every lift fixes the identity slot permutation. -/
theorem plusAct_fix_one (t : Equiv.Perm (ClassVariant D DL DR C)) : plusAct X R ex t 1 = 1 :=
  act_one_of_slotTwist (plusSlotTwist X R ex) t

set_option maxHeartbeats 1000000 in
/-- **An identity of ports carries `1` at its root** on `Inv` (Lemma 14.55): its expansion is a juxtaposition of
identities. -/
theorem plusDecorated_idPorts_top : ∀ (pts : List (ℕ × Bool)) (r : Equiv.Perm (ClassVariant D DL DR C))
    {u v : List (Fin (plusRD X R ex).letters)} (e : Expr (plusRD X R ex).signature u v) (pe : List ℕ)
    (lab : 𝒵 → Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) e),
    CExpr.expandVars (plusX X R ex) (Cat.plusProgram ws') (Cat.idPorts ws' pts) = some (⟨u, v, e⟩, pe) →
    PlusDecorated ws hE words dflt r e lab → ∀ z, plusInv (le_refl _) (plusX X R ex) ws hE words z →
      Expr.top e (lab z) = 1
  | [], r, u, v, e, pe, lab, he, hd, z, hz => by
      rw [PlusCatalogue.idPorts] at he
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨he, -⟩ := he
      cases he
      exact hd z hz
  | [_], r, u, v, e, pe, lab, he, hd, z, hz => by
      rw [PlusCatalogue.idPorts] at he
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨he, -⟩ := he
      cases he
      exact hd z hz
  | p₁ :: p₂ :: pts, r, u, v, e, pe, lab, he, hd, z, hz => by
      change CExpr.expandVars _ _ (CExpr.tensor _ _) = _ at he
      obtain ⟨u₀, v₀, u₂, v₂, e₁, e₂, pf, pg, hf, hg, hE', -⟩ := expandVars_tensor_inv he
      cases hE'
      obtain ⟨hd₁, hd₂, htop⟩ := hd
      have h₁ : Expr.top e₁ (lab z).2.1 = 1 := by
        simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hf
        obtain ⟨hf, -⟩ := hf
        cases hf
        exact hd₁ z hz
      have h₂ := plusDecorated_idPorts_top (p₂ :: pts) r e₂ pg (fun z => (lab z).2.2) hg hd₂ z hz
      change (lab z).1 = 1
      rw [htop z hz, h₁, h₂, plusAct_fix_one, one_mul]

/-- The kinds of the terms over a program. -/
local notation "𝐊" => plusKinds Cat ws'

set_option maxHeartbeats 4000000 in
/-- **The top label of the expansion of a body** on `Inv` (Lemma 14.55): at a decorated labelling at the right lift `r`,
the top label of the juxtaposition of the discs and legs of a construction (C1) is `bodyTopF` of the top labels of the
subexpressions at the positions of its discs. -/
theorem plusDecorated_body_top (h : PieceHyps Cat ws' dimE) :
    ∀ (b : Body Letter (Section14Composite.Piece (plusDataAt X R ex))) (r : Equiv.Perm (ClassVariant D DL DR C))
      {u v : List (Fin (plusRD X R ex).letters)} (e : Expr (plusRD X R ex).signature u v) (pe : List ℕ)
      (lab : 𝒵 → Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) e), b.Valid 𝐊 → PartsDen Cat ws' (b.term 𝐊) →
      CExpr.expandVars (plusX X R ex) (Cat.plusProgram ws') (flatten Cat ws' (b.term 𝐊)) = some (⟨u, v, e⟩, pe) →
      PlusDecorated ws hE words dflt r e lab → ∀ z, plusInv (le_refl _) (plusX X R ex) ws hE words z →
        Expr.top e (lab z) = bodyTopF 𝐊 (𝐓𝐋𝐔).σ (plusAct X R ex) (plusX X R ex).letterOf r b
          ((bodyDiscPaths b).map fun x => optTop (subAt e lab x.2) z)
  | .nil, r, u, v, e, pe, lab, _, _, he, hd, z, hz => by
      change CExpr.expandVars _ _ (Cat.idPorts ws' _) = _ at he
      exact plusDecorated_idPorts_top Cat ws' _ r e pe lab he hd z hz
  | .leg w b, r, u, v, e, pe, lab, hv, hdb, he, hd, z, hz => by
      change CExpr.expandVars _ _ (CExpr.tensor (Cat.idPorts ws' _) (flatten Cat ws' (b.term 𝐊))) = _ at he
      obtain ⟨u₀, v₀, u₂, v₂, e₁, e₂, pf, pg, hf, hg, hE', -⟩ := expandVars_tensor_inv he
      cases hE'
      obtain ⟨hd₁, hd₂, htop⟩ := hd
      have hw := expandVars_tgt_eq h (partsDen_tensor_iff.mp hdb).1 (t := Term.ident w) trivial hf
      obtain ⟨rfl, rfl⟩ := hw
      have h₁ := plusDecorated_idPorts_top Cat ws' _ _ e₁ pf _ hf hd₁ z hz
      have ih := plusDecorated_body_top h b r e₂ pg (fun z => (lab z).2.2) hv (partsDen_tensor_iff.mp hdb).2 hg hd₂ z hz
      change (lab z).1 = _
      rw [htop z hz, h₁, one_mul]
      simp only [Term.src, Term.tgt]
      have e1 : ∀ (A : List (Fin (plusRD X R ex).letters)) r' g,
          plusAct X R ex (nodeTwist (𝐓𝐋𝐔).σ A A r') g = g := fun A r' g => by rw [nodeTwist_self, plusAct_one]
      refine (e1 _ _ _).trans ?_
      rw [ih]
      simp only [bodyTopF, bodyDiscPaths, List.map_map, Function.comp_def]
      rfl
  | .disc d b, r, u, v, e, pe, lab, hv, hdb, he, hd, z, hz => by
      change CExpr.expandVars _ _ (CExpr.tensor (flatten Cat ws' (d.term 𝐊)) (flatten Cat ws' (b.term 𝐊))) = _ at he
      obtain ⟨u₀, v₀, u₂, v₂, e₁, e₂, pf, pg, hf, hg, hE', -⟩ := expandVars_tensor_inv he
      cases hE'
      obtain ⟨hd₁, hd₂, htop⟩ := hd
      obtain ⟨hdt, hds, hdf⟩ := Disc.term_typed 𝐊 d hv.1
      obtain ⟨hbt, -, hbf⟩ := Body.term_typed 𝐊 b hv.2
      obtain ⟨rfl, rfl⟩ := expandVars_tgt_eq h (partsDen_tensor_iff.mp hdb).1 hdt hf
      obtain ⟨-, rfl⟩ := expandVars_tgt_eq h (partsDen_tensor_iff.mp hdb).2 hbt hg
      have ih := plusDecorated_body_top h b r e₂ pg (fun z => (lab z).2.2) hv.2 (partsDen_tensor_iff.mp hdb).2 hg hd₂
        z hz
      change (lab z).1 = _
      rw [htop z hz, ih]
      simp only [bodyTopF, bodyDiscPaths, List.map_cons, List.map_map, Function.comp_def, List.headD_cons,
        List.tail_cons]
      congr 1
      · exact (congrArg (fun o => optTop o z) (subAt_nil e₁ (fun z => (lab z).2.1))).symm
      · simp only [hds, hdf, hbf]
        rfl

set_option maxHeartbeats 4000000 in
/-- **The top label of a disc of Rule 1** on `Inv` (Lemma 14.55): at a decorated labelling at the right lift `r` of the
expansion of `comp Λ (T_{Δ₁} ⊗ ⋯ ⊗ T_{Δₘ})`, the top label is the top label of the body (`bodyTopF` of the top labels
at the positions of its discs) times the top label of the local tensor moved by the twist of the composite. -/
theorem plusDecorated_rule1_top (h : PieceHyps Cat ws' dimE) (pt : Word)
    (l : Term Letter (Section14Composite.Piece (plusDataAt X R ex)))
    (b : Body Letter (Section14Composite.Piece (plusDataAt X R ex))) (hv : (Disc.local pt (some l) b).Valid 𝐊)
    (hdd : PartsDen Cat ws' ((Disc.local pt (some l) b).term 𝐊)) (r : Equiv.Perm (ClassVariant D DL DR C))
    {u v : List (Fin (plusRD X R ex).letters)} (e : Expr (plusRD X R ex).signature u v) (pe : List ℕ)
    (lab : 𝒵 → Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) e)
    (he : CExpr.expandVars (plusX X R ex) (Cat.plusProgram ws')
      (flatten Cat ws' ((Disc.local pt (some l) b).term 𝐊)) = some (⟨u, v, e⟩, pe))
    (hd : PlusDecorated ws hE words dflt r e lab) (z : 𝒵) (hz : plusInv (le_refl _) (plusX X R ex) ws hE words z) :
    Expr.top e (lab z) = bodyTopF 𝐊 (𝐓𝐋𝐔).σ (plusAct X R ex) (plusX X R ex).letterOf r b
        ((bodyDiscPaths b).map fun x => optTop (subAt e lab (Step.compR :: x.2)) z) *
      plusAct X R ex (nodeTwist (𝐓𝐋𝐔).σ (b.src.map (plusX X R ex).letterOf)
        ((b.front 𝐊).map (plusX X R ex).letterOf) r) (optTop (subAt e lab [Step.compL]) z) := by
  change CExpr.expandVars _ _ (CExpr.comp (flatten Cat ws' l) (flatten Cat ws' (b.term 𝐊))) = _ at he
  have hdd' : PartsDen Cat ws' (Term.comp l (b.term 𝐊)) := hdd
  obtain ⟨hb, -, hlt, -, hltgt, -⟩ := hv
  obtain ⟨u₀, v₀, w₀, eΛ, eb, pΛ, pb, hΛ, hbe, hE', -⟩ := expandVars_comp_inv he
  cases hE'
  obtain ⟨hdΛ, hdb, htop⟩ := hd
  obtain ⟨hbt, -, hbf⟩ := Body.term_typed 𝐊 b hb
  obtain ⟨-, rfl⟩ := expandVars_tgt_eq h (partsDen_comp_iff.mp hdd').1 hlt hΛ
  obtain ⟨-, rfl⟩ := expandVars_tgt_eq h (partsDen_comp_iff.mp hdd').2 hbt hbe
  have hbody := plusDecorated_body_top Cat ws' h b r eb pb (fun z => (lab z).2.2) hb (partsDen_comp_iff.mp hdd').2 hbe
    hdb z hz
  change (lab z).1 = _
  rw [htop z hz, hbody]
  congr 1
  simp only [hltgt, hbf]
  exact congrArg _ (congrArg (fun o => optTop o z) (subAt_nil eΛ (fun z => (lab z).2.1))).symm

end Decorated

/-! ## The top labels of the keys -/

section Keys

variable (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

set_option quotPrecheck false
set_option hygiene false

/-- The lifted letters of the expansion of the run on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
/-- The readers of the letters of the untyped datum. -/
local notation "𝐫𝐝" => fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a
local notation "𝐚𝐜𝐭" => plusAct X (routeTyping X) (concExtra X)
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐏" => (plusTDatum X (routeTyping X) (concExtra X)).Perms
/-- The kinds of the terms over the program of a record. -/
local notation "𝐊" r₀ => plusKinds (concreteCat X) (Record.program r₀)

/-- **The readers at fixed numbers carry `1` at their root.** -/
theorem top_readsLabN_plus {S : CouponSignature (𝐔).letters} (ρ : Equiv.Perm (ClassVariant D DL DR C)) :
    ∀ (ls : List (Fin (𝐔).letters)) (f : ℕ → ∀ a, Fin ((𝐫𝐝) a)),
      Expr.top (readsOn (S := S) ls) (readsLabN (𝐓𝐋𝐔) S (𝐚𝐜𝐭) ρ ls f) = 1
  | [], _ => rfl
  | a :: w, f => by
      change (1 : 𝐏) * (𝐚𝐜𝐭) _ (Expr.top (readsOn (S := S) w) (readsLabN (𝐓𝐋𝐔) S (𝐚𝐜𝐭) ρ w (fun k => f (k + 1)))) = 1
      rw [top_readsLabN_plus ρ w, plusAct_fix_one, one_mul]

variable {words : List GroupWordNode}
  (hid : (r₀ : Record) → (t : PlusClosedText X Cp r₀) → PlusTextTuple X r₀ t → ℕ → Fin (textLabelCount 𝐓𝐃))
  (fr : PlusDiscKey X → ℕ → ∀ a, Fin ((𝐫𝐝) a))
  (dfl : (r₀ : Record) → (t : PlusClosedText X Cp r₀) →
    (s : Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀) t.hE words).starts) →
      Fin (((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _) Finset.univ).size
        ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀) t.hE words).code s)))

/-- **The top label of the disc of a key at a tuple**: the top label of the image of its expression in the signature
with mirrors at the labelling by the tuples. -/
abbrev plusKeyDiscTopZ (r₀ : Record) (t : PlusClosedText X Cp r₀) (k : PlusDiscKey X) (z : PlusTextTuple X r₀ t) : 𝐏 :=
  Expr.top ((𝐔).toMirrors (plusKeyDisc X hid fr dfl r₀ t k (words := words)).expr)
    ((𝐔).labelsToMirrors (plusKeyDisc X hid fr dfl r₀ t k (words := words)).expr
      ((plusKeyDisc X hid fr dfl r₀ t k (words := words)).labZ z))

set_option maxHeartbeats 4000000 in
/-- **The top label of the disc of a key is the top label of the restriction of the root at its position** (Lemma
14.55): the readers at the numbers of the front carry `1` and the composite with them has equal words; so the top label
does not depend on the station of the key. -/
theorem plusKeyDisc_top (r₀ : Record) (t : PlusClosedText X Cp r₀) (k : PlusDiscKey X)
    (hex : ∃ d : PlusDiscAtData X r₀ t, d.Valid (hid r₀ t) k) (z : PlusTextTuple X r₀ t) :
    plusKeyDiscTopZ X hid fr dfl r₀ t k z (words := words) =
      optTop (subAt t.E (plusRootLab (runWs X Cp r₀) t.hE (hid r₀ t)) k.2.1) z := by
  unfold plusKeyDiscTopZ
  rw [plusKeyDisc_eq X hid fr dfl hex, DiscAt.subAt_eq hex.choose_spec.2]
  refine (Expr.top_labelsMap (G := 𝐏) (readers := 𝐫𝐝) (𝐔).embedIdx (𝐔).input_embedIdx (𝐔).output_embedIdx
    (frontReadE hex.choose.e) _).trans ?_
  change Expr.top (readsOn hex.choose.v) (readsLabN (𝐓𝐋𝐔) (𝐔).signature (𝐚𝐜𝐭) k.2.2.1 hex.choose.v (fr k)) *
    (𝐚𝐜𝐭) (nodeTwist (𝐓𝐋𝐔).σ hex.choose.v hex.choose.v k.2.2.1) (Expr.top hex.choose.e (hex.choose.lab z)) = _
  rw [top_readsLabN_plus, nodeTwist_self, plusAct_one, one_mul]
  rfl

set_option maxHeartbeats 4000000 in
/-- **The top label of the disc of a key at the labels of the text** named by a tuple is its top label at the tuple. -/
theorem plusKeyDisc_topK (r₀ : Record) (t : PlusClosedText X Cp r₀) (k : PlusDiscKey X)
    (hex : ∃ d : PlusDiscAtData X r₀ t, d.Valid (hid r₀ t) k) {z : PlusTextTuple X r₀ t} {ℓ : PlusTextLab X r₀ t}
    (hz : plusLab (runWs X Cp r₀) t.hE z = some ℓ) :
    Expr.top ((𝐔).toMirrors (plusKeyDisc X hid fr dfl r₀ t k (words := words)).expr)
        ((𝐔).labelsToMirrors (plusKeyDisc X hid fr dfl r₀ t k (words := words)).expr
          ((plusKeyDisc X hid fr dfl r₀ t k (words := words)).labK ℓ)) =
      plusKeyDiscTopZ X hid fr dfl r₀ t k z (words := words) := by
  unfold plusKeyDiscTopZ
  rw [plusKeyDisc_eq X hid fr dfl hex]
  change Expr.top _ ((𝐔).labelsToMirrors _ (frontReadLab (𝐓𝐋𝐔) (𝐚𝐜𝐭) k.2.2.1 hex.choose.e
    (plusDiscLabK X hex.choose ℓ) (fr k))) = Expr.top _ ((𝐔).labelsToMirrors _ (frontReadLab (𝐓𝐋𝐔) (𝐚𝐜𝐭) k.2.2.1
      hex.choose.e (hex.choose.lab z) (fr k)))
  unfold plusDiscLabK
  rw [ofPlusLab_spec (runWs X Cp r₀) t.hE hex.choose.lab _ hz]

set_option maxHeartbeats 4000000 in
/-- **The top label at the position of a key of Rule 1** on `Inv` (Lemma 14.55, the top `g_Δ = g_{Δ₁} ⋯ g_{Δₘ} g_Λ`):
let the disc of the key be `.local p (some l) b` and its lift the right lift of the disc standing at its position.
Then the top label of the restriction of the root at the position is `bodyTopF`, at the lift of the key, of the top
labels at the positions of the discs of the body, times the top label at the position of the local tensor moved by the
twist of the composite. -/
theorem plusKey_rule1_top {r₀ : Record} {t : PlusClosedText X Cp r₀} (pt : Word)
    (l : Term Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))))
    (b : Body Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))))
    (p : List Step) (ω : Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks)
    (hex : ∃ d : PlusDiscAtData X r₀ t, d.Valid (hid r₀ t) (Disc.local pt (some l) b, p, ω))
    (hlift : ∀ d : PlusDiscAtData X r₀ t, d.Valid (hid r₀ t) (Disc.local pt (some l) b, p, ω) →
      ω.1 = leftLift (𝐓𝐋𝐔).σ d.W 1)
    {dimE : ℕ → ℕ} (h : PieceHyps (concreteCat X) r₀.program dimE)
    (hv : (Disc.local pt (some l) b).Valid (𝐊 r₀))
    (hdd : PartsDen (concreteCat X) r₀.program ((Disc.local pt (some l) b).term (𝐊 r₀)))
    (hh : PlusHiddenNamed (runWs X Cp r₀) t.hE words (dfl r₀ t) (hid r₀ t)) (z : PlusTextTuple X r₀ t)
    (hz : plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀) t.hE words z) :
    optTop (subAt t.E (plusRootLab (runWs X Cp r₀) t.hE (hid r₀ t)) p) z =
      bodyTopF (𝐊 r₀) (𝐓𝐋𝐔).σ (𝐚𝐜𝐭) (plusX X (routeTyping X) (concExtra X)).letterOf ω.1 b
          ((bodyDiscPaths b).map fun x =>
            optTop (subAt t.E (plusRootLab (runWs X Cp r₀) t.hE (hid r₀ t)) (p ++ Step.compR :: x.2)) z) *
        (𝐚𝐜𝐭) (nodeTwist (𝐓𝐋𝐔).σ (b.src.map (plusX X (routeTyping X) (concExtra X)).letterOf)
          ((b.front (𝐊 r₀)).map (plusX X (routeTyping X) (concExtra X)).letterOf) ω.1)
          (optTop (subAt t.E (plusRootLab (runWs X Cp r₀) t.hE (hid r₀ t)) (p ++ [Step.compL])) z) := by
  obtain ⟨d, hd⟩ := hex
  have hs := DiscAt.subAt_eq hd.2
  have hdec := plusDecorated_discAt hd.2 (plusRootLab_decorated (hid r₀ t) hh)
  rw [← hlift d hd] at hdec
  simp only [subAt_append, hs, Option.bind_some]
  exact plusDecorated_rule1_top (concreteCat X) r₀.program h pt l b hv hdd ω.1 d.e d.ps d.lab hd.1 hdec z hz

set_option maxHeartbeats 4000000 in
/-- **The top label of a key of Rule 1 from the top labels of the keys of the discs of its body** (Lemma 14.55, in
the proof of Lemma 14.36; the top `g_Δ = g_{Δ₁} ⋯ g_{Δₘ} g_Λ`): on `Inv`, when the key and the keys of the discs of its
body (at any stations) have the data of discs at their positions, the top label of the key is `bodyTopF`, at its lift,
of the top labels of the keys of the discs of its body, times the top label at the position of its local tensor moved
by the twist of the composite. -/
theorem plusKey_rule1_keyTop {r₀ : Record} {t : PlusClosedText X Cp r₀} (pt : Word)
    (l : Term Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))))
    (b : Body Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))))
    (p : List Step) (ω : Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks)
    (ωs : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))) × List Step →
      Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks)
    (hex : ∃ d : PlusDiscAtData X r₀ t, d.Valid (hid r₀ t) (Disc.local pt (some l) b, p, ω))
    (hexs : ∀ x ∈ bodyDiscPaths b, ∃ d : PlusDiscAtData X r₀ t, d.Valid (hid r₀ t) (x.1, p ++ Step.compR :: x.2, ωs x))
    (hlift : ∀ d : PlusDiscAtData X r₀ t, d.Valid (hid r₀ t) (Disc.local pt (some l) b, p, ω) →
      ω.1 = leftLift (𝐓𝐋𝐔).σ d.W 1)
    {dimE : ℕ → ℕ} (h : PieceHyps (concreteCat X) r₀.program dimE)
    (hv : (Disc.local pt (some l) b).Valid (𝐊 r₀))
    (hdd : PartsDen (concreteCat X) r₀.program ((Disc.local pt (some l) b).term (𝐊 r₀)))
    (hh : PlusHiddenNamed (runWs X Cp r₀) t.hE words (dfl r₀ t) (hid r₀ t)) (z : PlusTextTuple X r₀ t)
    (hz : plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r₀) t.hE words z) :
    plusKeyDiscTopZ X hid fr dfl r₀ t (Disc.local pt (some l) b, p, ω) z (words := words) =
      bodyTopF (𝐊 r₀) (𝐓𝐋𝐔).σ (𝐚𝐜𝐭) (plusX X (routeTyping X) (concExtra X)).letterOf ω.1 b
          ((bodyDiscPaths b).map fun x =>
            plusKeyDiscTopZ X hid fr dfl r₀ t (x.1, p ++ Step.compR :: x.2, ωs x) z (words := words)) *
        (𝐚𝐜𝐭) (nodeTwist (𝐓𝐋𝐔).σ (b.src.map (plusX X (routeTyping X) (concExtra X)).letterOf)
          ((b.front (𝐊 r₀)).map (plusX X (routeTyping X) (concExtra X)).letterOf) ω.1)
          (optTop (subAt t.E (plusRootLab (runWs X Cp r₀) t.hE (hid r₀ t)) (p ++ [Step.compL])) z) := by
  rw [plusKeyDisc_top X hid fr dfl r₀ t _ hex z,
    plusKey_rule1_top X hid dfl pt l b p ω hex hlift h hv hdd hh z hz]
  congr 2
  refine List.map_congr_left fun x hx => ?_
  exact (plusKeyDisc_top X hid fr dfl r₀ t _ (hexs x hx) z).symm

end Keys

end SymPlGH.Paper.Section14Record
