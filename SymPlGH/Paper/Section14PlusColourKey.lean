module

public import SymPlGH.Paper.Section14PlusColourDrop
public import SymPlGH.Paper.Section14PlusKeyFrontVars

/-!
# The decorations of an expression with readers replaced by identities (proof of Lemma 14.36, the colour summands)

A decorated labelling (Lemma 14.55) gives every reader the list `1` on `Inv`; so, read down to the expression with the
readers at given coordinates replaced by identities (`dropReads`, `dropLab`), it is again decorated: an identity carries
`1`, and the composites and juxtapositions carry the lists forced by the tops of their arms, which are kept
(`top_dropLab`). This is `plusDecorated_dropReads`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.MovingNames
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Decorations

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}

section Generic

variable {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {R : RouteTyping} {ex : List PlusKey}

set_option quotPrecheck false
set_option hygiene false

/-- The section of the field of the letters. -/
local notation "𝐟" => rangeSection (routeLetters X).K
/-- The conjugation of the field of the letters. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X R ex (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a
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

set_option maxHeartbeats 4000000 in
/-- **A decorated labelling read down to the expression with readers replaced by identities is decorated**
(Lemma 14.55). -/
theorem plusDecorated_dropReads {S : CouponSignature (plusRD X R ex).letters} :
    ∀ (P : ℕ → Bool) (r : Equiv.Perm (ClassVariant D DL DR C)) {u v : List (Fin (plusRD X R ex).letters)}
      (e : Expr S u v) (lab : 𝒵 → Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) e),
      PlusDecorated ws hE words dflt r e lab →
        PlusDecorated ws hE words dflt r (dropReads P e) (fun z => dropLab P e (lab z))
  | _, _, _, _, .coupon _, _, h => h
  | _, _, _, _, .id _, _, h => h
  | P, r, _, _, .read a, lab, h => by
      change PlusDecorated ws hE words dflt r (readOrId (S := S) (P 1) a) (fun z => readOrIdLab (P 1) a (lab z))
      generalize P 1 = b
      cases b with
      | true => exact fun z hz => h.1 z hz
      | false => exact h
  | P, r, _, _, .comp f g, lab, h => by
      obtain ⟨hf, hg, htop⟩ := h
      refine ⟨plusDecorated_dropReads _ r f _ hf, plusDecorated_dropReads _ r g _ hg, fun z hz => ?_⟩
      change (lab z).1 = Expr.top (dropReads _ g) (dropLab _ g (lab z).2.2) *
        plusAct X R ex _ (Expr.top (dropReads _ f) (dropLab _ f (lab z).2.1))
      rw [top_dropLab, top_dropLab]
      exact htop z hz
  | P, r, _, _, .tensor f g, lab, h => by
      obtain ⟨hf, hg, htop⟩ := h
      refine ⟨plusDecorated_dropReads _ _ f _ hf, plusDecorated_dropReads _ r g _ hg, fun z hz => ?_⟩
      change (lab z).1 = Expr.top (dropReads _ f) (dropLab _ f (lab z).2.1) *
        plusAct X R ex _ (Expr.top (dropReads _ g) (dropLab _ g (lab z).2.2))
      rw [top_dropLab, top_dropLab]
      exact htop z hz

end Generic

end SymPlGH.Paper.Section14Record
