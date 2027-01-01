module

public import SymPlGH.Paper.Section14DiscTopWords
public import SymPlGH.Paper.Section14PlusDiscRuleShapesC2Bands
public import SymPlGH.Paper.Section14PlusDatumLines
public import SymPlGH.Paper.Section14RecordPlusEntryTupleTables

/-!
# The top label of the expansion of a wrap by a band at decorated labels (proof of Lemma 14.36, Rule 2)

At a decorated labelling (Lemma 14.55) of the expansion `bandX Xs Y` of a wrap by a band, on `Inv`, the decorations
force the label at every composite and juxtaposition from the labels of its arms, and the identities carry `1`; when
the nested read cups carry the top label `1`, the top label of the expansion is the top label of the wrapped disc at
its labels (`plusDecorated_bandX_top`): the identities of the band are twisted trivially, and the cups contribute `1`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.MovingNames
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

local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)
local notation "𝐫𝐝" => fun a => (plusRD X R ex).readerCount a

variable {ws : WordProgram} {c : CExpr (plusRD X R ex).signature} {E : Expr (plusRD X R ex).signature [] []}
  {ps : List ℕ} {hE : CExpr.expandVars (plusX X R ex) ws c = some (⟨[], [], E⟩, ps)} {words : List GroupWordNode}
  {dflt : (s : Fin (plusLayout (le_refl _) (plusX X R ex) ws hE words).starts) →
    Fin (((plusTDatum X R ex).sortFrame (le_refl _) Finset.univ).size
      ((plusLayout (le_refl _) (plusX X R ex) ws hE words).code s))}
  {S : CouponSignature (plusRD X R ex).letters}

local notation "𝒵" => Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) E (CExpr.selectOf (plusX X R ex) ws hE) j) →
  Fin (plusTDatum X R ex).slotWidth
local notation "𝐈𝐧𝐯" => plusInv (le_refl _) (plusX X R ex) ws hE words

/-- **The identities of a word carry the top label `1`** at a decorated labelling, on `Inv`. -/
theorem plusDecorated_idsE_top : ∀ (r : Equiv.Perm (ClassVariant D DL DR C)) (w : List (Fin (plusRD X R ex).letters))
    (lab : 𝒵 → Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) (idsE (S := S) w)),
    PlusDecorated ws hE words dflt r (idsE (S := S) w) lab → ∀ z, 𝐈𝐧𝐯 z → Expr.top (idsE (S := S) w) (lab z) = 1
  | _, [], _, h, z, hz => h z hz
  | _, [_], _, h, z, hz => h z hz
  | r, a :: a' :: w, lab, h, z, hz => by
      obtain ⟨h1, h2, h3⟩ := h
      change (lab z).1 = 1
      rw [h3 z hz, plusDecorated_idsE_top _ (a' :: w) _ h2 z hz, plusAct_unit, mul_one]
      exact h1 z hz

/-- **A composite with its first arm at the top label `1`** has the top label of its second arm, on `Inv`. -/
theorem plusDecorated_comp_top_one {r : Equiv.Perm (ClassVariant D DL DR C)} {u v w : List (Fin (plusRD X R ex).letters)}
    {f : Expr S u v} {g : Expr S v w} {lab : 𝒵 → Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) (Expr.comp f g)}
    (h : PlusDecorated ws hE words dflt r (Expr.comp f g) lab) {z : 𝒵} (hz : 𝐈𝐧𝐯 z)
    (hf : Expr.top f (lab z).2.1 = 1) : Expr.top (Expr.comp f g) (lab z) = Expr.top g (lab z).2.2 := by
  change (lab z).1 = _
  rw [h.2.2 z hz, hf, plusAct_unit, mul_one]

/-- **A juxtaposition with its second arm at the top label `1`** has the top label of its first arm, on `Inv`. -/
theorem plusDecorated_tensor_top_right_one {r : Equiv.Perm (ClassVariant D DL DR C)}
    {u v u' v' : List (Fin (plusRD X R ex).letters)} {f : Expr S u v} {g : Expr S u' v'}
    {lab : 𝒵 → Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) (Expr.tensor f g)}
    (h : PlusDecorated ws hE words dflt r (Expr.tensor f g) lab) {z : 𝒵} (hz : 𝐈𝐧𝐯 z)
    (hg : Expr.top g (lab z).2.2 = 1) : Expr.top (Expr.tensor f g) (lab z) = Expr.top f (lab z).2.1 := by
  change (lab z).1 = _
  rw [h.2.2 z hz, hg, plusAct_unit, mul_one]

/-- **A juxtaposition with its first arm an identity at the top label `1`** has the top label of its second arm, on
`Inv` (the twist of the node of the identity is `1`). -/
theorem plusDecorated_tensor_top_left_id {r : Equiv.Perm (ClassVariant D DL DR C)}
    {u u' v' : List (Fin (plusRD X R ex).letters)} {f : Expr S u u} {g : Expr S u' v'}
    {lab : 𝒵 → Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) (Expr.tensor f g)}
    (h : PlusDecorated ws hE words dflt r (Expr.tensor f g) lab) {z : 𝒵} (hz : 𝐈𝐧𝐯 z)
    (hf : Expr.top f (lab z).2.1 = 1) : Expr.top (Expr.tensor f g) (lab z) = Expr.top g (lab z).2.2 := by
  change (lab z).1 = _
  rw [h.2.2 z hz, hf, one_mul, nodeTwist_self, plusAct_one]

/-- A decorated labelling of an expression read on an equal source word: the expression is decorated at the labels
read back, with the same top label. -/
theorem plusDecorated_castSource {r : Equiv.Perm (ClassVariant D DL DR C)} {u u' v : List (Fin (plusRD X R ex).letters)}
    (h : u = u') (e : Expr S u v)
    (lab : 𝒵 → Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) (SymPlGH.Record.Direct.castSource h e))
    (hd : PlusDecorated ws hE words dflt r (SymPlGH.Record.Direct.castSource h e) lab) :
    PlusDecorated ws hE words dflt r e (fun z => castSourceLabInv h e (lab z)) ∧
      ∀ z, Expr.top (SymPlGH.Record.Direct.castSource h e) (lab z) = Expr.top e (castSourceLabInv h e (lab z)) := by
  subst h
  exact ⟨hd, fun _ => rfl⟩

/-- **The top label of the expansion of a wrap by a band is the top label of the wrapped disc** at a decorated
labelling, on `Inv`, when the nested read cups carry the top label `1`. -/
theorem plusDecorated_bandX_top {ι : Type} {fa fb : ι → Fin (plusRD X R ex).letters} (rc : ∀ x, Expr S [] [fa x, fb x])
    (Xs : List ι) {w : List (Fin (plusRD X R ex).letters)} (Y : Expr S [] w) (r : Equiv.Perm (ClassVariant D DL DR C))
    (lab : 𝒵 → Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) (bandX rc Xs Y))
    (hd : PlusDecorated ws hE words dflt r (bandX rc Xs Y) lab) {z : 𝒵} (hz : 𝐈𝐧𝐯 z)
    (hcup : Expr.top (bandCupE rc Xs) (lab z).2.1.2.2 = 1) :
    Expr.top (bandX rc Xs Y) (lab z) = Expr.top Y (bandInner rc Xs Y (lab z)) := by
  rw [plusDecorated_comp_top_one hd hz (by
    rw [plusDecorated_tensor_top_left_id hd.1 hz (hd.1.1 z hz)]
    exact hcup)]
  have hB := plusDecorated_castSource _ _ _ hd.2.1
  rw [hB.2 z]
  have hB' := hB.1
  rw [plusDecorated_comp_top_one hB' hz (by
    rw [plusDecorated_tensor_top_right_one hB'.1 hz (plusDecorated_idsE_top _ _ _ hB'.1.2.1 z hz)]
    exact plusDecorated_idsE_top _ _ _ hB'.1.1 z hz)]
  rw [plusDecorated_tensor_top_left_id hB'.2.1 hz (plusDecorated_idsE_top _ _ _ hB'.2.1.1 z hz)]
  rw [plusDecorated_tensor_top_right_one hB'.2.1.2.1 hz (plusDecorated_idsE_top _ _ _ hB'.2.1.2.1.2.1 z hz)]
  rfl

end SymPlGH.Paper.Section14Record
