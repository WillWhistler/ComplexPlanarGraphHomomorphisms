module

public import SymPlGH.Paper.Section14MovingNamesRun
/-!
# Lemma 14.54 at the operation `φ` of finite type (Section 14.10)

Let the datum have finite type (a cyclic presentation of finite raw type). Then the operation `φ` of the expansion
exists (`plusOpRun`, Lemma 12.1(b) at the family of Lemma 14.35, every coupon of `D⁺` being zero or a bank member):
a Mal'tsev operation preserving the supports of all members of the family of the labelled frame. At `φ`:

* `PlusListsAt`: **(ML2)–(ML5)** at the permitted lists of every coupon at every class, read on the slots of the
  sorts, and (ML4) at the points of `Inv` of every closed text of the expansion;
* `lemma_14_54_phi`: **Lemma 14.54**: `φ` exists, (ML2)–(ML5) hold at `φ`, and at every closed record of the run of
  Lemma 14.23 (ML1) holds at `φ` (`Lemma1454AtOp`), `F` vanishes outside `Inv` (`Lemma1454At`), and the maps of (ML3),
  "in particular", are words of the layout whose labels commute with `φ` (`Lemma1454WordsAt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.MovingNames

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
open SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation
open SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute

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

/-- The lifted letters of the typed datum of the expansion. -/
local notation "𝐓𝐋" => routeLifted (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X)
/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)

/-- The slot label of the expansion, at its own slot width. -/
local notation "𝐥𝐛" => slotLabel (plusTDatum X R ex) (le_refl _)
/-- The slot blocks of the expansion, at its own slot width. -/
local notation "𝐬𝐛" => (plusTDatum X R ex).slotBlock (le_refl _)

attribute [local instance] Classical.propDecidable in
/-- **(ML2)–(ML5) at an operation `op` on the slots of the expansion** (Lemma 14.54), at the permitted lists of every
coupon `k` at every class `β`, the numbers of a wire being the slots of one sort:
* (ML2) the place-by-place combination `g` of three permitted lists of one leaf is permitted, carries the combination
  of three numbers of one wire to the combination of their images, and the same holds for the inverses;
* (ML3) a product of permitted lists of leaves and of their inverses, in a fixed order, read value by value, commutes
  with `op` (a start being a slot of the first sort, a fixed number the case of three equal slots);
* (ML4) every such product commutes with `op` on the slots of one sort, and so does the bijection that such a product
  takes at a point of `Inv` of a closed text of the expansion;
* (ML5) two permitted lists of one leaf that agree at one number of a wire agree at every number of that wire. -/
def PlusListsAt (op : Fin (plusTDatum X R ex).slotWidth → Fin (plusTDatum X R ex).slotWidth →
    Fin (plusTDatum X R ex).slotWidth → Fin (plusTDatum X R ex).slotWidth) : Prop :=
  -- (ML2)
  (∀ k β {g₁ g₂ g₃ : (plusTDatum X R ex).Perms}, g₁ ∈ plusPermitted k β → g₂ ∈ plusPermitted k β →
    g₃ ∈ plusPermitted k β →
    ∃ g ∈ plusPermitted k β, (∀ p, 𝐬𝐛 g p = op (𝐬𝐛 g₁ p) (𝐬𝐛 g₂ p) (𝐬𝐛 g₃ p)) ∧
      (∀ (s : (plusTDatum X R ex).sorts) (i₁ i₂ i₃ i : Fin ((plusTDatum X R ex).slots s)),
        𝐥𝐛 ⟨s, i⟩ = op (𝐥𝐛 ⟨s, i₁⟩) (𝐥𝐛 ⟨s, i₂⟩) (𝐥𝐛 ⟨s, i₃⟩) →
        𝐥𝐛 (plusMove k β g ⟨s, i⟩) = op (𝐥𝐛 (plusMove k β g₁ ⟨s, i₁⟩))
          (𝐥𝐛 (plusMove k β g₂ ⟨s, i₂⟩)) (𝐥𝐛 (plusMove k β g₃ ⟨s, i₃⟩))) ∧
      ∀ (s : (plusTDatum X R ex).sorts) {y₁ y₂ y₃ y : Σ s, Fin ((plusTDatum X R ex).slots s)},
        y₁ ∈ sortSlots (plusTDatum X R ex) (plusPi X R ex (plusCouponTwist k β) s) →
        y₂ ∈ sortSlots (plusTDatum X R ex) (plusPi X R ex (plusCouponTwist k β) s) →
        y₃ ∈ sortSlots (plusTDatum X R ex) (plusPi X R ex (plusCouponTwist k β) s) →
        𝐥𝐛 y = op (𝐥𝐛 y₁) (𝐥𝐛 y₂) (𝐥𝐛 y₃) →
        𝐥𝐛 ((plusMove k β g).symm y) = op (𝐥𝐛 ((plusMove k β g₁).symm y₁))
          (𝐥𝐛 ((plusMove k β g₂).symm y₂)) (𝐥𝐛 ((plusMove k β g₃).symm y₃))) ∧
  -- (ML3)
  (∀ (r : ℕ) (k : Fin r → Fin (plusRD X R ex).signature.coupons) (β : ∀ _ : Fin r, (𝐓𝐋).ExtClass (plusML X R ex))
    (inv : Fin r → Bool) (w : Fin (r + 1) → (plusTDatum X R ex).sorts),
    (∀ j, w j.succ = plusFactorSort (k j) (β j) (inv j) (w j.castSucc)) →
    ∀ (g₁ g₂ g₃ g : Fin r → (plusTDatum X R ex).Perms), (∀ j, g₁ j ∈ plusPermitted (k j) (β j)) →
    (∀ j, g₂ j ∈ plusPermitted (k j) (β j)) → (∀ j, g₃ j ∈ plusPermitted (k j) (β j)) →
    (∀ j, g j ∈ plusPermitted (k j) (β j)) →
    (∀ j p, 𝐬𝐛 (g j) p = op (𝐬𝐛 (g₁ j) p) (𝐬𝐛 (g₂ j) p) (𝐬𝐛 (g₃ j) p)) →
    ∀ {x₁ x₂ x₃ x : Σ s, Fin ((plusTDatum X R ex).slots s)}, x₁.1 = w 0 → x₂.1 = w 0 → x₃.1 = w 0 → x.1 = w 0 →
    𝐥𝐛 x = op (𝐥𝐛 x₁) (𝐥𝐛 x₂) (𝐥𝐛 x₃) →
    (chain r (fun j => plusFactor (k j) (β j) (inv j) (g j)) x).1 = w (Fin.last r) ∧
    𝐥𝐛 (chain r (fun j => plusFactor (k j) (β j) (inv j) (g j)) x) =
      op (𝐥𝐛 (chain r (fun j => plusFactor (k j) (β j) (inv j) (g₁ j)) x₁))
        (𝐥𝐛 (chain r (fun j => plusFactor (k j) (β j) (inv j) (g₂ j)) x₂))
        (𝐥𝐛 (chain r (fun j => plusFactor (k j) (β j) (inv j) (g₃ j)) x₃))) ∧
  -- (ML4), products of permitted lists
  (∀ (r : ℕ) (k : Fin r → Fin (plusRD X R ex).signature.coupons) (β : ∀ _ : Fin r, (𝐓𝐋).ExtClass (plusML X R ex))
    (inv : Fin r → Bool) (w : Fin (r + 1) → (plusTDatum X R ex).sorts),
    (∀ j, w j.succ = plusFactorSort (k j) (β j) (inv j) (w j.castSucc)) →
    ∀ (g : Fin r → (plusTDatum X R ex).Perms), (∀ j, g j ∈ plusPermitted (k j) (β j)) →
    ∀ {x₁ x₂ x₃ x : Σ s, Fin ((plusTDatum X R ex).slots s)}, x₁.1 = w 0 → x₂.1 = w 0 → x₃.1 = w 0 → x.1 = w 0 →
    𝐥𝐛 x = op (𝐥𝐛 x₁) (𝐥𝐛 x₂) (𝐥𝐛 x₃) →
    𝐥𝐛 (chain r (fun j => plusFactor (k j) (β j) (inv j) (g j)) x) =
      op (𝐥𝐛 (chain r (fun j => plusFactor (k j) (β j) (inv j) (g j)) x₁))
        (𝐥𝐛 (chain r (fun j => plusFactor (k j) (β j) (inv j) (g j)) x₂))
        (𝐥𝐛 (chain r (fun j => plusFactor (k j) (β j) (inv j) (g j)) x₃))) ∧
  -- (ML4), the bijections taken at the points of `Inv`
  (∀ (Xe : CompressedExpansion (plusRD X R ex).signature) (ws : WordProgram) {c : CExpr (plusRD X R ex).signature}
    {e₀ : OExpr (plusRD X R ex).signature [] []} {ps : List ℕ} (hE : CExpr.expandVars Xe ws c = some (⟨[], [], e₀⟩, ps))
    (words : List GroupWordNode) (W : FreeGroup ℕ)
    {z : Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) e₀ (CExpr.selectOf Xe ws hE) j) →
      Fin (plusTDatum X R ex).slotWidth},
    plusInv (le_refl _) Xe ws hE words z →
    ∃ lists pos, (plusLayout (le_refl _) Xe ws hE words).Reads z lists pos ∧
      ∀ x₁ x₂ x₃ x : ((plusTDatum X R ex).sortFrame (le_refl _) Finset.univ).Slot, x₁.1 = x.1 → x₂.1 = x.1 →
        x₃.1 = x.1 →
        ((plusTDatum X R ex).sortFrame (le_refl _) Finset.univ).label x =
          op (((plusTDatum X R ex).sortFrame (le_refl _) Finset.univ).label x₁)
            (((plusTDatum X R ex).sortFrame (le_refl _) Finset.univ).label x₂)
            (((plusTDatum X R ex).sortFrame (le_refl _) Finset.univ).label x₃) →
        ((plusTDatum X R ex).sortFrame (le_refl _) Finset.univ).label
            (FreeGroup.lift ((plusLayout (le_refl _) Xe ws hE words).leafOf lists) W x) =
          op (((plusTDatum X R ex).sortFrame (le_refl _) Finset.univ).label
              (FreeGroup.lift ((plusLayout (le_refl _) Xe ws hE words).leafOf lists) W x₁))
            (((plusTDatum X R ex).sortFrame (le_refl _) Finset.univ).label
              (FreeGroup.lift ((plusLayout (le_refl _) Xe ws hE words).leafOf lists) W x₂))
            (((plusTDatum X R ex).sortFrame (le_refl _) Finset.univ).label
              (FreeGroup.lift ((plusLayout (le_refl _) Xe ws hE words).leafOf lists) W x₃))) ∧
  -- (ML5)
  ∀ k β (s : (plusTDatum X R ex).sorts) {g h : (plusTDatum X R ex).Perms}, g ∈ plusPermitted k β →
    h ∈ plusPermitted k β → ∀ a : Fin ((plusTDatum X R ex).slots s),
    plusMove k β g ⟨s, a⟩ = plusMove k β h ⟨s, a⟩ →
    ∀ b : Fin ((plusTDatum X R ex).slots s), plusMove k β g ⟨s, b⟩ = plusMove k β h ⟨s, b⟩

/-- **(ML2)–(ML5) hold at every Mal'tsev operation preserving the supports of the family of the labelled frame.** -/
theorem plusListsAt_of
    {op : Fin (plusTDatum X R ex).slotWidth → Fin (plusTDatum X R ex).slotWidth →
      Fin (plusTDatum X R ex).slotWidth → Fin (plusTDatum X R ex).slotWidth}
    (hmal : IsMalTsev op) (hop : PlusFamilyOp X R ex (le_refl _) op) : PlusListsAt X R ex op := by
  refine ⟨fun k β g₁ g₂ g₃ h₁ h₂ h₃ => ?_, fun r k β inv w hw g₁ g₂ g₃ g h₁ h₂ h₃ hg hcomb x₁ x₂ x₃ x hx₁ hx₂ hx₃ hx e =>
      plus_ML3 hop r k β inv w hw g₁ g₂ g₃ g h₁ h₂ h₃ hg hcomb hx₁ hx₂ hx₃ hx e,
    fun r k β inv w hw g hg x₁ x₂ x₃ x hx₁ hx₂ hx₃ hx e => plus_ML4 hop hmal r k β inv w hw g hg hx₁ hx₂ hx₃ hx e,
    fun Xe ws c e₀ ps hE words W z hz => plusInv_ML4 (le_refl _) Xe ws hE hmal hop words W hz,
    fun k β s g h hg hh a hagree b => plus_ML5 k β hop hmal s hg hh a hagree b⟩
  obtain ⟨g, hg, hcomb⟩ := plus_ML2_permitted k β hop h₁ h₂ h₃
  exact ⟨g, hg, hcomb, fun s i₁ i₂ i₃ i hi => plus_ML2 k β hop s h₁ h₂ h₃ hcomb i₁ i₂ i₃ i hi,
    fun s y₁ y₂ y₃ y hy₁ hy₂ hy₃ hyc => plus_ML2_inv k β hop s h₁ h₂ h₃ hcomb hy₁ hy₂ hy₃ hyc⟩

variable {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

/-- **Lemma 14.54 at finite type, at every closed record of the run of Lemma 14.23.** Let the datum have finite type
(a cyclic presentation `Cp₀` of finite raw type). Then there is an operation `φ` on the slots of the expansion `D⁺`, a
Mal'tsev operation preserving the supports of all members of the family of the labelled frame, at which (ML2)–(ML5)
hold, and at every closed record `r` of the run: (ML1) the set `Inv` of the text of the expansion of `r` is preserved
by `φ` and has the witness set printed by the grouped frame printer, which one polynomial-time program computes from
the input (`lemma_14_54_frameProgram`); the table `F` vanishes outside `Inv`; and (ML3), "in particular": the lists of
the discs, the bijections `a_o`, `b₁`, `b₂`, `b` of Lemma 14.47 and the bijections of the labelled leaves of the
program are fixed words in the leaves of the root, at every point of `Inv` free words of the lists of the layout whose
labels commute with `φ`. -/
theorem lemma_14_54_phi (S : Section14Concrete X Cp) (Cp₀ : FramedCyclicPresentation D period)
    (finite : Cp₀.HasFiniteRawType) :
    ∃ φ, IsMalTsev φ ∧ PlusFamilyOp X (routeTyping X) (concExtra X) (le_refl _) φ ∧
      PlusListsAt X (routeTyping X) (concExtra X) φ ∧
      ∀ {x : Input D} {r : Record} {root : ℕ}, (S.pieces.run x).outcome = some (r, root) →
        Lemma1454AtOp X Cp r φ ∧ Lemma1454At X Cp r ∧ Lemma1454WordsAt X Cp r := by
  obtain ⟨hmal, hop⟩ := plusOp_spec X (routeTyping X) (concExtra X) Cp₀ finite
    (plusTD_couponsMem X (routeBlocks X) (routeBanks X))
  exact ⟨plusOpRun X Cp₀ finite, hmal, hop, plusListsAt_of X (routeTyping X) (concExtra X) hmal hop,
    fun h => ⟨(lemma_14_54 X S Cp₀ finite h).1, lemma_14_54_concrete X S h, (lemma_14_54 X S Cp₀ finite h).2⟩⟩

end SymPlGH.Paper.MovingNames
