module

public import SymPlGH.Paper.Section14DiscTopWords

/-!
# The top label of a decorated disc is a label congruence (proof of Lemma 14.36)

The first entry of the kinds and codes of the labels of an expression at a lift is the code of its top label, of the
kind of a slot permutation (`kenc_getElem_zero_top`). When the kinds and codes of a labelling commute with `φ` on `Inv`
(Lemma 14.54 (ML3)), the block of legs of the code of the top label at `φ(z₁, z₂, z₃)` is `φ` applied to the blocks at
`z₁, z₂, z₃`, and the block determines the code; so the top label is a label congruence on every part of `Inv`
(`top_labelCongruence_of_comm3`). At the expansion `D⁺` this holds for every decorated labelling of a disc
(`plusTop_labelCongruence`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.MovingNames
open SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation SymPlGH.Paper.StepsDiscs SymPlGH.Paper.StepsRing
open SymPlGH.Core (LabelCongruence)
open PlanarCounting.Statement (ExactFieldPresentation)

section Generic

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H]
  (T : LiftedLetters R n H) {S : CouponSignature n} {readers : Fin n → ℕ} {d : ℕ} (code : R.Perms ↪ Fin d)
  (hr : ∀ a, readers a ≤ d)

/-- **The first kind and code of the labels of an expression is the code of its top label**, of the kind of a slot
permutation. -/
theorem kenc_getElem_zero_top (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels R.Perms readers e) :
    (kenc T code hr ρ e ℓ)[0]? = some (LabShape.perm, code (Expr.top e ℓ)) := by
  cases e <;> simp [kenc, LiftedLetters.liftKinds, Expr.encode, Expr.top]

/-- **The top label is a label congruence** on every part of `Inv` when the kinds and codes of the labelling commute
with `φ` on `Inv` (Lemma 14.54 (ML3)): the block of legs of the code of the top label determines the label. -/
theorem top_labelCongruence_of_comm3 {N q : ℕ} {laws : R.Laws} (CL : RecordCodeLegs R laws q)
    (op : Fin q → Fin q → Fin q → Fin q) (ρ : H) {u v : List (Fin n)} (e : Expr S u v)
    (lab : (Fin N → Fin q) → Expr.Labels R.Perms readers e) (Inv : (Fin N → Fin q) → Prop)
    (h : Comm3 (BlockRel (code := code) CL op) (fun z => kenc T code hr ρ e (lab z)) (combineTuple op) Inv)
    (Sup : (Fin N → Fin q) → Prop) (hSup : ∀ z, Sup z → Inv z) :
    LabelCongruence op Sup (fun z => Expr.top e (lab z)) := by
  intro a b c a' b' c' ha hb hc ha' hb' hc' e₁ e₂ e₃
  have hblk : ∀ g : R.Perms, CL.atomBlock code LabShape.perm (code g) = some (CL.resBlock g) := fun g => by
    simp only [RecordCodeLegs.atomBlock, Expr.decodePerm_code]
    rfl
  have k := h a b c (hSup a ha) (hSup b hb) (hSup c hc) 0
  have k' := h a' b' c' (hSup a' ha') (hSup b' hb') (hSup c' hc') 0
  simp only [kenc_getElem_zero_top] at k k'
  have x := k LabShape.perm _ _ _ _ rfl rfl rfl rfl _ _ _ (hblk _) (hblk _) (hblk _)
  have x' := k' LabShape.perm _ _ _ _ rfl rfl rfl rfl _ _ _ (hblk _) (hblk _) (hblk _)
  dsimp only at e₁ e₂ e₃
  rw [← e₁, ← e₂, ← e₃] at x'
  exact code.injective (CL.atomBlock_injective code LabShape.perm _ _ _ x x')

end Generic

section Plus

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

variable (ws : WordProgram) {c : CExpr (plusRD X R ex).signature} {E : Expr (plusRD X R ex).signature [] []}
  {ps : List ℕ} (hE : CExpr.expandVars (plusX X R ex) ws c = some (⟨[], [], E⟩, ps)) (words : List GroupWordNode)

/-- **The top label of a decorated labelling of a disc of `D⁺` is a label congruence** on every part of `Inv`
(Lemma 14.54 (ML3), through Lemma 14.55's hypothesis on the labels, `plus_hdisc`). -/
theorem plusTop_labelCongruence
    {op : Fin (plusTDatum X R ex).slotWidth → Fin (plusTDatum X R ex).slotWidth → Fin (plusTDatum X R ex).slotWidth →
      Fin (plusTDatum X R ex).slotWidth}
    (hmal : IsMalTsev op) (hop : PlusFamilyOp X R ex (le_refl _) op)
    (dflt : (s : Fin (plusLayout (le_refl _) (plusX X R ex) ws hE words).starts) →
      Fin (((plusTDatum X R ex).sortFrame (le_refl _) Finset.univ).size
        ((plusLayout (le_refl _) (plusX X R ex) ws hE words).code s)))
    {S : CouponSignature (plusRD X R ex).letters}
    (r : Equiv.Perm (ClassVariant D DL DR C)) {u v : List (Fin (plusRD X R ex).letters)} (e : Expr S u v)
    (lab : (Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) E (CExpr.selectOf (plusX X R ex) ws hE) j) →
      Fin (plusTDatum X R ex).slotWidth) → Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) e)
    (hdec : PlusDecorated ws hE words dflt r e lab)
    (Sup : (Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) E (CExpr.selectOf (plusX X R ex) ws hE) j) →
      Fin (plusTDatum X R ex).slotWidth) → Prop)
    (hSup : ∀ z, Sup z → plusInv (le_refl _) (plusX X R ex) ws hE words z) :
    LabelCongruence op Sup (fun z => Expr.top e (lab z)) :=
  top_labelCongruence_of_comm3 (𝐓𝐋𝐔) (textLabelCode (plusTDatum X R ex)) (plusReaders_le X R ex)
    (RecordCodeLegs.ofSlots (plusTDatum X R ex) (le_refl _) (plusTD_laws X R ex)) op r e lab _
    (plus_hdisc (words := words) (dflt := dflt) hmal hop r e lab hdec) Sup hSup

end Plus

end SymPlGH.Paper.Section14Record
