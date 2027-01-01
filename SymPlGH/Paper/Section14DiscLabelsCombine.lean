module

public import SymPlGH.Paper.Section14RingLegs
public import SymPlGH.Paper.Section14FamilyExpansion

/-!
# The labels of a disc at three tuples of `Inv` and at their combination (Lemmas 14.54 (ML3), 14.55)

For a labelling `z ↦ lab z` of an expression `e` at a right lift, every label has a kind and a code (`kenc`). If at
every position of `e` the block of the code of `lab z`, for `z` in a set `Z` closed under the combination of tuples by
`φ`, is a block `B z` that combines under `φ` place by place, then the kinds and codes of the labels commute with `φ`
on `Z` (`comm3_kenc_of_blocks`; for one position `blockRel_of_blocks`). At the expansion, with `Z = Inv`, it suffices
that every place of every such block is the free label of a fixed word of the lists of the leaves at a fixed start or
slot (`plusBlock_combine`, by (ML3), `plusInv_ML3`), which gives the hypothesis of Lemma 14.55 on the disc
(`plus_comm3_kenc`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs

open SymPlGH.Evaluation.Odd.Record RecordDatum SymPlGH.Paper.StepsRing SymPlGH.Problem.CaiChen
open PlanarCounting.Statement (ExactFieldPresentation)

section Blocks

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H]
  (T : LiftedLetters R n H) {S : CouponSignature n} {readers : Fin n → ℕ} {d : ℕ} (code : R.Perms ↪ Fin d)
  (hr : ∀ a, readers a ≤ d)

variable {T code hr} in
/-- **The relation of the blocks at one position**: a code whose block on `Z` is a block combining under `φ` place by
place satisfies the relation of the blocks at three points of `Z` and their combination. -/
theorem blockRel_of_blocks {q N : ℕ} {laws : R.Laws} (CL : RecordCodeLegs R laws q) {op : Fin q → Fin q → Fin q → Fin q}
    (Z : (Fin N → Fin q) → Prop) (σ : LabShape R.letters) (c : (Fin N → Fin q) → Fin d)
    (B : (Fin N → Fin q) → Fin (CL.legWidth σ) → Fin q) (hc : ∀ z, Z z → CL.atomBlock code σ (c z) = some (B z))
    (hZ : ∀ z₁ z₂ z₃, Z z₁ → Z z₂ → Z z₃ → Z (combineTuple op z₁ z₂ z₃))
    (hB : ∀ z₁ z₂ z₃, Z z₁ → Z z₂ → Z z₃ → ∀ i, B (combineTuple op z₁ z₂ z₃) i = op (B z₁ i) (B z₂ i) (B z₃ i))
    {z₁ z₂ z₃ : Fin N → Fin q} (h₁ : Z z₁) (h₂ : Z z₂) (h₃ : Z z₃) :
    BlockRel (code := code) CL op (some (σ, c (combineTuple op z₁ z₂ z₃))) (some (σ, c z₁)) (some (σ, c z₂))
      (some (σ, c z₃)) := by
  intro σ' c' c₁ c₂ c₃ e e₁ e₂ e₃ b₁ b₂ b₃ hb₁ hb₂ hb₃
  simp only [Option.some.injEq, Prod.mk.injEq] at e e₁ e₂ e₃
  obtain ⟨rfl, rfl⟩ := e
  obtain ⟨-, rfl⟩ := e₁
  obtain ⟨-, rfl⟩ := e₂
  obtain ⟨-, rfl⟩ := e₃
  rw [hc _ h₁] at hb₁
  rw [hc _ h₂] at hb₂
  rw [hc _ h₃] at hb₃
  obtain rfl := Option.some.inj hb₁
  obtain rfl := Option.some.inj hb₂
  obtain rfl := Option.some.inj hb₃
  rw [hc _ (hZ _ _ _ h₁ h₂ h₃)]
  exact congrArg some (funext fun i => hB _ _ _ h₁ h₂ h₃ i)

/-- **The kinds and codes of a labelling commute with `φ` on `Z`** when at every position the block of the code is a
block combining under `φ` place by place on `Z`. -/
theorem comm3_kenc_of_blocks {q N : ℕ} {laws : R.Laws} (CL : RecordCodeLegs R laws q)
    {op : Fin q → Fin q → Fin q → Fin q} (ρ : H) {u v : List (Fin n)} (e : Expr S u v)
    (lab : (Fin N → Fin q) → Expr.Labels R.Perms readers e) (Z : (Fin N → Fin q) → Prop)
    (hZ : ∀ z₁ z₂ z₃, Z z₁ → Z z₂ → Z z₃ → Z (combineTuple op z₁ z₂ z₃))
    (hblk : ∀ (j : ℕ) (hj : j < Expr.arity e), ∃ B : (Fin N → Fin q) →
        Fin (CL.legWidth ((T.liftKinds ρ e)[j]'(by rw [T.length_liftKinds]; exact hj))) → Fin q,
      (∀ z, Z z → CL.atomBlock code ((T.liftKinds ρ e)[j]'(by rw [T.length_liftKinds]; exact hj))
        ((Expr.encode code hr e (lab z))[j]'(by rw [Expr.length_encode]; exact hj)) = some (B z)) ∧
      ∀ z₁ z₂ z₃, Z z₁ → Z z₂ → Z z₃ → ∀ i, B (combineTuple op z₁ z₂ z₃) i = op (B z₁ i) (B z₂ i) (B z₃ i)) :
    Comm3 (BlockRel (code := code) CL op) (fun z => kenc T code hr ρ e (lab z)) (combineTuple op) Z := by
  intro z₁ z₂ z₃ h₁ h₂ h₃ j
  by_cases hj : j < Expr.arity e
  · simp only [kenc_getElem? T code hr ρ e _ j hj]
    obtain ⟨B, hc, hB⟩ := hblk j hj
    exact blockRel_of_blocks CL Z _ (fun z => (Expr.encode code hr e (lab z))[j]'(by rw [Expr.length_encode]; exact hj))
      B hc hZ hB h₁ h₂ h₃
  · have hn : (kenc T code hr ρ e (lab (combineTuple op z₁ z₂ z₃)))[j]? = none :=
      List.getElem?_eq_none (by rw [length_kenc]; omega)
    rw [hn]
    intro σ c c₁ c₂ c₃ h
    exact absurd h (by simp)

end Blocks

end SymPlGH.Paper.StepsDiscs

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.MovingNames
open SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation SymPlGH.Paper.StepsDiscs SymPlGH.Paper.StepsRing
open scoped BigOperators

attribute [local instance] SymPlGH.Evaluation.Odd.Record.Expr.labelsFintype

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
/-- The code legs of the typed datum of the expansion on its slots. -/
local notation "𝐂𝐋" => RecordCodeLegs.ofSlots (plusTDatum X R ex) (le_refl _) (plusTD_laws X R ex)

attribute [local instance] Classical.propDecidable

section Combine

variable (ws : WordProgram) {c : CExpr (plusRD X R ex).signature} {E : Expr (plusRD X R ex).signature [] []}
  {ps : List ℕ} (hE : CExpr.expandVars (plusX X R ex) ws c = some (⟨[], [], E⟩, ps))
  {op : Fin (plusTDatum X R ex).slotWidth → Fin (plusTDatum X R ex).slotWidth → Fin (plusTDatum X R ex).slotWidth →
    Fin (plusTDatum X R ex).slotWidth}

/-- **`Inv` is closed under the combination of tuples by `φ`** (ML1). -/
theorem plusInv_combine (hmal : IsMalTsev op) (hop : PlusFamilyOp X R ex (le_refl _) op) (words : List GroupWordNode)
    {z₁ z₂ z₃ : Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) E (CExpr.selectOf (plusX X R ex) ws hE) j) →
      Fin (plusTDatum X R ex).slotWidth}
    (h₁ : plusInv (le_refl _) (plusX X R ex) ws hE words z₁) (h₂ : plusInv (le_refl _) (plusX X R ex) ws hE words z₂)
    (h₃ : plusInv (le_refl _) (plusX X R ex) ws hE words z₃) :
    plusInv (le_refl _) (plusX X R ex) ws hE words (combineTuple op z₁ z₂ z₃) :=
  plusInv_preserved (le_refl _) (plusX X R ex) ws hE hmal hop words _ _ _ h₁ h₂ h₃

/-- **A block of free labels combines under `φ` on `Inv`** (ML3, `plusInv_ML3`): if every place of the block at a point
of `Inv` is the free label, at that point, of a fixed word of the lists of the leaves at a fixed start or slot, the
block at the combination of three points of `Inv` is `φ` of the three blocks, place by place. -/
theorem plusBlock_combine (hmal : IsMalTsev op) (hop : PlusFamilyOp X R ex (le_refl _) op) (words : List GroupWordNode)
    (dflt : (s : Fin (plusLayout (le_refl _) (plusX X R ex) ws hE words).starts) →
      Fin (((plusTDatum X R ex).sortFrame (le_refl _) Finset.univ).size
        ((plusLayout (le_refl _) (plusX X R ex) ws hE words).code s)))
    {w : ℕ} (B : (Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) E
      (CExpr.selectOf (plusX X R ex) ws hE) j) → Fin (plusTDatum X R ex).slotWidth) → Fin w →
        Fin (plusTDatum X R ex).slotWidth)
    (hrep : ∀ i, ∃ (W : FreeGroup ℕ) (s : Fin (plusLayout (le_refl _) (plusX X R ex) ws hE words).starts ⊕
        ((plusTDatum X R ex).sortFrame (le_refl _) Finset.univ).Slot),
      ∀ z, plusInv (le_refl _) (plusX X R ex) ws hE words z →
        B z i = (plusLayout (le_refl _) (plusX X R ex) ws hE words).freeLabel W s dflt z)
    (z₁ z₂ z₃ : Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) E
      (CExpr.selectOf (plusX X R ex) ws hE) j) → Fin (plusTDatum X R ex).slotWidth)
    (h₁ : plusInv (le_refl _) (plusX X R ex) ws hE words z₁) (h₂ : plusInv (le_refl _) (plusX X R ex) ws hE words z₂)
    (h₃ : plusInv (le_refl _) (plusX X R ex) ws hE words z₃) (i : Fin w) :
    B (combineTuple op z₁ z₂ z₃) i = op (B z₁ i) (B z₂ i) (B z₃ i) := by
  obtain ⟨W, s, hs⟩ := hrep i
  rw [hs _ (plusInv_combine ws hE hmal hop words h₁ h₂ h₃), hs _ h₁, hs _ h₂, hs _ h₃]
  exact plusInv_ML3 (le_refl _) (plusX X R ex) ws hE hmal hop words W s dflt h₁ h₂ h₃

/-- **The kinds and codes of a labelling of an expression commute with `φ` on `Inv`** (ML3; the hypothesis of
Lemma 14.55 on the labels of a disc), when at every position of the expression the block of the code of `lab z`, for
`z` in `Inv`, is a block every place of which is the free label of a fixed word of the lists of the leaves at a fixed
start or slot. -/
theorem plus_comm3_kenc (hmal : IsMalTsev op) (hop : PlusFamilyOp X R ex (le_refl _) op) (words : List GroupWordNode)
    (dflt : (s : Fin (plusLayout (le_refl _) (plusX X R ex) ws hE words).starts) →
      Fin (((plusTDatum X R ex).sortFrame (le_refl _) Finset.univ).size
        ((plusLayout (le_refl _) (plusX X R ex) ws hE words).code s)))
    (ρ : Equiv.Perm (ClassVariant D DL DR C)) {S : CouponSignature (plusRD X R ex).letters}
    {u v : List (Fin (plusRD X R ex).letters)} (e : Expr S u v)
    (lab : (Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) E
      (CExpr.selectOf (plusX X R ex) ws hE) j) → Fin (plusTDatum X R ex).slotWidth) →
        Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) e)
    (hblk : ∀ (j : ℕ) (hj : j < Expr.arity e), ∃ B : (Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) E
        (CExpr.selectOf (plusX X R ex) ws hE) j) → Fin (plusTDatum X R ex).slotWidth) →
        Fin ((𝐂𝐋).legWidth (((𝐓𝐋𝐔).liftKinds ρ e)[j]'(by rw [(𝐓𝐋𝐔).length_liftKinds]; exact hj))) →
          Fin (plusTDatum X R ex).slotWidth,
      (∀ z, plusInv (le_refl _) (plusX X R ex) ws hE words z →
        (𝐂𝐋).atomBlock (textLabelCode (plusTDatum X R ex))
          (((𝐓𝐋𝐔).liftKinds ρ e)[j]'(by rw [(𝐓𝐋𝐔).length_liftKinds]; exact hj))
          ((Expr.encode (textLabelCode (plusTDatum X R ex)) (plusReaders_le X R ex) e (lab z))[j]'(by
            rw [Expr.length_encode]; exact hj)) = some (B z)) ∧
      ∀ i, ∃ (W : FreeGroup ℕ) (s : Fin (plusLayout (le_refl _) (plusX X R ex) ws hE words).starts ⊕
          ((plusTDatum X R ex).sortFrame (le_refl _) Finset.univ).Slot),
        ∀ z, plusInv (le_refl _) (plusX X R ex) ws hE words z →
          B z i = (plusLayout (le_refl _) (plusX X R ex) ws hE words).freeLabel W s dflt z) :
    Comm3 (BlockRel (code := textLabelCode (plusTDatum X R ex)) (𝐂𝐋) op)
      (fun z => kenc (𝐓𝐋𝐔) (textLabelCode (plusTDatum X R ex)) (plusReaders_le X R ex) ρ e (lab z))
      (combineTuple op) (plusInv (le_refl _) (plusX X R ex) ws hE words) := by
  refine comm3_kenc_of_blocks (𝐓𝐋𝐔) (textLabelCode (plusTDatum X R ex)) (plusReaders_le X R ex) (𝐂𝐋) ρ e lab _
    (fun _ _ _ h₁ h₂ h₃ => plusInv_combine ws hE hmal hop words h₁ h₂ h₃) fun j hj => ?_
  obtain ⟨B, hc, hrep⟩ := hblk j hj
  exact ⟨B, hc, fun z₁ z₂ z₃ h₁ h₂ h₃ i => plusBlock_combine ws hE hmal hop words dflt B hrep z₁ z₂ z₃ h₁ h₂ h₃ i⟩

end Combine

end SymPlGH.Paper.Section14Record
