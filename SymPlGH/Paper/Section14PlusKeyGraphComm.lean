module

public import SymPlGH.Paper.Section14PlusKeyGraphMul
public import SymPlGH.Paper.Section14DiscTopWords

/-! # From slot graphs on the leaves to the code blocks of the entire expression -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.MovingNames
open SymPlGH.Paper.Section14Composite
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

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation SymPlGH.Paper.StepsDiscs SymPlGH.Paper.StepsRing

section Generic

variable {L' : ExactFieldPresentation} {RT : RecordDatum L'}
  {op : Fin RT.slotWidth → Fin RT.slotWidth → Fin RT.slotWidth → Fin RT.slotWidth}

/-- The diagonal at the inverse twist recovers the desired column of the untwisted block. -/
theorem SlotWord4.slotBlock {H : Type} {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))}
    {g₁ g₂ g₃ g : RT.Perms} {t : H}
    (h : SlotWord4 RT op (twSlotList τ g₁ t) (twSlotList τ g₂ t) (twSlotList τ g₃ t) (twSlotList τ g t))
    (hmal : IsMalTsev op) (j : Fin RT.slotWidth) :
    RT.slotBlock (le_refl _) g j =
      op (RT.slotBlock (le_refl _) g₁ j) (RT.slotBlock (le_refl _) g₂ j) (RT.slotBlock (le_refl _) g₃ j) := by
  have hd : ∀ x : Σ s, Fin (RT.slots s), RT.globalSlot (twSlotList τ g t x) =
      op (RT.globalSlot (twSlotList τ g₁ t x)) (RT.globalSlot (twSlotList τ g₂ t x))
        (RT.globalSlot (twSlotList τ g₃ t x)) := fun x =>
    h x.1 x.2 x.2 x.2 x.2 (hmal.1 _ _).symm
  specialize hd ((τ t).symm (RT.slotAt j))
  simp only [twSlotList, Equiv.trans_apply, Equiv.apply_symm_apply] at hd
  exact hd

theorem ReaderCodes4.global {a : Fin RT.letters} {i₁ i₂ i₃ i : Fin (RT.readerCount a)}
    (h : ReaderCodes4 RT op a i₁.val i₂.val i₃.val i.val) :
    RT.globalSlot ⟨RT.letterSort a, RT.readerSlot a i⟩ =
      op (RT.globalSlot ⟨RT.letterSort a, RT.readerSlot a i₁⟩)
        (RT.globalSlot ⟨RT.letterSort a, RT.readerSlot a i₂⟩)
        (RT.globalSlot ⟨RT.letterSort a, RT.readerSlot a i₃⟩) := by
  obtain ⟨j₁, j₂, j₃, j, h₁, h₂, h₃, h₀, hg⟩ := h
  rw [Fin.ext h₁, Fin.ext h₂, Fin.ext h₃, Fin.ext h₀]
  exact hg

private theorem blockComm_singleton {N d : ℕ} {laws : RT.Laws}
    (CL : RecordCodeLegs RT laws RT.slotWidth) (code : RT.Perms ↪ Fin d)
    (Z : (Fin N → Fin RT.slotWidth) → Prop)
    (hZ : ∀ z₁ z₂ z₃, Z z₁ → Z z₂ → Z z₃ → Z (combineTuple op z₁ z₂ z₃))
    (σ : LabShape RT.letters) (c : (Fin N → Fin RT.slotWidth) → Fin d)
    (B : (Fin N → Fin RT.slotWidth) → Fin (CL.legWidth σ) → Fin RT.slotWidth)
    (hc : ∀ z, Z z → CL.atomBlock code σ (c z) = some (B z))
    (hB : ∀ z₁ z₂ z₃, Z z₁ → Z z₂ → Z z₃ → ∀ i, B (combineTuple op z₁ z₂ z₃) i = op (B z₁ i) (B z₂ i) (B z₃ i)) :
    Comm3 (BlockRel (code := code) CL op) (fun z => [(σ, c z)]) (combineTuple op) Z := by
  intro z₁ z₂ z₃ h₁ h₂ h₃ j
  cases j with
  | zero => exact blockRel_of_blocks CL Z σ c B hc hZ hB h₁ h₂ h₃
  | succ j => intro _ _ _ _ _ h; simp at h

end Generic

local notation "𝐓𝐃" => plusTDatum X R ex
local notation "𝐂𝐋" => RecordCodeLegs.ofSlots 𝐓𝐃 (le_refl _) (plusTD_laws X R ex)
local notation "𝐁" => BlockRel (code := textLabelCode 𝐓𝐃) 𝐂𝐋 op
local notation "𝐙" => plusInv (le_refl _) (plusX X R ex) ws hE words
local notation "𝐂" => combineTuple op
local notation "𝐆" => CommOn4 (SlotWord4 𝐓𝐃 op)
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X R ex (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a

variable {ws : WordProgram} {c : CExpr (plusRD X R ex).signature} {E : Expr (plusRD X R ex).signature [] []}
  {ps : List ℕ} {hE : CExpr.expandVars (plusX X R ex) ws c = some (⟨[], [], E⟩, ps)} {words : List GroupWordNode}
  {op : Fin (𝐓𝐃).slotWidth → Fin (𝐓𝐃).slotWidth → Fin (𝐓𝐃).slotWidth → Fin (𝐓𝐃).slotWidth}

private theorem plusGraph_perm (hmal : IsMalTsev op) (hop : PlusFamilyOp X R ex (le_refl _) op)
    (g : (𝒵) → (𝐓𝐃).Perms) (t : Equiv.Perm (ClassVariant D DL DR C))
    (hg : 𝐆 (fun z => twSlotList (plusTau X R ex) (g z) t) 𝐂 𝐙) :
    Comm3 𝐁 (fun z => [(LabShape.perm, textLabelCode 𝐓𝐃 (g z))]) 𝐂 𝐙 := by
  exact blockComm_singleton 𝐂𝐋 (textLabelCode 𝐓𝐃) 𝐙
    (fun _ _ _ d₁ d₂ d₃ => plusInv_combine ws hE hmal hop words d₁ d₂ d₃)
    LabShape.perm (fun z => textLabelCode 𝐓𝐃 (g z))
    (fun z i => (𝐓𝐃).slotBlock (le_refl _) (g z) (Fin.cast (𝐓𝐃).length_slotWord i))
    (fun z _ => (plusAtom_perm rfl _ _).mpr ⟨g z, rfl, fun _ => rfl⟩)
    (fun _ _ _ h₁ h₂ h₃ _ => (hg _ _ _ h₁ h₂ h₃).slotBlock hmal _)

private theorem plusGraph_reader (hmal : IsMalTsev op) (hop : PlusFamilyOp X R ex (le_refl _) op)
    (x : Fin (𝐓𝐃).letters) (cz : (𝒵) → Fin (textLabelCount 𝐓𝐃))
    (hcz : ∀ z, (cz z).val < (𝐓𝐃).readerCount x)
    (hg : CommOn4 (ReaderCodes4 𝐓𝐃 op x) (fun z => (cz z).val) 𝐂 𝐙) :
    Comm3 𝐁 (fun z => [(LabShape.reader x, cz z)]) 𝐂 𝐙 := by
  exact blockComm_singleton 𝐂𝐋 (textLabelCode 𝐓𝐃) 𝐙
    (fun _ _ _ d₁ d₂ d₃ => plusInv_combine ws hE hmal hop words d₁ d₂ d₃)
    (LabShape.reader x) cz
    (fun z _ => (𝐓𝐃).globalSlot ⟨(𝐓𝐃).letterSort x, (𝐓𝐃).readerSlot x ⟨(cz z).val, hcz z⟩⟩)
    (fun z _ => (plusAtom_reader rfl _ _).mpr ⟨hcz z, fun _ => rfl⟩)
    (fun _ _ _ h₁ h₂ h₃ _ => ReaderCodes4.global (hg _ _ _ h₁ h₂ h₃))

private theorem plusGraph_id (hmal : IsMalTsev op) (hop : PlusFamilyOp X R ex (le_refl _) op)
    (g : (𝒵) → (𝐓𝐃).Perms) (t : Equiv.Perm (ClassVariant D DL DR C))
    (ht : t = 1) (hg : ∀ z, 𝐙 z → g z = 1) :
    𝐆 (fun z => twSlotList (plusTau X R ex) (g z) t) 𝐂 𝐙 := by
  intro z₁ z₂ z₃ h₁ h₂ h₃
  dsimp only
  rw [ht, hg z₁ h₁, hg z₂ h₂, hg z₃ h₃, hg _ (plusInv_combine ws hE hmal hop words h₁ h₂ h₃),
    twSlotList_one, (plusSlotTwist X R ex).one]
  exact fun _ _ _ _ _ h => h

private theorem plusGraph_mul (hmal : IsMalTsev op) (hop : PlusFamilyOp X R ex (le_refl _) op)
    {g f : (𝒵) → (𝐓𝐃).Perms} {t t' : Equiv.Perm (ClassVariant D DL DR C)}
    (gf : (𝒵) → (𝐓𝐃).Perms) (tt : Equiv.Perm (ClassVariant D DL DR C))
    (ht : tt = t * t') (he : ∀ z, 𝐙 z → gf z = g z * plusAct X R ex t (f z))
    (hg : 𝐆 (fun z => twSlotList (plusTau X R ex) (g z) t) 𝐂 𝐙)
    (hf : 𝐆 (fun z => twSlotList (plusTau X R ex) (f z) t') 𝐂 𝐙) :
    𝐆 (fun z => twSlotList (plusTau X R ex) (gf z) tt) 𝐂 𝐙 := by
  intro z₁ z₂ z₃ h₁ h₂ h₃
  dsimp only
  rw [ht, he z₁ h₁, he z₂ h₂, he z₃ h₃, he _ (plusInv_combine ws hE hmal hop words h₁ h₂ h₃)]
  exact SlotWord4.tw_mul (hg _ _ _ h₁ h₂ h₃) (hf _ _ _ h₁ h₂ h₃)

local notation "𝐊" => kenc (𝐓𝐋𝐔) (textLabelCode 𝐓𝐃) (plusReaders_le X R ex)

set_option maxHeartbeats 1600000 in
/-- Slot-graph preservation at coupons and reader codes at reads propagate to the root
and give pointwise commutation on the entire list of code blocks. -/
theorem plusDecOp_comm3 (hmal : IsMalTsev op) (hop : PlusFamilyOp X R ex (le_refl _) op)
    {S : CouponSignature (plusRD X R ex).letters} :
    ∀ (r : Equiv.Perm (ClassVariant D DL DR C)) {u v : List (Fin (plusRD X R ex).letters)} (e : Expr S u v)
      (lab : (𝒵) → Expr.Labels (𝐓𝐃).Perms (𝐫𝐝) e), PlusDecOp ws hE words op r e lab →
        𝐆 (fun z => twSlotList (plusTau X R ex) (Expr.top e (lab z)) (nodeTwist (𝐓𝐋𝐔).σ u v r)) 𝐂 𝐙 ∧
        Comm3 𝐁 (fun z => 𝐊 r e (lab z)) 𝐂 𝐙
  | r, _, _, .coupon k, lab, h => by
      exact ⟨h, plusGraph_perm hmal hop lab (nodeTwist (𝐓𝐋𝐔).σ (S.input k) (S.output k) r) h⟩
  | r, _, _, .id w, lab, h => by
      have hp := plusGraph_id hmal hop lab (nodeTwist (𝐓𝐋𝐔).σ w w r) (nodeTwist_self ..) h
      exact ⟨hp, plusGraph_perm hmal hop lab _ hp⟩
  | r, _, _, .read a, lab, h => by
      obtain ⟨hone, hread⟩ := h
      have hp := plusGraph_id hmal hop (fun z => (lab z).1)
        (nodeTwist (𝐓𝐋𝐔).σ [a] [a] r) (nodeTwist_self ..) hone
      have hcz : ∀ z, (Expr.readerLetter (plusReaders_le X R ex) (lab z).2).val <
          (𝐓𝐃).readerCount ((𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ [a] r) a) := fun z => by
        rw [(𝐡𝐫) (leftLift (𝐓𝐋𝐔).σ [a] r) a]
        exact (lab z).2.isLt
      have hr := plusGraph_reader hmal hop _ _ hcz hread
      exact ⟨hp, Comm3.append 1 (fun _ => rfl) (plusGraph_perm hmal hop (fun z => (lab z).1) _ hp) hr⟩
  | r, _, _, .comp (u := u) (v := v) (w := w) f g, lab, h => by
      obtain ⟨hf, hg, he⟩ := h
      obtain ⟨pf, lf⟩ := plusDecOp_comm3 hmal hop r f _ hf
      obtain ⟨pg, lg⟩ := plusDecOp_comm3 hmal hop r g _ hg
      have hp := plusGraph_mul hmal hop (fun z => (lab z).1) (nodeTwist (𝐓𝐋𝐔).σ u w r)
        (nodeTwist_comp _ u v w r) he pg pf
      refine ⟨hp, ?_⟩
      simp only [kenc_comp]
      exact Comm3.append 1 (fun _ => rfl) (plusGraph_perm hmal hop (fun z => (lab z).1) _ hp)
        (Comm3.append (Expr.arity f) (fun _ => length_kenc _ _ _ _ _ _) lf lg)
  | r, _, _, .tensor (u := u) (v := v) (u' := u') (v' := v') f g, lab, h => by
      obtain ⟨hf, hg, he⟩ := h
      obtain ⟨pf, lf⟩ := plusDecOp_comm3 hmal hop (leftLift (𝐓𝐋𝐔).σ v' r) f _ hf
      obtain ⟨pg, lg⟩ := plusDecOp_comm3 hmal hop r g _ hg
      have hp := plusGraph_mul hmal hop (fun z => (lab z).1) (nodeTwist (𝐓𝐋𝐔).σ (u ++ u') (v ++ v') r)
        (nodeTwist_tensor _ u v u' v' r) he pf pg
      refine ⟨hp, ?_⟩
      simp only [kenc_tensor]
      exact Comm3.append 1 (fun _ => rfl) (plusGraph_perm hmal hop (fun z => (lab z).1) _ hp)
        (Comm3.append (Expr.arity f) (fun _ => length_kenc _ _ _ _ _ _) lf lg)


end SymPlGH.Paper.Section14Record
