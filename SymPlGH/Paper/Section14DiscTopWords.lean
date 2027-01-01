module

public import SymPlGH.Paper.Section14DiscLabelsCombine
public import SymPlGH.Paper.Section14TableLifts

/-!
# The labels of a disc as free labels of fixed words (Lemmas 14.54 (ML3), 14.55)

On `Inv`, the stored list `α_g A_t` of a label `g` at a twist `t` (`plusStored`) on the slots of the frame of all sorts
is a permutation of the slots; the value at a point of `Inv` of a fixed word of the lists of the leaves is another
(`plusWordValue`). The stored lists compose in the semidirect product (`plusStored_mul`). When the stored list of a
node is the value of a fixed word on `Inv`, the block of the code of its label is, place by place, the free label of the
word at a fixed slot (`plusEntryRep_perm`). Lists of entries with such blocks (`PlusListRep`) are closed under appends
and give commuting kinds and codes (`PlusListRep.comm3`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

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

section TopWords

variable (ws : WordProgram) {c : CExpr (plusRD X R ex).signature} {E : Expr (plusRD X R ex).signature [] []}
  {ps : List ℕ} (hE : CExpr.expandVars (plusX X R ex) ws c = some (⟨[], [], E⟩, ps)) (words : List GroupWordNode)

/-- The membership of the sorts of a stored list in the frame of all sorts. -/
theorem plusList_mem (g : (plusTDatum X R ex).Perms) (t : Equiv.Perm (ClassVariant D DL DR C))
    (x : Σ s, Fin ((plusTDatum X R ex).slots s)) :
    (twSlotList (plusTau X R ex) g t x).1 ∈ (Finset.univ : Finset (plusTDatum X R ex).sorts) ↔
      x.1 ∈ (Finset.univ : Finset (plusTDatum X R ex).sorts) :=
  iff_of_true (Finset.mem_univ _) (Finset.mem_univ _)

variable (X R ex) in
/-- **The stored list of a label at a twist on the slots of the frame of all sorts** (Section 14, `α_g A_t`). -/
def plusStored (g : (plusTDatum X R ex).Perms) (t : Equiv.Perm (ClassVariant D DL DR C)) :
    Equiv.Perm ((plusTDatum X R ex).sortFrame (le_refl _) Finset.univ).Slot :=
  (plusTDatum X R ex).sortFrameList (le_refl _) Finset.univ (twSlotList (plusTau X R ex) g t) (plusList_mem g t)

/-- The frame list of a product of permutations of the global slots is the product of the frame lists. -/
theorem plusSortFrameList_mul (P Q : Equiv.Perm (Σ s, Fin ((plusTDatum X R ex).slots s)))
    (hPQ : ∀ x, ((P * Q) x).1 ∈ (Finset.univ : Finset (plusTDatum X R ex).sorts) ↔
      x.1 ∈ (Finset.univ : Finset (plusTDatum X R ex).sorts))
    (hP : ∀ x, (P x).1 ∈ (Finset.univ : Finset (plusTDatum X R ex).sorts) ↔
      x.1 ∈ (Finset.univ : Finset (plusTDatum X R ex).sorts))
    (hQ : ∀ x, (Q x).1 ∈ (Finset.univ : Finset (plusTDatum X R ex).sorts) ↔
      x.1 ∈ (Finset.univ : Finset (plusTDatum X R ex).sorts)) :
    (plusTDatum X R ex).sortFrameList (le_refl _) Finset.univ (P * Q) hPQ =
      (plusTDatum X R ex).sortFrameList (le_refl _) Finset.univ P hP *
        (plusTDatum X R ex).sortFrameList (le_refl _) Finset.univ Q hQ := by
  ext1 x
  apply (plusTDatum X R ex).sortFrameSlot_injective (le_refl _) Finset.univ
  rw [Equiv.Perm.mul_apply, RecordDatum.sortFrameSlot_sortFrameList, RecordDatum.sortFrameSlot_sortFrameList,
    RecordDatum.sortFrameSlot_sortFrameList, Equiv.Perm.mul_apply]

/-- **The stored lists compose in the semidirect product** (Section 14, Theorem 11.1). -/
theorem plusStored_mul (g g' : (plusTDatum X R ex).Perms) (t t' : Equiv.Perm (ClassVariant D DL DR C)) :
    plusStored X R ex (g * plusAct X R ex t g') (t * t') = plusStored X R ex g t * plusStored X R ex g' t' := by
  unfold plusStored
  have h := twSlotList_mul (plusTau X R ex) (plusAct X R ex) (plusSlotTwist X R ex).act (plusSlotTwist X R ex).mul
    g g' t t'
  rw [← plusSortFrameList_mul _ _ (by rw [← h]; exact plusList_mem _ _) (plusList_mem g t) (plusList_mem g' t')]
  congr 1

/-- The stored list of `1` at the twist `1` is the identity. -/
theorem plusStored_one : plusStored X R ex 1 1 = 1 := by
  ext1 x
  apply (plusTDatum X R ex).sortFrameSlot_injective (le_refl _) Finset.univ
  unfold plusStored
  rw [RecordDatum.sortFrameSlot_sortFrameList, twSlotList_one, (plusSlotTwist X R ex).one]
  rfl

/-- **The value at a point of a word of the lists of the leaves** read by the layout of `Inv`. -/
abbrev plusWordValue (W : FreeGroup ℕ)
    (z : Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) E (CExpr.selectOf (plusX X R ex) ws hE) j) →
      Fin (plusTDatum X R ex).slotWidth) :
    Equiv.Perm ((plusTDatum X R ex).sortFrame (le_refl _) Finset.univ).Slot :=
  FreeGroup.lift ((plusLayout (le_refl _) (plusX X R ex) ws hE words).leafOf
    ((plusLayout (le_refl _) (plusX X R ex) ws hE words).decodedLists z)) W

/-- **A family of entries of kinds and codes whose blocks on `Inv` are free labels of fixed words**: none at every point,
or one kind with a code whose block on `Inv` is, place by place, the free label of a fixed word at a fixed slot or
start. -/
def PlusEntryRep
    (dflt : (s : Fin (plusLayout (le_refl _) (plusX X R ex) ws hE words).starts) →
      Fin (((plusTDatum X R ex).sortFrame (le_refl _) Finset.univ).size
        ((plusLayout (le_refl _) (plusX X R ex) ws hE words).code s)))
    (a : (Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) E (CExpr.selectOf (plusX X R ex) ws hE) j) →
      Fin (plusTDatum X R ex).slotWidth) →
        Option (LabShape (plusTDatum X R ex).letters × Fin (textLabelCount (plusTDatum X R ex)))) : Prop :=
  (∀ z, a z = none) ∨ ∃ (σ : LabShape (plusTDatum X R ex).letters)
    (cz : (Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) E (CExpr.selectOf (plusX X R ex) ws hE) j) →
      Fin (plusTDatum X R ex).slotWidth) → Fin (textLabelCount (plusTDatum X R ex)))
    (B : (Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) E (CExpr.selectOf (plusX X R ex) ws hE) j) →
      Fin (plusTDatum X R ex).slotWidth) → Fin ((𝐂𝐋).legWidth σ) → Fin (plusTDatum X R ex).slotWidth),
    (∀ z, a z = some (σ, cz z)) ∧
    (∀ z, plusInv (le_refl _) (plusX X R ex) ws hE words z →
      (𝐂𝐋).atomBlock (textLabelCode (plusTDatum X R ex)) σ (cz z) = some (B z)) ∧
    ∀ i, ∃ (W : FreeGroup ℕ) (s : Fin (plusLayout (le_refl _) (plusX X R ex) ws hE words).starts ⊕
        ((plusTDatum X R ex).sortFrame (le_refl _) Finset.univ).Slot),
      ∀ z, plusInv (le_refl _) (plusX X R ex) ws hE words z →
        B z i = (plusLayout (le_refl _) (plusX X R ex) ws hE words).freeLabel W s dflt z

/-- **A list of entries whose blocks on `Inv` are free labels of fixed words**, entry by entry. -/
def PlusListRep
    (dflt : (s : Fin (plusLayout (le_refl _) (plusX X R ex) ws hE words).starts) →
      Fin (((plusTDatum X R ex).sortFrame (le_refl _) Finset.univ).size
        ((plusLayout (le_refl _) (plusX X R ex) ws hE words).code s)))
    (G : (Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) E (CExpr.selectOf (plusX X R ex) ws hE) j) →
      Fin (plusTDatum X R ex).slotWidth) →
        List (LabShape (plusTDatum X R ex).letters × Fin (textLabelCount (plusTDatum X R ex)))) : Prop :=
  ∀ j : ℕ, PlusEntryRep ws hE words dflt fun z => (G z)[j]?

variable {ws hE words}
variable {dflt : (s : Fin (plusLayout (le_refl _) (plusX X R ex) ws hE words).starts) →
  Fin (((plusTDatum X R ex).sortFrame (le_refl _) Finset.univ).size
    ((plusLayout (le_refl _) (plusX X R ex) ws hE words).code s))}

/-- Lists of entries of fixed lengths with free-label blocks give their append. -/
theorem PlusListRep.append
    {G₁ G₂ : (Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) E (CExpr.selectOf (plusX X R ex) ws hE) j) →
      Fin (plusTDatum X R ex).slotWidth) →
        List (LabShape (plusTDatum X R ex).letters × Fin (textLabelCount (plusTDatum X R ex)))}
    (m : ℕ) (hm : ∀ z, (G₁ z).length = m) (h₁ : PlusListRep ws hE words dflt G₁)
    (h₂ : PlusListRep ws hE words dflt G₂) : PlusListRep ws hE words dflt fun z => G₁ z ++ G₂ z := by
  intro j
  by_cases hj : j < m
  · have e : ∀ z, (G₁ z ++ G₂ z)[j]? = (G₁ z)[j]? := fun z => List.getElem?_append_left (by rw [hm z]; exact hj)
    simp only [e]
    exact h₁ j
  · have e : ∀ z, (G₁ z ++ G₂ z)[j]? = (G₂ z)[j - m]? := fun z => by
      rw [List.getElem?_append_right (by rw [hm z]; omega), hm z]
    simp only [e]
    exact h₂ (j - m)

/-- A single entry with a free-label block gives a list of one entry. -/
theorem PlusListRep.singleton
    {a : (Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) E (CExpr.selectOf (plusX X R ex) ws hE) j) →
      Fin (plusTDatum X R ex).slotWidth) →
        LabShape (plusTDatum X R ex).letters × Fin (textLabelCount (plusTDatum X R ex))}
    (h : PlusEntryRep ws hE words dflt fun z => some (a z)) : PlusListRep ws hE words dflt fun z => [a z] := by
  intro j
  rcases j with _ | j
  · exact h
  · exact Or.inl fun z => rfl

/-- **The head of a node with a stored list given by a fixed word**: the block of the code of its label is, place by
place, the free label of the word at a fixed slot. -/
theorem plusEntryRep_perm (g : (Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) E
      (CExpr.selectOf (plusX X R ex) ws hE) j) → Fin (plusTDatum X R ex).slotWidth) → (plusTDatum X R ex).Perms)
    (t : Equiv.Perm (ClassVariant D DL DR C)) (p : FreeGroup ℕ)
    (hp : ∀ z, plusInv (le_refl _) (plusX X R ex) ws hE words z →
      plusStored X R ex (g z) t = plusWordValue ws hE words p z) :
    PlusEntryRep ws hE words dflt fun z => some (LabShape.perm, textLabelCode (plusTDatum X R ex) (g z)) := by
  refine Or.inr ⟨LabShape.perm, fun z => textLabelCode (plusTDatum X R ex) (g z),
    fun z i => (plusTDatum X R ex).slotBlock (le_refl _) (g z) (Fin.cast (plusTDatum X R ex).length_slotWord i),
    fun z => rfl, fun z _ => (plusAtom_perm rfl _ _).mpr ⟨g z, rfl, fun i => rfl⟩, fun i => ?_⟩
  -- the fixed slot whose stored image carries the column
  let y : Σ s, Fin ((plusTDatum X R ex).slots s) :=
    (plusTau X R ex t).symm ((plusSlotEquiv X R ex).symm (Fin.cast (plusTDatum X R ex).length_slotWord i))
  let x := ((plusTDatum X R ex).sortFrameSlotEquiv (le_refl _) Finset.univ).symm ⟨y, Finset.mem_univ _⟩
  refine ⟨p, Sum.inr x, fun z hz => ?_⟩
  have hl := label_sortFrameList_twSlotList (hq := le_refl _) (Φ := Finset.univ) (plusTau X R ex) (g z) t
    (plusList_mem (g z) t) x
  have hx : (plusTDatum X R ex).sortFrameSlot (le_refl _) Finset.univ x = y :=
    (plusTDatum X R ex).sortFrameSlot_symm (le_refl _) Finset.univ y (Finset.mem_univ _)
  rw [hx, Equiv.apply_symm_apply] at hl
  change _ = ((plusTDatum X R ex).sortFrame (le_refl _) Finset.univ).label (plusWordValue ws hE words p z x)
  rw [← hp z hz]
  change _ = ((plusTDatum X R ex).sortFrame (le_refl _) Finset.univ).label
    ((plusTDatum X R ex).sortFrameList (le_refl _) Finset.univ (twSlotList (plusTau X R ex) (g z) t)
      (plusList_mem (g z) t) x)
  rw [hl]
  exact congrArg _ ((plusSlotEquiv X R ex).apply_symm_apply _).symm

end TopWords

section Decorated

variable {ws : WordProgram} {c : CExpr (plusRD X R ex).signature} {E : Expr (plusRD X R ex).signature [] []}
  {ps : List ℕ} {hE : CExpr.expandVars (plusX X R ex) ws c = some (⟨[], [], E⟩, ps)} {words : List GroupWordNode}
  {dflt : (s : Fin (plusLayout (le_refl _) (plusX X R ex) ws hE words).starts) →
    Fin (((plusTDatum X R ex).sortFrame (le_refl _) Finset.univ).size
      ((plusLayout (le_refl _) (plusX X R ex) ws hE words).code s))}

/-- **The kinds and codes of a list with free-label blocks commute with `φ` on `Inv`.** -/
theorem PlusListRep.comm3
    {op : Fin (plusTDatum X R ex).slotWidth → Fin (plusTDatum X R ex).slotWidth → Fin (plusTDatum X R ex).slotWidth →
      Fin (plusTDatum X R ex).slotWidth}
    (hmal : IsMalTsev op) (hop : PlusFamilyOp X R ex (le_refl _) op)
    {G : (Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) E (CExpr.selectOf (plusX X R ex) ws hE) j) →
      Fin (plusTDatum X R ex).slotWidth) →
        List (LabShape (plusTDatum X R ex).letters × Fin (textLabelCount (plusTDatum X R ex)))}
    (hG : PlusListRep ws hE words dflt G) :
    Comm3 (BlockRel (code := textLabelCode (plusTDatum X R ex)) (𝐂𝐋) op) G (combineTuple op)
      (plusInv (le_refl _) (plusX X R ex) ws hE words) := by
  intro z₁ z₂ z₃ h₁ h₂ h₃ j
  rcases hG j with hn | ⟨σ, cz, B, ha, hc, hrep⟩
  · have hn' : ∀ z, (G z)[j]? = none := hn
    rw [hn']
    intro σ c c₁ c₂ c₃ h
    exact absurd h (by simp)
  · have ha' : ∀ z, (G z)[j]? = some (σ, cz z) := ha
    rw [ha', ha', ha', ha']
    exact blockRel_of_blocks (𝐂𝐋) _ σ cz B hc (fun _ _ _ d₁ d₂ d₃ => plusInv_combine ws hE hmal hop words d₁ d₂ d₃)
      (plusBlock_combine ws hE hmal hop words dflt B hrep) h₁ h₂ h₃

/-- **The reader of a read node**: the block of the code of the reader of a typed letter is the one global slot of the
reader, here a free label of a fixed word. -/
theorem plusEntryRep_reader (x : Fin (plusTDatum X R ex).letters)
    (cz : (Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) E (CExpr.selectOf (plusX X R ex) ws hE) j) →
      Fin (plusTDatum X R ex).slotWidth) → Fin (textLabelCount (plusTDatum X R ex)))
    (hcz : ∀ z, (cz z).val < (plusTDatum X R ex).readerCount x)
    (hrep : ∃ (W : FreeGroup ℕ) (s : Fin (plusLayout (le_refl _) (plusX X R ex) ws hE words).starts ⊕
        ((plusTDatum X R ex).sortFrame (le_refl _) Finset.univ).Slot),
      ∀ z, plusInv (le_refl _) (plusX X R ex) ws hE words z →
        (plusTDatum X R ex).globalSlot ⟨(plusTDatum X R ex).letterSort x,
          (plusTDatum X R ex).readerSlot x ⟨(cz z).val, hcz z⟩⟩ =
            (plusLayout (le_refl _) (plusX X R ex) ws hE words).freeLabel W s dflt z) :
    PlusEntryRep ws hE words dflt fun z => some (LabShape.reader x, cz z) := by
  obtain ⟨W, s, hs⟩ := hrep
  exact Or.inr ⟨LabShape.reader x, cz, fun z _ => (plusTDatum X R ex).globalSlot ⟨(plusTDatum X R ex).letterSort x,
      (plusTDatum X R ex).readerSlot x ⟨(cz z).val, hcz z⟩⟩, fun z => rfl,
    fun z _ => (plusAtom_reader rfl _ _).mpr ⟨hcz z, fun i => rfl⟩, fun i => ⟨W, s, fun z hz => hs z hz⟩⟩

variable (ws hE words dflt) in
/-- **The decorations of a labelling of an expression at a right lift** (Section 14.10, Step 11; Lemma 14.55, 'The map
ρ'), on `Inv`: at a coupon the stored list of its label is the value of a fixed word of the lists of the leaves; an
identity carries `1`; a read node carries `1` and the global slot of its reader is a free label of a fixed word at a
fixed start or slot; a composite and a tensor product carry the labels of `LiftConsistentNode` from their arms. -/
def PlusDecorated {S : CouponSignature (plusRD X R ex).letters} :
    Equiv.Perm (ClassVariant D DL DR C) → ∀ {u v : List (Fin (plusRD X R ex).letters)} (e : Expr S u v),
      ((Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) E (CExpr.selectOf (plusX X R ex) ws hE) j) →
        Fin (plusTDatum X R ex).slotWidth) → Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) e) → Prop
  | r, _, _, .coupon k, lab => ∃ p : FreeGroup ℕ, ∀ z, plusInv (le_refl _) (plusX X R ex) ws hE words z →
      plusStored X R ex (lab z) (nodeTwist (𝐓𝐋𝐔).σ (S.input k) (S.output k) r) = plusWordValue ws hE words p z
  | _, _, _, .id _, lab => ∀ z, plusInv (le_refl _) (plusX X R ex) ws hE words z → lab z = 1
  | r, _, _, .read a, lab => (∀ z, plusInv (le_refl _) (plusX X R ex) ws hE words z → (lab z).1 = 1) ∧
      ∃ (W : FreeGroup ℕ) (s : Fin (plusLayout (le_refl _) (plusX X R ex) ws hE words).starts ⊕
          ((plusTDatum X R ex).sortFrame (le_refl _) Finset.univ).Slot),
        ∀ z, plusInv (le_refl _) (plusX X R ex) ws hE words z →
          (plusTDatum X R ex).globalSlot ⟨(plusTDatum X R ex).letterSort ((𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ [a] r) a),
            (plusTDatum X R ex).readerSlot ((𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ [a] r) a)
              (Fin.cast ((𝐡𝐫) (leftLift (𝐓𝐋𝐔).σ [a] r) a).symm (lab z).2)⟩ =
            (plusLayout (le_refl _) (plusX X R ex) ws hE words).freeLabel W s dflt z
  | r, _, _, .comp (v := v) (w := w) f g, lab =>
      PlusDecorated r f (fun z => (lab z).2.1) ∧ PlusDecorated r g (fun z => (lab z).2.2) ∧
        ∀ z, plusInv (le_refl _) (plusX X R ex) ws hE words z →
          (lab z).1 = Expr.top g (lab z).2.2 * plusAct X R ex (nodeTwist (𝐓𝐋𝐔).σ v w r) (Expr.top f (lab z).2.1)
  | r, _, _, .tensor (u := u) (v := v) (v' := v') f g, lab =>
      PlusDecorated (leftLift (𝐓𝐋𝐔).σ v' r) f (fun z => (lab z).2.1) ∧ PlusDecorated r g (fun z => (lab z).2.2) ∧
        ∀ z, plusInv (le_refl _) (plusX X R ex) ws hE words z →
          (lab z).1 = Expr.top f (lab z).2.1 *
            plusAct X R ex (nodeTwist (𝐓𝐋𝐔).σ u v (leftLift (𝐓𝐋𝐔).σ v' r)) (Expr.top g (lab z).2.2)

/-- **The top words and the free-label blocks of a decorated labelling** (§ Lemma 14.55, 'The map ρ', by (ML3)): the
stored list of the top label of a decorated labelling is, on `Inv`, the value of a fixed word of the lists of the
leaves, and every label has a free-label block. -/
theorem plusDecorated_rep {S : CouponSignature (plusRD X R ex).letters} :
    ∀ (r : Equiv.Perm (ClassVariant D DL DR C)) {u v : List (Fin (plusRD X R ex).letters)} (e : Expr S u v)
      (lab : (Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) E (CExpr.selectOf (plusX X R ex) ws hE) j) →
        Fin (plusTDatum X R ex).slotWidth) → Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) e),
      PlusDecorated ws hE words dflt r e lab →
        (∃ p : FreeGroup ℕ, ∀ z, plusInv (le_refl _) (plusX X R ex) ws hE words z →
          plusStored X R ex (Expr.top e (lab z)) (nodeTwist (𝐓𝐋𝐔).σ u v r) = plusWordValue ws hE words p z) ∧
        PlusListRep ws hE words dflt
          (fun z => kenc (𝐓𝐋𝐔) (textLabelCode (plusTDatum X R ex)) (plusReaders_le X R ex) r e (lab z))
  | r, _, _, .coupon k, lab, ⟨p, hp⟩ =>
      ⟨⟨p, hp⟩, PlusListRep.singleton (plusEntryRep_perm lab _ p hp)⟩
  | r, _, _, .id w, lab, hlab => by
      have hp : ∀ z, plusInv (le_refl _) (plusX X R ex) ws hE words z →
          plusStored X R ex (lab z) (nodeTwist (𝐓𝐋𝐔).σ w w r) = plusWordValue ws hE words 1 z := fun z hz => by
        rw [hlab z hz, nodeTwist_self, plusStored_one]
        exact (map_one _).symm
      exact ⟨⟨1, hp⟩, PlusListRep.singleton (plusEntryRep_perm lab _ 1 hp)⟩
  | r, _, _, .read a, lab, h => by
      obtain ⟨hone, W, s, hs⟩ := h
      have hp : ∀ z, plusInv (le_refl _) (plusX X R ex) ws hE words z →
          plusStored X R ex (lab z).1 (nodeTwist (𝐓𝐋𝐔).σ [a] [a] r) = plusWordValue ws hE words 1 z := fun z hz => by
        rw [hone z hz, nodeTwist_self, plusStored_one]
        exact (map_one _).symm
      have hcz : ∀ z, (Expr.readerLetter (plusReaders_le X R ex) (lab z).2).val <
          (plusTDatum X R ex).readerCount ((𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ [a] r) a) := fun z => by
        rw [(𝐡𝐫) (leftLift (𝐓𝐋𝐔).σ [a] r) a]
        exact (lab z).2.isLt
      refine ⟨⟨1, hp⟩, ?_⟩
      have h2 := PlusListRep.append (G₁ := fun z => [(LabShape.perm, textLabelCode (plusTDatum X R ex) (lab z).1)])
        (G₂ := fun z => [(LabShape.reader ((𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ [a] r) a),
          Expr.readerLetter (plusReaders_le X R ex) (lab z).2)]) 1 (fun _ => rfl)
        (PlusListRep.singleton (plusEntryRep_perm (fun z => (lab z).1) _ 1 hp))
        (PlusListRep.singleton (plusEntryRep_reader _ _ hcz ⟨W, s, fun z hz => by
          rw [← hs z hz]
          rfl⟩))
      exact h2
  | r, _, _, .comp (u := u) (v := v) (w := w) f g, lab, h => by
      obtain ⟨hf, hg, hlab⟩ := h
      obtain ⟨⟨pf, hpf⟩, lf⟩ := plusDecorated_rep r f _ hf
      obtain ⟨⟨pg, hpg⟩, lg⟩ := plusDecorated_rep r g _ hg
      have hp : ∀ z, plusInv (le_refl _) (plusX X R ex) ws hE words z →
          plusStored X R ex (lab z).1 (nodeTwist (𝐓𝐋𝐔).σ u w r) = plusWordValue ws hE words (pg * pf) z := fun z hz => by
        rw [hlab z hz, nodeTwist_comp _ u v w, plusStored_mul, hpf z hz, hpg z hz]
        exact (map_mul _ _ _).symm
      refine ⟨⟨pg * pf, hp⟩, ?_⟩
      have h := PlusListRep.append 1 (fun _ => rfl) (PlusListRep.singleton (plusEntryRep_perm (fun z => (lab z).1) _ _ hp))
        (PlusListRep.append (Expr.arity f) (fun z => length_kenc _ _ _ r f _) lf lg)
      intro j
      have e : ∀ z, (kenc (𝐓𝐋𝐔) (textLabelCode (plusTDatum X R ex)) (plusReaders_le X R ex) r (Expr.comp f g)
          (lab z)) = [(LabShape.perm, textLabelCode (plusTDatum X R ex) (lab z).1)] ++
            (kenc (𝐓𝐋𝐔) (textLabelCode (plusTDatum X R ex)) (plusReaders_le X R ex) r f (lab z).2.1 ++
              kenc (𝐓𝐋𝐔) (textLabelCode (plusTDatum X R ex)) (plusReaders_le X R ex) r g (lab z).2.2) :=
        fun z => kenc_comp _ _ _ r f g (lab z)
      simp only [e]
      exact h j
  | r, _, _, .tensor (u := u) (v := v) (v' := v') f g, lab, h => by
      obtain ⟨hf, hg, hlab⟩ := h
      obtain ⟨⟨pf, hpf⟩, lf⟩ := plusDecorated_rep (leftLift (𝐓𝐋𝐔).σ v' r) f _ hf
      obtain ⟨⟨pg, hpg⟩, lg⟩ := plusDecorated_rep r g _ hg
      have hp : ∀ z, plusInv (le_refl _) (plusX X R ex) ws hE words z →
          plusStored X R ex (lab z).1 (nodeTwist (𝐓𝐋𝐔).σ _ _ r) = plusWordValue ws hE words (pf * pg) z := fun z hz => by
        rw [hlab z hz, nodeTwist_tensor, plusStored_mul, hpf z hz, hpg z hz]
        exact (map_mul _ _ _).symm
      refine ⟨⟨pf * pg, hp⟩, ?_⟩
      have h := PlusListRep.append 1 (fun _ => rfl) (PlusListRep.singleton (plusEntryRep_perm (fun z => (lab z).1) _ _ hp))
        (PlusListRep.append (Expr.arity f) (fun z => length_kenc _ _ _ _ f _) lf lg)
      intro j
      have e : ∀ z, (kenc (𝐓𝐋𝐔) (textLabelCode (plusTDatum X R ex)) (plusReaders_le X R ex) r (Expr.tensor f g)
          (lab z)) = [(LabShape.perm, textLabelCode (plusTDatum X R ex) (lab z).1)] ++
            (kenc (𝐓𝐋𝐔) (textLabelCode (plusTDatum X R ex)) (plusReaders_le X R ex) (leftLift (𝐓𝐋𝐔).σ v' r) f
              (lab z).2.1 ++
              kenc (𝐓𝐋𝐔) (textLabelCode (plusTDatum X R ex)) (plusReaders_le X R ex) r g (lab z).2.2) :=
        fun z => kenc_tensor _ _ _ r f g (lab z)
      simp only [e]
      exact h j

/-- **A forced coupon at the twist `1`** (a list-`1` coupon of the expansion: a crossing, a transport at a bank current,
a cup or a cap): its label `1` has the stored list of the empty word. -/
theorem plusDecorated_coupon_one {S : CouponSignature (plusRD X R ex).letters} (r : Equiv.Perm (ClassVariant D DL DR C))
    (k : Fin S.coupons)
    (lab : (Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) E (CExpr.selectOf (plusX X R ex) ws hE) j) →
      Fin (plusTDatum X R ex).slotWidth) → Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) (Expr.coupon (S := S) k))
    (hone : ∀ z, plusInv (le_refl _) (plusX X R ex) ws hE words z → lab z = 1)
    (ht : nodeTwist (𝐓𝐋𝐔).σ (S.input k) (S.output k) r = 1) :
    PlusDecorated ws hE words dflt r (Expr.coupon (S := S) k) lab :=
  ⟨1, fun z hz => by
    change plusStored X R ex (lab z) _ = _
    rw [hone z hz, ht, plusStored_one]
    exact (map_one _).symm⟩

/-- **An occurrence coupon of the text**: its stored list is the value of the one-letter word of its leaf. -/
theorem plusDecorated_coupon_of {S : CouponSignature (plusRD X R ex).letters} (r : Equiv.Perm (ClassVariant D DL DR C))
    (k : Fin S.coupons)
    (lab : (Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) E (CExpr.selectOf (plusX X R ex) ws hE) j) →
      Fin (plusTDatum X R ex).slotWidth) → Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) (Expr.coupon (S := S) k))
    (f : ℕ)
    (hf : ∀ z, plusInv (le_refl _) (plusX X R ex) ws hE words z →
      plusStored X R ex (lab z) (nodeTwist (𝐓𝐋𝐔).σ (S.input k) (S.output k) r) =
        (plusLayout (le_refl _) (plusX X R ex) ws hE words).leafOf
          ((plusLayout (le_refl _) (plusX X R ex) ws hE words).decodedLists z) f) :
    PlusDecorated ws hE words dflt r (Expr.coupon (S := S) k) lab :=
  ⟨FreeGroup.of f, fun z hz => by
    rw [hf z hz]
    exact (FreeGroup.lift_apply_of).symm⟩

/-- **The hypothesis of Lemma 14.55 on the labels of a disc** (`hdisc`, by (ML3)): the kinds and codes of a decorated
labelling of an expression commute with `φ` on `Inv`. -/
theorem plus_hdisc
    {op : Fin (plusTDatum X R ex).slotWidth → Fin (plusTDatum X R ex).slotWidth → Fin (plusTDatum X R ex).slotWidth →
      Fin (plusTDatum X R ex).slotWidth}
    (hmal : IsMalTsev op) (hop : PlusFamilyOp X R ex (le_refl _) op) {S : CouponSignature (plusRD X R ex).letters}
    (r : Equiv.Perm (ClassVariant D DL DR C)) {u v : List (Fin (plusRD X R ex).letters)} (e : Expr S u v)
    (lab : (Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) E (CExpr.selectOf (plusX X R ex) ws hE) j) →
      Fin (plusTDatum X R ex).slotWidth) → Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) e)
    (hdec : PlusDecorated ws hE words dflt r e lab) :
    Comm3 (BlockRel (code := textLabelCode (plusTDatum X R ex)) (𝐂𝐋) op)
      (fun z => kenc (𝐓𝐋𝐔) (textLabelCode (plusTDatum X R ex)) (plusReaders_le X R ex) r e (lab z))
      (combineTuple op) (plusInv (le_refl _) (plusX X R ex) ws hE words) :=
  ((plusDecorated_rep r e lab hdec).2).comm3 hmal hop

end Decorated

end SymPlGH.Paper.Section14Record
