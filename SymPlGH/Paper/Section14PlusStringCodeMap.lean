module

public import SymPlGH.Paper.Section14PlusStringPlus
public import SymPlGH.Paper.Section14MovingNamesRun
public import SymPlGH.Paper.Section14DiscRoot

/-!
# The code map of the selected word of a node (proof of Lemma 14.36, the sets `S_{Y,a,ς,ω,ℋ}`)

The sets of the classes reached by the strings of `D⁺` are preserved when the codes of the selected word of a node
(`stringSelOf`) at the points of `Inv` are a map commuting with `φ` (`plusStringSet_preserved`). The selected word of a node
has the letters of the typed word of its untyped word (`selOf_letters`), so it is the selected word of that typed
word at the positions of its slots, and its code map is the code of these positions.

* `selPosOf`, `eq_selectedAt_selPosOf`: the positions of a selected word with given letters, and the selected word at
  them;
* `plusSelCode`, `plusSelCode_def`: **the code map of the selected word of a node** and the hypothesis `hgdef` of
  `plusStringSet_preserved`;
* `plusSelCode_apply`: the code of the letter `j` is the global slot of its letter at its slot;
* `plusSelCode_combine_of`: the hypothesis `hg` from the commutation of the code of every letter.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.Decorations SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The positions of a selected word -/

section Positions

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **The positions of a selected word** with the letters `w`: the slot of every entry, read at its letter. -/
def selPosOf (sw : SelWord R) {w : List (Fin R.letters)} (h : sw.map Sigma.fst = w) (j : Fin w.length) :
    Fin (R.readerCount (w.get j)) :=
  have hj : j.val < sw.length := by rw [← List.length_map (f := Sigma.fst), h]; exact j.isLt
  have he : (sw[j.val]'hj).1 = w.get j := by
    subst h
    simp
  Fin.cast (congrArg R.readerCount he) (sw[j.val]'hj).2

/-- **A selected word is the selected word of its letters at its positions.** -/
theorem eq_selectedAt_selPosOf (sw : SelWord R) {w : List (Fin R.letters)} (h : sw.map Sigma.fst = w) :
    sw = selectedAt w (selPosOf sw h) := by
  subst h
  apply List.ext_getElem (by simp [selectedAt])
  intro i h1 h2
  simp only [selectedAt, List.getElem_ofFn]
  refine Sigma.ext (by simp) ?_
  simp only [selPosOf]
  exact (Fin.heq_ext_iff (by simp)).mpr rfl

/-- **The code of a position of a selected word** is the global slot of its entry. -/
theorem posCode_selPosOf {q : ℕ} (hq : R.slotWidth ≤ q) (sw : SelWord R) {w : List (Fin R.letters)}
    (h : sw.map Sigma.fst = w) (j : Fin w.length) (hj : j.val < sw.length) :
    posCode hq w (selPosOf sw h) j =
      Fin.castLE hq (R.globalSlot ⟨R.letterSort (sw[j.val]'hj).1, R.readerSlot _ (sw[j.val]'hj).2⟩) := by
  subst h
  have key : ∀ (a b : Fin R.letters) (hab : a = b) (i : Fin (R.readerCount b)),
      (⟨R.letterSort a, R.readerSlot a (Fin.cast (congrArg R.readerCount hab.symm) i)⟩ :
        Σ s, Fin (R.slots s)) = ⟨R.letterSort b, R.readerSlot b i⟩ := by
    intro a b hab i
    subst hab
    rfl
  simp only [posCode, selPosOf]
  congr 2
  exact key _ _ (by simp) _

end Positions

/-! ## A slot bijection commuting with the operation after a free word -/

section Generic

open SymPlGH.Record.Direct SymPlGH

variable {d : ℕ} {σ : SlotFrame d} {n : ℕ} {L : TwistLayout σ n} {operation : Fin d → Fin d → Fin d → Fin d}
  (hop : TwistOperation σ operation) (hinj : Function.Injective σ.label)

include hinj in
/-- **A slot bijection commuting with the operation, after the image of a start or a slot under a free word of the
lists** (Lemma 14.54 (ML3) and (ML4)): the label of the image carries the combination of three points of `Z` to the
combination of their labels, when the bijection moves the codes by one permutation and commutes with the operation on
the slots of one code. -/
theorem freeLabel_perm_combine (closed : hop.Closed L) (W : FreeGroup ℕ) (s : Fin L.starts ⊕ σ.Slot)
    (dflt : (s : Fin L.starts) → Fin (σ.size (L.code s))) (a : Equiv.Perm σ.Slot) (ha : hop.Commutes (a, a, a, a))
    {z₁ z₂ z₃ : Fin n → Fin d}
    (h₁ : ∃ lists pos, L.Reads z₁ lists pos) (h₂ : ∃ lists pos, L.Reads z₂ lists pos)
    (h₃ : ∃ lists pos, L.Reads z₃ lists pos) :
    σ.label (a (FreeGroup.lift (L.leafOf (L.decodedLists (TwistLayout.combineAt operation z₁ z₂ z₃))) W
        (s.elim (fun r => ⟨L.code r, L.decodedPos (TwistLayout.combineAt operation z₁ z₂ z₃) dflt r⟩) id))) =
      operation
        (σ.label (a (FreeGroup.lift (L.leafOf (L.decodedLists z₁)) W
          (s.elim (fun r => ⟨L.code r, L.decodedPos z₁ dflt r⟩) id))))
        (σ.label (a (FreeGroup.lift (L.leafOf (L.decodedLists z₂)) W
          (s.elim (fun r => ⟨L.code r, L.decodedPos z₂ dflt r⟩) id))))
        (σ.label (a (FreeGroup.lift (L.leafOf (L.decodedLists z₃)) W
          (s.elim (fun r => ⟨L.code r, L.decodedPos z₃ dflt r⟩) id)))) := by
  obtain ⟨l, r, hq⟩ := TwistLayout.reads_combine hop hinj closed (TwistLayout.reads_decoded dflt h₁)
    (TwistLayout.reads_decoded dflt h₂) (TwistLayout.reads_decoded dflt h₃)
  obtain ⟨el, ep⟩ := TwistLayout.decoded_eq_of_reads hinj dflt r
  obtain ⟨κ, c₁, c₂, c₃, c₄, hl⟩ := TwistLayout.freeValue_commutes hop hinj hq W
  obtain ⟨κa, a₁, -, -, -, ha'⟩ := ha
  rw [el, ep]
  have key : ∀ x₁ x₂ x₃ x : σ.Slot, x₁.1 = x.1 → x₂.1 = x.1 → x₃.1 = x.1 →
      σ.label x = operation (σ.label x₁) (σ.label x₂) (σ.label x₃) →
      σ.label (a (FreeGroup.lift (L.leafOf l) W x)) = operation
        (σ.label (a (FreeGroup.lift (L.leafOf (L.decodedLists z₁)) W x₁)))
        (σ.label (a (FreeGroup.lift (L.leafOf (L.decodedLists z₂)) W x₂)))
        (σ.label (a (FreeGroup.lift (L.leafOf (L.decodedLists z₃)) W x₃))) := by
    intro x₁ x₂ x₃ x e₁ e₂ e₃ e
    refine ha' _ _ _ _ ?_ ?_ ?_ (hl x₁ x₂ x₃ x e₁ e₂ e₃ e)
    · rw [c₁, c₄, e₁]
    · rw [c₂, c₄, e₂]
    · rw [c₃, c₄, e₃]
  cases s with
  | inl r' =>
      exact key _ _ _ _ rfl rfl rfl (hop.embed_onCode _ _ _ _)
  | inr x => exact key x x x x rfl rfl rfl (hop.malTsev.1 _ _).symm

end Generic

/-! ## The code map at the expansion -/

section Plus

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.MovingNames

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

/-- The lifted letters of the expansion on the letters of its names. -/
local notation "𝐓𝐋" => routeLifted (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X)

variable (Dg : RibbonDiagram) {m : ℕ} {G Nm : Type*} [Group G] [SMul G Nm]
  (lv : (Fin m → Fin (plusTDatum X R ex).slotWidth) → ℕ → G)
  (nu : ℕ → (Fin m → Fin (plusTDatum X R ex).slotWidth) → Nm) (letterOf : ℕ → Fin (2 * (routeKeyData X R).names.length))
  (slotOf : ∀ Y, Nm → ∀ l, Fin ((plusTDatum X R ex).readerCount ((𝐓𝐋).lo l (letterOf Y))))

/-- **The code map of the selected word of a node** `Y` with the names `a ∘ ν_Y`, standing with its right end at the
lift `ς`: the code of the positions of the selected word in the typed word of the untyped word of the node. -/
def plusSelCode (Y : ℕ) (a : G) (ς : Equiv.Perm (ClassVariant D DL DR C))
    (z : Fin m → Fin (plusTDatum X R ex).slotWidth) :
    Fin ((𝐓𝐋).word (plusNodeWord Dg letterOf dualAt Y) (leftLift (𝐓𝐋).σ (plusNodeWord Dg letterOf dualAt Y) ς)).length →
      Fin (plusTDatum X R ex).slotWidth :=
  posCode (le_refl _) _ (selPosOf (stringSelOf Dg lv nu letterOf slotOf (plusStr_readerCount_dual X R ex) Y a z ς)
    (selOf_letters (dualL := dualAt) (plus_sigma_dual X R ex) (plus_lo_dual X R ex) lv nu slotOf
      (plusStr_readerCount_dual X R ex) Y a z ς))

/-- **The hypothesis `hgdef` of `plusStringSet_preserved`**: the selected word of the node is the selected word of the
typed word at the positions whose code is the code map. -/
theorem plusSelCode_def (Y : ℕ) (a : G) (ς : Equiv.Perm (ClassVariant D DL DR C))
    (z : Fin m → Fin (plusTDatum X R ex).slotWidth) :
    ∃ pos, stringSelOf Dg lv nu letterOf slotOf (plusStr_readerCount_dual X R ex) Y a z ς =
      selectedAt ((𝐓𝐋).word (plusNodeWord Dg letterOf dualAt Y) (leftLift (𝐓𝐋).σ (plusNodeWord Dg letterOf dualAt Y) ς)) pos ∧
      plusSelCode X R ex Dg lv nu letterOf slotOf Y a ς z =
        posCode (le_refl _) ((𝐓𝐋).word (plusNodeWord Dg letterOf dualAt Y)
          (leftLift (𝐓𝐋).σ (plusNodeWord Dg letterOf dualAt Y) ς)) pos :=
  ⟨_, eq_selectedAt_selPosOf _ _, rfl⟩

/-- **The code of the letter `j`** is the global slot of its letter at its slot in the selected word. -/
theorem plusSelCode_apply (Y : ℕ) (a : G) (ς : Equiv.Perm (ClassVariant D DL DR C))
    (z : Fin m → Fin (plusTDatum X R ex).slotWidth)
    (j : Fin ((𝐓𝐋).word (plusNodeWord Dg letterOf dualAt Y) (leftLift (𝐓𝐋).σ (plusNodeWord Dg letterOf dualAt Y) ς)).length) :
    plusSelCode X R ex Dg lv nu letterOf slotOf Y a ς z j =
      (plusTDatum X R ex).globalSlot ⟨(plusTDatum X R ex).letterSort (((𝐓𝐋).word (plusNodeWord Dg letterOf dualAt Y)
        (leftLift (𝐓𝐋).σ (plusNodeWord Dg letterOf dualAt Y) ς)).get j), (plusTDatum X R ex).readerSlot _
          (selPosOf (stringSelOf Dg lv nu letterOf slotOf (plusStr_readerCount_dual X R ex) Y a z ς)
            (selOf_letters (dualL := dualAt) (plus_sigma_dual X R ex) (plus_lo_dual X R ex) lv nu slotOf
              (plusStr_readerCount_dual X R ex) Y a z ς) j)⟩ :=
  rfl

/-- **The hypothesis `hg` of `plusStringSet_preserved`** from the commutation of the code of every letter with `φ`. -/
theorem plusSelCode_combine_of (op : Fin (plusTDatum X R ex).slotWidth → Fin (plusTDatum X R ex).slotWidth →
      Fin (plusTDatum X R ex).slotWidth → Fin (plusTDatum X R ex).slotWidth)
    (Inv : (Fin m → Fin (plusTDatum X R ex).slotWidth) → Prop) (Y : ℕ) (a : G)
    (ς : Equiv.Perm (ClassVariant D DL DR C))
    (h : ∀ j z₁ z₂ z₃, Inv z₁ → Inv z₂ → Inv z₃ →
      plusSelCode X R ex Dg lv nu letterOf slotOf Y a ς (fun i => op (z₁ i) (z₂ i) (z₃ i)) j =
        op (plusSelCode X R ex Dg lv nu letterOf slotOf Y a ς z₁ j)
          (plusSelCode X R ex Dg lv nu letterOf slotOf Y a ς z₂ j)
          (plusSelCode X R ex Dg lv nu letterOf slotOf Y a ς z₃ j)) :
    ∀ z₁ z₂ z₃, Inv z₁ → Inv z₂ → Inv z₃ →
      plusSelCode X R ex Dg lv nu letterOf slotOf Y a ς (fun i => op (z₁ i) (z₂ i) (z₃ i)) =
        fun j => op (plusSelCode X R ex Dg lv nu letterOf slotOf Y a ς z₁ j)
          (plusSelCode X R ex Dg lv nu letterOf slotOf Y a ς z₂ j)
          (plusSelCode X R ex Dg lv nu letterOf slotOf Y a ς z₃ j) :=
  fun z₁ z₂ z₃ h₁ h₂ h₃ => funext fun j => h j z₁ z₂ z₃ h₁ h₂ h₃

end Plus

/-! ## The commutation of the code map on `Inv` -/

section Commute

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.MovingNames

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

set_option quotPrecheck false
set_option hygiene false

/-- The typed datum of the expansion. -/
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
/-- The lifted letters of the expansion on the letters of its names. -/
local notation "𝐓𝐋" => routeLifted (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X)
/-- The twisted product of the slot permutations of the expansion by its lifts. -/
local notation "𝔊" => (𝐓𝐃).Perms ⋊[actHom (concHτ X).act (concHτ X).mul] Equiv.Perm (ClassVariant D DL DR C)

variable (r : Record) {E : OExpr (plusRD X (routeTyping X) (concExtra X)).signature [] []} {ps : List ℕ}
  (hE : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) (runText X Cp r) =
    some (⟨[], [], E⟩, ps)) (words : List GroupWordNode)

/-- The layout of the text. -/
local notation "𝐋𝐚𝐲" => plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE words
/-- The positions of the text. -/
local notation "𝐍" => ∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X (routeTyping X) (concExtra X)) (le_refl _) E
  (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE) j

variable (dflt : (s : Fin (𝐋𝐚𝐲).starts) →
    Fin (((𝐓𝐃).sortFrame (le_refl _) Finset.univ).size ((𝐋𝐚𝐲).code s)))
  (Dg : RibbonDiagram) {G Nm : Type*} [Group G] [SMul G Nm]
  (lv : (Fin 𝐍 → Fin (𝐓𝐃).slotWidth) → ℕ → G) (nu : ℕ → (Fin 𝐍 → Fin (𝐓𝐃).slotWidth) → Nm)
  (letterOf : ℕ → Fin (2 * (routeKeyData X (routeTyping X)).names.length))
  (slotOf : ∀ Y, Nm → ∀ l, Fin ((𝐓𝐃).readerCount ((𝐓𝐋).lo l (letterOf Y))))

/-- **The hypothesis `hg` of `plusStringSet_preserved` at the text of a record** (Lemma 14.36, 'the sets are
preserved', by (ML3) and (ML4)): when, on `Inv`, the code of every letter of the selected word is the global slot of
the image of a start or a slot under a value `F` of the text tuple with a word on `Inv`, followed by a fixed `a'` that
acts on the slots as a bijection commuting with the operation (the names `a ∘ ν_Y` of the letters, Lemma 14.47), the
code map commutes with `φ` on `Inv`. -/
theorem plusSelCode_combine {op : Fin (𝐓𝐃).slotWidth → Fin (𝐓𝐃).slotWidth → Fin (𝐓𝐃).slotWidth → Fin (𝐓𝐃).slotWidth}
    (hmal : IsMalTsev op) (hop : PlusFamilyOp X (routeTyping X) (concExtra X) (le_refl _) op) (Y : ℕ) (a : G)
    (ς : Equiv.Perm (ClassVariant D DL DR C))
    (hA : ∀ j, ∃ (a' : 𝔊) (F : List (Fin (textLabelCount (𝐓𝐃))) → 𝔊) (W : FreeGroup ℕ)
        (s : Fin (𝐋𝐚𝐲).starts ⊕ ((𝐓𝐃).sortFrame (le_refl _) Finset.univ).Slot),
      WordOnInv X Cp r hE words F W ∧
      (∃ aS : Equiv.Perm ((𝐓𝐃).sortFrame (le_refl _) Finset.univ).Slot,
        (∀ x, listHom (concHτ X).act (concHτ X).mul a' ((𝐓𝐃).sortFrameSlot (le_refl _) Finset.univ x) =
          (𝐓𝐃).sortFrameSlot (le_refl _) Finset.univ (aS x)) ∧
        (plusTwistOperation (le_refl _) hmal hop).Commutes (aS, aS, aS, aS)) ∧
      ∀ z, plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE words z →
        plusSelCode X (routeTyping X) (concExtra X) Dg lv nu letterOf slotOf Y a ς z j =
          (𝐓𝐃).globalSlot (listHom (concHτ X).act (concHτ X).mul a'
            (listHom (concHτ X).act (concHτ X).mul (F (List.ofFn (plusCodes (runWs X Cp r) hE z)))
              ((𝐓𝐃).sortFrameSlot (le_refl _) Finset.univ
                (s.elim (fun r' => ⟨(𝐋𝐚𝐲).code r', (𝐋𝐚𝐲).decodedPos z dflt r'⟩) id))))) :
    ∀ z₁ z₂ z₃, plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE words z₁ →
      plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE words z₂ →
      plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE words z₃ →
      plusSelCode X (routeTyping X) (concExtra X) Dg lv nu letterOf slotOf Y a ς (fun i => op (z₁ i) (z₂ i) (z₃ i)) =
        fun j => op (plusSelCode X (routeTyping X) (concExtra X) Dg lv nu letterOf slotOf Y a ς z₁ j)
          (plusSelCode X (routeTyping X) (concExtra X) Dg lv nu letterOf slotOf Y a ς z₂ j)
          (plusSelCode X (routeTyping X) (concExtra X) Dg lv nu letterOf slotOf Y a ς z₃ j) := by
  intro z₁ z₂ z₃ h₁ h₂ h₃
  funext j
  obtain ⟨a', F, W, s, hW, ⟨aS, haS, hc⟩, hv⟩ := hA j
  have h₄ : plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE words
      (fun i => op (z₁ i) (z₂ i) (z₃ i)) := plusInv_preserved (le_refl _) _ _ hE hmal hop words _ _ _ h₁ h₂ h₃
  have hval : ∀ z, plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE words z →
      plusSelCode X (routeTyping X) (concExtra X) Dg lv nu letterOf slotOf Y a ς z j =
        ((𝐓𝐃).sortFrame (le_refl _) Finset.univ).label (aS (FreeGroup.lift ((𝐋𝐚𝐲).leafOf ((𝐋𝐚𝐲).decodedLists z)) W
          (s.elim (fun r' => ⟨(𝐋𝐚𝐲).code r', (𝐋𝐚𝐲).decodedPos z dflt r'⟩) id))) := by
    intro z hz
    rw [hv z hz, ← hW.1 z (plusCodes (runWs X Cp r) hE z) hz (plusCodes_names hz), haS,
      RecordDatum.sortFrame_label]
    simp
  have hr : ∀ z, plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE words z →
      ∃ lists pos, (𝐋𝐚𝐲).Reads z lists pos := fun z hz => by
    obtain ⟨lists, pos, h, -⟩ := hz.1
    exact ⟨lists, pos, h⟩
  rw [hval _ h₄, hval _ h₁, hval _ h₂, hval _ h₃]
  exact freeLabel_perm_combine (plusTwistOperation (le_refl _) hmal hop)
    ((𝐓𝐃).sortFrame_label_injective (le_refl _) Finset.univ) (plusLayout_closed (le_refl _) _ _ hE hmal hop words)
    W s dflt aS hc (hr _ h₁) (hr _ h₂) (hr _ h₃)

end Commute

end SymPlGH.Paper.Section14Record
