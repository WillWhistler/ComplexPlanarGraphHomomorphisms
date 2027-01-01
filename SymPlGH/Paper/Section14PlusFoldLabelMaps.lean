module

public import SymPlGH.Paper.Section14PlusFoldLabelsWords
public import SymPlGH.Paper.Section14PlusFoldDomain

/-!
# The maps on `Inv` of the fold of Lemma 14.36, at the label keys

The maps on `Inv` in the proof of Lemma 14.36 are read at the codes of a tuple from the values of the text tuple of
Lemma 14.54 (ML3), "in particular": the list of a band (the list of a disc), the bijection `a_o` of an occurrence, the
bijections `b₁`, `b₂`, `b` of the slots and the bijection of a labelled leaf of the program of Lemma 14.47. A **word
key** names one of these values, a **slot key** the start of a reader variable of the text or a fixed slot, and a **label key** is a list
of pairs of a word key and a slot key: its map is the code of the global slots of the images of the starts or slots
under the values (the name of a letter at an occurrence, a bijection read at all slots, the local labels of a local
tensor, the pattern of the port of a disc).

* `PlusWordKey`, `plusWordF`, `plusWordF_pairWord`: the values named by the word keys, fixed words in the leaves of the
  root (`PairWord`, Lemma 14.54 (ML3));
* `PlusLabKey`, `plusAtom`, `plusAtom_combine`: the image at one pair, carried by `φ` on `Inv` to the combination of
  its values, a constant off the keys that name a value and a start;
* `plusKeyLab`, `plusKeyLab_congruent`: **the map of a label key is a label congruence of `φ` on `Inv`**, among
  `r ≥ q ^ K` labels for the label keys of at most `K` pairs (the constant `0` at longer keys);
* `plusTextLab`, `plusLabMap`, `plusLabMap_congruent`: **the maps of the fold at the inputs**, for a catalogue of label
  keys at every input: the map at the label `ℓ` being that of the key at the position `ℓ` of the catalogue; every one is
  a label congruence of `φ` on the domain of the fold (`plusFoldDom`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.MovingNames SymPlGH.Paper.Decorations
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute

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

attribute [local instance] Classical.propDecidable

/-- The typed datum of the expansion. -/
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
/-- The twisted product of the slot permutations of the expansion by its lifts. -/
local notation "𝔊" => (𝐓𝐃).Perms ⋊[actHom (concHτ X).act (concHτ X).mul] Equiv.Perm (ClassVariant D DL DR C)
/-- The fixed slots of the expansion. -/
local notation "𝐒𝐥" => ((𝐓𝐃).sortFrame (le_refl _) Finset.univ).Slot

/-! ## The values named by the word keys -/

/-- **A word key** `(t, a, s, b, c)`: at the tag `t = 0` the band `(i, k) = (a, b)`, at `t = 1` the occurrence
`(Y, s, o) = (a, s, b)`, at `t = 2` the slot `(Y, c, ch) = (a, b, c)`, at `t = 3` the leaf `Y = a` of the program, at
`t = 4` the unit (the labels at the starts themselves). -/
abbrev PlusWordKey := ℕ × ℕ × List (ℕ × ℕ) × ℕ × ℕ

variable (Cp) in
/-- **The value of the text tuple named by a word key** at a record: the pair of a band, the bijection `a_o` of an
occurrence, the bijection `b` of a slot, the bijection of a labelled leaf of the program (Lemma 14.47); none at a band
beyond the composites, an occurrence off the path of its node, a slot without that child or a node that is not a
labelled leaf, at the nodes beyond the program and at the other tags. -/
def plusWordF (r : Record) (w : PlusWordKey) : Option (List (Fin (textLabelCount (𝐓𝐃))) → 𝔊) :=
  if w.1 = 0 then
    if w.2.1 < (compPairs (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r)
        (Record.plusD (concreteCat X) (recordKit X Cp.tagPeriod) r) 0).length then
      some fun y => bandPair (concHτ X) (textLabelCode (𝐓𝐃))
        (inProgram := inPC (concTL X) (plusDataKit X (routeBlocks X) (routeBanks X)).X
          (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r))
        (outP := outPC (concTL X) (plusDataKit X (routeBlocks X) (routeBanks X)).X
          (Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r))
        (X := (plusDataKit X (routeBlocks X) (routeBanks X)).X)
        (ws := Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r) 1
        (Record.plusD (concreteCat X) (recordKit X Cp.tagPeriod) r) y w.2.1 w.2.2.2.1
    else none
  else if w.1 = 1 then
    if w.2.1 < (Record.ribbonDiagram (concreteCat X) (recordKit X Cp.tagPeriod) r).nNodes ∧
        ((w.2.2.1, w.2.2.2.1) : List (ℕ × ℕ) × ℕ) ∈
          (Record.ribbonDiagram (concreteCat X) (recordKit X Cp.tagPeriod) r).path w.2.1 then
      some fun y => (Record.ribbonDiagram (concreteCat X) (recordKit X Cp.tagPeriod) r).aOcc
        (Record.leafVals (concreteCat X) (recordKit X Cp.tagPeriod) r (concTL X) (concHτ X) (textLabelCode (𝐓𝐃)) y)
        w.2.1 w.2.2.1 w.2.2.2.1
    else none
  else if w.1 = 2 then
    if w.2.1 < (Record.ribbonDiagram (concreteCat X) (recordKit X Cp.tagPeriod) r).nNodes ∧
        (Record.ribbonDiagram (concreteCat X) (recordKit X Cp.tagPeriod) r).slotChild w.2.1 w.2.2.2.1 =
          some w.2.2.2.2 then
      some fun y => (Record.ribbonDiagram (concreteCat X) (recordKit X Cp.tagPeriod) r).bSlot
        (Record.leafVals (concreteCat X) (recordKit X Cp.tagPeriod) r (concTL X) (concHτ X) (textLabelCode (𝐓𝐃)) y)
        w.2.1 w.2.2.2.1 w.2.2.2.2
    else none
  else if w.1 = 3 then
    if w.2.1 < (Record.ribbonDiagram (concreteCat X) (recordKit X Cp.tagPeriod) r).nNodes ∧
        (Record.ribbonDiagram (concreteCat X) (recordKit X Cp.tagPeriod) r).progNode w.2.1 = .leaf ∧
        Record.LabelLeaf (Cat := concreteCat X) (K := recordKit X Cp.tagPeriod) (r := r) w.2.1 then
      some fun y => (Record.ribbonDiagram (concreteCat X) (recordKit X Cp.tagPeriod) r).wLeaf
        (Record.leafVals (concreteCat X) (recordKit X Cp.tagPeriod) r (concTL X) (concHτ X) (textLabelCode (𝐓𝐃)) y)
        w.2.1
    else none
  else if w.1 = 4 then some fun _ => 1
  else none

/-- **Every value named by a word key is a fixed word in the leaves of the root** (Lemma 14.54 (ML3), "in
particular"). -/
theorem plusWordF_pairWord {r : Record} (h : Lemma1454WordsAt X Cp r) {w : PlusWordKey}
    {F : List (Fin (textLabelCount (𝐓𝐃))) → 𝔊} (hk : plusWordF X Cp r w = some F) :
    PairWord (concreteCat X) (recordKit X Cp.tagPeriod) r (concTL X) (concHτ X) (textLabelCode (𝐓𝐃)) F := by
  unfold plusWordF at hk
  split_ifs at hk with h0 hi h1 ho h2 hs h3 hl <;> cases hk
  · exact h.1 _ hi _
  · exact h.2.1 _ _ _
  · exact h.2.2.1 _ _ _
  · exact h.2.2.2.1 _ hl.2.1 hl.2.2
  · exact ⟨1, fun y => (map_one _).trans (map_one _).symm⟩

/-! ## The image at one pair of a word key and a slot key -/

/-- **A slot key** `(b, j, x)`: at `b = true` the start of the reader variable `j` of the text, at `b = false` the fixed
slot `x`. -/
abbrev PlusSlotKey := Bool × ℕ × 𝐒𝐥

/-- **A label key**: a list of pairs of a word key and a slot key. -/
abbrev PlusLabKey := List (PlusWordKey × PlusSlotKey X)

variable (r : Record) {E : OExpr (plusRD X (routeTyping X) (concExtra X)).signature [] []} {ps : List ℕ}
  (hE : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) (runText X Cp r) =
    some (⟨[], [], E⟩, ps)) (words : List GroupWordNode)

/-- The layout of the text. -/
local notation "𝐋𝐚𝐲" => plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE words
/-- The tuples of positions of the text. -/
local notation "𝒵" => Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X (routeTyping X) (concExtra X)) (le_refl _) E
  (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE) j) → Fin (𝐓𝐃).slotWidth

/-- The start or the fixed slot of a slot key: the start of a reader variable of the text, none at a number that is
no reader variable. -/
def plusSlotOf (k : PlusSlotKey X) : Option (Fin (𝐋𝐚𝐲).starts ⊕ 𝐒𝐥) :=
  if k.1 then
    if h : ∃ (hj : k.2.1 < ps.length) (x : Fin (𝐓𝐃).letters), (𝐓𝐋𝐔).liftKindAt 1 E
        (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE ⟨k.2.1, hj⟩) = .reader x then
      some (.inl (Fintype.equivFin ((𝐓𝐋𝐔).RdVar E (CExpr.selectOf (plusX X (routeTyping X) (concExtra X))
        (runWs X Cp r) hE)) ⟨⟨k.2.1, h.1⟩, h.2⟩))
    else none
  else some (.inr k.2.2)

/-- The slot `0`. -/
def plusZeroSlot : Fin (𝐓𝐃).slotWidth := ⟨0, plusTD_slotWidth_pos X (routeTyping X) (concExtra X)⟩

/-- **The image at one pair of a word key and a slot key** at a tuple: the global slot of the image of the start or
the slot under the value named by the word key at the codes of the tuple, when every start has a position; the slot
`0` otherwise. -/
def plusAtom (a : PlusWordKey × PlusSlotKey X) (z : 𝒵) : Fin (𝐓𝐃).slotWidth :=
  if hpos : ∀ s, 0 < ((𝐓𝐃).sortFrame (le_refl _) Finset.univ).size ((𝐋𝐚𝐲).code s) then
    match plusWordF X Cp r a.1, plusSlotOf X r hE words a.2 with
    | some F, some s => plusWordImage X r hE words (fun s => ⟨0, hpos s⟩) F s z
    | _, _ => plusZeroSlot X
  else plusZeroSlot X

/-- **The image at one pair carries the combination of three points of `Inv` by `φ` to the combination of its values**
(Lemma 14.54 (ML3)), at every Mal'tsev operation `φ` preserving the supports of the family of the labelled frame. -/
theorem plusAtom_combine (hW : Lemma1454WordsAt X Cp r)
    {op : Fin (𝐓𝐃).slotWidth → Fin (𝐓𝐃).slotWidth → Fin (𝐓𝐃).slotWidth → Fin (𝐓𝐃).slotWidth}
    (hmal : IsMalTsev op) (hop : PlusFamilyOp X (routeTyping X) (concExtra X) (le_refl _) op)
    (a : PlusWordKey × PlusSlotKey X) {z₁ z₂ z₃ : 𝒵}
    (h₁ : plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE words z₁)
    (h₂ : plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE words z₂)
    (h₃ : plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE words z₃) :
    plusAtom X r hE words a (tupleTernaryOperation op z₁ z₂ z₃) =
      op (plusAtom X r hE words a z₁) (plusAtom X r hE words a z₂) (plusAtom X r hE words a z₃) := by
  have hc : ∀ c, op c c c = c := fun c => hmal.1 c c
  unfold plusAtom
  split_ifs with hpos
  · rcases hF : plusWordF X Cp r a.1 with _ | F
    · exact (hc _).symm
    · rcases hs : plusSlotOf X r hE words a.2 with _ | s
      · exact (hc _).symm
      · simp only
        obtain ⟨E', ps', hE', hWW⟩ := hW.2.2.2.2
        have e := hE.symm.trans hE'
        simp only [Option.some.injEq, Prod.mk.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at e
        obtain ⟨rfl, rfl⟩ := e
        obtain ⟨W, hW'⟩ := hWW words F (plusWordF_pairWord X hW hF)
        have h₄ : plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE words
            (tupleTernaryOperation op z₁ z₂ z₃) := plusInv_preserved (le_refl _) _ _ hE hmal hop words _ _ _ h₁ h₂ h₃
        rw [plusWordImage_eq_freeLabel X r hE words _ F W hW' s _ h₄,
          plusWordImage_eq_freeLabel X r hE words _ F W hW' s _ h₁,
          plusWordImage_eq_freeLabel X r hE words _ F W hW' s _ h₂,
          plusWordImage_eq_freeLabel X r hE words _ F W hW' s _ h₃]
        exact plusInv_ML3 (le_refl _) _ _ hE hmal hop words W s _ h₁ h₂ h₃
  · exact (hc _).symm

/-! ## The map of a label key -/

variable {r' K : ℕ} (hK : (𝐓𝐃).slotWidth ^ K ≤ r')

include hK in
theorem plusKeyLab_pos : 0 < r' :=
  lt_of_lt_of_le (Nat.pow_pos (plusTD_slotWidth_pos X (routeTyping X) (concExtra X))) hK

/-- **The map of a label key** at a tuple, among `r'` labels: the code of the images at its pairs, for the keys of at
most `K` pairs; `0` at the longer keys. -/
def plusKeyLab (k : PlusLabKey X) (z : 𝒵) : Fin r' :=
  if h : k.length ≤ K then
    finTupleCode (le_trans (Nat.pow_le_pow_right (plusTD_slotWidth_pos X (routeTyping X) (concExtra X)) h) hK)
      fun i => plusAtom X r hE words (k.get i) z
  else ⟨0, plusKeyLab_pos X hK⟩

/-- **The map of a label key is a label congruence of `φ` on `Inv`** (Lemma 14.36, by (ML3)). -/
theorem plusKeyLab_congruent (hW : Lemma1454WordsAt X Cp r)
    {op : Fin (𝐓𝐃).slotWidth → Fin (𝐓𝐃).slotWidth → Fin (𝐓𝐃).slotWidth → Fin (𝐓𝐃).slotWidth}
    (hmal : IsMalTsev op) (hop : PlusFamilyOp X (routeTyping X) (concExtra X) (le_refl _) op) (k : PlusLabKey X) :
    LabelCongruence op (plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE words)
      (plusKeyLab X r hE words hK k) := by
  unfold plusKeyLab
  split_ifs with h
  · exact labelCongruence_of_combine op _ (fun z i => plusAtom X r hE words (k.get i) z)
      (fun _ _ _ h₁ h₂ h₃ => funext fun i => plusAtom_combine X r hE words hW hmal hop _ h₁ h₂ h₃)
      _ (finTupleCode_injective _)
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    rfl

/-! ## The maps of the fold at the inputs -/

variable (S : Section14Concrete X Cp)

/-- **The maps of the label keys of a catalogue at a closed text**: at the label `ℓ` the map of the key at the position
`ℓ` of the catalogue (the empty key beyond it); `0` without a closed text. -/
def plusTextLab (words : List GroupWordNode) (cat : List (PlusLabKey X)) :
    (o : Option (Σ r : Record, PlusClosedText X Cp r)) → ℕ → (Fin (plusTextArity X o) → Fin (𝐓𝐃).slotWidth) → Fin r'
  | some ⟨r, t⟩, ℓ => plusKeyLab X r t.hE words hK (cat.getD ℓ [])
  | none, _ => fun _ => ⟨0, plusKeyLab_pos X hK⟩

/-- **The maps of the fold at the inputs** (Lemma 14.36), for a catalogue `cat x` of label keys at every input: at the
label `ℓ` the map of the key at the position `ℓ` of the catalogue, on the tuples of the closed text of the input. -/
def plusLabMap (words : List GroupWordNode) (cat : Input D → List (PlusLabKey X)) (x : Input D) (ℓ : ℕ) :
    (Fin (plusFoldArity X S x) → Fin (𝐓𝐃).slotWidth) → Fin r' :=
  plusTextLab X hK words (cat x) (plusFoldText X S x) ℓ

/-- The closed text of an input comes from the outcome of its run. -/
theorem plusFoldText_outcome {x : Input D} {r : Record} {t : PlusClosedText X Cp r}
    (h : plusFoldText X S x = some ⟨r, t⟩) : ∃ root, (S.pieces.run x).outcome = some (r, root) := by
  unfold plusFoldText at h
  split at h
  · rename_i r₀ root ho
    split_ifs at h
    cases h
    exact ⟨root, ho⟩
  · cases h

/-- **Every map of a closed text of an outcome of the run is a label congruence of `φ` on its domain.** -/
theorem plusTextLab_congruent
    {op : Fin (𝐓𝐃).slotWidth → Fin (𝐓𝐃).slotWidth → Fin (𝐓𝐃).slotWidth → Fin (𝐓𝐃).slotWidth}
    (hmal : IsMalTsev op) (hop : PlusFamilyOp X (routeTyping X) (concExtra X) (le_refl _) op)
    (words : List GroupWordNode) (cat : List (PlusLabKey X)) (ℓ : ℕ) :
    ∀ o : Option (Σ r : Record, PlusClosedText X Cp r), (∀ r t, o = some ⟨r, t⟩ → Lemma1454WordsAt X Cp r) →
      LabelCongruence op (plusTextDom X words o) (plusTextLab X hK words cat o ℓ)
  | none, _ => fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  | some ⟨r, t⟩, hW => plusKeyLab_congruent X r t.hE words hK (hW r t rfl) hmal hop _

/-- **Every map of the fold is a label congruence of `φ` on the domain of the fold at every input** (Lemma 14.36, by
(ML3)): at every Mal'tsev operation `φ` preserving the supports of the family of the labelled frame. -/
theorem plusLabMap_congruent
    {op : Fin (𝐓𝐃).slotWidth → Fin (𝐓𝐃).slotWidth → Fin (𝐓𝐃).slotWidth → Fin (𝐓𝐃).slotWidth}
    (hmal : IsMalTsev op) (hop : PlusFamilyOp X (routeTyping X) (concExtra X) (le_refl _) op)
    (words : List GroupWordNode) (cat : Input D → List (PlusLabKey X)) (x : Input D) (ℓ : ℕ) :
    LabelCongruence op (plusFoldDom X S words x) (plusLabMap X hK S words cat x ℓ) :=
  plusTextLab_congruent X hK hmal hop words (cat x) ℓ (plusFoldText X S x) fun r t ho => by
    obtain ⟨root, hout⟩ := plusFoldText_outcome X S ho
    exact lemma_14_54_ML3_words X S hout

end SymPlGH.Paper.Section14Record
