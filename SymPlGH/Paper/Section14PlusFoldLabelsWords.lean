module

public import SymPlGH.Paper.Section14PlusFoldLabels
public import SymPlGH.Paper.Section14DiscRoot
public import SymPlGH.Paper.Section14MovingNamesRun

/-!
# The maps on `Inv` read at the codes of a tuple (Lemma 14.36, with Lemmas 14.47 and 14.54 (ML3))

The maps on `Inv` of the proof of Lemma 14.36 (the name of a letter at an occurrence, the bijections `a_o`, `b₁`, `b₂`,
`b` of Lemma 14.47, the local labels of a local tensor, the pattern of the port of a disc) are read at the codes of a
tuple: a value `F y` of the text tuple at the codes `y` of the tuple (`plusCodes`), a member of the twisted product,
acts on the global slots by `listHom (F y)`, and the map is the global slot of the image of a start or a fixed slot.
When `F` is a fixed word in the leaves of the root (`PairWord`), at every point of `Inv` this is the label of the image
of the start or the slot under a free word of the lists of the layout (`WordOnInv`, Lemma 14.54 (ML3)), so that the
map commutes with `φ` on `Inv`.

* `plusWordImage`: the global slot of the image of a start or a fixed slot under `listHom (F y)` at the codes `y` of a
  tuple;
* `plusWordImage_eq_freeLabel`: on `Inv` it is the free label of the layout of the word of `WordOnInv`;
* `plusWordsLab`, `plusWordsLab_congruent`: **the code of the images of a list of starts or slots under a list of
  values is a label congruence of `φ` on `Inv`**, when every value has a word on `Inv`;
* `labelCongruence_congr`: a label agreeing on a set with a label congruence on it is one; `finTupleCode_cast`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.MovingNames SymPlGH.Paper.Decorations

/-- **A label agreeing on a set with a label congruence on it is a label congruence on it.** -/
theorem labelCongruence_congr {D Q : Type*} {n : ℕ} {op : D → D → D → D} {P : (Fin n → D) → Prop}
    {l l' : (Fin n → D) → Q} (h : LabelCongruence op P l) (hP : PreservesRelation op P)
    (e : ∀ a, P a → l' a = l a) : LabelCongruence op P l' := by
  intro a b c a' b' c' ha hb hc ha' hb' hc' e₁ e₂ e₃
  have f₁ := e (tupleTernaryOperation op a b c) (hP _ _ _ ha hb hc)
  have f₂ := e (tupleTernaryOperation op a' b' c') (hP _ _ _ ha' hb' hc')
  rw [f₁, f₂]
  exact h a b c a' b' c' ha hb hc ha' hb' hc' (by rw [← e a ha, ← e a' ha', e₁])
    (by rw [← e b hb, ← e b' hb', e₂]) (by rw [← e c hc, ← e c' hc', e₃])

/-- The code of a tuple read through a cast of its positions. -/
theorem finTupleCode_cast {d m m' r : ℕ} (e : m = m') (h : d ^ m ≤ r) (h' : d ^ m' ≤ r) (t : Fin m' → Fin d) :
    finTupleCode h (fun i => t (Fin.cast e i)) = finTupleCode h' t := by
  subst e
  rfl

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

variable (r : Record) {E : OExpr (plusRD X (routeTyping X) (concExtra X)).signature [] []} {ps : List ℕ}
  (hE : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) (runText X Cp r) =
    some (⟨[], [], E⟩, ps)) (words : List GroupWordNode)

/-- The layout of the text. -/
local notation "𝐋𝐚𝐲" => plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE words
/-- The tuples of positions of the text. -/
local notation "𝒵" => Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X (routeTyping X) (concExtra X)) (le_refl _) E
  (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE) j) → Fin (𝐓𝐃).slotWidth
/-- The starts and the fixed slots of the layout of the text. -/
local notation "𝒮" => Fin (𝐋𝐚𝐲).starts ⊕ ((𝐓𝐃).sortFrame (le_refl _) Finset.univ).Slot

variable (dflt : (s : Fin (𝐋𝐚𝐲).starts) → Fin (((𝐓𝐃).sortFrame (le_refl _) Finset.univ).size ((𝐋𝐚𝐲).code s)))

/-- **The image of a start or a fixed slot under a value of the text tuple at the codes of a tuple**: the global slot
of the image, under `listHom (F y)` at the codes `y` of the tuple, of the start at its decoded position or of the fixed
slot. -/
def plusWordImage (F : List (Fin (textLabelCount (𝐓𝐃))) → 𝔊) (s : 𝒮) (z : 𝒵) : Fin (𝐓𝐃).slotWidth :=
  (𝐓𝐃).globalSlot (listHom (concHτ X).act (concHτ X).mul (F (List.ofFn (plusCodes (runWs X Cp r) hE z)))
    ((𝐓𝐃).sortFrameSlot (le_refl _) Finset.univ
      (s.elim (fun r' => ⟨(𝐋𝐚𝐲).code r', (𝐋𝐚𝐲).decodedPos z dflt r'⟩) id)))

/-- **On `Inv` the image under a value with a word on `Inv` is the free label of the layout of the word** (Lemma
14.54 (ML3)). -/
theorem plusWordImage_eq_freeLabel (F : List (Fin (textLabelCount (𝐓𝐃))) → 𝔊) (W : FreeGroup ℕ)
    (hW : WordOnInv X Cp r hE words F W) (s : 𝒮) (z : 𝒵)
    (hz : plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE words z) :
    plusWordImage X r hE words dflt F s z = (𝐋𝐚𝐲).freeLabel W s dflt z := by
  have h := hW.1 z (plusCodes (runWs X Cp r) hE z) hz (plusCodes_names hz)
    (s.elim (fun r' => ⟨(𝐋𝐚𝐲).code r', (𝐋𝐚𝐲).decodedPos z dflt r'⟩) id)
  unfold plusWordImage TwistLayout.freeLabel
  rw [RecordDatum.sortFrame_label, h]
  rfl

variable {r' : ℕ}

/-- **The label of a list of values with starts or slots**: the code of the images, among `r'` labels. -/
def plusWordsLab (Fs : List ((List (Fin (textLabelCount (𝐓𝐃))) → 𝔊) × 𝒮)) (hr : (𝐓𝐃).slotWidth ^ Fs.length ≤ r')
    (z : 𝒵) : Fin r' :=
  finTupleCode hr fun i => plusWordImage X r hE words dflt (Fs.get i).1 (Fs.get i).2 z

/-- **The label of a list of values with words on `Inv` is a label congruence of `φ` on `Inv`** (Lemma 14.36, by
(ML3)): for every Mal'tsev operation `φ` preserving the supports of the family of the labelled frame. -/
theorem plusWordsLab_congruent {op : Fin (𝐓𝐃).slotWidth → Fin (𝐓𝐃).slotWidth → Fin (𝐓𝐃).slotWidth → Fin (𝐓𝐃).slotWidth}
    (hmal : IsMalTsev op) (hop : PlusFamilyOp X (routeTyping X) (concExtra X) (le_refl _) op)
    (Fs : List ((List (Fin (textLabelCount (𝐓𝐃))) → 𝔊) × 𝒮)) (hr : (𝐓𝐃).slotWidth ^ Fs.length ≤ r')
    (hW : ∀ p ∈ Fs, ∃ W, WordOnInv X Cp r hE words p.1 W) :
    LabelCongruence op (plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE words)
      (plusWordsLab X r hE words dflt Fs hr) := by
  let Ws : List (FreeGroup ℕ × 𝒮) := Fs.attach.map fun p => (Classical.choose (hW p.1 p.2), p.1.2)
  have hlen : Ws.length = Fs.length := by simp [Ws]
  have hr' : (𝐓𝐃).slotWidth ^ Ws.length ≤ r' := by rw [hlen]; exact hr
  refine labelCongruence_congr (plusFoldLab_congruent (le_refl _) _ _ hE words dflt hmal hop Ws hr')
    (plusInv_preserved (le_refl _) _ _ hE hmal hop words) fun z hz => ?_
  unfold plusWordsLab plusFoldLab
  have e : (fun i : Fin Fs.length => plusWordImage X r hE words dflt (Fs.get i).1 (Fs.get i).2 z) =
      fun i => plusFreeLabels (le_refl _) _ _ hE words dflt Ws z (Fin.cast hlen.symm i) := by
    funext i
    have hp : Fs.get i ∈ Fs := List.get_mem _ _
    rw [plusWordImage_eq_freeLabel X r hE words dflt _ _ (Classical.choose_spec (hW _ hp)) _ z hz]
    simp [plusFreeLabels, Ws]
  rw [e]
  exact finTupleCode_cast hlen.symm hr hr' _

end SymPlGH.Paper.Section14Record
