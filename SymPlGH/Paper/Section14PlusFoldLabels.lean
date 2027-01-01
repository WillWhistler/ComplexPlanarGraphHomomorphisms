module

public import SymPlGH.Paper.Section14MovingNamesExpansion
public import SymPlGH.Evaluation.Summation.FrameFold
public import SymPlGH.Complexity.Structured.FixedFiniteValueTable

/-!
# The labels of the fold of the support on `Inv` (Lemma 14.36, the maps on `Inv`)

In the proof of Lemma 14.36 the fold of Lemma 12.9 uses on its first member `R₁ = Inv` maps of three kinds: the name
of a given letter at a given occurrence; the bijection `a_o` of an occurrence, or one of the bijections `b₁`, `b₂`, `b`
of Lemma 14.47; the local labels of a local tensor, or the pattern of the port of a disc, which contains its list. Each
has boundedly many values, and by (ML3) it is carried by `φ` to the map that `φ` induces on its values, so that 'same
value' is a preserved relation: the sets on which they take given values are members of the list of the fold, of the
second kind.

Each of these maps is, on `Inv`, a tuple of labels of images of starts or fixed slots under fixed free words of the
lists of the leaves (Lemma 14.54 (ML3), "in particular"). This file gives these tuples as labels of the fold:

* `finTupleCode`, `finTupleCode_injective`, `finTupleCodeP`, `finTupleCodeP_run`: the code of a tuple of boundedly many
  values among `r` labels, as a program on the lists of the values;
* `labelCongruence_of_combine`, `labelCongruence_mono`: a code of a map carried by the operation to the combination of
  its values is a label congruence, on every subset;
* `plusFreeLabels`, `plusFreeLabels_combine`: the tuple of the labels of the images of a list of starts or slots under
  a list of free words, carried by `φ` on `Inv` to the combination of its values (ML3);
* `plusFoldLab`, `plusFoldLab_congruent`, `plusFoldLab_congruent_of_sub`: **its code is a label congruence of `φ` on
  `Inv`**, and on every subset of `Inv`;
* `plusWordSlots`, `plusWordLab`, `plusWordLab_congruent`: the bijection of the slots taken by a free word (the
  bijection `a_o` of an occurrence, the bijections `b₁`, `b₂`, `b`, the list of a band), read as the labels of the
  images of all slots;
* `plusNameLab`, `plusNameLab_congruent`: the label of the image of one start or slot under one free word (the name of a
  letter at an occurrence);
* `plusFoldQuery_read`: a query program reading the code at the values computed by a program on a set of tuples.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured

/-! ## Codes of tuples of boundedly many values -/

section Codes

variable {d m r : ℕ} (h : d ^ m ≤ r)

/-- **The code of a tuple of `m` values among `d` as one of `r` labels**, when `d ^ m ≤ r`. -/
def finTupleCode (t : Fin m → Fin d) : Fin r :=
  Fin.castLE (by simpa using h) (Fintype.equivFin (Fin m → Fin d) t)

theorem finTupleCode_injective : Function.Injective (finTupleCode h) :=
  (Fin.castLE_injective _).comp (Fintype.equivFin _).injective

/-- The code of a list of values, the default off the lists of length `m`. -/
def finListCode (dflt : Fin r) (l : List (Fin d)) : Fin r :=
  if hl : l.length = m then finTupleCode h (fun i => l[i.val]'(hl ▸ i.isLt)) else dflt

/-- **The code of a tuple as a program** on the lists of the values: a lookup in the fixed table of the codes of all
tuples of `m` values. -/
def finTupleCodeP (dflt : Fin r) :
    Program (List (Fin d)) (Fin r) (listBitEncoding (finBitEncoding d)) (finBitEncoding r) :=
  fixedFiniteValueTableProgram (listBitEncoding (finBitEncoding d)) (finBitEncoding r)
    ((Finset.univ : Finset (Fin m → Fin d)).toList.map List.ofFn) (finListCode h dflt) dflt

theorem finListCode_ofFn (dflt : Fin r) (t : Fin m → Fin d) : finListCode h dflt (List.ofFn t) = finTupleCode h t := by
  unfold finListCode
  split_ifs with hl
  · congr 1
    funext i
    simp
  · exact absurd List.length_ofFn hl

/-- **The program computes the code of the tuple.** -/
theorem finTupleCodeP_run (dflt : Fin r) (t : Fin m → Fin d) :
    (finTupleCodeP h dflt).run (List.ofFn t) = finTupleCode h t := by
  rw [← finListCode_ofFn h dflt t]
  exact fixedFiniteValueTableProgram_mem _ _ _ _ _ _
    (List.mem_map.mpr ⟨t, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩)

end Codes

/-! ## Label congruences of maps carried by the operation -/

section Congruence

variable {D Q : Type*} {n m : ℕ} (op : D → D → D → D)

/-- **A label congruence on a subset is one on every smaller subset.** -/
theorem labelCongruence_mono {P P' : (Fin n → D) → Prop} {label : (Fin n → D) → Q}
    (h : LabelCongruence op P label) (hP : ∀ a, P' a → P a) : LabelCongruence op P' label :=
  fun a b c a' b' c' ha hb hc ha' hb' hc' e₁ e₂ e₃ =>
    h a b c a' b' c' (hP _ ha) (hP _ hb) (hP _ hc) (hP _ ha') (hP _ hb') (hP _ hc') e₁ e₂ e₃

/-- **The code of a map carried by the operation to the combination of its values is a label congruence** (Section
12): an injective code of the values of a map `g` that carries the combination of three points of `P` to the
combination of their values. -/
theorem labelCongruence_of_combine (P : (Fin n → D) → Prop) (g : (Fin n → D) → Fin m → D)
    (hg : ∀ a b c, P a → P b → P c →
      g (tupleTernaryOperation op a b c) = tupleTernaryOperation op (g a) (g b) (g c))
    (e : (Fin m → D) → Q) (he : Function.Injective e) : LabelCongruence op P (fun a => e (g a)) := by
  intro a b c a' b' c' ha hb hc ha' hb' hc' e₁ e₂ e₃
  show e (g _) = e (g _)
  rw [hg a b c ha hb hc, hg a' b' c' ha' hb' hc', he e₁, he e₂, he e₃]

end Congruence

/-! ## The labels of free words on `Inv` -/

section Plus

open SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.MovingNames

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

variable {q' : ℕ} (hq : (plusTDatum X R ex).slotWidth ≤ q') {op : Fin q' → Fin q' → Fin q' → Fin q'}
  (Xe : CompressedExpansion (plusRD X R ex).signature) (ws : WordProgram)
  {c : CExpr (plusRD X R ex).signature} {e₀ : OExpr (plusRD X R ex).signature [] []} {ps : List ℕ}
  (hE : CExpr.expandVars Xe ws c = some (⟨[], [], e₀⟩, ps)) (words : List GroupWordNode)

/-- The tuples of positions of the text. -/
local notation "𝒵" => Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) hq e₀ (CExpr.selectOf Xe ws hE) j) → Fin q'

/-- The starts and the fixed slots of the layout of the text. -/
local notation "𝒮" => Fin (plusLayout hq Xe ws hE words).starts ⊕ ((plusTDatum X R ex).sortFrame hq Finset.univ).Slot

variable (dflt : (s : Fin (plusLayout hq Xe ws hE words).starts) →
  Fin (((plusTDatum X R ex).sortFrame hq Finset.univ).size ((plusLayout hq Xe ws hE words).code s)))

/-- **The labels of the images of a list of starts or fixed slots under a list of free words of the lists of the
leaves** at a tuple of positions of the text (Lemma 14.54 (ML3)). -/
def plusFreeLabels (Ws : List (FreeGroup ℕ × 𝒮)) (z : 𝒵) : Fin Ws.length → Fin q' :=
  fun i => (plusLayout hq Xe ws hE words).freeLabel (Ws.get i).1 (Ws.get i).2 dflt z

/-- **(ML3): the labels of the images under free words carry the combination of three points of `Inv` by `φ` to the
combination of their values**, for every Mal'tsev operation `φ` preserving the supports of the family of the labelled
frame (`plusInv_ML3`). -/
theorem plusFreeLabels_combine (hmal : IsMalTsev op) (hop : PlusFamilyOp X R ex hq op) (Ws : List (FreeGroup ℕ × 𝒮))
    {z₁ z₂ z₃ : 𝒵} (h₁ : plusInv hq Xe ws hE words z₁) (h₂ : plusInv hq Xe ws hE words z₂)
    (h₃ : plusInv hq Xe ws hE words z₃) :
    plusFreeLabels hq Xe ws hE words dflt Ws (tupleTernaryOperation op z₁ z₂ z₃) =
      tupleTernaryOperation op (plusFreeLabels hq Xe ws hE words dflt Ws z₁)
        (plusFreeLabels hq Xe ws hE words dflt Ws z₂) (plusFreeLabels hq Xe ws hE words dflt Ws z₃) := by
  funext i
  exact plusInv_ML3 hq Xe ws hE hmal hop words (Ws.get i).1 (Ws.get i).2 dflt h₁ h₂ h₃

variable {r : ℕ}

/-- **The label of the fold at a list of free words with starts or slots**: the code, among `r` labels, of the tuple of
the labels of their images (the name of a letter at an occurrence, a bijection `a_o`, `b₁`, `b₂`, `b`, the local labels
of a local tensor, the pattern of the port of a disc). -/
def plusFoldLab (Ws : List (FreeGroup ℕ × 𝒮)) (hr : q' ^ Ws.length ≤ r) (z : 𝒵) : Fin r :=
  finTupleCode hr (plusFreeLabels hq Xe ws hE words dflt Ws z)

/-- **The label of the fold at free words is a label congruence of `φ` on `Inv`** (Lemma 14.36, by (ML3)): 'same value'
is preserved. -/
theorem plusFoldLab_congruent (hmal : IsMalTsev op) (hop : PlusFamilyOp X R ex hq op) (Ws : List (FreeGroup ℕ × 𝒮))
    (hr : q' ^ Ws.length ≤ r) :
    LabelCongruence op (plusInv hq Xe ws hE words) (plusFoldLab hq Xe ws hE words dflt Ws hr) :=
  labelCongruence_of_combine op _ (plusFreeLabels hq Xe ws hE words dflt Ws)
    (fun _ _ _ h₁ h₂ h₃ => plusFreeLabels_combine hq Xe ws hE words dflt hmal hop Ws h₁ h₂ h₃)
    (finTupleCode hr) (finTupleCode_injective hr)

/-- **On every subset of `Inv`** (a member of the list of the fold inside `R₁ = Inv`) the label of the fold at free
words is a label congruence of `φ`. -/
theorem plusFoldLab_congruent_of_sub (hmal : IsMalTsev op) (hop : PlusFamilyOp X R ex hq op)
    (Ws : List (FreeGroup ℕ × 𝒮)) (hr : q' ^ Ws.length ≤ r) (P : 𝒵 → Prop)
    (hP : ∀ z, P z → plusInv hq Xe ws hE words z) :
    LabelCongruence op P (plusFoldLab hq Xe ws hE words dflt Ws hr) :=
  labelCongruence_mono op (plusFoldLab_congruent hq Xe ws hE words dflt hmal hop Ws hr) hP

/-- **The starts of the images of all slots under a free word**: the word with every fixed slot, in a fixed order; the
tuple of their labels is the bijection of the slots that the word takes (Lemma 14.54 (ML4)). -/
def plusWordSlots (W : FreeGroup ℕ) : List (FreeGroup ℕ × 𝒮) :=
  ((Finset.univ : Finset ((plusTDatum X R ex).sortFrame hq Finset.univ).Slot).toList).map fun x => (W, Sum.inr x)

/-- **The label of the bijection taken by a free word** (the bijection `a_o` of an occurrence, the bijections `b₁`, `b₂`,
`b` of Lemma 14.47, the list of a band): the code of the labels of the images of all slots. -/
abbrev plusWordLab (W : FreeGroup ℕ) (hr : q' ^ (plusWordSlots hq Xe ws hE words W).length ≤ r) (z : 𝒵) : Fin r :=
  plusFoldLab hq Xe ws hE words dflt (plusWordSlots hq Xe ws hE words W) hr z

theorem plusWordLab_congruent (hmal : IsMalTsev op) (hop : PlusFamilyOp X R ex hq op) (W : FreeGroup ℕ)
    (hr : q' ^ (plusWordSlots hq Xe ws hE words W).length ≤ r) :
    LabelCongruence op (plusInv hq Xe ws hE words) (plusWordLab hq Xe ws hE words dflt W hr) :=
  plusFoldLab_congruent hq Xe ws hE words dflt hmal hop _ hr

/-- **The label of the image of one start or slot under one free word** (the name of a letter at an occurrence). -/
abbrev plusNameLab (W : FreeGroup ℕ) (s : 𝒮) (hr : q' ^ [(W, s)].length ≤ r) (z : 𝒵) : Fin r :=
  plusFoldLab hq Xe ws hE words dflt [(W, s)] hr z

theorem plusNameLab_congruent (hmal : IsMalTsev op) (hop : PlusFamilyOp X R ex hq op) (W : FreeGroup ℕ) (s : 𝒮)
    (hr : q' ^ [(W, s)].length ≤ r) :
    LabelCongruence op (plusInv hq Xe ws hE words) (plusNameLab hq Xe ws hE words dflt W s hr) :=
  plusFoldLab_congruent hq Xe ws hE words dflt hmal hop _ hr

end Plus

/-! ## The query of a code -/

section Query

variable {Ctx : Type} {bits : BitEncoding Ctx} {d r : ℕ}

/-- **A query reading the code of values computed by a program**: when a program computes, at a context, a label and a
tuple of a set `P`, the list of the `m` values of the map `g` at the label, the code program after it reads the code of
the values on `P`. -/
theorem plusFoldQuery_read {n m : ℕ} (hr : d ^ m ≤ r) (dflt : Fin r)
    (valP : Program ((Ctx × ℕ) × List (Fin d)) (List (Fin d))
      (prodBitEncoding (prodBitEncoding bits natBitEncoding) (listBitEncoding (finBitEncoding d)))
      (listBitEncoding (finBitEncoding d)))
    (P : (Fin n → Fin d) → Prop) (x : Ctx) (ℓ : ℕ) (g : (Fin n → Fin d) → Fin m → Fin d)
    (hval : ∀ a, P a → valP.run ((x, ℓ), List.ofFn a) = List.ofFn (g a)) (a : Fin n → Fin d) (ha : P a) :
    ((finTupleCodeP hr dflt).comp valP).run ((x, ℓ), List.ofFn a) = finTupleCode hr (g a) := by
  rw [Program.comp_run, hval a ha, finTupleCodeP_run]

end Query

end SymPlGH.Paper.Section14Record
