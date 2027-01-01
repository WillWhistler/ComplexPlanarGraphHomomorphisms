module

public import SymPlGH.Paper.Section14PlusWrapFamilyBandPos
public import SymPlGH.Paper.Section14PlusTableRead
public import SymPlGH.Paper.Section14PlusFoldSlpEval
public import SymPlGH.Paper.Section14PlusFoldQueryProgramsNames

/-!
# Lemma 14.36: the bijections of Lemma 14.47 and the names of the leaves at a tuple, as programs

The node pass of a band wrap reads, at every node of the program of `D⁺`, the bijections `b₁`, `b₂`, `b` of its child
slots at the tuple `z` and, at a leaf, its name `ν(z)`; at the key of the wrap it reads the bijection `a_o(z)` of the
occurrence. They are finite data computed from the tuple in polynomial time: the sequence of multiplications of
Lemma 14.47 is run on the lists of the leaves at the codes of the tuple (`slpEvalP`), and the value is read in the
bijections of the strings on the global slots (`plusWrapGLOf`). The name of a leaf is read off its image at its name
key (`plusAtomP`), the global slot of the name.

* `plusWrapSlotBijP`, `plusWrapSlotBijP_run`: **the bijection of the slot `c` of a node**, `bSlot (lv z) i c j` at the
  child `j` of the slot;
* `plusWrapOccBijP`, `plusWrapOccBijP_run`: **the bijection `a_o` of an occurrence** on the path of its node;
* `plusWrapLeafNameP`, `plusWrapLeafNameP_run`: **the name `ν_Y(z)` of a node** of the program.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Decorations.RibbonDiagram

/-- A node with a child slot is a node of the program. -/
theorem lt_nNodes_of_slotChild {D : RibbonDiagram} {i c j : ℕ} (h : D.slotChild i c = some j) : i < D.nNodes := by
  by_contra hi
  have he : D.progNode i = .empty := by
    unfold RibbonDiagram.progNode
    rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi)]
  unfold RibbonDiagram.slotChild at h
  rw [he] at h
  cases c <;> simp at h

/-- A leaf of the program is a node of the program. -/
theorem lt_nNodes_of_leaf {D : RibbonDiagram} {i : ℕ} (h : D.progNode i = .leaf) : i < D.nNodes := by
  by_contra hi
  have he : D.progNode i = .empty := by
    unfold RibbonDiagram.progNode
    rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi)]
  rw [he] at h
  cases h

end SymPlGH.Paper.Decorations.RibbonDiagram

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames
  SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (NB BB)

attribute [local instance] Classical.propDecidable

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'} (S : Section14Concrete X Cp)
  (Cp₀ : FramedCyclicPresentation D period) (finite : Cp₀.HasFiniteRawType)
  (hcoupon : PlusTDCouponsMemT X (routeTyping X) (concExtra X))

set_option quotPrecheck false
set_option hygiene false

/-- The typed datum of the expansion. -/
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
/-- The slot width of the expansion. -/
local notation "𝐝" => (plusTDatum X (routeTyping X) (concExtra X)).slotWidth
/-- The number of the labels of the text. -/
local notation "𝐜" => textLabelCount (plusTDatum X (routeTyping X) (concExtra X))
/-- The twisted product of the slot permutations of the expansion by its lifts. -/
local notation "𝔊" => (𝐓𝐃).Perms ⋊[actHom (concHτ X).act (concHτ X).mul] Equiv.Perm (ClassVariant D DL DR C)
/-- The global slots of the expansion. -/
local notation "𝐆𝐒" => Σ s, Fin ((𝐓𝐃).slots s)
/-- The fixed slots of the expansion. -/
local notation "𝐒𝐥" => ((𝐓𝐃).sortFrame (le_refl _) Finset.univ).Slot
/-- The global slot of a fixed slot. -/
local notation "𝐬𝐟" => (𝐓𝐃).sortFrameSlot (le_refl _) Finset.univ
/-- The catalogue of the expansion. -/
local notation "𝐂" => concreteCat X
/-- The kit of the records. -/
local notation "𝐊" => recordKit X Cp.tagPeriod
/-- The Mal'tsev property of the operation. -/
local notation "𝐡𝐦" => plusDI_hmal X (routeTyping X) (concExtra X) Cp₀ finite hcoupon
/-- The operation preserves the family. -/
local notation "𝐡𝐟" => plusDI_hfam X (routeTyping X) (concExtra X) Cp₀ finite hcoupon
/-- The bijections of the strings read on the global slots. -/
local notation "𝐆𝐋" => plusGL X 𝐡𝐦 𝐡𝐟
/-- The list of a bijection of the strings. -/
local notation "𝐇" => plusGLHom X 𝐡𝐦 𝐡𝐟
/-- The list of a member of the twisted product. -/
local notation "𝐋𝐇" => listHom (concHτ X).act (concHτ X).mul
local notation "𝐃𝐠" => Record.ribbonDiagram (𝐂) (𝐊) r
local notation "𝐗" => plusX X (routeTyping X) (concExtra X)
local notation "𝐰" => runWs X Cp r
/-- The lists of the leaves read in the bijections of the strings. -/
local notation "𝐥𝐯" => fun z ℓ => 𝐇 (plusLvG X 𝐡𝐦 𝐡𝐟 r t.hE z ℓ)

/-! ## The values in the bijections of the strings -/

/-- **A member of the twisted product read in the bijections of the strings on the global slots**: its list when
that is one of them, the unit otherwise. -/
def plusWrapGLOf (v : 𝔊) : 𝐆𝐋 := if hm : 𝐋𝐇 v ∈ 𝐆𝐋 then ⟨_, hm⟩ else 1

/-- The member of the bijections of the strings read off a member of their group. -/
theorem plusWrapGLOf_hom (g : plusG X 𝐡𝐦 𝐡𝐟) : plusWrapGLOf X Cp₀ finite hcoupon (g : 𝔊) = 𝐇 g := by
  have hm : 𝐋𝐇 (g : 𝔊) ∈ 𝐆𝐋 := by
    have e : ((𝐇 g : 𝐆𝐋) : Equiv.Perm 𝐆𝐒) = 𝐋𝐇 (g : 𝔊) := Equiv.ext fun v => plusGLHom_apply X 𝐡𝐦 𝐡𝐟 g v
    rw [← e]
    exact (𝐇 g).2
  unfold plusWrapGLOf
  rw [dite_eq_left_of_eq_true (eq_true hm)]
  exact Subtype.ext (Equiv.ext fun v => (plusGLHom_apply X 𝐡𝐦 𝐡𝐟 g v).symm)

/-! ## The programs -/

variable {J : Type} {eJ : BitEncoding J} (xP : Program J (Input D) eJ (InputBits D))
  (zsP : Program J (List (Fin 𝐝)) eJ (listBitEncoding (finBitEncoding 𝐝)))

/-- The codes of the labels of a tuple, as a program. -/
def plusWrapCodesP : Program J (List (Fin 𝐜)) eJ (listBitEncoding (finBitEncoding 𝐜)) :=
  (routeCodesProgram (RecordCodeLegs.ofSlots (𝐓𝐃) (le_refl _) (plusTD_laws X (routeTyping X) (concExtra X)))
    (textLabelCode (𝐓𝐃)) (plusKDP X S)).comp (xP.fanout zsP)

/-- The context of the lists of the leaves: the input and the codes. -/
def plusWrapCtxP : Program J (Input D × List (Fin 𝐜)) eJ
    (prodBitEncoding (InputBits D) (listBitEncoding (finBitEncoding 𝐜))) :=
  xP.fanout (plusWrapCodesP X S xP zsP)

/-- The sequence of the multiplications of Lemma 14.47 of the outcome, as a program. -/
def plusWrapSlpP : Program J (List InstrC) eJ (listBitEncoding InstrB) :=
  slpProgram.comp ((plusRibbonCodeP X S).comp xP)

/-- **The value of the slot `c` of a node**, in the twisted product: the register `(8, i, c, 0)` after the sequence
of Lemma 14.47 run on the lists of the leaves at the codes. -/
def plusWrapSlotValP (c : ℕ) : Program (J × ℕ) 𝔊 (prodBitEncoding eJ NB) (finTypeBits 𝔊) :=
  (slpEvalP (plusLeafValP X S)).comp
    ((((plusWrapSlpP X S xP).comp (projectFirst _ _)).fanout ((plusWrapCtxP X S xP zsP).comp (projectFirst _ _))).fanout
      (regP (constant _ NB 8) (projectSecond _ _) (constant _ NB c) (constant _ NB 0)))

/-- **The bijection of the slot `c` of a node**, read in the bijections of the strings. -/
def plusWrapSlotBijP (c : ℕ) : Program (J × ℕ) 𝐆𝐋 (prodBitEncoding eJ NB) (finTypeBits 𝐆𝐋) :=
  (ofFiniteDomain (finTypeBits 𝔊) (finTypeBits 𝐆𝐋) (plusWrapGLOf X Cp₀ finite hcoupon)).comp
    (plusWrapSlotValP X S xP zsP c)

/-- **The value of an occurrence `(s, o)` of a node**, in the twisted product: the register `(10, 0, 0, |s|)` after
the sequence of Lemma 14.47 followed by the multiplications of the occurrence. -/
def plusWrapOccValP (YP : Program J ℕ eJ NB) (sP : Program J (List (ℕ × ℕ)) eJ (listBitEncoding (prodBitEncoding NB NB)))
    (oP : Program J ℕ eJ NB) : Program J 𝔊 eJ (finTypeBits 𝔊) :=
  let occP := plusOccCodeP.comp (((plusRibbonCodeP X S).comp xP).fanout (YP.fanout (sP.fanout oP)))
  (slpEvalP (plusLeafValP X S)).comp
    ((((appendFramedList InstrB).comp ((plusWrapSlpP X S xP).fanout occP)).fanout (plusWrapCtxP X S xP zsP)).fanout
      (regP (constant _ NB 10) (constant _ NB 0) (constant _ NB 0) ((lengthFramedList _).comp sP)))

/-- **The bijection `a_o` of an occurrence**, read in the bijections of the strings. -/
def plusWrapOccBijP (YP : Program J ℕ eJ NB) (sP : Program J (List (ℕ × ℕ)) eJ (listBitEncoding (prodBitEncoding NB NB)))
    (oP : Program J ℕ eJ NB) : Program J 𝐆𝐋 eJ (finTypeBits 𝐆𝐋) :=
  (ofFiniteDomain (finTypeBits 𝔊) (finTypeBits 𝐆𝐋) (plusWrapGLOf X Cp₀ finite hcoupon)).comp
    (plusWrapOccValP X S xP zsP YP sP oP)

/-- The global slots are not empty. -/
theorem plusGSNonempty : Nonempty 𝐆𝐒 := ⟨𝐬𝐟 (plusZeroSl X)⟩

/-- **The global slot of a number**: the inverse of the numbering of the global slots. -/
def plusGSOf (k : Fin 𝐝) : 𝐆𝐒 := @Function.invFun _ _ (plusGSNonempty X) (𝐓𝐃).globalSlot k

theorem plusGSOf_globalSlot (v : 𝐆𝐒) : plusGSOf X ((𝐓𝐃).globalSlot v) = v :=
  @Function.leftInverse_invFun _ _ (plusGSNonempty X) _ (𝐓𝐃).globalSlot_injective v

/-- The word key and the slot key of the name of a node. -/
def plusWrapNameKeyP : Program (J × ℕ) (PlusWordKey × PlusSlotKey X) (prodBitEncoding eJ NB)
    (prodBitEncoding wordKeyB (slotKeyB X)) :=
  let iP : Program (J × ℕ) ℕ (prodBitEncoding eJ NB) NB := projectSecond _ _
  ((constant _ NB 3).fanout (iP.fanout ((constant _ (listBitEncoding (prodBitEncoding NB NB)) []).fanout
      ((constant _ NB 0).fanout (constant _ NB 0))))).fanout
    ((constant _ BB true).fanout (((plusStartVarP X S).comp ((xP.comp (projectFirst _ _)).fanout iP)).fanout
      (constant _ (finTypeBits 𝐒𝐥) (plusZeroSl X))))

/-- **The name of a node**, as a program: the global slot of its image at its name key. -/
def plusWrapLeafNameP : Program (J × ℕ) 𝐆𝐒 (prodBitEncoding eJ NB) (finTypeBits 𝐆𝐒) :=
  (ofFiniteDomain (finBitEncoding 𝐝) (finTypeBits 𝐆𝐒) (plusGSOf X)).comp
    ((plusAtomP X (plusKDP X S) (plusRibbonCodeP X S) (plusLeafValP X S) plusOccCodeP (plusBandP X S)
      (plusValidP X S)).comp
      (((xP.comp (projectFirst _ _)).fanout (plusWrapNameKeyP X S xP)).fanout (zsP.comp (projectFirst _ _))))

/-! ## The runs at a point of `Inv` -/

variable {x : Input D} {r : Record} {root : ℕ} (h : (S.pieces.run x).outcome = some (r, root))
  (t : PlusClosedText X Cp r) (words : List GroupWordNode)
  {z : PlusTextTuple X r t} (hz : plusInv (le_refl _) (𝐗) (𝐰) t.hE words z) (j₀ : J)
  (hx : xP.run j₀ = x) (hzs : zsP.run j₀ = List.ofFn z)

include h hz hx hzs in
theorem plusWrapCodesP_run :
    (plusWrapCodesP X S xP zsP).run j₀ = List.ofFn (plusCodes (𝐰) t.hE z) := by
  rw [plusWrapCodesP, Program.comp_run, Program.fanout_run, hx, hzs]
  exact plusCodesP_run (plusKDP X S) x (plusKDP_run X S x r root h t.hE) hz

include h hz hx hzs in
/-- The lists of the leaves read by the program at the context are those of the tuple. -/
theorem plusWrapCtx_leaf (ℓ : ℕ) :
    (plusLeafValP X S).run ((plusWrapCtxP X S xP zsP).run j₀, ℓ) = plusLv X r t.hE z ℓ := by
  rw [plusWrapCtxP, Program.fanout_run, hx, plusWrapCodesP_run X S xP zsP h t words hz j₀ hx hzs,
    plusLeafValP_run X S h]
  rfl

include h hx in
theorem plusWrapSlpP_run : (plusWrapSlpP X S xP).run j₀ = (𝐃𝐠).slp.map Instr.code := by
  rw [plusWrapSlpP, Program.comp_run, Program.comp_run, hx, plusRibbonCodeP_run X S h, slpProgram_run]

include h hz hx hzs in
/-- **The value of the slot `c` of a node is its bijection at the tuple**, at a slot with a child. -/
theorem plusWrapSlotValP_run {i c ch : ℕ} (hch : (𝐃𝐠).slotChild i c = some ch) :
    (plusWrapSlotValP X S xP zsP c).run (j₀, i) = (𝐃𝐠).bSlot (plusLv X r t.hE z) i c ch := by
  have hY : i < (𝐃𝐠).nNodes := RibbonDiagram.lt_nNodes_of_slotChild hch
  have hF : plusWordF X Cp r (2, i, [], c, ch) = some fun y => (𝐃𝐠).bSlot
      (Record.leafVals 𝐂 𝐊 r (concTL X) (concHτ X) (textLabelCode (𝐓𝐃)) y) i c ch := by
    unfold plusWordF
    simp only [show ¬ ((2 : ℕ) = 0) by omega, show ¬ ((2 : ℕ) = 1) by omega, ↓reduceIte]
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hY, hch⟩)]
    rfl
  have hv := plusValueOf_eq X r S h (List.ofFn (plusCodes (𝐰) t.hE z)) (2, i, [], c, ch) hF
    (plusLv X r t.hE z) (fun ℓ => rfl) 1 (fun h0 => by simp at h0)
  rw [plusWrapSlotValP]
  simp only [Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, regP_run, constant_run,
    slpEvalP_run_codes, plusWrapSlpP_run X S xP h j₀ hx]
  have henv : (env0 fun ℓ => (plusLeafValP X S).run ((plusWrapCtxP X S xP zsP).run j₀, ℓ)) =
      env0 (plusLv X r t.hE z) := by
    funext ℓ
    unfold env0
    split_ifs
    · exact plusWrapCtx_leaf X S xP zsP h t words hz j₀ hx hzs _
    · rfl
  rw [henv]
  simp only [plusValueOf, show ¬ ((2 : ℕ) = 0) by omega, show ¬ ((2 : ℕ) = 1) by omega, ↓reduceIte] at hv
  exact hv

include h hz hx hzs in
/-- **The program of the slot `c` of a node computes the bijection of the slot at the tuple** (Lemma 14.47), read in
the bijections of the strings, at a slot with a child. -/
theorem plusWrapSlotBijP_run {i c ch : ℕ} (hch : (𝐃𝐠).slotChild i c = some ch) :
    (plusWrapSlotBijP X S Cp₀ finite hcoupon xP zsP c).run (j₀, i) = (𝐃𝐠).bSlot ((𝐥𝐯) z) i c ch := by
  rw [plusWrapSlotBijP, Program.comp_run, ofFiniteDomain_run,
    plusWrapSlotValP_run X S xP zsP h t words hz j₀ hx hzs hch,
    ← plusLvG_bSlot X S 𝐡𝐦 𝐡𝐟 r t.hE words h hz i c ch, plusWrapGLOf_hom,
    RibbonDiagram.bSlot_map 𝐇 (plusLvG X 𝐡𝐦 𝐡𝐟 r t.hE z) i c ch]

include h hz hx hzs in
/-- **The value of an occurrence on the path of its node is the list of the occurrence at the tuple.** -/
theorem plusWrapOccValP_run (YP : Program J ℕ eJ NB)
    (sP : Program J (List (ℕ × ℕ)) eJ (listBitEncoding (prodBitEncoding NB NB))) (oP : Program J ℕ eJ NB)
    (hY : YP.run j₀ < (𝐃𝐠).nNodes) (ho : (sP.run j₀, oP.run j₀) ∈ (𝐃𝐠).path (YP.run j₀)) :
    (plusWrapOccValP X S xP zsP YP sP oP).run j₀ =
      plusOccValue X Cp r (YP.run j₀) (sP.run j₀, oP.run j₀) (List.ofFn (plusCodes (𝐰) t.hE z)) := by
  have hF := plusWordF_occ X Cp r hY ho
  have hv := plusValueOf_eq X r S h (List.ofFn (plusCodes (𝐰) t.hE z)) (1, YP.run j₀, sP.run j₀, oP.run j₀, 0) hF
    (plusLv X r t.hE z) (fun ℓ => rfl) 1 (fun h0 => by simp at h0)
  rw [plusWrapOccValP]
  simp only [Program.comp_run, Program.fanout_run, appendFramedList_run, regP_run, constant_run,
    lengthFramedList_run, slpEvalP_run_codes, plusWrapSlpP_run X S xP h j₀ hx, hx, plusRibbonCodeP_run X S h,
    plusOccCodeP_run]
  have henv : (env0 fun ℓ => (plusLeafValP X S).run ((plusWrapCtxP X S xP zsP).run j₀, ℓ)) =
      env0 (plusLv X r t.hE z) := by
    funext ℓ
    unfold env0
    split_ifs
    · exact plusWrapCtx_leaf X S xP zsP h t words hz j₀ hx hzs _
    · rfl
  rw [henv]
  simp only [plusValueOf, show ¬ ((1 : ℕ) = 0) by omega, ↓reduceIte] at hv
  exact hv

set_option maxHeartbeats 4000000 in
include h hz hx hzs in
/-- **The program of the bijection `a_o` computes the bijection of the occurrence at the tuple** (Lemma 14.47), read
in the bijections of the strings, at an occurrence on the path of its node; its list is the list of the occurrence. -/
theorem plusWrapOccBijP_run (YP : Program J ℕ eJ NB)
    (sP : Program J (List (ℕ × ℕ)) eJ (listBitEncoding (prodBitEncoding NB NB))) (oP : Program J ℕ eJ NB)
    (hY : YP.run j₀ < (𝐃𝐠).nNodes) (ho : (sP.run j₀, oP.run j₀) ∈ (𝐃𝐠).path (YP.run j₀)) :
    (plusWrapOccBijP X S Cp₀ finite hcoupon xP zsP YP sP oP).run j₀ =
        (𝐃𝐠).aOcc ((𝐥𝐯) z) (YP.run j₀) (sP.run j₀) (oP.run j₀) ∧
      (((plusWrapOccBijP X S Cp₀ finite hcoupon xP zsP YP sP oP).run j₀ : 𝐆𝐋) : Equiv.Perm 𝐆𝐒) =
        𝐋𝐇 (plusOccValue X Cp r (YP.run j₀) (sP.run j₀, oP.run j₀) (List.ofFn (plusCodes (𝐰) t.hE z))) := by
  have e2 : (((𝐃𝐠).aOcc (fun ℓ => plusLvG X 𝐡𝐦 𝐡𝐟 r t.hE z ℓ) (YP.run j₀) (sP.run j₀) (oP.run j₀) :
      plusG X 𝐡𝐦 𝐡𝐟) : 𝔊) = plusOccValue X Cp r (YP.run j₀) (sP.run j₀, oP.run j₀)
        (List.ofFn (plusCodes (𝐰) t.hE z)) := by
    exact (RibbonDiagram.aOcc_map (plusG X 𝐡𝐦 𝐡𝐟).subtype (fun ℓ => plusLvG X 𝐡𝐦 𝐡𝐟 r t.hE z ℓ) (sP.run j₀)
      (YP.run j₀) (oP.run j₀)).symm.trans
        (RibbonDiagram.aOcc_congr (fun Y' k => plusLvG_trV X S 𝐡𝐦 𝐡𝐟 r t.hE words h hz Y' k) _ _ _)
  have e1 : (plusWrapOccBijP X S Cp₀ finite hcoupon xP zsP YP sP oP).run j₀ =
      (𝐃𝐠).aOcc ((𝐥𝐯) z) (YP.run j₀) (sP.run j₀) (oP.run j₀) := by
    rw [plusWrapOccBijP, Program.comp_run, ofFiniteDomain_run,
      plusWrapOccValP_run X S xP zsP h t words hz j₀ hx hzs YP sP oP hY ho, ← e2, plusWrapGLOf_hom,
      RibbonDiagram.aOcc_map 𝐇 (fun ℓ => plusLvG X 𝐡𝐦 𝐡𝐟 r t.hE z ℓ)]
  refine ⟨e1, ?_⟩
  rw [e1]
  exact plusAOcc_coe X S Cp₀ finite hcoupon h t words hz _ _ _

set_option maxHeartbeats 4000000 in
include h hz hx hzs in
/-- **The program of the names computes the name `ν_Y(z)` of a node of the program.** -/
theorem plusWrapLeafNameP_run (hpos : PlusPosAt X r t words) {i : ℕ} (hi : i < (𝐃𝐠).nNodes) :
    (plusWrapLeafNameP X S xP zsP).run (j₀, i) =
      plusNu X r t.hE words (fun s => ⟨0, hpos s⟩) (plusStS X r t.hE words (plusZeroSl X)) i z := by
  have hkey : (plusWrapNameKeyP X S xP).run (j₀, i) =
      ((3, i, [], 0, 0), (true, Record.startVar 𝐂 𝐊 r i, plusZeroSl X)) := by
    simp only [plusWrapNameKeyP, Program.comp_run, Program.fanout_run, constant_run, projectFirst_run,
      projectSecond_run, hx, plusStartVarP_run X S h]
  have hat := plusAtomP_eq X (plusKDP X S) (plusRibbonCodeP X S) (plusLeafValP X S) plusOccCodeP (plusBandP X S)
    (plusValidP X S) S h t.hE words (plusKDP_run X S x r root h t.hE) (plusRibbonCodeP_run X S h)
    (fun y j => plusLeafValP_run X S h y j) (fun Dg Y s o => plusOccCodeP_run Dg Y s o)
    (fun i k y => plusBandP_run X S h i k y) (fun w => plusValidP_run X S h w)
    ((3, i, [], 0, 0), (true, Record.startVar 𝐂 𝐊 r i, plusZeroSl X)) z hz
  rw [plusWrapLeafNameP, Program.comp_run, Program.comp_run, Program.fanout_run, Program.fanout_run,
    Program.comp_run, Program.comp_run, projectFirst_run, hx, hzs, hkey, hat,
    plusNameAtom X S r t.hE words h hpos (plusZeroSl X) hi z, ofFiniteDomain_run, plusGSOf_globalSlot]

end SymPlGH.Paper.Section14Record
