module

public import SymPlGH.Paper.Section14PlusFoldQueryProgramsPres
public import SymPlGH.Paper.Section14PlusFoldQueryProgramsStartVar
public import SymPlGH.Paper.Section14PlusFoldQueryProgramsCatalogue
public import SymPlGH.Paper.Section14PlusFoldQueryProgramsReachMap

/-!
# The codes of the names and of the bijections of the strings (proof of Lemma 14.36)

The bijections of the strings are read through their lists on the global slots (`plusGL`, the image of `plusG` under
`listHom`, with `plusGLHom`). A name is coded by its global slot (`plusCodeN`), a bijection by the global slots of the
images of the fixed slots (`plusCodeG`); both codes are injective, the fixed slots being all the global slots.

At a closed record, the image at the pair of the key of the name of a leaf is the global slot of the name `ν_Y`, the
start of the leaf being the start of the reader variable at the start of its run when it has one (`plusStS`,
`plusNameAtom`), and the image at a pair of the key of a slot is the global slot of the image of the fixed slot under
the bijection `b` of the slot (`plusSlotAtom`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames

attribute [local instance] Classical.propDecidable

/-- A tuple code does not see how the length of its tuples is written. -/
theorem finTupleCode_eq_of {d m m' r : ℕ} (e : m = m') (h : d ^ m ≤ r) (h' : d ^ m' ≤ r) (t : Fin m → Fin d)
    (t' : Fin m' → Fin d) (ht : ∀ i, t i = t' (Fin.cast e i)) : finTupleCode h t = finTupleCode h' t' := by
  subst e
  have : t = t' := funext fun i => ht i
  subst this
  rfl

/-- A slot with a child is one of the two slots. -/
theorem RibbonDiagram.slotChild_lt_two {D : RibbonDiagram} {Y c ch : ℕ} (h : D.slotChild Y c = some ch) : c < 2 := by
  by_contra hc
  obtain ⟨k, rfl⟩ : ∃ k, c = k + 2 := ⟨c - 2, by omega⟩
  unfold RibbonDiagram.slotChild at h
  split at h <;> simp_all

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'} (S : Section14Concrete X Cp)

set_option quotPrecheck false
set_option hygiene false

/-- The typed datum of the expansion. -/
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
/-- The twisted product of the slot permutations of the expansion by its lifts. -/
local notation "𝔊" => (𝐓𝐃).Perms ⋊[actHom (concHτ X).act (concHτ X).mul] Equiv.Perm (ClassVariant D DL DR C)
/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
/-- The global slots of the expansion. -/
local notation "𝐆𝐒" => Σ s, Fin ((𝐓𝐃).slots s)
/-- The fixed slots of the expansion. -/
local notation "𝐒𝐥" => ((𝐓𝐃).sortFrame (le_refl _) Finset.univ).Slot
/-- The global slot of a fixed slot. -/
local notation "𝐬𝐟" => (𝐓𝐃).sortFrameSlot (le_refl _) Finset.univ
/-- The lists of the twisted product. -/
local notation "𝐥𝐡" => listHom (concHτ X).act (concHτ X).mul
/-- The catalogue of the expansion. -/
local notation "𝐂" => concreteCat X
/-- The kit of the records. -/
local notation "𝐊" => recordKit X Cp.tagPeriod
/-- The diagram of the record. -/
local notation "𝐃𝐠" => Record.ribbonDiagram (concreteCat X) (recordKit X Cp.tagPeriod) r

/-! ## The bijections of the strings read on the global slots -/

section Group

variable {op : Fin (𝐓𝐃).slotWidth → Fin (𝐓𝐃).slotWidth → Fin (𝐓𝐃).slotWidth → Fin (𝐓𝐃).slotWidth}
  (hmal : IsMalTsev op) (hop : PlusFamilyOp X (routeTyping X) (concExtra X) (le_refl _) op)

/-- **The bijections of the strings read on the global slots**: the lists of the members of `plusG`. -/
def plusGL : Subgroup (Equiv.Perm 𝐆𝐒) := (plusG X hmal hop).map 𝐥𝐡

instance plusGL_fintype : Fintype (plusGL X hmal hop) := by
  classical
  exact Fintype.ofFinite _

/-- The list of a bijection of the strings. -/
def plusGLHom : plusG X hmal hop →* plusGL X hmal hop := (𝐥𝐡).subgroupMap (plusG X hmal hop)

theorem plusGLHom_surjective : Function.Surjective (plusGLHom X hmal hop) :=
  MonoidHom.subgroupMap_surjective _ _

theorem plusGLHom_apply (a : plusG X hmal hop) (v : 𝐆𝐒) :
    ((plusGLHom X hmal hop a : plusGL X hmal hop) : Equiv.Perm 𝐆𝐒) v = 𝐥𝐡 (a : 𝔊) v := rfl

end Group

/-! ## The codes -/

/-- Every global slot is a fixed slot. -/
theorem plusSF_surjective (y : 𝐆𝐒) : ∃ x : 𝐒𝐥, 𝐬𝐟 x = y :=
  ⟨_, (𝐓𝐃).sortFrameSlot_symm (le_refl _) Finset.univ y (Finset.mem_univ _)⟩

theorem plusGlobalSlot_surjective : Function.Surjective (𝐓𝐃).globalSlot :=
  (Fintype.equivFin _).surjective

/-- **A fixed slot of global slot `0`.** -/
def plusZeroSl : 𝐒𝐥 :=
  Classical.choose (show ∃ x : 𝐒𝐥, (𝐓𝐃).globalSlot (𝐬𝐟 x) = plusZeroSlot X from by
    obtain ⟨y, hy⟩ := plusGlobalSlot_surjective X (plusZeroSlot X)
    obtain ⟨x, rfl⟩ := plusSF_surjective X y
    exact ⟨x, hy⟩)

theorem plusZeroSl_spec : (𝐓𝐃).globalSlot (𝐬𝐟 (plusZeroSl X)) = plusZeroSlot X :=
  Classical.choose_spec (show ∃ x : 𝐒𝐥, (𝐓𝐃).globalSlot (𝐬𝐟 x) = plusZeroSlot X from by
    obtain ⟨y, hy⟩ := plusGlobalSlot_surjective X (plusZeroSlot X)
    obtain ⟨x, rfl⟩ := plusSF_surjective X y
    exact ⟨x, hy⟩)

variable {r' : ℕ}

/-- **The code of a name**: its global slot, among `r'` labels. -/
def plusCodeN (h : (𝐓𝐃).slotWidth ^ 1 ≤ r') (v : 𝐆𝐒) : Fin r' :=
  finTupleCode h fun _ : Fin 1 => (𝐓𝐃).globalSlot v

theorem plusCodeN_injective (h : (𝐓𝐃).slotWidth ^ 1 ≤ r') : Function.Injective (plusCodeN X h) :=
  fun _ _ e => (𝐓𝐃).globalSlot_injective (congrFun (finTupleCode_injective h e) 0)

variable {op : Fin (𝐓𝐃).slotWidth → Fin (𝐓𝐃).slotWidth → Fin (𝐓𝐃).slotWidth → Fin (𝐓𝐃).slotWidth}
  (hmal : IsMalTsev op) (hop : PlusFamilyOp X (routeTyping X) (concExtra X) (le_refl _) op)

/-- **The code of a bijection of the strings**: the global slots of the images of the fixed slots, in their order,
among `r'` labels. -/
def plusCodeG (h : (𝐓𝐃).slotWidth ^ (plusSlotsL X).length ≤ r') (a : plusGL X hmal hop) : Fin r' :=
  finTupleCode h fun i => (𝐓𝐃).globalSlot ((a : Equiv.Perm 𝐆𝐒) (𝐬𝐟 ((plusSlotsL X).get i)))

theorem plusCodeG_injective (h : (𝐓𝐃).slotWidth ^ (plusSlotsL X).length ≤ r') :
    Function.Injective (plusCodeG X hmal hop h) := by
  intro a b e
  have e' := finTupleCode_injective h e
  refine Subtype.ext (Equiv.ext fun y => ?_)
  obtain ⟨x, rfl⟩ := plusSF_surjective X y
  obtain ⟨i, hi⟩ := List.get_of_mem (Finset.mem_toList.mpr (Finset.mem_univ x))
  have := congrFun e' i
  rw [show (plusSlotsL X).get i = x from hi] at this
  exact (𝐓𝐃).globalSlot_injective this

/-! ## The images at the keys of the names and of the slots -/

variable (r : Record) {E : OExpr (plusRD X (routeTyping X) (concExtra X)).signature [] []} {ps : List ℕ}
  (hE : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) (runText X Cp r) =
    some (⟨[], [], E⟩, ps)) (words : List GroupWordNode)

/-- The layout of the text. -/
local notation "𝐋𝐚𝐲" => plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE words
/-- The starts and the fixed slots of the layout of the text. -/
local notation "𝒮" => Fin (𝐋𝐚𝐲).starts ⊕ 𝐒𝐥
/-- The tuples of positions of the text. -/
local notation "𝒵" => Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X (routeTyping X) (concExtra X)) (le_refl _) E
  (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE) j) → Fin (𝐓𝐃).slotWidth

/-- **The start of the name of a leaf**: at a labelled leaf the start of the reader variable at the start of its run,
when it is one; the fixed slot `xz` otherwise. -/
def plusStS (xz : 𝐒𝐥) (Y : ℕ) : 𝒮 :=
  if (𝐃𝐠).progNode Y = .leaf ∧ Record.LabelLeaf (Cat := 𝐂) (K := 𝐊) (r := r) Y then
    (plusSlotOf X r hE words (true, Record.startVar 𝐂 𝐊 r Y, xz)).getD (.inr xz)
  else .inr xz

include S in
/-- **The image at the key of the name of a leaf is the global slot of its name** `ν_Y`, at every closed record of
the run, when every start has a position. -/
theorem plusNameAtom {x : Input D} {root : ℕ} (h : (S.pieces.run x).outcome = some (r, root))
    (hpos : ∀ s, 0 < ((𝐓𝐃).sortFrame (le_refl _) Finset.univ).size ((𝐋𝐚𝐲).code s)) (x₀ : 𝐒𝐥) {Y : ℕ}
    (hY : Y < (𝐃𝐠).nNodes) (z : 𝒵) :
    plusAtom X r hE words ((3, Y, [], 0, 0), (true, Record.startVar 𝐂 𝐊 r Y, x₀)) z =
      (𝐓𝐃).globalSlot (plusNu X r hE words (fun s => ⟨0, hpos s⟩) (plusStS X r hE words (plusZeroSl X)) Y z) := by
  have hone : ∀ v : 𝐆𝐒, (𝐥𝐡 (1 : 𝔊)) v = v := fun v => by rw [map_one]; rfl
  unfold plusAtom
  rw [dif_pos hpos]
  by_cases hL : (𝐃𝐠).progNode Y = .leaf ∧ Record.LabelLeaf (Cat := 𝐂) (K := 𝐊) (r := r) Y
  · have hF : plusWordF X Cp r (3, Y, [], 0, 0) = some fun y => (𝐃𝐠).wLeaf
        (Record.leafVals 𝐂 𝐊 r (concTL X) (concHτ X) (textLabelCode (𝐓𝐃)) y) Y := by
      unfold plusWordF
      simp only [show ¬ ((3 : ℕ) = 0) by omega, show ¬ ((3 : ℕ) = 1) by omega, show ¬ ((3 : ℕ) = 2) by omega,
        ↓reduceIte]
      rw [if_pos ⟨hY, hL⟩]
      rfl
    rw [hF]
    have hslot : plusSlotOf X r hE words (true, Record.startVar 𝐂 𝐊 r Y, x₀) =
        plusSlotOf X r hE words (true, Record.startVar 𝐂 𝐊 r Y, plusZeroSl X) := by
      unfold plusSlotOf
      rfl
    rcases hs : plusSlotOf X r hE words (true, Record.startVar 𝐂 𝐊 r Y, x₀) with _ | s
    · -- no reader at the start: the leaf does not occur, and its bijection is the unit
      have hd : (𝐃𝐠).descOf Y = [] := by
        by_contra hd
        obtain ⟨x₁, hv⟩ := startVar_varLetters X S h hL.1 hL.2 hd
        obtain ⟨hj, b, hb⟩ := reader_of_varLetters X r hE hv
        unfold plusSlotOf at hs
        simp only [↓reduceIte] at hs
        rw [dif_pos ⟨hj, b, hb⟩] at hs
        cases hs
      have hS : plusStS X r hE words (plusZeroSl X) Y = .inr (plusZeroSl X) := by
        unfold plusStS
        rw [if_pos hL, ← hslot, hs]
        rfl
      unfold plusNu plusLeafW
      rw [if_pos hL, hS]
      unfold RibbonDiagram.wLeaf
      rw [if_pos hd, hone]
      exact (plusZeroSl_spec X).symm
    · have hS : plusStS X r hE words (plusZeroSl X) Y = s := by
        unfold plusStS
        rw [if_pos hL, ← hslot, hs]
        rfl
      unfold plusNu plusLeafW
      rw [if_pos hL, hS]
      rfl
  · have hF : plusWordF X Cp r (3, Y, [], 0, 0) = none := by
      unfold plusWordF
      simp only [show ¬ ((3 : ℕ) = 0) by omega, show ¬ ((3 : ℕ) = 1) by omega, show ¬ ((3 : ℕ) = 2) by omega,
        ↓reduceIte]
      rw [if_neg (fun h' => hL ⟨h'.2.1, h'.2.2⟩)]
    rw [hF]
    have hS : plusStS X r hE words (plusZeroSl X) Y = .inr (plusZeroSl X) := by
      unfold plusStS
      rw [if_neg hL]
    unfold plusNu plusLeafW
    rw [if_neg hL, hS, hone]
    exact (plusZeroSl_spec X).symm

/-- **The image at a pair of the key of a slot** is the global slot of the image of the fixed slot under the bijection
`b` of the slot at the values of the leaves, when every start has a position. -/
theorem plusSlotAtom (hpos : ∀ s, 0 < ((𝐓𝐃).sortFrame (le_refl _) Finset.univ).size ((𝐋𝐚𝐲).code s)) {Y c ch : ℕ}
    (hY : Y < (𝐃𝐠).nNodes) (hch : (𝐃𝐠).slotChild Y c = some ch) (x : 𝐒𝐥) (z : 𝒵) :
    plusAtom X r hE words ((2, Y, [], c, ch), (false, 0, x)) z =
      (𝐓𝐃).globalSlot (𝐥𝐡 ((𝐃𝐠).bSlot (plusLv X r hE z) Y c ch) (𝐬𝐟 x)) := by
  unfold plusAtom
  rw [dif_pos hpos]
  have hF : plusWordF X Cp r (2, Y, [], c, ch) = some fun y => (𝐃𝐠).bSlot
      (Record.leafVals 𝐂 𝐊 r (concTL X) (concHτ X) (textLabelCode (𝐓𝐃)) y) Y c ch := by
    unfold plusWordF
    simp only [show ¬ ((2 : ℕ) = 0) by omega, show ¬ ((2 : ℕ) = 1) by omega, ↓reduceIte]
    rw [if_pos ⟨hY, hch⟩]
    rfl
  rw [hF]
  rfl

end SymPlGH.Paper.Section14Record
