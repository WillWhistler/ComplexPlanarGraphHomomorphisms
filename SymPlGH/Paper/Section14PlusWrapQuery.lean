module

public import SymPlGH.Paper.Section14PlusFoldLabelMaps
public import SymPlGH.Paper.Section14PlusFoldQueryProgramsDiscs

/-!
# Reading a wrap occurrence in the fold catalogue

At an occurrence on the path, each fixed slot is read through the
occurrence bijection. Its catalogue key lists the images of all the slots.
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

section FixedTwist

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
  {RT : RecordDatum P.L} {G : Type} [Group G] (TL : LiftedLetters RT P.R.letters G)
  {A : G → Matrix RT.Reg RT.Reg P.L.K} {act : G → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = P.R.readerCount a}
  {τ : G → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist TL A act P.R.readerCount hreaders τ) {d : ℕ}
  (code : RT.Perms ↪ Fin d) (y y' : List (Fin d))

private theorem wrapQuery_moves_right (ws : WordProgram) (c : CExpr P.R.signature)
    (ρ l : G) (vb j : ℕ) :
    (movesPair hτ l (srcMovesL TL code act (inPC TL P.X ws) (outPC TL P.X ws) P.X ws ρ c vb y j)).right =
      (movesPair hτ l (srcMovesL TL code act (inPC TL P.X ws) (outPC TL P.X ws) P.X ws ρ c vb y' j)).right := by
  induction c generalizing ρ l vb j with
  | comp f g ihf ihg => exact ihf _ _ _ _
  | tensor f g ihf ihg =>
    simp only [srcMovesL]
    split
    · rw [movesPair, movesPair, SemidirectProduct.mul_right, SemidirectProduct.mul_right, ihf]
    · exact ihg _ _ _ _
  | _ => rfl

private theorem wrapQuery_step_right (Y : ℕ) (B B' : OccBlock) :
    (Record.stepVal Cat K TL hτ code r y Y B B').right =
      (Record.stepVal Cat K TL hτ code r y' Y B B').right := by
  unfold Record.stepVal
  dsimp only
  split
  · dsimp only [srcPair]
    split
    · exact wrapQuery_moves_right TL hτ code y y' _ _ _ _ _ _
    · rw [SemidirectProduct.inv_right, SemidirectProduct.inv_right, wrapQuery_moves_right]
  · rfl
  · rfl

private theorem wrapQuery_ribbon_right (Y : ℕ) :
    (Record.ribbonValD Cat K TL hτ code r y Y).right = (Record.ribbonValD Cat K TL hτ code r y' Y).right := by
  let φ : RT.Perms ⋊[actHom hτ.act hτ.mul] G →* G := SemidirectProduct.rightHom
  change φ _ = φ _
  unfold Record.ribbonValD Record.ribbonVal
  rw [← ribbonValF_map, ← ribbonValF_map]
  have he : (fun X B B' => φ (Record.stepVal Cat K TL hτ code r y X B B')) =
      (fun X B B' => φ (Record.stepVal Cat K TL hτ code r y' X B B')) := by
    funext X B B'
    exact wrapQuery_step_right Cat K r TL hτ code y y' X B B'
  rw [he]

private theorem wrapQuery_start_right (ss : List StartStep) :
    (Record.startVal Cat K TL hτ code r y ss).right = (Record.startVal Cat K TL hτ code r y' ss).right := by
  induction ss with
  | nil => rfl
  | cons st rest ih =>
    cases st with
    | step f b =>
      rw [Record.startVal, Record.startVal, SemidirectProduct.mul_right, SemidirectProduct.mul_right, ih]
      cases f with
      | band i k =>
        simp only [Record.stepPairOne, bandPair, srcPair]
        split
        · rw [wrapQuery_moves_right TL hτ code y y']
        · rw [SemidirectProduct.inv_right, SemidirectProduct.inv_right, wrapQuery_moves_right TL hτ code y y']
      | _ => rfl
    | ribbon X p b =>
      cases b <;> simp only [Record.startVal, SemidirectProduct.mul_right, ih, Bool.false_eq_true, ite_false,
        ite_true, SemidirectProduct.inv_right, wrapQuery_ribbon_right Cat K r TL hτ code y y']
    | read o => exact ih

/-- The text changes the permutation part of the leaf values only. -/
theorem wrapQuery_leaf_right (k : ℕ) :
    (Record.leafVals Cat K r TL hτ code y k).right = (Record.leafVals Cat K r TL hτ code y' k).right := by
  unfold Record.leafVals
  split
  · unfold Record.jointVal
    split
    · split
      · exact wrapQuery_step_right Cat K r TL hτ code y y' _ _ _
      · rfl
    · rfl
  · exact wrapQuery_start_right Cat K r TL hτ code y y' _

/-- The same occurrence read at two text tuples has the same twist. -/
theorem wrapQuery_occ_right (Y : ℕ) (a : Occ) :
    ((Record.ribbonDiagram Cat K r).aOcc (Record.leafVals Cat K r TL hτ code y) Y a.1 a.2).right =
      ((Record.ribbonDiagram Cat K r).aOcc (Record.leafVals Cat K r TL hτ code y') Y a.1 a.2).right := by
  let φ : RT.Perms ⋊[actHom hτ.act hτ.mul] G →* G := SemidirectProduct.rightHom
  change φ _ = φ _
  rw [← RibbonDiagram.aOcc_map, ← RibbonDiagram.aOcc_map]
  have he : (fun k => φ (Record.leafVals Cat K r TL hτ code y k)) =
      (fun k => φ (Record.leafVals Cat K r TL hτ code y' k)) := by
    funext k
    exact wrapQuery_leaf_right Cat K r TL hτ code y y' k
  rw [he]

end FixedTwist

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

local notation "𝐃𝐠" => Record.ribbonDiagram (concreteCat X) (recordKit X Cp.tagPeriod) r
local notation "𝐎𝐕" => Record.leafVals (concreteCat X) (recordKit X Cp.tagPeriod) r (concTL X) (concHτ X)
  (textLabelCode (𝐓𝐃))

variable (Cp) in
/-- The occurrence value as a function of the text. -/
def plusOccValue (r : Record) (Y : ℕ) (a : Occ) (y : List (Fin (textLabelCount (𝐓𝐃)))) : 𝔊 :=
  (𝐃𝐠).aOcc (𝐎𝐕 y) Y a.1 a.2

variable (Cp) in
/-- A path occurrence gives a valid word query with precisely its own value. -/
theorem plusWordF_occ (r : Record) {Y : ℕ} {a : Occ} (hY : Y < (𝐃𝐠).nNodes) (ha : a ∈ (𝐃𝐠).path Y) :
    plusWordF X Cp r (1, Y, a.1, a.2, 0) = some (plusOccValue X Cp r Y a) := by
  simp only [plusWordF, Nat.one_ne_zero, ite_false, ite_true, hY, true_and, Prod.mk.eta, ha]
  rfl

variable (r : Record) {E : OExpr (plusRD X (routeTyping X) (concExtra X)).signature [] []} {ps : List ℕ}
  (hE : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) (runText X Cp r) =
    some (⟨[], [], E⟩, ps)) (words : List GroupWordNode)

/-- The layout of the text. -/
local notation "𝐋𝐚𝐲" => plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE words
/-- The tuples of positions of the text. -/
local notation "𝒵" => Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X (routeTyping X) (concExtra X)) (le_refl _) E
  (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE) j) → Fin (𝐓𝐃).slotWidth

local notation "𝐄𝐯" => (fun z : 𝒵 => List.ofFn (plusCodes (runWs X Cp r) hE z))
local notation "𝐈𝐧𝐯" => plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE words
local notation "𝐋𝐇" => listHom (concHτ X).act (concHτ X).mul
local notation "𝐒𝐅" => (𝐓𝐃).sortFrameSlot (le_refl _) Finset.univ

/-- At a valid word key, a fixed slot is sent to its global image. -/
theorem plusAtom_fixed_word {w : PlusWordKey} {F : List (Fin (textLabelCount (𝐓𝐃))) → 𝔊}
    (hw : plusWordF X Cp r w = some F) (x : 𝐒𝐥) {z : 𝒵} (hz : 𝐈𝐧𝐯 z) :
    plusAtom X r hE words (w, false, 0, x) z =
      (𝐓𝐃).globalSlot (𝐋𝐇 (F (𝐄𝐯 z)) (𝐒𝐅 x)) := by
  obtain ⟨_, pos, -⟩ := hz.1
  have hpos : ∀ s, 0 < ((𝐓𝐃).sortFrame (le_refl _) Finset.univ).size ((𝐋𝐚𝐲).code s) :=
    fun s => lt_of_le_of_lt (Nat.zero_le _) (pos s).isLt
  unfold plusAtom
  rw [dite_eq_left_of_eq_true (eq_true hpos)]
  change (match plusWordF X Cp r w, plusSlotOf X r hE words (false, 0, x) with
    | some F, some s => plusWordImage X r hE words (fun s => ⟨0, hpos s⟩) F s z
    | _, _ => plusZeroSlot X) = _
  rw [hw]
  rfl

/-- The slot query of an occurrence acts by its list permutation. -/
theorem plusAtom_occ {Y : ℕ} {a : Occ} (hY : Y < (𝐃𝐠).nNodes) (ha : a ∈ (𝐃𝐠).path Y)
    (x : 𝐒𝐥) {z : 𝒵} (hz : 𝐈𝐧𝐯 z) :
    plusAtom X r hE words ((1, Y, a.1, a.2, 0), false, 0, x) z =
      (𝐓𝐃).globalSlot (𝐋𝐇 (plusOccValue X Cp r Y a (𝐄𝐯 z)) (𝐒𝐅 x)) :=
  plusAtom_fixed_word X r hE words (plusWordF_occ X Cp r hY ha) x hz

/-- The catalogue lists these images in the fixed enumeration of slots. -/
theorem plusAtom_map_aoKey {Y : ℕ} {a : Occ} (hY : Y < (𝐃𝐠).nNodes) (ha : a ∈ (𝐃𝐠).path Y)
    {z : 𝒵} (hz : 𝐈𝐧𝐯 z) :
    (aoKey (Y, a)).map (fun b => plusAtom X r hE words b z) =
      (discSlotsL (Sl := 𝐒𝐥)).map fun x =>
        (𝐓𝐃).globalSlot (𝐋𝐇 (plusOccValue X Cp r Y a (𝐄𝐯 z)) (𝐒𝐅 x)) := by
  rw [aoKey, List.map_map]
  exact List.map_congr_left fun x _ => plusAtom_occ X r hE words hY ha x hz

variable {r' K : ℕ} (hK : (𝐓𝐃).slotWidth ^ K ≤ r')

/-- A bounded key recovers the atom value at every one of its pairs. -/
theorem plusKeyLab_eq_iff_atoms (k : PlusLabKey X) (hk : k.length ≤ K) (z z' : 𝒵) :
    plusKeyLab X r hE words hK k z = plusKeyLab X r hE words hK k z' ↔
    ∀ b ∈ k, plusAtom X r hE words b z = plusAtom X r hE words b z' := by
  unfold plusKeyLab
  rw [dite_eq_left_of_eq_true (eq_true hk), dite_eq_left_of_eq_true (eq_true hk),
    (finTupleCode_injective _).eq_iff]
  constructor
  · intro h b hb
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hb
    exact congrFun h i
  · exact fun h => funext fun i => h _ (List.get_mem k i)

/-- The bounded wrap key determines exactly the permutation on all global slots. -/
theorem plusKeyLab_aoKey_iff_listHom {Y : ℕ} {a : Occ} (hY : Y < (𝐃𝐠).nNodes)
    (ha : a ∈ (𝐃𝐠).path Y) (hk : (aoKey (Sl := 𝐒𝐥) (Y, a)).length ≤ K)
    {z z' : 𝒵} (hz : 𝐈𝐧𝐯 z) (hz' : 𝐈𝐧𝐯 z') :
    plusKeyLab X r hE words hK (aoKey (Y, a)) z = plusKeyLab X r hE words hK (aoKey (Y, a)) z' ↔
      𝐋𝐇 (plusOccValue X Cp r Y a (𝐄𝐯 z)) = 𝐋𝐇 (plusOccValue X Cp r Y a (𝐄𝐯 z')) := by
  rw [plusKeyLab_eq_iff_atoms X r hE words hK _ hk]
  constructor
  · intro h
    apply Equiv.ext
    intro g
    let x := ((𝐓𝐃).sortFrameSlotEquiv (le_refl _) Finset.univ).symm ⟨g, Finset.mem_univ _⟩
    have hx : 𝐒𝐅 x = g := (𝐓𝐃).sortFrameSlot_symm _ _ _ _
    have hb := h _ (List.mem_map.mpr ⟨x, by simp [discSlotsL], rfl⟩)
    change plusAtom X r hE words ((1, Y, a.1, a.2, 0), false, 0, x) z =
      plusAtom X r hE words ((1, Y, a.1, a.2, 0), false, 0, x) z' at hb
    rw [plusAtom_occ X r hE words hY ha x hz, plusAtom_occ X r hE words hY ha x hz', hx] at hb
    exact (𝐓𝐃).globalSlot_injective hb
  · intro h b hb
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hb
    exact (plusAtom_occ X r hE words hY ha x hz).trans
      ((congrArg (fun p : Equiv.Perm (Σ s, Fin ((𝐓𝐃).slots s)) => (𝐓𝐃).globalSlot (p (𝐒𝐅 x))) h).trans
        (plusAtom_occ X r hE words hY ha x hz').symm)

/-- Within the bound, equality of the wrap labels is equivalent to equality
of the full occurrence values, including the twist. -/
theorem plusKeyLab_aoKey_iff {Y : ℕ} {a : Occ} (hY : Y < (𝐃𝐠).nNodes)
    (ha : a ∈ (𝐃𝐠).path Y) (hk : (aoKey (Sl := 𝐒𝐥) (Y, a)).length ≤ K)
    {z z' : 𝒵} (hz : 𝐈𝐧𝐯 z) (hz' : 𝐈𝐧𝐯 z') :
    plusKeyLab X r hE words hK (aoKey (Y, a)) z = plusKeyLab X r hE words hK (aoKey (Y, a)) z' ↔
      plusOccValue X Cp r Y a (𝐄𝐯 z) = plusOccValue X Cp r Y a (𝐄𝐯 z') := by
  rw [plusKeyLab_aoKey_iff_listHom X r hE words hK hY ha hk hz hz']
  refine ⟨fun h => ?_, congrArg (𝐋𝐇)⟩
  have ht : (plusOccValue X Cp r Y a (𝐄𝐯 z)).right = (plusOccValue X Cp r Y a (𝐄𝐯 z')).right :=
    wrapQuery_occ_right (concreteCat X) (recordKit X Cp.tagPeriod) r (concTL X) (concHτ X)
      (textLabelCode (𝐓𝐃)) (𝐄𝐯 z) (𝐄𝐯 z') Y a
  rw [listHom_apply, listHom_apply, ht] at h
  exact SemidirectProduct.ext (slotSigma_injective (𝐓𝐃) (mul_right_cancel h)) ht

/-- At a catalogue position containing this occurrence key, the bound on the
catalogue suffices to decode the value from its label. -/
theorem plusKeyLab_aoKey_decode {Y : ℕ} {a : Occ} (hY : Y < (𝐃𝐠).nNodes)
    (ha : a ∈ (𝐃𝐠).path Y) (cat : List (PlusLabKey X)) (hcat : catKeyBound cat ≤ K)
    {i : ℕ} (hi : cat[i]? = some (aoKey (Y, a))) :
    ∃ decode : Fin r' → 𝔊, ∀ z : 𝒵, 𝐈𝐧𝐯 z →
      decode (plusKeyLab X r hE words hK (cat.getD i []) z) = plusOccValue X Cp r Y a (𝐄𝐯 z) := by
  have hk := le_trans (catKeyBound_le cat (List.mem_of_getElem? hi)) hcat
  rw [List.getD_eq_getElem?_getD, hi, Option.getD_some]
  let Q := plusKeyLab X r hE words hK (aoKey (Y, a))
  let V := fun z : 𝒵 => plusOccValue X Cp r Y a (𝐄𝐯 z)
  let A := fun b => ∃ z : 𝒵, 𝐈𝐧𝐯 z ∧ Q z = b
  refine ⟨fun b => if h : A b then V (Classical.choose h) else 1, ?_⟩
  intro z hz
  have hb : A (Q z) := ⟨z, hz, rfl⟩
  change (if h : A (Q z) then V (Classical.choose h) else 1) = V z
  rw [dite_eq_left_of_eq_true (eq_true hb)]
  obtain ⟨hz', he⟩ := Classical.choose_spec hb
  exact (plusKeyLab_aoKey_iff X r hE words hK hY ha hk hz' hz).mp he

end SymPlGH.Paper.Section14Record
