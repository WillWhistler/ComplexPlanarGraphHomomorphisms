module

public import SymPlGH.Paper.Section14PlusStringCodeMap

/-!
# The codes of the selected words of the nodes at the names of the letters (proof of Lemma 14.36)

The sets of the classes reached by the strings of `D⁺` are read at the names of the letters of the nodes: at a leaf
the label at the start of its run moved by the bijection of the leaf, moved by the bijections `b` of the slots on the
way to the node and by a fixed `a` (Lemma 14.47). This file gives the names, reads the codes of the selected words at
them and shows that the codes commute with `φ` on `Inv` (Lemma 14.54 (ML3), (ML4)).

* `TwistLayout.code_lift_leafOf`: the code of the image of a slot under a free word of allowed lists does not depend on
  the lists (the code maps of the occurrences);
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.TwistLayout

open SymPlGH

variable {d : ℕ} {σ : SlotFrame d} {n : ℕ} {L : TwistLayout σ n}

/-- The code maps of the leaves of the word program. -/
def codeLeaf (L : TwistLayout σ n) (f : ℕ) : Equiv.Perm (Fin σ.codes) :=
  if h : f < L.occurrences then L.codeMap ⟨f, h⟩ else 1

/-- **The code of the image of a slot under a free word of allowed lists** is the image of its code under the word
of the code maps. -/
theorem code_lift_leafOf {lists : Fin L.occurrences → Equiv.Perm σ.Slot} (hl : ∀ f, lists f ∈ L.allowed f)
    (W : FreeGroup ℕ) (x : σ.Slot) :
    (FreeGroup.lift (L.leafOf lists) W x).1 = FreeGroup.lift L.codeLeaf W x.1 := by
  induction W using FreeGroup.induction_on generalizing x with
  | one => rfl
  | of j =>
      simp only [FreeGroup.lift_apply_of, leafOf, codeLeaf]
      split_ifs with h
      · exact L.allowed_code _ _ (hl _) x
      · rfl
  | inv_of j ih =>
      rw [map_inv, map_inv]
      apply (FreeGroup.lift L.codeLeaf (FreeGroup.of j)).injective
      rw [← ih]
      change ((FreeGroup.lift (L.leafOf lists) (FreeGroup.of j))
          ((FreeGroup.lift (L.leafOf lists) (FreeGroup.of j)).symm x)).1 =
        (FreeGroup.lift L.codeLeaf (FreeGroup.of j)) ((FreeGroup.lift L.codeLeaf (FreeGroup.of j)).symm x.1)
      simp
  | mul u v hu hv =>
      simp only [map_mul, Equiv.Perm.mul_apply]
      rw [hu, hv]

end SymPlGH.Record.Direct.TwistLayout

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.Decorations SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The entries of the selected word of a node -/

section Entries

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] [Finite H]
  {T : LiftedLetters R n H} {D : RibbonDiagram} {letterOf : ℕ → Fin n} {dualL : Fin n → Fin n}
  (hσd : ∀ a, T.σ (dualL a) = (T.σ a)⁻¹) (hlod : ∀ l a, T.lo (T.σ a * l) (dualL a) = R.dual (T.lo l a))
  {Z G Nm : Type*} [Group G] [SMul G Nm] (lv : Z → ℕ → G) (nu : ℕ → Z → Nm)
  (slotOf : ∀ Y, Nm → ∀ l, Fin (R.readerCount (T.lo l (letterOf Y))))
  (hrc : ∀ x, R.readerCount (R.dual x) = R.readerCount x)

include hσd hlod in
/-- The number of the letters of the selected word of a node does not depend on the names or the point. -/
theorem length_selOf (Y : ℕ) (a a' : G) (z z' : Z) (l : H) :
    (stringSelOf D lv nu letterOf slotOf hrc Y a z l).length = (stringSelOf D lv nu letterOf slotOf hrc Y a' z' l).length := by
  have h := selOf_letters (D := D) (letterOf := letterOf) (dualL := dualL) hσd hlod lv nu slotOf hrc Y a z l
  have h' := selOf_letters (D := D) (letterOf := letterOf) (dualL := dualL) hσd hlod lv nu slotOf hrc Y a' z' l
  rw [← List.length_map (f := Sigma.fst), h, ← h', List.length_map]

include hσd hlod in
/-- **Every entry of the selected word of a node is, up to duals, a leaf letter at the slot of its name moved by the
bijections of the slots on the way** (Lemma 14.47): for a class `𝒜` of the maps of the names, closed under the
bijections of the slots, and a code of the entries kept by the dual, the code of every entry at every point is the
code of the letter of a leaf `Y'` at a lift `l'` at the slot of the name `A' z • ν_{Y'}(z)`, for one map `A'` of the
class, the leaf and the lift not depending on the point. -/
theorem selOf_entry {β : Type*} (cod : (Σ x : Fin R.letters, Fin (R.readerCount x)) → β)
    (hcod : ∀ e, cod (dualLetterSel hrc e) = cod e) (𝒜 : Set (Z → G))
    (h𝒜 : ∀ A ∈ 𝒜, ∀ Y c Y', (fun z => A z * D.bSlot (lv z) Y c Y') ∈ 𝒜) :
    ∀ (Y : ℕ) (A : Z → G), A ∈ 𝒜 → ∀ (l : H) (j : ℕ) (z₀ : Z)
      (hj : j < (stringSelOf D lv nu letterOf slotOf hrc Y (A z₀) z₀ l).length),
      ∃ (Y' : ℕ) (l' : H) (A' : Z → G), A' ∈ 𝒜 ∧ ∀ z (hz : j < (stringSelOf D lv nu letterOf slotOf hrc Y (A z) z l).length),
        cod ((stringSelOf D lv nu letterOf slotOf hrc Y (A z) z l)[j]) =
          cod ⟨T.lo l' (letterOf Y'), slotOf Y' (A' z • nu Y' z) l'⟩ := by
  intro Y
  induction Y using Nat.strong_induction_on with
  | _ Y ih =>
  intro A hA l j z₀ hj
  have hlen : ∀ z, (stringSelOf D lv nu letterOf slotOf hrc Y (A z) z l).length =
      (stringSelOf D lv nu letterOf slotOf hrc Y (A z₀) z₀ l).length := fun z =>
    length_selOf (D := D) hσd hlod lv nu slotOf hrc Y _ _ _ _ l
  rw [selOf_eq] at hj
  cases hY : D.progNode Y with
  | leaf =>
      refine ⟨Y, (T.σ (letterOf Y))⁻¹ * l, A, hA, fun z hz => ?_⟩
      have e : stringSelOf D lv nu letterOf slotOf hrc Y (A z) z l =
          [⟨T.lo ((T.σ (letterOf Y))⁻¹ * l) (letterOf Y),
            slotOf Y (A z • nu Y z) ((T.σ (letterOf Y))⁻¹ * l)⟩] := by
        rw [selOf_eq]; simp only [hY]
      have hz' : j < 1 := by rw [e] at hz; simpa using hz
      obtain rfl : j = 0 := by omega
      exact congrArg cod (List.getElem_of_eq e hz)
  | empty =>
      simp only [hY] at hj
      exact absurd hj (by simp)
  | cat Y₁ Y₂ =>
      simp only [hY] at hj
      by_cases hl : Y₁ < Y ∧ Y₂ < Y
      · simp only [hl, and_self, ↓reduceDIte, List.length_append] at hj
        have hA₁ := h𝒜 A hA Y 0 Y₁
        have hA₂ := h𝒜 A hA Y 1 Y₂
        set n₁ := (stringSelOf D lv nu letterOf slotOf hrc Y₁ (A z₀ * D.bSlot (lv z₀) Y 0 Y₁) z₀
          ((nodePerm (T := T) D letterOf Y₂)⁻¹ * l)).length with hn₁
        have hlen₁ : ∀ z, (stringSelOf D lv nu letterOf slotOf hrc Y₁ (A z * D.bSlot (lv z) Y 0 Y₁) z
            ((nodePerm (T := T) D letterOf Y₂)⁻¹ * l)).length = n₁ := fun z =>
          length_selOf (D := D) hσd hlod lv nu slotOf hrc Y₁ _ _ _ _ _
        by_cases hj₁ : j < n₁
        · obtain ⟨Y', l', A', hA', h⟩ := ih Y₁ hl.1 _ hA₁ ((nodePerm (T := T) D letterOf Y₂)⁻¹ * l) j z₀ hj₁
          refine ⟨Y', l', A', hA', fun z hz => ?_⟩
          have e : stringSelOf D lv nu letterOf slotOf hrc Y (A z) z l =
              stringSelOf D lv nu letterOf slotOf hrc Y₁ (A z * D.bSlot (lv z) Y 0 Y₁) z
                ((nodePerm (T := T) D letterOf Y₂)⁻¹ * l) ++
              stringSelOf D lv nu letterOf slotOf hrc Y₂ (A z * D.bSlot (lv z) Y 1 Y₂) z l := by
            rw [selOf_eq]; simp only [hY, hl, and_self, ↓reduceDIte]
          refine (congrArg cod (List.getElem_of_eq e hz)).trans ?_
          have hz₁ : j < (stringSelOf D lv nu letterOf slotOf hrc Y₁ (A z * D.bSlot (lv z) Y 0 Y₁) z
              ((nodePerm (T := T) D letterOf Y₂)⁻¹ * l)).length := by rw [hlen₁]; exact hj₁
          rw [List.getElem_append_left hz₁]
          exact h z hz₁
        · have hj₂ : j - n₁ < (stringSelOf D lv nu letterOf slotOf hrc Y₂ (A z₀ * D.bSlot (lv z₀) Y 1 Y₂) z₀ l).length := by
            omega
          obtain ⟨Y', l', A', hA', h⟩ := ih Y₂ hl.2 _ hA₂ l (j - n₁) z₀ hj₂
          refine ⟨Y', l', A', hA', fun z hz => ?_⟩
          have e : stringSelOf D lv nu letterOf slotOf hrc Y (A z) z l =
              stringSelOf D lv nu letterOf slotOf hrc Y₁ (A z * D.bSlot (lv z) Y 0 Y₁) z
                ((nodePerm (T := T) D letterOf Y₂)⁻¹ * l) ++
              stringSelOf D lv nu letterOf slotOf hrc Y₂ (A z * D.bSlot (lv z) Y 1 Y₂) z l := by
            rw [selOf_eq]; simp only [hY, hl, and_self, ↓reduceDIte]
          have hz' := hz
          rw [e, List.length_append] at hz'
          have hz₁ := hlen₁ z
          refine (congrArg cod (List.getElem_of_eq e hz)).trans ?_
          rw [List.getElem_append_right (by omega)]
          simp only [hz₁]
          exact h z (by omega)
      · by_cases hd : Y₁ < Y ∧ Y₂ = Y
        · simp only [hl, hd, and_self, lt_irrefl, and_false, ↓reduceDIte] at hj
          have hA₁ := h𝒜 A hA Y 0 Y₁
          obtain ⟨Y', l', A', hA', h⟩ := ih Y₁ hd.1 _ hA₁ l j z₀ hj
          refine ⟨Y', l', A', hA', fun z hz => ?_⟩
          have e : stringSelOf D lv nu letterOf slotOf hrc Y (A z) z l =
              stringSelOf D lv nu letterOf slotOf hrc Y₁ (A z * D.bSlot (lv z) Y 0 Y₁) z l := by
            rw [selOf_eq]; simp only [hY, hl, hd, and_self, lt_irrefl, and_false, ↓reduceDIte]
          refine (congrArg cod (List.getElem_of_eq e hz)).trans ?_
          exact h z (by rw [← e]; exact hz)
        simp only [hl, hd, ↓reduceDIte] at hj
        exact absurd hj (by simp)
  | dual Y₁ =>
      simp only [hY] at hj
      by_cases hl : Y₁ < Y
      · simp only [hl, ↓reduceDIte, dualSel, List.length_map, List.length_reverse] at hj
        have hA₁ := h𝒜 A hA Y 0 Y₁
        set n₁ := (stringSelOf D lv nu letterOf slotOf hrc Y₁ (A z₀ * D.bSlot (lv z₀) Y 0 Y₁) z₀
          (nodePerm (T := T) D letterOf Y₁ * l)).length with hn₁
        have hlen₁ : ∀ z, (stringSelOf D lv nu letterOf slotOf hrc Y₁ (A z * D.bSlot (lv z) Y 0 Y₁) z
            (nodePerm (T := T) D letterOf Y₁ * l)).length = n₁ := fun z =>
          length_selOf (D := D) hσd hlod lv nu slotOf hrc Y₁ _ _ _ _ _
        obtain ⟨Y', l', A', hA', h⟩ := ih Y₁ hl _ hA₁ (nodePerm (T := T) D letterOf Y₁ * l) (n₁ - 1 - j) z₀
          (by omega)
        refine ⟨Y', l', A', hA', fun z hz => ?_⟩
        have e : stringSelOf D lv nu letterOf slotOf hrc Y (A z) z l =
            (stringSelOf D lv nu letterOf slotOf hrc Y₁ (A z * D.bSlot (lv z) Y 0 Y₁) z
              (nodePerm (T := T) D letterOf Y₁ * l)).reverse.map (dualLetterSel hrc) := by
          rw [selOf_eq]; simp only [hY, hl, ↓reduceDIte, dualSel]
        have hz' := hz
        rw [e, List.length_map, List.length_reverse, hlen₁] at hz'
        refine (congrArg cod (List.getElem_of_eq e hz)).trans ?_
        rw [List.getElem_map, List.getElem_reverse, hcod]
        simp only [hlen₁ z]
        exact h z (by rw [hlen₁]; omega)
      · simp only [hl, ↓reduceDIte] at hj
        exact absurd hj (by simp)

end Entries


/-! ## The names of the letters at the expansion -/

section Plus

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.MovingNames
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
/-- The lifted letters of the expansion on the letters of its names. -/
local notation "𝐓𝐋" => routeLifted (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X)
/-- The twisted product of the slot permutations of the expansion by its lifts. -/
local notation "𝔊" => (𝐓𝐃).Perms ⋊[actHom (concHτ X).act (concHτ X).mul] Equiv.Perm (ClassVariant D DL DR C)
/-- The global slots of the expansion. -/
local notation "𝐆𝐒" => Σ s, Fin ((𝐓𝐃).slots s)
/-- The diagram of the record. -/
local notation "𝐃𝐠" => Record.ribbonDiagram (concreteCat X) (recordKit X Cp.tagPeriod) r

/-- **The action of the twisted product on the global slots** by the lists of its members. -/
@[reducible] def plusNameSMul : SMul 𝔊 𝐆𝐒 := ⟨fun a x => listHom (concHτ X).act (concHτ X).mul a x⟩

attribute [local instance] plusNameSMul

/-- **The code of an entry of a selected word**: the global slot of its letter at its slot. -/
def plusEntryCode (e : Σ x : Fin (𝐓𝐃).letters, Fin ((𝐓𝐃).readerCount x)) : Fin (𝐓𝐃).slotWidth :=
  (𝐓𝐃).globalSlot ⟨(𝐓𝐃).letterSort e.1, (𝐓𝐃).readerSlot e.1 e.2⟩

/-- The code of an entry is kept by the dual. -/
theorem plusEntryCode_dual (e : Σ x : Fin (𝐓𝐃).letters, Fin ((𝐓𝐃).readerCount x)) :
    plusEntryCode X (dualLetterSel (plusStr_readerCount_dual X (routeTyping X) (concExtra X)) e) = plusEntryCode X e := by
  unfold plusEntryCode dualLetterSel
  congr 1
  have hs : (𝐓𝐃).letterSort ((𝐓𝐃).dual e.1) = (𝐓𝐃).letterSort e.1 :=
    ((plusTD X (routeTyping X) (concExtra X)).letterSort_dual e.1).symm
  exact Sigma.ext hs ((Fin.heq_ext_iff (congrArg (𝐓𝐃).slots hs)).mpr rfl)

variable (r : Record) {E : OExpr (plusRD X (routeTyping X) (concExtra X)).signature [] []} {ps : List ℕ}
  (hE : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) (runText X Cp r) =
    some (⟨[], [], E⟩, ps)) (words : List GroupWordNode)

/-- The layout of the text. -/
local notation "𝐋𝐚𝐲" => plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE words
/-- The positions of the text. -/
local notation "𝐍" => ∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X (routeTyping X) (concExtra X)) (le_refl _) E
  (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE) j
/-- The starts and the fixed slots of the layout of the text. -/
local notation "𝒮" => Fin (𝐋𝐚𝐲).starts ⊕ ((𝐓𝐃).sortFrame (le_refl _) Finset.univ).Slot

variable (dflt : (s : Fin (𝐋𝐚𝐲).starts) →
    Fin (((𝐓𝐃).sortFrame (le_refl _) Finset.univ).size ((𝐋𝐚𝐲).code s)))
  (letterOf : ℕ → Fin (2 * (routeKeyData X (routeTyping X)).names.length)) (stS : ℕ → 𝒮)

variable (Cp) in
/-- **The bijection of a leaf of the program** at the values of the leaves: that of Lemma 14.47 at a labelled leaf,
the unit at the other nodes. -/
def plusLeafW (Y : ℕ) (g : ℕ → 𝔊) : 𝔊 :=
  if (𝐃𝐠).progNode Y = .leaf ∧ Record.LabelLeaf (Cat := concreteCat X) (K := recordKit X Cp.tagPeriod) (r := r) Y then
    (𝐃𝐠).wLeaf g Y
  else 1

/-- **The values of the leaves at a tuple**: at the codes of the tuple. -/
def plusLv (z : Fin 𝐍 → Fin (𝐓𝐃).slotWidth) : ℕ → 𝔊 :=
  Record.leafVals (concreteCat X) (recordKit X Cp.tagPeriod) r (concTL X) (concHτ X) (textLabelCode (𝐓𝐃))
    (List.ofFn (plusCodes (runWs X Cp r) hE z))

/-- **The name `ν_Y` of the letter of a leaf** at a tuple: the start or the slot `stS Y` moved by the bijection of
the leaf. -/
def plusNu (Y : ℕ) (z : Fin 𝐍 → Fin (𝐓𝐃).slotWidth) : 𝐆𝐒 :=
  listHom (concHτ X).act (concHτ X).mul (plusLeafW X Cp r Y (plusLv X r hE z))
    ((𝐓𝐃).sortFrameSlot (le_refl _) Finset.univ ((stS Y).elim (fun r' => ⟨(𝐋𝐚𝐲).code r', (𝐋𝐚𝐲).decodedPos z dflt r'⟩) id))

/-- **The slot of a name at a typed letter**: the slot of the name when it is of the sort of the letter, the slot `0`
otherwise. -/
def plusSlotOfName (Y : ℕ) (x : 𝐆𝐒) (l : Equiv.Perm (ClassVariant D DL DR C)) :
    Fin ((𝐓𝐃).readerCount ((𝐓𝐋).lo l (letterOf Y))) :=
  if h : x.1 = (𝐓𝐃).letterSort ((𝐓𝐋).lo l (letterOf Y)) then
    ⟨x.2.val, lt_of_lt_of_eq x.2.isLt (congrArg (𝐓𝐃).slots h)⟩
  else ⟨0, plusTD_readerCount_posT X (routeTyping X) (concExtra X) _⟩

/-- The principal slot of a reader of the expansion is the reader itself. -/
theorem plusReaderSlot_val (a : Fin (𝐓𝐃).letters) (i : Fin ((𝐓𝐃).readerCount a)) :
    ((𝐓𝐃).readerSlot a i).val = i.val := rfl

theorem plusEntryCode_slotOfName (Y : ℕ) (x : 𝐆𝐒) (l : Equiv.Perm (ClassVariant D DL DR C)) :
    plusEntryCode X ⟨(𝐓𝐋).lo l (letterOf Y), plusSlotOfName X letterOf Y x l⟩ =
      if x.1 = (𝐓𝐃).letterSort ((𝐓𝐋).lo l (letterOf Y)) then (𝐓𝐃).globalSlot x
      else (𝐓𝐃).globalSlot ⟨(𝐓𝐃).letterSort ((𝐓𝐋).lo l (letterOf Y)), (𝐓𝐃).readerSlot _
        ⟨0, plusTD_readerCount_posT X (routeTyping X) (concExtra X) _⟩⟩ := by
  unfold plusEntryCode plusSlotOfName
  by_cases h : x.1 = (𝐓𝐃).letterSort ((𝐓𝐋).lo l (letterOf Y))
  · rw [dite_eq_left_of_eq_true (eq_true h), if_pos h]
    congr 1
    refine Sigma.ext h.symm ((Fin.heq_ext_iff (congrArg (𝐓𝐃).slots h.symm)).mpr ?_)
    rw [plusReaderSlot_val]
  · rw [dite_eq_right_of_eq_false (eq_false h), if_neg h]

end Plus


/-! ## The codes of the selected words at the names commute with `φ` -/

section PlusCommute

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.MovingNames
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

attribute [local instance] Classical.propDecidable plusNameSMul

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
/-- The diagram of the record. -/
local notation "𝐃𝐠" => Record.ribbonDiagram (concreteCat X) (recordKit X Cp.tagPeriod) r

variable (r : Record) {E : OExpr (plusRD X (routeTyping X) (concExtra X)).signature [] []} {ps : List ℕ}
  (hE : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) (runText X Cp r) =
    some (⟨[], [], E⟩, ps)) (words : List GroupWordNode)

/-- The layout of the text. -/
local notation "𝐋𝐚𝐲" => plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE words
/-- The positions of the text. -/
local notation "𝐍" => ∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X (routeTyping X) (concExtra X)) (le_refl _) E
  (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE) j
/-- The starts and the fixed slots of the layout of the text. -/
local notation "𝒮" => Fin (𝐋𝐚𝐲).starts ⊕ ((𝐓𝐃).sortFrame (le_refl _) Finset.univ).Slot
/-- The set `Inv` of the text. -/
local notation "𝐈𝐧𝐯" => plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE words

variable (dflt : (s : Fin (𝐋𝐚𝐲).starts) →
    Fin (((𝐓𝐃).sortFrame (le_refl _) Finset.univ).size ((𝐋𝐚𝐲).code s)))
  (letterOf : ℕ → Fin (2 * (routeKeyData X (routeTyping X)).names.length)) (stS : ℕ → 𝒮)

/-- The code map of the selected word of a node at the names is the code of its entries. -/
theorem plusSelCode_entry (Y : ℕ) (a : 𝔊) (ς : Equiv.Perm (ClassVariant D DL DR C))
    (z : Fin 𝐍 → Fin (𝐓𝐃).slotWidth)
    (j : Fin ((𝐓𝐋).word (plusNodeWord 𝐃𝐠 letterOf dualAt Y)
      (leftLift (𝐓𝐋).σ (plusNodeWord 𝐃𝐠 letterOf dualAt Y) ς)).length)
    (hj : j.val < (stringSelOf 𝐃𝐠 (plusLv X r hE) (plusNu X r hE words dflt stS) letterOf (plusSlotOfName X letterOf)
      (plusStr_readerCount_dual X (routeTyping X) (concExtra X)) Y a z ς).length) :
    plusSelCode X (routeTyping X) (concExtra X) 𝐃𝐠 (plusLv X r hE) (plusNu X r hE words dflt stS) letterOf
        (plusSlotOfName X letterOf) Y a ς z j =
      plusEntryCode X ((stringSelOf 𝐃𝐠 (plusLv X r hE) (plusNu X r hE words dflt stS) letterOf (plusSlotOfName X letterOf)
        (plusStr_readerCount_dual X (routeTyping X) (concExtra X)) Y a z ς)[j.val]'hj) := by
  unfold plusSelCode
  rw [posCode_selPosOf _ _ _ j hj]
  simp [plusEntryCode]

/-- The products of fixed words in the leaves of the root are fixed words in the leaves of the root. -/
theorem plusPairWord_mul {F₁ F₂ : List (Fin (textLabelCount (𝐓𝐃))) → 𝔊}
    (h₁ : PairWord (concreteCat X) (recordKit X Cp.tagPeriod) r (concTL X) (concHτ X) (textLabelCode (𝐓𝐃)) F₁)
    (h₂ : PairWord (concreteCat X) (recordKit X Cp.tagPeriod) r (concTL X) (concHτ X) (textLabelCode (𝐓𝐃)) F₂) :
    PairWord (concreteCat X) (recordKit X Cp.tagPeriod) r (concTL X) (concHτ X) (textLabelCode (𝐓𝐃))
      (fun y => F₁ y * F₂ y) := by
  obtain ⟨V₁, e₁⟩ := h₁
  obtain ⟨V₂, e₂⟩ := h₂
  refine ⟨V₁ * V₂, fun y => ?_⟩
  show listHom (concHτ X).act (concHτ X).mul (F₁ y * F₂ y) = _
  rw [map_mul, map_mul]
  exact congrArg₂ (· * ·) (e₁ y) (e₂ y)

/-- The leaf bijection is a fixed word in the leaves of the root. -/
theorem plusLeafW_pairWord (hW : Lemma1454WordsAt X Cp r) (Y : ℕ) :
    PairWord (concreteCat X) (recordKit X Cp.tagPeriod) r (concTL X) (concHτ X) (textLabelCode (𝐓𝐃))
      (fun y => plusLeafW X Cp r Y (Record.leafVals (concreteCat X) (recordKit X Cp.tagPeriod) r (concTL X)
        (concHτ X) (textLabelCode (𝐓𝐃)) y)) := by
  unfold plusLeafW
  by_cases h : (𝐃𝐠).progNode Y = .leaf ∧ Record.LabelLeaf (Cat := concreteCat X) (K := recordKit X Cp.tagPeriod)
      (r := r) Y
  · simp only [h, and_self, ite_true]
    exact hW.2.2.2.1 Y h.1 h.2
  · simp only [h, ite_false]
    exact ⟨1, fun y => (map_one _).trans (map_one _).symm⟩

/-- **The codes of the selected word of a node at the names commute with `φ` on `Inv`** (Lemma 14.36, 'the sets are
preserved'; the hypothesis `hg` of `plusStringSet_preserved`): the names are the labels at the starts of the runs of
the leaves moved by the bijections of the leaves, of the slots on the way and by `a` (Lemma 14.47), all fixed words in
the leaves of the root (Lemma 14.54 (ML3)), when `a` acts on the slots as a bijection commuting with the operation
(ML4). -/
theorem plusSelCode_names_combine (hW : Lemma1454WordsAt X Cp r)
    {op : Fin (𝐓𝐃).slotWidth → Fin (𝐓𝐃).slotWidth → Fin (𝐓𝐃).slotWidth → Fin (𝐓𝐃).slotWidth}
    (hmal : IsMalTsev op) (hop : PlusFamilyOp X (routeTyping X) (concExtra X) (le_refl _) op) (Y : ℕ) (a : 𝔊)
    (ς : Equiv.Perm (ClassVariant D DL DR C))
    (haB : ∃ aS : Equiv.Perm ((𝐓𝐃).sortFrame (le_refl _) Finset.univ).Slot,
      (∀ x, listHom (concHτ X).act (concHτ X).mul a ((𝐓𝐃).sortFrameSlot (le_refl _) Finset.univ x) =
        (𝐓𝐃).sortFrameSlot (le_refl _) Finset.univ (aS x)) ∧
      (plusTwistOperation (le_refl _) hmal hop).Commutes (aS, aS, aS, aS)) :
    ∀ z₁ z₂ z₃, 𝐈𝐧𝐯 z₁ → 𝐈𝐧𝐯 z₂ → 𝐈𝐧𝐯 z₃ →
      plusSelCode X (routeTyping X) (concExtra X) 𝐃𝐠 (plusLv X r hE) (plusNu X r hE words dflt stS) letterOf
          (plusSlotOfName X letterOf) Y a ς (fun i => op (z₁ i) (z₂ i) (z₃ i)) =
        fun j => op (plusSelCode X (routeTyping X) (concExtra X) 𝐃𝐠 (plusLv X r hE) (plusNu X r hE words dflt stS)
            letterOf (plusSlotOfName X letterOf) Y a ς z₁ j)
          (plusSelCode X (routeTyping X) (concExtra X) 𝐃𝐠 (plusLv X r hE) (plusNu X r hE words dflt stS) letterOf
            (plusSlotOfName X letterOf) Y a ς z₂ j)
          (plusSelCode X (routeTyping X) (concExtra X) 𝐃𝐠 (plusLv X r hE) (plusNu X r hE words dflt stS) letterOf
            (plusSlotOfName X letterOf) Y a ς z₃ j) := by
  intro z₁ z₂ z₃ h₁ h₂ h₃
  funext j
  obtain ⟨aS, haS, hc⟩ := haB
  have h₄ : 𝐈𝐧𝐯 (fun i => op (z₁ i) (z₂ i) (z₃ i)) :=
    plusInv_preserved (le_refl _) _ _ hE hmal hop words _ _ _ h₁ h₂ h₃
  -- the length of the selected word
  have hlen : ∀ (b : 𝔊) (z : Fin 𝐍 → Fin (𝐓𝐃).slotWidth), j.val < (stringSelOf 𝐃𝐠 (plusLv X r hE)
      (plusNu X r hE words dflt stS) letterOf (plusSlotOfName X letterOf)
      (plusStr_readerCount_dual X (routeTyping X) (concExtra X)) Y b z ς).length := fun b z => by
    have e := selOf_letters (D := 𝐃𝐠) (letterOf := letterOf) (dualL := dualAt)
      (plus_sigma_dual X (routeTyping X) (concExtra X))
      (plus_lo_dual X (routeTyping X) (concExtra X)) (plusLv X r hE) (plusNu X r hE words dflt stS)
      (plusSlotOfName X letterOf) (plusStr_readerCount_dual X (routeTyping X) (concExtra X)) Y b z ς
    rw [← List.length_map (f := Sigma.fst), e]
    exact j.isLt
  -- the class of the maps of the names
  let 𝒜 : Set ((Fin 𝐍 → Fin (𝐓𝐃).slotWidth) → 𝔊) := {A | ∃ Bf : List (Fin (textLabelCount (𝐓𝐃))) → 𝔊,
    PairWord (concreteCat X) (recordKit X Cp.tagPeriod) r (concTL X) (concHτ X) (textLabelCode (𝐓𝐃)) Bf ∧
      ∀ z, A z = a * Bf (List.ofFn (plusCodes (runWs X Cp r) hE z))}
  have h𝒜 : ∀ A ∈ 𝒜, ∀ Y₀ c Y', (fun z => A z * (𝐃𝐠).bSlot (plusLv X r hE z) Y₀ c Y') ∈ 𝒜 := by
    rintro A ⟨Bf, hBf, hA⟩ Y₀ c Y'
    refine ⟨fun y => Bf y * ((𝐃𝐠).bSlot (Record.leafVals (concreteCat X) (recordKit X Cp.tagPeriod) r (concTL X)
      (concHτ X) (textLabelCode (𝐓𝐃)) y) Y₀ c Y' : 𝔊),
      plusPairWord_mul X r hBf (hW.2.2.1 Y₀ c Y'),
      fun z => ?_⟩
    simp only [hA z, mul_assoc]
    rfl
  have h𝒜₀ : (fun _ => a) ∈ 𝒜 := ⟨1, ⟨1, fun y => (map_one _).trans (map_one _).symm⟩, fun z => by simp⟩
  obtain ⟨Y', l', A', ⟨Bf, hBf, hA'⟩, hent⟩ := selOf_entry (plus_sigma_dual X (routeTyping X) (concExtra X))
    (plus_lo_dual X (routeTyping X) (concExtra X)) (plusLv X r hE) (plusNu X r hE words dflt stS)
    (plusSlotOfName X letterOf) (plusStr_readerCount_dual X (routeTyping X) (concExtra X)) (plusEntryCode X)
    (plusEntryCode_dual X) 𝒜 h𝒜 Y (fun _ => a) h𝒜₀ ς j.val z₁ (hlen a z₁)
  -- the value of the text tuple of the name and its word on `Inv`
  let F : List (Fin (textLabelCount (𝐓𝐃))) → 𝔊 := fun y => Bf y * (plusLeafW X Cp r Y'
    (Record.leafVals (concreteCat X) (recordKit X Cp.tagPeriod) r (concTL X) (concHτ X) (textLabelCode (𝐓𝐃)) y) : 𝔊)
  have hF : PairWord (concreteCat X) (recordKit X Cp.tagPeriod) r (concTL X) (concHτ X) (textLabelCode (𝐓𝐃)) F :=
    plusPairWord_mul X r hBf (plusLeafW_pairWord X r hW Y')
  obtain ⟨E', ps', hE', hWW⟩ := hW.2.2.2.2
  have e := hE.symm.trans hE'
  simp only [Option.some.injEq, Prod.mk.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at e
  obtain ⟨rfl, rfl⟩ := e
  obtain ⟨W, hWF⟩ := hWW words F hF
  -- the name at a point of `Inv`
  let xs : (Fin 𝐍 → Fin (𝐓𝐃).slotWidth) → ((𝐓𝐃).sortFrame (le_refl _) Finset.univ).Slot := fun z =>
    (stS Y').elim (fun r' => ⟨(𝐋𝐚𝐲).code r', (𝐋𝐚𝐲).decodedPos z dflt r'⟩) id
  let t : (Fin 𝐍 → Fin (𝐓𝐃).slotWidth) → ((𝐓𝐃).sortFrame (le_refl _) Finset.univ).Slot := fun z =>
    aS (FreeGroup.lift ((𝐋𝐚𝐲).leafOf ((𝐋𝐚𝐲).decodedLists z)) W (xs z))
  have hname : ∀ z, 𝐈𝐧𝐯 z → A' z • plusNu X r hE words dflt stS Y' z =
      (𝐓𝐃).sortFrameSlot (le_refl _) Finset.univ (t z) := by
    intro z hz
    show listHom (concHτ X).act (concHτ X).mul (A' z) (listHom (concHτ X).act (concHτ X).mul
      (plusLeafW X Cp r Y' (plusLv X r hE z)) ((𝐓𝐃).sortFrameSlot (le_refl _) Finset.univ (xs z))) = _
    rw [hA' z, map_mul, Equiv.Perm.mul_apply]
    have hw := hWF.1 z (plusCodes (runWs X Cp r) hE z) hz (plusCodes_names hz) (xs z)
    have e2 : listHom (concHτ X).act (concHτ X).mul (Bf (List.ofFn (plusCodes (runWs X Cp r) hE z)))
        (listHom (concHτ X).act (concHτ X).mul (plusLeafW X Cp r Y' (plusLv X r hE z))
          ((𝐓𝐃).sortFrameSlot (le_refl _) Finset.univ (xs z))) =
        listHom (concHτ X).act (concHτ X).mul (F (List.ofFn (plusCodes (runWs X Cp r) hE z)))
          ((𝐓𝐃).sortFrameSlot (le_refl _) Finset.univ (xs z)) := by
      show _ = listHom (concHτ X).act (concHτ X).mul (Bf (List.ofFn (plusCodes (runWs X Cp r) hE z)) *
        plusLeafW X Cp r Y' (plusLv X r hE z)) _
      rw [map_mul, Equiv.Perm.mul_apply]
    rw [e2, ← hw, haS]
  -- the sort of the name is the same at every point of `Inv`
  obtain ⟨κa, hκa, -, -, -, -⟩ := id hc
  have hsort : ∀ z, 𝐈𝐧𝐯 z → (t z).1 = κa (FreeGroup.lift (𝐋𝐚𝐲).codeLeaf W
      ((stS Y').elim (fun r' => (𝐋𝐚𝐲).code r') (fun x => x.1))) := by
    intro z hz
    obtain ⟨lists, pos, hR, -⟩ := hz.1
    have hR' := TwistLayout.reads_decoded dflt ⟨lists, pos, hR⟩
    show (aS _).1 = _
    rw [hκa, TwistLayout.code_lift_leafOf hR'.allowed]
    rcases hs : stS Y' with r' | x <;> simp [xs, hs]
  -- the code of the letter at a point of `Inv`
  have hval : ∀ z, 𝐈𝐧𝐯 z → plusSelCode X (routeTyping X) (concExtra X) 𝐃𝐠 (plusLv X r hE)
      (plusNu X r hE words dflt stS) letterOf (plusSlotOfName X letterOf) Y a ς z j =
      plusEntryCode X ⟨(𝐓𝐋).lo l' (letterOf Y'),
        plusSlotOfName X letterOf Y' ((𝐓𝐃).sortFrameSlot (le_refl _) Finset.univ (t z)) l'⟩ := by
    intro z hz
    rw [plusSelCode_entry X r hE words dflt letterOf stS Y a ς z j (hlen a z), hent z (hlen a z), hname z hz]
  rw [hval _ h₄, hval _ h₁, hval _ h₂, hval _ h₃]
  simp only [plusEntryCode_slotOfName]
  by_cases hfit : (𝐓𝐃).sortFrameSort Finset.univ (κa (FreeGroup.lift (𝐋𝐚𝐲).codeLeaf W
      ((stS Y').elim (fun r' => (𝐋𝐚𝐲).code r') (fun x => x.1)))) = (𝐓𝐃).letterSort ((𝐓𝐋).lo l' (letterOf Y'))
  · have hfz : ∀ z, 𝐈𝐧𝐯 z → ((𝐓𝐃).sortFrameSlot (le_refl _) Finset.univ (t z)).1 =
        (𝐓𝐃).letterSort ((𝐓𝐋).lo l' (letterOf Y')) := fun z hz => by
      show (𝐓𝐃).sortFrameSort Finset.univ (t z).1 = _
      rw [hsort z hz, hfit]
    rw [if_pos (hfz _ h₄), if_pos (hfz _ h₁), if_pos (hfz _ h₂), if_pos (hfz _ h₃)]
    have hlab : ∀ z, (𝐓𝐃).globalSlot ((𝐓𝐃).sortFrameSlot (le_refl _) Finset.univ (t z)) =
        ((𝐓𝐃).sortFrame (le_refl _) Finset.univ).label (t z) := fun z => by
      rw [RecordDatum.sortFrame_label]
      simp
    have hr : ∀ z, 𝐈𝐧𝐯 z → ∃ lists pos, (𝐋𝐚𝐲).Reads z lists pos := fun z hz => by
      obtain ⟨lists, pos, h, -⟩ := hz.1
      exact ⟨lists, pos, h⟩
    rw [hlab, hlab, hlab, hlab]
    exact freeLabel_perm_combine (plusTwistOperation (le_refl _) hmal hop)
      ((𝐓𝐃).sortFrame_label_injective (le_refl _) Finset.univ) (plusLayout_closed (le_refl _) _ _ hE hmal hop words)
      W (stS Y') dflt aS hc (hr _ h₁) (hr _ h₂) (hr _ h₃)
  · have hfz : ∀ z, 𝐈𝐧𝐯 z → ¬ ((𝐓𝐃).sortFrameSlot (le_refl _) Finset.univ (t z)).1 =
        (𝐓𝐃).letterSort ((𝐓𝐋).lo l' (letterOf Y')) := fun z hz => by
      show ¬ (𝐓𝐃).sortFrameSort Finset.univ (t z).1 = _
      rw [hsort z hz]
      exact hfit
    rw [if_neg (hfz _ h₄), if_neg (hfz _ h₁), if_neg (hfz _ h₂), if_neg (hfz _ h₃)]
    exact (hmal.1 _ _).symm

end PlusCommute

end SymPlGH.Paper.Section14Record
