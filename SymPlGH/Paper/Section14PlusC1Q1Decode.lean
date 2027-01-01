module

public import SymPlGH.Paper.Section14PlusC1KeyT
public import SymPlGH.Paper.Section14PlusDiscC1LeafName
public import SymPlGH.Paper.Section14PlusFoldQueryProgramsCodes

/-!
# The name at a hidden turn read off the local label (proof of Lemma 14.36)

The label of a key with names codes its atoms and its names (`plusPairLab`); the atoms are read back (`c1AtomDigits`,
`c1AtomDigits_plusPairLab`). At a hidden turn carried by the letter of a labelled leaf, the atoms of the key are the
images of all fixed slots under the bijections `a_x` and `w_Y` (`aoKey`, `c1LeafKey`), so the two permutations of the
global slots are read off the atoms, and the name of the run, the start label moved by `a_x ∘ w_Y`, is a function of the
atoms and of the code at the start (`c1Q1NameOf`, `c1Q1NameOf_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.MovingNames
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Decorations

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option quotPrecheck false
set_option hygiene false
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐒𝐥" => ((𝐓𝐃).sortFrame (le_refl _) Finset.univ).Slot
local notation "𝐝" => (plusTDatum X (routeTyping X) (concExtra X)).slotWidth
local notation "𝐆𝐒" => Σ s, Fin ((𝐓𝐃).slots s)
local notation "𝐬𝐟" => (𝐓𝐃).sortFrameSlot (le_refl _) Finset.univ

/-! ## The atoms of a label -/

/-- **The atoms read off a label** of a key with names of `n` atoms: the tuple coded by the first component. -/
def c1AtomDigits (r₁ r₂ n : ℕ) {r' : ℕ} (l : Fin r') : Fin n → Fin 𝐝 :=
  if h : l.val < r₁ * r₂ then
    finTupleDecode (r := r₁) (fun _ => ⟨0, plusTD_slotWidth_pos X (routeTyping X) (concExtra X)⟩)
      (finProdFinEquiv.symm ⟨l.val, h⟩).1
  else fun _ => ⟨0, plusTD_slotWidth_pos X (routeTyping X) (concExtra X)⟩

variable {period' : ℕ} {Cp : FramedCyclicPresentation D period'} (r : Record) (t : PlusClosedText X Cp r)
  (words : List GroupWordNode)

/-- **The atoms of the label of a key with names at a tuple are its atoms at the tuple.** -/
theorem c1AtomDigits_plusPairLab {r₁ r₂ r' K M : ℕ} (hK : 𝐝 ^ K ≤ r₁) (hM : textLabelCount (𝐓𝐃) ^ M ≤ r₂)
    (h12 : r₁ * r₂ ≤ r') (k : PlusPairKey X) (hk : k.1.length ≤ K) (hj : k.2.length ≤ M)
    (hidt : PlusTextTuple X r t → ℕ → Fin (textLabelCount (𝐓𝐃))) (z : PlusTextTuple X r t) :
    c1AtomDigits X r₁ r₂ k.1.length (plusPairLab X r t.hE words hK hM h12 hidt k z) =
      fun i => plusAtom X r t.hE words (k.1.get i) z := by
  unfold c1AtomDigits plusPairLab
  rw [dite_eq_left_of_eq_true (eq_true hj)]
  have hlt : (Fin.castLE h12 (finProdFinEquiv (plusKeyLab X r t.hE words hK k.1 z,
      plusHidLab hidt k.2 (le_trans (Nat.pow_le_pow_right (textLabelCount_pos_plus X) hj) hM) z))).val < r₁ * r₂ :=
    (finProdFinEquiv (plusKeyLab X r t.hE words hK k.1 z,
      plusHidLab hidt k.2 (le_trans (Nat.pow_le_pow_right (textLabelCount_pos_plus X) hj) hM) z)).isLt
  rw [dite_eq_left_of_eq_true (eq_true hlt)]
  have e : (⟨_, hlt⟩ : Fin (r₁ * r₂)) = finProdFinEquiv (plusKeyLab X r t.hE words hK k.1 z,
      plusHidLab hidt k.2 (le_trans (Nat.pow_le_pow_right (textLabelCount_pos_plus X) hj) hM) z) := Fin.ext rfl
  rw [e, Equiv.symm_apply_apply]
  simp only
  unfold plusKeyLab
  rw [dite_eq_left_of_eq_true (eq_true hk)]
  exact finTupleDecode_code _ _ _

/-! ## The name from two permutations read at all fixed slots -/

/-- The place in the list of the fixed slots of a fixed slot of a global slot. -/
def c1SlotIdx (y : 𝐆𝐒) : ℕ := (discSlotsL (Sl := 𝐒𝐥)).idxOf (Classical.choose (plusSF_surjective X y))

/-- The global slot of a code of a global slot. -/
def c1GInv (g : Fin 𝐝) : 𝐆𝐒 := (𝐓𝐃).slotAt g

/-- **The name from the images of all fixed slots under two permutations** `A` and `W` (the lists `aD`, `wD`, in the
order of the fixed slots): the second coordinate of the image of the start under `A ∘ W`. -/
def c1Q1NameOf (aD wD : List (Fin 𝐝)) (y₀ : 𝐆𝐒) : ℕ :=
  (c1GInv X (aD.getD (c1SlotIdx X (c1GInv X (wD.getD (c1SlotIdx X y₀) ⟨0, plusTD_slotWidth_pos X _ _⟩)))
    ⟨0, plusTD_slotWidth_pos X _ _⟩)).2

theorem c1GInv_globalSlot (y : 𝐆𝐒) : c1GInv X ((𝐓𝐃).globalSlot y) = y := by
  unfold c1GInv RecordDatum.slotAt RecordDatum.globalSlot
  exact Equiv.symm_apply_apply _ _

/-- **The name from the images of all fixed slots is the image of the start under `A ∘ W`.** -/
theorem c1Q1NameOf_eq (A W : Equiv.Perm 𝐆𝐒) (y₀ : 𝐆𝐒) :
    c1Q1NameOf X ((discSlotsL (Sl := 𝐒𝐥)).map fun x => (𝐓𝐃).globalSlot (A (𝐬𝐟 x)))
      ((discSlotsL (Sl := 𝐒𝐥)).map fun x => (𝐓𝐃).globalSlot (W (𝐬𝐟 x))) y₀ = ((A (W y₀)).2 : ℕ) := by
  have key : ∀ (F : Equiv.Perm 𝐆𝐒) (y : 𝐆𝐒),
      ((discSlotsL (Sl := 𝐒𝐥)).map fun x => (𝐓𝐃).globalSlot (F (𝐬𝐟 x))).getD (c1SlotIdx X y)
        ⟨0, plusTD_slotWidth_pos X _ _⟩ = (𝐓𝐃).globalSlot (F y) := by
    intro F y
    have hmem : Classical.choose (plusSF_surjective X y) ∈ (discSlotsL (Sl := 𝐒𝐥)) :=
      Finset.mem_toList.mpr (Finset.mem_univ _)
    have hlt := List.idxOf_lt_length_iff.mpr hmem
    unfold c1SlotIdx
    rw [List.getD_eq_getElem _ _ (by simpa using hlt), List.getElem_map, List.getElem_idxOf,
      Classical.choose_spec (plusSF_surjective X y)]
  unfold c1Q1NameOf
  rw [key W y₀, c1GInv_globalSlot, key A, c1GInv_globalSlot]

end SymPlGH.Paper.Section14Record
