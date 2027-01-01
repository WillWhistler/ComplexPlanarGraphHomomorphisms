module

public import SymPlGH.Paper.Section14PlusDiscNameKey
public import SymPlGH.Paper.Section14PlusDiscC1KeyLayout
public import SymPlGH.Paper.Section14PlusC1SeamFoldVals

/-!
# The names read off the label of a key with names of the fold (proof of Lemma 14.36)

Beyond the catalogue, the label of the fold at the place `i` of the keys with names is the code of the pair of the
label of its label key and of the code of its names (`plusLabMapH`). At an input with a closed text, the names read off
that label (`c1PairNames`) are the names at the coordinates of the key, at the tuple of the closed text
(`c1PairNames_plusLabMapH`), when the key has at most `M` coordinates.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.MovingNames SymPlGH.Paper.Decorations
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

local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐭𝐥" => textLabelCount (plusTDatum X (routeTyping X) (concExtra X))
local notation "𝐝" => (plusTDatum X (routeTyping X) (concExtra X)).slotWidth

variable {r₁ r₂ r' K M : ℕ} (hK : 𝐝 ^ K ≤ r₁) (hM : 𝐭𝐥 ^ M ≤ r₂) (h12 : r₁ * r₂ ≤ r')
  (hid : (r₀ : Record) → (t : PlusClosedText X Cp r₀) → PlusTextTuple X r₀ t → ℕ → Fin 𝐭𝐥)
  (words : List GroupWordNode)

/-- The code of the names of a key with names at a closed text, at a tuple carried to it. -/
theorem plusTextHidLab_some (nk : List (PlusPairKey X)) (i : ℕ) :
    ∀ (o : Option (Σ r : Record, PlusClosedText X Cp r)) {r : Record} {tT : PlusClosedText X Cp r}
      (hT : o = some ⟨r, tT⟩) (z : Fin (plusTextArity X o) → Fin 𝐝)
      (hj : (nk.getD i ([], [])).2.length ≤ M),
      plusTextHidLab X hM hid nk o i z =
        plusHidLab (hid r tT) (nk.getD i ([], [])).2
          (le_trans (Nat.pow_le_pow_right (textLabelCount_pos_plus X) hj) hM)
          (cast (congrArg (fun o => Fin (plusTextArity X o) → Fin 𝐝) hT) z)
  | _, r, tT, rfl, z, hj => by
      simp only [plusTextHidLab, hj, ↓reduceDIte, cast_eq]

/-- The map of a catalogue of label keys at a closed text, at a tuple carried to it. -/
theorem plusTextLab_some (cat : List (PlusLabKey X)) (i : ℕ) :
    ∀ (o : Option (Σ r : Record, PlusClosedText X Cp r)) {r : Record} {tT : PlusClosedText X Cp r}
      (hT : o = some ⟨r, tT⟩) (z : Fin (plusTextArity X o) → Fin 𝐝),
      plusTextLab X hK words cat o i z =
        plusKeyLab X r tT.hE words hK (cat.getD i []) (cast (congrArg (fun o => Fin (plusTextArity X o) → Fin 𝐝) hT) z)
  | _, _, _, rfl, _ => rfl

theorem c1_getD_map_fst {α β : Type} (l : List (α × β)) (a : α) (b : β) (i : ℕ) :
    (l.map Prod.fst).getD i a = (l.getD i (a, b)).1 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? <;> rfl

/-- **The label of the fold at the place `|cat x| + i` of the keys with names is the label of the key with names at
the place `i`** at the tuple of the closed text (`plusPairLab`), for a key with at most `M` coordinates. -/
theorem plusLabMapH_eq_plusPairLab (S : Section14Concrete X Cp) {K' : ℕ} (hK' : 𝐝 ^ K' ≤ r')
    (cat : Input D → List (PlusLabKey X)) (nk : Input D → List (PlusPairKey X)) {x : Input D} {r : Record}
    {tT : PlusClosedText X Cp r} (hT : plusFoldText X S x = some ⟨r, tT⟩) (i : ℕ)
    (hj : ((nk x).getD i ([], [])).2.length ≤ M) (z : Fin (plusFoldArity X S x) → Fin 𝐝) :
    plusLabMapH X hK hM h12 hid words S hK' cat nk x ((cat x).length + i) z =
      plusPairLab X r tT.hE words hK hM h12 (hid r tT) ((nk x).getD i ([], [])) (plusFoldTupleT X S hT z) := by
  unfold plusLabMapH plusPairLab plusLabMap
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), Nat.add_sub_cancel_left,
    plusTextHidLab_some X hM hid (nk x) i (plusFoldText X S x) hT z hj,
    plusTextLab_some X hK words _ i (plusFoldText X S x) hT z, dite_eq_left_of_eq_true (eq_true hj),
    c1_getD_map_fst (nk x) [] [] i]
  rfl

/-- **The names read off the label of a key with names of the fold** at the place `|cat x| + i` are the names at the
coordinates of the key at the tuple of the closed text, for a key with at most `M` coordinates. -/
theorem c1PairNames_plusLabMapH (S : Section14Concrete X Cp) {K' : ℕ} (hK' : 𝐝 ^ K' ≤ r')
    (cat : Input D → List (PlusLabKey X)) (nk : Input D → List (PlusPairKey X)) {x : Input D} {r : Record}
    {tT : PlusClosedText X Cp r} (hT : plusFoldText X S x = some ⟨r, tT⟩) (i : ℕ)
    (hj : ((nk x).getD i ([], [])).2.length ≤ M) (z : Fin (plusFoldArity X S x) → Fin 𝐝) :
    c1PairNames X r₁ r₂ ((nk x).getD i ([], [])).2.length
        (plusLabMapH X hK hM h12 hid words S hK' cat nk x ((cat x).length + i) z) =
      fun n => hid r tT (plusFoldTupleT X S hT z) (((nk x).getD i ([], [])).2.get n) := by
  have hr : 𝐭𝐥 ^ ((nk x).getD i ([], [])).2.length ≤ r₂ :=
    le_trans (Nat.pow_le_pow_right (textLabelCount_pos_plus X) hj) hM
  unfold plusLabMapH
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), Nat.add_sub_cancel_left,
    plusTextHidLab_some X hM hid (nk x) i (plusFoldText X S x) hT z hj]
  unfold c1PairNames
  have hlt : (Fin.castLE h12 (finProdFinEquiv (plusLabMap X hK S words (fun x => (nk x).map Prod.fst) x i z,
      plusHidLab (hid r tT) ((nk x).getD i ([], [])).2 hr
        (cast (congrArg (fun o => Fin (plusTextArity X o) → Fin 𝐝) hT) z)))).val < r₁ * r₂ :=
    (finProdFinEquiv _).isLt
  rw [dite_eq_left_of_eq_true (eq_true hlt)]
  have e : (⟨_, hlt⟩ : Fin (r₁ * r₂)) = finProdFinEquiv (plusLabMap X hK S words (fun x => (nk x).map Prod.fst) x i z,
      plusHidLab (hid r tT) ((nk x).getD i ([], [])).2 hr
        (cast (congrArg (fun o => Fin (plusTextArity X o) → Fin 𝐝) hT) z)) := Fin.ext rfl
  rw [e, Equiv.symm_apply_apply]
  exact finTupleDecode_code hr _ _

end SymPlGH.Paper.Section14Record
