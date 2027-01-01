module

public import SymPlGH.Paper.Section14PlusNameAtoms
public import SymPlGH.Paper.Section14PlusFoldLabelMaps
public import SymPlGH.Paper.Section14PlusWrapQuery

/-!
# The label keys with names of runs (proof of Lemma 14.36, the list of the fold)

The local data of a disc of Rule 1 is read, besides images of starts and fixed slots under words of the lists of the
leaves (the atoms of a label key), at the names of the runs at readers of its local tensor (`hid z j`, at most as many
values as the codes of the labels). A key with names is a label key and a list of coordinates
(`PlusLabKey X × List ℕ`); its map is the code of the pair of the map of the label key and of the code of the names
(`plusPairLab`). It is a label congruence of `φ` on `Inv` when the names at its coordinates are
(`plusPairLab_congruent`), and two tuples of `Inv` with the same label have the same atoms and the same names
(`plusPairLab_eq_iff`).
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
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
local notation "𝐭𝐥" => textLabelCount (plusTDatum X (routeTyping X) (concExtra X))
local notation "𝐝" => (plusTDatum X (routeTyping X) (concExtra X)).slotWidth

/-- **A label key with names**: a label key and a list of coordinates of the root at which the names of the runs are
read. -/
abbrev PlusPairKey := PlusLabKey X × List ℕ

theorem textLabelCount_pos_plus : 0 < 𝐭𝐥 :=
  Fin.pos ((textLabelCode 𝐓𝐃) 1)

/-! ## The map of a key with names at a closed text -/

section Text

variable (r : Record) {E : OExpr (plusRD X (routeTyping X) (concExtra X)).signature [] []} {ps : List ℕ}
  (hE : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) (runText X Cp r) =
    some (⟨[], [], E⟩, ps)) (words : List GroupWordNode)

/-- The tuples of positions of the text. -/
local notation "𝒵" => Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X (routeTyping X) (concExtra X)) (le_refl _) E
  (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE) j) → Fin 𝐝

variable {r₁ r₂ r' K M : ℕ} (hK : 𝐝 ^ K ≤ r₁) (hM : 𝐭𝐥 ^ M ≤ r₂) (h12 : r₁ * r₂ ≤ r')

include hK hM h12 in
theorem plusPairLab_pos : 0 < r' :=
  lt_of_lt_of_le (Nat.mul_pos (plusKeyLab_pos X hK) (lt_of_lt_of_le (Nat.pow_pos (textLabelCount_pos_plus X)) hM))
    h12

/-- **The map of a key with names** at a tuple: the code of the pair of the map of its label key and of the code of the
names at its coordinates, for at most `M` coordinates; `0` at the longer lists. -/
def plusPairLab (hid : 𝒵 → ℕ → Fin 𝐭𝐥) (k : PlusPairKey X) (z : 𝒵) : Fin r' :=
  if hj : k.2.length ≤ M then
    Fin.castLE h12 (finProdFinEquiv (plusKeyLab X r hE words hK k.1 z,
      plusHidLab hid k.2 (le_trans (Nat.pow_le_pow_right (textLabelCount_pos_plus X) hj) hM) z))
  else ⟨0, plusPairLab_pos X hK hM h12⟩

/-- **Two tuples with the same label of a key with names have the same atoms and the same names**, for a label key
of at most `K` pairs and at most `M` coordinates. -/
theorem plusPairLab_eq_iff (hid : 𝒵 → ℕ → Fin 𝐭𝐥) (k : PlusPairKey X) (hk : k.1.length ≤ K) (hj : k.2.length ≤ M)
    (z z' : 𝒵) :
    plusPairLab X r hE words hK hM h12 hid k z = plusPairLab X r hE words hK hM h12 hid k z' ↔
      (∀ b ∈ k.1, plusAtom X r hE words b z = plusAtom X r hE words b z') ∧ ∀ j ∈ k.2, hid z j = hid z' j := by
  unfold plusPairLab
  rw [dite_eq_left_of_eq_true (eq_true hj), dite_eq_left_of_eq_true (eq_true hj),
    (Fin.castLE_injective h12).eq_iff, finProdFinEquiv.injective.eq_iff, Prod.mk.injEq,
    plusKeyLab_eq_iff_atoms X r hE words hK k.1 hk, plusHidLab_eq_iff]

/-- **The map of a key with names is a label congruence of `φ` on `Inv`** when the names at its coordinates are
(Lemma 14.36, by (ML3); `plusHidLab_congruent`). -/
theorem plusPairLab_congruent (hW : Lemma1454WordsAt X Cp r)
    {op : Fin 𝐝 → Fin 𝐝 → Fin 𝐝 → Fin 𝐝}
    (hmal : IsMalTsev op) (hop : PlusFamilyOp X (routeTyping X) (concExtra X) (le_refl _) op)
    (hid : 𝒵 → ℕ → Fin 𝐭𝐥) (k : PlusPairKey X)
    (hh : ∀ j ∈ k.2, LabelCongruence op (plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE
      words) (fun z => hid z j)) :
    LabelCongruence op (plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE words)
      (plusPairLab X r hE words hK hM h12 hid k) := by
  unfold plusPairLab
  split_ifs with hj
  · have h1 := plusKeyLab_congruent X r hE words hK hW hmal hop k.1
    have h2 : LabelCongruence op (plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) hE words)
        (plusHidLab hid k.2 (le_trans (Nat.pow_le_pow_right (textLabelCount_pos_plus X) hj) hM)) :=
      labelCongruence_finTupleCode _ (fun i z => hid z (k.2.get i)) fun i => hh _ (List.get_mem k.2 i)
    have h3 := labelCongruence_pair h1 h2
    intro a b c a' b' c' ha hb hc ha' hb' hc' e₁ e₂ e₃
    have inj : Function.Injective (fun p : Fin r₁ × Fin r₂ => Fin.castLE h12 (finProdFinEquiv p)) :=
      fun p p' e => finProdFinEquiv.injective (Fin.castLE_injective h12 e)
    exact congrArg (fun p : Fin r₁ × Fin r₂ => Fin.castLE h12 (finProdFinEquiv p))
      (h3 a b c a' b' c' ha hb hc ha' hb' hc' (inj e₁) (inj e₂) (inj e₃))
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    rfl

end Text

/-! ## The maps of the fold with the keys with names -/

section Inputs

variable {r₁ r₂ r' K M : ℕ} (hK : 𝐝 ^ K ≤ r₁) (hM : 𝐭𝐥 ^ M ≤ r₂) (h12 : r₁ * r₂ ≤ r')
  (hid : (r₀ : Record) → (t : PlusClosedText X Cp r₀) → PlusTextTuple X r₀ t → ℕ → Fin 𝐭𝐥)
  (words : List GroupWordNode)

include hM in
theorem plusHidLab_pos : 0 < r₂ := lt_of_lt_of_le (Nat.pow_pos (textLabelCount_pos_plus X)) hM

/-- **The code of the names at the coordinates of the key with names at the place `i`** of a list of such keys, at a
closed text, for at most `M` coordinates; `0` at the longer lists and without a closed text. -/
def plusTextHidLab (nk : List (PlusPairKey X)) :
    (o : Option (Σ r : Record, PlusClosedText X Cp r)) → ℕ → (Fin (plusTextArity X o) → Fin 𝐝) → Fin r₂
  | some ⟨r₀, t⟩, i =>
      if hj : (nk.getD i ([], [])).2.length ≤ M then
        plusHidLab (hid r₀ t) (nk.getD i ([], [])).2
          (le_trans (Nat.pow_le_pow_right (textLabelCount_pos_plus X) hj) hM)
      else fun _ => ⟨0, plusHidLab_pos X hM⟩
  | none, _ => fun _ => ⟨0, plusHidLab_pos X hM⟩

/-- The codes of the names are label congruences at every closed text whose names are. -/
theorem plusTextHidLab_congruent {op : Fin 𝐝 → Fin 𝐝 → Fin 𝐝 → Fin 𝐝} (nk : List (PlusPairKey X)) (i : ℕ) :
    ∀ o : Option (Σ r : Record, PlusClosedText X Cp r), (∀ r t, o = some ⟨r, t⟩ →
      ∀ j ∈ (nk.getD i ([], [])).2, LabelCongruence op
        (plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) t.hE words)
        (fun z => hid r t z j)) →
      LabelCongruence op (plusTextDom X words o) (plusTextHidLab X hM hid nk o i)
  | none, _ => fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  | some ⟨r, t⟩, h => by
      show LabelCongruence op _ (dite _ _ _)
      split_ifs with hj
      · exact labelCongruence_finTupleCode _ (fun k z => hid r t z ((nk.getD i ([], [])).2.get k))
          fun k => h r t rfl _ (List.get_mem _ k)
      · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        rfl

variable (S : Section14Concrete X Cp) {K' : ℕ} (hK' : 𝐝 ^ K' ≤ r')

/-- **The maps of the fold with the keys with names**: at a label `ℓ` within the catalogue `cat x` the map of the
catalogue (`plusLabMap`); beyond it, at the place `i = ℓ - |cat x|` of `nk x`, the code of the pair of the map of its
label key (`plusLabMap` of the label keys of `nk`) and of the code of its names (`plusTextHidLab`). -/
def plusLabMapH (cat : Input D → List (PlusLabKey X)) (nk : Input D → List (PlusPairKey X)) (x : Input D) (ℓ : ℕ)
    (z : Fin (plusFoldArity X S x) → Fin 𝐝) : Fin r' :=
  if ℓ < (cat x).length then plusLabMap X hK' S words cat x ℓ z
  else Fin.castLE h12 (finProdFinEquiv (plusLabMap X hK S words (fun x => (nk x).map Prod.fst) x (ℓ - (cat x).length) z,
    plusTextHidLab X hM hid (nk x) (plusFoldText X S x) (ℓ - (cat x).length) z))

theorem plusLabMapH_lt (cat : Input D → List (PlusLabKey X)) (nk : Input D → List (PlusPairKey X)) (x : Input D)
    {ℓ : ℕ} (h : ℓ < (cat x).length) :
    plusLabMapH X hK hM h12 hid words S hK' cat nk x ℓ = plusLabMap X hK' S words cat x ℓ := by
  funext z
  unfold plusLabMapH
  simp only [h, ↓reduceIte]

/-- **Two tuples with the same label of a key with names have the same label of its label key and the same code of its
names** (beyond the catalogue). -/
theorem plusLabMapH_eq_iff (cat : Input D → List (PlusLabKey X)) (nk : Input D → List (PlusPairKey X)) (x : Input D)
    {ℓ : ℕ} (h : ¬ ℓ < (cat x).length) (z z' : Fin (plusFoldArity X S x) → Fin 𝐝) :
    plusLabMapH X hK hM h12 hid words S hK' cat nk x ℓ z = plusLabMapH X hK hM h12 hid words S hK' cat nk x ℓ z' ↔
      plusLabMap X hK S words (fun x => (nk x).map Prod.fst) x (ℓ - (cat x).length) z =
          plusLabMap X hK S words (fun x => (nk x).map Prod.fst) x (ℓ - (cat x).length) z' ∧
        plusTextHidLab X hM hid (nk x) (plusFoldText X S x) (ℓ - (cat x).length) z =
          plusTextHidLab X hM hid (nk x) (plusFoldText X S x) (ℓ - (cat x).length) z' := by
  unfold plusLabMapH
  simp only [h, ↓reduceIte]
  rw [(Fin.castLE_injective h12).eq_iff, finProdFinEquiv.injective.eq_iff, Prod.mk.injEq]

/-- **Every map of the fold with the keys with names is a label congruence of `φ` on the domain** (Lemma 14.36, by
(ML3)), when the names at the coordinates of the keys with names are. -/
theorem plusLabMapH_congruent {op : Fin 𝐝 → Fin 𝐝 → Fin 𝐝 → Fin 𝐝}
    (hmal : IsMalTsev op) (hop : PlusFamilyOp X (routeTyping X) (concExtra X) (le_refl _) op)
    (cat : Input D → List (PlusLabKey X)) (nk : Input D → List (PlusPairKey X))
    (hH : ∀ x r t, plusFoldText X S x = some ⟨r, t⟩ → ∀ i, ∀ j ∈ ((nk x).getD i ([], [])).2,
      LabelCongruence op (plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) t.hE words)
        (fun z => hid r t z j))
    (x : Input D) (ℓ : ℕ) :
    LabelCongruence op (plusFoldDom X S words x) (plusLabMapH X hK hM h12 hid words S hK' cat nk x ℓ) := by
  unfold plusLabMapH
  by_cases h : ℓ < (cat x).length
  · simp only [h, ↓reduceIte]
    exact plusLabMap_congruent X hK' S hmal hop words cat x ℓ
  · simp only [h, ↓reduceIte]
    have h1 := plusLabMap_congruent X hK S hmal hop words (fun x => (nk x).map Prod.fst) x (ℓ - (cat x).length)
    have h2 := plusTextHidLab_congruent X hM hid words (nk x) (ℓ - (cat x).length) (plusFoldText X S x)
      fun r t ho => hH x r t ho _
    have h3 := labelCongruence_pair h1 h2
    intro a b c a' b' c' ha hb hc ha' hb' hc' e₁ e₂ e₃
    have inj : Function.Injective (fun p : Fin r₁ × Fin r₂ => Fin.castLE h12 (finProdFinEquiv p)) :=
      fun p p' e => finProdFinEquiv.injective (Fin.castLE_injective h12 e)
    exact congrArg (fun p : Fin r₁ × Fin r₂ => Fin.castLE h12 (finProdFinEquiv p))
      (h3 a b c a' b' c' ha hb hc ha' hb' hc' (inj e₁) (inj e₂) (inj e₃))

end Inputs

end SymPlGH.Paper.Section14Record
