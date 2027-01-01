module

public import SymPlGH.Paper.Section14PlusDiscC1MuExplicit
public import SymPlGH.Paper.Section14PlusDiscFamilyRootAtom

/-!
# The key with names of a disc of Rule 1 and the local data it determines (proof of Lemma 14.36)

The key with names of a disc of Rule 1 (`c1KeyOf`) pairs a label key with the coordinates of its name component
(`rootAtomIds`): first the legs of the front, each leg at a variable of the text by that variable and each leg at a
hidden reader by the turn index at its coordinate, in the order of the positions of the legs; then further turn indices
and variables (those of the local tensor). The place of the leg at the position `p` in its block is the number of the
legs of the same kind before it (`c1LegRank`, `getElem?_c1LegRank`).

Two tuples with the same label of the key have the same codes at the listed variables and the same names at the listed
turn indices (`plusPairLab_hidR_eq_iff`), hence the same prescription of the root at the coordinates of the legs
(`c1KeyOf_pres_eq`); so the numbers of the front at the positions of the legs are functions of any label separating such
tuples (`c1Hnum_of_fibres`, the hypothesis `hnum` of `c1DecodeHypE_plusLab`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.MovingNames
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Decorations

/-! ## The place of a leg in its block -/

section Rank

/-- **The place of the leg at the position `p` in its block**: the number of the positions before `p` with the kind of
`p`. -/
def c1LegRank (P : ℕ → Bool) (l : List ℕ) (p : ℕ) : ℕ :=
  ((l.takeWhile (· ≠ p)).filter fun m => P m == P p).length

/-- **The entry at the place of a leg is the entry of the leg.** -/
theorem getElem?_c1LegRank {β : Type} (P : ℕ → Bool) (f : ℕ → β) :
    ∀ (l : List ℕ) {p : ℕ}, p ∈ l →
      ((l.filter fun m => P m == P p).map f)[c1LegRank P l p]? = some (f p)
  | [], _, h => absurd h (List.not_mem_nil)
  | a :: l, p, h => by
      unfold c1LegRank
      by_cases hap : a = p
      · subst hap
        simp
      · have hp : p ∈ l := by
          rcases List.mem_cons.mp h with h' | h'
          · exact absurd h'.symm hap
          · exact h'
        have ih := getElem?_c1LegRank P f l hp
        unfold c1LegRank at ih
        by_cases hk : (P a == P p) = true
        · simp only [List.takeWhile_cons, decide_eq_true hap, List.filter_cons, hk, ite_true, List.map_cons,
            List.length_cons, List.getElem?_cons_succ]
          exact ih
        · simp only [List.takeWhile_cons, decide_eq_true hap, List.filter_cons, hk, ite_true, Bool.false_eq_true,
            ite_false]
          exact ih

end Rank

/-! ## Decoding codes of tuples -/

section Decode

variable {d m r : ℕ} (h : d ^ m ≤ r)

/-- **The tuple of a code**: the tuple whose code (`finTupleCode`) is `c`, the default `dflt` off the codes. -/
def finTupleDecode (dflt : Fin m → Fin d) (c : Fin r) : Fin m → Fin d :=
  if hc : c.val < Fintype.card (Fin m → Fin d) then (Fintype.equivFin (Fin m → Fin d)).symm ⟨c.val, hc⟩ else dflt

/-- **The tuple of the code of a tuple is the tuple.** -/
theorem finTupleDecode_code (dflt : Fin m → Fin d) (t : Fin m → Fin d) :
    finTupleDecode dflt (finTupleCode h t) = t := by
  unfold finTupleDecode finTupleCode
  simp only [Fin.val_castLE]
  rw [dite_eq_left_of_eq_true (eq_true (Fintype.equivFin (Fin m → Fin d) t).isLt)]
  simp

/-- The entry `ms.length + k` of the coordinates of a key with names is the variable `k`. -/
theorem getElem?_rootAtomIds_var (ms js : List ℕ) (k : ℕ) :
    (rootAtomIds ms js)[ms.length + k]? = js[k]?.map fun j => 2 * j + 1 := by
  unfold rootAtomIds
  rw [List.getElem?_append_right (by simp), List.length_map, Nat.add_sub_cancel_left, List.getElem?_map]

/-- The entry `k < ms.length` of the coordinates of a key with names is the turn index `k`. -/
theorem getElem?_rootAtomIds_turn (ms js : List ℕ) {k : ℕ} (hk : k < ms.length) :
    (rootAtomIds ms js)[k]? = ms[k]?.map fun m => 2 * m := by
  unfold rootAtomIds
  rw [List.getElem?_append_left (by simpa using hk), List.getElem?_map]

end Decode

/-! ## The key with names -/

section Key

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **The kind of the leg at the position `m`**: `true` at a leg whose coordinate `fv[m]` is a variable of the text. -/
def c1LegKindV (ps fv : List ℕ) (m : ℕ) : Bool := decide (fv.getD m 0 ∈ ps)

/-- **The variables of the legs at variables of the text**, in the order of the positions of the legs. -/
def c1LegVarIds (ps fv legPos : List ℕ) : List ℕ :=
  (legPos.filter fun m => c1LegKindV ps fv m == true).map fun m => ps.idxOf (fv.getD m 0)

/-- **The turn indices of the legs at hidden readers**, in the order of the positions of the legs: the index of the
coordinate of the leg among the turn coordinates `wc`. -/
def c1LegTurnIds (ps wc fv legPos : List ℕ) : List ℕ :=
  (legPos.filter fun m => c1LegKindV ps fv m == false).map fun m => wc.idxOf (fv.getD m 0)

/-- **The key with names of a disc of Rule 1**: the label key `atoms`, and in the name component the legs of the front
at the positions `legPos` (the legs at hidden readers by their turn indices, the legs at variables by their variables),
followed by the further turn indices `ms₀` and variables `js₀`. -/
def c1KeyOf (atoms : PlusLabKey X) (ps wc fv legPos ms₀ js₀ : List ℕ) : PlusPairKey X :=
  (atoms, rootAtomIds (c1LegTurnIds ps wc fv legPos ++ ms₀) (c1LegVarIds ps fv legPos ++ js₀))

/-- The place of the variable of a leg at a variable of the text in the name component. -/
theorem c1LegVarIds_rank (ps fv : List ℕ) {legPos : List ℕ} {p : ℕ} (hp : p ∈ legPos)
    (hk : c1LegKindV ps fv p = true) :
    (c1LegVarIds ps fv legPos)[c1LegRank (c1LegKindV ps fv) legPos p]? = some (ps.idxOf (fv.getD p 0)) := by
  have h := getElem?_c1LegRank (c1LegKindV ps fv) (fun m => ps.idxOf (fv.getD m 0)) legPos hp
  rw [hk] at h
  exact h

/-- The place of the turn index of a leg at a hidden reader in the name component. -/
theorem c1LegTurnIds_rank (ps wc fv : List ℕ) {legPos : List ℕ} {p : ℕ} (hp : p ∈ legPos)
    (hk : c1LegKindV ps fv p = false) :
    (c1LegTurnIds ps wc fv legPos)[c1LegRank (c1LegKindV ps fv) legPos p]? =
      some (wc.idxOf (fv.getD p 0)) := by
  have h := getElem?_c1LegRank (c1LegKindV ps fv) (fun m => wc.idxOf (fv.getD m 0)) legPos hp
  rw [hk] at h
  exact h

variable {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
local notation "𝐭𝐥" => textLabelCount (plusTDatum X (routeTyping X) (concExtra X))
local notation "𝐝" => (plusTDatum X (routeTyping X) (concExtra X)).slotWidth
local notation "𝐫𝐝" => fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a

variable (hid : (r : Record) → (t : PlusClosedText X Cp r) → PlusTextTuple X r t → ℕ → Fin 𝐭𝐥)
  (r : Record) (t : PlusClosedText X Cp r) (words : List GroupWordNode)

set_option maxHeartbeats 4000000 in
/-- **Two tuples with the same label of the key with names of a disc of Rule 1 have the same atoms, the same codes at
the listed variables and the same names at the listed turn indices**, for a label key of at most `K` pairs and at most
`M` coordinates in the name component. -/
theorem c1KeyOf_eq {r₁ r₂ r' K M : ℕ} (hK : 𝐝 ^ K ≤ r₁) (hM : 𝐭𝐥 ^ M ≤ r₂) (h12 : r₁ * r₂ ≤ r')
    (atoms : PlusLabKey X) (wc fv legPos ms₀ js₀ : List ℕ) (hk : atoms.length ≤ K)
    (hj : (c1LegTurnIds t.ps wc fv legPos ++ ms₀).length + (c1LegVarIds t.ps fv legPos ++ js₀).length ≤ M)
    {z z' : PlusTextTuple X r t}
    (h : plusPairLab X r t.hE words hK hM h12 (hidR X hid r t) (c1KeyOf X atoms t.ps wc fv legPos ms₀ js₀) z =
      plusPairLab X r t.hE words hK hM h12 (hidR X hid r t) (c1KeyOf X atoms t.ps wc fv legPos ms₀ js₀) z') :
    (∀ b ∈ atoms, plusAtom X r t.hE words b z = plusAtom X r t.hE words b z') ∧
      (∀ m ∈ ms₀, hid r t z m = hid r t z' m) ∧
      (∀ j : Fin t.ps.length, (j : ℕ) ∈ js₀ →
        plusCodes (runWs X Cp r) t.hE z j = plusCodes (runWs X Cp r) t.hE z' j) ∧
      ∀ p ∈ legPos, (fv.getD p 0 ∈ t.ps → ∀ j : Fin t.ps.length, t.ps.get j = fv.getD p 0 →
          plusCodes (runWs X Cp r) t.hE z j = plusCodes (runWs X Cp r) t.hE z' j) ∧
        (fv.getD p 0 ∉ t.ps → hid r t z (wc.idxOf (fv.getD p 0)) = hid r t z' (wc.idxOf (fv.getD p 0))) := by
  obtain ⟨ha, hm, hv⟩ := (plusPairLab_hidR_eq_iff X hid r t words hK hM h12 atoms _ _ hk hj z z').mp h
  refine ⟨ha, fun m hm' => hm m (List.mem_append_right _ hm'),
    fun j hj' => plusCodes_eq_of_rootAtom X r t j.isLt (hv j (List.mem_append_right _ hj')), fun p hp => ⟨?_, ?_⟩⟩
  · intro hin j hjp
    have hnd : t.ps.Nodup := (CExpr.expandVars_spec _ _ _ t.hE).1.imp ne_of_lt
    have hidx : t.ps.idxOf (fv.getD p 0) = (j : ℕ) := by
      rw [← hjp, List.get_eq_getElem]
      exact hnd.idxOf_getElem _ _
    have hmem : t.ps.idxOf (fv.getD p 0) ∈ c1LegVarIds t.ps fv legPos ++ js₀ :=
      List.mem_append_left _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨hp, by rw [c1LegKindV, decide_eq_true hin]; rfl⟩))
    rw [hidx] at hmem
    exact plusCodes_eq_of_rootAtom X r t j.isLt (hv j hmem)
  · intro hin
    exact hm _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨hp, by rw [c1LegKindV, decide_eq_false hin]; rfl⟩)))

set_option maxHeartbeats 4000000 in
/-- **Two tuples with the same label of the key with names of a disc of Rule 1 have the same prescription of the root
at the coordinates of the legs** (Lemmas 14.47, 14.55), for names `hidC` at the coordinates that are the names `hid`
at the turn indices of the turn coordinates `wc`, when the coordinate of every leg at a hidden reader is a turn
coordinate. -/
theorem c1KeyOf_pres_eq {r₁ r₂ r' K M : ℕ} (hK : 𝐝 ^ K ≤ r₁) (hM : 𝐭𝐥 ^ M ≤ r₂) (h12 : r₁ * r₂ ≤ r')
    (atoms : PlusLabKey X) (wc fv legPos ms₀ js₀ : List ℕ) (hk : atoms.length ≤ K)
    (hj : (c1LegTurnIds t.ps wc fv legPos ++ ms₀).length + (c1LegVarIds t.ps fv legPos ++ js₀).length ≤ M)
    (hidC : PlusTextTuple X r t → ℕ → Fin 𝐭𝐥)
    (hTC : ∀ z i, i ∈ wc → hidC z i = hid r t z (wc.idxOf i))
    (hcovF : ∀ p ∈ legPos, fv.getD p 0 ∉ t.ps →
      (∃ x, (𝐓𝐋𝐔).kindAt 1 t.E (fv.getD p 0) = .reader x) → fv.getD p 0 ∈ wc)
    {z z' : PlusTextTuple X r t}
    (h : plusPairLab X r t.hE words hK hM h12 (hidR X hid r t) (c1KeyOf X atoms t.ps wc fv legPos ms₀ js₀) z =
      plusPairLab X r t.hE words hK hM h12 (hidR X hid r t) (c1KeyOf X atoms t.ps wc fv legPos ms₀ js₀) z') :
    ∀ p ∈ legPos, plusRootPres (runWs X Cp r) t.hE hidC z (fv.getD p 0) =
      plusRootPres (runWs X Cp r) t.hE hidC z' (fv.getD p 0) := by
  obtain ⟨-, -, -, hleg⟩ := c1KeyOf_eq X hid r t words hK hM h12 atoms wc fv legPos ms₀ js₀ hk hj h
  intro p hp
  refine plusRootPres_eq_of_codes hidC (fun j hjp => (hleg p hp).1 (hjp ▸ List.get_mem _ _) j hjp)
    fun hnv hrd => ?_
  have hin : fv.getD p 0 ∉ t.ps := fun hin => by
    obtain ⟨j, hj'⟩ := List.mem_iff_get.mp hin
    exact hnv j hj'
  have hw := hcovF p hp hin hrd
  rw [hTC z _ hw, hTC z' _ hw]
  exact (hleg p hp).2 hin

end Key

/-! ## The numbers of the front as functions of the local label -/

section Numbers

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

local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)
local notation "𝐫𝐝" => fun a => (plusRD X R ex).readerCount a
local notation "𝐭𝐥" => textLabelCount (plusTDatum X R ex)
local notation "𝒵" => Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) E
  (CExpr.selectOf (plusX X R ex) ws hE) j) → Fin (plusTDatum X R ex).slotWidth

variable {ws : WordProgram} {c : CExpr (plusRD X R ex).signature} {E : Expr (plusRD X R ex).signature [] []}
  {ps : List ℕ} {hE : CExpr.expandVars (plusX X R ex) ws c = some (⟨[], [], E⟩, ps)} {words : List GroupWordNode}

attribute [local instance] Classical.propDecidable in
/-- **The numbers of the front at the positions of the legs are functions of a label separating the prescriptions at
their coordinates** (the hypothesis `hnum` of `c1DecodeHypE_plusLab`): when any two tuples of `Inv` naming labels of the
text with the same label `loc` have the same prescription of the root at the coordinates `fv[m]` of the legs, the
numbers there are `numOf (loc ℓ) m` for one function `numOf`. -/
theorem c1Hnum_of_fibres (hid : 𝒵 → ℕ → Fin 𝐭𝐥) (fv legPos : List ℕ) {Λs : Type}
    (loc : (Fin ps.length → Fin 𝐭𝐥) → Λs)
    (hfib : ∀ z z' ℓ ℓ', plusInv (le_refl _) (plusX X R ex) ws hE words z →
      plusInv (le_refl _) (plusX X R ex) ws hE words z' → plusLab ws hE z = some ℓ → plusLab ws hE z' = some ℓ' →
      loc ℓ = loc ℓ' → ∀ m ∈ legPos, plusRootPres ws hE hid z (fv.getD m 0) = plusRootPres ws hE hid z' (fv.getD m 0)) :
    ∃ numOf : Λs → ℕ → ∀ a, Fin ((𝐫𝐝) a), ∀ z ℓ, plusInv (le_refl _) (plusX X R ex) ws hE words z →
      plusLab ws hE z = some ℓ → ∀ m ∈ legPos, (fun a => plusPresNum ws hE hid z (fv.getD m 0) a) = numOf (loc ℓ) m := by
  let W : Λs → Prop := fun x => ∃ z : 𝒵, ∃ ℓ, plusInv (le_refl _) (plusX X R ex) ws hE words z ∧
    plusLab ws hE z = some ℓ ∧ loc ℓ = x
  refine ⟨fun x m a => if h : W x then plusPresNum ws hE hid (Classical.choose h) (fv.getD m 0) a
    else ⟨0, plusRD_readerCount_pos X R ex a⟩, fun z ℓ hz hzℓ m hm => ?_⟩
  have hW : W (loc ℓ) := ⟨z, ℓ, hz, hzℓ, rfl⟩
  obtain ⟨ℓ', hz', hzℓ', hl⟩ := Classical.choose_spec hW
  funext a
  simp only [dite_eq_left_of_eq_true (eq_true hW)]
  unfold plusPresNum
  rw [hfib z _ ℓ ℓ' hz hz' hzℓ hzℓ' hl.symm m hm]

end Numbers



/-! ## The numbers of the front read off the label of the key -/

section Explicit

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
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)

/-- **The names of a label of a key with names**: the tuple of the `len` codes in the name component of the pair that
the label codes, among `r₁ · r₂` pairs. -/
def c1PairNames (r₁ r₂ len : ℕ) {r' : ℕ} (l : Fin r') : Fin len → Fin 𝐭𝐥 :=
  if h : l.val < r₁ * r₂ then
    finTupleDecode (r := r₂) (fun _ => textLabelCode (𝐓𝐃) 1) (finProdFinEquiv.symm ⟨l.val, h⟩).2
  else fun _ => textLabelCode (𝐓𝐃) 1

/-- **The place of the leg at the position `m` in the name component**: after the `nT` turn indices for a leg of kind
`true` (at a variable of the text), among them for a leg at a hidden reader; at the place of the leg in its block. -/
def c1EntryOf (kinds : ℕ → Bool) (legPos : List ℕ) (nT m : ℕ) : ℕ :=
  if kinds m then nT + c1LegRank kinds legPos m else c1LegRank kinds legPos m

/-- **The numbers of the front read off the label of a key with names** (explicitly): at the position `m` of a leg,
the slot of every letter `a` named by the code at the place of the leg in the name component (`c1EntryOf`); the first
slot beyond the name component. -/
def c1NumOfE (r₁ r₂ len : ℕ) {r' : ℕ} (kinds : ℕ → Bool) (legPos : List ℕ) (nT : ℕ) (l : Fin r')
    (m : ℕ) (a : Fin (𝐔).letters) : Fin ((𝐔).readerCount a) :=
  if hk : c1EntryOf kinds legPos nT m < len then
    decSlot (plusRD_readerCount_pos X (routeTyping X) (concExtra X)) a
      (c1PairNames X r₁ r₂ len l ⟨c1EntryOf kinds legPos nT m, hk⟩)
  else ⟨0, plusRD_readerCount_pos X (routeTyping X) (concExtra X) a⟩

variable (hid : (r : Record) → (t : PlusClosedText X Cp r) → PlusTextTuple X r t → ℕ → Fin 𝐭𝐥)
  (r : Record) (t : PlusClosedText X Cp r) (words : List GroupWordNode)

/-- The names of the label of a key with names at a tuple are its names at the coordinates of the key. -/
theorem c1PairNames_plusPairLab {r₁ r₂ r' K M : ℕ} (hK : 𝐝 ^ K ≤ r₁) (hM : 𝐭𝐥 ^ M ≤ r₂) (h12 : r₁ * r₂ ≤ r')
    (k : PlusPairKey X) (hj : k.2.length ≤ M) (hr : 𝐭𝐥 ^ k.2.length ≤ r₂) (hidt : PlusTextTuple X r t → ℕ → Fin 𝐭𝐥)
    (z : PlusTextTuple X r t) :
    c1PairNames X r₁ r₂ k.2.length (plusPairLab X r t.hE words hK hM h12 hidt k z) = fun i => hidt z (k.2.get i) := by
  unfold c1PairNames plusPairLab
  rw [dite_eq_left_of_eq_true (eq_true hj)]
  have hlt : (Fin.castLE h12 (finProdFinEquiv (plusKeyLab X r t.hE words hK k.1 z,
      plusHidLab hidt k.2 (le_trans (Nat.pow_le_pow_right (textLabelCount_pos_plus X) hj) hM) z))).val < r₁ * r₂ :=
    (finProdFinEquiv (plusKeyLab X r t.hE words hK k.1 z,
      plusHidLab hidt k.2 (le_trans (Nat.pow_le_pow_right (textLabelCount_pos_plus X) hj) hM) z)).isLt
  rw [dite_eq_left_of_eq_true (eq_true hlt)]
  have e : (⟨_, hlt⟩ : Fin (r₁ * r₂)) = finProdFinEquiv (plusKeyLab X r t.hE words hK k.1 z,
      plusHidLab hidt k.2 (le_trans (Nat.pow_le_pow_right (textLabelCount_pos_plus X) hj) hM) z) := Fin.ext rfl
  rw [e, Equiv.symm_apply_apply]
  exact finTupleDecode_code hr _ _

set_option maxHeartbeats 4000000 in
/-- **The numbers of the front at the positions of the legs are read off the label of the key with names** (the
hypothesis `hnum` of `c1DecodeHypE_plusLab`, explicitly; Lemmas 14.47, 14.55): at a tuple, the number at the coordinate
`fv[p]` of a leg is `c1NumOfE` at the label of the key `c1KeyOf`, for names `hidC` at the coordinates that are the names
`hid` at the turn indices of the turn coordinates `wc`, when the coordinate of every leg off the variables is a reader
that is a turn coordinate. -/
theorem c1NumOfE_eq {r₁ r₂ r' K M : ℕ} (hK : 𝐝 ^ K ≤ r₁) (hM : 𝐭𝐥 ^ M ≤ r₂) (h12 : r₁ * r₂ ≤ r')
    (atoms : PlusLabKey X) (wc fv legPos ms₀ js₀ : List ℕ)
    (hj : (c1KeyOf X atoms t.ps wc fv legPos ms₀ js₀).2.length ≤ M)
    (hr : 𝐭𝐥 ^ (c1KeyOf X atoms t.ps wc fv legPos ms₀ js₀).2.length ≤ r₂)
    (hidC : PlusTextTuple X r t → ℕ → Fin 𝐭𝐥)
    (hTC : ∀ z i, i ∈ wc → hidC z i = hid r t z (wc.idxOf i))
    (hrdF : ∀ p ∈ legPos, fv.getD p 0 ∉ t.ps → ∃ x, (𝐓𝐋𝐔).kindAt 1 t.E (fv.getD p 0) = .reader x)
    (hcovF : ∀ p ∈ legPos, fv.getD p 0 ∉ t.ps →
      (∃ x, (𝐓𝐋𝐔).kindAt 1 t.E (fv.getD p 0) = .reader x) → fv.getD p 0 ∈ wc)
    (z : PlusTextTuple X r t) {p : ℕ} (hp : p ∈ legPos) :
    (fun a => plusPresNum (runWs X Cp r) t.hE hidC z (fv.getD p 0) a) =
      c1NumOfE X r₁ r₂ (c1KeyOf X atoms t.ps wc fv legPos ms₀ js₀).2.length (c1LegKindV t.ps fv) legPos (c1LegTurnIds t.ps wc fv legPos ++ ms₀).length
        (plusPairLab X r t.hE words hK hM h12 (hidR X hid r t) (c1KeyOf X atoms t.ps wc fv legPos ms₀ js₀) z) p := by
  funext a
  have hN := c1PairNames_plusPairLab X r t words hK hM h12 _ hj hr (hidR X hid r t) z
  have hget : ∀ (n : ℕ) (hn : n < (c1KeyOf X atoms t.ps wc fv legPos ms₀ js₀).2.length) (i : ℕ),
      (c1KeyOf X atoms t.ps wc fv legPos ms₀ js₀).2[n]? = some i →
      c1PairNames X r₁ r₂ _ (plusPairLab X r t.hE words hK hM h12 (hidR X hid r t)
        (c1KeyOf X atoms t.ps wc fv legPos ms₀ js₀) z) ⟨n, hn⟩ = hidR X hid r t z i := by
    intro n hn i hi
    rw [hN]
    simp only [List.get_eq_getElem]
    rw [List.getElem?_eq_some_iff] at hi
    rw [hi.2]
  unfold c1NumOfE plusPresNum
  by_cases hin : fv.getD p 0 ∈ t.ps
  · have hk : c1LegKindV t.ps fv p = true := by rw [c1LegKindV, decide_eq_true hin]
    obtain ⟨j, hjp⟩ := List.mem_iff_get.mp hin
    have hnd : t.ps.Nodup := (CExpr.expandVars_spec _ _ _ t.hE).1.imp ne_of_lt
    have hidx : t.ps.idxOf (fv.getD p 0) = (j : ℕ) := by
      rw [← hjp, List.get_eq_getElem]
      exact hnd.idxOf_getElem _ _
    have hv := c1LegVarIds_rank t.ps fv hp hk
    rw [hidx] at hv
    have he : (c1KeyOf X atoms t.ps wc fv legPos ms₀ js₀).2[c1EntryOf (c1LegKindV t.ps fv) legPos
        (c1LegTurnIds t.ps wc fv legPos ++ ms₀).length p]? = some (2 * (j : ℕ) + 1) := by
      unfold c1EntryOf c1KeyOf
      rw [ite_eq_left_of_eq_true _ _ (eq_true hk)]
      simp only
      rw [getElem?_rootAtomIds_var, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hv).1, hv]
      rfl
    have hlt := (List.getElem?_eq_some_iff.mp he).1
    rw [dite_eq_left_of_eq_true (eq_true hlt), hget _ hlt _ he, hidR_var, plusRootAtom_eq X r t z j.isLt, ← hjp,
      plusRootPres_sel]
    rfl
  · have hk : c1LegKindV t.ps fv p = false := by rw [c1LegKindV, decide_eq_false hin]
    obtain ⟨x, hx⟩ := hrdF p hp hin
    have hw := hcovF p hp hin ⟨x, hx⟩
    have hv := c1LegTurnIds_rank t.ps wc fv hp hk
    have he : (c1KeyOf X atoms t.ps wc fv legPos ms₀ js₀).2[c1EntryOf (c1LegKindV t.ps fv) legPos
        (c1LegTurnIds t.ps wc fv legPos ++ ms₀).length p]? = some (2 * wc.idxOf (fv.getD p 0)) := by
      have hl := (List.getElem?_eq_some_iff.mp hv).1
      unfold c1EntryOf c1KeyOf
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [hk]; exact Bool.false_ne_true))]
      simp only
      rw [getElem?_rootAtomIds_turn _ _ (by simp only [List.length_append]; omega),
        List.getElem?_append_left hl, hv]
      rfl
    have hlt := (List.getElem?_eq_some_iff.mp he).1
    have hsel : ¬ ∃ j : Fin t.ps.length, t.ps.get j = fv.getD p 0 := fun ⟨j, hj'⟩ => hin (hj' ▸ List.get_mem _ _)
    rw [dite_eq_left_of_eq_true (eq_true hlt), hget _ hlt _ he, hidR_turn, plusRootPres_hidden hidC z hsel hx,
      hTC z _ hw]
    rfl

end Explicit

end SymPlGH.Paper.Section14Record
