module

public import SymPlGH.Paper.Section14PlusDiscNameKey
public import SymPlGH.Paper.Section14PlusFoldLabelsCodes

/-!
# Reading a variable of the root as a name in the pair key

The decoded block determines its code and taking a block commutes with the pointwise
ternary operation. Read the old names at even indices and the codes at odd indices.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.MovingNames SymPlGH.Paper.Decorations
open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute


section Generic

open SymPlGH.Evaluation.Summation

theorem rootCode_congruent {m d q : ℕ} (s : Fin m → ℕ)
    (B : ∀ j, Fin d → Option (Fin (s j) → Fin q))
    (Y : (Fin (∑ j, s j) → Fin q) → Fin m → Fin d)
    (dom : (Fin (∑ j, s j) → Fin q) → Prop) (op : Fin q → Fin q → Fin q → Fin q)
    (hdec : ∀ z, dom z → Decodes s B (Y z) z)
    (hinj : ∀ j y y' b, B j y = some b → B j y' = some b → y = y')
    (hdom : PreservesRelation op dom) (j : Fin m) :
    LabelCongruence op dom (fun z => Y z j) := by
  have heq : ∀ a b, dom a → dom b → Y a j = Y b j →
      Evaluation.Summation.blocksOf s a j = Evaluation.Summation.blocksOf s b j :=
    fun a b ha hb e => Option.some.inj ((hdec a ha j).symm.trans ((congrArg (B j) e).trans (hdec b hb j)))
  intro a b c a' b' c' ha hb hc ha' hb' hc' ea eb ec
  have e : Evaluation.Summation.blocksOf s (tupleTernaryOperation op a b c) j =
      Evaluation.Summation.blocksOf s (tupleTernaryOperation op a' b' c') j := by
    funext i
    change op (Evaluation.Summation.blocksOf s a j i) (Evaluation.Summation.blocksOf s b j i)
      (Evaluation.Summation.blocksOf s c j i) = _
    rw [heq a a' ha ha' ea, heq b b' hb hb' eb, heq c c' hc hc' ec]
    rfl
  exact hinj j _ _ _ (hdec _ (hdom _ _ _ ha hb hc) j)
    ((hdec _ (hdom _ _ _ ha' hb' hc') j).trans (congrArg some e.symm))

/-- The coordinates for turns and for variables in the name component of a pair key. -/
def rootAtomIds (ms js : List ℕ) : List ℕ :=
  ms.map (fun m => 2 * m) ++ js.map (fun j => 2 * j + 1)

@[simp] theorem rootAtomIds_length (ms js : List ℕ) :
    (rootAtomIds ms js).length = ms.length + js.length := by simp [rootAtomIds]

theorem forall_rootAtomIds (ms js : List ℕ) (p : ℕ → Prop) :
    (∀ i ∈ rootAtomIds ms js, p i) ↔ (∀ m ∈ ms, p (2 * m)) ∧ ∀ j ∈ js, p (2 * j + 1) := by
  unfold rootAtomIds
  constructor
  · intro h
    exact ⟨fun m hm => h _ (List.mem_append_left _ (List.mem_map_of_mem hm)),
      fun j hj => h _ (List.mem_append_right _ (List.mem_map_of_mem hj))⟩
  · rintro ⟨hm, hj⟩ i hi
    rcases List.mem_append.mp hi with h | h
    · obtain ⟨m, hmem, rfl⟩ := List.mem_map.mp h
      exact hm m hmem
    · obtain ⟨j, hmem, rfl⟩ := List.mem_map.mp h
      exact hj j hmem

end Generic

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


variable (hid : (r : Record) → (t : PlusClosedText X Cp r) → PlusTextTuple X r t → ℕ → Fin 𝐭𝐥)
  (r : Record) (t : PlusClosedText X Cp r)

local notation "𝐈𝐧𝐯" => plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) t.hE words
local notation "𝐘" => plusCodes (runWs X Cp r) t.hE

/-- Read a variable of the root. The default outside the expansion is independent of the tuple. -/
def plusRootAtom (z : PlusTextTuple X r t) (j : ℕ) : Fin 𝐭𝐥 :=
  (List.ofFn (𝐘 z)).getD j (textLabelCode (𝐓𝐃) 1)

/-- The extended map of names, indexed by the two families of queries in a pair key. -/
def hidR (z : PlusTextTuple X r t) (i : ℕ) : Fin 𝐭𝐥 :=
  if i % 2 = 0 then hid r t z (i / 2) else plusRootAtom X r t z (i / 2)

@[simp] theorem hidR_turn (z : PlusTextTuple X r t) (m : ℕ) :
    hidR X hid r t z (2 * m) = hid r t z m := by
  simp [hidR]

@[simp] theorem hidR_var (z : PlusTextTuple X r t) (j : ℕ) :
    hidR X hid r t z (2 * j + 1) = plusRootAtom X r t z j := by
  unfold hidR
  rw [ite_eq_right (by omega), show (2 * j + 1) / 2 = j by omega]

theorem plusRootAtom_eq (z : PlusTextTuple X r t) {j : ℕ} (hj : j < t.ps.length) :
    plusRootAtom X r t z j = 𝐘 z ⟨j, hj⟩ := by
  unfold plusRootAtom
  rw [List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using hj), List.getElem_ofFn]

theorem plusRootAtom_default (z : PlusTextTuple X r t) {j : ℕ} (hj : t.ps.length ≤ j) :
    plusRootAtom X r t z j = textLabelCode (𝐓𝐃) 1 := by
  unfold plusRootAtom
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa only [List.length_ofFn] using hj)]
  rfl

theorem hidR_eq_iff (ms js : List ℕ) (z z' : PlusTextTuple X r t) :
    (∀ i ∈ rootAtomIds ms js, hidR X hid r t z i = hidR X hid r t z' i) ↔
      (∀ m ∈ ms, hid r t z m = hid r t z' m) ∧
      (∀ j ∈ js, plusRootAtom X r t z j = plusRootAtom X r t z' j) := by
  simp only [forall_rootAtomIds, hidR_turn, hidR_var]

/-- Equal IDs in the extended key expose exactly the old word atoms, the turns and the
selected variables. Both branch bounds are the ordinary pair key bounds. -/
theorem plusPairLab_hidR_eq_iff (words : List GroupWordNode) {r₁ r₂ r' K M : ℕ}
    (hK : 𝐝 ^ K ≤ r₁) (hM : 𝐭𝐥 ^ M ≤ r₂) (h12 : r₁ * r₂ ≤ r')
    (k : PlusLabKey X) (ms js : List ℕ) (hk : k.length ≤ K) (hj : ms.length + js.length ≤ M)
    (z z' : PlusTextTuple X r t) :
    plusPairLab X r t.hE words hK hM h12 (hidR X hid r t) (k, rootAtomIds ms js) z =
      plusPairLab X r t.hE words hK hM h12 (hidR X hid r t) (k, rootAtomIds ms js) z' ↔
      (∀ b ∈ k, plusAtom X r t.hE words b z = plusAtom X r t.hE words b z') ∧
      (∀ m ∈ ms, hid r t z m = hid r t z' m) ∧
      (∀ j ∈ js, plusRootAtom X r t z j = plusRootAtom X r t z' j) := by
  exact (plusPairLab_eq_iff X r t.hE words hK hM h12 (hidR X hid r t) (k, rootAtomIds ms js) hk
    (by simpa only [rootAtomIds_length] using hj) z z').trans
      (and_congr_right fun _ => hidR_eq_iff X hid r t ms js z z')

theorem plusCodes_eq_of_rootAtom {j : ℕ} (hj : j < t.ps.length)
    {z z' : PlusTextTuple X r t} (h : plusRootAtom X r t z j = plusRootAtom X r t z' j) :
    𝐘 z ⟨j, hj⟩ = 𝐘 z' ⟨j, hj⟩ := by
  rw [plusRootAtom_eq X r t z hj, plusRootAtom_eq X r t z' hj] at h
  exact h

theorem liftLeaf_eq_of_rootAtom {j : ℕ} {z z' : PlusTextTuple X r t}
    (h : plusRootAtom X r t z j = plusRootAtom X r t z' j) :
    liftLeaf (concTL X) (textLabelCode (𝐓𝐃))
        (EvenProg.outPC (concTL X) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r))
        (runText X Cp r) (List.ofFn (𝐘 z)) j =
      liftLeaf (concTL X) (textLabelCode (𝐓𝐃))
        (EvenProg.outPC (concTL X) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r))
        (runText X Cp r) (List.ofFn (𝐘 z')) j := by
  have e : (List.ofFn (𝐘 z))[j]? = (List.ofFn (𝐘 z'))[j]? := by
    by_cases hj : j < t.ps.length
    · simp only [List.getElem?_ofFn, dite_eq_left hj, plusCodes_eq_of_rootAtom X r t hj h]
    · simp only [List.getElem?_ofFn, dite_eq_right hj]
  unfold liftLeaf
  rw [e]

variable (words : List GroupWordNode) {op : Fin 𝐝 → Fin 𝐝 → Fin 𝐝 → Fin 𝐝}
  (hmal : IsMalTsev op) (hop : PlusFamilyOp X (routeTyping X) (concExtra X) (le_refl _) op)

include hmal hop

set_option maxHeartbeats 2000000 in
theorem plusRootAtom_congruent (j : ℕ) :
    LabelCongruence op (𝐈𝐧𝐯) (fun z => plusRootAtom X r t z j) := by
  by_cases hj : j < t.ps.length
  · simp only [plusRootAtom_eq X r t _ hj]
    refine rootCode_congruent _ _ (𝐘) (𝐈𝐧𝐯) op (fun z hz => plusCodes_names hz) ?_
      (plusInv_preserved (le_refl _) _ _ t.hE hmal hop words) ⟨j, hj⟩
    intro i y y' b h h'
    exact (RecordCodeLegs.ofSlots (𝐓𝐃) (le_refl _) (plusTD_laws X (routeTyping X) (concExtra X))).atomBlock_injective
      (textLabelCode (𝐓𝐃)) _ _ _ _ h h'
  · simp only [plusRootAtom_default X r t _ (Nat.le_of_not_gt hj)]
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    rfl

theorem hidR_congruent (ms js : List ℕ)
    (hh : ∀ m ∈ ms, LabelCongruence op (𝐈𝐧𝐯) (fun z => hid r t z m)) :
    ∀ i ∈ rootAtomIds ms js, LabelCongruence op (𝐈𝐧𝐯) (fun z => hidR X hid r t z i) := by
  rw [forall_rootAtomIds]
  simp only [hidR_turn, hidR_var]
  exact ⟨hh, fun j _ => plusRootAtom_congruent X r t words hmal hop j⟩


end SymPlGH.Paper.Section14Record
