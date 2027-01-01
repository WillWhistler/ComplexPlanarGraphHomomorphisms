module

public import SymPlGH.Paper.Section14RecordWiringNodesConsecutive
public import SymPlGH.Paper.Section14RecordEntranceRunInvForms
public import SymPlGH.Paper.Section14RecordAssemblyConcrete

/-!
# The nodes written at the entrance (Lemma 14.39 (b), at the entrance)

At the entrance the program of the strings consists of leaves and duals of leaves ("The program of the strings" in the
paragraph "How a diagram is stored"): the leaves are the string of the readout of each weight, the class wires that
cross the branch of a corner, the class wires along which two boxes are closed and the leaves of the bank wires; the
dual of a node is written when the first crossing by that node is made, and for the closings of the entrance.

`Record.EntranceLeafDuals r`: the program of `r` has no concatenation, and every dual of it is the dual of an earlier
leaf; such a dual reads, through its child, that leaf turned (`Record.EntranceLeafDuals.unfolds`). The record of the
entrance has it (`entranceWithForms_leafDuals`), and so has the record of the entrance at the matrix of the datum
(`concreteEntrance_leafDuals`, `Section14Concrete.pieces_entrance_leafDuals`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.Source SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.WireSystemRoute

/-- **The nodes of the entrance** (Lemma 14.39 (b) at the entrance): the program of `r` writes no concatenation, and
every dual of it is the dual of an earlier leaf. -/
def Record.EntranceLeafDuals (r : Record) : Prop :=
  ∀ q < r.program.length, IsCatOrDual r.program q →
    ∃ a, r.program.getD q .empty = .dual a ∧ a < q ∧ ∃ c b, r.program.getD a .empty = .letter c b

/-- **A dual of a leaf reads that leaf, turned.** -/
theorem Record.EntranceLeafDuals.unfolds {r : Record} (h : r.EntranceLeafDuals) {q : ℕ}
    (hq : q < r.program.length) (hcd : IsCatOrDual r.program q) :
    ∃ a, r.program.getD q .empty = .dual a ∧ a < q ∧ WUnfolds r.program 0 q [(a, true)] := by
  obtain ⟨a, hd, haq, c, b, hl⟩ := h q hq hcd
  exact ⟨a, hd, haq, .inr ⟨a, [(a, false)], hd, .atom a, rfl⟩⟩

/-! ## Leaves and duals of leaves from an address -/

/-- **Leaves and duals of earlier leaves, written from the address `s`.** -/
def LeafDualsFrom (s : ℕ) (ws : WordProgram) : Prop :=
  ∀ i < ws.length, (∃ a b, ws[i]? = some (.letter a b)) ∨
    ∃ j, j < i ∧ ws[i]? = some (.dual (s + j)) ∧ ∃ a b, ws[j]? = some (.letter a b)

theorem leafDualsFrom_append (s : ℕ) (A B : WordProgram) (ha : LeafDualsFrom s A)
    (hb : LeafDualsFrom (s + A.length) B) : LeafDualsFrom s (A ++ B) := by
  intro i hi
  by_cases h : i < A.length
  · rw [List.getElem?_append_left h]
    rcases ha i h with h1 | ⟨j, hj, hd, a, b, hl⟩
    · exact Or.inl h1
    · exact Or.inr ⟨j, hj, hd, a, b, by rw [List.getElem?_append_left (by omega)]; exact hl⟩
  · rw [List.getElem?_append_right (by omega)]
    rcases hb (i - A.length) (by simp at hi; omega) with h1 | ⟨j, hj, hd, a, b, hl⟩
    · exact Or.inl h1
    · refine Or.inr ⟨A.length + j, by omega, by rw [hd, Nat.add_assoc], a, b, ?_⟩
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; exact hl

theorem leafDualsFrom_siteProgram (C : EntranceCodes) (s : Bool) (w m o : ℕ) :
    LeafDualsFrom o (siteProgram C s w m o) := by
  intro i hi
  rw [length_siteProgram] at hi
  have key : ∀ j, j < nodesPerSite m → j ≠ 0 → (j ≤ m ∨ (2 * m < j ∧ j < 3 * m)) →
      ∃ a b, (siteProgram C s w m o)[j]? = some (.letter a b) := by
    intro j hj h0 h1
    rw [getElem?_siteProgram C s w m o j hj]
    unfold siteNode
    split_ifs <;> first | exact ⟨_, _, rfl⟩ | (exfalso; omega)
  rw [getElem?_siteProgram C s w m o i hi]
  unfold nodesPerSite at hi
  rcases (show i = 0 ∨ (1 ≤ i ∧ i ≤ m) ∨ (m < i ∧ i ≤ 2 * m) ∨ (2 * m < i ∧ i < 3 * m) ∨
      (0 < i ∧ 3 * m ≤ i ∧ i < 2 * m + 1 + 2 * (m - 1)) ∨ 2 * m + 1 + 2 * (m - 1) ≤ i by omega) with h | h | h | h | h | h
  · exact Or.inl ⟨w, true, by simp [siteNode, h]⟩
  · refine Or.inl ⟨C.classWire s m i, false, ?_⟩
    unfold siteNode
    split_ifs <;> first | rfl | (exfalso; omega)
  · refine Or.inr ⟨i - m, by omega, ?_, key _ (by unfold nodesPerSite; omega) (by omega) (Or.inl (by omega))⟩
    unfold siteNode
    split_ifs <;> first | rfl | (exfalso; omega)
  · refine Or.inl ⟨C.classWire s 1 1, false, ?_⟩
    unfold siteNode
    split_ifs <;> first | rfl | (exfalso; omega)
  · obtain ⟨h0, h1, h2⟩ := h
    have hm : 2 ≤ m := by omega
    have hlt : i + 1 - m < i := by omega
    have hn : i + 1 - m < nodesPerSite m := by unfold nodesPerSite; omega
    refine Or.inr ⟨i + 1 - m, hlt, ?_, key _ hn (by omega) (Or.inr ⟨by omega, by omega⟩)⟩
    unfold siteNode
    split_ifs <;> first | rfl | (exfalso; omega)
  · refine Or.inr ⟨1, by omega, ?_, key _ (by unfold nodesPerSite; omega) (by omega) (Or.inl (by omega))⟩
    unfold siteNode
    split_ifs <;> first | rfl | (exfalso; omega)

/-- **A program of leaves and duals of earlier leaves.** -/
theorem Record.entranceLeafDuals_of {r : Record} (h : LeafDualsFrom 0 r.program) : r.EntranceLeafDuals := by
  intro q hq hcd
  have eg : ∀ p, r.program.getD p .empty = (r.program[p]?).getD .empty := fun p => List.getD_eq_getElem?_getD
  rcases h q hq with ⟨a, b, hl⟩ | ⟨j, hj, hd, c, b, hl⟩
  · exfalso
    rcases hcd with ⟨u, v, hc⟩ | ⟨u, hc⟩ <;> rw [eg, hl] at hc <;> cases hc
  · refine ⟨j, by rw [eg, hd, Nat.zero_add]; rfl, hj, c, b, by rw [eg, hl]; rfl⟩

section Instance

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
variable (C : EntranceCodes) (x : Input D) (wt : PublicExteriorSite (seedGraph x) → ℕ) (K : RecordKit)
  {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (B : EntranceBoxData) (banks : List ℕ)

theorem leafDualsFrom_sites : ∀ (pre l : List (PublicExteriorSite (seedGraph x))), seedSites x = pre ++ l →
    LeafDualsFrom (pre.map fun u => nodesPerSite (halfDegree x u)).sum (l.flatMap fun v => siteProg C x wt v)
  | pre, [], _ => fun i h => by simp at h
  | pre, v :: l, h => by
    rw [List.flatMap_cons]
    refine leafDualsFrom_append _ _ _ ?_ ?_
    · rw [← siteOffset_split x h]; exact leafDualsFrom_siteProgram C _ _ _ _
    · have := leafDualsFrom_sites (pre ++ [v]) l (by rw [h]; simp)
      rw [List.map_append, List.sum_append] at this
      simpa [length_siteProgram] using this

/-- **The program of `D₀`: leaves and duals of earlier leaves.** -/
theorem entrance_leafDualsFrom : LeafDualsFrom 0 (entranceAt C x wt).program := by
  rw [entrance_program_eq]
  simpa using leafDualsFrom_sites C x wt [] (seedSites x) rfl

/-- **The record of the entrance writes no concatenation, and every dual it writes is the dual of an earlier leaf**
(Lemma 14.39 (b) at the entrance). -/
theorem entranceWithForms_leafDuals : (entranceWithForms C x wt ops B banks).EntranceLeafDuals := by
  refine Record.entranceLeafDuals_of ?_
  rw [entranceWithForms_program C x wt K ops B banks]
  refine leafDualsFrom_append 0 _ _ (entrance_leafDualsFrom C x wt) ?_
  intro i hi
  simp only [List.length_map] at hi
  exact Or.inl ⟨(K.wire banks[i]).1, (K.wire banks[i]).2, by simp [hi]⟩

end Instance

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} (Cp : FramedCyclicPresentation D period')

/-- **The record of the entrance at the matrix of the datum writes no concatenation, and every dual it writes is the
dual of an earlier leaf** (Lemma 14.39 (b) at the entrance). -/
theorem concreteEntrance_leafDuals (x : Input D) : (concreteEntrance X Cp x).EntranceLeafDuals :=
  entranceWithForms_leafDuals _ x _ _ _ _ _

variable {X Cp} in
/-- **The entrance of the pieces of Lemma 14.23 at the matrix of the datum** writes no concatenation, and every dual it
writes is the dual of an earlier leaf. -/
theorem Section14Concrete.pieces_entrance_leafDuals (S : Section14Concrete X Cp) (x : Input D) :
    (S.pieces.entrance x).EntranceLeafDuals :=
  concreteEntrance_leafDuals X Cp x

end Route

end SymPlGH.Paper.Section14Record
