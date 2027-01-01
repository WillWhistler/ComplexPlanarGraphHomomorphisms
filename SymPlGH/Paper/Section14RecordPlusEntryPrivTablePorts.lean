module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandLeafKit
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveTables
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveLeaves
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkSStrips
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkSGateLaws
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkRootKeepsKit
public import SymPlGH.Paper.Section14RecordPlusRunsChainSpansLetters

/-!
# The ports of the tables of the private expression (Section 14.10,
Lemmas 14.46 and 14.47; Lemma 14.37)

The continuation of a crossing (`tableCont`) reads the right part of the concatenation written at its source. Over a
word program extending the program of the evaluation of a covered record at the kit:

* the source `[Aᵛ] Z [A]` of a leaf table of the private expression is written by the concatenations of its port
  list, the first of which concatenates the one letter `Aᵛ` with the rest, so the letter `j` of the target continues
  the letter `j + 1` of the source (`kit_privLeafCont`);
* the source `Y [M]` of a transport table outside the island cores is the concatenation of a port with the leaf of
  the one letter `M`, so the letter `j ≥ 1` of the target continues the letter `j - 1` of the source;
* hence every unsummed letter of the target of a table of the private expression is passed or carries a turn slot
  (`kit_privTableCover`): at a transport the new current carries the slot `0` and the travelling letters are passed,
  at a strip `F L Fᵛ` the letters of `F` and `Fᵛ` carry slots and those of the leg `L` are colours, at a leaf every
  letter carries its slots, and the other tables of the island cores have colours only in their targets.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.Section14RecordKit

/-! ## The continuation at a concatenation -/

section Cont

/-- **A source written as a concatenation with a first part of one letter**: the port is read forwards and its node
concatenates two earlier nodes, the first of one letter. -/
def CatHeadOne (ws : WordProgram) (s : ℕ × Bool) : Prop :=
  s.2 = false ∧ ∃ x y : ℕ, ws.getD s.1 .empty = .cat x y ∧ x < s.1 ∧ y < s.1 ∧ (ws.word x).length = 1

/-- **At a source whose first part has one letter, the letter `j` of the target continues the letter `j + 1`**, for
`j + 2` below the length of the source. -/
theorem tableCont_of_catHeadOne {ws : WordProgram} {s : ℕ × Bool} (h : CatHeadOne ws s) {j : ℕ}
    (hj : j + 2 < (portWordAt ws s).length) : tableCont ws s (portWordAt ws s).length j = j + 1 := by
  obtain ⟨h2, x, y, hn, hx, hy, h1⟩ := h
  obtain ⟨s1, s2⟩ := s
  simp only at h2 hn hx hy
  subst h2
  have hw := word_cat_read hn hx hy
  have hlen : (portWordAt ws (s1, false)).length = 1 + (ws.word y).length := by
    simp only [portWordAt, Bool.false_eq_true, ↓reduceIte, hw, List.length_append, h1]
  unfold tableCont
  simp only [Bool.false_eq_true, ↓reduceIte, hn]
  rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega)), Nat.mod_eq_of_lt (by omega)]

/-- **At a source whose second part has one letter, the letter `j ≥ 1` of the target continues the letter
`j - 1`.** -/
theorem tableCont_of_catTailOne {ws : WordProgram} {s : ℕ × Bool} (h2 : s.2 = false) {x y : ℕ}
    (hn : ws.getD s.1 .empty = .cat x y) (h1 : (ws.word y).length = 1) {j : ℕ} (hj0 : 0 < j)
    (hj : j < (portWordAt ws s).length) : tableCont ws s (portWordAt ws s).length j = j - 1 := by
  obtain ⟨s1, s2⟩ := s
  simp only at h2 hn
  subst h2
  unfold tableCont
  simp only [Bool.false_eq_true, ↓reduceIte, hn, h1]
  rw [show j + (portWordAt ws (s1, false)).length - 1 = (j - 1) + (portWordAt ws (s1, false)).length by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

end Cont

/-! ## The first part of a written concatenation -/

section Written

/-- **The word of a port list beginning with a forward port is the concatenation of that port with the rest**: in a
program `A ++ crossNodes … ++ tail`, the node at the address of the word concatenates the port with an earlier node. -/
theorem crossNodes_head (A tail : WordProgram) (e : ℕ) (ξ : List (ℕ × Bool)) :
    ∃ y, (A ++ crossNodes id A.length ((e, false) :: ξ) ++ tail).getD (crossAddress id A.length ((e, false) :: ξ))
        .empty = .cat e y ∧ y < crossAddress id A.length ((e, false) :: ξ) := by
  have hnz := crossNodes_ne_nil id A.length ξ
  refine ⟨A.length + (crossNodes id A.length ξ).length - 1, ?_, ?_⟩
  · have haddr : crossAddress id A.length ((e, false) :: ξ) = (A ++ crossNodes id A.length ξ).length := by
      simp [crossAddress, crossNodes]
    rw [haddr]
    simp only [crossNodes, Bool.false_eq_true, ↓reduceIte, id]
    rw [← List.append_assoc, List.append_assoc, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (le_refl _), Nat.sub_self]
    rfl
  · simp only [crossAddress, crossNodes, Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_singleton]
    omega

/-- **The written words of a list of port lists** lie one after another: the word `k` is written after a prefix of
the nodes, at the address of its own port list. -/
theorem crossNodesSeq_at : ∀ (ξs : List (List (ℕ × Bool))) (n k : ℕ) (ξ : List (ℕ × Bool)), ξs[k]? = some ξ →
    ∃ pre post : WordProgram, crossNodesSeq id n ξs = pre ++ crossNodes id (n + pre.length) ξ ++ post ∧
      crossSeqAddress id n ξs k = crossAddress id (n + pre.length) ξ
  | [], _, _, _, h => by simp at h
  | ξ' :: ξs, n, 0, ξ, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      exact ⟨[], crossNodesSeq id (n + (crossNodes id n ξ').length) ξs, by simp [crossNodesSeq],
        by simp [crossSeqAddress]⟩
  | ξ' :: ξs, n, k + 1, ξ, h => by
      simp only [List.getElem?_cons_succ] at h
      obtain ⟨pre, post, h1, h2⟩ := crossNodesSeq_at ξs (n + (crossNodes id n ξ').length) k ξ h
      refine ⟨crossNodes id n ξ' ++ pre, post, ?_, ?_⟩
      · simp only [crossNodesSeq, h1, List.length_append, List.append_assoc, Nat.add_assoc]
      · simp only [crossSeqAddress, h2, List.length_append, Nat.add_assoc]

/-- **A word of a list of port lists beginning with a forward port**, written after a program `A` and followed by any
nodes, is the concatenation of that port with an earlier node. -/
theorem crossNodesSeq_head (A tail : WordProgram) (ξs : List (List (ℕ × Bool))) (k e : ℕ) (ξ : List (ℕ × Bool))
    (hk : ξs[k]? = some ((e, false) :: ξ)) :
    ∃ y, (A ++ crossNodesSeq id A.length ξs ++ tail).getD (crossSeqAddress id A.length ξs k) .empty = .cat e y ∧
      y < crossSeqAddress id A.length ξs k := by
  obtain ⟨pre, post, h1, h2⟩ := crossNodesSeq_at ξs A.length k _ hk
  obtain ⟨y, hy, hlt⟩ := crossNodes_head (A ++ pre) (post ++ tail) e ξ
  refine ⟨y, ?_, ?_⟩
  · rw [h1, h2]
    simp only [List.length_append] at hy
    simpa only [List.append_assoc] using hy
  · rw [h2]
    simpa only [List.length_append] using hlt

end Written

/-! ## The second word of a listed readout -/

section Lists

variable {n : ℕ} {S : CouponSignature n} (leafP : Letter → ℕ × Bool) (A : Letter) (Zw : ℕ → Word)
  (g₀ : GPTree) (word : ℕ → Word) (lab : ℕ → ℕ)

/-- **The second written word of a listed readout begins with the port of `Aᵛ`**: at a listed readout of a tree at the
index `k'` of its written words, the word `k' + 1` of the port lists is `[Aᵛ] Z [A]`. -/
theorem decIn_next :
    ∀ (t : GPTree) (k : ℕ), (∀ j ξ, (islandLists leafP A Zw t)[j]? = some ξ →
        (islandLists leafP A Zw g₀)[k + j]? = some ξ) →
      ∀ {k' l' : ℕ} {Z : Word}, DecIn (t.toG word lab Zw) k k' l' Z →
        ∃ ξ, (islandLists leafP A Zw g₀)[k' + 1]? = some (leafP (A.1, !A.2) :: ξ)
  | .unit, _, _, _, _, _, h => by cases h
  | .prod a b, k, hsub, k', l', Z, h => by
      cases h with
      | prodL h =>
          exact decIn_next a k (fun j ξ h => hsub j ξ (by
              simp only [islandLists]
              rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]
              exact h)) h
      | prodR h =>
          rw [GPTree.islandWords_toG] at h
          exact decIn_next b (k + a.islandWords) (fun j ξ h => by
              have h' := hsub (a.islandWords + j) ξ (by
                simp only [islandLists]
                rw [List.getElem?_append_right (by rw [length_islandLists]; omega), length_islandLists]
                simpa using h)
              rwa [← Nat.add_assoc] at h') h
  | .strip y c, k, hsub, k', l', Z, h => by
      cases h with
      | strip h =>
          exact decIn_next c (k + 3) (fun j ξ h => by
              have h' := hsub (3 + j) ξ (by
                simp only [islandLists]
                rw [List.getElem?_append_right (by simp)]
                simpa using h)
              rwa [show k + (3 + j) = k + 3 + j by omega] at h') h
  | .dec d, k, hsub, k', l', Z, h => by
      cases h
      exact ⟨wordPorts leafP (Zw d) ++ [leafP A], hsub 1 _ (by simp [islandLists])⟩

end Lists

/-! ## The labels of an island core -/

section Labels

variable {n : ℕ} {S : CouponSignature n} (I : IslandPorts S) (P : ℕ → Prop)

/-- **The tables of an enlarged recursion carry the labels of its products, strips and leaves.** -/
theorem islandBody_labels (hDp : P I.labDp) (hSl : ∀ Y, P (I.labSl Y)) (hDl : ∀ Z, P (I.labDl Z)) :
    ∀ (g : GTree) (k : ℕ) (e : CExpr S), islandBody I g k = some e → ∀ x ∈ CExpr.tableNodesT e, P x.1
  | .unit, _, _, h, _, _ => by simp [islandBody] at h
  | .prod a b, k, e, h, x, hx => by
      unfold islandBody at h
      cases ha : islandBody I a k with
      | none =>
          cases hb : islandBody I b (k + a.islandWords) with
          | none => rw [ha, hb] at h; cases h
          | some eb =>
              rw [ha, hb] at h
              cases h
              exact islandBody_labels hDp hSl hDl b _ _ hb x hx
      | some ea =>
          cases hb : islandBody I b (k + a.islandWords) with
          | none =>
              rw [ha, hb] at h
              cases h
              exact islandBody_labels hDp hSl hDl a _ _ ha x hx
          | some eb =>
              rw [ha, hb] at h
              cases h
              simp only [CExpr.tableNodesT, List.mem_append, List.mem_singleton] at hx
              rcases hx with rfl | hx | hx
              · exact hDp
              · exact islandBody_labels hDp hSl hDl a _ _ ha x hx
              · exact islandBody_labels hDp hSl hDl b _ _ hb x hx
  | .strip Y c, k, e, h, x, hx => by
      unfold islandBody at h
      cases hc : islandBody I c (k + 3) with
      | none => rw [hc] at h; cases h
      | some ec =>
          rw [hc] at h
          simp only [Option.map_some, Option.some.injEq] at h
          subst h
          simp only [CExpr.tableNodesT, List.mem_append, List.mem_singleton, List.not_mem_nil, or_false,
            false_or] at hx
          rcases hx with rfl | hx
          · exact hSl Y
          · exact islandBody_labels hDp hSl hDl c _ _ hc x hx
  | .dec l Z, k, e, h, x, hx => by
      unfold islandBody at h
      obtain ⟨d, -, rfl⟩ := Option.map_eq_some_iff.mp h
      simp [CExpr.tableNodesT, decoderExpr] at hx
      subst hx
      exact hDl Z

/-- **The tables of an island core carry the labels of its closure, its unit, its products, strips and leaves.** -/
theorem islandCore_labels (hCl : P I.labCl) (hCu : P I.labCu) (hDp : P I.labDp) (hSl : ∀ Y, P (I.labSl Y))
    (hDl : ∀ Z, P (I.labDl Z)) {pN : ℕ × Bool} {g : GTree} {J : CExpr S} (h : islandCore I pN g = some J) :
    ∀ x ∈ CExpr.tableNodesT J, P x.1 := by
  unfold islandCore at h
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
  intro x hx
  simp only [CExpr.tableNodesT, List.mem_append, List.mem_singleton] at hx
  rcases hx with rfl | rfl | hx
  · exact hCl
  · exact hCu
  · exact islandBody_labels I P hDp hSl hDl g 0 e he x hx

end Labels

/-! ## Tables and leaves -/

section Leaves

variable {n : ℕ} {S : CouponSignature n}

/-- **A table node of an expression is a leaf** at some index. -/
theorem leavesFrom_of_tableNodes : ∀ (c : CExpr S) (o₁ : ℕ) (x : ℕ × (ℕ × Bool) × (ℕ × Bool)),
    x ∈ CExpr.tableNodesT c → ∃ o, (o, CExpr.table x.1 x.2.1 x.2.2) ∈ leavesFrom c o₁
  | .table l s t, o₁, x, hx => by
      simp only [CExpr.tableNodesT, List.mem_singleton] at hx
      subst hx
      exact ⟨o₁, by simp [leavesFrom]⟩
  | .comp f g, o₁, x, hx => by
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨o, h⟩ := leavesFrom_of_tableNodes f o₁ x hx
        exact ⟨o, by simp only [leavesFrom, List.mem_append]; exact Or.inl h⟩
      · obtain ⟨o, h⟩ := leavesFrom_of_tableNodes g (o₁ + leafCount f) x hx
        exact ⟨o, by simp only [leavesFrom, List.mem_append]; exact Or.inr h⟩
  | .tensor f g, o₁, x, hx => by
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨o, h⟩ := leavesFrom_of_tableNodes f o₁ x hx
        exact ⟨o, by simp only [leavesFrom, List.mem_append]; exact Or.inl h⟩
      · obtain ⟨o, h⟩ := leavesFrom_of_tableNodes g (o₁ + leafCount f) x hx
        exact ⟨o, by simp only [leavesFrom, List.mem_append]; exact Or.inr h⟩
  | .occ _, _, _, hx | .read _, _, _, hx | .select _, _, _, hx | .identity _, _, _, hx | .cup _, _, _, hx
  | .cap _, _, _, hx => by simp [CExpr.tableNodesT] at hx

/-- **A table leaf of an expression is a table node.** -/
theorem tableNodes_of_leavesFrom : ∀ (c : CExpr S) (o₁ o l : ℕ) (s t : ℕ × Bool),
    (o, CExpr.table l s t) ∈ leavesFrom c o₁ → (l, s, t) ∈ CExpr.tableNodesT c
  | .comp f g, o₁, o, l, s, t, h => by
      simp only [leavesFrom, List.mem_append] at h
      rcases h with h | h
      · exact List.mem_append_left _ (tableNodes_of_leavesFrom f _ _ _ _ _ h)
      · exact List.mem_append_right _ (tableNodes_of_leavesFrom g _ _ _ _ _ h)
  | .tensor f g, o₁, o, l, s, t, h => by
      simp only [leavesFrom, List.mem_append] at h
      rcases h with h | h
      · exact List.mem_append_left _ (tableNodes_of_leavesFrom f _ _ _ _ _ h)
      · exact List.mem_append_right _ (tableNodes_of_leavesFrom g _ _ _ _ _ h)
  | .table l' s' t', o₁, o, l, s, t, h => by
      simp only [leavesFrom, List.mem_singleton, Prod.mk.injEq, CExpr.table.injEq] at h
      obtain ⟨-, rfl, rfl, rfl⟩ := h
      simp [CExpr.tableNodesT]
  | .occ _, _, _, _, _, _, h | .read _, _, _, _, _, _, h | .select _, _, _, _, _, _, h
  | .identity _, _, _, _, _, _, h | .cup _, _, _, _, _, _, h | .cap _, _, _, _, _, _, h => by
      simp [leavesFrom] at h

/-- **A table node of an expression with its leaves outside the island cores is a leaf outside the cores or a table
node of an island core.** -/
theorem tableNodes_leavesOut {island : CExpr S → Bool} {Lf Core : CExpr S → Prop} :
    ∀ (c : CExpr S), LeavesOut island Lf Core c → ∀ x ∈ CExpr.tableNodesT c,
      Lf (.table x.1 x.2.1 x.2.2) ∨ ∃ J, island J = true ∧ Core J ∧ x ∈ CExpr.tableNodesT J
  | .comp f g, h, x, hx => by
      rcases h with ⟨hi, hc⟩ | ⟨hf, hg⟩
      · exact Or.inr ⟨_, hi, hc, hx⟩
      · rcases List.mem_append.mp hx with hx | hx
        · exact tableNodes_leavesOut f hf x hx
        · exact tableNodes_leavesOut g hg x hx
  | .tensor f g, h, x, hx => by
      rcases List.mem_append.mp hx with hx | hx
      · exact tableNodes_leavesOut f h.1 x hx
      · exact tableNodes_leavesOut g h.2 x hx
  | .table l s t, h, x, hx => by
      simp only [CExpr.tableNodesT, List.mem_singleton] at hx
      subst hx
      exact Or.inl h
  | .occ _, _, _, hx | .read _, _, _, hx | .select _, _, _, hx | .identity _, _, _, hx | .cup _, _, _, hx
  | .cap _, _, _, hx => by simp [CExpr.tableNodesT] at hx

end Leaves

/-! ## The kit -/

section Kit

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (B : KitBlocks X) (V : KitBanks B) (K : RecordKit)

set_option hygiene false in
local notation "𝐂𝐚𝐭" => plusCatalogue X B V
set_option hygiene false in
local notation "𝐄𝐯" => kitEvalData X B V
set_option hygiene false in
local notation "𝐑" => routeTyping X
set_option hygiene false in
local notation "𝐱" => kitExtra X B V
set_option hygiene false in
local notation "𝕋" => routeTable X (routeTyping X)
set_option hygiene false in
local notation "𝐤" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel
set_option hygiene false in
local notation "𝐡𝐝₀" => (plusCore X (routeTyping X) (kitExtra X B V)).lo_dual_datum
  (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K)
set_option hygiene false in
/-- The evaluation expression of the record. -/
local notation "𝐜𝐄" => (Record.evalWithG 𝐂𝐚𝐭 𝐄𝐯 K ((𝐂𝐚𝐭).stdLegS r.program sel starts) r).2

/-- **The transport tables outside the island cores of the evaluation expression**: read from a port of old letters
before the duals and a bank current `M`, at the concatenation of the port with the leaf of `M`. -/
def kitTransTL (r : Record) (g : CExpr (plusRD X 𝐑 𝐱).signature) : Prop :=
  ∃ (a : ℕ × Bool) (M : ℕ) (N : Letter), (𝐂𝐚𝐭).PortOK r.program a ∧ (𝐂𝐚𝐭).bank M ∧
    g = .table (𝐂𝐚𝐭).transLabel ((𝐂𝐚𝐭).transAddr r.program a.1 a.2 (M, false) true, false)
      ((𝐂𝐚𝐭).transAddr r.program a.1 a.2 N false, false)

/-- **The tables of an island core of the evaluation expression at the kit**: none at the transport label, and the
source of every leaf table a concatenation with a first part of one letter. -/
def KitCorePorts (ws' : WordProgram) (J : CExpr (plusRD X 𝐑 𝐱).signature) : Prop :=
  ∀ x ∈ CExpr.tableNodesT J, x.1 ≠ plusTrLabel X 𝐑 ∧ (coreLeafL 𝐤 x.1 = true → CatHeadOne ws' x.2.1)

/-- **The evaluation expression at the kit has its tables outside the island cores at the transports and its island
cores with the ports of `KitCorePorts`.** -/
theorem kit_portsLeavesOut (r : Record) (hcov : r.Covered 𝐂𝐚𝐭 K) (hold : PlusCatalogue.OldWords 𝐂𝐚𝐭 r.program)
    (hin : ∀ j l, r.exprLegs K j = some l → ∀ it ∈ l.1 ++ l.2, it.InProgram r.program)
    (sel starts : ℕ → ℕ → ℕ → Bool) (ws' : WordProgram) (hws : ∃ m, ws' = Record.evalProgram 𝐂𝐚𝐭 𝐄𝐯 K r ++ m) :
    LeavesOut (fun _ => true)
      (privOutLeaf 𝐂𝐚𝐭 ws' (routeRail X) (kitTransTL X B V r) (couponArity (plusRD X 𝐑 𝐱).signature))
      (KitCorePorts X B V ws') 𝐜𝐄 := by
  have hpre := kit_portWord_pre X B V K r ws' hws
  have hCu : ∀ s, (𝐤) ((𝐄𝐯).labCu s) = some (.cu s) := fun s => by
    show (𝐤) (coreLabel (𝕋) (𝕋).islandLabel (.cu s)) = some (.cu s)
    exact routeCoreOf_coreLabel (routeCoreNodup X (routeTyping X)) (by cases s <;> simp [coreKinds])
  have hDp : ∀ s, (𝐤) ((𝐄𝐯).labDp s) = some (.dp s) := fun s => by
    show (𝐤) (coreLabel (𝕋) (𝕋).islandLabel (.dp s)) = some (.dp s)
    exact routeCoreOf_coreLabel (routeCoreNodup X (routeTyping X)) (by cases s <;> simp [coreKinds])
  have hSl : ∀ s, (𝐤) ((𝐄𝐯).labSl s) = some (.sl s) := fun s => by
    show (𝐤) (coreLabel (𝕋) (𝕋).islandLabel (.sl s)) = some (.sl s)
    exact routeCoreOf_coreLabel (routeCoreNodup X (routeTyping X)) (by cases s <;> simp [coreKinds])
  have hDl : ∀ s, (𝐤) ((𝐄𝐯).labDl s) = some (.dl s) := fun s => by
    show (𝐤) (coreLabel (𝕋) (𝕋).islandLabel (.dl s)) = some (.dl s)
    exact routeCoreOf_coreLabel (routeCoreNodup X (routeTyping X)) (by cases s <;> simp [coreKinds])
  refine leavesOut_privOutMem 𝐄𝐯 K r hcov ws' hpre (routeRail X) (routeRail_oldName X B V) hold (kitWiresOld X B V)
    hin (kitTransTL X B V r) (fun a M N ha hM => ⟨a, M, N, ha, hM, rfl⟩) _ (one_le_couponArity_kit X B V)
    (kit_fixed_le X B V r.program) sel starts (fun i t w sg core hi hsg hc => ⟨?_, ?_⟩)
  · rfl
  · have hb := kitDetached_bank X B V K r hcov (List.mem_of_getElem? hi) hsg
    have hClk := kitCloseLabel_coreOf X B V sg.1 hb
    have hcol : (𝐂𝐚𝐭).colourLetter sg.1 false ∈ (𝐂𝐚𝐭).letters := by
      have : (𝐂𝐚𝐭).colourLetter sg.1 false = (𝐂𝐚𝐭).colour sg.1 := by simp [PlusCatalogue.colourLetter]
      rw [this]; exact ((𝐂𝐚𝐭).colour_mem sg.1).1
    have hV := (𝐂𝐚𝐭).letters_dual _ hcol
    have hlab := islandCore_labels _ (fun l => l ≠ plusTrLabel X 𝐑) (ne_plusTrLabel_of_coreOf X hClk)
      (ne_plusTrLabel_of_coreOf X (hCu sg.1)) (ne_plusTrLabel_of_coreOf X (hDp sg.1))
      (fun _ => ne_plusTrLabel_of_coreOf X (hSl sg.1)) (fun _ => ne_plusTrLabel_of_coreOf X (hDl sg.1)) hc
    intro x hx
    refine ⟨hlab x hx, fun hl => ?_⟩
    obtain ⟨o, hxo⟩ := leavesFrom_of_tableNodes core 0 x hx
    obtain ⟨Zw, k', l', kd, o₀, i₀, vb₀, -, -, -, -, hs, -, hdi⟩ := islandCore_decLeaf _ (coreLeafL 𝐤)
      (by show coreLeafL 𝐤 ((𝐄𝐯).labDp sg.1) = false; unfold coreLeafL; rw [hDp])
      (fun _ => by show coreLeafL 𝐤 ((𝐄𝐯).labSl sg.1) = false; unfold coreLeafL; rw [hSl])
      (by show coreLeafL 𝐤 (kitCloseLabel X B V sg.1 sg.2.1) = false; unfold coreLeafL; rw [hClk])
      (by show coreLeafL 𝐤 ((𝐄𝐯).labCu sg.1) = false; unfold coreLeafL; rw [hCu]) hc 0 hxo hl
    obtain ⟨ξ, hξ⟩ := decIn_next ((𝐄𝐯).leafP r.program) ((𝐂𝐚𝐭).colourLetter sg.1 false) ((𝐄𝐯).decZ sg.1) sg.2.2
      ((𝐂𝐚𝐭).plusProgram r.program).word ((𝐄𝐯).decL sg.1) sg.2.2 0 (fun j ξ h => by simpa using h) hdi
    set Av : Letter := (((𝐂𝐚𝐭).colourLetter sg.1 false).1, !((𝐂𝐚𝐭).colourLetter sg.1 false).2) with hAv
    set PL := islandPortLists ((𝐄𝐯).leafP r.program) ((𝐂𝐚𝐭).colourLetter sg.1 false) ((𝐄𝐯).decZ sg.1) sg.2.2
      with hPLdef
    have hPL' : PL[3 + (k' + 1)]? = some ((𝐄𝐯).leafP r.program Av :: ξ) := by
      rw [hPLdef]
      unfold islandPortLists
      rw [List.getElem?_append_right (by simp)]
      simpa using hξ
    have hPL : PL[3 + (k' + 1)]? = some (((𝐂𝐚𝐭).leafAddr r.program Av, false) :: ξ) := hPL'
    have hlt : i < r.exprs.length := (List.getElem?_eq_some_iff.mp hi).1
    have hgetD : r.exprs.getD i (.cup 0) = .detached t w := by
      rw [List.getD_eq_getElem?_getD, hi]; rfl
    obtain ⟨mm, hmm⟩ := evalProgram_at_detached 𝐂𝐚𝐭 𝐄𝐯 K r hlt hgetD hsg
    obtain ⟨m, rfl⟩ := hws
    set Aev := evalWords 𝐂𝐚𝐭 𝐄𝐯 K r.program ((𝐂𝐚𝐭).plusProgram r.program) (r.exprs.take i) with hAev
    have hbase : evalBase 𝐂𝐚𝐭 𝐄𝐯 K r i = Aev.length := rfl
    obtain ⟨y, hy, hylt⟩ := crossNodesSeq_head Aev (mm ++ m) PL (3 + (k' + 1)) _ ξ hPL
    obtain ⟨m₀, hm₀⟩ := evalWords_prefix 𝐂𝐚𝐭 𝐄𝐯 K r.program ((𝐂𝐚𝐭).plusProgram r.program) (r.exprs.take i)
    have hPlen : ((𝐂𝐚𝐭).plusProgram r.program).length ≤ Aev.length := by
      rw [hAev, hm₀, List.length_append]; omega
    have hk : 3 + (k' + 1) < PL.length := (List.getElem?_eq_some_iff.mp hPL).1
    have hge := (crossSeqAddress_lt id Aev.length PL _ hk).1
    have heL := leafAddr_lt_len X B V r.program hV
    rw [hs]
    refine ⟨rfl, (𝐂𝐚𝐭).leafAddr r.program Av, y, ?_, ?_, ?_, ?_⟩
    · show (Record.evalProgram 𝐂𝐚𝐭 𝐄𝐯 K r ++ m).getD (crossSeqAddress id (evalBase 𝐂𝐚𝐭 𝐄𝐯 K r i) PL (3 + (k' + 1)))
        .empty = _
      rw [hmm, hbase, ← hy, List.append_assoc (Aev ++ _)]
    · show _ < crossSeqAddress id (evalBase 𝐂𝐚𝐭 𝐄𝐯 K r i) PL (3 + (k' + 1))
      rw [hbase]; omega
    · show _ < crossSeqAddress id (evalBase 𝐂𝐚𝐭 𝐄𝐯 K r i) PL (3 + (k' + 1))
      rw [hbase]; exact hylt
    · rw [kit_word_pre X B V K r _ ⟨m, rfl⟩ _ heL, (𝐂𝐚𝐭).word_leafAddr r.program _ hV]
      rfl

set_option hygiene false in
local notation "𝐗" => datumExpansionAt (plusLo X (routeTyping X) (kitExtra X B V)) (𝐡𝐝₀) rail (plusIslandTableI X B V)

/-- **The letters `j` of the target of a leaf table of the private expression continue the letters `j + 1` of its
source** (Lemma 14.37), over a word program extending the program of the evaluation of a covered record at the kit
on which the private expression has its expansion: the source `[Aᵛ] Z [A]` is written as the concatenation of the
one letter `Aᵛ` with `Z [A]`. -/
theorem kit_privLeafCont (r : Record) (hcov : r.Covered 𝐂𝐚𝐭 K) (hold : PlusCatalogue.OldWords 𝐂𝐚𝐭 r.program)
    (hin : ∀ j l, r.exprLegs K j = some l → ∀ it ∈ l.1 ++ l.2, it.InProgram r.program)
    (sel starts : ℕ → ℕ → ℕ → Bool) (ws' : WordProgram) (hws : ∃ m, ws' = Record.evalProgram 𝐂𝐚𝐭 𝐄𝐯 K r ++ m)
    (rail : Letter → Bool) {E : Σ u v, OExpr (plusRD X 𝐑 𝐱).signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars (𝐗) ws' 𝐜𝐄 = some (E, ps)) :
    ∀ x ∈ CExpr.tableNodesT 𝐜𝐄, coreLeafL 𝐤 x.1 = true → ∀ j < (portWordAt ws' x.2.2).length,
      tableCont ws' x.2.1 (portWordAt ws' x.2.1).length j = j + 1 := by
  intro x hx hl j hj
  have hLO := kit_portsLeavesOut X B V K r hcov hold hin sel starts ws' hws
  rcases tableNodes_leavesOut _ hLO x hx with hL | ⟨J, -, hJ, hxJ⟩
  · have h1 := (hL.1 _ _ _ rfl).1
    rw [h1, plusCatalogue_transLabel, coreLeafL_trLabel] at hl
    exact absurd hl Bool.false_ne_true
  · obtain ⟨sh, hsh⟩ := exists_dl_of_coreLeafL hl
    obtain ⟨e, he⟩ := tableNode_entry hE x hx
    have hsrc := plusIslandTableI_leaf_source hsh (show plusIslandTableI X B V x.1 (portWordAt ws' x.2.1)
      (portWordAt ws' x.2.2) = some e from he)
    have hlen : (portWordAt ws' x.2.1).length = (portWordAt ws' x.2.2).length + 2 := by rw [hsrc]; simp
    exact tableCont_of_catHeadOne ((hJ x hxJ).2 hl) (by omega)

/-- **The leaf tables of the private expression at the kit continue the letters of their targets from the letters
after them in their sources**, at their leaves. -/
theorem kit_privLeafCont_leaf (r : Record) (hcov : r.Covered 𝐂𝐚𝐭 K) (hold : PlusCatalogue.OldWords 𝐂𝐚𝐭 r.program)
    (hin : ∀ j l, r.exprLegs K j = some l → ∀ it ∈ l.1 ++ l.2, it.InProgram r.program)
    (sel starts : ℕ → ℕ → ℕ → Bool) (ws' : WordProgram) (hws : ∃ m, ws' = Record.evalProgram 𝐂𝐚𝐭 𝐄𝐯 K r ++ m)
    (rail : Letter → Bool) {E : Σ u v, OExpr (plusRD X 𝐑 𝐱).signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars (𝐗) ws' 𝐜𝐄 = some (E, ps)) {o l : ℕ} {s t : ℕ × Bool}
    (he : (o, CExpr.table l s t) ∈ leavesFrom 𝐜𝐄 0) (hl : coreLeafL 𝐤 l = true) :
    ∀ j < (portWordAt ws' t).length, tableCont ws' s (portWordAt ws' s).length j = j + 1 :=
  kit_privLeafCont X B V K r hcov hold hin sel starts ws' hws rail hE (l, s, t)
    (tableNodes_of_leavesFrom _ _ _ _ _ _ he) hl

/-- The letters of a word of colours are summed. -/
theorem plusSm_getElem_of_summed {v : Word} (hv : ∀ y ∈ v, plusSm X 𝐑 𝐱 (plusLo X 𝐑 𝐱 y) = true) {j : ℕ}
    (hj : j < (v.map (plusLo X 𝐑 𝐱)).length) : plusSm X 𝐑 𝐱 ((v.map (plusLo X 𝐑 𝐱))[j]) = true := by
  rw [List.getElem_map]
  exact hv _ (List.getElem_mem _)

/-- The letters of the enlarged leg are colours. -/
theorem plusSm_enlargedLeg (s : Bool) : ∀ y ∈ enlargedLegWord ((𝕋).L.strand s), plusSm X 𝐑 𝐱 (plusLo X 𝐑 𝐱 y) = true := by
  intro y hy
  simp only [enlargedLegWord, List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl <;> exact plusSm_strandKit X B V _ _

/-- **Every unsummed letter of the target of a table of the private expression is passed or carries a turn slot**
(Lemma 14.37), over a word program extending the program of the evaluation of a covered record at the kit on which
the private expression has its expansion: at a transport the new current carries the slot `0` and the letter
`j ≥ 1` continues the letter `j - 1` of the source `Y [M]`; at a strip `F L Fᵛ` the letters of `F` and `Fᵛ` carry
turn slots and those of `L` are colours; at a leaf every letter carries its slots; the other tables of the island
cores have colours only in their targets. -/
theorem kit_privTableCover (r : Record) (hcov : r.Covered 𝐂𝐚𝐭 K) (hold : PlusCatalogue.OldWords 𝐂𝐚𝐭 r.program)
    (hin : ∀ j l, r.exprLegs K j = some l → ∀ it ∈ l.1 ++ l.2, it.InProgram r.program)
    (sel starts : ℕ → ℕ → ℕ → Bool) (ws' : WordProgram) (hws : ∃ m, ws' = Record.evalProgram 𝐂𝐚𝐭 𝐄𝐯 K r ++ m)
    (rail : Letter → Bool) {E : Σ u v, OExpr (plusRD X 𝐑 𝐱).signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars (𝐗) ws' 𝐜𝐄 = some (E, ps)) :
    ∀ x ∈ CExpr.tableNodesT 𝐜𝐄, ∀ j (hj : j < ((portWordAt ws' x.2.2).map (𝐗).letterOf).length),
      plusSm X 𝐑 𝐱 (((portWordAt ws' x.2.2).map (𝐗).letterOf)[j]) = false →
        privPasses X 𝐑 (coreLeafL 𝐤) ws' x.1 x.2.1 x.2.2 j ∨
          ∃ p ∈ privTabTurns (plusTrLabel X 𝐑) (coreStripL 𝐤) (coreLeafL 𝐤) ws' x.1 x.2.1 x.2.2, p.1 = j := by
  rintro ⟨l, s, t⟩ hx j hj hsm
  simp only at hj hsm ⊢
  have hjt : j < (portWordAt ws' t).length := by simpa using hj
  have hLO := kit_portsLeavesOut X B V K r hcov hold hin sel starts ws' hws
  obtain ⟨e, he⟩ : ∃ e : OExpr (plusRD X 𝐑 𝐱).signature ((portWordAt ws' s).map (plusLo X 𝐑 𝐱))
      ((portWordAt ws' t).map (plusLo X 𝐑 𝐱)), (𝐗).table l (portWordAt ws' s) (portWordAt ws' t) = some e :=
    tableNode_entry hE _ hx
  have hsum : ∀ v : Word, portWordAt ws' t = v → (∀ y ∈ v, plusSm X 𝐑 𝐱 (plusLo X 𝐑 𝐱 y) = true) → False := by
    intro v hv hall
    have h1 := plusSm_getElem_of_summed X B V (v := portWordAt ws' t) (hv ▸ hall) hj
    exact Bool.false_ne_true (hsm.symm.trans h1)
  by_cases hl : l = plusTrLabel X 𝐑
  · subst hl
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · refine Or.inr ⟨(0, 0), ?_, rfl⟩
      unfold privTabTurns
      rw [if_pos rfl]
      exact List.mem_singleton_self _
    refine Or.inl (Or.inl ⟨rfl, hj0, ?_⟩)
    rcases tableNodes_leavesOut _ hLO _ hx with hL | ⟨J, -, hJ, hxJ⟩
    · obtain ⟨a, M, N, ha, hM, heq⟩ := (hL.1 _ _ _ rfl).2
      injection heq with hl' hs ht'
      simp only at hs
      have hMl : (M, false) ∈ (𝐂𝐚𝐭).letters := mem_nameLetters.mpr (bank_name X (routeTyping X) hM)
      have he' : (plusX X 𝐑 𝐱).table (plusTrLabel X 𝐑) (portWordAt ws' s) (portWordAt ws' t) = some e := by
        rw [← privTable_tr (X := X) (R := 𝐑) (ex := 𝐱) (rail := rail) (isl := kitIslandTableI X B V)]
        exact he
      obtain ⟨Y, N', hsY, htY, -⟩ := plusEntry_typed X 𝐑 𝐱 ws' he' 1
        (plusTableT_untwistedT X 𝐑 𝐱 (plusTrLabel X 𝐑) _ _ e he')
      have hlen : (portWordAt ws' t).length = (portWordAt ws' s).length := by rw [hsY, htY]; simp
      obtain ⟨m, rfl⟩ := hws
      obtain ⟨m', hm'⟩ := evalProgram_eq_append 𝐂𝐚𝐭 𝐄𝐯 K r
      have hlt := PlusCatalogue.transAddr_lt ha.1 a.2 hMl true (Cat := 𝐂𝐚𝐭) (ws := r.program)
      have hnode := PlusCatalogue.getElem?_transAddr 𝐂𝐚𝐭 r.program a.1 ha.1 a.2 (M, false) hMl true
      simp only [↓reduceIte] at hnode
      have hn : (Record.evalProgram 𝐂𝐚𝐭 𝐄𝐯 K r ++ m).getD s.1 .empty =
          .cat ((𝐂𝐚𝐭).portNode r.program a.1 a.2) ((𝐂𝐚𝐭).leafAddr r.program (M, false)) := by
        rw [hs, hm', List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt, hnode]
        rfl
      have hw1 : ((Record.evalProgram 𝐂𝐚𝐭 𝐄𝐯 K r ++ m).word ((𝐂𝐚𝐭).leafAddr r.program (M, false))).length = 1 := by
        rw [kit_word_pre X B V K r _ ⟨m, rfl⟩ _ (leafAddr_lt_len X B V r.program hMl),
          (𝐂𝐚𝐭).word_leafAddr r.program _ hMl]
        rfl
      exact tableCont_of_catTailOne (by rw [hs]) hn hw1 hj0 (by omega)
    · exact absurd rfl (hJ _ hxJ).1
  · have he' : kitIslandTableI X B V l (portWordAt ws' s) (portWordAt ws' t) = some e := by
      rw [← plusEvalTableT_ne X 𝐑 𝐱 (kitIslandTableI X B V) hl]
      exact he
    rcases kitIslandTableI_cases X B V he' with ⟨sd, b, -, -, huv⟩ | ⟨k, e₀, hk, hncl, hke, -⟩
    · exact (hsum _ (Prod.mk.inj huv).2 (fun y hy => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl <;> exact decide_eq_true ⟨sd, _, rfl⟩)).elim
    · cases k with
      | cl sd ch => exact absurd rfl (hncl sd ch)
      | cu sd =>
          simp only [kitCoreAt, RouteCoupons.coreAt] at hke
          split_ifs at hke with h1
          exact (hsum _ h1.2 (plusSm_enlargedLeg X B V sd)).elim
      | dp sd =>
          simp only [kitCoreAt, RouteCoupons.coreAt] at hke
          split_ifs at hke with h1
          exact (hsum _ h1.2 (fun y hy => by
            rcases List.mem_append.mp hy with hy | hy <;> exact plusSm_enlargedLeg X B V sd y hy)).elim
      | sl sd =>
          have hst : coreStripL 𝐤 l = true := by unfold coreStripL; rw [hk]
          obtain ⟨hu, hv⟩ := plusIslandTableI_stripShape X B V hk (show plusIslandTableI X B V l
            (portWordAt ws' s) (portWordAt ws' t) = some e from he)
          set F := RouteCoupons.farWordOf (portWordAt ws' t) with hF
          have hs3 : (portWordAt ws' s).length = 3 := by rw [hu]; rfl
          have htl : (portWordAt ws' t).length = 2 * F.length + 3 := by
            have := congrArg List.length hv
            simp only [List.length_append, enlargedLegWord, List.length_cons, List.length_nil,
              WordNode.dualWord, List.length_map, List.length_reverse] at this
            omega
          have hm : ((portWordAt ws' t).length - 3) / 2 = F.length := by omega
          have hT : privTabTurns (plusTrLabel X 𝐑) (coreStripL 𝐤) (coreLeafL 𝐤) ws' l s t =
              privStripTurns ws' s t := by
            unfold privTabTurns; rw [if_neg hl, if_pos hst]
          rw [hT]
          unfold privStripTurns
          simp only [hs3, hm]
          by_cases h1 : j < F.length
          · exact Or.inr ⟨(j, j), by simp [h1], rfl⟩
          by_cases h2 : j < F.length + 3
          · exfalso
            have hmem : (portWordAt ws' t)[j]'hjt ∈ enlargedLegWord ((𝕋).L.strand sd) := by
              have hg : (portWordAt ws' t)[j]'hjt =
                  (F ++ (enlargedLegWord ((𝕋).L.strand sd) ++ WordNode.dualWord F))[j]'(by
                    rw [← hv]; exact hjt) := by
                congr 1
              rw [hg, List.getElem_append_right (by omega), List.getElem_append_left (by
                simp [enlargedLegWord]; omega)]
              exact List.getElem_mem _
            have h3 := plusSm_enlargedLeg X B V sd _ hmem
            rw [show ((portWordAt ws' t).map (𝐗).letterOf)[j] = plusLo X 𝐑 𝐱 ((portWordAt ws' t)[j]'hjt) from
              List.getElem_map _] at hsm
            rw [hsm] at h3
            exact Bool.false_ne_true h3
          · refine Or.inr ⟨(F.length + 3 + (j - F.length - 3), F.length + (j - F.length - 3)), ?_, by simp; omega⟩
            simp only [List.mem_append, List.mem_map, List.mem_range]
            exact Or.inr (Or.inl ⟨j - F.length - 3, by omega, rfl⟩)
      | dl sd =>
          have hlf : coreLeafL 𝐤 l = true := by unfold coreLeafL; rw [hk]
          refine Or.inr ⟨(j, 4 * j), ?_, rfl⟩
          unfold privTabTurns
          rw [if_neg hl, if_neg (by unfold coreStripL; rw [hk]; exact Bool.false_ne_true), if_pos hlf]
          simp only [privLeafTurns, List.mem_flatMap, List.mem_map, List.mem_range]
          exact ⟨j, hjt, 0, by omega, by simp⟩

/-- **Every unsummed letter of the target of a leaf of the private expression at the kit is passed or carries a
turn slot**, at its leaves. -/
theorem kit_privTableCover_leaf (r : Record) (hcov : r.Covered 𝐂𝐚𝐭 K)
    (hold : PlusCatalogue.OldWords 𝐂𝐚𝐭 r.program)
    (hin : ∀ j l, r.exprLegs K j = some l → ∀ it ∈ l.1 ++ l.2, it.InProgram r.program)
    (sel starts : ℕ → ℕ → ℕ → Bool) (ws' : WordProgram) (hws : ∃ m, ws' = Record.evalProgram 𝐂𝐚𝐭 𝐄𝐯 K r ++ m)
    (rail : Letter → Bool) {E : Σ u v, OExpr (plusRD X 𝐑 𝐱).signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars (𝐗) ws' 𝐜𝐄 = some (E, ps)) {o l : ℕ} {s t : ℕ × Bool}
    (he : (o, CExpr.table l s t) ∈ leavesFrom 𝐜𝐄 0) :
    ∀ j (hj : j < ((portWordAt ws' t).map (𝐗).letterOf).length),
      plusSm X 𝐑 𝐱 (((portWordAt ws' t).map (𝐗).letterOf)[j]) = false →
        privPasses X 𝐑 (coreLeafL 𝐤) ws' l s t j ∨
          ∃ p ∈ privTabTurns (plusTrLabel X 𝐑) (coreStripL 𝐤) (coreLeafL 𝐤) ws' l s t, p.1 = j :=
  kit_privTableCover X B V K r hcov hold hin sel starts ws' hws rail hE (l, s, t)
    (tableNodes_of_leavesFrom _ _ _ _ _ _ he)

end Kit

end SymPlGH.Paper.Section14Record
