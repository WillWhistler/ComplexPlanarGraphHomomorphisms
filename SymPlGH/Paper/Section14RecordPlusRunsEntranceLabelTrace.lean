module

public import SymPlGH.Paper.Section14RecordPlusRunsEntranceLabelJoins
public import SymPlGH.Paper.Section14RecordPlusRunsMoveNormFlat
public import SymPlGH.Paper.Section14RecordEntranceRunInvForms
public import SymPlGH.Paper.Section14RecordPlusDecoRunTrace

/-!
# The leaf letters as the labels of the letters of the diagram of the entrance

The labels of the letters of the diagram of the entrance are leaf letters: a letter of a port reads the leaf letter of
its node traced down the program (`tracePL`), a marker the leaf letter of its leg (`legMk`). For these labels the ports
are symmetric under duals, a node and its dual carry the labels of a cap (`row_dual`, `capLabels_dual`), the codes of
the legs of the boxes carry the labels of their words (`mkBox_trace`), and each sector of the entrance reads the labels
of the ports of its items (`slot_trace`): every crossing of the entrance is an inverse passage, the near side reading
the string of the node and the far side its dual.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.Source SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P)

/-- **The label of a letter of a port**: the leaf letter of its node, read backwards on a dual port. -/
def tracePL (ws : WordProgram) : ℕ × Bool → ℕ → Option (ℕ × ℕ) :=
  symPortLab (Cat.plusProgram ws) (traceN Cat ws)

/-- **The label of a marker**: the leaf letter of its leg. -/
def legMk (r : Record) (l : ℕ) : Option (ℕ × ℕ) :=
  Record.legLeaf Cat r (legOfCode l).1 (legOfCode l).2.1 (legOfCode l).2.2

variable {Cat}

theorem lt_of_word_ne {ws : WordProgram} {q : ℕ} (h : ws.word q ≠ []) : q < ws.length := by
  by_contra hq
  apply h
  unfold WordProgram.word WordProgram.reads
  rw [List.getD_eq_default _ _ (by rw [WordProgram.length_readsFrom]; simp; omega)]

/-- **The flattened addresses of distinct nodes are distinct.** -/
theorem flatAddr_inj (hF : Cat.FlatCat) {ws : WordProgram} (hb : Backward ws) :
    ∀ i < ws.length, ∀ j < ws.length, Cat.flatAddr ws i = Cat.flatAddr ws j → i = j := by
  intro i hi j hj h
  rcases lt_trichotomy i j with hl | rfl | hl
  · have := (hF ws hb i hi j hj).2.2 hl; omega
  · rfl
  · have := (hF ws hb j hj i hi).2.2 hl; omega

theorem dualSymm_trace (ws : WordProgram) : DualSymm (Cat.plusProgram ws) (tracePL Cat ws) :=
  dualSymm_symPortLab _ _

section Dual

variable {ws : WordProgram} (hinj : ∀ i < ws.length, ∀ j < ws.length, Cat.flatAddr ws i = Cat.flatAddr ws j → i = j)
include hinj

/-- **The port of a dual node reads the labels of the opposite port of its node.** -/
theorem row_dual {q qd : ℕ} (hq : q < qd) (hqd : qd < ws.length) (hd : ws.getD qd .empty = .dual q) (b : Bool) :
    portLetters (tracePL Cat ws) (Cat.plusProgram ws) [(Cat.flatAddr ws qd, b)] =
      portLetters (tracePL Cat ws) (Cat.plusProgram ws) [(Cat.flatAddr ws q, !b)] := by
  have hql : q < ws.length := by omega
  have hd' : ws[qd] = .dual q := by rw [List.getD_eq_getElem _ _ hqd] at hd; exact hd
  have hw : ws.word qd = WordNode.dualWord (ws.word q) := efWord_dual ws qd hqd q hq hd'
  have hLd : ∀ b', (portWordAt (Cat.plusProgram ws) (Cat.flatAddr ws qd, b')).length = Cat.flatLen ws q := by
    intro b'
    rw [length_portWordAt_flatAddr hqd, hw, length_flatW_dualWord]; rfl
  have hL : ∀ b', (portWordAt (Cat.plusProgram ws) (Cat.flatAddr ws q, b')).length = Cat.flatLen ws q :=
    fun b' => length_portWordAt_flatAddr hql b'
  have htd : ∀ j, Cat.traceLeaf ws (qd + 1) qd j = Cat.traceLeaf ws (q + 1) q (Cat.flatLen ws q - 1 - j) := by
    intro j
    rw [PlusCatalogue.traceLeaf, hd]
    simp only [if_pos hq]
    exact traceLeaf_fuel Cat ws q qd (by omega) _
  rw [portLetters_single, portLetters_single, hLd, hL]
  apply List.map_congr_left
  intro j hj
  have hj' := List.mem_range.mp hj
  cases b
  · simp only [tracePL, symPortLab, Bool.not_false, Bool.false_eq_true, if_false, if_true, hL]
    rw [traceN_flatAddr hinj hqd, traceN_flatAddr hinj hql, htd]
  · simp only [tracePL, symPortLab, Bool.not_true, Bool.false_eq_true, if_false, if_true, hLd]
    rw [traceN_flatAddr hinj hqd, traceN_flatAddr hinj hql, htd]
    congr 1; omega

/-- **A node and its dual carry the labels of the cap of the node.** -/
theorem capLabels_dual {q qd : ℕ} (hq : q < qd) (hqd : qd < ws.length) (hd : ws.getD qd .empty = .dual q) :
    portLetters (tracePL Cat ws) (Cat.plusProgram ws) (Cat.ports ws [Item.node q false, Item.node qd false]) =
      capLabels (Cat.plusProgram ws) (tracePL Cat ws) (Cat.flatAddr ws q, true) := by
  have e : Cat.ports ws [Item.node q false, Item.node qd false] =
      [(Cat.flatAddr ws q, false)] ++ [(Cat.flatAddr ws qd, false)] := by
    simp [PlusCatalogue.ports, PlusCatalogue.itemPorts]
  rw [e, portLetters_append, row_dual hinj hq hqd hd, portLetters_single, portLetters_single]
  unfold capLabels
  have := dual_range (dualSymm_trace (Cat := Cat) ws) (Cat.flatAddr ws q) true
  simp only [Bool.not_true] at this
  simp only [Bool.not_false]
  rw [this]

end Dual

/-- **The codes of the legs of the boxes carry the labels of their words.** -/
theorem mkBox_trace {r : Record}
    (hinj : ∀ i < r.program.length, ∀ j < r.program.length, Cat.flatAddr r.program i = Cat.flatAddr r.program j → i = j) :
    MkBox Cat (tracePL Cat r.program) (legMk Cat r) r := by
  intro i t g hi hg
  have hg' : ∀ q ∈ g, q < r.program.length := fun q hq =>
    lt_of_word_ne (by intro h; have := hg q hq; rw [h] at this; simp at this)
  rw [tracePL, portLetters_nodes hinj g hg']
  apply List.map_congr_left
  intro j _
  simp [legMk, legOfCode_legCode, Record.legLeaf, hi, legWord, PlusCatalogue.flatW]

section Instance

variable {K : RecordKit}
variable {n : ℕ} {Pr : Presentation n n} {R : ResiduePalette Pr} {D : FramedProductData Pr R}
variable (C : EntranceCodes) (x : Input D) (wt : PublicExteriorSite (seedGraph x) → ℕ)
variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (B : EntranceBoxData) (banks : List ℕ)

attribute [local irreducible] rotP pairP halfDegree siteBlacks starts faceStarts

theorem RForest.crossingsKI_ofList' : ∀ ts : List RTree, (RForest.ofList ts).crossingsKI = ts.flatMap RTree.crossingsKI
  | [] => rfl
  | t :: ts => by simp [RForest.ofList, RForest.crossingsKI, RForest.crossingsKI_ofList' ts]

theorem crossingsKI_siteTree {o k : ℕ} {bs : List ℕ} : ∀ e ∈ (siteTree o k bs).crossingsKI, e.2 = true := by
  intro e he
  match bs, he with
  | [], he => simp [siteTree, RTree.crossingsKI] at he
  | [_], he => simp [siteTree, RTree.crossingsKI] at he
  | b :: c :: cs, he =>
    simp only [siteTree, RTree.crossingsKI, RForest.crossingsKI_ofList', List.flatMap_append, List.mem_append] at he
    rcases he with he | he
    · obtain ⟨t, ht, he⟩ := List.mem_flatMap.mp he
      obtain ⟨q, -, rfl⟩ := List.mem_map.mp ht
      simp only [RTree.crossingsKI, List.mem_cons, List.not_mem_nil, or_false] at he
      subst he; rfl
    · simp [RTree.crossingsKI] at he

theorem lookup_mem {α β : Type} [BEq α] [LawfulBEq α] {a : α} {b : β} : ∀ {l : List (α × β)}, l.lookup a = some b →
    (a, b) ∈ l
  | [], h => by simp [List.lookup] at h
  | (a', b') :: l, h => by
    by_cases e : a = a'
    · subst e; simp [List.lookup] at h; subst h; simp
    · have hne : (a == a') = false := by simp [e]
      simp only [List.lookup, hne] at h
      exact List.mem_cons_of_mem _ (lookup_mem h)

/-- **Every crossing of the entrance is an inverse passage.** -/
theorem ewf_crossing_inv {κ p : ℕ} (h : (κ, p) ∈ Record.crossingItems (entranceWithForms C x wt ops B banks)) :
    (Record.crossingInvs (entranceWithForms C x wt ops B banks)).lookup κ = some true := by
  obtain ⟨inv, hinv⟩ := crossing_inv h
  have hm := lookup_mem hinv
  unfold Record.crossingInvs at hm
  rw [ewf_trees, entrance_trees] at hm
  obtain ⟨t, ht, hm⟩ := List.mem_flatMap.mp hm
  obtain ⟨v, -, rfl⟩ := List.mem_map.mp ht
  have := crossingsKI_siteTree _ hm
  simp only at this
  rw [hinv, this]

variable (hF : Cat.FlatCat)
include hF

/-- **Each sector of the entrance reads the labels of the ports of its items.** -/
theorem slot_trace (d : Fin (board D x).dartCount) (hd : icol x d = false) :
    portLetters (tracePL Cat (entranceWithForms C x wt ops B banks).program)
        (Cat.plusProgram (entranceWithForms C x wt ops B banks).program)
        (Cat.ports (entranceWithForms C x wt ops B banks).program (dartTail x d)) =
      (dartItems x d).flatMap fun it =>
        (List.range (Record.itemLen Cat (entranceWithForms C x wt ops B banks) it.node)).map fun k =>
          slotLab Cat (tracePL Cat (entranceWithForms C x wt ops B banks).program)
            (entranceWithForms C x wt ops B banks) (it.key, it.sideCode, k) := by
  set rF := entranceWithForms C x wt ops B banks
  set ws := rF.program
  have hP := entranceWithForms_programOfLeaves C x wt K ops B banks
  have hb : Backward ws := backward_of_leaves _ hP
  have hinj := flatAddr_inj hF hb
  have hws : ws = (entranceBase C x wt K banks).program := ewf_program C x wt ops B banks (K := K)
  have hlenB : (entranceAt C x wt).program.length ≤ ws.length := by rw [hws]; simp [entranceBase]
  set v := dartSite x d
  set m := halfDegree x v
  set o := siteOffset x v
  set k := sectorIndex x d
  have hkm : k < m := ef_sectorIndex_lt x d hd
  have lt : ∀ j, j < nodesPerSite m → o + j < ws.length := fun j hj =>
    lt_of_lt_of_le (siteNode_lt (C := C) (wt := wt) v hj) hlenB
  have hcd : ∀ j, 1 ≤ j → j ≤ m → ws.getD (o + (m + j)) .empty = .dual (o + j) := fun j h1 h2 => by
    rw [hws]; exact baseGetD_classDual (K := K) C x wt banks v h1 h2
  have hrow : ∀ j, 1 ≤ j → j ≤ m → ∀ b,
      portLetters (tracePL Cat ws) (Cat.plusProgram ws) [(Cat.flatAddr ws (o + (m + j)), b)] =
        portLetters (tracePL Cat ws) (Cat.plusProgram ws) [(Cat.flatAddr ws (o + j), !b)] :=
    fun j h1 h2 b => row_dual hinj (by omega) (lt (m + j) (by unfold nodesPerSite; omega)) (hcd j h1 h2) b
  have hitem : ∀ (q c : ℕ) (b : Bool), q < ws.length → Record.sideDual rF q c = b →
      (List.range (Record.itemLen Cat rF q)).map (fun kk => slotLab Cat (tracePL Cat ws) rF (q, c, kk)) =
        portLetters (tracePL Cat ws) (Cat.plusProgram ws) [(Cat.flatAddr ws q, b)] := by
    intro q c b hq hc
    rw [portLetters_single, length_portWordAt_flatAddr hq]
    apply List.map_congr_left
    intro kk _
    simp only [slotLab, hc]
    rfl
  have hnear : ∀ j, 1 ≤ j → j < m → Record.sideDual rF (o + j) 0 = false := fun j h1 h2 => by
    have h := ewf_crossing_inv C x wt ops B banks (crossing_mem C x wt ops B banks v j h1 h2)
    unfold Record.sideDual; rw [h]; rfl
  have hfar : ∀ j, 1 ≤ j → j < m → Record.sideDual rF (o + j) 1 = true := fun j h1 h2 => by
    have h := ewf_crossing_inv C x wt ops B banks (crossing_mem C x wt ops B banks v j h1 h2)
    unfold Record.sideDual; rw [h]; rfl
  have hread : Record.sideDual rF o 2 = false := rfl
  have hpo : ∀ q b, Cat.ports ws [Item.node q b] = [(Cat.flatAddr ws q, b)] := fun q b => by
    simp [PlusCatalogue.ports, PlusCatalogue.itemPorts]
  unfold dartTail dartItems
  change portLetters (tracePL Cat ws) (Cat.plusProgram ws) (Cat.ports ws (secTail m o k)) =
    (sectorItems o m k).flatMap fun it => (List.range (Record.itemLen Cat rF it.node)).map fun kk =>
      slotLab Cat (tracePL Cat ws) rF (it.key, it.sideCode, kk)
  have h0 : 0 < nodesPerSite m := by unfold nodesPerSite; omega
  by_cases h1 : m = 1
  · have hk0 : k = 0 := by omega
    rw [show secTail m o k = [Item.node o false] by simp [secTail, h1],
      show sectorItems o m k = [⟨o, none, o⟩] by simp [sectorItems, h1, hk0]]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, RItem.sideCode, readSide]
    rw [hpo, hitem o 2 false (by simpa using lt 0 h0) hread]
  · by_cases hk0 : k = 0
    · rw [show secTail m o k = [Item.node (keepDual m o k) true] by
          simp [secTail, h1, hk0],
        show sectorItems o m k = [⟨o + 1, some false, o + 1⟩] by
          simp [sectorItems, hk0, show ¬ (1 = m) by omega, show 1 < m by omega]]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, RItem.sideCode, nearSide]
      have hkd : ws.getD (keepDual m o k) .empty = .dual (o + 1) := by
        rw [hws, baseGetD_keepDual (K := K) C x wt banks v hkm]; simp [keepNode, hk0]; rfl
      have hkl : keepDual m o k < ws.length :=
        lt_of_lt_of_le (keepDual_lt (C := C) (wt := wt) v hkm) hlenB
      rw [hpo, row_dual hinj (by simp only [keepDual, hk0, if_true]; split_ifs <;> omega) hkl hkd true,
        hitem (o + 1) 0 false (lt 1 (by unfold nodesPerSite; omega)) (hnear 1 le_rfl (by omega))]
      rfl
    · by_cases h2 : k + 1 < m
      · rw [show secTail m o k = [Item.node (o + (m + k)) false] ++ [Item.node (o + (k + 1)) false] by
            simp [secTail, h1, hk0, h2]; constructor <;> omega,
          show sectorItems o m k = [⟨o + k, some true, o + k⟩, ⟨o + (k + 1), some false, o + (k + 1)⟩] by
            simp [sectorItems, show 1 ≤ k by omega, show ¬ (k + 1 = m) by omega, h2]]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, RItem.sideCode, nearSide, farSide]
        rw [ports_append', portLetters_append, hpo, hpo, hrow k (by omega) (by omega) false,
          hitem (o + k) 1 true (lt k (by unfold nodesPerSite; omega)) (hfar k (by omega) (by omega)),
          hitem (o + (k + 1)) 0 false (lt (k + 1) (by unfold nodesPerSite; omega)) (hnear (k + 1) (by omega) h2)]
        rfl
      · have hk' : k + 1 = m := by omega
        rw [show secTail m o k = [Item.node (o + (m + k)) false] ++ [Item.node o false] by
            simp [secTail, h1, hk0, h2]; omega,
          show sectorItems o m k = [⟨o + k, some true, o + k⟩, ⟨o, none, o⟩] by
            simp [sectorItems, show 1 ≤ k by omega, hk', h2]]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, RItem.sideCode, readSide, farSide]
        rw [ports_append', portLetters_append, hpo, hpo, hrow k (by omega) (by omega) false,
          hitem (o + k) 1 true (lt k (by unfold nodesPerSite; omega)) (hfar k (by omega) (by omega)),
          hitem o 2 false (by simpa using lt 0 h0) hread]
        rfl

end Instance

end SymPlGH.Paper.Section14Record
