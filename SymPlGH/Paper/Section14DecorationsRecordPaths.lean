module

public import SymPlGH.Paper.Section14Decorations
public import SymPlGH.Paper.Section14RecordPlusRunsChainRibbons
public import SymPlGH.Paper.Section14RecordPlusRunsChainEndsSpec
public import SymPlGH.Paper.Section14RecordPlusRunsMoveRenameWords

/-!
# The ribbons of `D⁺` as the data of Lemma 14.47 (Section 14.10)

At a record of the run, the program of the expansion `D⁺` and the chains of its descending pass (`Record.chainOfF`)
are the data that the proof of Lemma 14.47 reads (`Record.ribbonDiagram`): the nodes of the flattened prefix; for a node
of positive length with a chain, the pieces of the chain in its order, a root being an own occurrence and a slot the
portion of the parent; at every joint of two pieces one factor, the transition there; at a leaf of the program one
factor, the transition from the start of its run.

An occurrence of the model is read as an occurrence of `D⁺` (`occB`): an own occurrence is the occurrence that it codes,
and the part at a slot is the block of the child inside the occurrence of the parent (`subBlock`). The path of every
node of positive length is then its path in `D⁺` (`Record.path_ribbonDiagram`), and the conditions on the ribbons hold
(`Record.pathsWF_ribbonDiagram`) when the chains of the descending pass are the ribbons (Lemma 14.40).
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Decorations

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record

theorem ite_of_pos_rd {α : Sort*} {c : Prop} [Decidable c] (h : c) {a b : α} : (if c then a else b) = a := by
  simp [h]

theorem ite_of_neg_rd {α : Sort*} {c : Prop} [Decidable c] (h : ¬ c) {a b : α} : (if c then a else b) = b := by
  simp [h]

/-! ## Codes of occurrences -/

/-- The code of an occurrence of `D⁺`. -/
def encB (B : OccBlock) : ℕ := Nat.pair B.leaf (Nat.pair B.port (Nat.pair B.off (if B.rev then 1 else 0)))

/-- The occurrence of `D⁺` of a code. -/
def decB (o : ℕ) : OccBlock :=
  ⟨(Nat.unpair o).1, (Nat.unpair (Nat.unpair o).2).1, (Nat.unpair (Nat.unpair (Nat.unpair o).2).2).1,
    (Nat.unpair (Nat.unpair (Nat.unpair o).2).2).2 = 1⟩

theorem decB_encB (B : OccBlock) : decB (encB B) = B := by
  obtain ⟨l, p, o, rv⟩ := B
  cases rv <;> simp [decB, encB]

theorem encB_inj {B B' : OccBlock} (h : encB B = encB B') : B = B' := by
  rw [← decB_encB B, h, decB_encB]

/-- The node of the model for a node of a word program. -/
def convNode : WordNode ℕ ℕ → PNode
  | .empty => .empty
  | .letter _ _ => .leaf
  | .cat a b => .cat a b
  | .dual a => .dual a

/-- The piece of the model for a piece of a chain. -/
def pieceSeg (p : Piece) : PathSeg :=
  match p.src with
  | .root B => .own (encB B)
  | .slot i c => .portion i c p.flip

/-- The code of the factor of the joint after the piece `k` of the ribbon of `X`. -/
def jointCode (X k : ℕ) : ℕ := Nat.pair 0 (Nat.pair X k)

/-- The code of the factor from the start of the run of the leaf `X` of the program. -/
def startCode (X : ℕ) : ℕ := Nat.pair 1 X

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)

/-- **The pieces of the ribbon of `X`**: those of its chain, for a node of positive length. -/
def Record.descR (X : ℕ) : List PathSeg :=
  if 0 < Record.flen Cat K r X then ((Record.chainOfF Cat K r X).map fun C => C.1.map pieceSeg).getD [] else []

/-- **The data of Lemma 14.47 at a record**: the program of `D⁺` below `n0`, the pieces of the ribbons, one factor at
each joint and one at the start of each leaf of the program. -/
def Record.ribbonDiagram : RibbonDiagram where
  nodes := (List.range (Cat.n0 r.program)).map fun i => convNode ((Record.tws Cat K r).getD i .empty)
  desc := (List.range (Cat.n0 r.program)).map (Record.descR Cat K r)
  trans := (List.range (Cat.n0 r.program)).map fun X =>
    (List.range (Record.descR Cat K r X).length).map fun k => [(Atom.leaf (jointCode X k), false)]
  discs := []
  startEnd := []
  startTr := (List.range (Cat.n0 r.program)).map fun X => [(Atom.leaf (startCode X), false)]

/-- **The occurrence of `D⁺` of an occurrence of the model.** -/
def Record.occB : List (ℕ × ℕ) → ℕ → OccBlock
  | [], o => decB o
  | (P, c) :: s, o => match Record.slotOf Cat K r P c with
    | some sl => subBlock (Record.flen Cat K r P) sl.2.1 (Record.flen Cat K r sl.1) sl.2.2 (Record.occB s o)
    | none => ⟨0, 0, 0, false⟩

/-- The occurrence of `D⁺` of an occurrence of the model, as a function of the pair. -/
def Record.occOf (x : Occ) : OccBlock := Record.occB Cat K r x.1 x.2

/-! ## The data -/

section Data

variable {Cat K r}

theorem nNodes_rd : (Record.ribbonDiagram Cat K r).nNodes = Cat.n0 r.program := by
  simp [RibbonDiagram.nNodes, Record.ribbonDiagram]

theorem progNode_rd {i : ℕ} (hi : i < Cat.n0 r.program) :
    (Record.ribbonDiagram Cat K r).progNode i = convNode ((Record.tws Cat K r).getD i .empty) := by
  simp [RibbonDiagram.progNode, Record.ribbonDiagram, List.getD_eq_getElem?_getD, hi]

theorem descOf_rd (X : ℕ) : (Record.ribbonDiagram Cat K r).descOf X =
    if X < Cat.n0 r.program then Record.descR Cat K r X else [] := by
  unfold RibbonDiagram.descOf Record.ribbonDiagram
  split_ifs with h
  · simp [List.getD_eq_getElem?_getD, h]
  · rw [List.getD_eq_default _ _ (by simp; omega)]

theorem trV_rd {M : Type*} [Group M] (lv : ℕ → M) {X k : ℕ} (hX : X < Cat.n0 r.program)
    (hk : k < (Record.descR Cat K r X).length) :
    (Record.ribbonDiagram Cat K r).trV lv X k = lv (jointCode X k) := by
  simp [RibbonDiagram.trV, RibbonDiagram.transOf, Record.ribbonDiagram, List.getD_eq_getElem?_getD, hX, hk,
    RibbonDiagram.prodF, RibbonDiagram.fac, RibbonDiagram.atomV]

theorem stTrV_rd {M : Type*} [Group M] (lv : ℕ → M) {X : ℕ} (hX : X < Cat.n0 r.program) :
    (Record.ribbonDiagram Cat K r).stTrV lv X = lv (startCode X) := by
  simp [RibbonDiagram.stTrV, RibbonDiagram.startTrOf, Record.ribbonDiagram, List.getD_eq_getElem?_getD, hX,
    RibbonDiagram.prodF, RibbonDiagram.fac, RibbonDiagram.atomV]

theorem startEndOf_rd (X : ℕ) : (Record.ribbonDiagram Cat K r).startEndOf X = false := by
  simp [RibbonDiagram.startEndOf, Record.ribbonDiagram]

/-- **The letters of the model are those of `D⁺`.** -/
theorem len_rd : ∀ i, i < Cat.n0 r.program → (Record.ribbonDiagram Cat K r).len i = Record.flen Cat K r i := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro hi
  rw [RibbonDiagram.len]; dsimp only; rw [progNode_rd hi]
  have hw := word_eq_readBefore (Record.tws Cat K r) i
  simp only [Record.flen]
  rw [hw]
  cases hn : (Record.tws Cat K r).getD i .empty with
  | empty => rfl
  | letter a o => rfl
  | cat a b =>
    simp only [convNode, WordNode.read, List.length_append]
    congr 1
    · split_ifs with h
      · exact ih a h (by omega)
      · rfl
    · split_ifs with h
      · exact ih b h (by omega)
      · rfl
  | dual a =>
    simp only [convNode, WordNode.read, WordNode.dualWord, List.length_map, List.length_reverse]
    split_ifs with h
    · exact ih a h (by omega)
    · rfl

/-- **A slot of `D⁺` is a slot of the model.** -/
theorem slotChild_rd {i c X d : ℕ} {b : Bool} (hi : i < Cat.n0 r.program) (hX : X < i)
    (h : Record.slotOf Cat K r i c = some (X, d, b)) : (Record.ribbonDiagram Cat K r).slotChild i c = some X := by
  unfold RibbonDiagram.slotChild
  rw [progNode_rd hi]
  unfold Record.slotOf at h
  cases hn : (Record.tws Cat K r).getD i .empty with
  | empty => rw [hn] at h; simp at h
  | letter a o => rw [hn] at h; simp at h
  | cat a b' =>
    rw [hn] at h
    rcases c with _ | _ | c
    · simp at h; obtain ⟨rfl, -, -⟩ := h; simp [convNode, hX]
    · simp at h; obtain ⟨rfl, -, -⟩ := h; simp [convNode, hX]
    · simp at h
  | dual a =>
    rw [hn] at h
    rcases c with _ | c
    · simp at h; obtain ⟨rfl, -, -⟩ := h; simp [convNode, hX]
    · simp at h

/-- **A slot of the model is a slot of `D⁺`.** -/
theorem slotOf_of_slotChild {i c X : ℕ} (hi : i < Cat.n0 r.program)
    (h : (Record.ribbonDiagram Cat K r).slotChild i c = some X) :
    ∃ d b, Record.slotOf Cat K r i c = some (X, d, b) := by
  unfold RibbonDiagram.slotChild at h
  rw [progNode_rd hi] at h
  unfold Record.slotOf
  cases hn : (Record.tws Cat K r).getD i .empty with
  | empty => rw [hn] at h; simp [convNode] at h
  | letter a o => rw [hn] at h; simp [convNode] at h
  | cat a b' =>
    rw [hn] at h
    rcases c with _ | _ | c
    · simp [convNode] at h; obtain ⟨-, rfl⟩ := h; exact ⟨_, _, rfl⟩
    · simp [convNode] at h; obtain ⟨-, rfl⟩ := h; exact ⟨_, _, rfl⟩
    · simp [convNode] at h
  | dual a =>
    rw [hn] at h
    rcases c with _ | c
    · simp [convNode] at h; obtain ⟨-, rfl⟩ := h; exact ⟨_, _, rfl⟩
    · simp [convNode] at h

end Data

/-! ## The paths -/

section Paths

variable {Cat K r}

theorem occOf_partOcc {i c X d : ℕ} {b : Bool} (h : Record.slotOf Cat K r i c = some (X, d, b)) (x : Occ) :
    Record.occOf Cat K r (partOcc i c x) =
      subBlock (Record.flen Cat K r i) d (Record.flen Cat K r X) b (Record.occOf Cat K r x) := by
  simp [Record.occOf, Record.occB, partOcc, h]

theorem pathOf_none {X : ℕ} (h : Record.chainOfF Cat K r X = none) : Record.pathOf Cat K r X = [] := by
  unfold Record.pathOf
  simp only [Record.pathF]
  rw [show Record.chainF Cat K r (Cat.n0 r.program + 1) X = Record.chainOfF Cat K r X from rfl, h]
  rfl

theorem pieceSeg_portion {p : Piece} {i c : ℕ} {rv : Bool} (h : pieceSeg p = .portion i c rv) :
    p.src = .slot i c ∧ p.flip = rv := by
  unfold pieceSeg at h
  cases hs : p.src with
  | root B => rw [hs] at h; cases h
  | slot i' c' => rw [hs] at h; cases h; exact ⟨rfl, rfl⟩

/-- **A piece of the model is the piece of `D⁺`**, when the paths of the later nodes are. -/
theorem seg_rd {X : ℕ} {C : Chain} (hC : Record.chainOfF Cat K r X = some C) (hL : 0 < Record.flen Cat K r X)
    (hpar : ∀ i, X < i → i < Cat.n0 r.program → 0 < Record.flen Cat K r i →
      ((Record.ribbonDiagram Cat K r).path i).map (Record.occOf Cat K r) = Record.pathOf Cat K r i)
    {p : Piece} (hp : p ∈ C.1) :
    (RibbonDiagram.segPath ((Record.ribbonDiagram Cat K r).gp X) (pieceSeg p)).map (Record.occOf Cat K r) =
      piecePath (Record.pieceBase Cat K r X) p := by
  unfold piecePath pieceSeg
  cases hs : p.src with
  | root B =>
    cases p.flip <;> simp [RibbonDiagram.segPath, Record.occOf, Record.occB, decB_encB, Record.pieceBase]
  | slot i c =>
    obtain ⟨hfs, -⟩ := chainOfF_srcs_mem hC hp hs
    obtain ⟨d, b, hsl, hsa⟩ := slotAt_of_mem_flatSlots Cat K r hfs
    obtain ⟨hXi, hlen⟩ := slotAt_len _ hsa
    obtain ⟨-, hi, -⟩ := mem_flatSlots Cat K r hfs
    dsimp only at hsl hsa hXi hlen hi
    have hLi : 0 < Record.flen Cat K r i := by simp only [Record.flen] at hL ⊢; omega
    have ih' := hpar i hXi hi hLi
    have hg : (Record.ribbonDiagram Cat K r).gp X i = (Record.ribbonDiagram Cat K r).path i :=
      RibbonDiagram.gp_of hXi (by rw [nNodes_rd]; exact hi)
    have hm : (((Record.ribbonDiagram Cat K r).path i).map (partOcc i c)).map (Record.occOf Cat K r) =
        (Record.pathOf Cat K r i).map
          (subBlock (Record.flen Cat K r i) d (Record.flen Cat K r X) b) := by
      rw [List.map_map, ← ih', List.map_map]
      apply List.map_congr_left
      intro x _
      exact occOf_partOcc hsl x
    simp only [Record.pieceBase, hsl, RibbonDiagram.segPath, hg]
    cases p.flip
    · simpa using hm
    · simp only [↓reduceIte, List.map_reverse]
      rw [hm]

theorem path_rd_aux (m : ℕ) : ∀ X, Cat.n0 r.program - X = m → X < Cat.n0 r.program → 0 < Record.flen Cat K r X →
    ((Record.ribbonDiagram Cat K r).path X).map (Record.occOf Cat K r) = Record.pathOf Cat K r X := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro X hm hX hL
  rw [RibbonDiagram.path_eq, descOf_rd, ite_of_pos_rd hX]
  unfold Record.descR
  rw [ite_of_pos_rd hL]
  cases hC : Record.chainOfF Cat K r X with
  | none =>
    rw [pathOf_none hC]
    rfl
  | some C =>
    simp only [Option.map_some, Option.getD_some]
    rw [pathOf_eq Cat K r hC, chainPath, List.flatMap_map, List.map_flatMap]
    refine List.flatMap_congr fun p hp => seg_rd hC hL (fun i h1 h2 h3 => ih (Cat.n0 r.program - i) (by omega) i rfl
      h2 h3) hp

/-- **The path of a node of positive length is its path in `D⁺`.** -/
theorem path_rd {X : ℕ} (hX : X < Cat.n0 r.program) (hL : 0 < Record.flen Cat K r X) :
    ((Record.ribbonDiagram Cat K r).path X).map (Record.occOf Cat K r) = Record.pathOf Cat K r X :=
  path_rd_aux _ X rfl hX hL

/-- **Every piece of the model is the piece of `D⁺`.** -/
theorem segPath_rd {X : ℕ} {C : Chain} (hX : X < Cat.n0 r.program) (hL : 0 < Record.flen Cat K r X)
    (hC : Record.chainOfF Cat K r X = some C) {p : Piece} (hp : p ∈ C.1) :
    (RibbonDiagram.segPath ((Record.ribbonDiagram Cat K r).gp X) (pieceSeg p)).map (Record.occOf Cat K r) =
      piecePath (Record.pieceBase Cat K r X) p :=
  seg_rd hC hL (fun i _ h2 h3 => path_rd h2 h3) hp

theorem descOf_rd_chain {X : ℕ} {C : Chain} (hX : X < Cat.n0 r.program) (hL : 0 < Record.flen Cat K r X)
    (hC : Record.chainOfF Cat K r X = some C) : (Record.ribbonDiagram Cat K r).descOf X = C.1.map pieceSeg := by
  rw [descOf_rd, ite_of_pos_rd hX]; unfold Record.descR; rw [ite_of_pos_rd hL, hC]; rfl

/-- A node with a piece is a node of positive length below `n0` with a chain. -/
theorem descOf_rd_ne_nil {X : ℕ} (h : (Record.ribbonDiagram Cat K r).descOf X ≠ []) :
    X < Cat.n0 r.program ∧ 0 < Record.flen Cat K r X ∧ ∃ C, Record.chainOfF Cat K r X = some C := by
  rw [descOf_rd] at h
  split_ifs at h with hX
  · unfold Record.descR at h
    split_ifs at h with hL
    · cases hC : Record.chainOfF Cat K r X with
      | none => rw [hC] at h; exact absurd rfl h
      | some C => exact ⟨hX, hL, C, rfl⟩
    · exact absurd rfl h
  · exact absurd rfl h

theorem nodup_keys {α β κ : Type*} : ∀ (l : List α) (f : α → List β) (k : α → κ), (l.flatMap f).Nodup →
    (∀ a ∈ l, f a ≠ []) → (∀ a ∈ l, ∀ b ∈ l, k a = k b → ∀ x ∈ f a, x ∈ f b) → (l.map k).Nodup
  | [], _, _, _, _, _ => List.nodup_nil
  | a :: l, f, k, hnd, hne, hs => by
    rw [List.flatMap_cons] at hnd
    obtain ⟨-, h2, h3⟩ := List.nodup_append.mp hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hmem => ?_, nodup_keys l f k h2 (fun b hb => hne b (List.mem_cons_of_mem _ hb))
      (fun b hb b' hb' => hs b (List.mem_cons_of_mem _ hb) b' (List.mem_cons_of_mem _ hb'))⟩
    obtain ⟨b, hb, hkb⟩ := List.mem_map.mp hmem
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (hne a (List.mem_cons_self ..))
    have hxb := hs a (List.mem_cons_self ..) b (List.mem_cons_of_mem _ hb) hkb.symm x hx
    exact h3 x hx x (List.mem_flatMap.mpr ⟨b, hb, hxb⟩) rfl

theorem mem_piecePath {base : PieceSrc → List OccBlock} {p : Piece} {x : OccBlock} :
    x ∈ piecePath base p ↔ x ∈ base p.src := by
  unfold piecePath; split <;> simp

variable (hspec : ∀ X C, X < Cat.n0 r.program → 0 < Record.flen Cat K r X → Record.chainOfF Cat K r X = some C →
      Record.ChainSpec Cat K r X C)
  (hiff : ∀ X, X < Cat.n0 r.program → 0 < Record.flen Cat K r X →
      ((∃ B, OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B) ↔ (Record.chainOfF Cat K r X).isSome))
include hspec

theorem piecePath_ne_nil {X : ℕ} {C : Chain} (hX : X < Cat.n0 r.program) (hL : 0 < Record.flen Cat K r X)
    (hC : Record.chainOfF Cat K r X = some C) {p : Piece} (hp : p ∈ C.1) :
    piecePath (Record.pieceBase Cat K r X) p ≠ [] := by
  obtain ⟨e, -, h1, -⟩ := (hspec X C hX hL hC).ends p hp
  intro h; rw [h] at h1; cases h1

omit hspec in
theorem pieces_ne_nil {X : ℕ} {C : Chain} (hX : X < Cat.n0 r.program) (hL : 0 < Record.flen Cat K r X)
    (hC : Record.chainOfF Cat K r X = some C) (hne : Record.pathOf Cat K r X ≠ []) : C.1 ≠ [] := by
  intro h
  rw [pathOf_eq Cat K r hC, chainPath, h] at hne
  exact hne rfl

theorem slot_parent {Y P c : ℕ} {C : Chain} (hY : Y < Cat.n0 r.program) (hL : 0 < Record.flen Cat K r Y)
    (hC : Record.chainOfF Cat K r Y = some C) {p : Piece} (hp : p ∈ C.1) (hs : p.src = .slot P c) :
    Y < P ∧ P < Cat.n0 r.program ∧ 0 < Record.flen Cat K r P ∧
      (∃ d b, Record.slotOf Cat K r P c = some (Y, d, b)) ∧
      ∃ CP, Record.chainOfF Cat K r P = some CP ∧ CP.1 ≠ [] := by
  obtain ⟨hfs, hsome⟩ := chainOfF_srcs_mem hC hp hs
  obtain ⟨d, b, hsl, hsa⟩ := slotAt_of_mem_flatSlots Cat K r hfs
  obtain ⟨hYP, hlen⟩ := slotAt_len _ hsa
  obtain ⟨-, hPn, -⟩ := mem_flatSlots Cat K r hfs
  dsimp only at hsl hsa hYP hlen hPn
  have hLP : 0 < Record.flen Cat K r P := by simp only [Record.flen] at hL ⊢; omega
  obtain ⟨CP, hCP⟩ := Option.isSome_iff_exists.mp hsome
  refine ⟨hYP, hPn, hLP, ⟨d, b, hsl⟩, CP, hCP, pieces_ne_nil hPn hLP hCP ?_⟩
  have h := piecePath_ne_nil hspec hY hL hC hp
  intro hnil
  apply h
  unfold piecePath
  simp only [hs, Record.pieceBase, hsl, hnil, List.map_nil, List.reverse_nil, ite_self]

include hiff in
/-- **The ribbons of `D⁺` satisfy the conditions of Lemma 14.47**, when the chains of the descending pass are the
ribbons (Lemma 14.40). -/
theorem pathsWF_rd : (Record.ribbonDiagram Cat K r).PathsWF := by
  refine ⟨fun Y => ?_, fun Y P c rv h => ?_, fun P c ch hP hd h hl => ?_⟩
  · rw [descOf_rd]
    split_ifs with hY
    · unfold Record.descR
      split_ifs with hL
      · cases hC : Record.chainOfF Cat K r Y with
        | none => simp
        | some C =>
          simp only [Option.map_some, Option.getD_some, List.map_map]
          refine nodup_keys C.1 (piecePath (Record.pieceBase Cat K r Y)) _ (hspec Y C hY hL hC).nodup
            (fun p hp => piecePath_ne_nil hspec hY hL hC hp) ?_
          intro p _ q _ hk x hx
          rw [mem_piecePath] at hx ⊢
          have : p.src = q.src := by
            simp only [Function.comp, pieceSeg] at hk
            cases hp' : p.src <;> cases hq' : q.src <;> rw [hp', hq'] at hk <;> simp [RibbonDiagram.key] at hk
            · rw [encB_inj hk]
            · rw [hk.1, hk.2]
          rwa [← this]
      · simp
    · simp
  · rw [descOf_rd] at h
    split_ifs at h with hY
    · unfold Record.descR at h
      split_ifs at h with hL
      · cases hC : Record.chainOfF Cat K r Y with
        | none => rw [hC] at h; simp at h
        | some C =>
          rw [hC] at h
          simp only [Option.map_some, Option.getD_some, List.mem_map] at h
          obtain ⟨p, hp, hpe⟩ := h
          obtain ⟨hs, -⟩ := pieceSeg_portion hpe
          obtain ⟨hYP, hPn, hLP, ⟨d, b, hsl⟩, CP, hCP, hne⟩ := slot_parent hspec hY hL hC hp hs
          refine ⟨hYP, by rw [nNodes_rd]; exact hPn, ?_, slotChild_rd hPn hYP hsl⟩
          rw [descOf_rd, ite_of_pos_rd hPn]
          unfold Record.descR
          rw [ite_of_pos_rd hLP, hCP]
          simpa using hne
      · simp at h
    · simp at h
  · rw [nNodes_rd] at hP
    have hch := RibbonDiagram.slotChild_lt h
    obtain ⟨d, b, hsl⟩ := slotOf_of_slotChild hP h
    rw [len_rd ch (by omega)] at hl
    rw [descOf_rd, ite_of_pos_rd hP] at hd
    unfold Record.descR at hd
    split_ifs at hd with hLP
    swap
    · exact absurd rfl hd
    cases hCP : Record.chainOfF Cat K r P with
    | none => rw [hCP] at hd; exact absurd rfl hd
    | some CP =>
      have hB : OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 P CP.2.1 := by
        have hok := (hspec P CP hP hLP hCP).path
        exact ((hspec P CP hP hLP hCP).cover _).mpr (List.mem_of_mem_head? hok.1)
      have hsa := slotAt_of_slotOf Cat K r hsl hch
      have hBc := occAt_subBlock (Record.tws Cat K r) hsa hB
      obtain ⟨Cc, hCc⟩ := Option.isSome_iff_exists.mp ((hiff ch (by omega) hl).mp ⟨_, hBc⟩)
      have hfs : (P, c) ∈ Record.flatSlots Cat K r ch := by
        have hc2 := RibbonDiagram.slotChild_slot h
        simp only [Record.flatSlots, List.mem_flatMap, List.mem_filter, List.mem_range, List.mem_map,
          decide_eq_true_eq]
        refine ⟨P, ⟨hP, hch⟩, c, ⟨by rcases hc2 with rfl | rfl <;> simp, by rw [hsl]; rfl⟩, rfl⟩
      have hmem : PieceSrc.slot P c ∈ Cc.1.map Piece.src := by
        refine (chainOfF_srcs Cat K r hCc).symm.subset (List.mem_append_right _ (List.mem_map.mpr ⟨(P, c), ?_, rfl⟩))
        exact List.mem_filter.mpr ⟨hfs, by rw [hCP]; rfl⟩
      obtain ⟨p, hp, hps⟩ := List.mem_map.mp hmem
      refine ⟨p.flip, ?_⟩
      rw [descOf_rd, ite_of_pos_rd (by omega)]
      unfold Record.descR
      rw [ite_of_pos_rd hl, hCc]
      simp only [Option.map_some, Option.getD_some, List.mem_map]
      exact ⟨p, hp, by simp [pieceSeg, hps]⟩

end Paths

end SymPlGH.Paper.Decorations
