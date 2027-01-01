module

public import SymPlGH.Paper.Section14RecordProgramOpsM2TokensCore
public import SymPlGH.Paper.Section14RecordEntranceRunInvExprs
public import SymPlGH.Paper.Section14RecordProgramOpsM2Width

/-!
# The numbers of a record of the run from a few of its fields (proof of Lemma 14.23)

On a record with the invariants of the run (`RunInv`) most numbers are bounded by the counts of its parts: the darts
of the faces and the keys of the stretches lie below the number of darts, the items of the readings are items of the
trees, the contents of the faces and the nodes and maps of the forms are nodes of the expressions, the nodes of the
program refer to earlier nodes and its letters are listed, the nodes of the expressions refer to earlier nodes and to
nodes of the program, and the wires of the forms are bank wires. The other numbers are those of the dart code, of the
trees (`RTree.Payload`), the numbers of the nodes of the expressions that are no references (`ENode.FreeLe`: labels,
indices of fixed scalars, wires, letters and detached trees), the roots of the trees of the vertices and the exponent.
When all of these and the counts are at most `X`, the tokens of the record are at most `6 X + 3`
(`tokens_allLe_of_parts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-- **The numbers of a node of an expression that are no references to nodes**: the labels of the fixed tensors and
maps, the letters at which cups are placed, contents rotated, closed or bent, the indices of the fixed scalars, the
wires of the transports, and the wires and the tokens of the detached trees, all at most `X`. -/
def ENode.FreeLe (X : ℕ) : ENode → Prop
  | .fixed t _ _ => t ≤ X
  | .fixedMap t _ _ => t ≤ X
  | .placeCup _ _ i => i ≤ X
  | .rotate _ k => k ≤ X
  | .close _ i _ => i ≤ X
  | .scalar c _ => c ≤ X
  | .transport _ w _ => w ≤ X
  | .detached t w => w ≤ X ∧ AllLe X t.code
  | .bend _ k => k ≤ X
  | .rotMap _ _ _ k => k ≤ X
  | _ => True

theorem ENode.FreeLe.mono {X Y : ℕ} {e : ENode} (h : e.FreeLe X) (hXY : X ≤ Y) : e.FreeLe Y := by
  cases e <;> simp only [ENode.FreeLe] at h ⊢ <;> try omega
  · exact ⟨by omega, h.2.mono hXY⟩

/-- **The tokens of a node of an expression**: its references below `X`, its nodes of the program below `L ≤ X`, its
free numbers and its lists of nodes of the program at most `X`. -/
theorem enode_code_allLe {X L : ℕ} (hX : 16 ≤ X) (e : ENode) (hr : ∀ c ∈ e.refs, c ≤ X) (hb : e.NodesBelow L)
    (hL : L ≤ X) (hf : e.FreeLe X)
    (hs : ∀ t s g, (e = .fixed t s g ∨ e = .fixedMap t s g) → s.length ≤ X ∧ g.length ≤ X) :
    AllLe X e.code := by
  have hl : ∀ l : List ℕ, l.length ≤ X → (∀ p ∈ l, p < L) → AllLe X (listCode natCode l) := fun l h1 h2 =>
    (allLe_listCode _ _).2 ⟨h1, fun p hp => by simpa using ((h2 p hp).le.trans hL)⟩
  cases e with
  | fixed t s g =>
      obtain ⟨h1, h2⟩ := hs t s g (.inl rfl)
      simp only [ENode.FreeLe, ENode.NodesBelow] at hf hb
      simp only [ENode.code, Function.comp_apply, ENode.fields, enodeFieldsCode, allLe_pairCode, allLe_natCode]
      exact ⟨by omega, (allLe_listCode _ _).2 ⟨by simp; omega, by simpa using hf⟩, hl s h1 hb.1, hl g h2 hb.2,
        by simp [optCode]⟩
  | fixedMap t s g =>
      obtain ⟨h1, h2⟩ := hs t s g (.inr rfl)
      simp only [ENode.FreeLe, ENode.NodesBelow] at hf hb
      simp only [ENode.code, Function.comp_apply, ENode.fields, enodeFieldsCode, allLe_pairCode, allLe_natCode]
      exact ⟨by omega, (allLe_listCode _ _).2 ⟨by simp; omega, by simpa using hf⟩, hl s h1 hb.1, hl g h2 hb.2,
        by simp [optCode]⟩
  | detached t w =>
      simp only [ENode.FreeLe] at hf
      simp only [ENode.code, Function.comp_apply, ENode.fields, enodeFieldsCode, allLe_pairCode, allLe_natCode]
      refine ⟨by omega, (allLe_listCode _ _).2 ⟨by simp; omega, by simpa using hf.1⟩,
        (allLe_listCode _ _).2 ⟨by simp, by simp⟩, (allLe_listCode _ _).2 ⟨by simp, by simp⟩,
        allLe_optCode (by omega) _ _ fun a ha => ?_⟩
      cases ha
      exact hf.2
  | transport p w inv =>
      simp only [ENode.FreeLe, ENode.NodesBelow] at hf hb
      simp only [ENode.code, Function.comp_apply, ENode.fields, enodeFieldsCode, allLe_pairCode, allLe_natCode]
      have := Bool.toNat_le inv
      refine ⟨by omega, (allLe_listCode _ _).2 ⟨by simp; omega, ?_⟩, (allLe_listCode _ _).2 ⟨by simp, by simp⟩,
        (allLe_listCode _ _).2 ⟨by simp, by simp⟩, by simp [optCode]⟩
      simp only [List.mem_cons, List.mem_nil_iff, or_false]
      rintro a (rfl | rfl | rfl) <;> simp <;> omega
  | _ =>
      simp only [ENode.FreeLe, ENode.NodesBelow, ENode.refs, List.mem_cons, List.mem_nil_iff, or_false,
        forall_eq_or_imp, forall_eq] at hf hb hr
      simp only [ENode.code, Function.comp_apply, ENode.fields, enodeFieldsCode, allLe_pairCode, allLe_natCode]
      refine ⟨by omega, (allLe_listCode _ _).2 ⟨by simp; omega, ?_⟩, (allLe_listCode _ _).2 ⟨by simp, by simp⟩,
        (allLe_listCode _ _).2 ⟨by simp, by simp⟩, by simp [optCode]⟩
      simp only [List.mem_cons, List.mem_nil_iff, or_false]
      intro a ha
      simp only [allLe_natCode]
      omega

/-! ## Facts of the invariants of the run -/

theorem legsFrom_length (K : RecordKit) (ws : WordProgram) :
    ∀ (acc : List (Option (List Item × List Item))) (es : List ENode),
      (legsFrom K ws acc es).length = acc.length + es.length
  | acc, [] => by simp [legsFrom]
  | acc, e :: rest => by
      rw [legsFrom, legsFrom_length K ws _ rest]
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega

/-- A node with items is a node of the expressions. -/
theorem exprLegs_lt {K : RecordKit} {r : Record} {i : ℕ} {p : List Item × List Item}
    (h : r.exprLegs K i = some p) : i < r.exprs.length := by
  by_contra hc
  unfold Record.exprLegs at h
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [legsFrom_length]; simp; omega)] at h
  simp at h

theorem faces_length_le {K : RecordKit} {r : Record} (hI : RunInv K r) : r.faces.length ≤ r.exprs.length := by
  have h := nodup_length_le hI.contentsFree.1 fun i hi => by
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hi
    obtain ⟨its, hl, -⟩ := hI.contentItems f hf
    exact exprLegs_lt hl
  simpa using h

theorem forms_length_le {K : RecordKit} {r : Record} (hI : RunInv K r) : r.forms.length ≤ r.exprs.length := by
  have h := nodup_length_le hI.formsNodup.1 fun i hi => by
    obtain ⟨fm, hfm, rfl⟩ := List.mem_map.1 hi
    obtain ⟨src, tgt, h₁, -⟩ := hI.formItems fm hfm
    exact exprLegs_lt h₁
  simpa using h

/-- A list of nodes of a program with nonempty strings has at most as many nodes as its string has letters. -/
theorem length_le_legWord {ws : WordProgram} (hne : ∀ p < ws.length, ws.word p ≠ []) :
    ∀ s : List ℕ, (∀ p ∈ s, p < ws.length) → s.length ≤ (legWord ws s).length
  | [], _ => by simp
  | p :: s, h => by
      have h₁ := length_le_legWord hne s fun q hq => h q (by simp [hq])
      have h₂ : 1 ≤ (ws.word p).length := List.length_pos_iff.2 (hne p (h p (by simp)))
      simp only [legWord, List.flatMap_cons, List.length_append, List.length_cons] at h₁ ⊢
      omega

theorem tree_nodes_le_vertex {r : Record} {v : ℕ × RTree} (hv : v ∈ r.vertexTrees) : v.2.nodes ≤ r.treeNodes := by
  unfold Record.treeNodes
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun v : ℕ × RTree => v.2.nodes) hv)
  omega

theorem tree_nodes_le_stretch {r : Record} {s : ℕ × List (Bool × RTree)} (hs : s ∈ r.stretches)
    {t : Bool × RTree} (ht : t ∈ s.2) : t.2.nodes ≤ r.treeNodes := by
  unfold Record.treeNodes
  have h₁ := List.le_sum_of_mem (List.mem_map_of_mem (f := fun t : Bool × RTree => t.2.nodes) ht)
  have h₂ := List.le_sum_of_mem
    (List.mem_map_of_mem (f := fun s : ℕ × List (Bool × RTree) => (s.2.map fun t => t.2.nodes).sum) hs)
  omega

theorem hang_length_le {r : Record} {s : ℕ × List (Bool × RTree)} (hs : s ∈ r.stretches) :
    s.2.length ≤ r.hangingTrees := by
  unfold Record.hangingTrees
  exact List.le_sum_of_mem (List.mem_map_of_mem (f := fun s : ℕ × List (Bool × RTree) => s.2.length) hs)

theorem face_darts_le {r : Record} {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) :
    f.1.length ≤ r.faceDarts := by
  unfold Record.faceDarts
  exact List.le_sum_of_mem (List.mem_map_of_mem (f := fun f : List ℕ × List (List RItem) × ℕ => f.1.length) hf)

theorem face_entries_le {r : Record} {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) :
    f.2.1.length ≤ r.faceEntries := by
  unfold Record.faceEntries
  exact List.le_sum_of_mem (List.mem_map_of_mem (f := fun f : List ℕ × List (List RItem) × ℕ => f.2.1.length) hf)

theorem face_entry_le {r : Record} {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) {l : List RItem}
    (hl : l ∈ f.2.1) : l.length ≤ r.items := by
  unfold Record.items
  have h₁ : l.length ≤ f.2.1.flatten.length := by
    rw [List.length_flatten]
    exact List.le_sum_of_mem (List.mem_map_of_mem (f := List.length) hl)
  have h₂ := List.le_sum_of_mem
    (List.mem_map_of_mem (f := fun f : List ℕ × List (List RItem) × ℕ => f.2.1.flatten.length) hf)
  omega

/-! ## The tokens -/

/-- **The tokens of a record of the run from a few of its fields**: with the invariants of the run, its letters
listed and its bank wires, the dart code, the trees, the free numbers of the expressions, the roots of the trees of
the vertices, the exponent and the counts of the parts at most `X`, the tokens are at most `6 X + 3`. -/
theorem tokens_allLe_of_parts {K : RecordKit} {letters : List ℕ} {r : Record} (hI : RunInv K r)
    (hon : ∀ p < r.program.length, MagicBlocks.OnWord letters (r.program.word p)) {X : ℕ} (hX : 16 ≤ X)
    (hlet : ∀ a ∈ letters, a ≤ X) (hbank : ∀ s N, K.bank s (K.wire N) → N ≤ X)
    (hcount : r.graph.count ≤ X) (hleft : ∀ x ∈ r.graph.left, x ≤ X) (hright : ∀ x ∈ r.graph.right, x ≤ X)
    (hnames : ∀ x ∈ r.graph.cornerNames, x ≤ X) (hgw : r.graph.width ≤ X)
    (hroot : ∀ v ∈ r.vertexTrees, v.1 ≤ X) (htree : ∀ t ∈ r.rtrees, t.Payload X)
    (hexpr : ∀ e ∈ r.exprs, e.FreeLe X) (hq : r.q ≤ X)
    (hlen : r.vertexTrees.length + r.treeNodes + r.stretches.length + r.hangingTrees + r.faceDarts + r.faceEntries +
      r.items + r.program.length + r.exprs.length + K.arity ≤ X) :
    AllLe (6 * X + 3) r.tokens := by
  have hX1 : 1 ≤ 6 * X + 3 := by omega
  have hfl := faces_length_le hI
  have hml := forms_length_le hI
  have hgw' := hgw
  unfold DartCode.width at hgw'
  rw [tokens_allLe_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega⟩
  · -- the dart code
    simp only [DartCode.code, allLe_pairCode, allLe_natCode]
    refine ⟨by omega, (allLe_listCode _ _).2 ⟨by omega, fun x hx => by simpa using (hleft x hx).trans (by omega)⟩,
      (allLe_listCode _ _).2 ⟨by omega, fun x hx => by simpa using (hright x hx).trans (by omega)⟩,
      (allLe_listCode _ _).2 ⟨by omega, fun x _ => allLe_boolCode hX1 x⟩,
      (allLe_listCode _ _).2 ⟨by omega, fun x _ => allLe_boolCode hX1 x⟩,
      (allLe_listCode _ _).2 ⟨by omega, fun x hx => by simpa using (hnames x hx).trans (by omega)⟩⟩
  · -- the trees of the vertices
    refine (allLe_listCode _ _).2 ⟨by omega, fun v hv => ?_⟩
    simp only [allLe_pairCode, allLe_natCode]
    have ht := allLe_code_of_payload (htree v.2 (List.mem_append_left _ (List.mem_map_of_mem hv)))
    have hn := tree_nodes_le_vertex hv
    exact ⟨(hroot v hv).trans (by omega), ht.mono (by omega)⟩
  · -- the stretches
    refine (allLe_listCode _ _).2 ⟨by omega, fun s hs => ?_⟩
    simp only [allLe_pairCode, allLe_natCode]
    have hk := hI.stretchesKeyed.2 s hs
    refine ⟨by omega, (allLe_listCode _ _).2 ⟨by have := hang_length_le hs; omega, fun t ht => ?_⟩⟩
    simp only [allLe_pairCode]
    have hm : t.2 ∈ r.rtrees := List.mem_append_right _ (List.mem_flatMap.2 ⟨s, hs, List.mem_map_of_mem ht⟩)
    have hc := allLe_code_of_payload (htree t.2 hm)
    have hn := tree_nodes_le_stretch hs ht
    exact ⟨allLe_boolCode hX1 _, hc.mono (by omega)⟩
  · -- the faces
    refine (allLe_listCode _ _).2 ⟨by omega, fun f hf => ?_⟩
    simp only [allLe_pairCode, allLe_natCode]
    obtain ⟨its, hl, -⟩ := hI.contentItems f hf
    have hc := exprLegs_lt hl
    refine ⟨(allLe_listCode _ _).2 ⟨by have := face_darts_le hf; omega, fun i hi => ?_⟩,
      (allLe_listCode _ _).2 ⟨by have := face_entries_le hf; omega, fun l hl' => ?_⟩, by omega⟩
    · have := hI.facesNodup.2.1 f hf i hi
      simp only [allLe_natCode]; omega
    · refine (allLe_listCode _ _).2 ⟨by have := face_entry_le hf hl'; omega, fun it hit => ?_⟩
      have hmem : it ∈ r.allItems := List.mem_flatMap.2 ⟨f, hf, List.mem_flatten.2 ⟨l, hl', hit⟩⟩
      obtain ⟨t, ht, hit'⟩ := List.mem_flatMap.1 (hI.itemsOfTrees it hmem)
      obtain ⟨h1, h2⟩ := ritems_payload t (htree t ht) it hit'
      exact ritem_allLe hX1 it (by omega) (by omega)
  · -- the program
    refine (allLe_listCode _ _).2 ⟨by omega, fun w hw => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
    have hb := hI.backward i hi
    simp only [wordNodeCode, Function.comp_apply, allLe_pairCode, allLe_natCode]
    cases h : r.program[i] with
    | empty => simp [wordNodeFields]
    | letter a o =>
        have hwd := word_letter r.program i hi a o h
        have ha : a ∈ letters := by
          have := hon i hi (a, o) (by rw [hwd]; simp)
          simpa using this
        have := hlet a ha
        have := Bool.toNat_le o
        simp only [wordNodeFields]; omega
    | cat x y =>
        rw [h] at hb
        simp only [wordNodeFields]; omega
    | dual x =>
        rw [h] at hb
        simp only [wordNodeFields]; omega
  · -- the expressions
    refine (allLe_listCode _ _).2 ⟨by omega, fun e he => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    refine (enode_code_allLe (X := 6 * X + 3) (L := r.program.length) (by omega) _ (fun c hc => ?_)
      (hI.exprsBelow _ he) (by omega) ((hexpr _ he).mono (by omega)) ?_)
    · have := hI.exprBackward i hi c hc; omega
    · rintro t s g (hf | hf)
      · have ha := hI.fixedArity _ he
        rw [hf] at ha
        have hb := hI.exprsBelow _ he
        rw [hf] at hb
        have h₁ := length_le_legWord hI.wordsNonempty s hb.1
        have h₂ := length_le_legWord hI.wordsNonempty g hb.2
        simp only at ha
        omega
      · have ha := hI.fixedArity _ he
        rw [hf] at ha
        have hb := hI.exprsBelow _ he
        rw [hf] at hb
        have h₁ := length_le_legWord hI.wordsNonempty s hb.1
        have h₂ := length_le_legWord hI.wordsNonempty g hb.2
        simp only at ha
        omega
  · -- the forms
    refine (allLe_listCode _ _).2 ⟨by omega, fun fm hfm => ?_⟩
    obtain ⟨src, tgt, h₁, h₂⟩ := hI.formItems fm hfm
    have hn := exprLegs_lt h₁
    have hm := exprLegs_lt h₂
    obtain ⟨hR, hL⟩ := hI.formsInBanks fm hfm
    exact bvform_allLe hX1 fm (by omega) (fun N hN => (hbank _ N (hR N hN)).trans (by omega))
      (fun N hN => (hbank _ N (hL N hN)).trans (by omega)) (by omega)

end SymPlGH.Paper.Section14Record
