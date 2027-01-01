module

public import SymPlGH.Paper.Section14RecordProgramOpsM2TokensOld
public import SymPlGH.Paper.Section14RecordNormRec
public import SymPlGH.Paper.Section14RecordRunTokens

/-!
# The numbers of the trees after the normal form (proof of Lemma 14.23)

The normal forms of a list of trees one after the other (`normList`), from a program and a key, write trees whose
numbers are at most the bound `M` of the tokens of the trees, plus the key, the nodes of the program, and twelve for
each token of the trees (`normList_payload`); the program grows by at most nine nodes and the key by at most three for
each token. So the trees of the normal form of a record (`normRec`) have their numbers at most `2 M + |ws| + 4 + 12 C`
for the nodes `|ws|` of its program and the tokens `C` of its trees, when its tokens of trees and its keys of items are
at most `M` (`normRec_payload`); its program grows (`normRec_program`) and its other fields stay.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-- The tokens of a list of trees. -/
def treesCode (ts : List RTree) : ℕ := (ts.map fun t => t.code.length).sum

theorem treesCode_cons (t : RTree) (ts : List RTree) : treesCode (t :: ts) = t.code.length + treesCode ts := by
  simp [treesCode]

/-- **The normal forms of a list of trees keep the bounds of their numbers.** -/
theorem normList_payload {M : ℕ} (hM : 1 ≤ M) : ∀ (ts : List RTree) (s : WordProgram × ℕ),
    (∀ t ∈ ts, AllLe M t.code) →
      (∀ u ∈ (normList ts s).1, u.Payload (M + s.2 + s.1.length + 3 + 12 * treesCode ts)) ∧
      (∃ more : WordProgram, (normList ts s).2.1.1 = s.1 ++ more ∧ more.length ≤ 9 * treesCode ts) ∧
      (normList ts s).2.1.2 ≤ s.2 + 3 * treesCode ts
  | [], s, _ => ⟨fun u hu => by simp [normList] at hu, ⟨[], by simp [normList], by simp⟩, by simp [normList]⟩
  | t :: ts, s, h => by
    obtain ⟨ws, k⟩ := s
    obtain ⟨hV, hS⟩ := norm_bounds t ws k M hM (h t (by simp))
    obtain ⟨hP, -, -, -⟩ := hV
    obtain ⟨more, hm, hml, -, hk⟩ := hS
    have IH := normList_payload hM ts (t.norm (ws, k)).2.1 fun u hu => h u (by simp [hu])
    obtain ⟨IH₁, ⟨more', hm', hml'⟩, IH₃⟩ := IH
    have hc := treesCode_cons t ts
    have hlen : (t.norm (ws, k)).2.1.1.length ≤ ws.length + 9 * t.code.length := by
      rw [hm, List.length_append]; omega
    refine ⟨fun u hu => ?_, ⟨more ++ more', ?_, ?_⟩, ?_⟩
    · simp only [normList, List.mem_cons] at hu
      rcases hu with rfl | hu
      · exact hP.mono (by simp only []; unfold normP; omega)
      · exact (IH₁ u hu).mono (by simp only []; omega)
    · simp only [normList]; rw [hm', hm, List.append_assoc]
    · simp only [List.length_append]; omega
    · simp only [normList]; omega

theorem normList_length' : ∀ (ts : List RTree) (s : WordProgram × ℕ), (normList ts s).1.length = ts.length
  | [], _ => rfl
  | t :: ts, s => by simp [normList, normList_length' ts]

/-- **The trees of the normal form of a record** are the normal forms of its trees. -/
theorem normRec_trees (r : Record) : (normRec r).rtrees = (normRun r).1 := by
  have h : List.Forall₂ (fun _ _ => True) r.trees (normRun r).1 := by
    refine List.forall₂_iff_get.2 ⟨?_, fun _ _ _ => trivial⟩
    simp [normRun, normList_length']
  exact (normRec_fill r h).2.2

theorem normKey_le {r : Record} {M : ℕ} (ht : ∀ t ∈ r.trees, AllLe M t.code) (hk : ∀ it ∈ r.allItems, it.key ≤ M) :
    r.normKey ≤ M + 1 := by
  unfold Record.normKey
  have : ((r.trees.flatMap RTree.keys) ++ (r.allItems.map RItem.key)).foldr max 0 ≤ M := by
    refine foldr_max_le fun x hx => ?_
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨t, ht', hk'⟩ := List.mem_flatMap.1 hx
      exact keys_payload t (payload_of_code t (ht t ht')) x hk'
    · obtain ⟨it, hit, rfl⟩ := List.mem_map.1 hx
      exact hk it hit
  omega

/-- **The numbers of the trees after the normal form of a record**: at most `2 M + |ws| + 4 + 12 C`, for tokens of
trees and keys of items at most `M`, `|ws|` nodes of the program and `C` tokens of trees. -/
theorem normRec_payload {r : Record} {M : ℕ} (hM : 1 ≤ M) (ht : ∀ t ∈ r.trees, AllLe M t.code)
    (hk : ∀ it ∈ r.allItems, it.key ≤ M) :
    ∀ t ∈ (normRec r).rtrees, t.Payload (2 * M + r.program.length + 4 + 12 * treesCode r.trees) := by
  intro t hmem
  rw [normRec_trees] at hmem
  have hK := normKey_le ht hk
  have := (normList_payload hM r.trees (r.program, r.normKey) ht).1 t hmem
  exact this.mono (by simp only at *; omega)

/-- **The program of the normal form of a record grows**, by at most nine nodes for each token of its trees. -/
theorem normRec_program {r : Record} {M : ℕ} (hM : 1 ≤ M) (ht : ∀ t ∈ r.trees, AllLe M t.code) :
    ∃ more : WordProgram, (normRec r).program = r.program ++ more ∧ more.length ≤ 9 * treesCode r.trees :=
  (normList_payload hM r.trees (r.program, r.normKey) ht).2.1

/-- **The program of the normal form of a record grows.** -/
theorem normRec_program_ext (r : Record) : ∃ more : WordProgram, (normRec r).program = r.program ++ more := by
  obtain ⟨m, hm, -⟩ := normRec_program (r := r) (M := (r.trees.flatMap RTree.code).foldr max 0 + 1) (by omega)
    (fun t ht y hy => (le_foldr_max_nat (List.mem_flatMap.2 ⟨t, ht, hy⟩)).trans (by omega))
  exact ⟨m, hm⟩

theorem normRec_graph (r : Record) : (normRec r).graph = r.graph := rfl
theorem normRec_exprs (r : Record) : (normRec r).exprs = r.exprs := rfl
theorem normRec_forms (r : Record) : (normRec r).forms = r.forms := rfl
theorem normRec_q (r : Record) : (normRec r).q = r.q := rfl
theorem normRec_faces_length (r : Record) : (normRec r).faces.length = r.faces.length := by simp [normRec]

/-- The tokens of the trees are at most five for each node. -/
theorem treesCode_le (ts : List RTree) : treesCode ts ≤ 5 * (ts.map RTree.nodes).sum := by
  induction ts with
  | nil => simp [treesCode]
  | cons t ts ih =>
    have := RTree.code_length_le t
    simp only [treesCode, List.map_cons, List.sum_cons] at ih ⊢
    omega

/-! ## Nodes of the expressions -/

/-- **The free numbers of a node of the expressions are tokens of it.** -/
theorem freeLe_of_code {X : ℕ} {e : ENode} (h : AllLe X e.code) : e.FreeLe X := by
  cases e <;>
    simp only [ENode.code, ENode.fields, enodeFieldsCode, Function.comp_apply, allLe_pairCode, allLe_natCode,
      allLe_listCode_nat, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq,
      ENode.FreeLe] at h ⊢ <;> try omega
  case detached t w =>
    refine ⟨h.2.1.2, ?_⟩
    have h' := h.2.2.2.2
    intro y hy
    exact h' y (by simp [optCode, hy])

end SymPlGH.Paper.Section14Record
