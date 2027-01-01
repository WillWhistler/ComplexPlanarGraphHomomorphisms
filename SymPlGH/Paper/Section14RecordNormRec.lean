module

public import SymPlGH.Paper.Section14RecordNormRecGaps

/-!
# The normal form of the trees of a record (proof of Lemma 14.23, `Trees`)

`normRec r` brings every tree of the record `r` to normal form, the trees of the vertices first and then the hanging
trees of the stretches (`normList`), from the program of the record and a key above all keys of its trees and
readings (`Record.normKey`). The trees are put back in their places (`fillVerts`, `fillStretches`), the program is
the program after the normal forms, and every entry of every reading follows the steps (`NormStep.applyAll`). The
graph, the expressions, the forms and the exponent stay.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-- **A key above all keys of the trees and the readings of a record.** -/
def Record.normKey (r : Record) : ℕ := ((r.trees.flatMap RTree.keys) ++ (r.allItems.map RItem.key)).foldr max 0 + 1

theorem lt_foldr_max_succ : ∀ (l : List ℕ), ∀ κ ∈ l, κ < l.foldr max 0 + 1
  | [], κ, h => by simp at h
  | a :: l, κ, h => by
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := lt_foldr_max_succ l κ h; omega

theorem Record.lt_normKey_trees (r : Record) {κ : ℕ} (h : κ ∈ r.trees.flatMap RTree.keys) : κ < r.normKey :=
  lt_foldr_max_succ _ κ (List.mem_append_left _ h)

theorem Record.lt_normKey_items (r : Record) {it : RItem} (h : it ∈ r.allItems) : it.key < r.normKey :=
  lt_foldr_max_succ _ _ (List.mem_append_right _ (List.mem_map_of_mem h))

/-! ## Putting the trees back -/

/-- The trees of the vertices replaced, in order. -/
def fillVerts : List (ℕ × RTree) → List RTree → List (ℕ × RTree)
  | [], _ => []
  | v :: vs, [] => v :: vs
  | v :: vs, t :: ts => (v.1, t) :: fillVerts vs ts

/-- The hanging trees of a stretch replaced, in order. -/
def fillHang : List (Bool × RTree) → List RTree → List (Bool × RTree)
  | [], _ => []
  | h :: hs, [] => h :: hs
  | h :: hs, t :: ts => (h.1, t) :: fillHang hs ts

/-- The hanging trees of the stretches replaced, in order. -/
def fillStretches : List (ℕ × List (Bool × RTree)) → List RTree → List (ℕ × List (Bool × RTree))
  | [], _ => []
  | s :: ss, ts => (s.1, fillHang s.2 ts) :: fillStretches ss (ts.drop s.2.length)

section Fill

variable {P : RTree → RTree → Prop}

theorem fillVerts_rel : ∀ (vs : List (ℕ × RTree)) (ts rest : List RTree), List.Forall₂ P (vs.map Prod.snd) ts →
    List.Forall₂ (fun v v' => v.1 = v'.1 ∧ P v.2 v'.2) vs (fillVerts vs (ts ++ rest)) ∧
      (fillVerts vs (ts ++ rest)).map Prod.snd = ts
  | [], [], _, .nil => ⟨.nil, rfl⟩
  | v :: vs, t :: ts, rest, .cons h hs => by
    obtain ⟨h₁, h₂⟩ := fillVerts_rel vs ts rest hs
    exact ⟨.cons ⟨rfl, h⟩ h₁, by simp [fillVerts, h₂]⟩

theorem fillHang_rel : ∀ (hs : List (Bool × RTree)) (ts rest : List RTree), List.Forall₂ P (hs.map Prod.snd) ts →
    List.Forall₂ (fun h h' => h.1 = h'.1 ∧ P h.2 h'.2) hs (fillHang hs (ts ++ rest)) ∧
      (fillHang hs (ts ++ rest)).map Prod.snd = ts ∧ (ts ++ rest).drop hs.length = rest
  | [], [], rest, .nil => ⟨.nil, rfl, rfl⟩
  | h :: hs, t :: ts, rest, .cons hp hr => by
    obtain ⟨h₁, h₂, h₃⟩ := fillHang_rel hs ts rest hr
    exact ⟨.cons ⟨rfl, hp⟩ h₁, by simp [fillHang, h₂], by simpa using h₃⟩

theorem fillStretches_rel : ∀ (ss : List (ℕ × List (Bool × RTree))) (ts : List RTree),
    List.Forall₂ P (ss.flatMap fun s => s.2.map Prod.snd) ts →
    List.Forall₂ (fun s s' => s.1 = s'.1 ∧ List.Forall₂ (fun h h' => h.1 = h'.1 ∧ P h.2 h'.2) s.2 s'.2) ss
        (fillStretches ss ts) ∧
      (fillStretches ss ts).flatMap (fun s => s.2.map Prod.snd) = ts
  | [], ts, h => by
    simp only [List.flatMap_nil] at h
    obtain rfl := List.forall₂_nil_left_iff.mp h
    exact ⟨.nil, rfl⟩
  | s :: ss, ts, h => by
    simp only [List.flatMap_cons] at h
    obtain ⟨A, B, rfl, hA, hB⟩ := forall₂_split _ _ h
    obtain ⟨h₁, h₂, h₃⟩ := fillHang_rel s.2 A B hA
    obtain ⟨k₁, k₂⟩ := fillStretches_rel ss B hB
    refine ⟨.cons ⟨rfl, h₁⟩ (by rw [h₃]; exact k₁), ?_⟩
    simp only [fillStretches, List.flatMap_cons, h₂, h₃, k₂]

end Fill

theorem normList_length : ∀ (ts : List RTree) (s : WordProgram × ℕ), (normList ts s).1.length = ts.length
  | [], _ => rfl
  | t :: ts, s => by simp [normList, normList_length ts]

/-! ## The record -/

/-- The normal forms of the trees of a record, from its program and a fresh key. -/
def normRun (r : Record) : List RTree × (WordProgram × ℕ) × List NormStep :=
  normList r.trees (r.program, r.normKey)

/-- **The normal form of the trees of a record** (proof of Lemma 14.23, `Trees`). -/
def normRec (r : Record) : Record :=
  { r with
    vertexTrees := fillVerts r.vertexTrees (normRun r).1
    stretches := fillStretches r.stretches ((normRun r).1.drop r.vertexTrees.length)
    faces := r.faces.map fun f => (f.1, f.2.1.map (NormStep.applyAll (normRun r).2.2), f.2.2)
    program := (normRun r).2.1.1 }

theorem Record.rtrees_eq_trees (r : Record) : r.rtrees = r.trees := rfl

/-- **The trees of the vertices and of the stretches, put back.** -/
theorem normRec_fill {P : RTree → RTree → Prop} (r : Record) (h : List.Forall₂ P r.trees (normRun r).1) :
    List.Forall₂ (fun v v' => v.1 = v'.1 ∧ P v.2 v'.2) r.vertexTrees (normRec r).vertexTrees ∧
      List.Forall₂ (fun s s' => s.1 = s'.1 ∧ List.Forall₂ (fun h h' => h.1 = h'.1 ∧ P h.2 h'.2) s.2 s'.2)
        r.stretches (normRec r).stretches ∧
      (normRec r).trees = (normRun r).1 := by
  have h' := h
  unfold Record.trees at h'
  obtain ⟨A, B, e, hA, hB⟩ := forall₂_split _ _ h'
  have hl : A.length = r.vertexTrees.length := by rw [← hA.length_eq]; simp
  obtain ⟨v₁, v₂⟩ := fillVerts_rel r.vertexTrees A B hA
  have hd : (A ++ B).drop r.vertexTrees.length = B := by rw [← hl]; simp
  obtain ⟨s₁, s₂⟩ := fillStretches_rel r.stretches B hB
  simp only [normRec, Record.trees, e, hd]
  exact ⟨v₁, s₁, by rw [v₂, s₂]⟩

end SymPlGH.Paper.Section14Record
