module

public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerValueIsoBuild

/-!
# The number of edges of a correct plane tree code

Lemma 17.26 (the tree), Theorem 17.23. The edges counted by the compiled scalar (the down
steps and the caps) are the edges of the graph of a correct plane tree code
(`compiledEdgeCount_of_correct`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Geometry PlanarCounting.Statement

/-- Counting the entries satisfying `p` is counting the positions. -/
theorem filter_length_range {α : Type} (p : α → Prop) [DecidablePred p] (d : α) : ∀ l : List α,
    (l.filter fun a => p a).length = ((List.range l.length).filter fun j => p (l.getD j d)).length
  | [] => rfl
  | a :: l => by
    have ih := filter_length_range p d l
    simp only [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_map,
      Function.comp_def]
    by_cases ha : p a <;> simp [ha, ih]

/-- A cap run that consumes the whole word has an even number of caps. -/
theorem capRun_length : ∀ (caps : List ℕ) (word : List (ℕ × VertexCode)),
    capRun word caps = some [] → word.length = 2 * caps.length
  | [], word, h => by simp [capRun] at h; simp [h]
  | e :: rest, word, h => by
    simp only [capRun] at h
    cases hcs : capStep word e with
    | none => rw [hcs] at h; simp at h
    | some w' =>
      rw [hcs, Option.bind_some] at h
      have ih := capRun_length rest w' h
      unfold capStep at hcs
      dsimp only at hcs
      split at hcs
      · rename_i x hx
        split_ifs at hcs with hc
        cases hcs
        have hi1 := (List.getElem?_eq_some_iff.mp hx).1
        rw [List.length_eraseIdx, List.length_eraseIdx] at ih
        simp only [List.length_cons]
        split_ifs at ih <;> simp_all <;> omega
      · simp at hcs

variable {g : GraphCode} {code : PlaneTreeCode}

/-- **The edges counted by the compiled scalar are the edges of the graph.** -/
theorem compiledEdgeCount_of_correct
    (hc : PlaneTreeCorrectOn (farOne g.edges) ((List.range g.vertices).map fun i => (false, i))
      g.edges.length (legsOne g.edges) code) :
    compiledEdgeCount code = g.edges.length := by
  have hv : ValidWalk code.2.1 := validWalk_of_correct hc
  obtain ⟨st, hst, -, -, hdowns, -, hfar⟩ :=
    walk_names (farOne g.edges) code.1 hv hc.replays code.2.1.length le_rfl
  rw [List.take_length] at hst
  have hnd := hc.downs_nodup st hst
  have hlegP := hc.legs st hst
  have hcaps := capRun_length _ _ (hc.caps st hst)
  -- the down steps
  have hd : (code.2.1.filter fun s => s.1 = 0).length = st.downs.length := by
    rw [hdowns, List.length_map, filter_length_range (fun s : WalkStep => s.1 = 0) (0, 0)]
    rfl
  -- the legs
  have hlegsOne_len : ∀ e ∈ (List.range g.edges.length).filter (fun e => e ∉ st.downs),
      (legsOne g.edges e).length = 2 := by
    intro e he
    have heE := List.mem_range.mp (List.mem_filter.mp he).1
    simp [legsOne, List.getElem?_eq_getElem heE]
  have hlen_flat : ∀ L : List ℕ, (∀ e ∈ L, (legsOne g.edges e).length = 2) →
      (L.flatMap (legsOne g.edges)).length = 2 * L.length := by
    intro L hL
    induction L with
    | nil => rfl
    | cons e L ih =>
      rw [List.flatMap_cons, List.length_append, hL e List.mem_cons_self,
        ih (fun x hx => hL x (List.mem_cons_of_mem _ hx)), List.length_cons]
      ring
  have hlegs_len := hlegP.length_eq
  rw [hlen_flat _ hlegsOne_len] at hlegs_len
  -- the tree edges are among the edges
  have hdown_lt : ∀ e ∈ st.downs, e < g.edges.length := by
    intro e he
    rw [hdowns] at he
    obtain ⟨d, hdm, rfl⟩ := List.mem_map.mp he
    obtain ⟨hdlt, hd0⟩ := List.mem_filter.mp hdm
    obtain ⟨a, b, hab, -⟩ := farOne_some (hfar d (List.mem_range.mp hdlt) (by simpa using hd0))
    by_contra hne
    rw [List.getElem?_eq_none (by omega)] at hab
    simp at hab
  have hsplit := List.length_eq_length_filter_add (l := List.range g.edges.length)
    (fun e => decide (e ∈ st.downs))
  have hin : ((List.range g.edges.length).filter fun e => decide (e ∈ st.downs)).length =
      st.downs.length := by
    refine (List.perm_ext_iff_of_nodup (List.nodup_range.filter _) hnd |>.mpr fun e => ?_).length_eq
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hdown_lt e h, h⟩⟩
  have hout : ((List.range g.edges.length).filter fun e => !decide (e ∈ st.downs)) =
      (List.range g.edges.length).filter fun e => e ∉ st.downs := by
    congr 1
  unfold compiledEdgeCount
  rw [hd, List.length_range] at *
  rw [hout] at hsplit
  omega

end SymPlGH.Evaluation.Ordinary.TypedRecord
