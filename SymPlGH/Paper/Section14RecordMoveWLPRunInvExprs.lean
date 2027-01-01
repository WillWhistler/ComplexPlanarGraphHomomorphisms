module

public import SymPlGH.Paper.Section14RecordMoveWLPRunInvRefs

/-!
# The references of the expressions after the move at an unshaded doubled leaf (proof of Lemma 14.23)

After the move (`wlpStep`) the expressions are those of the record, of the emitted vector, and of the content of the
face beyond (`wlpContent`). When the record with the emitted vector refers backwards and linearly, the stored form of
the old content of the face beyond and the form of the emitted vector are free and apart, and the contents of the
other faces are free and apart from them, the expressions after the move refer backwards and linearly and the
contents of the faces are free (`wlpStep_refs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

variable {K : RecordKit} {Kt : SymPlGH.Decision.Even.Open.OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop}
  {Gen : NVal → Prop} {ops : KitFormOps K Kt letters bank Gen} {lk : LeafEmission} {r r' : Record} {d : ℕ}

/-- The record with the program and the expressions of the emitted vector. -/
abbrev Record.wlpS₀ (lk : LeafEmission) (r : Record) (d : ℕ) : Record :=
  { r with program := r.program ++ lk.prog r d, exprs := r.exprs ++ lk.exprs r d }

/-- The stored form of the old content of the face beyond. -/
abbrev Record.wlpFρ (r : Record) (d : ℕ) : BVForm :=
  (r.forms.find? fun h => decide (h.node = (r.faceWith (r.graph.leafKi d)).2.2)).getD
    ⟨(r.faceWith (r.graph.leafKi d)).2.2, none, none, 0⟩

/-- The form of the emitted vector. -/
abbrev Record.wlpFE (lk : LeafEmission) (r : Record) (d : ℕ) : BVForm :=
  (lk.forms r d).getLastD ⟨(r.exprs ++ lk.exprs r d).length - 1, none, none, 0⟩

/-- **The expressions and the faces after the move**, with the content of the face beyond. -/
theorem wlpStep_content_eq (h : wlpStep ops lk r d = some r') :
    ∃ U cz th, hubSplit (r.vertexTreeAt (r.graph.leafR₂ d)) = some (U, cz, th) ∧
      ∃ new, r'.exprs = (wlpContent ops lk r d U new).1.exprs ∧
        ∃ E : (List ℕ × List (List RItem) × ℕ) → List (List RItem),
          r'.faces = r.faces.filterMap (fun f => if d ∈ f.1 then none
            else if r.graph.leafKi d ∈ f.1 then
              some (f.1.map (r.graph.leafRank d), E f, (wlpContent ops lk r d U new).2.node)
            else some (f.1.map (r.graph.leafRank d), f.2.1, f.2.2)) := by
  unfold wlpStep at h
  rcases hs : hubSplit (r.vertexTreeAt (r.graph.leafR₂ d)) with _ | ⟨U, cz, th⟩
  · simp only [hs] at h; exact absurd h (by simp)
  · simp only [hs, Option.some.injEq] at h
    subst h
    exact ⟨U, cz, th, rfl, _, rfl, _, rfl⟩

theorem filterMap_eq_flatMap_wlp {α β : Type} (g : α → Option β) (l : List α) :
    l.filterMap g = l.flatMap fun a => (g a).toList := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : g a <;> simp [h, ih]

/-- **The references after the move.** -/
theorem wlpStep_refs (h : wlpStep ops lk r d = some r') (hfn : (r.faces.flatMap Prod.fst).Nodup)
    (hY : r.faceWith (r.graph.leafKi d) ∈ r.faces ∧ r.graph.leafKi d ∈ (r.faceWith (r.graph.leafKi d)).1 ∧
      d ∉ (r.faceWith (r.graph.leafKi d)).1)
    (hL₀ : (r.wlpS₀ lk d).ExprsLinear) (hB₀ : (r.wlpS₀ lk d).ExprsBackward)
    (hρF : (r.wlpS₀ lk d).FreeForm (r.wlpFρ d)) (hEF : (r.wlpS₀ lk d).FreeForm (r.wlpFE lk d))
    (d₁ : (r.wlpFE lk d).node ≠ (r.wlpFρ d).node) (d₂ : (r.wlpFE lk d).node ≠ (r.wlpFρ d).map)
    (d₃ : (r.wlpFE lk d).map ≠ (r.wlpFρ d).node) (d₄ : (r.wlpFE lk d).map ≠ (r.wlpFρ d).map)
    (hcn : (r.faces.map fun f => f.2.2).Nodup)
    (hcont : ∀ f ∈ r.faces, d ∉ f.1 → r.graph.leafKi d ∉ f.1 → f.2.2 < (r.wlpS₀ lk d).exprs.length ∧
      f.2.2 ∉ (r.wlpS₀ lk d).allRefs ∧
      f.2.2 ∉ [(r.wlpFρ d).node, (r.wlpFρ d).map, (r.wlpFE lk d).node, (r.wlpFE lk d).map]) :
    r'.ExprsLinear ∧ r'.ExprsBackward ∧ r'.ContentsFree := by
  obtain ⟨U, cz, th, -, new, hex, E, hf⟩ := wlpStep_content_eq h
  have S := content_chain_free ops hB₀ hρF hEF d₁ d₂ d₃ d₄ ((r.wlpPre d).map r.wlpItemPair)
    ((new ++ r.wlpSuf d U).map r.wlpItemPair) (itemsLetters (r.program ++ lk.prog r d) new) U
  have hlast := content_chain_last ops (r.wlpS₀ lk d) (r.wlpFρ d) (r.wlpFE lk d) ((r.wlpPre d).map r.wlpItemPair)
    ((new ++ r.wlpSuf d U).map r.wlpItemPair) (itemsLetters (r.program ++ lk.prog r d) new) U
  change StepFree (r.wlpS₀ lk d) _ (wlpContent ops lk r d U new) at S
  change (wlpContent ops lk r d U new).2.node + 1 = (wlpContent ops lk r d U new).1.exprs.length at hlast
  set x := wlpContent ops lk r d U new
  have hB' : x.1.ExprsBackward := S.2.1 hB₀
  have hL' : x.1.ExprsLinear := S.1 hL₀
  have eLin : r'.ExprsLinear ↔ x.1.ExprsLinear := by
    unfold Record.ExprsLinear; rw [hex]
  have eBk : r'.ExprsBackward ↔ x.1.ExprsBackward := by
    unfold Record.ExprsBackward; rw [hex]
  have eRefs : r'.exprs.flatMap ENode.refs = x.1.allRefs := by rw [hex]
  refine ⟨eLin.2 hL', eBk.2 hB', ?_, ?_⟩
  · -- the contents are distinct
    have hfY := filter_faces_eq Prod.fst r.faces _ _ hfn hY.1 hY.2.1
    rw [hf, List.map_filterMap, filterMap_eq_flatMap_wlp]
    have p := flatMap_perm_of_filter (fun f => decide (r.graph.leafKi d ∈ f.1))
      (fun f => (Option.map (fun f => f.2.2) (if d ∈ f.1 then none else if r.graph.leafKi d ∈ f.1 then
        some (f.1.map (r.graph.leafRank d), E f, x.2.node) else some (f.1.map (r.graph.leafRank d), f.2.1, f.2.2))).toList)
      r.faces _ hfY
    refine p.nodup_iff.mpr ?_
    simp only [hY.2.2, ite_false, hY.2.1, ite_true, Option.map_some, Option.toList_some]
    rw [List.nodup_append]
    refine ⟨?_, List.nodup_singleton _, ?_⟩
    · have e : (r.faces.flatMap fun f => if decide (r.graph.leafKi d ∈ f.1) = true then [] else
          (Option.map (fun f => f.2.2) (if d ∈ f.1 then none else if r.graph.leafKi d ∈ f.1 then
            some (f.1.map (r.graph.leafRank d), E f, x.2.node)
            else some (f.1.map (r.graph.leafRank d), f.2.1, f.2.2))).toList) =
          ((r.faces.filter fun f => !(decide (r.graph.leafKi d ∈ f.1) || decide (d ∈ f.1))).map fun f => f.2.2) := by
        generalize r.faces = l
        induction l with
        | nil => rfl
        | cons f fs ih =>
          rw [List.flatMap_cons, List.filter_cons, ih]
          by_cases hk : r.graph.leafKi d ∈ f.1 <;> by_cases hd : d ∈ f.1 <;> simp [hk, hd]
      rw [e]
      exact hcn.sublist ((List.filter_sublist).map _)
    · intro a ha b hb e
      simp only [List.mem_singleton] at hb
      subst hb
      rw [List.mem_flatMap] at ha
      obtain ⟨f, hfm, ha⟩ := ha
      by_cases hk : r.graph.leafKi d ∈ f.1
      · simp [hk] at ha
      · by_cases hd : d ∈ f.1
        · simp [hk, hd] at ha
        · simp only [hk, hd, decide_false, ite_false, Option.map_some, Option.toList_some, List.mem_singleton,
            Bool.false_eq_true] at ha
          subst ha
          have := (hcont f hfm hd hk).1
          have hg := content_chain_grow ops (r.wlpS₀ lk d) (r.wlpFρ d) (r.wlpFE lk d) ((r.wlpPre d).map r.wlpItemPair)
            ((new ++ r.wlpSuf d U).map r.wlpItemPair) (itemsLetters (r.program ++ lk.prog r d) new) U
          change (r.wlpS₀ lk d).exprs.length + 5 ≤ x.1.exprs.length at hg
          omega
  · -- no node refers to a content
    intro f' hf'
    rw [eRefs]
    rw [hf, List.mem_filterMap] at hf'
    obtain ⟨f, hfm, e⟩ := hf'
    by_cases hd : d ∈ f.1
    · simp [hd] at e
    · by_cases hk : r.graph.leafKi d ∈ f.1
      · simp only [hd, hk, ite_false, ite_true, Option.some.injEq] at e
        subst e
        exact last_not_mem_allRefs hB' hlast
      · simp only [hd, hk, ite_false, Option.some.injEq] at e
        subst e
        obtain ⟨h₁, h₂, h₃⟩ := hcont f hfm hd hk
        exact S.2.2.2.2.1 _ h₁ h₂ h₃

end SymPlGH.Paper.Section14Record
