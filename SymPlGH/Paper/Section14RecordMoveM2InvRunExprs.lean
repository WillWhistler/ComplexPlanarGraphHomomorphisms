module

public import SymPlGH.Paper.Section14RecordMoveM2InvRun

/-!
# The invariants of the expressions after the contraction (Lemma 14.8 on records, proof of Lemma 14.23)

From the invariants of the run at the record before the contraction: the expressions after it extend the old ones
(`m2Core_extends`), refer to earlier nodes (`m2Core_exprsBackward`), each node at most once (`m2Core_exprsLinear`),
typecheck at their composites (`m2Core_exprTyped`), and have their fixed tensors at few letters (`m2Core_fixedArity`).
The facts used about the face of `ra`: it is a face of the record (`hface`), and its content has a base-vector form
(`hform`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

variable {K : RecordKit} {r r' : Record} {d : ℕ}

/-! ## Facts of the record before the move -/

/-- A node with items is a node of the expressions. -/
theorem lt_of_exprLegs_some {i : ℕ} {x : List Item × List Item} (h : r.exprLegs K i = some x) :
    i < r.exprs.length := by
  by_contra hi
  unfold Record.exprLegs at h
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [legsFrom_eq, length_foldApp]; omega)] at h
  cases h

/-- The nodes that the expressions refer to are nodes of the expressions. -/
theorem lt_of_mem_refs (hBk : r.ExprsBackward) {j : ℕ} (hj : j ∈ r.exprs.flatMap ENode.refs) : j < r.exprs.length := by
  obtain ⟨e, he, hj⟩ := List.mem_flatMap.mp hj
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  exact lt_trans (hBk i hi j hj) hi

/-- **The face of `ra` is a face of the record** when some face contains `ra`. -/
theorem m2CupFace_mem (hface : ∃ f ∈ r.faces, r.m2Ra d ∈ f.1) :
    r.m2CupFace d ∈ r.faces ∧ r.m2Ra d ∈ (r.m2CupFace d).1 := by
  obtain ⟨f, hf, hra⟩ := hface
  have hs : (r.faces.find? fun f => decide (r.m2Ra d ∈ f.1)).isSome := by
    rw [List.find?_isSome]; exact ⟨f, hf, by simpa using hra⟩
  obtain ⟨f₀, hf₀⟩ := Option.isSome_iff_exists.mp hs
  have hm := List.mem_of_find?_eq_some hf₀
  have hp := List.find?_some hf₀
  simp only [Record.m2CupFace, hf₀, Option.getD_some]
  exact ⟨hm, by simpa using hp⟩

/-- **The form of the content of the face of `ra` is a form of the record** when the content has one. -/
theorem m2Form_mem (hform : ∃ fm ∈ r.forms, fm.node = (r.m2CupFace d).2.2) :
    r.m2Form d ∈ r.forms ∧ (r.m2Form d).node = (r.m2CupFace d).2.2 := by
  obtain ⟨fm, hfm, hn⟩ := hform
  have hs : (r.forms.find? fun fm => fm.node == (r.m2CupFace d).2.2).isSome := by
    rw [List.find?_isSome]; exact ⟨fm, hfm, by simpa using hn⟩
  obtain ⟨f₀, hf₀⟩ := Option.isSome_iff_exists.mp hs
  have hm := List.mem_of_find?_eq_some hf₀
  have hp := List.find?_some hf₀
  simp only [Record.m2Form, hf₀, Option.getD_some]
  exact ⟨hm, by simpa using hp⟩

/-! ## The shape of the new expressions -/

/-- The nodes of a chain of cups are placed cups. -/
theorem mem_cupChain (ws : WordProgram) : ∀ (ps : List ℕ) (a i n : ℕ) (e : ENode), e ∈ cupChain ws ps a i n →
    ∃ p b j, e = .placeCup p b j
  | [], _, _, _, e, h => by simp [cupChain] at h
  | p :: ps, a, i, n, e, h => by
    simp only [cupChain, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨_, _, _, rfl⟩
    · exact mem_cupChain ws ps _ _ _ e h

theorem m2Core_extends (h : m2Core r d = some r') : r.Extends r' :=
  ⟨m2Core_program h, ⟨_, by rw [m2Core_exprs h, List.append_assoc]⟩⟩

theorem length_m2Op_exprs (h : m2Core r d = some r') :
    r'.exprs.length = r.exprs.length + (r.m2Pn d).length + (r.m2Pn d).length := by
  rw [m2Core_exprs h]; simp [length_cupChain]; omega

/-- The node at `n₀ + k` is the `k`-th cup on the content. -/
theorem m2Core_getElem_first (h : m2Core r d = some r') (k : ℕ) (hk : k < (r.m2Pn d).length) :
    ∃ hi : r.exprs.length + k < r'.exprs.length, r'.exprs[r.exprs.length + k] =
      .placeCup ((r.m2Pn d)[k]) (if k = 0 then (r.m2CupFace d).2.2 else r.exprs.length + k - 1)
        (r.m2Pos d + nodesLetters r'.program ((r.m2Pn d).take k)) := by
  have hl := length_m2Op_exprs h
  refine ⟨by omega, ?_⟩
  have e := m2Core_exprs h
  have hk' : k < (cupChain (r.m2Nf d).2.1.1 (r.m2Pn d) (r.m2CupFace d).2.2 (r.m2Pos d) r.exprs.length).length := by
    rw [length_cupChain]; exact hk
  simp only [e]
  rw [List.getElem_append_left (by simp [length_cupChain]; omega), List.getElem_append_right (by omega)]
  simp only [Nat.add_sub_cancel_left]
  rw [getElem_cupChain _ _ _ _ _ k hk', m2Core_program_eq h]

/-- The node at `n₁ + k` is the `k`-th cup on the map of the form. -/
theorem m2Core_getElem_second (h : m2Core r d = some r') (k : ℕ) (hk : k < (r.m2Pn d).length) :
    ∃ hi : r.exprs.length + (r.m2Pn d).length + k < r'.exprs.length,
      r'.exprs[r.exprs.length + (r.m2Pn d).length + k] =
      .placeCup ((r.m2Pn d)[k]) (if k = 0 then (r.m2Form d).map else r.exprs.length + (r.m2Pn d).length + k - 1)
        (r.m2Pos d + nodesLetters r'.program ((r.m2Pn d).take k)) := by
  have hl := length_m2Op_exprs h
  refine ⟨by omega, ?_⟩
  have e := m2Core_exprs h
  have hk' : k < (cupChain (r.m2Nf d).2.1.1 (r.m2Pn d) (r.m2Form d).map (r.m2Pos d)
      (r.exprs.length + (r.m2Pn d).length)).length := by
    rw [length_cupChain]; exact hk
  simp only [e]
  rw [List.getElem_append_right (by simp [length_cupChain])]
  simp only [List.length_append, length_cupChain, Nat.add_sub_cancel_left]
  rw [getElem_cupChain _ _ _ _ _ k hk', m2Core_program_eq h]

/-- A new node of the expressions is a cup of one of the two chains. -/
theorem m2Core_new_cases (h : m2Core r d = some r') (i : ℕ) (hi : i < r'.exprs.length) (hold : r.exprs.length ≤ i) :
    (∃ k, ∃ hk : k < (r.m2Pn d).length, i = r.exprs.length + k) ∨
      ∃ k, ∃ hk : k < (r.m2Pn d).length, i = r.exprs.length + (r.m2Pn d).length + k := by
  have hl := length_m2Op_exprs h
  by_cases h1 : i < r.exprs.length + (r.m2Pn d).length
  · exact Or.inl ⟨i - r.exprs.length, by omega, by omega⟩
  · exact Or.inr ⟨i - r.exprs.length - (r.m2Pn d).length, by omega, by omega⟩

/-! ## The invariants -/

variable (hI : RunInvCore K r) (h : m2Core r d = some r') (hface : ∃ f ∈ r.faces, r.m2Ra d ∈ f.1)
  (hform : ∃ fm ∈ r.forms, fm.node = (r.m2CupFace d).2.2)

include hI hface in
/-- The content of the face of `ra` is a node of the expressions, referred to by none. -/
theorem m2_content_facts : (r.m2CupFace d).2.2 < r.exprs.length ∧
    (r.m2CupFace d).2.2 ∉ r.exprs.flatMap ENode.refs := by
  obtain ⟨hm, -⟩ := m2CupFace_mem hface
  obtain ⟨its, hl⟩ := hI.contentLegs _ hm
  exact ⟨lt_of_exprLegs_some hl, hI.contentsFree.2 _ hm⟩

include hI hface hform in
/-- The map of the form of the content is a node of the expressions, referred to by no node as an argument, and no
content of a face. -/
theorem m2_map_facts : (r.m2Form d).map < r.exprs.length ∧ (r.m2Form d).map ∉ r.exprs.flatMap ENode.argRefs ∧
    ∀ f ∈ r.faces, (r.m2Form d).map ≠ f.2.2 := by
  obtain ⟨hm, -⟩ := m2Form_mem hform
  obtain ⟨src, tgt, -, hl⟩ := hI.formItems _ hm
  obtain ⟨h1, -, h2⟩ := hI.mapsFree _ hm
  exact ⟨lt_of_exprLegs_some hl, h1, h2⟩

/-- The nodes of a chain of cups refer to their arguments only. -/
theorem argRefs_cupChain (ws : WordProgram) (ps : List ℕ) (a i n : ℕ) :
    (cupChain ws ps a i n).flatMap ENode.argRefs = (cupChain ws ps a i n).flatMap ENode.refs := by
  refine List.flatMap_congr fun e he => ?_
  obtain ⟨p, b, j, rfl⟩ := mem_cupChain ws ps a i n e he
  rfl

theorem mapRefs_cupChain (ws : WordProgram) (ps : List ℕ) (a i n : ℕ) :
    (cupChain ws ps a i n).flatMap ENode.mapRefs = [] := by
  refine List.flatMap_eq_nil_iff.mpr fun e he => ?_
  obtain ⟨p, b, j, rfl⟩ := mem_cupChain ws ps a i n e he
  rfl

theorem lt_of_mem_argRefs (hBk : r.ExprsBackward) {j : ℕ} (hj : j ∈ r.exprs.flatMap ENode.argRefs) :
    j < r.exprs.length := by
  obtain ⟨e, he, hj⟩ := List.mem_flatMap.mp hj
  exact lt_of_mem_refs hBk (List.mem_flatMap.mpr ⟨e, he, argRefs_sub_refs e j hj⟩)

include hI h hface hform in
/-- **The expressions after the contraction refer to earlier nodes.** -/
theorem m2Core_exprsBackward : r'.ExprsBackward := by
  have hc := (m2_content_facts hI hface).1
  have hm := (m2_map_facts hI hface hform).1
  refine exprsBackward_extend (m2Core_extends h) hI.exprBackward fun i hi hold c hcr => ?_
  rcases m2Core_new_cases h i hi hold with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
  · obtain ⟨_, he⟩ := m2Core_getElem_first h k hk
    rw [he] at hcr
    simp only [ENode.refs, List.mem_singleton] at hcr
    subst hcr; split <;> omega
  · obtain ⟨_, he⟩ := m2Core_getElem_second h k hk
    rw [he] at hcr
    simp only [ENode.refs, List.mem_singleton] at hcr
    subst hcr; split <;> omega

include hI h hface hform in
/-- **Each node of the expressions after the contraction is referred to at most once as an argument and at most once
as a map.** -/
theorem m2Core_exprsLinear : r'.ExprsLinear := by
  obtain ⟨hc, hcf⟩ := m2_content_facts hI hface
  obtain ⟨hm, hmf, hmc⟩ := m2_map_facts hI hface hform
  have hc0 := (m2CupFace_mem hface).1
  have hcm : (r.m2Form d).map ≠ (r.m2CupFace d).2.2 := hmc _ hc0
  refine exprsLinear_extend (by rw [m2Core_exprs h, List.append_assoc]) hI.exprLinear ?_ ?_
    (by rw [List.flatMap_append, mapRefs_cupChain, mapRefs_cupChain]; rfl)
  · rw [List.flatMap_append, argRefs_cupChain, argRefs_cupChain, List.nodup_append]
    refine ⟨nodup_refs_cupChain _ _ _ _ _ hc, nodup_refs_cupChain _ _ _ _ _ (by omega), fun a ha b hb hab => ?_⟩
    subst hab
    rcases mem_refs_cupChain _ _ _ _ _ _ ha with h1 | h1 <;>
      rcases mem_refs_cupChain _ _ _ _ _ _ hb with h2 | h2
    · exact hcm (h2.symm.trans h1)
    · omega
    · omega
    · omega
  · intro j hj hold
    rw [List.flatMap_append, argRefs_cupChain, argRefs_cupChain, List.mem_append] at hj
    have hlt := lt_of_mem_argRefs hI.exprBackward hold
    rcases hj with hj | hj
    · rcases mem_refs_cupChain _ _ _ _ _ _ hj with h1 | h1
      · subst h1
        obtain ⟨e, he, hje⟩ := List.mem_flatMap.mp hold
        exact hcf (List.mem_flatMap.mpr ⟨e, he, argRefs_sub_refs e _ hje⟩)
      · omega
    · rcases mem_refs_cupChain _ _ _ _ _ _ hj with h1 | h1
      · subst h1; exact hmf hold
      · omega

include hI h in
/-- **The expressions after the contraction typecheck at their composites.** -/
theorem m2Core_exprTyped (hO : OldExprs K r) : r'.ExprTyped K := by
  refine exprTyped_extend hO (m2Core_extends h) hI.exprTyped hI.exprBackward fun i hi hold => ?_
  rcases m2Core_new_cases h i hi hold with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
  · obtain ⟨_, he⟩ := m2Core_getElem_first h k hk
    exact ⟨_, _, _, he⟩
  · obtain ⟨_, he⟩ := m2Core_getElem_second h k hk
    exact ⟨_, _, _, he⟩

include hI h in
/-- **The fixed tensors after the contraction stand at few letters.** -/
theorem m2Core_fixedArity : ∀ e ∈ r'.exprs, match e with
    | .fixed _ s g => (legWord r'.program s).length + (legWord r'.program g).length ≤ K.arity
    | .fixedMap _ s g => (legWord r'.program s).length + (legWord r'.program g).length ≤ K.arity
    | _ => True := by
  refine fixedArity_extend (m2Core_extends h) hI.exprsBelow hI.fixedArity
    (by rw [m2Core_exprs h, List.append_assoc]) fun e he => ?_
  rw [List.mem_append] at he
  rcases he with he | he <;> obtain ⟨p, b, j, rfl⟩ := mem_cupChain _ _ _ _ _ _ he <;> trivial

end SymPlGH.Paper.Section14Record
