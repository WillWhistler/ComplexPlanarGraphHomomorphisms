module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivDecoEvalTemplates
public import SymPlGH.Paper.Section14RecordPlusDecoRunExtras

/-!
# The tags of the tokens of an assembled expression (Section 14.10; Lemma 14.37)

A template of a node is tagged by replacing the token `j` of its literal segment `s` with the tag `(k, s, j)` of the
node `k` (`tagSegs`). Assembling the tagged templates as the templates are assembled gives a list of tags of the same
length as the tokens, in which every tag names the literal token at its place (`TagOK`, `tagOK_plusFromT`): the tag
`(k, s, j)` stands where the token `j` of the literal segment `s` of the template of the node `k` stands. Two
assemblies whose templates agree off a set of nodes with literal templates have the same tags off those nodes
(`filter_tags_plusFromT`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

/-! ## Tagged templates -/

/-- The tag of the token `j` of the literal segment `s` of the template of the node `k`. -/
abbrev tagTok (k s j : ℕ) : CToken := (k, s, (j, false), (0, false))

/-- **The tagged segments of a template of the node `k`**, from the segment `s`: every literal token replaced by its
tag, every reference kept. -/
def tagSegsFrom (k : ℕ) : ℕ → List Seg → List Seg
  | _, [] => []
  | s, g :: gs => (match g with
      | .inl L => .inl (L.mapIdx fun j _ => tagTok k s j)
      | .inr a => .inr a) :: tagSegsFrom k (s + 1) gs

/-- **The tagged template of the node `k`.** -/
def tagTm (k : ℕ) (tm : Option (List Seg)) : Option (List Seg) := tm.map (tagSegsFrom k 0)

/-- The literal token `j` of the segment `s` of a template. -/
def litAt (tm : Option (List Seg)) (s j : ℕ) : Option CToken :=
  tm.bind fun segs => match segs[s]? with
    | some (.inl L) => L[j]?
    | _ => none

/-- **A list of tags names the literal tokens of a list of tokens**: it has their length, and every tag `(k, s, j)`
stands where the token `j` of the literal segment `s` of the template `lit k` stands. -/
def TagOK (lit : ℕ → Option (List Seg)) (T A : List CToken) : Prop :=
  T.length = A.length ∧ ∀ (p : ℕ) (a : CToken), A[p]? = some a →
    ∃ k s j, a = tagTok k s j ∧ T[p]? = litAt (lit k) s j

theorem tagOK_nil (lit : ℕ → Option (List Seg)) : TagOK lit [] [] := ⟨rfl, fun p a h => by simp at h⟩

theorem tagOK_append {lit : ℕ → Option (List Seg)} {T₁ A₁ T₂ A₂ : List CToken} (h₁ : TagOK lit T₁ A₁)
    (h₂ : TagOK lit T₂ A₂) : TagOK lit (T₁ ++ T₂) (A₁ ++ A₂) := by
  refine ⟨by simp [h₁.1, h₂.1], fun p a h => ?_⟩
  by_cases hp : p < A₁.length
  · rw [List.getElem?_append_left hp] at h
    rw [List.getElem?_append_left (by rw [h₁.1]; exact hp)]
    exact h₁.2 p a h
  · rw [List.getElem?_append_right (by omega)] at h
    rw [List.getElem?_append_right (by rw [h₁.1]; omega), h₁.1]
    exact h₂.2 _ a h

theorem tagOK_flatten {lit : ℕ → Option (List Seg)} :
    ∀ (Ts As : List (List CToken)), List.Forall₂ (TagOK lit) Ts As → TagOK lit Ts.flatten As.flatten
  | [], [], _ => tagOK_nil lit
  | _ :: _, _ :: _, .cons h hs => tagOK_append h (tagOK_flatten _ _ hs)

theorem segRefs_tagSegsFrom (k : ℕ) : ∀ (s : ℕ) (segs : List Seg),
    (tagSegsFrom k s segs).filterMap (fun g => match g with | .inr a => some a | .inl _ => none) =
      segs.filterMap (fun g => match g with | .inr a => some a | .inl _ => none)
  | _, [] => rfl
  | s, g :: gs => by
      cases g <;> simp [tagSegsFrom, List.filterMap_cons, segRefs_tagSegsFrom k (s + 1) gs]

/-- **A tagged template reads the same earlier nodes.** -/
theorem segRefs_tagTm (k : ℕ) (tm : Option (List Seg)) : segRefs (tagTm k tm) = segRefs tm := by
  cases tm with
  | none => rfl
  | some segs => exact segRefs_tagSegsFrom k 0 segs

/-! ## The tags assemble with the tokens -/

theorem mapM_cons_eq_some {α β : Type} (f : α → Option β) (g : α) (gs : List α) (Ts : List β) :
    (g :: gs).mapM f = some Ts ↔ ∃ T Ts', f g = some T ∧ gs.mapM f = some Ts' ∧ Ts = T :: Ts' := by
  rw [List.mapM_cons]
  cases hg : f g with
  | none => simp [hg]
  | some T =>
      cases hgs : gs.mapM f with
      | none => simp [hg, hgs]
      | some Ts' => simp [hg, hgs, eq_comm]

/-- **A tagged template assembles to tags naming the literal tokens** of the template's assembly, over tags naming
the tokens of the earlier nodes. -/
theorem tagOK_assemble_segs {lit : ℕ → Option (List Seg)} (k : ℕ) (allSegs : List Seg) (hk : lit k = some allSegs)
    {env envA : ℕ → Option (List CToken)}
    (henv : ∀ a T, env a = some T → ∃ A, envA a = some A ∧ TagOK lit T A) :
    ∀ (s : ℕ) (segs : List Seg), segs = allSegs.drop s → ∀ Ts : List (List CToken),
      segs.mapM (fun g => match g with | Sum.inl t => some t | Sum.inr a => env a) = some Ts →
      ∃ As, (tagSegsFrom k s segs).mapM (fun g => match g with | Sum.inl t => some t | Sum.inr a => envA a) =
        some As ∧ List.Forall₂ (TagOK lit) Ts As
  | _, [], _, Ts, h => by
      simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
      subst h
      exact ⟨[], rfl, .nil⟩
  | s, g :: gs, hseg, Ts, h => by
      obtain ⟨T, Ts', hT, hTs', rfl⟩ := (mapM_cons_eq_some _ g gs Ts).mp h
      have hg : allSegs[s]? = some g := by
        have := congrArg List.head? hseg
        rw [List.head?_drop] at this
        simpa using this.symm
      have hgs : gs = allSegs.drop (s + 1) := by
        have := congrArg List.tail hseg
        simpa [List.tail_drop] using this
      obtain ⟨As', hAs', hrel⟩ := tagOK_assemble_segs k allSegs hk henv (s + 1) gs hgs Ts' hTs'
      cases g with
      | inl L =>
          simp only [Option.some.injEq] at hT
          subst hT
          refine ⟨(L.mapIdx fun j _ => tagTok k s j) :: As', ?_, .cons ?_ hrel⟩
          · exact (mapM_cons_eq_some _ _ _ _).mpr ⟨_, As', rfl, hAs', rfl⟩
          · refine ⟨by simp, fun p a h => ?_⟩
            simp only [List.getElem?_mapIdx, Option.map_eq_some_iff] at h
            obtain ⟨_, hp, rfl⟩ := h
            refine ⟨k, s, p, rfl, ?_⟩
            simp only [litAt, hk, Option.bind_some, hg]
      | inr a =>
          obtain ⟨A, hA, hTA⟩ := henv a T hT
          exact ⟨A :: As', (mapM_cons_eq_some _ _ _ _).mpr ⟨A, As', hA, hAs', rfl⟩, .cons hTA hrel⟩

theorem tagOK_assemble {lit : ℕ → Option (List Seg)} (k : ℕ) (tm : Option (List Seg)) (hk : lit k = tm)
    {env envA : ℕ → Option (List CToken)}
    (henv : ∀ a T, env a = some T → ∃ A, envA a = some A ∧ TagOK lit T A) {T : List CToken}
    (h : assemble tm env = some T) : ∃ A, assemble (tagTm k tm) envA = some A ∧ TagOK lit T A := by
  cases tm with
  | none => simp [assemble] at h
  | some segs =>
      simp only [assemble, Option.bind_some, Option.map_eq_some_iff] at h
      obtain ⟨Ts, hTs, rfl⟩ := h
      obtain ⟨As, hAs, hrel⟩ := tagOK_assemble_segs k segs hk henv 0 segs (by simp) Ts hTs
      refine ⟨As.flatten, ?_, tagOK_flatten Ts As hrel⟩
      simp only [tagTm, assemble, Option.map_some, Option.bind_some]
      erw [hAs]
      rfl

/-- **The tags of all nodes name the literal tokens of their assemblies**, the templates of the nodes being `lit`. -/
theorem tagOK_plusFromT (tmOf : ℕ → ENode → Option (List Seg)) (lit : ℕ → Option (List Seg)) :
    ∀ (i : ℕ) (acc accA : List (Option (List CToken))) (es : List ENode),
    (∀ k (hk : k < es.length), lit (i + k) = tmOf (i + k) es[k]) →
    (∀ j T, acc.getD j none = some T → ∃ A, accA.getD j none = some A ∧ TagOK lit T A) →
    accA.length = acc.length →
    ∀ j T, (plusFromT tmOf i acc es).getD j none = some T →
      ∃ A, (plusFromT (fun k e => tagTm k (tmOf k e)) i accA es).getD j none = some A ∧ TagOK lit T A
  | _, _, _, [], _, hacc, _ => hacc
  | i, acc, accA, e :: rest, hlit, hacc, hlen => by
      rw [plusFromT, plusFromT]
      refine tagOK_plusFromT tmOf lit (i + 1) _ _ rest (fun k hk => ?_) ?_ (by simp [hlen])
      · have := hlit (k + 1) (by simp; omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 k] using this
      · intro j T hj
        by_cases hjl : j < acc.length
        · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hjl, ← List.getD_eq_getElem?_getD] at hj
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
          exact hacc j T hj
        · by_cases hje : j = acc.length
          · subst hje
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _)] at hj
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen]
            simp only [Nat.sub_self, List.getElem?_singleton, Option.getD_some] at hj ⊢
            exact tagOK_assemble i (tmOf i e) (by have h0 := hlit 0 (by simp); rw [Nat.add_zero] at h0; exact h0)
              (fun a T' h' => hacc a T' h') hj
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)] at hj
            simp at hj

/-! ## The tags off the literal nodes -/

section Filter

variable (spec : ℕ → Bool)

/-- The tags of the nodes off `spec`. -/
def offTags (A : List CToken) : List CToken := A.filter fun t => !spec t.1

theorem offTags_flatten : ∀ As : List (List CToken), offTags spec As.flatten = (As.map (offTags spec)).flatten
  | [] => rfl
  | A :: As => by
    rw [List.flatten_cons, List.map_cons, List.flatten_cons, ← offTags_flatten As]
    simp [offTags, List.filter_append]

/-- Tagged segments with the same references assemble to the same tags off `spec`, over tags agreeing off `spec`. -/
theorem offTags_assemble_same (k : ℕ) {envProgram envQ : ℕ → Option (List CToken)}
    (henv : ∀ a A B, envProgram a = some A → envQ a = some B → offTags spec A = offTags spec B) :
    ∀ (s : ℕ) (segs : List Seg) (As Bs : List (List CToken)),
      (tagSegsFrom k s segs).mapM (fun g => match g with | Sum.inl t => some t | Sum.inr a => envProgram a) = some As →
      (tagSegsFrom k s segs).mapM (fun g => match g with | Sum.inl t => some t | Sum.inr a => envQ a) = some Bs →
      As.map (offTags spec) = Bs.map (offTags spec)
  | _, [], As, Bs, hA, hB => by
      simp only [tagSegsFrom, List.mapM_nil, Option.pure_def, Option.some.injEq] at hA hB
      subst hA hB; rfl
  | s, g :: gs, As, Bs, hA, hB => by
      obtain ⟨A, As', hA1, hA2, rfl⟩ := (mapM_cons_eq_some _ _ _ _).mp hA
      obtain ⟨B, Bs', hB1, hB2, rfl⟩ := (mapM_cons_eq_some _ _ _ _).mp hB
      simp only [List.map_cons, List.cons.injEq]
      refine ⟨?_, offTags_assemble_same k henv (s + 1) gs As' Bs' hA2 hB2⟩
      cases g with
      | inl L =>
          simp only [Option.some.injEq] at hA1 hB1
          rw [← hA1, ← hB1]
      | inr a => exact henv a A B hA1 hB1

/-- Tagged segments without references are tags of their node. -/
theorem fst_of_tagSegs_noRefs (k : ℕ) {env : ℕ → Option (List CToken)} :
    ∀ (s : ℕ) (segs : List Seg) (As : List (List CToken)),
      segs.filterMap (fun g => match g with | .inr a => some a | .inl _ => none) = [] →
      (tagSegsFrom k s segs).mapM (fun g => match g with | Sum.inl t => some t | Sum.inr a => env a) = some As →
      ∀ A ∈ As, ∀ t ∈ A, t.1 = k
  | _, [], As, _, hA => by
      simp only [tagSegsFrom, List.mapM_nil, Option.pure_def, Option.some.injEq] at hA
      subst hA; simp
  | s, g :: gs, As, hr, hA => by
      obtain ⟨A, As', hA1, hA2, rfl⟩ := (mapM_cons_eq_some _ _ _ _).mp hA
      cases g with
      | inl L =>
          simp only [List.filterMap_cons] at hr
          simp only [Option.some.injEq] at hA1
          intro A' hA' t ht
          rcases List.mem_cons.mp hA' with rfl | hA'
          · rw [← hA1] at ht
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ht
            simp
          · exact fst_of_tagSegs_noRefs k (s + 1) gs As' hr hA2 A' hA' t ht
      | inr a => simp [List.filterMap_cons] at hr

/-- **A tagged template assembles to the same tags off `spec`** as another: the same template off `spec`, a template
without references at `spec`. -/
theorem offTags_assemble (k : ℕ) (tmP tmQ : Option (List Seg))
    (h : (spec k = false ∧ tmP = tmQ) ∨ (spec k = true ∧ segRefs tmP = [] ∧ segRefs tmQ = []))
    {envProgram envQ : ℕ → Option (List CToken)}
    (henv : ∀ a A B, envProgram a = some A → envQ a = some B → offTags spec A = offTags spec B) {A B : List CToken}
    (hA : assemble (tagTm k tmP) envProgram = some A) (hB : assemble (tagTm k tmQ) envQ = some B) :
    offTags spec A = offTags spec B := by
  rcases h with ⟨-, rfl⟩ | ⟨hk, hP, hQ⟩
  · cases tmP with
    | none => simp [tagTm, assemble] at hA
    | some segs =>
        simp only [tagTm, assemble, Option.map_some, Option.bind_some, Option.map_eq_some_iff] at hA hB
        obtain ⟨As, hAs, rfl⟩ := hA
        obtain ⟨Bs, hBs, rfl⟩ := hB
        rw [offTags_flatten, offTags_flatten, offTags_assemble_same spec k henv 0 segs As Bs hAs hBs]
  · have hnil : ∀ (tm : Option (List Seg)) (env : ℕ → Option (List CToken)) (C : List CToken), segRefs tm = [] →
        assemble (tagTm k tm) env = some C → offTags spec C = [] := by
      intro tm env C hr hC
      cases tm with
      | none => simp [tagTm, assemble] at hC
      | some segs =>
          simp only [tagTm, assemble, Option.map_some, Option.bind_some, Option.map_eq_some_iff] at hC
          obtain ⟨Cs, hCs, rfl⟩ := hC
          have hall := fst_of_tagSegs_noRefs k 0 segs Cs hr hCs
          rw [offTags, List.filter_eq_nil_iff]
          intro t ht
          obtain ⟨C', hC', htC⟩ := List.mem_flatten.mp ht
          rw [hall C' hC' t htC, hk]
          simp
    rw [hnil tmP envProgram A hP hA, hnil tmQ envQ B hQ hB]

/-- **Two assemblies whose templates agree off `spec`, and have no references at `spec`, have the same tags off
`spec`** at every node where both assemble. -/
theorem offTags_plusFromT (tmP tmQ : ℕ → ENode → Option (List Seg)) :
    ∀ (i : ℕ) (accP accQ : List (Option (List CToken))) (es : List ENode),
    (∀ k (hk : k < es.length), (spec (i + k) = false ∧ tmP (i + k) es[k] = tmQ (i + k) es[k]) ∨
      (spec (i + k) = true ∧ segRefs (tmP (i + k) es[k]) = [] ∧ segRefs (tmQ (i + k) es[k]) = [])) →
    (∀ j A B, accP.getD j none = some A → accQ.getD j none = some B → offTags spec A = offTags spec B) →
    accP.length = accQ.length →
    ∀ j A B, (plusFromT (fun k e => tagTm k (tmP k e)) i accP es).getD j none = some A →
      (plusFromT (fun k e => tagTm k (tmQ k e)) i accQ es).getD j none = some B → offTags spec A = offTags spec B
  | _, _, _, [], _, hacc, _ => hacc
  | i, accP, accQ, e :: rest, hes, hacc, hlen => by
      rw [plusFromT, plusFromT]
      refine offTags_plusFromT tmP tmQ (i + 1) _ _ rest (fun k hk => ?_) ?_ (by simp [hlen])
      · have := hes (k + 1) (by simp; omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 k] using this
      · intro j A B hA hB
        by_cases hjl : j < accP.length
        · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hjl, ← List.getD_eq_getElem?_getD] at hA
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD] at hB
          exact hacc j A B hA hB
        · by_cases hje : j = accP.length
          · subst hje
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _)] at hA
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), ← hlen] at hB
            simp only [Nat.sub_self, List.getElem?_singleton, Option.getD_some] at hA hB
            have h0 := hes 0 (by simp)
            rw [Nat.add_zero] at h0
            exact offTags_assemble spec i (tmP i e) (tmQ i e) h0 (fun a A' B' h1 h2 => hacc a A' B' h1 h2) hA hB
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)] at hA
            simp at hA

end Filter

end SymPlGH.Paper.Section14Record
