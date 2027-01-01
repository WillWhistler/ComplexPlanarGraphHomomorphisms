module

public import SymPlGH.Even.Direct.TerminalSegs
public import SymPlGH.Even.Direct.Replay.ReplayOwnerLabelsTrace

/-!
# The segments of the transports, the island strips and the core tables at a terminal state

Lemma 14.13 (the transports through old words), Lemma 14.37 (the
far word of an island strip is read letter by letter; the unit and the split of the enlarged COPY read letters; an
enlarged leaf reads its source word between one segment before it and one after it).

At a table of list `1` the continued outputs are joined to their sources (`Expr.joins_of_triple`), so their letters
carry the keys of their sources; with ranks that agree on the letters a table joins, their segments agree. The
transports continue their travelling word, the island strips continue their leg and bend their far word, and the
enlarged leaves continue their source word: their segments have the shapes the laws ask (`transportSegs_terminal`,
`stripNode_terminal`, `coreLetterSegs_terminal`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

/-- **A join at a coupon of a recipe is a join of the recipe.** -/
theorem Expr.joins_of_triple (ws : WordProgram) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) :
    ∀ (r : SymPlGH.Record.Direct.Expr), ∀ c ∈ recipeTriples r, ∀ x y φ,
      (Expr.coupon c.1 c.2.1 c.2.2).Joins ws listOne tsrc x y φ → r.Joins ws listOne tsrc x y φ
  | .coupon l s t, c, hc, x, y, φ, h => by
      simp only [recipeTriples, List.mem_singleton] at hc
      subst hc
      exact h
  | .identity _, _, hc, _, _, _, _ => by simp [recipeTriples] at hc
  | .cup _, _, hc, _, _, _, _ => by simp [recipeTriples] at hc
  | .cap _, _, hc, _, _, _, _ => by simp [recipeTriples] at hc
  | .comp f g, c, hc, x, y, φ, h => by
      rcases List.mem_append.mp hc with hc | hc
      · exact Or.inl (Expr.joins_of_triple ws listOne tsrc f c hc x y φ h)
      · exact Or.inr (Or.inl (Expr.joins_of_triple ws listOne tsrc g c hc x y φ h))
  | .tensor f g, c, hc, x, y, φ, h => by
      rcases List.mem_append.mp hc with hc | hc
      · exact Or.inl (Expr.joins_of_triple ws listOne tsrc f c hc x y φ h)
      · exact Or.inr (Expr.joins_of_triple ws listOne tsrc g c hc x y φ h)

variable (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- **The tables of the shaped kinds at a state** (Lemmas 14.13 and 14.37): the table sources are those of
the route on letters; a transport is of list `1` and keeps the length of its words; an island strip is an enlarged
strip of list `1`, its target its far word, its leg and the dual of its far word; an enlarged leaf is of list `1` with
two more input letters than output letters. -/
structure TableShapes (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (stripL : ℕ → Bool) (p : MacroState) :
    Prop where
  tsrcEq : tsrc = letterSrcAt transportLabel coreOf
  transport : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → ∀ c ∈ recipeTriples r, c.1 = transportLabel →
    listOne c.1 = true ∧ (p.1.1.word c.2.2).length = (p.1.1.word c.2.1).length ∧ 0 < (p.1.1.word c.2.1).length
  strip : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → ∀ c ∈ recipeTriples r, stripL c.1 = true →
    listOne c.1 = true ∧ c.1 ≠ transportLabel ∧ (∃ s, coreOf c.1 = some (.sl s)) ∧
      ∃ h, (p.1.1.word c.2.2).length = (p.1.1.word c.2.1).length + 2 * h
  leaf : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → ∀ c ∈ recipeTriples r, ∀ b, coreOf c.1 = some (.dl b) →
    listOne c.1 = true ∧ c.1 ≠ transportLabel ∧ (p.1.1.word c.2.1).length = (p.1.1.word c.2.2).length + 2

variable {listOne tsrc}

section Laws

variable {p : MacroState} (hF : SegFacts listOne tsrc p) (rk : ℕ → ℕ → ℕ)
  (m : MacroVertex → ℕ × Bool × Bool × ℕ → AccTerm) (cuts : List (ℕ × ℕ))
  (hrk : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → ∀ c ∈ recipeTriples r, ∀ x y φ,
    (Expr.coupon c.1 c.2.1 c.2.2).Joins p.1.1 listOne tsrc x y φ → rk x.1 x.2 = rk y.1 y.2)
  {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} (NT : NodeTables R.signature)

include hF hrk

/-- **The segment of a continued letter is the segment of its source**, at a table of an owner recipe continuing the
output `j` from the input `i`. -/
theorem seg_continued {v : MacroVertex} (hv : v ∈ p.1.2.2) {r : SymPlGH.Record.Direct.Expr} (hr : v.1 = .inr r)
    {c : ℕ × ℕ × ℕ} (hc : c ∈ recipeTriples r) (hl : listOne c.1 = true) {j i : ℕ}
    (hj : j < (p.1.1.word c.2.2).length) (hi : i < (p.1.1.word c.2.1).length)
    (hsrc : tsrc c.1 (p.1.1.word c.2.1).length (p.1.1.word c.2.2).length j = some i) :
    ((letterKey listOne tsrc p v r (c.2.2, j)).1, (letterKey listOne tsrc p v r (c.2.2, j)).2.1,
      (letterKey listOne tsrc p v r (c.2.2, j)).2.2, rk c.2.2 j) =
    ((letterKey listOne tsrc p v r (c.2.1, i)).1, (letterKey listOne tsrc p v r (c.2.1, i)).2.1,
      (letterKey listOne tsrc p v r (c.2.1, i)).2.2, rk c.2.1 i) := by
  have hJc : (Expr.coupon c.1 c.2.1 c.2.2).Joins p.1.1 listOne tsrc (c.2.2, j) (c.2.1, i) false :=
    ⟨hl, j, i, hj, by omega, hsrc, rfl, by simp [hi]⟩
  have hJ := Expr.joins_of_triple p.1.1 listOne tsrc r c hc _ _ _ hJc
  have hkey := letterKey_of_joins hF hv hr hJ
  simp only [Bool.false_eq_true, ↓reduceIte] at hkey
  have hrank := hrk v hv r hr c hc _ _ _ hJc
  rw [hkey, hrank]

/-- **The segment of an output bent onto another is the dual of its segment**, at a table of an owner recipe bending
the output `j` onto the output `i`. -/
theorem seg_bent {v : MacroVertex} (hv : v ∈ p.1.2.2) {r : SymPlGH.Record.Direct.Expr} (hr : v.1 = .inr r)
    {c : ℕ × ℕ × ℕ} (hc : c ∈ recipeTriples r) (hl : listOne c.1 = true) {j i : ℕ}
    (hj : j < (p.1.1.word c.2.2).length) (hi : i < (p.1.1.word c.2.2).length)
    (hsrc : tsrc c.1 (p.1.1.word c.2.1).length (p.1.1.word c.2.2).length j =
      some ((p.1.1.word c.2.1).length + i)) :
    ((letterKey listOne tsrc p v r (c.2.2, j)).1, (letterKey listOne tsrc p v r (c.2.2, j)).2.1,
      (letterKey listOne tsrc p v r (c.2.2, j)).2.2, rk c.2.2 j) =
    dualSeg ((letterKey listOne tsrc p v r (c.2.2, i)).1, (letterKey listOne tsrc p v r (c.2.2, i)).2.1,
      (letterKey listOne tsrc p v r (c.2.2, i)).2.2, rk c.2.2 i) := by
  have hJc : (Expr.coupon c.1 c.2.1 c.2.2).Joins p.1.1 listOne tsrc (c.2.2, j) (c.2.2, i) true :=
    ⟨hl, j, _, hj, by omega, hsrc, rfl, by simp⟩
  have hJ := Expr.joins_of_triple p.1.1 listOne tsrc r c hc _ _ _ hJc
  have hkey := letterKey_of_joins hF hv hr hJ
  simp only [↓reduceIte] at hkey
  have hrank := hrk v hv r hr c hc _ _ _ hJc
  rw [hkey, hrank]
  rfl

omit hF hrk in
/-- The segments of the letters of a word, at a place. -/
theorem getElem_map_posWord {α : Type} (ws : WordProgram) (w : ℕ) (f : ℕ × ℕ → α) {i : ℕ}
    (hi : i < ((Expr.posWord ws w).map f).length) :
    ((Expr.posWord ws w).map f)[i] = f (w, i) := by
  simp [Expr.posWord]

omit hF hrk in
/-- The letter of a word at a place. -/
theorem getElem_posWord (ws : WordProgram) (w : ℕ) {i : ℕ} (hi : i < (Expr.posWord ws w).length) :
    (Expr.posWord ws w)[i] = (w, i) := by
  simp [Expr.posWord]

omit hF hrk in
/-- The two words of a triple of a recipe are addresses of the recipe. -/
theorem addresses_of_triple : ∀ (r : SymPlGH.Record.Direct.Expr), ∀ c ∈ recipeTriples r,
    c.2.1 ∈ r.addresses ∧ c.2.2 ∈ r.addresses
  | .coupon l s t, c, hc => by
      simp only [recipeTriples, List.mem_singleton] at hc
      subst hc
      simp [Expr.addresses]
  | .identity _, _, hc => by simp [recipeTriples] at hc
  | .cup _, _, hc => by simp [recipeTriples] at hc
  | .cap _, _, hc => by simp [recipeTriples] at hc
  | .comp f g, c, hc => by
      rcases List.mem_append.mp hc with hc | hc
      · exact ⟨List.mem_append_left _ (addresses_of_triple f c hc).1,
          List.mem_append_left _ (addresses_of_triple f c hc).2⟩
      · exact ⟨List.mem_append_right _ (addresses_of_triple g c hc).1,
          List.mem_append_right _ (addresses_of_triple g c hc).2⟩
  | .tensor f g, c, hc => by
      rcases List.mem_append.mp hc with hc | hc
      · exact ⟨List.mem_append_left _ (addresses_of_triple f c hc).1,
          List.mem_append_left _ (addresses_of_triple f c hc).2⟩
      · exact ⟨List.mem_append_right _ (addresses_of_triple g c hc).1,
          List.mem_append_right _ (addresses_of_triple g c hc).2⟩

variable {transportLabel : ℕ} {coreOf : ℕ → Option CoreKind} {stripL : ℕ → Bool}

/-- **The transports carry their travelling word** (`TransportSegs`, Lemma 14.13): the target of a transport is one
segment of the new current followed by the segments of its source but the last, the current it consumes. -/
theorem transportSegs_terminal (hS : TableShapes listOne tsrc transportLabel coreOf stripL p) :
    (derivedDeco NT fun _ => ⟨terminalSegs listOne tsrc rk p, m, cuts⟩).TransportSegs transportLabel p := by
  intro v hv r hr c hc hlab
  obtain ⟨hl, hlen, hpos⟩ := hS.transport v hv r hr c hc hlab
  obtain ⟨hs, ht⟩ := addresses_of_triple r c hc
  set d : RecipeDatum := ⟨terminalSegs listOne tsrc rk p, m, cuts⟩ with hd
  set σ : ℕ × ℕ → ℕ × Bool × Bool × ℕ := fun x => ((letterKey listOne tsrc p v r x).1,
    (letterKey listOne tsrc p v r x).2.1, (letterKey listOne tsrc p v r x).2.2, rk x.1 x.2) with hσ
  have hseg : ∀ a ∈ r.addresses, derivedSegs NT (fun _ => d) p (derivedRa (fun _ => d) p a) =
      (Expr.posWord p.1.1 a).map σ := fun a ha => derivedSegs_terminal hF rk m cuts NT hv hr ha
  show ∃ (X : List (ℕ × Bool × Bool × ℕ)) (μ ν : ℕ × Bool × Bool × ℕ),
    derivedSegs NT (fun _ => d) p (derivedRa (fun _ => d) p c.2.1) = X ++ [μ] ∧
      derivedSegs NT (fun _ => d) p (derivedRa (fun _ => d) p c.2.2) = ν :: X
  rw [hseg _ hs, hseg _ ht]
  set n := (p.1.1.word c.2.1).length - 1 with hn
  have hcont : ∀ j < n, σ (c.2.2, j + 1) = σ (c.2.1, j) := by
    intro j hj
    refine seg_continued hF rk hrk hv hr hc hl (by omega) (by omega) ?_
    rw [hS.tsrcEq]
    simp [letterSrcAt, tableSrcAt, hlab]
  refine ⟨((Expr.posWord p.1.1 c.2.1).map σ).take n, σ (c.2.1, n), σ (c.2.2, 0), ?_, ?_⟩
  · refine List.ext_getElem (by simp [Expr.length_posWord]; omega) fun k h₁ h₂ => ?_
    rw [getElem_map_posWord]
    by_cases hk : k < n
    · rw [List.getElem_append_left (by simp [Expr.length_posWord]; omega), List.getElem_take,
        getElem_map_posWord]
    · have hkn : k = n := by simp [Expr.length_posWord] at h₁; omega
      subst hkn
      rw [List.getElem_append_right (by simp [Expr.length_posWord])]
      simp [Expr.length_posWord]
  · refine List.ext_getElem (by simp [Expr.length_posWord]; omega) fun k h₁ h₂ => ?_
    rw [getElem_map_posWord]
    cases k with
    | zero => rfl
    | succ k =>
        simp only [List.getElem_cons_succ, List.getElem_take, getElem_map_posWord]
        exact hcont k (by simp [Expr.length_posWord] at h₁; omega)

/-- **The far word of an island strip is read letter by letter** (`StripNode`, Lemma 14.37): the target of an
island strip is the segments of the letters of its far word, the segments of its leg, and the duals of the first in
reverse. -/
theorem stripNode_terminal (hS : TableShapes listOne tsrc transportLabel coreOf stripL p) :
    (derivedDeco NT fun _ => ⟨terminalSegs listOne tsrc rk p, m, cuts⟩).StripNode stripL p := by
  intro v hv r hr c hc hstrip
  obtain ⟨hl, hne, ⟨sb, hsl⟩, ⟨h, hlen⟩⟩ := hS.strip v hv r hr c hc hstrip
  obtain ⟨hs, ht⟩ := addresses_of_triple r c hc
  set d : RecipeDatum := ⟨terminalSegs listOne tsrc rk p, m, cuts⟩ with hd
  set σ : ℕ × ℕ → ℕ × Bool × Bool × ℕ := fun x => ((letterKey listOne tsrc p v r x).1,
    (letterKey listOne tsrc p v r x).2.1, (letterKey listOne tsrc p v r x).2.2, rk x.1 x.2) with hσ
  have hseg : ∀ a ∈ r.addresses, derivedSegs NT (fun _ => d) p (derivedRa (fun _ => d) p a) =
      (Expr.posWord p.1.1 a).map σ := fun a ha => derivedSegs_terminal hF rk m cuts NT hv hr ha
  show ∃ σs : List (ℕ × Bool × Bool × ℕ), derivedSegs NT (fun _ => d) p (derivedRa (fun _ => d) p c.2.2) =
    σs ++ (derivedSegs NT (fun _ => d) p (derivedRa (fun _ => d) p c.2.1) ++ dualSegs σs)
  rw [hseg _ hs, hseg _ ht]
  set n := (p.1.1.word c.2.1).length with hn
  set mm := (p.1.1.word c.2.2).length with hmm
  have hhalf : (mm - n) / 2 = h := by omega
  have hsrc : ∀ j, tsrc c.1 n mm j = slLetterSrc n mm j := by
    intro j
    rw [hS.tsrcEq, letterSrcAt_sl hne hsl]
  -- the leg continues, the far word bends onto its dual
  have hcont : ∀ j, h ≤ j → j < h + n → σ (c.2.2, j) = σ (c.2.1, j - h) := by
    intro j h1 h2
    refine seg_continued hF rk hrk hv hr hc hl (by omega) (by omega) ?_
    rw [hsrc]
    simp only [slLetterSrc, hhalf, show ¬ (j < h) by omega, show j < h + n by omega, ↓reduceIte]
  have hbend : ∀ j, h + n ≤ j → j < mm → σ (c.2.2, j) = dualSeg (σ (c.2.2, mm - 1 - j)) := by
    intro j h1 h2
    refine seg_bent hF rk hrk hv hr hc hl h2 (by omega) ?_
    rw [hsrc]
    simp only [slLetterSrc, hhalf, show ¬ (j < h) by omega, show ¬ (j < h + n) by omega, h2, ↓reduceIte]
    rfl
  refine ⟨((Expr.posWord p.1.1 c.2.2).map σ).take h, List.ext_getElem ?_ fun k h₁ h₂ => ?_⟩
  · simp only [List.length_append, List.length_take, List.length_map, Expr.length_posWord, dualSegs,
      List.length_reverse]
    omega
  · have hk : k < mm := by simpa [Expr.length_posWord] using h₁
    rw [getElem_map_posWord]
    by_cases hk1 : k < h
    · rw [List.getElem_append_left (by simp [Expr.length_posWord]; omega), List.getElem_take, getElem_map_posWord]
    · rw [List.getElem_append_right (by simp [Expr.length_posWord]; omega)]
      have hlt : (((Expr.posWord p.1.1 c.2.2).map σ).take h).length = h := by
        simp [Expr.length_posWord]
        omega
      by_cases hk2 : k < h + n
      · rw [List.getElem_append_left (by simp [Expr.length_posWord, hlt]; omega)]
        simp only [hlt, getElem_map_posWord]
        exact hcont k (by omega) hk2
      · rw [List.getElem_append_right (by simp [Expr.length_posWord, hlt]; omega)]
        simp only [hlt, dualSegs, List.getElem_reverse, List.getElem_map, List.length_map, Expr.length_posWord,
          List.getElem_take, getElem_posWord]
        have hI : h - 1 - (k - h - (p.1.1.word c.2.1).length) = mm - 1 - k := by omega
        rw [hI, hbend k (by omega) hk]
        rfl

/-- **The words of the island core tables** (`CoreLetterSegs`, Lemma 14.37): every segment at a unit or a split of
the enlarged COPY is one letter, and an enlarged leaf reads its target word between one segment before it and one
after it. -/
theorem coreLetterSegs_terminal (hS : TableShapes listOne tsrc transportLabel coreOf stripL p) :
    (derivedDeco NT fun _ => ⟨terminalSegs listOne tsrc rk p, m, cuts⟩).CoreLetterSegs coreOf p := by
  intro v hv r hr c hc
  obtain ⟨hs, ht⟩ := addresses_of_triple r c hc
  set d : RecipeDatum := ⟨terminalSegs listOne tsrc rk p, m, cuts⟩ with hd
  set σ : ℕ × ℕ → ℕ × Bool × Bool × ℕ := fun x => ((letterKey listOne tsrc p v r x).1,
    (letterKey listOne tsrc p v r x).2.1, (letterKey listOne tsrc p v r x).2.2, rk x.1 x.2) with hσ
  have hseg : ∀ a ∈ r.addresses, derivedSegs NT (fun _ => d) p (derivedRa (fun _ => d) p a) =
      (Expr.posWord p.1.1 a).map σ := fun a ha => derivedSegs_terminal hF rk m cuts NT hv hr ha
  refine ⟨fun _ σ' hσ' => ?_, fun b hb => ?_⟩
  · have hone : ∀ a ∈ r.addresses, ∀ s' ∈ derivedSegs NT (fun _ => d) p (derivedRa (fun _ => d) p a),
        (compressDeco (derivedProg fun _ => d) wrapperAddr p).len s'.1 = 1 := by
      intro a ha s' hs'
      have h := segLetter_terminalSegs hF rk m cuts hv hr ha
      have e : terminalSegs listOne tsrc rk p a = derivedSegs NT (fun _ => d) p (derivedRa (fun _ => d) p a) :=
        (derivedSegs_derivedRa_eq_segs NT (fun _ => d) p (recipeAddrs_of_owner hv hr ha) h.length_eq).symm
      rw [e] at h
      exact segLetter_mem h s' hs'
    show (decoWordAt (compressDeco (derivedProg fun _ => d) wrapperAddr p) σ'.1 σ'.2.1).length = 1
    rw [length_decoWordAt]
    rcases List.mem_append.mp hσ' with h | h
    · exact hone _ hs σ' h
    · exact hone _ ht σ' h
  · obtain ⟨hl, hne, hlen⟩ := hS.leaf v hv r hr c hc b hb
    show ∃ ρ ρ', derivedSegs NT (fun _ => d) p (derivedRa (fun _ => d) p c.2.1) =
      ρ :: (derivedSegs NT (fun _ => d) p (derivedRa (fun _ => d) p c.2.2) ++ [ρ'])
    rw [hseg _ hs, hseg _ ht]
    set n := (p.1.1.word c.2.2).length with hn
    have hcont : ∀ j < n, σ (c.2.2, j) = σ (c.2.1, j + 1) := by
      intro j hj
      refine seg_continued hF rk hrk hv hr hc hl hj (by omega) ?_
      rw [hS.tsrcEq, letterSrcAt_of_ne_sl (by intro s'; rw [hb]; simp)]
      simp [tableSrcAt, hne, hb]
    refine ⟨σ (c.2.1, 0), σ (c.2.1, n + 1),
      List.ext_getElem (by simp [Expr.length_posWord]; omega) fun k h₁ h₂ => ?_⟩
    rw [getElem_map_posWord]
    cases k with
    | zero => rfl
    | succ k =>
        rw [List.getElem_cons_succ]
        by_cases hk : k < n
        · rw [List.getElem_append_left (by simp [Expr.length_posWord]; omega), getElem_map_posWord]
          exact (hcont k hk).symm
        · have hkn : k = n := by simp [Expr.length_posWord] at h₁; omega
          subst hkn
          rw [List.getElem_append_right (by simp [Expr.length_posWord, hn])]
          simp [Expr.length_posWord, hn]

end Laws

end SymPlGH.Record.Direct
