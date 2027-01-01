module

public import SymPlGH.Even.Direct.RetireKeeps
public import SymPlGH.Even.Direct.NodesAvoid
public import SymPlGH.Even.Direct.Tag0Numbers

/-!
# The numbers of a state that writes the live map

Lemma 14.23 (the count). A state that writes the live map (`Shape`) is well formed:
the addresses of its ribbons and the words of its recipes lie in its word program, and its ports are ribbons; its owners
are old nodes, which read labels of the record (`ReplayTable.RecordNode`); its events are shaped, of kinds at most `4`,
and they and its strand starts name ribbons of its record. So its numbers are below `B ≥ 5`
(`MacroState.NumbersBelow.of_shape`) when its coupon labels and the labels of the record, its word program and its
names are below `B`, and so are its word nodes, the positions and lengths of the intervals of its events, its strand
starts, its probes and its nesting record. The coupon labels of a written state whose old nodes are nodes of the record
are labels of the record (`WrittenData.inl_mem_recordLabels`): its physical nodes read COPY, the corners, the strips and
the decoders.

The word nodes a move writes after a program read letters at most `Λ` and words at earlier addresses (`WordsAfter`); a
drawing grown so from a program keeps the addresses of its ribbons in its program (`Grown`). Renaming ribbons, writing a
region whose new ribbons read words of the program, and appending the concatenated word of a crossing keep this
(`Grown.rename`, `Grown.replaceRegion`, `Grown.withCross`); then every word node is below `B` when the program before,
`Λ` and the program after are (`Grown.codes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- **A shaped event has a kind of Lemma 14.23**, at most `4`. -/
theorem WiringEvent.kind_le_of_shaped {ev : WiringEvent} (h : ev.Shaped) : ev.1 ≤ 4 := by
  rcases h with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;>
    simp [WiringEvent.cut, WiringEvent.join, WiringEvent.turn, WiringEvent.subdivide, WiringEvent.continuation]

section Labels

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **A physical label is a label of the record**: COPY, the corners, the strips and the decoders. -/
theorem ReplayTable.physicalLabel_mem_recordLabels {l : ℕ} (h : T.physicalLabel l = true) : l ∈ T.recordLabels := by
  unfold ReplayTable.physicalLabel at h
  simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at h
  unfold ReplayTable.recordLabels
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  rcases h with (((((h | h) | h) | h) | h) | h) | h <;> simp [h]

variable {T}

/-- **The coupon labels of a written state are labels of the record** when its old nodes are nodes of the record: its
physical nodes read physical labels, and its other nodes are its old nodes (Section 14). -/
theorem WrittenData.inl_mem_recordLabels {M : LiveMap} {m : Macro} {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ}
    {physical old : List MacroVertex} {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf}
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (oldRec : ∀ v ∈ old, T.RecordNode m v) :
    ∀ v ∈ m.2.2, ∀ l, v.1 = .inl l → l ∈ T.recordLabels := by
  have oldNP : ∀ v ∈ old, T.physNode v = false := fun v hv => T.physNode_of_recordNode (oldRec v hv)
  have pm := T.nonPhys_written W oldNP
  intro v hv l hl
  cases hp : T.physNode v
  · have hv' : v ∈ old := pm.subset (List.mem_filter.mpr ⟨hv, by simp [hp]⟩)
    rcases oldRec v hv' with ⟨l', hl', e⟩ | ⟨recipe, e, -, -⟩
    · rw [hl] at e
      cases e
      exact T.mem_recordLabels_of_old hl'
    · rw [hl] at e
      cases e
  · have hl' : T.physicalLabel l = true := by
      unfold ReplayTable.physNode at hp
      rw [hl] at hp
      exact hp
    exact T.physicalLabel_mem_recordLabels hl'

end Labels

namespace MacroState.NumbersBelow

/-- **The numbers of a state that writes the live map are below `B`** (Lemma 14.23) when its coupon
labels and the labels of
the record are below `B ≥ 5`, its word program and its names are below `B`, and so are its word nodes, the positions
and lengths of the intervals of its events, its strand starts, its probes and its nesting record: the addresses of its
ribbons and recipes lie in its word program, its ports are ribbons, its owners read labels of the record, and its events
are shaped and, with its strand starts, name ribbons of its record. -/
theorem of_shape {K : Type} [Field K] [StarRing K] {T : ReplayTable K} {entrance : MacroState} {M : LiveMap}
    {u : MacroState} {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ} {detached : List (List ℕ)}
    {physical old : List MacroVertex} (shape : Shape T entrance M u hostIn legs detached physical old) {B : ℕ}
    (h5 : 5 ≤ B) (hinl : ∀ v ∈ u.1.2.2, ∀ l, v.1 = .inl l → l ≤ B) (hrec : ∀ l ∈ T.recordLabels, l ≤ B)
    (hlen : u.1.1.length ≤ B) (hnames : u.nameBound ≤ B)
    (hwords : ∀ nd ∈ u.1.1, (wordNodeCode nd).1 ≤ B ∧ (wordNodeCode nd).2.1 ≤ B ∧ (wordNodeCode nd).2.2 ≤ B)
    (hev : ∀ ev ∈ u.wiring, ∀ iv ∈ ev.2, iv.2.1 ≤ B ∧ iv.2.2 ≤ B) (hst : ∀ st ∈ u.strands, st.2 ≤ B)
    (hpr : ∀ e ∈ u.probes, e.NumbersBelow B)
    (hne : ∀ ne ∈ u.nesting, ne.1 ≤ B ∧ ∀ p, ne.2 = some p → p.1 ≤ B ∧ p.2 ≤ B) :
    u.NumbersBelow B := by
  have wf := shape.wellFormed
  have name_le : ∀ e ∈ u.1.2.1.map Prod.fst, e ≤ B := fun e he =>
    (mem_le_foldr_max (List.mem_append_left _ he)).trans hnames
  have rec_le : ∀ e ∈ recordNames u.wiring, e ≤ B := fun e he =>
    (mem_le_foldr_max (List.mem_append_right _ he)).trans hnames
  refine ⟨hwords, fun r hr => ⟨name_le _ (List.mem_map_of_mem hr), (wf.addresses r hr).le.trans hlen⟩,
    fun v hv => ⟨hinl v hv, fun e he => ?_, fun p hp => name_le _ (wf.ports v hv p hp)⟩,
    fun ev hev' => ⟨(WiringEvent.kind_le_of_shaped (shape.wiring.1 ev hev')).trans (by omega),
      fun iv hiv => ⟨rec_le _ (List.mem_flatMap.mpr ⟨ev, hev', List.mem_map.mpr ⟨iv, hiv, rfl⟩⟩),
        (hev ev hev' iv hiv).1, (hev ev hev' iv hiv).2⟩⟩,
    fun st hst' => ⟨rec_le _ (shape.strands st hst'), hst st hst'⟩, hpr, hne⟩
  -- the recipes: the owners are old nodes, nodes of the record
  rcases shape.mem_nodes v hv with ⟨l, hl⟩ | ho
  · rw [hl] at he
    cases he
  · rcases shape.oldNodes v ho with ⟨l, -, hl⟩ | ⟨recipe, hr, hlab, -⟩
    · rw [hl] at he
      cases he
    · have hre : recipe = e := Sum.inr.inj (hr.symm.trans he)
      subst hre
      exact Expr.numbersBelow_of_le h5 _ (fun l hl => hrec l (hlab l hl))
        (fun w hw => (Expr.addresses_lt_of_within _ _ (wf.recipes v hv _ hr) w hw).le.trans hlen)

end MacroState.NumbersBelow

/-! ## The word nodes written after a program -/

/-- **Word nodes written after a program**: their letters are at most `Λ` and the words they read are at addresses
below `n`. -/
def WordsAfter (Λ n : ℕ) (more : WordProgram) : Prop :=
  ∀ nd ∈ more, (∀ a b, nd = .letter a b → a ≤ Λ) ∧ (∀ x y, nd = .cat x y → x < n ∧ y < n) ∧
    ∀ x, nd = .dual x → x < n

namespace WordsAfter

variable {Λ n : ℕ}

/-- The empty list of word nodes consists of new words after `n`. -/
theorem nil : WordsAfter Λ n [] := fun _ h => absurd h List.not_mem_nil

/-- An empty word node is a new word after `n`. -/
theorem empty : WordsAfter Λ n [.empty] := by
  intro nd hnd
  rw [List.mem_singleton] at hnd
  subst hnd
  exact ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h), fun _ h => (by cases h)⟩

/-- New words after `n` are new words after any larger bound. -/
theorem mono {n' : ℕ} {more : WordProgram} (h : WordsAfter Λ n more) (hn : n ≤ n') : WordsAfter Λ n' more :=
  fun nd hnd => ⟨(h nd hnd).1,
    fun x y e => ⟨((h nd hnd).2.1 x y e).1.trans_le hn, ((h nd hnd).2.1 x y e).2.trans_le hn⟩,
    fun x e => ((h nd hnd).2.2 x e).trans_le hn⟩

/-- New words after `n` are preserved by concatenation. -/
theorem append {a b : WordProgram} (ha : WordsAfter Λ n a) (hb : WordsAfter Λ n b) : WordsAfter Λ n (a ++ b) :=
  fun nd hnd => (List.mem_append.mp hnd).elim (ha nd) (hb nd)

/-- New words after `n` are preserved by prepending a new word. -/
theorem cons {nd : WordNode ℕ ℕ} {more : WordProgram} (h₁ : WordsAfter Λ n [nd]) (h₂ : WordsAfter Λ n more) :
    WordsAfter Λ n (nd :: more) :=
  append (a := [nd]) h₁ h₂

/-- A dual of an earlier address is a new word after `n`. -/
theorem dual {x : ℕ} (hx : x < n) : WordsAfter Λ n [.dual x] := by
  intro nd hnd
  rw [List.mem_singleton] at hnd
  subst hnd
  exact ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h), fun _ h => (by cases h; exact hx)⟩

/-- A concatenation of earlier addresses is a new word after `n`. -/
theorem cat {x y : ℕ} (hx : x < n) (hy : y < n) : WordsAfter Λ n [.cat x y] := by
  intro nd hnd
  rw [List.mem_singleton] at hnd
  subst hnd
  exact ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h; exact ⟨hx, hy⟩), fun _ h => (by cases h)⟩

/-- A letter with a bounded name is a new word after `n`. -/
theorem letter {a : ℕ} {b : Bool} (ha : a ≤ Λ) : WordsAfter Λ n [.letter a b] := by
  intro nd hnd
  rw [List.mem_singleton] at hnd
  subst hnd
  exact ⟨fun _ _ h => (by cases h; exact ha), fun _ _ h => (by cases h), fun _ h => (by cases h)⟩

end WordsAfter

/-- **The concatenated word of a crossing reads earlier words**: its nodes read the words of the crossed ribbons,
below `n`, and the nodes written before them. -/
theorem crossNodes_wordsAfter {Λ : ℕ} (addr : ℕ → ℕ) : ∀ (n : ℕ) (ξ : List (ℕ × Bool)), (∀ p ∈ ξ, addr p.1 < n) →
    WordsAfter Λ (n + (crossNodes addr n ξ).length) (crossNodes addr n ξ)
  | _, [], _ => by
      simp only [crossNodes]
      exact WordsAfter.empty
  | n, (e, b) :: ξ, h => by
      have he : addr e < n := h (e, b) List.mem_cons_self
      have hξ : ∀ p ∈ ξ, addr p.1 < n := fun p hp => h p (List.mem_cons_of_mem _ hp)
      cases b
      · have ih := crossNodes_wordsAfter (Λ := Λ) addr n ξ hξ
        have ne := crossNodes_ne_nil addr n ξ
        have hl : (crossNodes addr n ξ).length ≠ 0 := by simpa using ne
        simp only [crossNodes, Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_singleton]
        exact (ih.mono (by omega)).append (WordsAfter.cat (by omega) (by omega))
      · have ih := crossNodes_wordsAfter (Λ := Λ) addr (n + 1) ξ (fun p hp => (hξ p hp).trans (Nat.lt_succ_self n))
        simp only [crossNodes, ↓reduceIte, List.length_append, List.length_cons]
        exact ((WordsAfter.dual (by omega)).cons (ih.mono (by omega))).append (WordsAfter.cat (by omega) (by omega))

/-- **The concatenated words of several crossings read earlier words**, the crossed addresses below `n`. -/
theorem crossNodesSeq_wordsAfter {Λ : ℕ} (addr : ℕ → ℕ) : ∀ (n : ℕ) (ξs : List (List (ℕ × Bool))),
    (∀ ξ ∈ ξs, ∀ p ∈ ξ, addr p.1 < n) → WordsAfter Λ (n + (crossNodesSeq addr n ξs).length) (crossNodesSeq addr n ξs)
  | _, [], _ => by
      simp only [crossNodesSeq]
      exact WordsAfter.nil
  | n, ξ :: ξs, h => by
      have h₁ := crossNodes_wordsAfter (Λ := Λ) addr n ξ (h ξ List.mem_cons_self)
      have h₂ := crossNodesSeq_wordsAfter (Λ := Λ) addr (n + (crossNodes addr n ξ).length) ξs
        (fun ξ' hξ' p hp => (h ξ' (List.mem_cons_of_mem _ hξ') p hp).trans_le (Nat.le_add_right _ _))
      simp only [crossNodesSeq, List.length_append]
      exact (h₁.mono (by omega)).append (h₂.mono (by omega))

/-- **A drawing grown from the program `ws₀`**: its program is `ws₀` followed by word nodes with letters at most `Λ`
reading earlier words, it is not empty, and the addresses of its ribbons lie in it. -/
structure Grown (Λ : ℕ) (ws₀ : WordProgram) (m : Macro) : Prop where
  words : ∃ more, m.1 = ws₀ ++ more ∧ WordsAfter Λ m.1.length more
  pos : 0 < m.1.length
  addrs : ∀ r ∈ m.2.1, r.2 < m.1.length

namespace Grown

variable {Λ : ℕ} {ws₀ : WordProgram} {m : Macro}

/-- The address of every name in a grown drawing lies in its program. -/
theorem address_lt (h : Grown Λ ws₀ m) (e : ℕ) : m.address e < m.1.length := by
  unfold Macro.address
  cases hl : m.2.1.lookup e with
  | none => exact h.pos
  | some a => exact h.addrs (e, a) (lookup_mem' hl)

/-- A drawing whose ribbons read its program, grown from its own program. -/
theorem start (hpos : 0 < m.1.length) (hm : ∀ r ∈ m.2.1, r.2 < m.1.length) : Grown Λ m.1 m :=
  ⟨⟨[], by rw [List.append_nil], WordsAfter.nil⟩, hpos, hm⟩

/-- A grown state is at least as long as the old words. -/
theorem length_le (h : Grown Λ ws₀ m) : ws₀.length ≤ m.1.length := by
  obtain ⟨more, e, -⟩ := h.words
  rw [e, List.length_append]
  exact Nat.le_add_right _ _

/-- Renaming keeps a state grown. -/
theorem rename (h : Grown Λ ws₀ m) (σ : ℕ → ℕ) : Grown Λ ws₀ (m.rename σ) := by
  refine ⟨h.words, h.pos, fun r hr => ?_⟩
  simp only [Macro.rename, List.mem_map] at hr
  obtain ⟨r₀, hr₀, rfl⟩ := hr
  exact h.addrs r₀ hr₀

/-- Extending by new words keeps a state grown. -/
theorem extendWords (h : Grown Λ ws₀ m) {more : WordProgram} (hm : WordsAfter Λ (m.1.length + more.length) more) :
    Grown Λ ws₀ (m.extendWords more) := by
  obtain ⟨more₀, e, h₀⟩ := h.words
  have hl : (m.extendWords more).1.length = m.1.length + more.length := by
    simp [Macro.extendWords]
  refine ⟨⟨more₀ ++ more, by simp [Macro.extendWords, e], ?_⟩, ?_, fun r hr => ?_⟩
  · rw [hl]
    exact (h₀.mono (Nat.le_add_right _ _)).append hm
  · rw [hl]
    exact Nat.lt_of_lt_of_le h.pos (Nat.le_add_right _ _)
  · rw [hl]
    exact Nat.lt_of_lt_of_le (h.addrs r hr) (Nat.le_add_right _ _)

/-- Replacing a region with fresh ribbons at old addresses keeps a state grown. -/
theorem replaceRegion (h : Grown Λ ws₀ m) (R R' : List MacroVertex) (I : List ℕ) {fresh : List (ℕ × ℕ)}
    (hf : ∀ p ∈ fresh, p.2 < m.1.length) : Grown Λ ws₀ (m.replaceRegion R R' I fresh) := by
  refine ⟨h.words, h.pos, fun r hr => ?_⟩
  rcases List.mem_append.mp hr with hr | hr
  · exact h.addrs r (List.mem_filter.mp hr).1
  · exact hf r hr

/-- Adding a crossing word keeps a state grown. -/
theorem withCross (h : Grown Λ ws₀ m) (ξ : List (ℕ × Bool)) : Grown Λ ws₀ (m.withCross ξ) :=
  h.extendWords (crossNodes_wordsAfter m.address m.1.length ξ fun p _ => h.address_lt p.1)

/-- Growth is transitive. -/
theorem trans {ws₁ : WordProgram} {m' : Macro} (h₁ : Grown Λ ws₀ m) (e : m.1 = ws₁) (h₂ : Grown Λ ws₁ m') :
    Grown Λ ws₀ m' := by
  obtain ⟨a, ea, ha⟩ := h₁.words
  obtain ⟨b, eb, hb⟩ := h₂.words
  have hle : m.1.length ≤ m'.1.length := by rw [e]; exact h₂.length_le
  refine ⟨⟨a ++ b, by rw [eb, ← e, ea, List.append_assoc], (ha.mono hle).append hb⟩, h₂.pos, h₂.addrs⟩

/-- **The word nodes of a grown drawing are below `B`** when those of the program it grew from, the letters `Λ` and its
program are. -/
theorem codes (h : Grown Λ ws₀ m) {B : ℕ} (h4 : 4 ≤ B) (hΛ : Λ ≤ B) (hlen : m.1.length ≤ B)
    (h₀ : ∀ nd ∈ ws₀, (wordNodeCode nd).1 ≤ B ∧ (wordNodeCode nd).2.1 ≤ B ∧ (wordNodeCode nd).2.2 ≤ B) :
    ∀ nd ∈ m.1, (wordNodeCode nd).1 ≤ B ∧ (wordNodeCode nd).2.1 ≤ B ∧ (wordNodeCode nd).2.2 ≤ B := by
  obtain ⟨more, e, hm⟩ := h.words
  intro nd hnd
  rw [e] at hnd
  rcases List.mem_append.mp hnd with hnd | hnd
  · exact h₀ nd hnd
  · obtain ⟨hl, hc, hd⟩ := hm nd hnd
    cases nd with
    | empty => simp [wordNodeCode]
    | letter a b =>
        have := hl a b rfl
        cases b <;> simp [wordNodeCode] <;> omega
    | cat x y =>
        have := hc x y rfl
        simp only [wordNodeCode]
        omega
    | dual x =>
        have := hd x rfl
        simp only [wordNodeCode]
        omega

end Grown

end SymPlGH.Record.Direct
