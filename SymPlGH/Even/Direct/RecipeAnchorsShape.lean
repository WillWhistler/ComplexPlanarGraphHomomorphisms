module

public import SymPlGH.Even.Direct.RecipeAnchorsNFRun
public import SymPlGH.Even.Direct.RecipeAnchorsIsland
public import SymPlGH.Even.Direct.RecipeAnchorsUnglueFirst
public import SymPlGH.Even.Direct.TerminalSegs
public import SymPlGH.Even.Direct.Replay.ReplayRespell
public import SymPlGH.Even.Direct.PureCaps
public import SymPlGH.Even.Direct.CircleCutsCount
public import SymPlGH.Even.Direct.CapsOutCores
public import SymPlGH.Even.Direct.PortsInMoves
public import SymPlGH.Even.Direct.StripWordsMoves
public import SymPlGH.Even.Direct.IslandCapRails

/-!
# The shapes of the owner recipes of the route

Lemmas 14.20, 14.34, 14.36 and 14.37.

The owner recipes of the route are built by the constructions of the route (`RouteRecipeShape`): the completed owners
of the entrance, recipes of occurrences; the owner of a retired island; a junction; an owner with a factor unglued
through a current cup; and the owner the fusion writes from owners of these shapes. The shapes of the owners of a state
(`RouteOwnerShapes`) record, for every owner, its shape, its anchoring over every spelling, that its occurrences read
the empty word, that its decoders read targets with legs: the node of the target of a decoder coupon is the
concatenation of a word with a word of one letter (`LegTarget`, `Expr.LegsOn`; Lemma 14.37, the decoder read at its
output beside the strand on its leg), that its caps are pure: each closes a word of rails or a word off the rails
(`Expr.PureCaps`; Lemmas 14.36 and 14.37, the cap of every word but a word of rails is read), that its caps outside its
island cores close words off the rails (`Expr.CapsOff` at the closure labels of the table, `ReplayTable.coreClose`;
Lemma 14.37, the decoder steps closing the dual strand lie inside the cores), that its transports cross words that
are not empty (`Expr.TransportsLong`; Lemma 14.7, the empty word gives the identity), and that, read as a typed state of
a word of old letters, it reads old letters at its ports outside its island cores and at the ends of the cores
(`Expr.PortsInTyped`; Lemma 14.23, every owner is an old-only disk). At the respelled state every owner then has no
occurrence of an input letter (`RouteOwnerShapes.occEmpty_respell`), is anchored
(`RouteOwnerShapes.anchoredOn_respell`), has anchored inputs (`RouteOwnerShapes.inputsAnchored_respell`): every strand
off the rails leaving at a place of the target ends at a start, the output of an occurrence or a current end of a
transport, or at a place of the target at which it enters; its decoders read targets with legs, since the respelled
state reads shifted copies of the words with the shapes of their nodes (`RouteOwnerShapes.legs_respell`); and its caps
stay pure, a respelled cap reading a copy of the word of a cap (`RouteOwnerShapes.pureCaps_respell`), its caps outside
the island cores off the rails (`RouteOwnerShapes.capsOff_respell`), and its transports cross words that are not empty
(`RouteOwnerShapes.transportsLong_respell`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- **Recipes of one shape whose words have one shape read one word at every occurrence.** -/
theorem wordsRel_of_respellRel {ws ws' : WordProgram} :
    ∀ (r r' : SymPlGH.Record.Direct.Expr), Expr.RespellRel ws ws' r r' → Expr.WordsRel ws ws' r r'
  | .coupon _ _ _, r', h => by
      cases r' <;> simp only [Expr.RespellRel] at h
      exact ⟨h.1, h.2.1.word, h.2.2.word⟩
  | .identity _, r', h => by
      cases r' <;> simp only [Expr.RespellRel] at h
      exact h.word
  | .cup _, r', h => by
      cases r' <;> simp only [Expr.RespellRel] at h
      exact h.word
  | .cap _, r', h => by
      cases r' <;> simp only [Expr.RespellRel] at h
      exact h.word
  | .comp f g, r', h => by
      cases r' <;> simp only [Expr.RespellRel] at h
      exact ⟨wordsRel_of_respellRel f _ h.1, wordsRel_of_respellRel g _ h.2⟩
  | .tensor f g, r', h => by
      cases r' <;> simp only [Expr.RespellRel] at h
      exact ⟨wordsRel_of_respellRel f _ h.1, wordsRel_of_respellRel g _ h.2⟩

/-! ## The legs of the decoders -/

/-- **A target with a leg**: the node at `t` is the concatenation of a word with a word of one letter, both below
`t`. -/
def LegTarget (ws : WordProgram) (t : ℕ) : Prop :=
  ∃ a b y, ws.getD t .empty = .cat a b ∧ a < t ∧ b < t ∧ ws.word b = [y]

/-- **A copy of a target with a leg is a target with a leg.** -/
theorem CopyRel.leg_target {ws ws' : WordProgram} {t t' : ℕ} (h : CopyRel ws ws' t t') (ht : LegTarget ws t) :
    LegTarget ws' t' := by
  obtain ⟨a, b, y, hn, ha, hb, hy⟩ := ht
  cases h with
  | empty h1 _ => rw [hn] at h1; cases h1
  | letter h1 _ => rw [hn] at h1; cases h1
  | cat h1 h2 hl hr _ hcr =>
      rw [hn] at h1
      cases h1
      exact ⟨_, _, y, h2, hl.mp ha, hr.mp hb, (hcr hb).word.trans hy⟩
  | dual h1 _ _ _ => rw [hn] at h1; cases h1

/-- **A target with a leg in the program stays one when words are appended.** -/
theorem LegTarget.append {ws : WordProgram} {t : ℕ} (h : LegTarget ws t) (ht : t < ws.length) (more : WordProgram) :
    LegTarget (ws ++ more) t := by
  obtain ⟨a, b, y, hn, ha, hb, hy⟩ := h
  exact ⟨a, b, y, by rw [List.getD_append _ _ _ _ ht]; exact hn, ha, hb,
    by rw [WordProgram.word_append _ _ (hb.trans ht)]; exact hy⟩

/-- The coupons of a recipe read addresses below every bound of the recipe. -/
theorem Expr.Within.triple {n : ℕ} : ∀ {e : SymPlGH.Record.Direct.Expr}, e.Within n →
    ∀ c ∈ recipeTriples e, c.2.1 < n ∧ c.2.2 < n
  | .coupon _ _ _, h, c, hc => by
      simp only [recipeTriples, List.mem_singleton] at hc
      subst hc
      exact h
  | .identity _, _, _, hc => by simp [recipeTriples] at hc
  | .cup _, _, _, hc => by simp [recipeTriples] at hc
  | .cap _, _, _, hc => by simp [recipeTriples] at hc
  | .comp _ _, h, c, hc => by
      rcases List.mem_append.mp hc with hc | hc
      · exact Expr.Within.triple h.1 c hc
      · exact Expr.Within.triple h.2 c hc
  | .tensor _ _, h, c, hc => by
      rcases List.mem_append.mp hc with hc | hc
      · exact Expr.Within.triple h.1 c hc
      · exact Expr.Within.triple h.2 c hc

/-- **The coupons of a respelled recipe are copies of the coupons of the recipe**, with their labels. -/
theorem Expr.RespellRel.exists_triple {ws ws' : WordProgram} :
    ∀ (r r' : SymPlGH.Record.Direct.Expr), Expr.RespellRel ws ws' r r' →
      ∀ c' ∈ recipeTriples r', ∃ c ∈ recipeTriples r, c.1 = c'.1 ∧ CopyRel ws ws' c.2.2 c'.2.2
  | .coupon l s t, r', h, c', hc' => by
      cases r' <;> simp only [Expr.RespellRel] at h
      simp only [recipeTriples, List.mem_singleton] at hc'
      subst hc'
      exact ⟨(l, s, t), List.mem_singleton_self _, h.1, h.2.2⟩
  | .identity _, r', h, c', hc' => by
      cases r' <;> simp only [Expr.RespellRel] at h
      simp [recipeTriples] at hc'
  | .cup _, r', h, c', hc' => by
      cases r' <;> simp only [Expr.RespellRel] at h
      simp [recipeTriples] at hc'
  | .cap _, r', h, c', hc' => by
      cases r' <;> simp only [Expr.RespellRel] at h
      simp [recipeTriples] at hc'
  | .comp f g, r', h, c', hc' => by
      cases r' <;> simp only [Expr.RespellRel] at h
      rcases List.mem_append.mp hc' with hc' | hc'
      · obtain ⟨c, hc, e⟩ := Expr.RespellRel.exists_triple f _ h.1 c' hc'
        exact ⟨c, List.mem_append_left _ hc, e⟩
      · obtain ⟨c, hc, e⟩ := Expr.RespellRel.exists_triple g _ h.2 c' hc'
        exact ⟨c, List.mem_append_right _ hc, e⟩
  | .tensor f g, r', h, c', hc' => by
      cases r' <;> simp only [Expr.RespellRel] at h
      rcases List.mem_append.mp hc' with hc' | hc'
      · obtain ⟨c, hc, e⟩ := Expr.RespellRel.exists_triple f _ h.1 c' hc'
        exact ⟨c, List.mem_append_left _ hc, e⟩
      · obtain ⟨c, hc, e⟩ := Expr.RespellRel.exists_triple g _ h.2 c' hc'
        exact ⟨c, List.mem_append_right _ hc, e⟩

/-- **The decoders of a recipe read targets with legs** (Lemma 14.37): every coupon of the recipe whose label is a
decoder reads a target with a leg. -/
def Expr.LegsOn (ws : WordProgram) (decoder : ℕ → Bool) (r : SymPlGH.Record.Direct.Expr) : Prop :=
  ∀ c ∈ recipeTriples r, decoder c.1 = true → LegTarget ws c.2.2

/-- A recipe without decoder coupons reads targets with legs. -/
theorem Expr.LegsOn.of_none {ws : WordProgram} {decoder : ℕ → Bool} {r : SymPlGH.Record.Direct.Expr}
    (h : ∀ c ∈ recipeTriples r, decoder c.1 = false) : r.LegsOn ws decoder :=
  fun c hc hd => absurd hd (by rw [h c hc]; exact Bool.false_ne_true)

/-- **The decoders of a recipe of the program keep their legs when words are appended.** -/
theorem Expr.LegsOn.append {ws : WordProgram} {decoder : ℕ → Bool} {r : SymPlGH.Record.Direct.Expr}
    (h : r.LegsOn ws decoder) (hin : r.Within ws.length) (more : WordProgram) : r.LegsOn (ws ++ more) decoder :=
  fun c hc hd => (h c hc hd).append (Expr.Within.triple hin c hc).2 more

/-- **The decoders of a respelled recipe read targets with legs** when those of the recipe do. -/
theorem Expr.LegsOn.of_respellRel {ws ws' : WordProgram} {decoder : ℕ → Bool} {r r' : SymPlGH.Record.Direct.Expr}
    (hrel : Expr.RespellRel ws ws' r r') (h : r.LegsOn ws decoder) : r'.LegsOn ws' decoder := by
  intro c' hc' hd
  obtain ⟨c, hc, h1, hcopy⟩ := Expr.RespellRel.exists_triple r r' hrel c' hc'
  exact hcopy.leg_target (h c hc (by rw [h1]; exact hd))

/-- **The decoders of the owners of a state read targets with legs** (Lemma 14.37), the decoders given by their
flags. -/
def DecoderLegTargets (decoder : ℕ → Bool) (p : MacroState) : Prop :=
  ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → r.LegsOn p.1.1 decoder

/-- **The decoders of the respelled owners read targets with legs** when those of the owners do: a respelled owner reads
the shifted copy of each word of the owner, with the shape of its node. -/
theorem DecoderLegTargets.respell {decoder : ℕ → Bool} {p : MacroState} (h : DecoderLegTargets decoder p)
    (hwf : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → r.Within p.1.1.length) :
    DecoderLegTargets decoder (respellState p) := by
  intro v' hv' r' hr'
  obtain ⟨v, hv, -, ⟨l, hl, hvv⟩ | ⟨recipe, r'', hr, hr'', hrel, -⟩⟩ :=
    exists_rel_of_mem_right (respellState_nodes p hwf) v' hv'
  · rw [hvv, hl] at hr'
    exact absurd hr' Sum.inl_ne_inr
  · rw [hr''] at hr'
    obtain rfl := Sum.inr.inj hr'
    exact Expr.LegsOn.of_respellRel hrel (h v hv recipe hr)

/-! ## The transports cross words that are not empty -/

/-- **The transports of a recipe cross words that are not empty** (Lemma 14.7: the empty word gives the identity, and no
transport is written across it): every coupon at the transport label `tl` reads a source word of at least two letters,
the crossed word and the current. -/
def Expr.TransportsLong (ws : WordProgram) (tl : ℕ) (r : SymPlGH.Record.Direct.Expr) : Prop :=
  ∀ c ∈ recipeTriples r, c.1 = tl → 2 ≤ (ws.word c.2.1).length

/-- A recipe with no coupon at the transport label has its transports long. -/
theorem Expr.TransportsLong.of_ne {ws : WordProgram} {tl : ℕ} {r : SymPlGH.Record.Direct.Expr}
    (h : ∀ c ∈ recipeTriples r, c.1 ≠ tl) : r.TransportsLong ws tl :=
  fun c hc e => absurd e (h c hc)

/-- **The transports of a recipe of the program stay long when words are appended.** -/
theorem Expr.TransportsLong.append {ws : WordProgram} {tl : ℕ} {r : SymPlGH.Record.Direct.Expr}
    (h : r.TransportsLong ws tl) (hin : r.Within ws.length) (more : WordProgram) : r.TransportsLong (ws ++ more) tl :=
  fun c hc e => by
    rw [WordProgram.word_append _ _ (Expr.Within.triple hin c hc).1]
    exact h c hc e

/-- **The transports of a spelling are long** when those of the recipe are: a spelling reads the words of the recipe. -/
theorem Expr.TransportsLong.of_wordsRel {ws ws' : WordProgram} {tl : ℕ} :
    ∀ {r r' : SymPlGH.Record.Direct.Expr}, Expr.WordsRel ws ws' r r' → r.TransportsLong ws tl →
      r'.TransportsLong ws' tl
  | .coupon l s t, .coupon l' s' t', h, ht => by
      obtain ⟨rfl, hs, -⟩ := h
      intro c hc e
      simp only [recipeTriples, List.mem_singleton] at hc
      subst hc
      rw [hs]
      exact ht (l, s, t) (by simp [recipeTriples]) e
  | .identity _, .identity _, _, _ => fun c hc => by simp [recipeTriples] at hc
  | .cup _, .cup _, _, _ => fun c hc => by simp [recipeTriples] at hc
  | .cap _, .cap _, _, _ => fun c hc => by simp [recipeTriples] at hc
  | .comp f g, .comp f' g', h, ht => by
      have hf := Expr.TransportsLong.of_wordsRel h.1 fun c hc => ht c (List.mem_append_left _ hc)
      have hg := Expr.TransportsLong.of_wordsRel h.2 fun c hc => ht c (List.mem_append_right _ hc)
      intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · exact hf c hc
      · exact hg c hc
  | .tensor f g, .tensor f' g', h, ht => by
      have hf := Expr.TransportsLong.of_wordsRel h.1 fun c hc => ht c (List.mem_append_left _ hc)
      have hg := Expr.TransportsLong.of_wordsRel h.2 fun c hc => ht c (List.mem_append_right _ hc)
      intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · exact hf c hc
      · exact hg c hc

/-- **The transports of the owners of a state cross words that are not empty** (Section 14). -/
def TransportsLongAt (tl : ℕ) (p : MacroState) : Prop :=
  ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → r.TransportsLong p.1.1 tl

section Shape

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (X : T.FoldedExtraction) (listOne decoder : ℕ → Bool)

/-- **The shapes of the owner recipes of the route** (Lemmas 14.20, 14.22 and 14.23): the completed
owners of the entrance, recipes of occurrences, identities and caps; the owner of a retired island, its enlarged recipe
at the island labels of the table on the strand of its shore, its vacuum neither of list `1` nor a decoder and its
grafts at decoders of the shore, at least one, and its closure at a chart of the shore; a junction; an owner with its
last or its first factor unglued through a current cup, an old coupon; the owner the fusion writes from owners of
these shapes and coupon nodes neither of list `1` nor decoders, its factors of their shores. -/
inductive RouteRecipeShape : SymPlGH.Record.Direct.Expr → Prop
  | occTree {r : SymPlGH.Record.Direct.Expr} : r.OccTreeShape listOne decoder → RouteRecipeShape r
  | island (s : Bool) (e ω src tgt : ℕ) (ta : TreeAddrs) (ea : EnlargedAddrs) (ws : WordProgram) (ad : IslandAddrs)
      (N chartL : ℕ) (gs : List GraftedDecoder) : listOne ω = false → (∀ g ∈ gs, g.decoder ∈ T.decoders s) →
      gs ≠ [] → chartL ∈ T.charts s → decoder ω = false → RouteRecipeShape (.comp (islandVacua s e (.coupon ω src tgt))
        (islandJE ta ea ws T.islandLabel (T.L.strand s) ad N chartL gs))
  | junction (e₀ w : ℕ) : RouteRecipeShape (junctionRecipe e₀ w)
  | unglueLast {κ e₀ w l x y z : ℕ} {vb J : SymPlGH.Record.Direct.Expr} :
      RouteRecipeShape (.comp (.tensor vb (.coupon l x y)) J) → κ ∈ T.oldLabels →
      RouteRecipeShape (unglueLast κ e₀ w vb J y z)
  | unglueFirst {κ e₀ w l x y z : ℕ} {va J : SymPlGH.Record.Direct.Expr} :
      RouteRecipeShape (.comp (.tensor (.coupon l x y) va) J) → κ ∈ T.oldLabels →
      RouteRecipeShape (unglueFirst κ e₀ w va J z)
  | fused (m : Macro) (O : List MacroVertex) (IO : List ℕ) (Bd : List (ℕ × Bool)) :
      (∀ v ∈ O, ∀ l, v.1 = .inl l → listOne l = false) → (∀ v ∈ O, ∀ r, v.1 = .inr r → RouteRecipeShape r) →
      T.FactorOK true (X.fusedNode m O IO Bd).2.fb → T.FactorOK false (X.fusedNode m O IO Bd).2.fa →
      (∀ v ∈ O, ∀ l, v.1 = .inl l → decoder l = false) →
      RouteRecipeShape (X.ownerRecipe (X.fuseF m O IO Bd) (X.fusedNode m O IO Bd).2)

variable (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool) (tl : ℕ)

/-- **The shapes of the owners of a state** (Lemmas 14.7, 14.34, 14.36 and 14.37): every owner recipe has a
shape of the route, is anchored over every spelling, its occurrences read the empty word, its decoders read targets
with legs, its caps close words of rails or words off the rails, its caps outside its island cores close words off the
rails, its transports cross words that are not empty, read as a typed state of a word of old letters, it reads old
letters at its ports outside its island cores and at the ends of the cores, and its islands have the outer words of
their word subdivisions and their caps on the rails. -/
def RouteOwnerShapes (p : MacroState) : Prop :=
  ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r →
    RouteRecipeShape T X listOne decoder r ∧ r.AnchoredRecipe p.1.1 listOne tsrc rail tl ∧ r.OccEmpty p.1.1 listOne ∧
      r.LegsOn p.1.1 decoder ∧ r.PureCaps p.1.1 rail ∧ r.CapsOff T.coreClose p.1.1 rail ∧
        r.TransportsLong p.1.1 T.transportLabel ∧ r.PortsInTyped T.coreClose p.1.1 (fun a => a.1 ∈ T.oldLetters) ∧
          Expr.IslandsR (T.ownerClose listOne) (fun e => e.StripWordsR T.CoreStrip p.1.1) r ∧
            Expr.IslandsR (T.ownerClose listOne) (Expr.CapRails rail p.1.1) r

variable {T X listOne decoder tsrc rail tl}

/-- The owner recipe of a node of the respelled state respells the owner recipe of a node of the state. -/
theorem exists_respelled {p : MacroState}
    (hwf : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → r.Within p.1.1.length) {v' : MacroVertex}
    (hv' : v' ∈ (respellState p).1.2.2) {r' : SymPlGH.Record.Direct.Expr} (hr' : v'.1 = .inr r') :
    ∃ v ∈ p.1.2.2, ∃ r, v.1 = .inr r ∧ Expr.WordsRel p.1.1 (respellState p).1.1 r r' := by
  obtain ⟨v, hv, -, ⟨l, hl, hvv⟩ | ⟨recipe, r'', hr, hr'', hrel, -⟩⟩ :=
    exists_rel_of_mem_right (respellState_nodes p hwf) v' hv'
  · rw [hvv, hl] at hr'
    exact absurd hr' Sum.inl_ne_inr
  · rw [hr''] at hr'
    obtain rfl := Sum.inr.inj hr'
    exact ⟨v, hv, recipe, hr, wordsRel_of_respellRel _ _ hrel⟩

/-- **At the respelled state no occurrence of an owner reads an input letter** (Section 14): every occurrence reads the
empty word. -/
theorem RouteOwnerShapes.occEmpty_respell {p : MacroState} (h : RouteOwnerShapes T X listOne decoder tsrc rail tl p)
    (hwf : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → r.Within p.1.1.length) :
    ∀ v ∈ (respellState p).1.2.2, ∀ r, v.1 = .inr r → r.OccEmpty (respellState p).1.1 listOne := by
  intro v' hv' r' hr'
  obtain ⟨v, hv, r, hr, hrel⟩ := exists_respelled hwf hv' hr'
  exact Expr.OccEmpty.of_wordsRel hrel (h v hv r hr).2.2.1

/-- The addresses of an owner of a state whose owners read distinct addresses are distinct. -/
theorem addresses_nodup_of_owners {vs : List MacroVertex} (h : (ownerAddresses vs).Nodup) {v : MacroVertex}
    (hv : v ∈ vs) {r : SymPlGH.Record.Direct.Expr} (hr : v.1 = .inr r) : r.addresses.Nodup := by
  have := (List.nodup_flatMap.mp h).1 v hv
  rw [hr] at this
  exact this

/-- **Every owner of the respelled state is anchored** (Lemma 14.34). -/
theorem RouteOwnerShapes.anchoredOn_respell {p : MacroState} (h : RouteOwnerShapes T X listOne decoder tsrc rail tl p)
    (hwf : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → r.Within p.1.1.length) (hS : SegFacts listOne tsrc (respellState p))
    (hT : ∀ v ∈ (respellState p).1.2.2, ∀ r, v.1 = .inr r → r.TablesOnce (respellState p).1.1 listOne tsrc) :
    ∀ v ∈ (respellState p).1.2.2, ∀ r, v.1 = .inr r → r.AnchoredOn (respellState p).1.1 listOne tsrc rail tl := by
  intro v' hv' r' hr'
  obtain ⟨v, hv, r, hr, hrel⟩ := exists_respelled hwf hv' hr'
  exact (h v hv r hr).2.1 _ r' hrel (addresses_nodup_of_owners (respellState_addresses_nodup p hwf) hv' hr')
    (hT v' hv' r' hr') (hS.words v' hv' r' hr').1 (hS.tables v' hv' r' hr')

/-- **Every owner of the respelled state has anchored inputs** (Lemma 14.34): a strand
off the rails leaving at a place of the target, or from the end inside an occurrence of an input letter, ends at a
start or at a place of the target at which it enters. -/
theorem RouteOwnerShapes.inputsAnchored_respell {p : MacroState}
    (h : RouteOwnerShapes T X listOne decoder tsrc rail tl p)
    (hwf : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → r.Within p.1.1.length) (hS : SegFacts listOne tsrc (respellState p))
    (hT : ∀ v ∈ (respellState p).1.2.2, ∀ r, v.1 = .inr r → r.TablesOnce (respellState p).1.1 listOne tsrc)
    (hrail : ∀ a, rail (dualLetter a) = rail a) :
    ∀ v ∈ (respellState p).1.2.2, ∀ r, v.1 = .inr r →
      r.InputsAnchored (respellState p).1.1 listOne tsrc rail tl (ownerLab listOne tsrc (respellState p) v) := by
  intro v hv r hr
  exact Expr.inputsAnchored_of_anchoredOn (h.anchoredOn_respell hwf hS hT v hv r hr)
    (addresses_nodup_of_owners (respellState_addresses_nodup p hwf) hv hr) (hT v hv r hr) (hS.words v hv r hr).1
    (ownerLab_spec hS hv hr).1 (hS.tables v hv r hr) (hS.words v hv r hr).2.1 hrail

/-- The decoders of the owners of a state with the shapes of the route read targets with legs. -/
theorem RouteOwnerShapes.legs {p : MacroState} (h : RouteOwnerShapes T X listOne decoder tsrc rail tl p) :
    DecoderLegTargets decoder p :=
  fun v hv r hr => (h v hv r hr).2.2.2.1

/-- **The decoders of every owner of the respelled state read targets with legs** (Lemma 14.37). -/
theorem RouteOwnerShapes.legs_respell {p : MacroState} (h : RouteOwnerShapes T X listOne decoder tsrc rail tl p)
    (hwf : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → r.Within p.1.1.length) : DecoderLegTargets decoder (respellState p) :=
  h.legs.respell hwf

/-- **The caps of a respelled recipe are pure** when those of the recipe are: a respelled cap reads a copy of the word
of a cap of the recipe. -/
theorem Expr.PureCaps.of_respellRel {ws ws' : WordProgram} {r r' : SymPlGH.Record.Direct.Expr}
    (hrel : Expr.RespellRel ws ws' r r') (h : r.PureCaps ws rail) : r'.PureCaps ws' rail := by
  refine Expr.pureCaps_iff.mpr fun w hw => ?_
  obtain ⟨a, ha, e⟩ := Expr.RespellRel.capAddrs hrel w hw
  rw [e]
  exact Expr.pureCaps_iff.mp h a ha

/-- **The caps of the owners of a state are pure** (Lemmas 14.36 and 14.37): every cap of an owner closes a word of
rails or a word off the rails. -/
def PureCapsAt (rail : Letter → Bool) (p : MacroState) : Prop :=
  ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → r.PureCaps p.1.1 rail

/-- **The caps of the respelled owners are pure** when those of the owners are. -/
theorem PureCapsAt.respell {p : MacroState} (h : PureCapsAt rail p)
    (hwf : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → r.Within p.1.1.length) : PureCapsAt rail (respellState p) := by
  intro v' hv' r' hr'
  obtain ⟨v, hv, -, ⟨l, hl, hvv⟩ | ⟨recipe, r'', hr, hr'', hrel, -⟩⟩ :=
    exists_rel_of_mem_right (respellState_nodes p hwf) v' hv'
  · rw [hvv, hl] at hr'
    exact absurd hr' Sum.inl_ne_inr
  · rw [hr''] at hr'
    obtain rfl := Sum.inr.inj hr'
    exact Expr.PureCaps.of_respellRel hrel (h v hv recipe hr)

/-- The caps of the owners of a state with the shapes of the route are pure. -/
theorem RouteOwnerShapes.pure_caps {p : MacroState} (h : RouteOwnerShapes T X listOne decoder tsrc rail tl p) :
    PureCapsAt rail p :=
  fun v hv r hr => (h v hv r hr).2.2.2.2.1

/-- **The caps of every owner of the respelled state are pure** (Lemmas 14.36 and 14.37). -/
theorem RouteOwnerShapes.pureCaps_respell {p : MacroState} (h : RouteOwnerShapes T X listOne decoder tsrc rail tl p)
    (hwf : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → r.Within p.1.1.length) : PureCapsAt rail (respellState p) :=
  h.pure_caps.respell hwf

/-- The caps of the owners of a state with the shapes of the route outside their island cores are off the rails. -/
theorem RouteOwnerShapes.caps_off {p : MacroState} (h : RouteOwnerShapes T X listOne decoder tsrc rail tl p) :
    CapsOffAt T.coreClose rail p :=
  fun v hv r hr => (h v hv r hr).2.2.2.2.2.1

/-- **The caps of every owner of the respelled state outside its island cores close words off the rails**
(Lemmas 14.36 and 14.37). -/
theorem RouteOwnerShapes.capsOff_respell {p : MacroState} (h : RouteOwnerShapes T X listOne decoder tsrc rail tl p)
    (hwf : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → r.Within p.1.1.length) : CapsOffAt T.coreClose rail (respellState p) :=
  h.caps_off.respell hwf

/-- **The transports of every owner of the respelled state cross words that are not empty** (Section 14): a respelled
owner reads the words of the owner. -/
theorem RouteOwnerShapes.transportsLong_respell {p : MacroState}
    (h : RouteOwnerShapes T X listOne decoder tsrc rail tl p)
    (hwf : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → r.Within p.1.1.length) :
    TransportsLongAt T.transportLabel (respellState p) := by
  intro v' hv' r' hr'
  obtain ⟨v, hv, r, hr, hrel⟩ := exists_respelled hwf hv' hr'
  exact Expr.TransportsLong.of_wordsRel hrel (h v hv r hr).2.2.2.2.2.2.1

/-- **The owners of a state with the shapes of the route read old letters at their ports outside their island cores
and at the ends of the cores, as typed states of words of old letters** (Lemmas 14.23 and 14.37). -/
theorem RouteOwnerShapes.portsTyped {p : MacroState} (h : RouteOwnerShapes T X listOne decoder tsrc rail tl p) :
    ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → r.PortsInTyped T.coreClose p.1.1 (fun a => a.1 ∈ T.oldLetters) :=
  fun v hv r hr => (h v hv r hr).2.2.2.2.2.2.2.1

/-- **The islands of the owners of a state with the shapes of the route have the outer words of their word
subdivisions** (Lemma 14.37). -/
theorem RouteOwnerShapes.stripWords {p : MacroState} (h : RouteOwnerShapes T X listOne decoder tsrc rail tl p) :
    ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r →
      Expr.IslandsR (T.ownerClose listOne) (fun e => e.StripWordsR T.CoreStrip p.1.1) r :=
  fun v hv r hr => (h v hv r hr).2.2.2.2.2.2.2.2.1

/-- **The islands of the owners of a state with the shapes of the route have their caps on the rails**
(Lemmas 14.36 and 14.37). -/
theorem RouteOwnerShapes.capRails {p : MacroState} (h : RouteOwnerShapes T X listOne decoder tsrc rail tl p) :
    IslandCapRailsAt (T.ownerClose listOne) rail p :=
  fun v hv r hr => (h v hv r hr).2.2.2.2.2.2.2.2.2

/-- **The islands of the owners of the respelled state have the outer words of their word subdivisions**
(Lemma 14.37): a respelled owner reads the words of the owner. -/
theorem RouteOwnerShapes.stripWords_respell {p : MacroState} (h : RouteOwnerShapes T X listOne decoder tsrc rail tl p)
    (hwf : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → r.Within p.1.1.length) :
    ∀ v ∈ (respellState p).1.2.2, ∀ r, v.1 = .inr r →
      Expr.IslandsR (T.ownerClose listOne) (fun e => e.StripWordsR T.CoreStrip (respellState p).1.1) r := by
  intro v' hv' r' hr'
  obtain ⟨v, hv, r, hr, hrel⟩ := exists_respelled hwf hv' hr'
  exact Expr.IslandsR.stripWords_of_wordsRel hrel (h.stripWords v hv r hr)

end Shape

end SymPlGH.Record.Direct
