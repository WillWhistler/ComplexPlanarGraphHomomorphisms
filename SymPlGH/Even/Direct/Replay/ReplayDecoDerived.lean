module

public import SymPlGH.Even.Direct.Replay.ReplayDecoRibbons
public import SymPlGH.Even.Direct.Replay.ReplayDecoCopy
public import SymPlGH.Even.Direct.Replay.ReplaySegments
public import SymPlGH.Even.Direct.RelationDepth
public import SymPlGH.Even.Direct.Replay.ReplayCircleCuts
public import SymPlGH.Even.Direct.Replay.ReplayOwnerLabelsTrace

/-!
# The decorated replay of a state

Lemma 14.34 (each stored word has an immutable
address, and an owner recipe has empty source and target equal to the concatenation of its ordered port words. Each
segment references a ribbon interval forward or in reversed dual order, or starts a fresh letter),
Lemmas 14.34 and 14.36.

The decorated replay of a state is a function of the state. Its program is the decorated replay program with the
wrappers of the ribbons (`ribbonProgram`), followed by the recipe words of the owners, each a copy of the node tree of
the drawing's word at its address (`copyChains`): the letters of the drawing, every letter labelled by the strand it
lies on; then the prefix, the letter and the suffix of the word of the cap at every cut of a circle inside an owner
(`cutStarts`, the cuts of the datum). The segments of a ribbon are the leaf occurrences of its word (`occSegs`); the
segments of a recipe word, and the members of the segments of a recipe relative to its owner, are the data of the owner
(`RecipeDatum`): a segment of a recipe word references the letter of the start of a strand of the replay, or the
letter of the recipe word at which a strand of the recipe meeting no port starts. Such a strand carries a label above
every start (`freshRibbon`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

/-! ## The recipe words -/

/-- The words of the recipes of the owners of a state, each once, in the order of the owners. -/
def recipeAddrs (p : MacroState) : List ℕ :=
  (p.1.2.2.flatMap fun v => match v.1 with
    | .inl _ => []
    | .inr recipe => recipe.addresses).dedup

/-- A ribbon above the ribbon of every start: the labels `(freshRibbon p, a)` are not starts. -/
def freshRibbon (p : MacroState) : ℕ := (p.strands.map Prod.fst).foldr max 0 + 1

/-- Every strand ribbon is below the fresh ribbon. -/
theorem lt_freshRibbon {p : MacroState} {s : StrandStart} (hs : s ∈ p.strands) : s.1 < freshRibbon p := by
  have key : ∀ (l : List ℕ), ∀ x ∈ l, x ≤ l.foldr max 0 := by
    intro l
    induction l with
    | nil => intro x hx; simp at hx
    | cons y l ih =>
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact le_max_left _ _
        · exact le_trans (ih x hx) (le_max_right _ _)
  have := key _ s.1 (List.mem_map_of_mem hs)
  unfold freshRibbon
  omega

/-- **The label of a node of the decorated replay** for the recipe words: the label of a letter node of the replay of
the starts; at a letter of a recipe word, the fresh label `(freshRibbon p, a)` of the strand of the recipe starting
there. -/
def nodeLabel (p : MacroState) (a : ℕ) : ℕ × ℕ :=
  if a < (ribbonProgram p).length then
    match (realProgram p).node a with
    | .letter t => t.2
    | _ => (0, 0)
  else (freshRibbon p, a)

/-- **The labelled word of a recipe address under its segments**: the letters of the drawing, the `i`-th labelled by
the node of the `i`-th segment. -/
def recipeLabelled (p : MacroState) (σ : List (ℕ × Bool × Bool × ℕ)) (w : ℕ) : LabelledWord :=
  (p.1.1.word w).zipIdx.map fun xi => (xi.1, nodeLabel p ((σ[xi.2]?.map Prod.fst).getD 0))

/-- The letters of the recipe labelling are the word. -/
theorem map_fst_recipeLabelled (p : MacroState) (σ : List (ℕ × Bool × Bool × ℕ)) (w : ℕ) :
    (recipeLabelled p σ w).map Prod.fst = p.1.1.word w := by
  simp [recipeLabelled, List.map_map, Function.comp_def]

/-- There is one recipe label per letter. -/
theorem length_recipeLabels (p : MacroState) (σ : List (ℕ × Bool × Bool × ℕ)) (w : ℕ) :
    ((recipeLabelled p σ w).map Prod.snd).length = (p.1.1.word w).length := by
  rw [List.length_map, ← map_fst_recipeLabelled p σ w, List.length_map]

/-- The labelled word of a recipe address is its word with its labels. -/
theorem zip_recipeLabelled (p : MacroState) (σ : List (ℕ × Bool × Bool × ℕ)) (w : ℕ) :
    (p.1.1.word w).zip ((recipeLabelled p σ w).map Prod.snd) = recipeLabelled p σ w := by
  rw [← map_fst_recipeLabelled p σ w]
  simpa only [List.unzip_fst, List.unzip_snd] using List.zip_unzip (recipeLabelled p σ w)

/-- **The recipe words copied after a program** (for Theorem 29.2): every listed address in order,
the node tree of its word
in the word program `ws` with its labels (`copyTree`), with the address of every listed word (`0`, the empty word, off
the list). -/
def copyChains (ws : WordProgram) (ps : DecoProgram) (labs : ℕ → List StrandStart) (addrs : List ℕ) :
    DecoProgram × (ℕ → ℕ) :=
  addrs.foldl (fun r w => let q := copyTree ws r.1 w (labs w); (q.1, Function.update r.2 w q.2)) (ps, fun _ => 0)

/-- The invariant of the recipe words written after a program: the written words are their labelled words, the others
are empty; a nonempty written word lies after the program it extends, at its own address. -/
structure ChainsInv (ps : DecoProgram) (lw : ℕ → LabelledWord) (done : List ℕ) (r : DecoProgram × (ℕ → ℕ)) :
    Prop where
  ext : Ext ps r.1
  lt : ∀ w, r.2 w < r.1.length
  word : ∀ w, (r.1.word (r.2 w)).map DecoLetter.erase = if w ∈ done then lw w else []
  ge : ∀ w, w ∈ done → lw w ≠ [] → ps.length ≤ r.2 w
  inj : ∀ w w', w ∈ done → w' ∈ done → lw w ≠ [] → lw w' ≠ [] → r.2 w = r.2 w' → w = w'

/-- Copying the chains keeps the chain invariant. -/
theorem copyChains_go (ws : WordProgram) (ps : DecoProgram) (labs : ℕ → List StrandStart) :
    ∀ (addrs done : List ℕ) (r : DecoProgram × (ℕ → ℕ)), (∀ w ∈ addrs, (labs w).length = (ws.word w).length) →
      ChainsInv ps (fun w => (ws.word w).zip (labs w)) done r →
      ChainsInv ps (fun w => (ws.word w).zip (labs w)) (done ++ addrs)
        (addrs.foldl (fun r w => let q := copyTree ws r.1 w (labs w); (q.1, Function.update r.2 w q.2)) r)
  | [], done, r, _, h => by simpa using h
  | w :: addrs, done, r, hl, h => by
      have e := copyTree_ext ws w r.1 (labs w)
      have l := copyTree_lt ws w r.1 (labs w)
      have g := copyTree_ge ws w r.1 (labs w)
      have wq := copyTree_word ws w r.1 (labs w) (hl w List.mem_cons_self)
      have hnew : ∀ v, v ≠ w → (copyTree ws r.1 w (labs w)).2 ≠ r.2 v := fun v _ => by
        have h2 := h.lt v
        omega
      have step : ChainsInv ps (fun w => (ws.word w).zip (labs w)) (done ++ [w])
          ((copyTree ws r.1 w (labs w)).1, Function.update r.2 w (copyTree ws r.1 w (labs w)).2) := by
        refine ⟨h.ext.trans e, fun v => ?_, fun v => ?_, fun v hv hne => ?_, fun v v' hv hv' hne hne' hvv => ?_⟩
        · by_cases hv : v = w
          · subst hv; simpa using l
          · simpa [hv] using lt_of_lt_of_le (h.lt v) e.length
        · by_cases hv : v = w
          · subst hv
            simp only [Function.update_self]
            rw [wq]
            simp
          · simp only [ne_eq, hv, not_false_eq_true, Function.update_of_ne]
            rw [e.word (h.lt v), h.word v]
            simp [hv]
        · by_cases hvw : v = w
          · subst hvw
            simp only [Function.update_self]
            exact le_trans h.ext.length g
          · simp only [ne_eq, hvw, not_false_eq_true, Function.update_of_ne]
            have hd : v ∈ done := by
              rcases List.mem_append.mp hv with hv | hv
              · exact hv
              · exact absurd (List.mem_singleton.mp hv) hvw
            exact h.ge v hd hne
        · have hd : ∀ u, u ∈ done ++ [w] → u ≠ w → u ∈ done := fun u hu huw => by
            rcases List.mem_append.mp hu with hu | hu
            · exact hu
            · exact absurd (List.mem_singleton.mp hu) huw
          by_cases hvw : v = w
          · by_cases hv'w : v' = w
            · rw [hvw, hv'w]
            · subst hvw
              simp only [Function.update_self, ne_eq, hv'w, not_false_eq_true, Function.update_of_ne] at hvv
              exact absurd hvv (hnew v' hv'w)
          · by_cases hv'w : v' = w
            · subst hv'w
              simp only [Function.update_self, ne_eq, hvw, not_false_eq_true, Function.update_of_ne] at hvv
              exact absurd hvv.symm (hnew v hvw)
            · simp only [ne_eq, hvw, hv'w, not_false_eq_true, Function.update_of_ne] at hvv
              exact h.inj v v' (hd v hv hvw) (hd v' hv' hv'w) hne hne' hvv
      have := copyChains_go ws ps labs addrs (done ++ [w]) _ (fun v hv => hl v (List.mem_cons_of_mem _ hv)) step
      simpa [List.append_assoc] using this

/-- The empty chain invariant holds at the start. -/
theorem chainsInv_nil (ps : DecoProgram) (h0 : 0 < ps.length) (hz : ps.word 0 = []) (lw : ℕ → LabelledWord) :
    ChainsInv ps lw [] (ps, fun _ => 0) :=
  ⟨Ext.refl _, fun _ => h0, fun _ => by simp [hz], fun _ hd _ => absurd hd List.not_mem_nil,
    fun _ _ hd _ _ _ _ => absurd hd List.not_mem_nil⟩

/-- **The recipe words are copied with their labelled words.** -/
theorem copyChains_spec (ws : WordProgram) (ps : DecoProgram) (h0 : 0 < ps.length) (hz : ps.word 0 = [])
    (labs : ℕ → List StrandStart) (addrs : List ℕ) (hl : ∀ w ∈ addrs, (labs w).length = (ws.word w).length) :
    ChainsInv ps (fun w => (ws.word w).zip (labs w)) addrs (copyChains ws ps labs addrs) := by
  have h := copyChains_go ws ps labs addrs [] (ps, fun _ => 0) hl (chainsInv_nil ps h0 hz _)
  simpa [copyChains] using h

/-- Copying chains keeps a program plain. -/
theorem plain_copyChains (ws : WordProgram) {ps : DecoProgram} (h : ps.Plain) (labs : ℕ → List StrandStart)
    (addrs : List ℕ) : (copyChains ws ps labs addrs).1.Plain := by
  have key : ∀ (l : List ℕ) (r : DecoProgram × (ℕ → ℕ)), r.1.Plain →
      (l.foldl (fun r w => let q := copyTree ws r.1 w (labs w); (q.1, Function.update r.2 w q.2)) r).1.Plain := by
    intro l
    induction l with
    | nil => exact fun _ h => h
    | cons w l ih => exact fun r h => ih _ (plain_copyTree ws w r.1 h (labs w))
  exact key addrs _ h

/-- **A map of the labels commutes with the copies of the recipe words**, when it keeps the default label. -/
theorem copyChains_mapLetter (ws : WordProgram) (g : StrandStart → StrandStart) (hg : g (0, 0) = (0, 0))
    (ps : DecoProgram) (labs : ℕ → List StrandStart) (addrs : List ℕ) :
    copyChains ws (ps.map (DecoNode.mapLetter fun t => (t.1, g t.2))) (fun w => (labs w).map g) addrs =
      ((copyChains ws ps labs addrs).1.map (DecoNode.mapLetter fun t => (t.1, g t.2)),
        (copyChains ws ps labs addrs).2) := by
  have key : ∀ (l : List ℕ) (r : DecoProgram × (ℕ → ℕ)),
      l.foldl (fun r w => let q := copyTree ws r.1 w ((labs w).map g); (q.1, Function.update r.2 w q.2))
        (r.1.map (DecoNode.mapLetter fun t => (t.1, g t.2)), r.2) =
      ((l.foldl (fun r w => let q := copyTree ws r.1 w (labs w); (q.1, Function.update r.2 w q.2)) r).1.map
        (DecoNode.mapLetter fun t => (t.1, g t.2)),
        (l.foldl (fun r w => let q := copyTree ws r.1 w (labs w); (q.1, Function.update r.2 w q.2)) r).2) := by
    intro l
    induction l with
    | nil => exact fun _ => rfl
    | cons w l ih =>
        intro r
        simp only [List.foldl_cons]
        rw [copyTree_mapLetter ws g hg]
        exact ih ((copyTree ws r.1 w (labs w)).1, Function.update r.2 w (copyTree ws r.1 w (labs w)).2)
  exact key addrs (ps, fun _ => 0)

/-- Every copied word stays the copy written at its turn. -/
theorem copyChains_root_go (ws : WordProgram) (labs : ℕ → List StrandStart) :
    ∀ (addrs done : List ℕ) (r : DecoProgram × (ℕ → ℕ)),
      (∀ w ∈ done, ∃ q : DecoProgram, Ext (copyTree ws q w (labs w)).1 r.1 ∧ r.2 w = (copyTree ws q w (labs w)).2) →
      ∀ w ∈ done ++ addrs, ∃ q : DecoProgram,
        Ext (copyTree ws q w (labs w)).1
          (addrs.foldl (fun r w => let q := copyTree ws r.1 w (labs w); (q.1, Function.update r.2 w q.2)) r).1 ∧
        (addrs.foldl (fun r w => let q := copyTree ws r.1 w (labs w); (q.1, Function.update r.2 w q.2)) r).2 w =
          (copyTree ws q w (labs w)).2
  | [], done, r, hr => by simpa using hr
  | w :: addrs, done, r, hr => by
      intro v hv
      refine copyChains_root_go ws labs addrs (done ++ [w])
        ((copyTree ws r.1 w (labs w)).1, Function.update r.2 w (copyTree ws r.1 w (labs w)).2) ?_ v
        (by simpa using hv)
      intro u hu
      by_cases huw : u = w
      · subst huw
        exact ⟨r.1, Ext.refl _, by simp⟩
      · have hd : u ∈ done := by
          rcases List.mem_append.mp hu with h | h
          · exact h
          · exact absurd (List.mem_singleton.mp h) huw
        obtain ⟨q, hq1, hq2⟩ := hr u hd
        exact ⟨q, hq1.trans (copyTree_ext ws w r.1 (labs w)), by simp [Function.update_of_ne huw, hq2]⟩

/-- **Every listed word is copied**: its address is the root of a copy of its node, kept by the later copies. -/
theorem copyChains_root (ws : WordProgram) (ps : DecoProgram) (labs : ℕ → List StrandStart) (addrs : List ℕ) :
    ∀ w ∈ addrs, ∃ q : DecoProgram, Ext (copyTree ws q w (labs w)).1 (copyChains ws ps labs addrs).1 ∧
      (copyChains ws ps labs addrs).2 w = (copyTree ws q w (labs w)).2 :=
  fun w hw => copyChains_root_go ws labs addrs [] (ps, fun _ => 0) (fun _ h => absurd h List.not_mem_nil) w
    (by simpa using hw)

/-- **The leaf occurrences of every copied recipe word are those of the drawing's word**, in order and orientation, each
its own letter node carrying the drawing's letter and the label of its place. -/
theorem occs_copyChains (ws : WordProgram) (ps : DecoProgram) (labs : ℕ → List StrandStart) (addrs : List ℕ)
    (hl : ∀ w ∈ addrs, (labs w).length = (ws.word w).length) :
    ∀ w ∈ addrs, List.Forall₂
      (fun y z => y.2 = z.1.2 ∧ (copyChains ws ps labs addrs).1.node y.1 = .letter (leafLetter ws z.1.1, z.2))
      ((copyChains ws ps labs addrs).1.occs ((copyChains ws ps labs addrs).2 w))
      (((liftWords ws).occs w).zip (labs w)) := by
  intro w hw
  obtain ⟨q, hq, he⟩ := copyChains_root ws ps labs addrs w hw
  rw [he, hq.occs (copyTree_lt ws w q (labs w))]
  exact occs_copyTree ws w q (labs w) (hl w hw) _ hq

/-- **Every copied recipe word has the shape of the drawing's word**, in the word program of every extension. -/
theorem copyChains_copyRel (ws : WordProgram) (ps : DecoProgram) (labs : ℕ → List StrandStart) (addrs : List ℕ) :
    ∀ w ∈ addrs, ∀ P : DecoProgram, Ext (copyChains ws ps labs addrs).1 P →
      CopyRel ws (eraseDecorated P) w ((copyChains ws ps labs addrs).2 w) := by
  intro w hw P hP
  obtain ⟨q, hq, he⟩ := copyChains_root ws ps labs addrs w hw
  rw [he]
  exact copyTree_copyRel ws w q (labs w) P (hq.trans hP)

/-! ## The cuts keep a program plain -/

/-- Cutting at a start keeps a program plain. -/
theorem plain_cutStart {ps : DecoProgram} (h : ps.Plain) (z A k : ℕ) : (cutStart z ps A k).1.Plain := by
  have nd : ∀ a b : ℕ, ∀ g j, DecoNode.cat a b ≠ .deco g j := fun _ _ _ _ e => DecoNode.noConfusion e
  unfold cutStart DecoProgram.pushCopy
  exact plain_push (plain_piece _ (plain_piece _ (plain_push (plain_piece _ (plain_push (plain_piece ps h A k true)
    (nd _ _)) A (k + 1) false) (nd _ _)) A (k + 1) true) _ k false) (nd _ _)

/-- Cutting at the starts keeps a program plain. -/
theorem plain_cutStarts (z : ℕ) (addr : ℕ → ℕ) :
    ∀ (ps : DecoProgram) (sts : List StrandStart), ps.Plain → (cutStarts z addr ps sts).1.Plain
  | _, [], h => h
  | _, s :: rest, h => plain_cutStarts z addr _ rest (plain_cutStart h z (addr s.1) s.2)

/-- **The compiled program of a plain program is plain.** -/
theorem plain_compressDeco {progOf : MacroState → DecoProgram} {addrOf : MacroState → ℕ → ℕ} {p : MacroState}
    (h : (progOf p).Plain) : (compressDeco progOf addrOf p).Plain := by
  refine plain_cutStarts _ _ _ _ (plain_push h fun _ _ e => DecoNode.noConfusion e)

/-! ## The decorated replay from the data of the owners -/

/-- **The recipe data of a state** (Lemma 14.36): the segments of every recipe word, one
letter each, the members, relative to every owner, of the segments of its recipe, and the cuts of the circles inside
the owners, each a recipe word and the index of its letter (Lemma 14.34: a circle inside an owner is cut at its first
read). -/
structure RecipeDatum where
  segs : ℕ → List (ℕ × Bool × Bool × ℕ)
  mem : MacroVertex → ℕ × Bool × Bool × ℕ → AccTerm
  cuts : List (ℕ × ℕ)

/-- The recipe words of a state written after the ribbons under a recipe datum. -/
def derivedChains (p : MacroState) (d : RecipeDatum) : DecoProgram × (ℕ → ℕ) :=
  copyChains p.1.1 (ribbonProgram p) (fun w => (recipeLabelled p (d.segs w) w).map Prod.snd) (recipeAddrs p)

/-- The derived chains satisfy the chain invariant. -/
theorem chainsInv_derived (p : MacroState) (d : RecipeDatum) :
    ChainsInv (ribbonProgram p) (fun w => recipeLabelled p (d.segs w) w) (recipeAddrs p) (derivedChains p d) := by
  have h0 : 0 < (ribbonProgram p).length := by
    rw [length_ribbonProgram, length_realProgram]
    have hne : 0 < (labelTable p).1.length := (good_labelTable p).ne
    omega
  have hz : (ribbonProgram p).word 0 = [] := by
    rw [ribbonProgram, DecoProgram.word_append _ _ (by rw [length_realProgram]; exact (good_labelTable p).ne),
      word_realProgram_zero]
  have h := copyChains_spec p.1.1 _ h0 hz (fun w => (recipeLabelled p (d.segs w) w).map Prod.snd) (recipeAddrs p)
    fun w _ => length_recipeLabels p (d.segs w) w
  simp only [zip_recipeLabelled] at h
  exact h

/-! ## The members a recipe threads depend on the segments of its words only -/

section Congr

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} (NT : NodeTables R.signature)
  (ws : WordProgram) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))

/-- The source segments depend only on the segments at the addresses. -/
theorem segSrc_congr {segs segs' : ℕ → List (ℕ × Bool × Bool × ℕ)} :
    ∀ r : SymPlGH.Record.Direct.Expr, (∀ w ∈ r.addresses, segs (ra w) = segs' (ra w)) →
      r.segSrc segs ra = r.segSrc segs' ra
  | .coupon _ s _, h => h s (by simp [Expr.addresses])
  | .identity w, h => h w (by simp [Expr.addresses])
  | .cup _, _ => rfl
  | .cap w, h => by
      simp only [Expr.segSrc]
      rw [h w (by simp [Expr.addresses])]
  | .comp f _, h => segSrc_congr f fun w hw => h w (List.mem_append_left _ hw)
  | .tensor f g, h => by
      simp only [Expr.segSrc]
      rw [segSrc_congr f fun w hw => h w (List.mem_append_left _ hw),
        segSrc_congr g fun w hw => h w (List.mem_append_right _ hw)]

/-- The word counts depend only on the segments at the addresses. -/
theorem cwAt_congr {segs segs' : ℕ → List (ℕ × Bool × Bool × ℕ)} (mem : ℕ × Bool × Bool × ℕ → AccTerm) :
    ∀ (r : SymPlGH.Record.Direct.Expr) (offW k : ℕ), (∀ w ∈ r.addresses, segs (ra w) = segs' (ra w)) →
      cwAt NT ws ra cutsAt segs mem r offW k = cwAt NT ws ra cutsAt segs' mem r offW k
  | .coupon _ _ t, _, _, h => by simp only [cwAt]; rw [h t (by simp [Expr.addresses])]
  | .identity _, _, _, _ => rfl
  | .cup w, _, _, h => by simp only [cwAt]; rw [h w (by simp [Expr.addresses])]
  | .cap _, _, _, _ => rfl
  | .comp f g, offW, k, h => by
      simp only [cwAt]
      rw [cwAt_congr mem f _ _ fun w hw => h w (List.mem_append_left _ hw),
        cwAt_congr mem g _ _ fun w hw => h w (List.mem_append_right _ hw)]
  | .tensor f g, offW, k, h => by
      simp only [cwAt]
      rw [cwAt_congr mem f _ _ fun w hw => h w (List.mem_append_left _ hw),
        cwAt_congr mem g _ _ fun w hw => h w (List.mem_append_right _ hw)]

/-- The variable counts depend only on the segments at the addresses. -/
theorem cvAt_congr {segs segs' : ℕ → List (ℕ × Bool × Bool × ℕ)} (mem : ℕ × Bool × Bool × ℕ → AccTerm) :
    ∀ (r : SymPlGH.Record.Direct.Expr) (offV k : ℕ), (∀ w ∈ r.addresses, segs (ra w) = segs' (ra w)) →
      cvAt NT ws ra cutsAt segs mem r offV k = cvAt NT ws ra cutsAt segs' mem r offV k
  | .coupon _ _ t, _, _, h => by simp only [cvAt]; rw [h t (by simp [Expr.addresses])]
  | .identity _, _, _, _ => rfl
  | .cup _, _, _, _ => rfl
  | .cap _, _, _, _ => rfl
  | .comp f g, offV, k, h => by
      simp only [cvAt]
      rw [cvAt_congr mem f _ _ fun w hw => h w (List.mem_append_left _ hw),
        cvAt_congr mem g _ _ fun w hw => h w (List.mem_append_right _ hw)]
  | .tensor f g, offV, k, h => by
      simp only [cvAt]
      rw [cvAt_congr mem f _ _ fun w hw => h w (List.mem_append_left _ hw),
        cvAt_congr mem g _ _ fun w hw => h w (List.mem_append_right _ hw)]

/-- **The members a recipe threads to its ports read only the segments of its own words.** -/
theorem memOut_congr {segs segs' : ℕ → List (ℕ × Bool × Bool × ℕ)} (cw cv : ℕ → List AccTerm) :
    ∀ (r : SymPlGH.Record.Direct.Expr) (offW offV : ℕ) (ms : List AccTerm),
      (∀ w ∈ r.addresses, segs (ra w) = segs' (ra w)) →
      memOut NT ws ra cutsAt segs cw cv r offW offV ms = memOut NT ws ra cutsAt segs' cw cv r offW offV ms
  | .coupon _ _ _, _, _, _, _ => rfl
  | .identity _, _, _, _, _ => rfl
  | .cup _, _, _, _, _ => rfl
  | .cap _, _, _, _, _ => rfl
  | .comp f g, offW, offV, ms, h => by
      simp only [memOut]
      rw [memOut_congr cw cv f _ _ _ fun w hw => h w (List.mem_append_left _ hw),
        memOut_congr cw cv g _ _ _ fun w hw => h w (List.mem_append_right _ hw)]
  | .tensor f g, offW, offV, ms, h => by
      have hf : ∀ w ∈ f.addresses, segs (ra w) = segs' (ra w) := fun w hw => h w (List.mem_append_left _ hw)
      simp only [memOut, armIn]
      rw [segSrc_congr ra f hf, memOut_congr cw cv f _ _ _ hf,
        memOut_congr cw cv g _ _ _ fun w hw => h w (List.mem_append_right _ hw)]

end Congr

section Derived

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} (NT : NodeTables R.signature)
  (dd : MacroState → RecipeDatum)

/-- **The address of a recipe word.** -/
def derivedRa (p : MacroState) (w : ℕ) : ℕ := (derivedChains p (dd p)).2 w

/-- **The program of the decorated replay** of a state: the recipe words after the ribbons, then the pieces of the
cuts. -/
def derivedProg (p : MacroState) : DecoProgram :=
  (cutStarts 0 (derivedRa dd p) (derivedChains p (dd p)).1 (dd p).cuts).1

/-- **The cuts of the cap word at `w`** with the addresses of their pieces in the decorated replay: the index of the
letter of each cut, then the addresses of its prefix, letter and suffix. -/
def derivedCutsAt (p : MacroState) (w : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  ((dd p).cuts.zip (cutStarts 0 (derivedRa dd p) (derivedChains p (dd p)).1 (dd p).cuts).2).filterMap fun c =>
    if c.1.1 = w then some (c.1.2, c.2) else none

/-- The nonempty recipe word whose letters are written at an address. -/
def recipeAt (p : MacroState) (a : ℕ) : Option ℕ :=
  (recipeAddrs p).find? fun w => decide (derivedRa dd p w = a) && !(p.1.1.word w).isEmpty

/-- The segments of the recipe words of a state, with their ranks in the datum, at the addresses of their words (none
elsewhere). -/
def recipeSegsOf (p : MacroState) (a : ℕ) : List (ℕ × Bool × Bool × ℕ) :=
  match recipeAt dd p a with
  | some w => (dd p).segs w
  | none => []

/-- The number of letters of a ribbon in the decorated replay. -/
def ribbonLen (p : MacroState) (e : ℕ) : ℕ :=
  ((compressDeco (derivedProg dd) wrapperAddr p).occs (wrapperAddr p e)).length

/-- **The letters of the ribbons of a state**: the letter `j` of every ribbon `e`, as `(e, j)`. -/
def ribbonLetters (p : MacroState) : List (ℕ × ℕ) :=
  (p.1.2.1.map Prod.fst).flatMap fun e => (List.range (ribbonLen dd p e)).map fun j => (e, j)

/-- The letter of the run `i` of the port `q`. -/
def runLetter (p : MacroState) (q : ℕ × Bool) (i : ℕ) : ℕ × ℕ :=
  (q.1, if q.2 then ribbonLen dd p q.1 - 1 - i else i)

/-- The run `i` of the port `q` leaves its node: at the `false` end, the letter read in its own orientation. -/
def runLeaves (p : MacroState) (q : ℕ × Bool) (i : ℕ) : Bool :=
  if q.2 then
    !((((compressDeco (derivedProg dd) wrapperAddr p).occs (wrapperAddr p q.1)).getD
      (ribbonLen dd p q.1 - 1 - i) (0, false)).2)
  else (((compressDeco (derivedProg dd) wrapperAddr p).occs (wrapperAddr p q.1)).getD i (0, false)).2

/-- The place of the run `i` of the port `k` of a row among the runs of its ports. -/
def runPos (p : MacroState) (row : List (ℕ × Bool)) (k i : ℕ) : ℕ :=
  ((row.take k).map fun q => ribbonLen dd p q.1).sum + i

/-- **The members an owner threads to the runs of its ports** from the members of its creators in the datum. -/
def threaded (p : MacroState) (v : MacroVertex) : List AccTerm :=
  match v.1 with
  | .inl _ => []
  | .inr recipe =>
      memOut NT (compressWords (derivedProg dd) wrapperAddr p) (derivedRa dd p) (derivedCutsAt dd p)
        (recipeSegsOf dd p)
        (cwAt NT (compressWords (derivedProg dd) wrapperAddr p) (derivedRa dd p) (derivedCutsAt dd p)
          (recipeSegsOf dd p) ((dd p).mem v) recipe 0)
        (cvAt NT (compressWords (derivedProg dd) wrapperAddr p) (derivedRa dd p) (derivedCutsAt dd p)
          (recipeSegsOf dd p) ((dd p).mem v) recipe 0) recipe 0 0 []

/-- **The passages of the strands** (for Lemma 9.14): the letter `y` is one passage behind the
letter `x` when `x` leaves an
owner with a member reading the frame of the run of `y` entering it. -/
def Behind (p : MacroState) (x y : ℕ × ℕ) : Prop :=
  ∃ v ∈ p.1.2.2, ∃ (k : ℕ) (q : ℕ × Bool) (i : ℕ) (k' : ℕ) (q' : ℕ × Bool) (i' : ℕ), v.2[k]? = some q ∧
    v.2[k']? = some q' ∧ i < ribbonLen dd p q.1 ∧ i' < ribbonLen dd p q'.1 ∧ runLeaves dd p q i = true ∧
    x = runLetter dd p q i ∧ y = runLetter dd p q' i' ∧
    runPos dd p v.2 k' i' ∈ AccTerm.frames ((threaded NT dd p v).getD (runPos dd p v.2 k i) .one)

/-- **The passages of the strands have no cycle** (Lemmas 14.23 and 14.34: every strand is one strand of the drawing
with one start; the read of a label that no node starts starts it anew). -/
def PassagesAcyclic (p : MacroState) : Prop :=
  ∀ x ∈ ribbonLetters dd p, ¬ Relation.TransGen (RelDepth.Step (ribbonLetters dd p) (Behind NT dd p)) x x

open Classical in
/-- **The rank of a letter of a ribbon** (Lemma 14.36): its depth along the passages, above its place among the
letters. -/
def ribbonRank (p : MacroState) (x : ℕ × ℕ) : ℕ :=
  if h : PassagesAcyclic NT dd p then
    RelDepth.rank (ribbonLetters dd p) (Behind NT dd p) (RelDepth.wellFounded_step _ _ h) x
  else (ribbonLetters dd p).idxOf x + ((ribbonLetters dd p).length + 1)

/-- The ribbon of the address of a ribbon. -/
def ribbonOf (p : MacroState) (a : ℕ) : ℕ := (p.1.2.1.map Prod.fst).getD (a - (realProgram p).length) 0

/-- **The segments of an address** (Lemma 14.36): at a nonempty recipe word, its segments in the datum; elsewhere the
leaf occurrences of the word in the compiled program, the `i`-th with the rank of the letter `i` of its ribbon. -/
def derivedSegs (p : MacroState) (a : ℕ) : List (ℕ × Bool × Bool × ℕ) :=
  match recipeAt dd p a with
  | some w => (dd p).segs w
  | none => occSegs (compressDeco (derivedProg dd) wrapperAddr p) a fun i => ribbonRank NT dd p (ribbonOf p a, i)

/-- **The decorated replay of a state with the members of its datum** (for Lemma 9.14): its program,
the addresses of its
ribbons and recipe words, its cuts and its segments; the labels its nodes start (`NodeStarted`) do not depend on the
members. -/
def derivedBase : ReplayDeco where
  progOf := derivedProg dd
  addrOf := wrapperAddr
  raOf := derivedRa dd
  cutsAt := derivedCutsAt dd
  segsAt := derivedSegs NT dd
  decoLocal := fun p => (dd p).mem

/-- A segment lies at the run of a reset read among the ports of a node (`resetRun`): the run of a read start whose
label no node starts. -/
def ResetAt (p : MacroState) (v : MacroVertex) (s : ℕ × Bool × Bool × ℕ) : Prop :=
  ∃ (k : ℕ) (q : ℕ × Bool) (i : ℕ), v.2[k]? = some q ∧
    (portSegsAt (derivedSegs NT dd p) (wrapperAddr p) q)[i]? = some s ∧ (derivedBase NT dd).resetRun NT p q i

open Classical in
/-- **The member of a segment relative to a node** (Lemmas 14.34 and 14.36): at a port of the node, an entering segment
is the frame of its run, or the unit at a reset read (the read of a label that no node starts), a leaving segment of a
coupon node the unit, and a leaving segment of an owner the member its recipe threads to it from the members of its
creators; any other segment, a segment of a recipe, has its member in the datum. -/
def derivedMem (p : MacroState) (v : MacroVertex) (s : ℕ × Bool × Bool × ℕ) : AccTerm :=
  if s ∈ v.2.flatMap (portSegsAt (derivedSegs NT dd p) (wrapperAddr p)) then
    if s.2.2.1 then
      match v.1 with
      | .inl _ => .one
      | .inr _ => (threaded NT dd p v).getD ((v.2.flatMap (portSegsAt (derivedSegs NT dd p) (wrapperAddr p))).idxOf s)
          .one
    else if ResetAt NT dd p v s then .one
    else .frame ((v.2.flatMap (portSegsAt (derivedSegs NT dd p) (wrapperAddr p))).idxOf s)
  else (dd p).mem v s

/-- **The decorated replay of a state** (for Lemma 9.14): its program, the addresses of its ribbons
and recipe words, its
segments and the members of its segments relative to its nodes, a function of the state and the data of its owners. -/
def derivedDeco : ReplayDeco where
  progOf := derivedProg dd
  addrOf := wrapperAddr
  raOf := derivedRa dd
  cutsAt := derivedCutsAt dd
  segsAt := derivedSegs NT dd
  decoLocal := derivedMem NT dd

/-- The derived program is plain. -/
theorem plain_derivedProg (p : MacroState) : (derivedProg dd p).Plain :=
  plain_cutStarts _ _ _ _ (plain_copyChains _ (plain_ribbonProgram p) _ _)

/-- **The program of the decorated replay has no decoration nodes** (`DecoPlain`). -/
theorem derivedDeco_plain (p : MacroState) : (derivedDeco NT dd).DecoPlain p :=
  plain_compressDeco (plain_derivedProg dd p)

/-- A nonempty recipe word is written after the ribbons. -/
theorem le_derivedRa (p : MacroState) {w : ℕ} (hw : w ∈ recipeAddrs p) (hne : p.1.1.word w ≠ []) :
    (ribbonProgram p).length ≤ derivedRa dd p w := by
  refine (chainsInv_derived p (dd p)).ge w hw fun h => hne ?_
  have := congrArg List.length h
  rw [← map_fst_recipeLabelled p ((dd p).segs w) w]
  simp only [List.length_nil] at this
  exact List.map_eq_nil_iff.mpr (List.length_eq_zero_iff.mp this)

/-- No nonempty recipe word is written at the address of a ribbon. -/
theorem recipeAt_wrapperAddr (p : MacroState) (e : ℕ) : recipeAt dd p (wrapperAddr p e) = none := by
  rw [recipeAt, List.find?_eq_none]
  intro w hw
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_eq_eq_not, Bool.not_true, List.isEmpty_eq_false_iff,
    not_and]
  intro he hne
  have h1 := le_derivedRa dd p hw hne
  have h2 := wrapperAddr_lt p e
  rw [he] at h1
  omega

/-- The recipe labelling of a nonempty word is nonempty. -/
theorem recipeLabelled_ne_nil {p : MacroState} {σ : List (ℕ × Bool × Bool × ℕ)} {w : ℕ} (h : p.1.1.word w ≠ []) :
    recipeLabelled p σ w ≠ [] := by
  intro e
  apply h
  rw [← map_fst_recipeLabelled p σ w, e]
  rfl

/-- **A nonempty recipe word is the recipe word written at its address.** -/
theorem recipeAt_derivedRa (p : MacroState) {w : ℕ} (hw : w ∈ recipeAddrs p) (hne : p.1.1.word w ≠ []) :
    recipeAt dd p (derivedRa dd p w) = some w := by
  have hinv := chainsInv_derived p (dd p)
  have hsome : ∃ w' ∈ recipeAddrs p,
      (decide (derivedRa dd p w' = derivedRa dd p w) && !(p.1.1.word w').isEmpty) = true :=
    ⟨w, hw, by simp [List.isEmpty_eq_false_iff.mpr hne]⟩
  obtain ⟨w', hw'⟩ : ∃ w', recipeAt dd p (derivedRa dd p w) = some w' :=
    Option.isSome_iff_exists.mp (List.find?_isSome.mpr hsome)
  have hw'' : (recipeAddrs p).find? (fun w' => decide (derivedRa dd p w' = derivedRa dd p w) &&
      !(p.1.1.word w').isEmpty) = some w' := hw'
  have hp := List.find?_some hw''
  have hmem := List.mem_of_find?_eq_some hw''
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_eq_eq_not, Bool.not_true,
    List.isEmpty_eq_false_iff] at hp
  rw [hw', hinv.inj w' w hmem hw (recipeLabelled_ne_nil hp.2) (recipeLabelled_ne_nil hne) hp.1]

/-- **The segments at the address of a nonempty recipe word are its segments in the datum**, of rank `0`. -/
theorem derivedSegs_derivedRa (p : MacroState) {w : ℕ} (hw : w ∈ recipeAddrs p) (hne : p.1.1.word w ≠ []) :
    derivedSegs NT dd p (derivedRa dd p w) = (dd p).segs w := by
  rw [derivedSegs, recipeAt_derivedRa dd p hw hne]

/-- **The ribbons carry their segments** (`RibbonSegs`, Lemma 14.34). -/
theorem derivedDeco_ribbons (p : MacroState) : (derivedDeco NT dd).RibbonSegs p := by
  intro v _ q _
  show segDecoWord (compressDeco (derivedProg dd) wrapperAddr p) (derivedSegs NT dd p (wrapperAddr p q.1)) =
    (compressDeco (derivedProg dd) wrapperAddr p).word (wrapperAddr p q.1)
  rw [derivedSegs, recipeAt_wrapperAddr]
  exact segDecoWord_occSegs (plain_compressDeco (plain_derivedProg dd p)) _ _

/-- The entry `i` of the list `k` of a list of lists sits at its run index in the concatenation. -/
theorem getElem?_flatMap_runIndex {α β : Type} (F : α → List β) {s : β} :
    ∀ (l : List α) (k i : ℕ) (q : α), l[k]? = some q → (F q)[i]? = some s →
      (l.flatMap F)[((l.take k).map fun a => (F a).length).sum + i]? = some s
  | [], k, i, q, h, _ => by simp at h
  | a :: l, 0, i, q, h, hs => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      have hi := (List.getElem?_eq_some_iff.mp hs).1
      simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add, List.flatMap_cons]
      rw [List.getElem?_append_left hi, hs]
  | a :: l, k + 1, i, q, h, hs => by
      simp only [List.getElem?_cons_succ] at h
      have ih := getElem?_flatMap_runIndex F l k i q h hs
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.flatMap_cons]
      rw [List.getElem?_append_right (by omega),
        show (F a).length + (List.map (fun a => (F a).length) (List.take k l)).sum + i - (F a).length =
          (List.map (fun a => (F a).length) (List.take k l)).sum + i by omega, ih]

/-- The derived segments at the wrapper address are the occurrence segments. -/
theorem derivedSegs_wrapperAddr (p : MacroState) (e : ℕ) :
    derivedSegs NT dd p (wrapperAddr p e) = occSegs (compressDeco (derivedProg dd) wrapperAddr p) (wrapperAddr p e)
      fun i => ribbonRank NT dd p (ribbonOf p (wrapperAddr p e), i) := by
  rw [derivedSegs, recipeAt_wrapperAddr]

/-- **A coupon node starts the strands of its leaving segments** (`DecoCouponFresh`): their members are the unit. -/
theorem derivedDeco_couponFresh (p : MacroState) : (derivedDeco NT dd).DecoCouponFresh p := by
  intro v _ l hl k q i s hq hs hdir G _ leaf fr
  have hport : s ∈ v.2.flatMap (portSegsAt (derivedSegs NT dd p) (wrapperAddr p)) :=
    List.mem_flatMap.mpr ⟨q, List.mem_of_getElem? hq, List.mem_of_getElem? hs⟩
  show (derivedMem NT dd p v s).eval leaf fr = 1
  simp [derivedMem, hport, hdir, hl, AccTerm.eval]

/-- Two positions of a list of lists with one run index are one position. -/
theorem runIndex_inj {α β : Type} (F : α → List β) :
    ∀ (l : List α) (k k' i i' : ℕ) (q q' : α), l[k]? = some q → l[k']? = some q' → i < (F q).length →
      i' < (F q').length →
      ((l.take k).map fun a => (F a).length).sum + i = ((l.take k').map fun a => (F a).length).sum + i' →
        k = k' ∧ i = i'
  | [], _, _, _, _, _, _, h, _, _, _, _ => by simp at h
  | a :: l, 0, 0, i, i', q, q', _, _, _, _, e => by simpa using e
  | a :: l, 0, k' + 1, i, i', q, q', h, _, hi, _, e => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add, List.take_succ_cons, List.map_cons,
        List.sum_cons] at e
      omega
  | a :: l, k + 1, 0, i, i', q, q', _, h', _, hi', e => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h'
      subst h'
      simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add, List.take_succ_cons, List.map_cons,
        List.sum_cons] at e
      omega
  | a :: l, k + 1, k' + 1, i, i', q, q', h, h', hi, hi', e => by
      simp only [List.getElem?_cons_succ] at h h'
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons] at e
      have := runIndex_inj F l k k' i i' q q' h h' hi hi' (by omega)
      exact ⟨by omega, this.2⟩

/-- A segment met once among the ports of a node lies at one run. -/
theorem port_unique (p : MacroState) {v : MacroVertex}
    (hnd : (v.2.flatMap (portSegsAt (derivedSegs NT dd p) (wrapperAddr p))).Nodup) {k k' i i' : ℕ}
    {q q' : ℕ × Bool} {s : ℕ × Bool × Bool × ℕ} (hq : v.2[k]? = some q) (hq' : v.2[k']? = some q')
    (hs : (portSegsAt (derivedSegs NT dd p) (wrapperAddr p) q)[i]? = some s)
    (hs' : (portSegsAt (derivedSegs NT dd p) (wrapperAddr p) q')[i']? = some s) : k = k' ∧ q = q' ∧ i = i' := by
  set F := portSegsAt (derivedSegs NT dd p) (wrapperAddr p) with hF
  have h1 := getElem?_flatMap_runIndex F v.2 k i q hq hs
  have h2 := getElem?_flatMap_runIndex F v.2 k' i' q' hq' hs'
  have hl1 := (List.getElem?_eq_some_iff.mp h1).1
  have hl2 := (List.getElem?_eq_some_iff.mp h2).1
  have heq : ((v.2.take k).map fun a => (F a).length).sum + i = ((v.2.take k').map fun a => (F a).length).sum + i' := by
    have e1 := (List.getElem?_eq_some_iff.mp h1).2
    have e2 := (List.getElem?_eq_some_iff.mp h2).2
    exact (List.Nodup.getElem_inj_iff hnd).mp (e1.trans e2.symm)
  obtain ⟨hk, hi⟩ := runIndex_inj F v.2 k k' i i' q q' hq hq' (List.getElem?_eq_some_iff.mp hs).1
    (List.getElem?_eq_some_iff.mp hs').1 heq
  subst hk
  rw [hq] at hq'
  exact ⟨rfl, Option.some.inj hq', hi⟩

/-- **The decorated replay and its base have the same reset reads**: the labels the nodes start do not read the
members. -/
theorem resetRun_derivedBase (p : MacroState) (q : ℕ × Bool) (i : ℕ) :
    (derivedBase NT dd).resetRun NT p q i ↔ (derivedDeco NT dd).resetRun NT p q i :=
  Iff.rfl

/-- Two data with one segments have one addresses of the recipe words. -/
theorem derivedRa_congr {dd' : MacroState → RecipeDatum} (hs : ∀ p, (dd p).segs = (dd' p).segs) :
    derivedRa dd = derivedRa dd' := by
  funext p w
  unfold derivedRa derivedChains
  rw [hs p]

/-- **Two data with one segments and one cuts have one program.** -/
theorem derivedProg_congr {dd' : MacroState → RecipeDatum} (hs : ∀ p, (dd p).segs = (dd' p).segs)
    (hc : ∀ p, (dd p).cuts = (dd' p).cuts) : derivedProg dd = derivedProg dd' := by
  funext p
  unfold derivedProg
  rw [derivedRa_congr dd hs, hc p]
  unfold derivedChains
  rw [hs p]

/-- Two data with one segments and one cuts have one cuts of the cap words. -/
theorem derivedCutsAt_congr {dd' : MacroState → RecipeDatum} (hs : ∀ p, (dd p).segs = (dd' p).segs)
    (hc : ∀ p, (dd p).cuts = (dd' p).cuts) : derivedCutsAt dd = derivedCutsAt dd' := by
  funext p w
  unfold derivedCutsAt
  rw [derivedRa_congr dd hs, hc p]
  unfold derivedChains
  rw [hs p]

/-- The keys of the segments of a word do not read their ranks. -/
theorem map_segKey_occSegs (Q : DecoProgram) (a : ℕ) (rk : ℕ → ℕ) :
    (occSegs Q a rk).map segKey = (Q.occs a).map fun x => (x.1, x.2, x.2) := by
  unfold occSegs
  exact List.ext_getElem (by simp) fun i h₁ h₂ => by simp [segKey]

/-- **The segments of two data with one segments and one cuts agree up to their ranks**: the ranks of the ribbon
letters follow the members, the segments of the recipe words are those of the data. -/
theorem map_segKey_derivedSegs {dd' : MacroState → RecipeDatum} (hs : ∀ p, (dd p).segs = (dd' p).segs)
    (hc : ∀ p, (dd p).cuts = (dd' p).cuts) (p : MacroState) (a : ℕ) :
    (derivedSegs NT dd p a).map segKey = (derivedSegs NT dd' p a).map segKey := by
  have hrec : recipeAt dd p a = recipeAt dd' p a := by
    unfold recipeAt
    rw [derivedRa_congr dd hs]
  unfold derivedSegs
  rw [hrec]
  cases recipeAt dd' p a with
  | some w =>
      dsimp only
      rw [hs p]
  | none =>
      dsimp only
      rw [derivedProg_congr dd hs hc, map_segKey_occSegs, map_segKey_occSegs]

/-- **The reset flags of two data with one segments and one cuts are one.** -/
theorem resetFlags_derived {dd' : MacroState → RecipeDatum} (hs : ∀ p, (dd p).segs = (dd' p).segs)
    (hc : ∀ p, (dd p).cuts = (dd' p).cuts) (p : MacroState) (q : ℕ × Bool) :
    (derivedDeco NT dd).resetFlags NT p q = (derivedDeco NT dd').resetFlags NT p q :=
  (derivedDeco NT dd).resetFlags_congr NT (Dd' := derivedDeco NT dd') p (derivedProg_congr dd hs hc) rfl
    (derivedRa_congr dd hs) (derivedCutsAt_congr dd hs hc) (map_segKey_derivedSegs NT dd hs hc p) q

/-- **An entering segment is the frame of its run** (`DecoEnterFrame`, Lemma 14.34), the run of a reset read excepted,
when the ranks of the ribbon letters are positive and the segments of the ports of every node are distinct. -/
theorem derivedDeco_enter (p : MacroState)
    (hnd : ∀ v ∈ p.1.2.2, (v.2.flatMap (portSegsAt (derivedSegs NT dd p) (wrapperAddr p))).Nodup) :
    (derivedDeco NT dd).DecoEnterFrame NT p := by
  intro v hv k q i s hq hs hdir hrd
  have hport : s ∈ v.2.flatMap (portSegsAt (derivedSegs NT dd p) (wrapperAddr p)) :=
    List.mem_flatMap.mpr ⟨q, List.mem_of_getElem? hq, List.mem_of_getElem? hs⟩
  have hnr : ¬ ResetAt NT dd p v s := by
    rintro ⟨k', q', i', hq', hs', hr'⟩
    obtain ⟨-, rfl, rfl⟩ := port_unique NT dd p (hnd v hv) hq' hq hs' hs
    exact hrd ((resetRun_derivedBase NT dd p q' i').mp hr')
  show derivedMem NT dd p v s = _
  simp only [derivedMem, hport, hdir, hnr, Bool.false_eq_true, ↓reduceIte]
  congr 1
  have hidx := getElem?_flatMap_runIndex (portSegsAt (derivedSegs NT dd p) (wrapperAddr p)) v.2 k i q hq hs
  have hlt := (List.getElem?_eq_some_iff.mp hidx).1
  rw [← (List.getElem?_eq_some_iff.mp hidx).2]
  exact (hnd v hv).idxOf_getElem _ hlt

/-- **A reset read starts its strand at its entering end** (`DecoReadStart`, Lemma 14.34). -/
theorem derivedDeco_readStart (p : MacroState) : (derivedDeco NT dd).DecoReadStart NT p := by
  intro v hv k q i s hq hs hdir hrd
  have hport : s ∈ v.2.flatMap (portSegsAt (derivedSegs NT dd p) (wrapperAddr p)) :=
    List.mem_flatMap.mpr ⟨q, List.mem_of_getElem? hq, List.mem_of_getElem? hs⟩
  have hr : ResetAt NT dd p v s := ⟨k, q, i, hq, hs, (resetRun_derivedBase NT dd p q i).mpr hrd⟩
  show derivedMem NT dd p v s = _
  simp only [derivedMem, hport, hdir, hr, Bool.false_eq_true, ↓reduceIte]

/-- **The cuts extend the recipe words and give the three pieces of every cut.** -/
theorem derivedProg_spec (p : MacroState) :
    (∃ extra, derivedProg dd p = (derivedChains p (dd p)).1 ++ extra) ∧
      List.Forall₂ (CutPieces (derivedChains p (dd p)).1 (derivedProg dd p) (derivedRa dd p)) (dd p).cuts
        (cutStarts 0 (derivedRa dd p) (derivedChains p (dd p)).1 (dd p).cuts).2 := by
  have hI := chainsInv_derived p (dd p)
  have h0 : 0 < (ribbonProgram p).length := by
    rw [length_ribbonProgram, length_realProgram]
    have hne : 0 < (labelTable p).1.length := (good_labelTable p).ne
    omega
  have hz : (ribbonProgram p).word 0 = [] := by
    rw [ribbonProgram, DecoProgram.word_append _ _ (by rw [length_realProgram]; exact (good_labelTable p).ne),
      word_realProgram_zero]
  exact cutStarts_spec 0 (derivedRa dd p) (dd p).cuts _ (lt_of_lt_of_le h0 (length_extends hI.ext))
    ((word_extends hI.ext h0).trans hz) fun s _ => hI.lt s.1

/-- The decorated replay program extends the program with the wrappers of the ribbons. -/
theorem derivedProg_eq (p : MacroState) : ∃ extra, derivedProg dd p = ribbonProgram p ++ extra :=
  extends_trans (chainsInv_derived p (dd p)).ext (derivedProg_spec dd p).1

/-- **The address of a recipe word lies in the decorated replay program.** -/
theorem derivedRa_lt_derivedProg (p : MacroState) (w : ℕ) : derivedRa dd p w < (derivedProg dd p).length :=
  lt_of_lt_of_le ((chainsInv_derived p (dd p)).lt w) (length_extends (derivedProg_spec dd p).1)

/-- **The decorated replay program keeps the words of its recipe words.** -/
theorem word_derivedProg (p : MacroState) {i : ℕ} (hi : i < (derivedChains p (dd p)).1.length) :
    (derivedProg dd p).word i = (derivedChains p (dd p)).1.word i :=
  word_extends (derivedProg_spec dd p).1 hi

/-- **The decorated replay program keeps the leaf occurrences of its recipe words.** -/
theorem occs_derivedProg (p : MacroState) {i : ℕ} (hi : i < (derivedChains p (dd p)).1.length) :
    (derivedProg dd p).occs i = (derivedChains p (dd p)).1.occs i := by
  obtain ⟨extra, he⟩ := (derivedProg_spec dd p).1
  rw [he, DecoProgram.occs_append _ _ i hi]

/-- The wrapper address lies inside the derived program. -/
theorem wrapperAddr_lt_derivedProg (p : MacroState) (e : ℕ) : wrapperAddr p e < (derivedProg dd p).length := by
  obtain ⟨extra, h⟩ := derivedProg_eq dd p
  rw [h, List.length_append]
  have := wrapperAddr_lt p e
  omega

/-- **A recipe word of the compiled program has the shape of the drawing's word.** -/
theorem copyRel_derivedRa (p : MacroState) {w : ℕ} (hw : w ∈ recipeAddrs p) :
    CopyRel p.1.1 (compressWords (derivedProg dd) wrapperAddr p) w (derivedRa dd p w) := by
  have he := (compressDeco_spec (derivedProg dd) wrapperAddr p (fun s _ => wrapperAddr_lt_derivedProg dd p s.1)).1
  exact copyChains_copyRel p.1.1 _ _ _ w hw _
    (extends_trans (derivedProg_spec dd p).1 (extends_trans ⟨[DecoNode.empty], rfl⟩ he))

/-- **The letter piece of a representative start carries its label** (Lemma 14.34). -/
theorem labels_startPiece (p : MacroState) :
    ∀ st ∈ startPieces (derivedProg dd) wrapperAddr p, ∃ l, positionLabel p st.1 = some l ∧
      ((compressDeco (derivedProg dd) wrapperAddr p).word st.2.2.1).map (fun t => t.2.1) = [l] := by
  intro st hst
  obtain ⟨extra, hextra⟩ := derivedProg_eq dd p
  have hstarts : ∀ s ∈ labelStarts p, wrapperAddr p s.1 < (derivedProg dd p).length :=
    fun s _ => wrapperAddr_lt_derivedProg dd p s.1
  obtain ⟨-, hcut⟩ := compressDeco_spec (derivedProg dd) wrapperAddr p hstarts
  have hs : st.1 ∈ labelStarts p := (List.of_mem_zip hst).1
  obtain ⟨-, -, -, -, w2, -⟩ := forall₂_zip_mem hcut st hst
  obtain ⟨l, -, hl⟩ := labelStarts_label hs
  refine ⟨l, hl, ?_⟩
  have he : st.1.1 ∈ p.1.2.1.map Prod.fst := (mem_drawingPositions_iff.mp (labelStarts_mem hs)).1
  rw [w2, DecoProgram.word_append _ _ (hstarts _ hs), hextra, word_wrapperAddr p extra he]
  have hlab : ((realProgram p).word (tableAddr' (labelTable p).2 st.1.1)).map (fun t => t.2.1) =
      (replayRecord (startsLabelled p.strands) p.wiring st.1.1).map Prod.snd := by
    have h := congrArg (List.map Prod.snd) (word_realProgram p st.1.1)
    simpa [List.map_map, Function.comp_def, DecoLetter.erase, startLetterAt] using h
  rw [List.map_drop, List.map_take, hlab]
  unfold positionLabel at hl
  rw [← List.getElem?_map] at hl
  have hk := (List.getElem?_eq_some_iff.mp hl).1
  rw [drop_take_succ _ hk, (List.getElem?_eq_some_iff.mp hl).2]

/-- **Every strand is read at most once** (`ReadLabelsDistinct`, Lemma 14.34): the letter pieces of the representative
starts carry their labels, distinct when the starts are. -/
theorem derivedDeco_reads (p : MacroState) (hnd : p.strands.Nodup) : (derivedDeco NT dd).ReadLabelsDistinct p := by
  have hstarts : ∀ s ∈ labelStarts p, wrapperAddr p s.1 < (derivedProg dd p).length :=
    fun s _ => wrapperAddr_lt_derivedProg dd p s.1
  obtain ⟨-, hcut⟩ := compressDeco_spec (derivedProg dd) wrapperAddr p hstarts
  set g : StrandStart → ℕ × ℕ := fun s => (positionLabel p s).getD (0, 0) with hg
  have hmap : ((derivedDeco NT dd).readLetters p).map (fun t => t.2.1) = (labelStarts p).map g := by
    show ((startPieces (derivedProg dd) wrapperAddr p).flatMap
      fun st => (compressDeco (derivedProg dd) wrapperAddr p).word st.2.2.1).map (fun t => t.2.1) = _
    rw [List.map_flatMap]
    have hfl : ((startPieces (derivedProg dd) wrapperAddr p).flatMap fun st =>
        ((compressDeco (derivedProg dd) wrapperAddr p).word st.2.2.1).map (fun t => t.2.1)) =
        (startPieces (derivedProg dd) wrapperAddr p).flatMap fun st => [g st.1] := by
      refine List.flatMap_congr fun st hst => ?_
      obtain ⟨l, hl, hw⟩ := labels_startPiece dd p st hst
      rw [hw, hg]
      simp [hl]
    have hsing : ∀ l : List (StrandStart × (ℕ × ℕ × ℕ)), (l.flatMap fun st => [g st.1]) = (l.map Prod.fst).map g := by
      intro l
      induction l with
      | nil => rfl
      | cons a l ih => simp [ih]
    rw [hfl, hsing]
    congr 1
    unfold startPieces
    exact List.map_fst_zip (le_of_eq hcut.length_eq)
  show (((derivedDeco NT dd).readLetters p).map fun t => t.2.1).Nodup
  rw [hmap]
  refine List.Nodup.map_on (fun x hx y hy hxy => ?_) (labelStarts_nodup hnd)
  obtain ⟨lx, -, hlx⟩ := labelStarts_label hx
  obtain ⟨ly, -, hly⟩ := labelStarts_label hy
  have hxy' : lx = ly := by simpa [hg, hlx, hly] using hxy
  subst hxy'
  exact labelStarts_unique hx hy hlx hly

end Derived

instance : Inhabited RecipeDatum := ⟨⟨fun _ => [], fun _ _ => .one, []⟩⟩

section Laws

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L}
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (carries : Fin R.signature.coupons → Bool)
  (tableSrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (stripL : ℕ → Bool) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind)
  (rail : Letter → Bool)

/-- **The laws of the recipe data of a state** (Section 12): the statements of the decorated
replay on the recipes of its owners (among them the unit at the letter of every cut, which starts its circle), every
segment of a recipe word one letter, the members the owners thread to their leaving runs following the strands (at most
one frame, of an entering run of the strand that is no reset read, distinct leaving runs reading distinct frames), and
one node start for every label. -/
structure RecipeLaws (Dd : ReplayDeco) (p : MacroState) : Prop where
  owners : Dd.OwnerSegs X NT carries p
  threadIn : Dd.DecoThreadInAt NT rail p
  thread : Dd.DecoThread NT p
  dual : Dd.DecoDual rail p
  table : Dd.DecoTable R NT tableSrc p
  occFresh : Dd.DecoOccFresh R NT p
  tableFresh : Dd.DecoTableFresh R NT tableSrc p
  cutFresh : Dd.DecoCutFresh p
  strips : Dd.StripNode stripL p
  coreLetters : Dd.CoreLetterSegs coreOf p
  transports : Dd.TransportSegs transportLabel p
  oneLetter : ∀ v ∈ p.1.2.2, ∀ recipe, v.1 = .inr recipe → ∀ w ∈ recipe.addresses, ∀ s ∈ Dd.segsAt p (Dd.raOf p w),
    ∃ t, (Dd.prog p).node s.1 = .letter t
  framesOnStrand : ∀ v ∈ p.1.2.2, ∀ recipe, v.1 = .inr recipe → ∀ (k : ℕ) (q : ℕ × Bool) (i : ℕ) s,
    v.2[k]? = some q → (Dd.portSegs p q)[i]? = some s → s.2.2.1 = true →
      (∀ j ∈ AccTerm.frames (Dd.memOf p v s), ∃ (k' : ℕ) (q' : ℕ × Bool) (i' : ℕ) (s' : ℕ × Bool × Bool × ℕ),
        v.2[k']? = some q' ∧
        (Dd.portSegs p q')[i']? = some s' ∧ s'.2.2.1 = false ∧ ¬ Dd.resetRun NT p q' i' ∧ s'.1 = s.1 ∧
        j = ((v.2.take k').map fun q => (Dd.portSegs p q).length).sum + i') ∧
      ∀ j ∈ AccTerm.frames (Dd.memOf p v s), ∀ j' ∈ AccTerm.frames (Dd.memOf p v s), j = j'
  framesDistinct : ∀ v ∈ p.1.2.2, ∀ recipe, v.1 = .inr recipe → ∀ (k k₂ : ℕ) (q q₂ : ℕ × Bool) (i i₂ : ℕ) s s₂,
    v.2[k]? = some q → (Dd.portSegs p q)[i]? = some s → s.2.2.1 = true →
    v.2[k₂]? = some q₂ → (Dd.portSegs p q₂)[i₂]? = some s₂ → s₂.2.2.1 = true →
    (∃ j ∈ AccTerm.frames (Dd.memOf p v s), j ∈ AccTerm.frames (Dd.memOf p v s₂)) → k = k₂ ∧ i = i₂
  nodeStarts : Dd.NodeStartLabelsDistinct NT tableSrc p

/-- **The laws of a recipe datum at a state** (Lemmas 14.23, 14.34 and 14.36): the laws of its recipes, no cycle in the
passages of the strands (the letters of one label form one passage component of the drawing, cut at the read of the
label when no node starts it), and its cuts the cuts of the circles inside the owners. -/
structure DatumLaws (d : RecipeDatum) (p : MacroState) : Prop where
  recipes : RecipeLaws X NT carries tableSrc stripL transportLabel coreOf rail (derivedDeco NT fun _ => d) p
  acyclic : PassagesAcyclic NT (fun _ => d) p
  cuts : d.cuts = circleCuts NT.listOne (letterSrcAt transportLabel coreOf) rail p

end Laws

end SymPlGH.Record.Direct
