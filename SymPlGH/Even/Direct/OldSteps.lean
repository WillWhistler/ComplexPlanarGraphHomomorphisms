module

public import SymPlGH.Even.Direct.Bigon.BigonJunctionPorts
public import SymPlGH.Even.Direct.RetireProbes

/-!
# The grouping junctions and the new words of a step read old letters

Lemmas 14.20, 14.23, 14.36 and 14.37. A grouping junction written by a step
reads the concatenated word of its crossings at a new address of the word program; when the crossed ribbons carry old
letters, so does the word at that address (`OldJunction`). A step whose new non-physical nodes are such junctions
(`AddsOldJunctions`) and whose new nodes of the word program read words of old and physical letters or new words
(`NodeLetters`) is an `OldSteps`; these compose (`OldSteps.trans`). The writer steps are `OldSteps` when the chains they
clear and the paths they pass carry old words: the extension of the word program, the two-leg COPY nodes, the reordered
COPY nodes, the strip on the empty word, the merges, the junction after a visit, the clearing of a chain and the corner
pass.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- Renaming twice is renaming by the composite. -/
theorem renameNode_renameNode (σ σ' : ℕ → ℕ) (v : MacroVertex) :
    renameNode σ' (renameNode σ v) = renameNode (σ' ∘ σ) v := by
  simp [renameNode,List.map_map,Function.comp_def]

/-- Renaming by the identity leaves the nodes unchanged. -/
theorem map_renameNode_id (L : List MacroVertex) : L.map (renameNode fun x => x) = L := by
  conv_rhs => rw [← List.map_id L]
  exact List.map_congr_left fun v _ => by simp [renameNode]

/-- Every name has its address inside a nonempty word program whose ribbons have addresses inside it. -/
theorem Macro.address_lt_of_pos {m : Macro} (h : NamesOK m) (pos : 0 < m.1.length) (e : ℕ) :
    m.address e < m.1.length := by
  by_cases he : e ∈ m.2.1.map Prod.fst
  · exact h.address_lt he
  · have z : m.address e = 0 := by
      simp only [Macro.address,lookup_eq_none_of_not_mem _ e he,Option.getD_none]
    rw [z]; exact pos

/-- **The concatenated word of the crossings** written by `withCross` on a nonempty word program. -/
theorem word_crossAt_pos (m : Macro) (h : NamesOK m) (pos : 0 < m.1.length) (ξ : List (ℕ × Bool)) :
    (m.withCross ξ).1.word (m.crossAt ξ) = crossWord (macroWord m) ξ :=
  word_crossNodes (macroWord m) m.address ξ m.1 fun e _ => ⟨Macro.address_lt_of_pos h pos e,rfl⟩

/-- The outer `Y` ribbons of a chain of strips carry old letters when the chain carries old words. -/
theorem chainCross_old {word : ℕ → Word} {letters : List ℕ} {lp : ℕ → ℕ × ℕ} {x prev : ℕ} {links : List StripLink}
    (cw : ChainWords word letters lp x prev links) :
    ∀ e ∈ (chainCross links).map Prod.fst, ∀ a ∈ word e, a.1 ∈ letters := by
  intro e he a ha
  simp only [chainCross,List.map_map,List.mem_map,Function.comp_def] at he
  obtain ⟨l,hl,rfl⟩ := he
  obtain ⟨wl,ol,-⟩ := cw.2 l hl
  rcases linkOuter_mem l with h | h <;> rw [h] at ha
  · exact ol a ha
  · rw [wl] at ha; exact ol a ha

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-! ## Grouping junctions reading old words -/

/-- **A grouping junction reading an old word**: its recipe is the junction on the empty word `e₀` and an address `w`
of the word program of `m`, whose word consists of old letters. -/
def OldJunction (e₀ : ℕ) (m : Macro) (v : MacroVertex) : Prop :=
  ∃ w, v.1 = .inr (junctionRecipe e₀ w) ∧ w < m.1.length ∧ ∀ a ∈ m.1.word w, a.1 ∈ T.oldLetters

/-- An old junction stays an old junction in an extended state. -/
theorem OldJunction.extend {e₀ : ℕ} {m m' : Macro} {v : MacroVertex} (h : T.OldJunction e₀ m v)
    (ext : ProgExtends m m') : T.OldJunction e₀ m' v := by
  obtain ⟨w,e,lt,old⟩ := h
  obtain ⟨more,hm⟩ := ext
  refine ⟨w,e,?_,?_⟩
  · rw [hm,List.length_append]; omega
  · rw [hm,WordProgram.word_append _ _ lt]; exact old

/-- A renamed old junction is an old junction. -/
theorem OldJunction.rename {e₀ : ℕ} {m : Macro} {v : MacroVertex} (h : T.OldJunction e₀ m v) (σ : ℕ → ℕ) :
    T.OldJunction e₀ m (renameNode σ v) := h

/-- **The non-physical nodes of `m'` are those of `m`, renamed by `σ`, followed by grouping junctions reading old
words.** -/
def AddsOldJunctions (e₀ : ℕ) (σ : ℕ → ℕ) (m m' : Macro) : Prop :=
  ∃ J : List MacroVertex, T.nonPhys m'.2.2 = (T.nonPhys m.2.2).map (renameNode σ) ++ J ∧
    ∀ v ∈ J, T.OldJunction e₀ m' v

/-- Adding old junctions composes along two steps, with the composed renaming. -/
theorem AddsOldJunctions.trans {e₀ : ℕ} {σ σ' : ℕ → ℕ} {m m' m'' : Macro} (h : T.AddsOldJunctions e₀ σ m m')
    (h' : T.AddsOldJunctions e₀ σ' m' m'') (ext : ProgExtends m' m'') : T.AddsOldJunctions e₀ (σ' ∘ σ) m m'' := by
  obtain ⟨J,e,hJ⟩ := h
  obtain ⟨J',e',hJ'⟩ := h'
  refine ⟨J.map (renameNode σ') ++ J',?_,fun v hv => ?_⟩
  · rw [e',e,List.map_append,List.map_map,List.append_assoc]
    congr 1
    exact List.map_congr_left fun v _ => renameNode_renameNode σ σ' v
  · rcases List.mem_append.mp hv with hv | hv
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
      exact ((hJ u hu).extend T ext).rename T σ'
    · exact hJ' v hv

/-- A step whose new non-physical nodes are old junctions adds old junctions. -/
theorem AddsOldJunctions.of_eq {e₀ : ℕ} {m m' : Macro} (J : List MacroVertex)
    (e : T.nonPhys m'.2.2 = T.nonPhys m.2.2 ++ J) (hJ : ∀ v ∈ J, T.OldJunction e₀ m' v) :
    T.AddsOldJunctions e₀ (fun x => x) m m' :=
  ⟨J,by rw [e,map_renameNode_id],hJ⟩

/-- A renaming step adds old junctions. -/
theorem AddsOldJunctions.of_rename {e₀ : ℕ} {σ : ℕ → ℕ} {m m' : Macro}
    (e : T.nonPhys m'.2.2 = (T.nonPhys m.2.2).map (renameNode σ)) : T.AddsOldJunctions e₀ σ m m' :=
  ⟨[],by rw [e,List.append_nil],fun _ hv => absurd hv List.not_mem_nil⟩

/-- A junction of a move on the empty word `e₀` of the move: the empty word is old. -/
theorem oldJunction_empty (e₀ : ℕ) (m : Macro) (v : MacroVertex) (hv : v.1 = .inr (junctionRecipe e₀ e₀))
    (lt : e₀ < m.1.length) (empty : m.1.word e₀ = []) : T.OldJunction e₀ m v :=
  ⟨e₀,hv,lt,by rw [empty]; exact fun a ha => absurd ha List.not_mem_nil⟩

/-- Extending the words adds old junctions without renaming. -/
theorem addsOldJunctions_extendWords (e₀ : ℕ) (m : Macro) (more : WordProgram) :
    T.AddsOldJunctions e₀ (fun x => x) m (m.extendWords more) :=
  AddsOldJunctions.of_eq T [] (List.append_nil _).symm fun _ hv => absurd hv List.not_mem_nil

/-- Inserting a host copy adds old junctions without renaming. -/
theorem addsOldJunctions_insertHostCopy (e₀ : ℕ) (m : Macro) (s : Bool) (r bin bout u : ℕ) :
    T.AddsOldJunctions e₀ (fun x => x) m (T.insertHostCopy m (T.L.corner s) r bin bout u) :=
  AddsOldJunctions.of_eq T [] (by rw [T.nonPhys_insertHostCopy,List.append_nil])
    fun _ hv => absurd hv List.not_mem_nil

/-- Permuting a copy adds old junctions without renaming. -/
theorem addsOldJunctions_permCopy (e₀ : ℕ) (m : Macro) (l l' : List ℕ) :
    T.AddsOldJunctions e₀ (fun x => x) m (T.permCopy m l l') :=
  AddsOldJunctions.of_eq T [] (by rw [T.nonPhys_permCopy,List.append_nil]) fun _ hv => absurd hv List.not_mem_nil

/-- Merging a region of physical nodes adds old junctions with the merge renaming. -/
theorem addsOldJunctions_mergeRegion (e₀ : ℕ) (m : Macro) (R : List MacroVertex) (I : List ℕ)
    (pairs : List (ℕ × ℕ)) (hR : ∀ v ∈ R, T.physNode v = true) :
    T.AddsOldJunctions e₀ (mergeRename pairs) m (m.mergeRegion R I pairs) :=
  AddsOldJunctions.of_rename T (T.nonPhys_mergeRegion m R I pairs hR)

/-- The word program after the clearing of a stem carrying strips: the concatenated word of its crossings appended. -/
theorem clearOpt_prog (m : Macro) (s : Bool) (root : ℕ) (links : List StripLink) (ts : List (ℕ × ℕ × ℕ))
    (B B' e₀ : ℕ) (hl : links ≠ []) :
    (T.clearOpt m s root links ts B B' e₀).1 = (m.withCross (chainCross links)).1 := by
  have ha : (T.permCopy m (root :: ts.map (·.1)) (root :: (ts.map (·.1)).reverse)).address = m.address := by
    funext e; simp only [Macro.address,T.permCopy_names_eq]
  unfold clearOpt
  simp only [hl,↓reduceIte]
  show (Macro.withCross (T.permCopy m (root :: ts.map (·.1)) (root :: (ts.map (·.1)).reverse))
    (chainCross links)).1 = _
  simp only [Macro.withCross,Macro.extendWords,ha]
  rfl

/-- **The junctions of a clearing read the concatenated word of the crossings of the cleared chain.** -/
theorem addsOldJunctions_clearOpt (m : Macro) (h : NamesOK m) (pos : 0 < m.1.length) (s : Bool) (root : ℕ)
    (links : List StripLink) (ts : List (ℕ × ℕ × ℕ)) (B B' e₀ : ℕ)
    (oldCross : ∀ e ∈ (chainCross links).map Prod.fst, ∀ a ∈ macroWord m e, a.1 ∈ T.oldLetters) :
    T.AddsOldJunctions e₀ (fun x => x) m (T.clearOpt m s root links ts B B' e₀) := by
  refine AddsOldJunctions.of_eq T _ (T.nonPhys_clearOpt m s root links ts B B' e₀) fun v hv => ?_
  obtain ⟨hv,np⟩ := List.mem_filter.mp hv
  unfold clearExtra at hv
  split_ifs at hv with hl
  · exact absurd hv List.not_mem_nil
  have prog := T.clearOpt_prog m s root links ts B B' e₀ hl
  have junc : v.1 = .inr (junctionRecipe e₀ (m.crossAt (chainCross links))) := by
    rcases List.mem_append.mp hv with hv | hv
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl | rfl <;> rfl
    · have := T.physNode_stripChain s _ _ v hv
      simp [this] at np
  refine ⟨_,junc,?_,?_⟩
  · rw [prog]; exact m.crossAt_lt _
  · rw [prog,word_crossAt_pos m h pos]
    exact crossWord_old T.oldLetters (macroWord m) _ oldCross

/-- **The junctions of a corner pass read the concatenated word of the crossings of the passed path.** -/
theorem addsOldJunctions_passOpt (m : Macro) (h : NamesOK m) (pos : 0 < m.1.length) (s : Bool) (σ : ℕ → ℕ)
    (fs : List FringeLeaf) (ℓ a b h₀ g B B' e₀ : ℕ) (dec : ∀ f ∈ fs, f.decoder ∈ T.decoders f.shore)
    (oldCross : ∀ e ∈ (pathCrossings fs).map Prod.fst, ∀ x ∈ macroWord m e, x.1 ∈ T.oldLetters) :
    T.AddsOldJunctions e₀ (fun x => x) m (T.passOpt m s σ fs ℓ a b h₀ g B B' e₀) := by
  refine AddsOldJunctions.of_eq T _ (T.nonPhys_passOpt m s σ fs ℓ a b h₀ g B B' e₀ dec) fun v hv => ?_
  obtain ⟨hv,np⟩ := List.mem_filter.mp hv
  unfold passExtra at hv
  split_ifs at hv with hf
  · exact absurd hv List.not_mem_nil
  have prog : (T.passOpt m s σ fs ℓ a b h₀ g B B' e₀).1 = (m.withCross (pathCrossings fs)).1 := by
    unfold passOpt
    simp only [hf,↓reduceIte]
    rfl
  have junc : v.1 = .inr (junctionRecipe e₀ (m.crossAt (pathCrossings fs))) := by
    rcases List.mem_append.mp hv with hv | hv
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl | rfl <;> rfl
    · have leaves : ∀ v ∈ (shiftPath a h₀ (fs.map (renameLeaf σ))).flatMap (FringeLeaf.nodes T),
          T.physNode v = true := by
        refine T.physNode_path _ ?_
        intro g' hg'
        obtain ⟨g₀,hg₀,eg⟩ := shift_mem σ h₀ fs a g' hg'
        have := dec g₀ hg₀
        rw [eg]; simpa [renameLeaf] using this
      have := leaves v hv
      simp [this] at np
  refine ⟨_,junc,?_,?_⟩
  · rw [prog]; exact m.crossAt_lt _
  · rw [prog,word_crossAt_pos m h pos]
    exact crossWord_old T.oldLetters (macroWord m) _ oldCross

/-- The junctions of an inserted strip read the empty word of the move. -/
theorem addsOldJunctions_insertStrip (m : Macro) (s : Bool) (ra ra' y y' e₀ : ℕ) (others : List ℕ)
    (lt : e₀ < m.1.length) (empty : m.1.word e₀ = []) :
    T.AddsOldJunctions e₀ (fun x => x) m (T.insertStrip m s ra ra' y y' e₀ others) :=
  AddsOldJunctions.of_eq T _ (T.nonPhys_insertStrip m s ra ra' y y' e₀ others) fun v hv => by
    simp only [stripJ,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact T.oldJunction_empty e₀ _ _ rfl lt empty
    · exact T.oldJunction_empty e₀ _ _ rfl lt empty

/-- **The junction after a visit adds its grouping junction** to the non-physical nodes. -/
theorem nonPhys_junctionAfter (m : Macro) (s : Bool) (legIn yIn y legOut yo e₀ : ℕ) :
    T.nonPhys (m.junctionAfter (T.strip s) legIn yIn y legOut yo e₀).2.2 =
      T.nonPhys m.2.2 ++ [bundleNode e₀ (m.address y) yo [(y,false)]] := by
  unfold Macro.junctionAfter
  rw [T.nonPhys_replaceRegion _ _ _ _ _ (by intro v hv; rw [List.mem_singleton.mp hv]; exact T.physNode_strip _ _ _ _ _)]
  congr 1
  rw [T.nonPhys_cons_phys _ _ (T.physNode_strip _ _ _ _ _),T.nonPhys_cons_junction _ _ (T.physNode_bundle _ _ _ _),
    T.nonPhys_nil]

/-- **The junction after a visit reads the word of the wire it passes the word on to.** -/
theorem addsOldJunctions_junctionAfter (m : Macro) (h : NamesOK m) (pos : 0 < m.1.length) (s : Bool)
    (legIn yIn y legOut yo e₀ : ℕ) (old : ∀ a ∈ macroWord m y, a.1 ∈ T.oldLetters) :
    T.AddsOldJunctions e₀ (fun x => x) m (m.junctionAfter (T.strip s) legIn yIn y legOut yo e₀) :=
  AddsOldJunctions.of_eq T _ (T.nonPhys_junctionAfter m s legIn yIn y legOut yo e₀) fun v hv => by
    rw [List.mem_singleton.mp hv]
    exact ⟨m.address y,rfl,Macro.address_lt_of_pos h pos y,old⟩

/-- Permuting a copy keeps the names admissible. -/
theorem namesOK_permCopy {m : Macro} (h : NamesOK m) (l l' : List ℕ) : NamesOK (T.permCopy m l l') := by
  unfold NamesOK
  rw [T.permCopy_names_eq,T.permCopy_prog]
  exact h

/-! ## Steps reading old words -/

/-- The letters of the words of the island probes (for Lemma 14.13): old letters and the physical letters. -/
def LetterOK (x : ℕ) : Prop := x ∈ T.oldLetters ∨ x = T.L.strandL ∨ x = T.L.strandR ∨ x = T.L.host

/-- **A step writing junctions on old words and words of old and physical letters**: the non-physical nodes after the
step are those before, renamed by `σ`, and grouping junctions reading old words; the word program is extended by nodes
reading new words or words of `ws` of old and physical letters. -/
def OldSteps (ws : WordProgram) (e₀ : ℕ) (σ : ℕ → ℕ) (m m' : Macro) : Prop :=
  T.AddsOldJunctions e₀ σ m m' ∧ ∃ more : WordProgram, m'.1 = m.1 ++ more ∧ ∀ n ∈ more, NodeLetters ws T.LetterOK n

/-- Steps on old words extend the program. -/
theorem OldSteps.ext {ws : WordProgram} {e₀ : ℕ} {σ : ℕ → ℕ} {m m' : Macro} (h : T.OldSteps ws e₀ σ m m') :
    ProgExtends m m' := by
  obtain ⟨-,more,e,-⟩ := h
  exact ⟨more,e⟩

/-- Steps on old words keep the old words as a prefix. -/
theorem OldSteps.pre {ws : WordProgram} {e₀ : ℕ} {σ : ℕ → ℕ} {m m' : Macro} (h : T.OldSteps ws e₀ σ m m')
    (pre : ∃ more, m.1 = ws ++ more) : ∃ more, m'.1 = ws ++ more := by
  obtain ⟨-,more,e,-⟩ := h
  obtain ⟨more₀,e₀'⟩ := pre
  exact ⟨more₀ ++ more,by rw [e,e₀',List.append_assoc]⟩

/-- Steps on old words compose, with the composed renaming. -/
theorem OldSteps.trans {ws : WordProgram} {e₀ : ℕ} {σ σ' : ℕ → ℕ} {m m' m'' : Macro} (h : T.OldSteps ws e₀ σ m m')
    (h' : T.OldSteps ws e₀ σ' m' m'') : T.OldSteps ws e₀ (σ' ∘ σ) m m'' := by
  obtain ⟨a,more,e,ok⟩ := h
  obtain ⟨a',more',e',ok'⟩ := h'
  refine ⟨a.trans T a' ⟨more',e'⟩,more ++ more',by rw [e',e,List.append_assoc],fun n hn => ?_⟩
  rcases List.mem_append.mp hn with hn | hn
  · exact ok n hn
  · exact ok' n hn

/-- A step adding old junctions is a step on old words. -/
theorem OldSteps.of_adds {ws : WordProgram} {e₀ : ℕ} {σ : ℕ → ℕ} {m m' : Macro} (h : T.AddsOldJunctions e₀ σ m m')
    (e : m'.1 = m.1) : T.OldSteps ws e₀ σ m m' :=
  ⟨h,[],by rw [e,List.append_nil],fun _ hn => absurd hn List.not_mem_nil⟩

/-- A ribbon of old letters of a drawing over `ws` sits past `ws` or at an address of `ws` with a word of old letters. -/
theorem refLetters_of_old {ws : WordProgram} {m : Macro} (pre : ∃ more, m.1 = ws ++ more) {e : ℕ}
    (old : ∀ a ∈ macroWord m e, a.1 ∈ T.oldLetters) : RefLetters ws T.LetterOK (m.address e) := by
  by_cases h : ws.length ≤ m.address e
  · exact Or.inl h
  · right
    obtain ⟨more,hm⟩ := pre
    intro a ha
    have same : m.1.word (m.address e) = ws.word (m.address e) := by
      rw [hm]; exact WordProgram.word_append _ _ (by omega)
    rw [← same,← macroWord_eq_address] at ha
    exact Or.inl (old a ha)

/-- Extending the words by an empty word is a step on old words. -/
theorem oldSteps_extendWords (ws : WordProgram) (e₀ : ℕ) (m : Macro) :
    T.OldSteps ws e₀ (fun x => x) m (m.extendWords [.empty]) :=
  ⟨T.addsOldJunctions_extendWords e₀ m _,[.empty],rfl,fun n hn => by rw [List.mem_singleton.mp hn]; trivial⟩

/-- Inserting a host copy is a step on old words. -/
theorem oldSteps_insertHostCopy (ws : WordProgram) (e₀ : ℕ) (m : Macro) (s : Bool) (r bin bout u : ℕ) :
    T.OldSteps ws e₀ (fun x => x) m (T.insertHostCopy m (T.L.corner s) r bin bout u) :=
  OldSteps.of_adds T (T.addsOldJunctions_insertHostCopy e₀ m s r bin bout u) rfl

/-- Permuting a copy is a step on old words. -/
theorem oldSteps_permCopy (ws : WordProgram) (e₀ : ℕ) (m : Macro) (l l' : List ℕ) :
    T.OldSteps ws e₀ (fun x => x) m (T.permCopy m l l') :=
  OldSteps.of_adds T (T.addsOldJunctions_permCopy e₀ m l l') rfl

/-- Inserting a strip is a step on old words. -/
theorem oldSteps_insertStrip (ws : WordProgram) (m : Macro) (s : Bool) (ra ra' y y' e₀ : ℕ) (others : List ℕ)
    (lt : e₀ < m.1.length) (empty : m.1.word e₀ = []) :
    T.OldSteps ws e₀ (fun x => x) m (T.insertStrip m s ra ra' y y' e₀ others) :=
  OldSteps.of_adds T (T.addsOldJunctions_insertStrip m s ra ra' y y' e₀ others lt empty) rfl

/-- Merging a region of physical nodes is a step on old words. -/
theorem oldSteps_mergeRegion (ws : WordProgram) (e₀ : ℕ) (m : Macro) (R : List MacroVertex) (I : List ℕ)
    (pairs : List (ℕ × ℕ)) (hR : ∀ v ∈ R, T.physNode v = true) :
    T.OldSteps ws e₀ (mergeRename pairs) m (m.mergeRegion R I pairs) :=
  OldSteps.of_adds T (T.addsOldJunctions_mergeRegion e₀ m R I pairs hR) rfl

/-- Writing a junction after a strip is a step on old words. -/
theorem oldSteps_junctionAfter (ws : WordProgram) (m : Macro) (h : NamesOK m) (pos : 0 < m.1.length) (s : Bool)
    (legIn yIn y legOut yo e₀ : ℕ) (old : ∀ a ∈ macroWord m y, a.1 ∈ T.oldLetters) :
    T.OldSteps ws e₀ (fun x => x) m (m.junctionAfter (T.strip s) legIn yIn y legOut yo e₀) :=
  OldSteps.of_adds T (T.addsOldJunctions_junctionAfter m h pos s legIn yIn y legOut yo e₀ old) rfl

/-- **The clearing of a chain carrying old words** writes junctions on old words and the concatenated word of its
crossings. -/
theorem oldSteps_clearOpt (ws : WordProgram) (m : Macro) (pre : ∃ more, m.1 = ws ++ more) (h : NamesOK m)
    (pos : 0 < m.1.length) (s : Bool) (root : ℕ) (links : List StripLink) (ts : List (ℕ × ℕ × ℕ)) (B B' e₀ : ℕ)
    (oldCross : ∀ e ∈ (chainCross links).map Prod.fst, ∀ a ∈ macroWord m e, a.1 ∈ T.oldLetters) :
    T.OldSteps ws e₀ (fun x => x) m (T.clearOpt m s root links ts B B' e₀) := by
  refine ⟨T.addsOldJunctions_clearOpt m h pos s root links ts B B' e₀ oldCross,?_⟩
  have hle : ws.length ≤ m.1.length := by
    obtain ⟨more,hm⟩ := pre
    rw [hm,List.length_append]; omega
  by_cases hl : links = []
  · refine ⟨[],?_,fun _ hn => absurd hn List.not_mem_nil⟩
    unfold clearOpt; simp [hl]
  · refine ⟨crossNodes m.address m.1.length (chainCross links),?_,fun n hn => ?_⟩
    · rw [T.clearOpt_prog m s root links ts B B' e₀ hl]; rfl
    · exact crossNodes_letters ws T.LetterOK m.address (chainCross links)
        (fun e he => T.refLetters_of_old pre (oldCross e he)) m.1.length hle n hn

/-- **The corner pass of a path of leaves carrying old words** writes junctions on old words and the concatenated word
of the crossings of the path. -/
theorem oldSteps_passOpt (ws : WordProgram) (m : Macro) (pre : ∃ more, m.1 = ws ++ more) (h : NamesOK m)
    (pos : 0 < m.1.length) (s : Bool) (σ : ℕ → ℕ) (fs : List FringeLeaf) (ℓ a b h₀ g B B' e₀ : ℕ)
    (dec : ∀ f ∈ fs, f.decoder ∈ T.decoders f.shore)
    (oldOld : ∀ e ∈ fs.flatMap leafOld, ∀ x ∈ macroWord m e, x.1 ∈ T.oldLetters) :
    T.OldSteps ws e₀ (fun x => x) m (T.passOpt m s σ fs ℓ a b h₀ g B B' e₀) := by
  have oldCross : ∀ e ∈ (pathCrossings fs).map Prod.fst, ∀ x ∈ macroWord m e, x.1 ∈ T.oldLetters := fun e he =>
    oldOld e ((pathCrossings_perm fs).subset he)
  refine ⟨T.addsOldJunctions_passOpt m h pos s σ fs ℓ a b h₀ g B B' e₀ dec oldCross,?_⟩
  have hle : ws.length ≤ m.1.length := by
    obtain ⟨more,hm⟩ := pre
    rw [hm,List.length_append]; omega
  by_cases hf : fs = []
  · refine ⟨[],?_,fun _ hn => absurd hn List.not_mem_nil⟩
    unfold passOpt; simp [hf]
  · refine ⟨crossNodes m.address m.1.length (pathCrossings fs),?_,fun n hn => ?_⟩
    · unfold passOpt; simp only [hf,↓reduceIte]; rfl
    · exact crossNodes_letters ws T.LetterOK m.address (pathCrossings fs)
        (fun e he => T.refLetters_of_old pre (oldCross e he)) m.1.length hle n hn

end ReplayTable

end SymPlGH.Record.Direct
