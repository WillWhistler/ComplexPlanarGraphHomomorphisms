module

public import SymPlGH.Even.Direct.WordsVia
public import SymPlGH.Even.Direct.Bigon.BigonHostCopy
public import SymPlGH.Even.Direct.Bigon.BigonSetup

/-!
# The based words of the old ribbons through the steps of a writer

Lemmas 14.21 and 14.23 (the moves write whole based words between
junctions). Every ribbon of old letters of a drawing carries a word based at the source one (`ReplayTable.OldBased`).
A step that rewrites a region keeps this when the word at the address of each fresh ribbon is based when it consists of
old letters (`OldBased.replaceRegion`): the address of a ribbon of the drawing (`OldBased.address`), the empty word, or
the concatenated word of crossings of ribbons of the drawing (`OldBased.crossAt`). So the writer steps keep it: the
extension of the word program, a merge and a renaming; the two-leg COPY node before a corner, a reordered COPY node,
the strip on the empty word, the junction after a visit and the deletion of a face; the corner pass and the clearing of
a stem; the plane slides.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- A name of a list of pairs is found by `lookup`, at an entry of the list. -/
theorem lookup_some_of_mem (l : List (ℕ × ℕ)) (e : ℕ) (h : e ∈ l.map Prod.fst) :
    ∃ a, l.lookup e = some a ∧ (e,a) ∈ l := by
  induction l with
  | nil => exact absurd h List.not_mem_nil
  | cons r rest ih =>
      obtain ⟨k,v⟩ := r
      by_cases same : e = k
      · subst same
        exact ⟨v,by simp [List.lookup],List.mem_cons_self⟩
      · have differ : (e == k) = false := beq_false_of_ne same
        have h' : e ∈ rest.map Prod.fst := by
          simp only [List.map_cons,List.mem_cons] at h
          exact h.resolve_left same
        obtain ⟨a,ha,mem⟩ := ih h'
        exact ⟨a,by simp only [List.lookup,differ,ha],List.mem_cons_of_mem _ mem⟩

/-- Looking up a key found in the first table of a concatenation gives its value there. -/
theorem lookup_append_of_some (l l' : List (ℕ × ℕ)) (e a : ℕ) (h : l.lookup e = some a) :
    (l ++ l').lookup e = some a := by
  induction l with
  | nil => simp [List.lookup] at h
  | cons r rest ih =>
      obtain ⟨k,v⟩ := r
      by_cases same : e = k
      · subst same
        simpa [List.lookup] using h
      · have differ : (e == k) = false := beq_false_of_ne same
        simp only [List.lookup,differ] at h
        simp only [List.cons_append,List.lookup,differ,ih h]

/-- The letters of the ribbons crossed by a concatenated word of old letters are old. -/
theorem old_of_crossWord {letters : List ℕ} {word : ℕ → Word} {ξ : List (ℕ × Bool)}
    (h : ∀ a ∈ crossWord word ξ, a.1 ∈ letters) : ∀ e ∈ ξ.map Prod.fst, ∀ a ∈ word e, a.1 ∈ letters := by
  intro e he a ha
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
  have hb : ∃ b ∈ portWord word p, b.1 = a.1 := by
    unfold portWord
    split_ifs
    · exact ⟨(a.1,!a.2),List.mem_map.mpr ⟨a,List.mem_reverse.mpr ha,rfl⟩,rfl⟩
    · exact ⟨a,ha,rfl⟩
  obtain ⟨b,hb,hba⟩ := hb
  rw [← hba]
  exact h b (List.mem_flatMap.mpr ⟨p,hp,hb⟩)

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- Every ribbon of old letters of the drawing carries a word based at the source one. -/
def OldBased (m : Macro) : Prop :=
  ∀ e ∈ m.2.1.map Prod.fst, (∀ a ∈ macroWord m e, a.1 ∈ T.oldLetters) → PathChain T.letterPath 1 (macroWord m e)

variable {T}

/-- The word at the address of a ribbon is its word. -/
theorem OldBased.address {m : Macro} (based : T.OldBased m) {x : ℕ} (hx : x ∈ m.2.1.map Prod.fst) :
    (∀ a ∈ m.1.word (m.address x), a.1 ∈ T.oldLetters) → PathChain T.letterPath 1 (m.1.word (m.address x)) :=
  based x hx

/-- **A step on a region keeps the based words of the old ribbons** when the word at the address of every fresh
ribbon is based when it consists of old letters. -/
theorem OldBased.replaceRegion {m : Macro} (based : T.OldBased m) (R R' : List MacroVertex) (I : List ℕ)
    (fresh : List (ℕ × ℕ))
    (freshBased : ∀ p ∈ fresh, (∀ a ∈ m.1.word p.2, a.1 ∈ T.oldLetters) → PathChain T.letterPath 1 (m.1.word p.2)) :
    T.OldBased (m.replaceRegion R R' I fresh) := by
  intro e he old
  set kept := m.2.1.filter fun r => decide (r.1 ∉ I) with hkept
  have hw : macroWord (m.replaceRegion R R' I fresh) e = m.1.word (((kept ++ fresh).lookup e).getD 0) := rfl
  have he' : e ∈ (kept ++ fresh).map Prod.fst := he
  rw [hw] at old ⊢
  by_cases hk : e ∈ kept.map Prod.fst
  · obtain ⟨a,ha,-⟩ := lookup_some_of_mem kept e hk
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hk
    obtain ⟨hr',hI⟩ := List.mem_filter.mp hr
    have eI : r.1 ∉ I := by simpa using hI
    have keep : kept.lookup r.1 = m.2.1.lookup r.1 := lookup_filter_of_keep _ _ r.1 fun v => by simp [eI]
    have hl : (kept ++ fresh).lookup r.1 = m.2.1.lookup r.1 := by
      rw [lookup_append_of_some kept fresh r.1 a ha,← ha,keep]
    rw [hl] at old ⊢
    exact based r.1 (List.mem_map_of_mem hr') old
  · have hf : e ∈ fresh.map Prod.fst := by
      rw [List.map_append] at he'
      exact (List.mem_append.mp he').resolve_left hk
    obtain ⟨a,ha,mem⟩ := lookup_some_of_mem fresh e hf
    have hl : (kept ++ fresh).lookup e = some a := by
      rw [lookup_append_of_none kept fresh e (lookup_eq_none_of_not_mem kept e hk),ha]
    rw [hl] at old ⊢
    exact freshBased (e,a) mem old

/-- **A merge keeps the based words of the old ribbons**: the ribbons it keeps keep their words. -/
theorem OldBased.mergeRegion {m : Macro} (based : T.OldBased m) (R : List MacroVertex) (I : List ℕ)
    (pairs : List (ℕ × ℕ)) : T.OldBased (m.mergeRegion R I pairs) := by
  intro e he old
  obtain ⟨hm,hI,hS⟩ := (Macro.mem_names_mergeRegion m R I pairs e).mp he
  rw [Macro.macroWord_mergeRegion m R I pairs e hI hS] at old ⊢
  exact based e hm old

/-- **A renaming keeps the based words of the old ribbons.** -/
theorem OldBased.rename {m : Macro} (based : T.OldBased m) (σ : ℕ → ℕ) (inj : Function.Injective σ) :
    T.OldBased (m.rename σ) := by
  intro e he old
  simp only [Macro.rename,List.map_map,List.mem_map,Function.comp_def] at he
  obtain ⟨r,hr,rfl⟩ := he
  rw [macroWord_rename inj m r.1] at old ⊢
  exact based r.1 (List.mem_map_of_mem hr) old

/-- **An extension of the word program keeps the based words of the old ribbons.** -/
theorem OldBased.extendWords {m : Macro} (based : T.OldBased m) (h : NamesOK m) (more : WordProgram) :
    T.OldBased (m.extendWords more) := by
  intro e he old
  have he' : e ∈ m.2.1.map Prod.fst := he
  rw [macroWord_extendWords' m h more e he'] at old ⊢
  exact based e he' old

/-- **The concatenated word of crossings of ribbons is based** when it consists of old letters. -/
theorem OldBased.crossWord {m : Macro} (based : T.OldBased m) {ξ : List (ℕ × Bool)}
    (inM : ∀ e ∈ ξ.map Prod.fst, e ∈ m.2.1.map Prod.fst) :
    (∀ a ∈ crossWord (macroWord m) ξ, a.1 ∈ T.oldLetters) → PathChain T.letterPath 1 (crossWord (macroWord m) ξ) :=
  fun old => pathChain_crossWord T.letterPath (macroWord m) ξ fun e he =>
    based e (inM e he) (old_of_crossWord old e he)

/-- **The word written for the crossings of ribbons is based** when it consists of old letters. -/
theorem OldBased.crossAt {m : Macro} (based : T.OldBased m) (h : NamesOK m) {ξ : List (ℕ × Bool)}
    (inM : ∀ e ∈ ξ.map Prod.fst, e ∈ m.2.1.map Prod.fst) :
    (∀ a ∈ (m.withCross ξ).1.word (m.crossAt ξ), a.1 ∈ T.oldLetters) →
      PathChain T.letterPath 1 ((m.withCross ξ).1.word (m.crossAt ξ)) := by
  rw [word_crossAt' m h ξ inM]
  exact based.crossWord inM

/-- **A reordered COPY node keeps the based words of the old ribbons.** -/
theorem OldBased.permCopy {m : Macro} (based : T.OldBased m) (l l' : List ℕ) : T.OldBased (T.permCopy m l l') :=
  based.replaceRegion _ _ [] [] fun _ hp => absurd hp List.not_mem_nil

/-- **A two-leg COPY node before a corner keeps the based words of the old ribbons**: the new ribbon reads the word of
the host ribbon it follows. -/
theorem OldBased.insertHostCopy {m : Macro} (based : T.OldBased m) (label r bin bout u : ℕ)
    (hbin : bin ∈ m.2.1.map Prod.fst) : T.OldBased (T.insertHostCopy m label r bin bout u) :=
  based.replaceRegion _ _ [] _ fun p hp => by
    rw [List.mem_singleton.mp hp]
    exact based.address hbin

/-- **A strip on the empty word keeps the based words of the old ribbons**: its new leg reads the word of the leg it
replaces, its two wires the empty word. -/
theorem OldBased.insertStrip {m : Macro} (based : T.OldBased m) (s : Bool) (ra ra' y y' e₀ : ℕ) (others : List ℕ)
    (hra : ra ∈ m.2.1.map Prod.fst) (empty : m.1.word e₀ = []) :
    T.OldBased (T.insertStrip m s ra ra' y y' e₀ others) :=
  based.replaceRegion _ _ [] _ fun p hp => by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact based.address hra
    · intro _
      show PathChain T.letterPath 1 (m.1.word e₀)
      rw [empty]
      exact rfl
    · intro _
      show PathChain T.letterPath 1 (m.1.word e₀)
      rw [empty]
      exact rfl

/-- **The junction after a visit keeps the based words of the old ribbons**: its fresh ribbon reads the word of the
wire it continues. -/
theorem OldBased.junctionAfter {m : Macro} (based : T.OldBased m) (label legIn yIn y legOut yo e₀ : ℕ)
    (hy : y ∈ m.2.1.map Prod.fst) : T.OldBased (m.junctionAfter label legIn yIn y legOut yo e₀) :=
  based.replaceRegion _ _ [] _ fun p hp => by
    rw [List.mem_singleton.mp hp]
    exact based.address hy

/-- **The deletion of a face keeps the based words of the old ribbons.** -/
theorem OldBased.deleteFace {m : Macro} (based : T.OldBased m) (s : Bool) (ℓA ℓQ h₁ h₂ : ℕ) (ox oy : List ℕ) :
    T.OldBased (T.deleteFace m s ℓA ℓQ h₁ h₂ ox oy) :=
  based.replaceRegion _ _ _ [] fun _ hp => absurd hp List.not_mem_nil

/-- **The corner pass keeps the based words of the old ribbons**: the renamed old ribbons of the passed leaves, the
new leg and the internal host ribbons read words of ribbons of the drawing, the two bundles the concatenated word of
the crossings of the path. -/
theorem OldBased.passOpt {m : Macro} (based : T.OldBased m) (h : NamesOK m) (s : Bool) (σ : ℕ → ℕ)
    (fs : List FringeLeaf) (ℓ a b h₀ g B B' e₀ : ℕ)
    (inOld : ∀ e ∈ fs.flatMap leafOld, e ∈ m.2.1.map Prod.fst) (inℓ : ℓ ∈ m.2.1.map Prod.fst)
    (inI : ∀ e ∈ h₀ :: pathInternal fs, e ∈ m.2.1.map Prod.fst) :
    T.OldBased (T.passOpt m s σ fs ℓ a b h₀ g B B' e₀) := by
  unfold ReplayTable.passOpt
  split_ifs
  · exact based
  unfold passStep
  have inCross : ∀ e ∈ (pathCrossings fs).map Prod.fst, e ∈ m.2.1.map Prod.fst := fun e he =>
    inOld e ((pathCrossings_perm fs).subset he)
  have bw : T.OldBased (m.withCross (pathCrossings fs)) := based.extendWords h _
  refine bw.replaceRegion _ _ _ _ fun p hp => ?_
  simp only [bundlePassFresh,List.mem_append,List.mem_map,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with ⟨e,he,rfl⟩ | (rfl | rfl | rfl) | ⟨e,he,rfl⟩
  · exact bw.address (inOld e he)
  · exact bw.address inℓ
  · exact based.crossAt h inCross
  · exact based.crossAt h inCross
  · exact bw.address (inI e (List.mem_cons.mpr he))

/-- **The clearing of a stem keeps the based words of the old ribbons**: the two bundles read the concatenated word of
the crossings of the chain, the moved strips the words of the root and of the first bundle. -/
theorem OldBased.clearOpt {m : Macro} (based : T.OldBased m) (h : NamesOK m) (s : Bool) (root : ℕ)
    (links : List StripLink) (ts : List (ℕ × ℕ × ℕ)) (B B' e₀ : ℕ) (inRoot : root ∈ m.2.1.map Prod.fst)
    (rootOut : root ∉ (linkLegs root links).tail.dropLast)
    (inCross : ∀ e ∈ (chainCross links).map Prod.fst, e ∈ m.2.1.map Prod.fst) :
    T.OldBased (T.clearOpt m s root links ts B B' e₀) := by
  unfold ReplayTable.clearOpt
  split_ifs
  · exact based
  refine OldBased.permCopy ?_ _ _
  set m₁ := T.permCopy m (root :: ts.map (·.1)) (root :: (ts.map (·.1)).reverse) with hm₁
  have names₁ : m₁.2.1 = m.2.1 := T.permCopy_names_eq m _ _
  have h₁ : NamesOK m₁ := h.replaceRegion _ _ [] [] List.nodup_nil (fun _ h' => absurd h' List.not_mem_nil)
    (fun _ h' => absurd h' List.not_mem_nil)
  have b₁ : T.OldBased m₁ := based.permCopy _ _
  have inRoot₁ : root ∈ m₁.2.1.map Prod.fst := by rw [names₁]; exact inRoot
  have inCross₁ : ∀ e ∈ (chainCross links).map Prod.fst, e ∈ m₁.2.1.map Prod.fst := by rw [names₁]; exact inCross
  have bw : T.OldBased (m₁.withCross (chainCross links)) := b₁.extendWords h₁ _
  have bb : T.OldBased (T.bundleChainStep m₁ s root links B B' e₀) := by
    unfold bundleChainStep
    refine bw.replaceRegion _ _ _ _ fun p hp => ?_
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl <;> exact b₁.crossAt h₁ inCross₁
  have rootIn : root ∈ (T.bundleChainStep m₁ s root links B B' e₀).2.1.map Prod.fst := by
    unfold bundleChainStep
    exact (mem_names_replaceRegion _ _ _ _ _ root).mpr (Or.inl ⟨inRoot₁,rootOut⟩)
  have BIn : B ∈ (T.bundleChainStep m₁ s root links B B' e₀).2.1.map Prod.fst := by
    unfold bundleChainStep
    exact (mem_names_replaceRegion _ _ _ _ _ B).mpr (Or.inr (by simp))
  unfold clearStep
  refine bb.replaceRegion _ _ _ _ fun p hp => ?_
  simp only [moveStripFresh,List.mem_append,List.mem_map] at hp
  rcases hp with ⟨t,-,rfl⟩ | ⟨w,-,rfl⟩
  · exact bb.address rootIn
  · exact bb.address BIn

/-- **A plane slide of a leaf after the corner of `A` keeps the based words of the old ribbons**: every ribbon it
writes reads the word of a ribbon of its region. -/
theorem OldBased.slideAfterPlane {m : Macro} (based : T.OldBased m) (s : Bool) (f : FringeLeaf)
    (ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g : ℕ) (others : List ℕ)
    (inM : ∀ x ∈ nA :: rB :: ℓA :: y₁ :: hmid :: linkLegs f.leg f.links, x ∈ m.2.1.map Prod.fst) :
    T.OldBased (T.slideAfterPlane m s f ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g others) := by
  unfold ReplayTable.slideAfterPlane
  refine OldBased.rename (based.replaceRegion _ _ _ _ fun p hp => ?_) _ (Equiv.swap b₀ bin).injective
  obtain ⟨x,hx,hpx⟩ : ∃ x ∈ nA :: rB :: ℓA :: y₁ :: hmid :: linkLegs f.leg f.links, p.2 = m.address x := by
    simp only [slideFresh,List.mem_append,List.mem_cons,List.mem_map,List.not_mem_nil,or_false] at hp
    rcases hp with ((rfl | rfl | rfl | rfl | rfl) | ⟨e,he,rfl⟩) | rfl
    · exact ⟨nA,by simp,rfl⟩
    · exact ⟨rB,by simp,rfl⟩
    · exact ⟨ℓA,by simp,rfl⟩
    · exact ⟨y₁,by simp,rfl⟩
    · exact ⟨hmid,by simp,rfl⟩
    · exact ⟨e,by simp [he],rfl⟩
    · exact ⟨f.leg,by simp [head_mem_linkLegs],rfl⟩
  rw [hpx]
  exact based.address (inM x hx)

/-- **A plane slide of a leaf before the corner of `A` keeps the based words of the old ribbons**: every ribbon it
writes reads the word of a ribbon of its region. -/
theorem OldBased.slideBeforePlane {m : Macro} (based : T.OldBased m) (s : Bool) (f : FringeLeaf)
    (ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g : ℕ) (others : List ℕ)
    (inM : ∀ x ∈ nA :: rB :: ℓA :: y₂ :: hmid :: linkLegs f.leg f.links, x ∈ m.2.1.map Prod.fst) :
    T.OldBased (T.slideBeforePlane m s f ℓA nA rB y₁ y₂ ym hin hmid hout bin bout b₀ g others) := by
  unfold ReplayTable.slideBeforePlane
  refine OldBased.rename (based.replaceRegion _ _ _ _ fun p hp => ?_) _ (Equiv.swap b₀ bout).injective
  obtain ⟨x,hx,hpx⟩ : ∃ x ∈ nA :: rB :: ℓA :: y₂ :: hmid :: linkLegs f.leg f.links, p.2 = m.address x := by
    simp only [slideFresh,List.mem_append,List.mem_cons,List.mem_map,List.not_mem_nil,or_false] at hp
    rcases hp with ((rfl | rfl | rfl | rfl | rfl) | ⟨e,he,rfl⟩) | rfl
    · exact ⟨nA,by simp,rfl⟩
    · exact ⟨rB,by simp,rfl⟩
    · exact ⟨ℓA,by simp,rfl⟩
    · exact ⟨y₂,by simp,rfl⟩
    · exact ⟨hmid,by simp,rfl⟩
    · exact ⟨e,by simp [he],rfl⟩
    · exact ⟨f.leg,by simp [head_mem_linkLegs],rfl⟩
  rw [hpx]
  exact based.address (inM x hx)

end ReplayTable

end SymPlGH.Record.Direct
