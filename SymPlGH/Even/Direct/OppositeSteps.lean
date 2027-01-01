module

public import SymPlGH.Even.Direct.Bigon.BigonTag1
public import SymPlGH.Even.Direct.StemOpposite

/-!
# The two ends of the old ribbons through the steps of a writer

See Section 14. Every ribbon of old letters has a port with each flag
(`OldOpposite`). A step that replaces a region keeps this when the ports of the region on its boundary ribbons stay
ports of the new region with the same flags, and every fresh ribbon has both ports in the new region or carries a letter
that is not old (`OldOpposite.replaceRegion`); an extension of the word program, a renaming, a merge away from the old
ribbons and the junction after a visit keep it. The steps of the writers keep it: the two-leg COPY node before a corner,
a reordered COPY node, the strip on the empty word, the clearing of a stem (its chain becomes one bundled strip whose
outer and inner `Y` ribbons keep their flags at the two junctions, then the strip moves onto the other legs, its middle
wires written by one strip and read by the next), and a clearing between two reorderings of the COPY node.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.ReplayTable

/-- **Every ribbon of old letters of a drawing has a port with each flag.** -/
def OldOpposite (oldLetters : List ℕ) (m : Macro) : Prop :=
  ∀ e ∈ m.2.1.map Prod.fst, (∀ x ∈ macroWord m e, x.1 ∈ oldLetters) →
    (e,false) ∈ m.2.2.flatMap Prod.snd ∧ (e,true) ∈ m.2.2.flatMap Prod.snd

/-- **A step on a region keeps the two ends of the old ribbons** (Section 14): the ports of the
region on ribbons outside
its internal and fresh ones are ports of the new region, and every fresh ribbon has both ports in the new region or a
letter that is not old. -/
theorem OldOpposite.replaceRegion {oldLetters : List ℕ} {m : Macro} (opp : OldOpposite oldLetters m)
    (R R' : List MacroVertex) (I : List ℕ) (fresh : List (ℕ × ℕ)) (sub : R.Subperm m.2.2)
    (keepFlags : ∀ q ∈ R.flatMap Prod.snd, q.1 ∉ I → q.1 ∉ fresh.map Prod.fst → q ∈ R'.flatMap Prod.snd)
    (freshFlags : ∀ e ∈ fresh.map Prod.fst, ((e,false) ∈ R'.flatMap Prod.snd ∧ (e,true) ∈ R'.flatMap Prod.snd) ∨
      ∃ x ∈ macroWord (m.replaceRegion R R' I fresh) e, x.1 ∉ oldLetters) :
    OldOpposite oldLetters (m.replaceRegion R R' I fresh) := by
  intro e he old
  have nodesNew : (m.replaceRegion R R' I fresh).2.2 = eraseAll m.2.2 R ++ R' := rfl
  have inNew : ∀ q ∈ R'.flatMap Prod.snd, q ∈ (m.replaceRegion R R' I fresh).2.2.flatMap Prod.snd := by
    intro q hq
    rw [nodesNew,List.flatMap_append]
    exact List.mem_append_right _ hq
  by_cases hf : e ∈ fresh.map Prod.fst
  · rcases freshFlags e hf with ⟨f₁,f₂⟩ | ⟨x,hx,hnx⟩
    · exact ⟨inNew _ f₁,inNew _ f₂⟩
    · exact absurd (old x hx) hnx
  · rcases Macro.names_replaceRegion_sub m R R' I fresh e he with h | h
    swap
    · exact absurd h hf
    have eI : e ∉ I := by
      intro hI
      rcases (mem_names_replaceRegion m R R' I fresh e).mp he with ⟨-,h'⟩ | h'
      · exact h' hI
      · exact hf h'
    have wk : macroWord (m.replaceRegion R R' I fresh) e = macroWord m e :=
      macroWord_replaceRegion m R R' I fresh e eI hf
    have old' : ∀ x ∈ macroWord m e, x.1 ∈ oldLetters := by rw [← wk]; exact old
    obtain ⟨o₁,o₂⟩ := opp e h old'
    have split : m.2.2.Perm (eraseAll m.2.2 R ++ R) := (eraseAll_append_perm m.2.2 R sub).symm
    have move : ∀ q ∈ m.2.2.flatMap Prod.snd, q.1 = e → q ∈ (m.replaceRegion R R' I fresh).2.2.flatMap Prod.snd := by
      intro q hq hqe
      have hq' := (split.flatMap_right Prod.snd).subset hq
      rw [List.flatMap_append] at hq'
      rcases List.mem_append.mp hq' with hq' | hq'
      · rw [nodesNew,List.flatMap_append]; exact List.mem_append_left _ hq'
      · exact inNew _ (keepFlags q hq' (hqe ▸ eI) (hqe ▸ hf))
    exact ⟨move _ o₁ rfl,move _ o₂ rfl⟩

/-- **The junction after a visit keeps the two ends of the old ribbons**: the wire it passes the word on to keeps its
written end at the junction, and the fresh ribbon has both ends. -/
theorem OldOpposite.junctionAfter {oldLetters : List ℕ} {m : Macro} (opp : OldOpposite oldLetters m)
    (label legIn yIn y legOut yo e₀ : ℕ) (sub : [stripNode label legIn yIn y legOut].Subperm m.2.2) :
    OldOpposite oldLetters (m.junctionAfter label legIn yIn y legOut yo e₀) := by
  refine opp.replaceRegion _ _ [] _ sub (fun q hq _ _ => ?_) (fun e he => Or.inl ?_)
  · simp only [stripNode,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.mem_cons,List.not_mem_nil,
      or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> simp [stripNode,bundleNode]
  · simp only [List.map_cons,List.map_nil,List.mem_singleton] at he
    subst he
    simp [stripNode,bundleNode]

/-- **An injective renaming keeps the two ends of the old ribbons.** -/
theorem OldOpposite.rename_inj {oldLetters : List ℕ} {m : Macro} (opp : OldOpposite oldLetters m) {σ : ℕ → ℕ}
    (inj : Function.Injective σ) : OldOpposite oldLetters (m.rename σ) := by
  intro e he old
  have he' : e ∈ (m.2.1.map Prod.fst).map σ := by
    simpa [Macro.rename, Function.comp_def] using he
  obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he'
  rw [macroWord_rename inj] at old
  obtain ⟨h₁, h₂⟩ := opp e₀ he₀ old
  have ren : ∀ b, (e₀, b) ∈ m.2.2.flatMap Prod.snd → (σ e₀, b) ∈ (m.rename σ).2.2.flatMap Prod.snd := by
    intro b hb
    obtain ⟨v, hv, hq⟩ := List.mem_flatMap.mp hb
    exact List.mem_flatMap.mpr ⟨renameNode σ v, List.mem_map_of_mem hv,
      List.mem_map.mpr ⟨(e₀, b), hq, rfl⟩⟩
  exact ⟨ren false h₁, ren true h₂⟩

/-- **A renaming keeps the two ends of the old ribbons.** -/
theorem OldOpposite.rename_swap {oldLetters : List ℕ} {m : Macro} (opp : OldOpposite oldLetters m) (a b : ℕ) :
    OldOpposite oldLetters (m.rename (Equiv.swap a b)) :=
  opp.rename_inj (Equiv.swap a b).injective

/-- **An extension of the word program keeps the two ends of the old ribbons.** -/
theorem OldOpposite.extendWords {oldLetters : List ℕ} {m : Macro} (opp : OldOpposite oldLetters m) (h : NamesOK m)
    (more : WordProgram) : OldOpposite oldLetters (m.extendWords more) := by
  intro e he old
  rw [macroWord_extendWords' m h more e he] at old
  exact opp e he old

/-- **A merge away from the old ribbons keeps their two ends**: no port of the merged region reads an old ribbon of
the new drawing, and the merge renames none of them. -/
theorem OldOpposite.mergeRegion {oldLetters : List ℕ} {m : Macro} (opp : OldOpposite oldLetters m)
    (R : List MacroVertex) (I : List ℕ) (pairs : List (ℕ × ℕ)) (sub : R.Subperm m.2.2)
    (away : ∀ e ∈ (m.mergeRegion R I pairs).2.1.map Prod.fst, (∀ x ∈ macroWord m e, x.1 ∈ oldLetters) →
      (∀ q ∈ R.flatMap Prod.snd, q.1 ≠ e) ∧ mergeRename pairs e = e) :
    OldOpposite oldLetters (m.mergeRegion R I pairs) := by
  intro e he old
  obtain ⟨hm,hI,hS⟩ := (Macro.mem_names_mergeRegion m R I pairs e).mp he
  rw [Macro.macroWord_mergeRegion m R I pairs e hI hS] at old
  obtain ⟨o₁,o₂⟩ := opp e hm old
  obtain ⟨notR,fix⟩ := away e he old
  have split : m.2.2.Perm (eraseAll m.2.2 R ++ R) := (eraseAll_append_perm m.2.2 R sub).symm
  have move : ∀ fl : Bool, (e,fl) ∈ m.2.2.flatMap Prod.snd →
      (e,fl) ∈ (m.mergeRegion R I pairs).2.2.flatMap Prod.snd := by
    intro fl hq
    have hq' := (split.flatMap_right Prod.snd).subset hq
    rw [List.flatMap_append] at hq'
    rcases List.mem_append.mp hq' with hq' | hq'
    · obtain ⟨v,hv,hpv⟩ := List.mem_flatMap.mp hq'
      refine List.mem_flatMap.mpr ⟨renameNode (mergeRename pairs) v,List.mem_map_of_mem hv,?_⟩
      simp only [renameNode]
      exact List.mem_map.mpr ⟨(e,fl),hpv,by simp [fix]⟩
    · exact absurd rfl (notR _ hq')
  exact ⟨move false o₁,move true o₂⟩

/-! ## The ports of chains -/

/-- A leg of a chain off its internal legs is its root or its end. -/
theorem mem_linkLegs_ends (root : ℕ) (links : List StripLink) (x : ℕ) (hx : x ∈ linkLegs root links)
    (hI : x ∉ (linkLegs root links).tail.dropLast) : x = root ∨ x = linkEnd root links := by
  have e := linkLegs_dropLast_end root links
  rw [e] at hx
  rcases List.mem_append.mp hx with h | h
  · left
    rw [linkLegs_eq_cons_tail root links] at h hI
    simp only [List.tail_cons] at hI
    cases ht : (linkLegs root links).tail with
    | nil => rw [ht] at h; simp at h
    | cons a t =>
        rw [ht,List.dropLast_cons_cons,List.mem_cons] at h
        rw [ht] at hI
        exact h.resolve_right hI
  · exact Or.inr (List.mem_singleton.mp h)

/-- **The two junctions of a bundled chain carry the `Y` ribbons of its links with their flags**: the first `Y` ribbon
unflagged, the second flagged. -/
theorem bundleChain_ys (e₀ w B B' root label : ℕ) (links : List StripLink) (ndOuter : (links.map linkOuter).Nodup)
    (l : StripLink) (hl : l ∈ links) :
    (l.1,false) ∈ [bundleNode e₀ w B' (chainCross links),stripNode label root B B' (linkEnd root links),
      unbundleNode e₀ w B (chainPartner links) (chainCross links)].flatMap Prod.snd ∧
    (l.2.1,true) ∈ [bundleNode e₀ w B' (chainCross links),stripNode label root B B' (linkEnd root links),
      unbundleNode e₀ w B (chainPartner links) (chainCross links)].flatMap Prod.snd := by
  have hx : (linkOuter l,!l.2.2.2) ∈ chainCross links := List.mem_map_of_mem hl
  have hb : (linkOuter l,l.2.2.2) ∈ (bundleNode e₀ w B' (chainCross links)).2 := by
    simp only [bundleNode]
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,List.mem_reverse.mpr hx,by simp⟩)
  have hu : (linkInner l,!l.2.2.2) ∈ (unbundleNode e₀ w B (chainPartner links) (chainCross links)).2 := by
    simp only [unbundleNode]
    refine List.mem_append_left _ (List.mem_map.mpr ⟨_,hx,?_⟩)
    simp [chainPartner_outer links ndOuter l hl]
  have inB : ∀ p ∈ (bundleNode e₀ w B' (chainCross links)).2, p ∈ [bundleNode e₀ w B' (chainCross links),
      stripNode label root B B' (linkEnd root links),
      unbundleNode e₀ w B (chainPartner links) (chainCross links)].flatMap Prod.snd := fun p hp =>
    List.mem_flatMap.mpr ⟨_,List.mem_cons_self,hp⟩
  have inU : ∀ p ∈ (unbundleNode e₀ w B (chainPartner links) (chainCross links)).2, p ∈
      [bundleNode e₀ w B' (chainCross links),stripNode label root B B' (linkEnd root links),
        unbundleNode e₀ w B (chainPartner links) (chainCross links)].flatMap Prod.snd := fun p hp =>
    List.mem_flatMap.mpr ⟨_,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),hp⟩
  obtain ⟨y₁,y₂,nx,fr⟩ := l
  cases fr
  · simp only [linkOuter,linkInner,Bool.false_eq_true,↓reduceIte,Bool.not_false] at hb hu
    exact ⟨inB _ hb,inU _ hu⟩
  · simp only [linkOuter,linkInner,↓reduceIte,Bool.not_true] at hb hu
    exact ⟨inU _ hu,inB _ hb⟩

/-- **The ports of a chain of strips moved onto legs**: its input unflagged, its output flagged, every middle wire
written flagged and read unflagged, and every old leg unflagged. -/
theorem stripChain_flags (label : ℕ) : ∀ (ts : List (ℕ × ℕ × ℕ)) (yIn : ℕ), ts ≠ [] →
    (yIn,false) ∈ (stripChain label yIn ts).flatMap Prod.snd ∧
    (chainOut yIn ts,true) ∈ (stripChain label yIn ts).flatMap Prod.snd ∧
    (∀ w ∈ chainMiddles ts, (w,true) ∈ (stripChain label yIn ts).flatMap Prod.snd ∧
      (w,false) ∈ (stripChain label yIn ts).flatMap Prod.snd) ∧
    ∀ t ∈ ts, (t.1,false) ∈ (stripChain label yIn ts).flatMap Prod.snd
  | [], _, ne => absurd rfl ne
  | [(o,f,w)], yIn, _ => by
      simp [stripChain,stripNode,chainOut,chainMiddles]
  | (o,f,w) :: t :: rest, yIn, _ => by
      obtain ⟨i₁,i₂,i₃,i₄⟩ := stripChain_flags label (t :: rest) w (List.cons_ne_nil _ _)
      have tail : ∀ p ∈ (stripChain label w (t :: rest)).flatMap Prod.snd,
          p ∈ (stripChain label yIn ((o,f,w) :: t :: rest)).flatMap Prod.snd := fun p hp => by
        simp only [stripChain,List.flatMap_cons,List.mem_append] at hp ⊢
        exact Or.inr hp
      have head : ∀ p ∈ (stripNode label o yIn w f).2,
          p ∈ (stripChain label yIn ((o,f,w) :: t :: rest)).flatMap Prod.snd := fun p hp => by
        simp only [stripChain,List.flatMap_cons,List.mem_append]
        exact Or.inl hp
      refine ⟨head _ (by simp [stripNode]),?_,fun x hx => ?_,fun t' ht' => ?_⟩
      · simp only [chainOut]; exact tail _ i₂
      · simp only [chainMiddles,List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact ⟨head _ (by simp [stripNode]),tail _ i₁⟩
        · exact ⟨tail _ (i₃ x hx).1,tail _ (i₃ x hx).2⟩
      · rcases List.mem_cons.mp ht' with rfl | ht'
        · exact head _ (by simp [stripNode])
        · exact tail _ (i₄ t' ht')

/-! ## The ports of fringe leaves -/

/-- The crossings of a leaf: its input and the first `Y` ribbon of every link flagged, the second unflagged. -/
theorem leafCrossings_flags (input : ℕ) (links : List StripLink) :
    (input,true) ∈ leafCrossings input links ∧
    ∀ l ∈ links, (l.1,true) ∈ leafCrossings input links ∧ (l.2.1,false) ∈ leafCrossings input links := by
  induction links using List.reverseRecOn with
  | nil => simp [leafCrossings]
  | append_singleton ls l ih =>
      rw [leafCrossings_append_single]
      obtain ⟨i₁,i₂⟩ := ih
      refine ⟨List.mem_cons_of_mem _ (List.mem_append_left _ i₁),fun l' hl' => ?_⟩
      rcases List.mem_append.mp hl' with h | h
      · exact ⟨List.mem_cons_of_mem _ (List.mem_append_left _ (i₂ l' h).1),
          List.mem_cons_of_mem _ (List.mem_append_left _ (i₂ l' h).2)⟩
      · rw [List.mem_singleton.mp h]
        exact ⟨List.mem_cons_self,List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton_self _))⟩

/-- Every crossing of a leaf is its input flagged, or the first `Y` ribbon of a link flagged, or the second
unflagged. -/
theorem leafCrossings_cases (input : ℕ) (links : List StripLink) :
    ∀ c ∈ leafCrossings input links, c = (input,true) ∨ ∃ l ∈ links, c = (l.1,true) ∨ c = (l.2.1,false) := by
  induction links using List.reverseRecOn with
  | nil => intro c hc; simp [leafCrossings] at hc; exact Or.inl hc
  | append_singleton ls l ih =>
      intro c hc
      rw [leafCrossings_append_single] at hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact Or.inr ⟨l,List.mem_append_right _ (List.mem_singleton_self _),Or.inl rfl⟩
      rcases List.mem_append.mp hc with hc | hc
      · rcases ih c hc with h | ⟨l',hl',h⟩
        · exact Or.inl h
        · exact Or.inr ⟨l',List.mem_append_left _ hl',h⟩
      · rw [List.mem_singleton.mp hc]
        exact Or.inr ⟨l,List.mem_append_right _ (List.mem_singleton_self _),Or.inr rfl⟩

/-- The crossings of a renamed leaf are the renamed crossings. -/
theorem leafCrossings_rename (σ : ℕ → ℕ) (input : ℕ) (links : List StripLink) :
    leafCrossings (σ input) (links.map fun l => (σ l.1,σ l.2.1,l.2.2.1,l.2.2.2)) =
      (leafCrossings input links).map fun p => (σ p.1,p.2) := by
  induction links using List.reverseRecOn with
  | nil => simp [leafCrossings]
  | append_singleton ls l ih =>
      rw [List.map_append,List.map_singleton,leafCrossings_append_single,leafCrossings_append_single,ih]
      simp

/-- The first `Y` port of every strip of a chain. -/
theorem linkNodes_y₁ (label : ℕ) : ∀ (prev : ℕ) (links : List StripLink), ∀ l ∈ links,
    ∃ v ∈ linkNodes label prev links, (l.1,false) ∈ v.2
  | _, [], _, hl => absurd hl List.not_mem_nil
  | prev, (y₁,y₂,next,fromRoot) :: rest, l, hl => by
      rcases List.mem_cons.mp hl with rfl | hl
      · refine ⟨_,List.mem_cons_self,?_⟩
        cases fromRoot <;> simp [stripNode]
      · obtain ⟨v,hv,hp⟩ := linkNodes_y₁ label next rest l hl
        exact ⟨v,List.mem_cons_of_mem _ hv,hp⟩

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The ports of a fringe leaf**: legs of its chain, its two host ribbons unflagged, or an old ribbon with the flag
opposite to its crossing. -/
theorem leafNode_ports (f : FringeLeaf) :
    ∀ q ∈ (FringeLeaf.nodes T f).flatMap Prod.snd, q.1 ∈ linkLegs f.leg f.links ∨ q = (f.hostIn,false) ∨
      q = (f.hostOut,false) ∨ (q.1,!q.2) ∈ leafCrossings f.input f.links := by
  obtain ⟨c₀,c₁⟩ := leafCrossings_flags f.input f.links
  intro q hq
  simp only [FringeLeaf.nodes,List.flatMap_cons,List.flatMap_append,List.flatMap_nil,List.append_nil,
    List.mem_append] at hq
  rcases hq with hq | hq | hq
  · simp only [decoderNode,List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl
    · exact Or.inr (Or.inr (Or.inr c₀))
    · exact Or.inl (head_mem_linkLegs _ _)
  · obtain ⟨h₁,h₂⟩ := linkNodes_portFlags (T.strip f.shore) f.leg f.links q hq
    obtain ⟨n,fl⟩ := q
    cases fl
    · rcases h₂ rfl with h | h
      · exact Or.inl h
      · obtain ⟨l,hl,rfl⟩ := List.mem_map.mp h
        exact Or.inr (Or.inr (Or.inr (c₁ l hl).1))
    · obtain ⟨l,hl,rfl⟩ := List.mem_map.mp (h₁ rfl)
      exact Or.inr (Or.inr (Or.inr (c₁ l hl).2))
  · simp only [cornerNode,List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact Or.inl (linkEnd_mem _ _)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))

/-- **Every crossing of a fringe leaf is a port of the leaf with the opposite flag.** -/
theorem leafNode_crossPorts (f : FringeLeaf) :
    ∀ c ∈ leafCrossings f.input f.links, (c.1,!c.2) ∈ (FringeLeaf.nodes T f).flatMap Prod.snd := by
  intro c hc
  have inChain : ∀ p, (∃ v ∈ linkNodes (T.strip f.shore) f.leg f.links, p ∈ v.2) →
      p ∈ (FringeLeaf.nodes T f).flatMap Prod.snd := fun p ⟨v,hv,hp⟩ =>
    List.mem_flatMap.mpr ⟨v,List.mem_cons_of_mem _ (List.mem_append_left _ hv),hp⟩
  rcases leafCrossings_cases f.input f.links c hc with rfl | ⟨l,hl,rfl | rfl⟩
  · exact List.mem_flatMap.mpr ⟨_,List.mem_cons_self,by simp [decoderNode]⟩
  · exact inChain _ (linkNodes_y₁ _ _ _ l hl)
  · exact inChain _ (linkNodes_y₂ _ _ _ l hl)

/-! ## The steps of the writers -/

/-- **The two-leg COPY node before a corner keeps the two ends of the old ribbons**: its new ribbon carries the word
of a host ribbon. -/
theorem oldOpposite_insertHostCopy (m : Macro) (opp : OldOpposite T.oldLetters m) (label r bin bout u : ℕ)
    (sub : [cornerNode label r bin bout].Subperm m.2.2)
    (wu : ∃ x ∈ macroWord (T.insertHostCopy m label r bin bout u) u, x.1 ∉ T.oldLetters) :
    OldOpposite T.oldLetters (T.insertHostCopy m label r bin bout u) := by
  unfold insertHostCopy at wu ⊢
  refine opp.replaceRegion _ _ [] _ sub (fun q hq _ _ => ?_) (fun e he => Or.inr ?_)
  · simp only [cornerNode,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.mem_cons,List.not_mem_nil,
      or_false] at hq
    rcases hq with rfl | rfl | rfl <;> simp [cornerNode,copyNode]
  · simp only [List.map_cons,List.map_nil,List.mem_singleton] at he
    subst he
    exact wu

/-- **A reordered COPY node keeps the two ends of the old ribbons.** -/
theorem oldOpposite_permCopy (m : Macro) (opp : OldOpposite T.oldLetters m) (l l' : List ℕ)
    (sub : [copyNode T.L l].Subperm m.2.2) (hl : ∀ x ∈ l, x ∈ l') :
    OldOpposite T.oldLetters (T.permCopy m l l') := by
  unfold permCopy
  refine opp.replaceRegion _ _ [] [] sub (fun q hq _ _ => ?_) (fun e he => absurd he List.not_mem_nil)
  simp only [copyNode,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.mem_map] at hq ⊢
  obtain ⟨x,hx,rfl⟩ := hq
  exact ⟨x,hl x hx,rfl⟩

/-- **The strip on the empty word keeps the two ends of the old ribbons**: its wires have both ends at the strip and
the two junctions, and its new leg carries the word of the leg it replaces. -/
theorem oldOpposite_insertStrip (m : Macro) (opp : OldOpposite T.oldLetters m) (s : Bool) (ra ra' y y' e₀ : ℕ)
    (others : List ℕ) (sub : [copyNode T.L (ra :: others)].Subperm m.2.2)
    (wra : ∃ x ∈ macroWord (T.insertStrip m s ra ra' y y' e₀ others) ra', x.1 ∉ T.oldLetters) :
    OldOpposite T.oldLetters (T.insertStrip m s ra ra' y y' e₀ others) := by
  unfold insertStrip at wra ⊢
  refine opp.replaceRegion _ _ [] _ sub (fun q hq _ _ => ?_) (fun e he => ?_)
  · simp only [copyNode,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_cons,List.mem_cons,
      List.mem_map] at hq
    rcases hq with rfl | ⟨x,hx,rfl⟩
    · simp [stripNode]
    · simp [copyNode,hx]
  · simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl
    · exact Or.inr wra
    · exact Or.inl (by simp [stripNode,unbundleNode])
    · exact Or.inl (by simp [stripNode,bundleNode])

/-- **The bundling of a chain keeps the two ends of the old ribbons**: the outer and inner `Y` ribbons of every link
keep their flags at the two junctions, the end legs at the bundled strip, and the two bundles have both ends. -/
theorem oldOpposite_bundleChainStep (m : Macro) (h : NamesOK m) (opp : OldOpposite T.oldLetters m) (s : Bool)
    (root : ℕ) (links : List StripLink) (B B' e₀ : ℕ) (sub : (linkNodes (T.strip s) root links).Subperm m.2.2)
    (ndOuter : (links.map linkOuter).Nodup) :
    OldOpposite T.oldLetters (T.bundleChainStep m s root links B B' e₀) := by
  have opp₁ : OldOpposite T.oldLetters (m.withCross (chainCross links)) := opp.extendWords h _
  unfold bundleChainStep
  refine opp₁.replaceRegion _ _ _ _ sub (fun q hq hI _ => ?_) (fun e he => Or.inl ?_)
  · obtain ⟨h₁,h₂⟩ := linkNodes_portFlags (T.strip s) root links q hq
    obtain ⟨n,fl⟩ := q
    cases fl
    · rcases h₂ rfl with hleg | hy
      · rcases mem_linkLegs_ends root links n hleg hI with rfl | rfl
        · simp [stripNode]
        · simp [stripNode]
      · obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hy
        exact (bundleChain_ys e₀ _ B B' root (T.strip s) links ndOuter l hl).1
    · obtain ⟨l,hl,rfl⟩ := List.mem_map.mp (h₁ rfl)
      exact (bundleChain_ys e₀ _ B B' root (T.strip s) links ndOuter l hl).2
  · simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl
    · simp [stripNode,unbundleNode]
    · simp [stripNode,bundleNode]

/-- **The move of the bundled strip onto the other legs keeps the two ends of the old ribbons**: the input and output
of the moved chain keep their flags, its middle wires have both ends, and its new legs carry the word of the root. -/
theorem oldOpposite_moveStrip (m : Macro) (opp : OldOpposite T.oldLetters m) (s : Bool) (root ℓ B : ℕ)
    (ts : List (ℕ × ℕ × ℕ)) (ne : ts ≠ [])
    (sub : [copyNode T.L (root :: ts.map (·.1)),stripNode (T.strip s) root B (chainOut B ts) ℓ].Subperm m.2.2)
    (wlegs : ∀ x ∈ ts.map (·.2.1), ∃ a ∈ macroWord (m.replaceRegion
      [copyNode T.L (root :: ts.map (·.1)),stripNode (T.strip s) root B (chainOut B ts) ℓ]
      (copyNode T.L (ℓ :: ts.map (·.2.1)) :: stripChain (T.strip s) B ts) [root] (moveStripFresh m root B ts)) x,
        a.1 ∉ T.oldLetters) :
    OldOpposite T.oldLetters (m.replaceRegion
      [copyNode T.L (root :: ts.map (·.1)),stripNode (T.strip s) root B (chainOut B ts) ℓ]
      (copyNode T.L (ℓ :: ts.map (·.2.1)) :: stripChain (T.strip s) B ts) [root] (moveStripFresh m root B ts)) := by
  obtain ⟨i₁,i₂,i₃,i₄⟩ := stripChain_flags (T.strip s) ts B ne
  have inChain : ∀ p ∈ (stripChain (T.strip s) B ts).flatMap Prod.snd,
      p ∈ (copyNode T.L (ℓ :: ts.map (·.2.1)) :: stripChain (T.strip s) B ts).flatMap Prod.snd := fun p hp => by
    rw [List.flatMap_cons]; exact List.mem_append_right _ hp
  refine opp.replaceRegion _ _ _ _ sub (fun q hq hI _ => ?_) (fun e he => ?_)
  · simp only [copyNode,stripNode,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_cons,List.mem_cons,
      List.mem_append,List.mem_map,List.mem_singleton,List.not_mem_nil,or_false] at hq hI
    rcases hq with (rfl | ⟨o,ho,rfl⟩) | rfl | rfl | rfl | rfl
    · exact absurd rfl hI
    · obtain ⟨t,ht,rfl⟩ := ho
      exact inChain _ (i₄ t ht)
    · exact absurd rfl hI
    · exact inChain _ i₁
    · simp [copyNode]
    · exact inChain _ i₂
  · rw [moveStripFresh_names] at he
    rcases List.mem_append.mp he with hl | hm
    · exact Or.inr (wlegs e hl)
    · exact Or.inl ⟨inChain _ (i₃ e hm).2,inChain _ (i₃ e hm).1⟩

/-- The strand letters are not old letters. -/
theorem strand_notOld (t : Bool) : T.L.strand t ∉ T.oldLetters := by
  obtain ⟨n₁,n₂,-⟩ := T.physicalLetters
  unfold PhysicalLabels.strand
  cases t
  · exact n₁
  · exact n₂

/-- A letter-carrying ribbon of a physical letter is not old. -/
theorem single_not_old {l : ℕ} (hl : l ∉ T.oldLetters) {w : Word} (hw : w = [(l,false)]) :
    ∃ a ∈ w, a.1 ∉ T.oldLetters :=
  ⟨(l,false),by rw [hw]; exact List.mem_singleton_self _,hl⟩

/-- The host letter is not an old letter. -/
theorem host_not_old : T.L.host ∉ T.oldLetters := T.physicalLetters.2.2

/-- **The ribbons of the slide of the first leaf to `U` that carry a letter that is not old**: the COPY node, the
corner of the face and the bare corner of `U`, the host ribbon of the bare corner, the host ribbon the leaf reads and
the legs of the leaf. -/
theorem sweepCore_after_notOld (m : Macro) (s : Bool) (U : SlideSide) (VN : List MacroVertex) (VNames VOthers : List ℕ)
    (uIn vIn : ℕ) (f : FringeLeaf) (rest : List FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepCore m s U VN VNames VOthers uIn f.hostIn vIn (f :: rest) base e₀ k X) :
    ∀ x ∈ U.n :: U.r :: U.ℓ :: U.bin :: f.hostIn :: linkLegs f.leg f.links,
      ∃ a ∈ macroWord m x, a.1 ∉ T.oldLetters := by
  intro x hx
  simp only [List.mem_cons] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | hx
  · exact T.single_not_old (T.strand_notOld s) St.wordsU.2.1
  · exact T.single_not_old (T.strand_notOld s) St.wordsU.2.2.1
  · exact T.single_not_old (T.strand_notOld s) St.wordsU.1
  · exact T.single_not_old T.host_not_old St.wordsU.2.2.2.2.2.2.1
  · exact T.single_not_old T.host_not_old (St.hosts _ (by simp))
  · exact T.single_not_old (T.strand_notOld f.shore) ((St.leaves f List.mem_cons_self).1.chain.1 x hx)

/-- **The ribbons of the slide of the last leaf to `V` that carry a letter that is not old**: the COPY node, the
corner of the face and the bare corner of `V`, the host ribbon of the bare corner, the host ribbon the leaf writes and
the legs of the leaf. -/
theorem sweepState_before_notOld (m : Macro) (s : Bool) (U V : SlideSide) (uIn uOut vIn : ℕ) (fs : List FringeLeaf)
    (f : FringeLeaf) (base e₀ k : ℕ) (X : List MacroVertex)
    (St : T.SweepState m s U V uIn uOut vIn (fs ++ [f]) base e₀ k X) :
    ∀ x ∈ V.n :: V.r :: V.ℓ :: V.bout :: vIn :: linkLegs f.leg f.links,
      ∃ a ∈ macroWord m x, a.1 ∉ T.oldLetters := by
  intro x hx
  simp only [List.mem_cons] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | hx
  · exact T.single_not_old (T.strand_notOld (!s)) St.wordsV.2.1
  · exact T.single_not_old (T.strand_notOld (!s)) St.wordsV.2.2.1
  · exact T.single_not_old (T.strand_notOld (!s)) St.wordsV.1
  · exact T.single_not_old T.host_not_old St.wordsV.2.2.2.2.2.2.2
  · exact T.single_not_old T.host_not_old (St.hosts _ (by simp))
  · exact T.single_not_old (T.strand_notOld f.shore) ((St.leaves f (by simp)).1.chain.1 x hx)

/-- **A clearing keeps the two ends of the old ribbons** (Section 14): the COPY node is reordered, the chain
is bundled, the bundled strip moves onto the other legs, and the new COPY node is reordered; the new legs carry the word
of the root. -/
theorem clearOpt_opposite (m : Macro) (t : Bool) (root : ℕ) (others : List ℕ) (links : List StripLink)
    (Y : List MacroVertex) (B B' e₀ : ℕ) (ts : List (ℕ × ℕ × ℕ))
    (H : T.ClearOptHyps m t root others links Y B B' e₀ ts) (opp : OldOpposite T.oldLetters m) :
    OldOpposite T.oldLetters (T.clearOpt m t root links ts B B' e₀) := by
  by_cases lne : links = []
  · unfold clearOpt; simp only [lne,↓reduceIte]; exact opp
  obtain ⟨wf,hn,nd,cw,-,BNew,B'New,-,-,-,tsne,tsO,tsOut,tsFresh,ndts⟩ := H
  have rootIn : root ∈ m.2.1.map Prod.fst :=
    wf.ports _ (hn.symm.subset (List.mem_append_left _ List.mem_cons_self)) (root,false) (by simp [copyNode])
  have rootNd : (linkLegs root links).Nodup := (List.nodup_append.mp (List.nodup_append.mp nd).2.1).1
  have newLegs := T.clearOpt_newLegs m wf t root links lne ts B B' e₀ rootNd BNew B'New rootIn tsFresh ndts
  have wroot : macroWord m root = [(T.L.strand t,false)] := cw.1 root (by cases links <;> simp [linkLegs])
  have legsW : ∀ x ∈ ts.map (·.2.1), macroWord (T.clearOpt m t root links ts B B' e₀) x = [(T.L.strand t,false)] := by
    intro x hx
    obtain ⟨t',ht',rfl⟩ := List.mem_map.mp hx
    rw [newLegs t' ht']; exact wroot
  have ndOuter : (links.map linkOuter).Nodup :=
    outer_nodup links (List.nodup_append.mp (List.nodup_append.mp nd).2.1).2.1
  rw [← tsO] at hn
  -- the reordered COPY node
  set c₁ := copyNode T.L (root :: (ts.map (·.1)).reverse) with hc₁
  set m₁ := T.permCopy m (root :: ts.map (·.1)) (root :: (ts.map (·.1)).reverse) with hm₁
  have sub₀ : [copyNode T.L (root :: ts.map (·.1))].Subperm m.2.2 :=
    (List.singleton_sublist.mpr (hn.symm.subset (List.mem_append_left _ List.mem_cons_self))).subperm
  have opp₁ : OldOpposite T.oldLetters m₁ := T.oldOpposite_permCopy m opp _ _ sub₀ fun x hx => by
    simp only [List.mem_cons,List.mem_reverse] at hx ⊢; exact hx
  have p₀ : (eraseAll m.2.2 [copyNode T.L (root :: ts.map (·.1))]).Perm (linkNodes (T.strip t) root links ++ Y) := by
    exact (eraseAll_perm [copyNode T.L (root :: ts.map (·.1))] hn).trans
      (List.Perm.of_eq (eraseAll_append_left [copyNode T.L (root :: ts.map (·.1))]
        (linkNodes (T.strip t) root links ++ Y)))
  have hn₁ : m₁.2.2.Perm (linkNodes (T.strip t) root links ++ (Y ++ [c₁])) := by
    show (eraseAll m.2.2 [copyNode T.L (root :: ts.map (·.1))] ++ [c₁]).Perm _
    exact (p₀.append_right [c₁]).trans (List.Perm.of_eq (List.append_assoc _ _ _))
  have sub₁ : (linkNodes (T.strip t) root links).Subperm m₁.2.2 :=
    (List.sublist_append_left _ _).subperm.trans hn₁.symm.subperm
  have h₁ : NamesOK m₁ := by
    unfold NamesOK
    rw [T.permCopy_names_eq,T.permCopy_prog]
    exact NamesOK.of_wellFormed wf
  -- the bundled chain
  set m₂ := T.bundleChainStep m₁ t root links B B' e₀ with hm₂
  have opp₂ : OldOpposite T.oldLetters m₂ := T.oldOpposite_bundleChainStep m₁ h₁ opp₁ t root links B B' e₀ sub₁ ndOuter
  have p₁ : (eraseAll m₁.2.2 (linkNodes (T.strip t) root links)).Perm (Y ++ [c₁]) := by
    have := eraseAll_perm (linkNodes (T.strip t) root links) hn₁
    rwa [eraseAll_append_left] at this
  have hn₂ : m₂.2.2.Perm ([c₁,stripNode (T.strip t) root B B' (linkEnd root links)] ++
      (Y ++ [bundleNode e₀ (m₁.crossAt (chainCross links)) B' (chainCross links),
        unbundleNode e₀ (m₁.crossAt (chainCross links)) B (chainPartner links) (chainCross links)])) := by
    show (eraseAll m₁.2.2 (linkNodes (T.strip t) root links) ++
      [bundleNode e₀ (m₁.crossAt (chainCross links)) B' (chainCross links),
        stripNode (T.strip t) root B B' (linkEnd root links),
        unbundleNode e₀ (m₁.crossAt (chainCross links)) B (chainPartner links) (chainCross links)]).Perm _
    refine (p₁.append_right _).trans ?_
    rw [List.perm_iff_count]; intro v
    simp only [List.count_append,List.count_cons,List.count_nil]
    omega
  have hrf : (revChain ts).map (·.1) = (ts.map (·.1)).reverse := revChain_fst ts
  have hro : chainOut B (revChain ts) = B' := (chainOut_of_outs B (revChain ts) ts (revChain_out ts)).trans tsOut
  have sub₂ : [copyNode T.L (root :: (revChain ts).map (·.1)),
      stripNode (T.strip t) root B (chainOut B (revChain ts)) (linkEnd root links)].Subperm m₂.2.2 := by
    rw [hrf,hro]
    exact (List.sublist_append_left _ _).subperm.trans hn₂.symm.subperm
  have rne : revChain ts ≠ [] := by
    intro h
    have : (revChain ts).map (·.1) = [] := by rw [h]; rfl
    rw [hrf,List.reverse_eq_nil_iff,List.map_eq_nil_iff] at this
    exact tsne this
  -- the moved strip
  have opp₃ : OldOpposite T.oldLetters (T.clearStep m₁ t root links (revChain ts) B B' e₀) := by
    unfold clearStep
    refine T.oldOpposite_moveStrip m₂ opp₂ t root (linkEnd root links) B (revChain ts) rne sub₂ fun x hx => ?_
    have hx' : x ∈ ts.map (·.2.1) := by rw [revChain_new] at hx; exact List.mem_reverse.mp hx
    have e : macroWord (T.clearOpt m t root links ts B B' e₀) x =
        macroWord (T.clearStep m₁ t root links (revChain ts) B B' e₀) x := by
      unfold clearOpt; simp only [lne,↓reduceIte]; exact T.permCopy_word _ _ _ x
    refine ⟨(T.L.strand t,false),?_,T.strand_notOld t⟩
    show (T.L.strand t,false) ∈ macroWord (T.clearStep m₁ t root links (revChain ts) B B' e₀) x
    rw [← e,legsW x hx']
    exact List.mem_singleton_self _
  -- the COPY node read in the order of the old legs
  have sub₃ : [copyNode T.L (linkEnd root links :: (ts.map (·.2.1)).reverse)].Subperm
      (T.clearStep m₁ t root links (revChain ts) B B' e₀).2.2 := by
    refine (List.singleton_sublist.mpr ?_).subperm
    show copyNode T.L (linkEnd root links :: (ts.map (·.2.1)).reverse) ∈ eraseAll m₂.2.2 _ ++
      (copyNode T.L (linkEnd root links :: (revChain ts).map (·.2.1)) :: stripChain (T.strip t) B (revChain ts))
    rw [revChain_new]
    exact List.mem_append_right _ List.mem_cons_self
  have opp₄ := T.oldOpposite_permCopy _ opp₃ (linkEnd root links :: (ts.map (·.2.1)).reverse)
    (linkEnd root links :: ts.map (·.2.1)) sub₃ fun x hx => by
      simp only [List.mem_cons,List.mem_reverse] at hx ⊢; exact hx
  unfold clearOpt
  simp only [lne,↓reduceIte]
  exact opp₄

/-- **A clearing with fresh names keeps the two ends of the old ribbons** (Section 14): `clearOpt_opposite`
along a chain with the names of the step `K` above the base. -/
theorem clearChainGen_opposite (m : Macro) (wf : m.WellFormed) (t : Bool) (root : ℕ) (others : List ℕ)
    (links : List StripLink) (Y : List MacroVertex) (base K e₀ : ℕ) (ts : List (ℕ × ℕ × ℕ))
    (sc : StepChain base K others ts)
    (hn : m.2.2.Perm ((copyNode T.L (root :: others) :: linkNodes (T.strip t) root links) ++ Y))
    (nd : (others ++ (linkLegs root links ++ chainYs links)).Nodup)
    (cw : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand t) root links)
    (wO : ∀ o ∈ others, macroWord m o = [(T.L.strand t,false)])
    (fresh : ∀ e ∈ m.2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < K ∧ e = sweepName base k' j)
    (empty : m.1.word e₀ = []) (helen : e₀ < m.1.length)
    (opp : OldOpposite T.oldLetters m) :
    OldOpposite T.oldLetters
      (T.clearOpt m t root links ts (sweepName base K 0) (chainOut (sweepName base K 0) ts) e₀) := by
  obtain ⟨tsne,tsO,BB',tsNe,ndts,tsJ,outJ⟩ := sc
  have new : ∀ j, sweepName base K j ∉ m.2.1.map Prod.fst := sweepName_not_mem m base K fresh
  have B'New : chainOut (sweepName base K 0) ts ∉ m.2.1.map Prod.fst := by
    obtain ⟨j,e⟩ := outJ; rw [e]; exact new j
  exact T.clearOpt_opposite m t root others links Y (sweepName base K 0) (chainOut (sweepName base K 0) ts) e₀ ts
    ⟨wf,hn,nd,cw,wO,new 0,B'New,BB'.symm,empty,helen,tsne,tsO,rfl,fun x hx =>
      ⟨by obtain ⟨j,e⟩ := tsJ x hx; rw [e]; exact new j,(tsNe x hx).1,(tsNe x hx).2⟩,ndts⟩ opp

set_option maxHeartbeats 1600000 in
/-- **A clearing between two reorderings of the COPY node keeps the two ends of the old ribbons.** -/
theorem clearRot_opposite (m : Macro) (wf : m.WellFormed) (t : Bool) (f : ℕ) (l₀ others : List ℕ)
    (L : List StripLink) (Z : List MacroVertex) (base K e₀ : ℕ) (lne : L ≠ []) (ts : List (ℕ × ℕ × ℕ))
    (sc : StepChain base K others ts) (pr : l₀.Perm (f :: others))
    (hn : m.2.2.Perm ((copyNode T.L l₀ :: linkNodes (T.strip t) f L) ++ Z))
    (nd : (others ++ (linkLegs f L ++ chainYs L)).Nodup)
    (cw : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand t) f L)
    (wO : ∀ o ∈ others, macroWord m o = [(T.L.strand t,false)])
    (fresh : ∀ e ∈ m.2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < K ∧ e = sweepName base k' j)
    (empty : m.1.word e₀ = []) (helen : e₀ < m.1.length)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) (l₂ : List ℕ)
    (hl₂ : ∀ x ∈ linkEnd f L :: ts.map (·.2.1), x ∈ l₂) (opp : OldOpposite T.oldLetters m) :
    OldOpposite T.oldLetters (T.permCopy (T.clearOpt (T.permCopy m l₀ (f :: others)) t f L ts (sweepName base K 0)
      (chainOut (sweepName base K 0) ts) e₀) (linkEnd f L :: ts.map (·.2.1)) l₂) := by
  obtain ⟨-,wf₁,hn₁,cw₁,fresh₁,w₁⟩ := T.clearRot_steps m wf t f l₀ others L Z base K pr hn cw fresh
  set m₁ := T.permCopy m l₀ (f :: others) with hm₁
  have wO₁ : ∀ o ∈ others, macroWord m₁ o = [(T.L.strand t,false)] := fun o ho => (w₁ o).trans (wO o ho)
  have opp₁ : OldOpposite T.oldLetters m₁ := T.oldOpposite_permCopy m opp l₀ (f :: others)
    ((List.sublist_append_left _ _).subperm.trans hn.symm.subperm) fun x hx => pr.subset hx
  have opp₂ := T.clearChainGen_opposite m₁ wf₁ t f others L Z base K e₀ ts sc hn₁ nd cw₁ wO₁ fresh₁ empty helen
    opp₁
  obtain ⟨-,-,n₂,-⟩ := T.clearChainGen_spec m₁ wf₁ t f others L Z base K e₀ lne ts sc hn₁ nd cw₁ wO₁ fresh₁ empty
    helen mates
  exact T.oldOpposite_permCopy _ opp₂ _ l₂
    (List.singleton_sublist.mpr (n₂.symm.subset (List.mem_append_right _ (List.mem_append_right _
      (List.mem_singleton_self _))))).subperm hl₂

end ReplayTable

end SymPlGH.Record.Direct
