module

public import SymPlGH.Even.Direct.White.WhitePetalFuseSpec
public import SymPlGH.Even.Direct.Typed.TypedSteps

/-!
# The fused owner keeps the typing of the route

Lemma 14.34. The route typing
reads the coupons the fusion writes (`ReplayTable.FoldedExtraction.FuseRouteTyped`): the transport label is of list `1`,
its running current is the transported current and the current of every vacuum is in the class of the currents of the
typing; the adjoint products of two vacua of a bank and the vacua are not of list `1` and are typed at the types the
fusion writes, and so is the current cup of every vacuum, at the word of its current read both ways
(Section 14). Then every coupon the fusion writes satisfies the clauses of the typing
(`ReplayTable.FoldedExtraction.tripleTyped_of_atom`), so do the coupons of typed old nodes
(`ReplayTable.FoldedExtraction.tripleTyped_of_node`), the fused owner is written at the listed types and the fusion
writer is a typed step (`ReplayTable.FoldedExtraction.fuseWrite_typed`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The clauses of the route typing at one coupon of a recipe** (Lemma 14.34): not of list `1`, at a listed
type of an old or extra label; a transport on the map type of a word of old letters from a current of the class of the
typing; COPY on a word of rail letters of one strand; a strip at a strip shape; an island label at a type of its
label; the new current of a transport the first piece of its output word and its old current the last piece of its
input word (Lemma 14.34), no chart and no corner. -/
def TripleTyped (R : RouteTyping) (ws : WordProgram) (c : ℕ × ℕ × ℕ) : Prop :=
  (R.listOne c.1 = false → (ws.word c.2.1,ws.word c.2.2) ∈ R.types c.1 ∧ (c.1 ∈ T.oldLabels ∨ c.1 ∈ R.extraLabels)) ∧
  (c.1 = T.transportLabel → ∃ (X : Word) (M : ℕ), (∀ a ∈ X, a.1 ∈ T.oldLetters) ∧ R.cur M ∧
    ws.word c.2.1 = X ++ [(M,false)] ∧ ws.word c.2.2 = (trW R.tr X M,false) :: X) ∧
  (c.1 = T.L.copy → ws.word c.2.1 = [] ∧ OnOneStrand T R.rail (ws.word c.2.2)) ∧
  (∀ s, c.1 = T.strip s → R.stripShape s (ws.word c.2.1) (ws.word c.2.2)) ∧
  (∀ s, c.1 ∈ T.islandLabels s → R.coreShape c.1 (ws.word c.2.1, ws.word c.2.2)) ∧
  ((c.1 = T.transportLabel → TransportEnds ws c) ∧ (∀ s, c.1 ∉ T.charts s) ∧ ∀ s, c.1 ≠ T.L.corner s)

variable {T}

/-- An old label is none of the physical labels, none of the island labels of a recipe and no chart. -/
theorem tripleTyped_of_old {R : RouteTyping} {ws : WordProgram} {c : ℕ × ℕ × ℕ} (hold : c.1 ∈ T.oldLabels)
    (typed : R.listOne c.1 = false → (ws.word c.2.1,ws.word c.2.2) ∈ R.types c.1) : T.TripleTyped R ws c := by
  refine ⟨fun h => ⟨typed h,Or.inl hold⟩,fun h => absurd (h ▸ hold) T.transportApart.1,
    fun h => absurd (h ▸ hold) T.physicalLabels.1,fun s h => absurd (h ▸ hold) (T.stripDistinct.2 s).2.2.2,
    fun s h => absurd hold (T.apart_of_mem_islandLabels h).1,T.lastClause_of_old hold⟩

end ReplayTable

namespace ReplayTable.FoldedExtraction

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} (X : T.FoldedExtraction)

/-- **The route typing reads the coupons the fusion and the ungluing write** (for Lemma 14.13): the
transport label is of list `1`, the running current is the transported current, the current of every vacuum is in the
class of the currents of the typing, and the adjoint products, the vacua and the current cups of the vacua are typed at
their words when not of list `1`. -/
structure FuseRouteTyped (R : RouteTyping) : Prop where
  trList : R.listOne T.transportLabel = true
  tr : ∀ W M, trW R.tr W M = X.transported W M
  cur : ∀ s, ∀ ω ∈ T.vacua s, R.cur (X.vacLetter ω)
  prod : ∀ s, ∀ ωL ∈ T.vacua s, ∀ ωR ∈ T.vacua s,
    R.listOne (X.productAdjoint (X.vacLetter ωR) (X.vacLetter ωL)) = false →
      (([] : Word),[(X.productLetter (X.vacLetter ωR) (X.vacLetter ωL),false),(X.vacLetter ωL,true),
        (X.vacLetter ωR,true)]) ∈ R.types (X.productAdjoint (X.vacLetter ωR) (X.vacLetter ωL))
  vac : ∀ s, ∀ ω ∈ T.vacua s, R.listOne ω = false → (([] : Word),[(X.vacLetter ω,true)]) ∈ R.types ω
  cup : ∀ s, ∀ ω ∈ T.vacua s, R.listOne (X.currentCup ω) = false →
    (([] : Word),[(X.vacLetter ω,false),(X.vacLetter ω,true)]) ∈ R.types (X.currentCup ω)

variable {X}

/-- **Every coupon the fusion writes satisfies the clauses of the typing.** -/
theorem tripleTyped_of_atom {R : RouteTyping} (FR : X.FuseRouteTyped R) {ws : WordProgram} {c : ℕ × ℕ × ℕ}
    (h : X.FuseAtom ws c) : T.TripleTyped R ws c := by
  rcases h with ⟨s,ω,hω,W,oldW,_,e1,e2,e3,e4,-⟩ | ⟨s,ωL,hL,ωR,hR,e1,e2,e3⟩ | ⟨s,ω,hω,e1,e2,e3⟩
  · obtain ⟨-,hc,-,-,hs⟩ := T.transportApart
    refine ⟨?_,?_,?_,?_,?_,fun _ => e4,fun s' h => (T.chartsApart s' _ h).2.2.2.2.2 e1,
      fun s' h => PhysicalLabels.ne_corner T.transportApart.2.2.1 T.transportApart.2.2.2.1 s' (e1.symm.trans h)⟩
    · intro h
      rw [e1,FR.trList] at h
      cases h
    · intro _
      refine ⟨W,X.vacLetter ω,oldW,FR.cur s ω hω,e2,?_⟩
      rw [e3,FR.tr]
    · intro h
      exact absurd (e1.symm.trans h) hc
    · intro s' h
      exact absurd (e1.symm.trans h) (hs s').1
    · intro s' h
      rw [e1] at h
      exact absurd rfl (T.apart_of_mem_islandLabels h).2.2.2.2.1
  · refine ReplayTable.tripleTyped_of_old (by rw [e1]; exact (X.productAdjointOld _ _).1) fun h => ?_
    rw [e2,e3,e1]
    exact FR.prod s ωL hL ωR hR (by rwa [e1] at h)
  · refine ReplayTable.tripleTyped_of_old (by rw [e1]; exact T.vacuaOld s ω hω) fun h => ?_
    rw [e2,e3,e1]
    exact FR.vac s ω hω (by rwa [e1] at h)

/-- **The coupons of typed old nodes satisfy the clauses of the typing** in a program extending that of the drawing. -/
theorem tripleTyped_of_node {R : RouteTyping} {m : Macro} (wf : m.WellFormed) {O : List MacroVertex}
    (inO : ∀ v ∈ O, v ∈ m.2.2) (typedO : ∀ v ∈ O, NodeTypedAt T R m v)
    (oldNodes : ∀ v ∈ O, ∀ l, v.1 = .inl l → l ∈ T.oldLabels) {more : WordProgram} {c : ℕ × ℕ × ℕ}
    (h : FuseNodeTriple O (m.1 ++ more) (macroWord m) c) : T.TripleTyped R (m.1 ++ more) c := by
  rcases h with ⟨v,hv,l,hl,e1,e2,e3⟩ | ⟨v,hv,recipe,hr,hc⟩
  · refine ReplayTable.tripleTyped_of_old (by rw [e1]; exact oldNodes v hv l hl) fun h => ?_
    rw [e2,e3,e1]
    exact ((typedO v hv).1 l hl (by rwa [e1] at h)).1
  · have within := wf.recipes v (inO v hv) recipe hr
    have addr := recipeTriples_addresses recipe c hc
    have w1 : (m.1 ++ more).word c.2.1 = m.1.word c.2.1 :=
      WordProgram.word_append _ _ (addresses_lt _ recipe within _ addr.1)
    have w2 : (m.1 ++ more).word c.2.2 = m.1.word c.2.2 :=
      WordProgram.word_append _ _ (addresses_lt _ recipe within _ addr.2)
    obtain ⟨t1,t2,t3,t4,t5,t6,t7⟩ := ((typedO v hv).2 recipe hr).2 c hc
    refine ⟨fun h => ?_,fun h => ?_,fun h => ?_,fun s h => ?_,fun s h => ?_,fun h => (t6 h).append more,t7⟩
    · rw [w1,w2]; exact t1 h
    · rw [w1,w2]; exact t2 h
    · rw [w1,w2]; exact t3 h
    · rw [w1,w2]; exact t4 s h
    · rw [w1,w2]; exact t5 s h

/-- **The fused owner is written at the listed types** (Lemma 14.34): the old nodes of the disk being typed. -/
theorem fusedOwner_typed (R : RouteTyping) (FR : X.FuseRouteTyped R) (m : Macro) (O : List MacroVertex) (IO : List ℕ)
    (Bd : List (ℕ × Bool)) (wf : m.WellFormed) {Z : List MacroVertex} (hn : m.2.2.Perm (O ++ Z))
    (typedO : ∀ v ∈ O, NodeTypedAt T R m v) (oldNodes : ∀ v ∈ O, ∀ l, v.1 = .inl l → l ∈ T.oldLabels)
    (wf' : (X.fuseWrite m O IO Bd).WellFormed) (rowEq : (X.fusedNode m O IO Bd).1 = Bd)
    (rt : RecipeTyped (X.fuseWrite m O IO Bd).1 (X.ownerRecipe (X.fuseF m O IO Bd) (X.fusedNode m O IO Bd).2)
      (Bd.flatMap (portWord (macroWord (X.fuseWrite m O IO Bd)))))
    (tr : TriplesIn (fun c => FuseNodeTriple O (X.fuseWrite m O IO Bd).1 (macroWord m) c ∨
      X.FuseAtom (X.fuseWrite m O IO Bd).1 c) (X.ownerRecipe (X.fuseF m O IO Bd) (X.fusedNode m O IO Bd).2)) :
    NodeTypedIn T R (X.fuseWrite m O IO Bd) (X.fusedOwner m O IO Bd) := by
  have inO : ∀ v ∈ O, v ∈ m.2.2 := fun v hv => hn.symm.subset (List.mem_append_left _ hv)
  have ownerIn : X.fusedOwner m O IO Bd ∈ (X.fuseWrite m O IO Bd).2.2 := by
    show X.fusedOwner m O IO Bd ∈ eraseAll m.2.2 O ++ [X.fusedOwner m O IO Bd]
    simp
  refine ⟨⟨fun l h => by simp [fusedOwner] at h,fun recipe hr => ?_⟩,fun recipe hr =>
    wf'.recipes _ ownerIn recipe hr⟩
  simp only [fusedOwner,Sum.inr.injEq] at hr
  subst hr
  refine ⟨by show RecipeTyped _ _ ((X.fusedNode m O IO Bd).1.flatMap _); rw [rowEq]; exact rt,fun c hc => ?_⟩
  rcases tr c hc with h | h
  · exact tripleTyped_of_node wf inO typedO oldNodes h
  · exact tripleTyped_of_atom FR h

/-- **The fusion writer is a typed step** (Lemma 14.34): the old nodes of the disk being typed, the fused owner is
written at the listed types. -/
theorem fuseWrite_typed (R : RouteTyping) (FR : X.FuseRouteTyped R) (m : Macro) (O : List MacroVertex) (IO : List ℕ)
    (Bd : List (ℕ × Bool)) (wf : m.WellFormed) {Z : List MacroVertex} (hn : m.2.2.Perm (O ++ Z))
    (ports : (O.flatMap Prod.snd).Perm (bothEnds IO ++ Bd)) (nd : IO.Nodup) (bd_out : ∀ q ∈ Bd, q.1 ∉ IO)
    (typedO : ∀ v ∈ O, NodeTypedAt T R m v) (oldNodes : ∀ v ∈ O, ∀ l, v.1 = .inl l → l ∈ T.oldLabels)
    (wf' : (X.fuseWrite m O IO Bd).WellFormed) (rowEq : (X.fusedNode m O IO Bd).1 = Bd)
    (rt : RecipeTyped (X.fuseWrite m O IO Bd).1 (X.ownerRecipe (X.fuseF m O IO Bd) (X.fusedNode m O IO Bd).2)
      (Bd.flatMap (portWord (macroWord (X.fuseWrite m O IO Bd)))))
    (tr : TriplesIn (fun c => FuseNodeTriple O (X.fuseWrite m O IO Bd).1 (macroWord m) c ∨
      X.FuseAtom (X.fuseWrite m O IO Bd).1 c) (X.ownerRecipe (X.fuseF m O IO Bd) (X.fusedNode m O IO Bd).2)) :
    TypedStep T R m (X.fuseWrite m O IO Bd) := by
  have wf₁ : (m.extendWords (X.fuseMoreOf m O IO Bd)).WellFormed := m.wellFormed_extendWords wf _
  have sub : O.Subperm (m.extendWords (X.fuseMoreOf m O IO Bd)).2.2 :=
    (List.sublist_append_left O Z).subperm.trans hn.symm.subperm
  have inO : ∀ v ∈ O, v ∈ m.2.2 := fun v hv => hn.symm.subset (List.mem_append_left _ hv)
  have two : ∀ e ∈ IO, (portList O).count e = 2 := by
    intro e he
    have hb : e ∉ Bd.map Prod.fst := by
      intro h
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
      exact bd_out q hq he
    rw [(portList_of_ports ports).count_eq]
    simp [List.count_append,List.count_eq_one_of_mem nd he,List.count_eq_zero_of_not_mem hb]
  refine TypedStep.trans T (typedStep_extendWords T R m wf _)
    (typedStep_replaceRegion T R _ wf₁ O [X.fusedOwner m O IO Bd] IO [] sub two (by simp) fun v hv => ?_)
  rw [List.mem_singleton] at hv
  subst hv
  exact X.fusedOwner_typed R FR m O IO Bd wf hn typedO oldNodes wf' rowEq rt tr

end ReplayTable.FoldedExtraction

end SymPlGH.Record.Direct
