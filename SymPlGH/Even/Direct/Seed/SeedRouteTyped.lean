module

public import SymPlGH.Even.Direct.Seed.SeedTyped
public import SymPlGH.Even.Direct.Route.RouteTyped

/-!
# The occurrences of the seed are typed

Lemmas 14.21 and 14.34. The coupon nodes
of the seed drawing are the corners (leg, host, host), the decoders (input word, leg), COPY and the strips; its
owners are the completed vertex states, junctions and edge coupons over the fixed recipes of the entrance. When the
table lists these types (`SeedTyped`), the seed state is route-typed (`SeedPlan.seed_routeTyped`).

* `TripleTypedAt`, `routeTyped_of_typedAt`: a drawing all of whose nodes are written at listed types is route-typed.
* `SeedTyped`: the types of the coupons of the seed are listed.
* `SeedPlan.seed_routeTyped`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

section General

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **A drawing all of whose nodes are written at listed types is route-typed** (for Lemma 14.13). -/
theorem routeTyped_of_typedAt (R : RouteTyping) (m : MacroState) (h : ∀ v ∈ m.1.2.2, NodeTypedAt T R m.1 v) :
    m.RouteTyped T R := by
  have coupon : ∀ c ∈ macroTypedCoupons m.1, R.listOne c.1 = false →
      c.2 ∈ R.types c.1 ∧ (c.1 ∈ T.oldLabels ∨ c.1 ∈ R.extraLabels) := by
    intro c hc hl
    obtain ⟨⟨k,ps⟩,hv,hc'⟩ := List.mem_flatMap.mp hc
    cases k with
    | inl l =>
        simp only [List.mem_singleton] at hc'
        subst hc'
        exact (h _ hv).1 l rfl hl
    | inr recipe =>
        simp only [List.mem_map] at hc'
        obtain ⟨t,ht,rfl⟩ := hc'
        exact (((h _ hv).2 recipe rfl).2 t ht).1 hl
  exact ⟨fun c hc hl => (coupon c hc hl).1,fun c hc hl => (coupon c hc hl).2,
    fun v hv recipe hr => ((h v hv).2 recipe hr).1,fun v hv recipe hr t ht => (((h v hv).2 recipe hr).2 t ht).2⟩

/-- A coupon of an owner recipe at a listed type, over the word program `ws`: a label not of list `1` at a listed
type of an old or extra label, and a list-`1` label shaped, an island label at a type of its label, the new current of a
transport the first piece of its output word and its old current the last piece of its input word, no chart and no
corner. -/
def TripleTypedAt (R : RouteTyping) (ws : WordProgram) (c : ℕ × ℕ × ℕ) : Prop :=
  (R.listOne c.1 = false → (ws.word c.2.1,ws.word c.2.2) ∈ R.types c.1 ∧ (c.1 ∈ T.oldLabels ∨ c.1 ∈ R.extraLabels)) ∧
  (c.1 = T.transportLabel → ∃ (X : Word) (M : ℕ), (∀ a ∈ X, a.1 ∈ T.oldLetters) ∧ R.cur M ∧
    ws.word c.2.1 = X ++ [(M, false)] ∧ ws.word c.2.2 = (trW R.tr X M, false) :: X) ∧
  (c.1 = T.L.copy → ws.word c.2.1 = [] ∧ OnOneStrand T R.rail (ws.word c.2.2)) ∧
  (∀ s, c.1 = T.strip s → R.stripShape s (ws.word c.2.1) (ws.word c.2.2)) ∧
  (∀ s, c.1 ∈ T.islandLabels s → R.coreShape c.1 (ws.word c.2.1, ws.word c.2.2)) ∧
  ((c.1 = T.transportLabel → TransportEnds ws c) ∧ (∀ s, c.1 ∉ T.charts s) ∧ ∀ s, c.1 ≠ T.L.corner s)

/-- A triple at a listed type over a word program is at a listed type over every extension, when its addresses lie
in the word program. -/
theorem TripleTypedAt.append {R : RouteTyping} {ws : WordProgram} (more : WordProgram) {recipe : Expr}
    (within : recipe.Within ws.length) {c : ℕ × ℕ × ℕ} (hc : c ∈ recipeTriples recipe) (h : TripleTypedAt T R ws c) :
    TripleTypedAt T R (ws ++ more) c := by
  obtain ⟨a₁,a₂⟩ := recipeTriples_addresses recipe c hc
  obtain ⟨t1,t2,t3,t4,t5,t6,t7⟩ := h
  rw [TripleTypedAt,WordProgram.word_append ws more (addresses_lt _ recipe within _ a₁),
    WordProgram.word_append ws more (addresses_lt _ recipe within _ a₂)]
  exact ⟨t1,t2,t3,t4,t5,fun e => (t6 e).append more,t7⟩

end General

variable {K' : Type} [Field K'] [StarRing K'] (T : ReplayTable K')
  {Fld : Type} [Field Fld] {ι : Fld →+* K'} {block : ℕ → ℕ → Fld} {field : Bool → ℕ → ℕ → Fld}

/-- **The types of the coupons of the seed are listed** (Theorem 14.1 and Lemma 14.20): the recipes of the entrance are
typed; COPY and the strips are of list `1`; a corner is at the type of its leg and two host letters, a decoder at
the type of its input word and its leg; every coupon of the vertex states, junctions and edge coupons of the entrance
is at a listed type. -/
structure SeedTyped (R : RouteTyping) (E : EntranceCoupons T ι block field) : Prop where
  entranceTyped : EntranceTyped T E
  copy : R.listOne T.L.copy = true
  strip : ∀ s, R.listOne (T.strip s) = true
  corner : ∀ s, R.listOne (T.L.corner s) = false →
    (([] : Word),[(T.L.strand s,false),(T.L.host,false),(T.L.host,false)]) ∈ R.types (T.L.corner s) ∧
    (T.L.corner s ∈ T.oldLabels ∨ T.L.corner s ∈ R.extraLabels)
  decoder : ∀ s n, n < E.fieldCount s → R.listOne (E.dec s n) = false →
    (([] : Word),E.zword s n ++ [(T.L.strand s,false)]) ∈ R.types (E.dec s n) ∧
    (E.dec s n ∈ T.oldLabels ∨ E.dec s n ∈ R.extraLabels)
  vnode : ∀ s n, n < E.fieldCount s → ∀ c ∈ recipeTriples (E.vnode s n), TripleTypedAt T R E.fixedWords c
  jn : ∀ s j, 1 ≤ j → j ≤ E.N → ∀ c ∈ recipeTriples (E.jn s j), TripleTypedAt T R E.fixedWords c
  edge : ∀ c ∈ recipeTriples E.edge, TripleTypedAt T R E.fixedWords c

variable {T} {R : RouteTyping} {E : EntranceCoupons T ι block field} {nm : ℕ → ℕ → ℕ}

/-- The nodes of a tail are written at listed types. -/
theorem tailNodes_typedAt (st : SeedTyped T R E) (d₀ : Macro) (more : WordProgram)
    (prog : d₀.1 = E.fixedWords ++ more) (s : Bool) :
    ∀ (g d : ℕ) (ds : List ℕ), 1 ≤ g → g ≤ E.N → TailWords T E s nm (macroWord d₀) g d ds →
      ∀ v ∈ tailNodes T E s nm g d ds, NodeTypedAt T R d₀ v
  | _, _, [], _, _, _ => by simp [tailNodes]
  | g, d, e :: rest, g1, gN, h => by
      intro v hv
      simp only [tailNodes,List.mem_cons] at hv
      rcases hv with rfl | rfl | hv
      · refine ⟨fun l hl _ => by simp [junctionNode] at hl,fun recipe hr => ?_⟩
        simp only [junctionNode,Sum.inr.injEq] at hr; subst hr
        refine ⟨?_,fun c hc => ?_⟩
        · rw [prog]
          have := tailNodes_typed T E nm st.entranceTyped more (macroWord d₀) s g d (e :: rest) g1 gN h
            _ (List.mem_cons_self) (E.jn s g) rfl
          exact this
        · rw [prog]; exact (st.jn s g g1 gN c hc).append T more (E.jnWithin s g) hc
      · refine ⟨fun l hl hlo => ?_,fun recipe hr => by simp [stripNode] at hr⟩
        simp only [stripNode,Sum.inl.injEq] at hl
        subst hl
        rw [st.strip s] at hlo; cases hlo
      · exact tailNodes_typedAt st d₀ more prog s _ e rest (predGrade_pos E.N g E.N_pos g1) (predGrade_le E.N g gN)
          h.2.2.2.2.2 v hv

/-- **The seed state is route-typed** (for Lemma 14.13): with the types of its coupons listed, every coupon node
and every owner of a good seed drawing is written at listed types. -/
theorem SeedPlan.seed_routeTyped (S : SeedPlan) (st : SeedTyped T R E)
    (good : S.Good T E nm (macroWord (S.macro T E nm))) (pairing : S.Pairing) :
    (S.state T E nm).RouteTyped T R := by
  have owners := S.ownersTyped st.entranceTyped good pairing
  have prog : (S.macro T E nm).1 = E.fixedWords ++ spellAll E.fixedWords.length (seedWordList T E) := rfl
  refine routeTyped_of_typedAt T R _ fun v hv => ?_
  have hv0 : v ∈ (S.macro T E nm).2.2 := hv
  change v ∈ S.nodes T E nm at hv
  simp only [SeedPlan.nodes,SeedPlan.gadgets,SeedPlan.others,SeedPlan.edgeNodes,List.mem_append,List.mem_flatMap,
    List.mem_map] at hv
  rcases hv with ⟨u,hu,hv⟩ | ⟨u,hu,c,hc,rfl⟩ | ⟨e,he,rfl⟩
  · simp only [gadgetNodes,List.mem_cons] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | hv
    · -- the corner of the first dart
      refine ⟨fun l hl hlo => ?_,fun recipe hr => by cases hr⟩
      cases hl
      have := st.corner u.shore hlo
      simp only [cornerNode,List.flatMap_cons,List.flatMap_nil,portWord,Bool.false_eq_true,ite_false,
        List.append_nil,List.cons_append,List.nil_append,SeedPlan.state]
      rw [good.wLeg u hu u.first List.mem_cons_self,good.hostWord (good.hinShared u hu).1,
        (good.wHost u hu).2 u.first List.mem_cons_self]
      exact this
    · -- the corner after the fringe leaf
      refine ⟨fun l hl hlo => ?_,fun recipe hr => by cases hr⟩
      cases hl
      have := st.corner u.shore hlo
      simp only [cornerNode,List.flatMap_cons,List.flatMap_nil,portWord,Bool.false_eq_true,ite_false,
        List.append_nil,List.cons_append,List.nil_append,SeedPlan.state]
      rw [good.wDecLeg u hu,(good.wHost u hu).2 u.first List.mem_cons_self,(good.wHost u hu).1]
      exact this
    · -- the decoder
      refine ⟨fun l hl hlo => ?_,fun recipe hr => by cases hr⟩
      cases hl
      have := st.decoder u.shore u.state (good.states u hu) hlo
      simp only [decoderNode,List.flatMap_cons,List.flatMap_nil,portWord,Bool.false_eq_true,ite_false,SeedPlan.state,
        List.append_nil]
      rw [good.wDecIn u hu,good.wDecLeg u hu]
      exact this
    · -- the vertex state
      refine ⟨fun l hl _ => by simp [vstateNode] at hl,fun recipe hr => ?_⟩
      simp only [vstateNode,Sum.inr.injEq] at hr; subst hr
      refine ⟨owners _ hv0 _ rfl,fun c hc => ?_⟩
      show TripleTypedAt T R (S.macro T E nm).1 c; rw [prog]
      exact (st.vnode u.shore u.state (good.states u hu) c hc).append T _ (E.vnodeWithin _ _) hc
    · -- COPY
      refine ⟨fun l hl hlo => ?_,fun recipe hr => by cases hr⟩
      cases hl
      rw [st.copy] at hlo; cases hlo
    · exact tailNodes_typedAt st _ _ prog u.shore _ u.first u.rest (gradeOf_pos _ _) (gradeOf_le _ _ E.N_pos)
        (good.wTail u hu) v hv
  · -- the corners of the other darts
    refine ⟨fun l hl hlo => ?_,fun recipe hr => by simp [SeedPlan.otherCorner,cornerNode] at hr⟩
    simp only [SeedPlan.otherCorner,cornerNode,Sum.inl.injEq] at hl
    subst hl
    have := st.corner u.shore hlo
    simp only [SeedPlan.otherCorner,cornerNode,List.flatMap_cons,List.flatMap_nil,portWord,Bool.false_eq_true,
      ite_false,List.append_nil,List.cons_append,List.nil_append,SeedPlan.state]
    rw [good.wLeg u hu c (List.mem_cons_of_mem _ hc),good.hostWord ((good.hinShared u hu).2 c hc),
      (good.wHost u hu).2 c (List.mem_cons_of_mem _ hc)]
    exact this
  · -- the edge coupons
    refine ⟨fun l hl => by simp [SeedPlan.edgeNode] at hl,fun recipe hr => ?_⟩
    simp only [SeedPlan.edgeNode,Sum.inr.injEq] at hr
    subst hr
    refine ⟨owners _ hv0 _ rfl,fun c hc => ?_⟩
    show TripleTypedAt T R (S.macro T E nm).1 c; rw [prog]
    exact (st.edge c hc).append T _ E.edgeWithin hc

end SymPlGH.Record.Direct
