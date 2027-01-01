module

public import SymPlGH.Even.Direct.Route.RouteTyping
public import SymPlGH.Even.Direct.Route.RouteListOne
public import SymPlGH.Even.Direct.Compile.CompileNodeExpr

/-!
# The occurrences of a replay state are typed

Section 14 and Lemmas 14.34 and 14.37. The table side reads the value of a terminal replay state
from a table at finitely many types. A replay
state is **route-typed** for the typing data `R` (`MacroState.RouteTyped`) when every coupon not of list `1` sits at a
listed type of its label and its label is old or extra, every owner is typed on the words at its ports, and the
list-`1` coupons of the owners are shaped (transports through old words from currents of the class `R.cur`, the new
current the first piece of the output word, COPY of the rails, strips, and the coupons of the island cores at the
types of their labels; no chart and no corner).

* `MacroState.RouteTyped`, `recipeTriples_fst`.
* `routeTyped_of_nodes`: **a move keeps the typing** when every node of the new drawing is a node of the old drawing
  with the same words at its ports (over an extended word program), or a new node typed at the listed types.
* `portWords_rename`: a node renamed by a map that keeps the words of the ribbons keeps its port words.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The occurrences of a replay state are typed** (for Lemma 14.13): every coupon not of list `1`
sits at a listed type of its label and its label is old or extra; every owner is typed on the words at its ports;
the list-`1` coupons of the owners are shaped. -/
def MacroState.RouteTyped (R : RouteTyping) (m : MacroState) : Prop :=
  m.TypedOccurrences R.listOne R.types ∧
    (∀ c ∈ macroTypedCoupons m.1, R.listOne c.1 = false → c.1 ∈ T.oldLabels ∨ c.1 ∈ R.extraLabels) ∧
    m.1.OwnersTyped ∧ m.ListOneShaped T T.transportLabel R.tr R.rail R.stripShape R.coreShape R.cur

/-- **An island label is none of the other labels of the table** (for Lemma 14.13): not old, not COPY, not a corner,
not the transport label, not the host passage, not a strip, a decoder or a chart. -/
theorem ReplayTable.apart_of_mem_islandLabels {s : Bool} {l : ℕ} (h : l ∈ T.islandLabels s) :
    l ∉ T.oldLabels ∧ l ≠ T.L.copy ∧ l ≠ T.L.cornerP ∧ l ≠ T.L.cornerQ ∧ l ≠ T.transportLabel ∧ l ≠ T.hostPass ∧
      ∀ s', l ≠ T.strip s' ∧ l ∉ T.decoders s' ∧ l ∉ T.charts s' := by
  unfold ReplayTable.islandLabels at h
  rcases List.mem_append.mp h with h | h
  · refine T.islandApart (T.L.strand s) 0 l ?_
    simp only [PhysicalLabels.strand, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
    tauto
  · obtain ⟨ch, -, rfl⟩ := List.mem_map.mp h
    exact T.islandApart (T.L.strand s) ch _ (by simp [PhysicalLabels.strand])

/-- The labels of the triples of a recipe are its labels. -/
theorem recipeTriples_fst : ∀ e : Expr, (recipeTriples e).map Prod.fst = e.labels
  | .coupon _ _ _ => rfl
  | .identity _ => rfl
  | .cup _ => rfl
  | .cap _ => rfl
  | .comp f g => by
      simp only [recipeTriples,Expr.labels,List.map_append,recipeTriples_fst f,recipeTriples_fst g]
  | .tensor f g => by
      simp only [recipeTriples,Expr.labels,List.map_append,recipeTriples_fst f,recipeTriples_fst g]

/-- A node of a new drawing written at the listed types of `R`: a coupon node not of list `1` at a listed type
of an old or extra label; an owner typed on its ports, its coupons not of list `1` at listed types of old or extra
labels, and its list-`1` coupons shaped, those at island labels at the types of their labels, the new current of a
transport the first piece of its output word and its old current the last piece of its input word, no chart and no
corner. -/
def NodeTypedAt (R : RouteTyping) (d : Macro) (v : MacroVertex) : Prop :=
  (∀ l, v.1 = .inl l → R.listOne l = false →
    (([] : Word),v.2.flatMap (portWord (macroWord d))) ∈ R.types l ∧ (l ∈ T.oldLabels ∨ l ∈ R.extraLabels)) ∧
  ∀ recipe, v.1 = .inr recipe → RecipeTyped d.1 recipe (v.2.flatMap (portWord (macroWord d))) ∧
    ∀ c ∈ recipeTriples recipe,
      (R.listOne c.1 = false → (d.1.word c.2.1,d.1.word c.2.2) ∈ R.types c.1 ∧
        (c.1 ∈ T.oldLabels ∨ c.1 ∈ R.extraLabels)) ∧
      (c.1 = T.transportLabel → ∃ (X : Word) (M : ℕ), (∀ a ∈ X, a.1 ∈ T.oldLetters) ∧ R.cur M ∧
        d.1.word c.2.1 = X ++ [(M, false)] ∧ d.1.word c.2.2 = (trW R.tr X M, false) :: X) ∧
      (c.1 = T.L.copy → d.1.word c.2.1 = [] ∧ OnOneStrand T R.rail (d.1.word c.2.2)) ∧
      (∀ s, c.1 = T.strip s → R.stripShape s (d.1.word c.2.1) (d.1.word c.2.2)) ∧
      (∀ s, c.1 ∈ T.islandLabels s → R.coreShape c.1 (d.1.word c.2.1, d.1.word c.2.2)) ∧
      ((c.1 = T.transportLabel → TransportEnds d.1 c) ∧ (∀ s, c.1 ∉ T.charts s) ∧ ∀ s, c.1 ≠ T.L.corner s)

/-- **A move keeps the typing** (for Lemma 14.13): the word program of the new drawing extends the old one, and
every node of the new drawing is a node of the old drawing with the same kind and the same words at its ports, or a
new node written at the listed types. -/
theorem routeTyped_of_nodes (R : RouteTyping) (m m' : MacroState) (h : m.RouteTyped T R) (wf : m.1.WellFormed)
    (more : WordProgram) (ext : m'.1.1 = m.1.1 ++ more)
    (nodes : ∀ v' ∈ m'.1.2.2, (∃ v ∈ m.1.2.2, v'.1 = v.1 ∧
        v'.2.flatMap (portWord (macroWord m'.1)) = v.2.flatMap (portWord (macroWord m.1))) ∨
      NodeTypedAt T R m'.1 v') :
    m'.RouteTyped T R := by
  obtain ⟨typed,labels,owners,shaped⟩ := h
  -- the words of a carried recipe
  have carried : ∀ v ∈ m.1.2.2, ∀ recipe, v.1 = .inr recipe → ∀ w ∈ recipe.addresses,
      m'.1.1.word w = m.1.1.word w := fun v hv recipe hr w hw => by
    rw [ext]; exact WordProgram.word_append _ _ (addresses_lt _ recipe (wf.recipes v hv recipe hr) w hw)
  have tripleAddr : ∀ recipe : Expr, ∀ c ∈ recipeTriples recipe, c.2.1 ∈ recipe.addresses ∧ c.2.2 ∈ recipe.addresses :=
    fun recipe c hc => recipeTriples_addresses recipe c hc
  -- every typed coupon of the new drawing
  have coupon : ∀ c ∈ macroTypedCoupons m'.1, R.listOne c.1 = false →
      c.2 ∈ R.types c.1 ∧ (c.1 ∈ T.oldLabels ∨ c.1 ∈ R.extraLabels) := by
    intro c hc hl
    obtain ⟨v',hv',hc'⟩ := List.mem_flatMap.mp hc
    rcases nodes v' hv' with ⟨v,hv,kind,ports⟩ | new
    · obtain ⟨k,ps⟩ := v'
      cases k with
      | inl l =>
          simp only [List.mem_singleton] at hc'
          subst hc'
          have mem := mem_macroTypedCoupons_node hv (l := l) (by simpa using kind.symm)
          rw [← ports] at mem
          exact ⟨typed _ mem hl,labels _ mem hl⟩
      | inr recipe =>
          simp only [List.mem_map] at hc'
          obtain ⟨t,ht,rfl⟩ := hc'
          have hr : v.1 = .inr recipe := by simpa using kind.symm
          have mem := mem_macroTypedCoupons_recipe hv hr ht
          have a := tripleAddr recipe t ht
          rw [carried v hv recipe hr _ a.1,carried v hv recipe hr _ a.2]
          exact ⟨typed _ mem hl,labels _ mem hl⟩
    · obtain ⟨k,ps⟩ := v'
      cases k with
      | inl l =>
          simp only [List.mem_singleton] at hc'
          subst hc'
          exact new.1 l rfl hl
      | inr recipe =>
          simp only [List.mem_map] at hc'
          obtain ⟨t,ht,rfl⟩ := hc'
          exact ((new.2 recipe rfl).2 t ht).1 hl
  refine ⟨fun c hc hl => (coupon c hc hl).1,fun c hc hl => (coupon c hc hl).2,fun v' hv' recipe hr => ?_,
    fun v' hv' recipe hr t ht => ?_⟩
  · rcases nodes v' hv' with ⟨v,hv,kind,ports⟩ | new
    · rw [ports]
      have hr' : v.1 = .inr recipe := kind.symm.trans hr
      obtain ⟨tp,src,tgt⟩ := owners v hv recipe hr'
      have w := Expr.words_append m.1.1 more recipe (wf.recipes v hv recipe hr')
      rw [ext]
      exact ⟨typed_append m.1.1 more recipe (wf.recipes v hv recipe hr') tp,w.1.trans src,w.2.trans tgt⟩
    · exact (new.2 recipe hr).1
  · rcases nodes v' hv' with ⟨v,hv,kind,_⟩ | new
    · have hr' : v.1 = .inr recipe := kind.symm.trans hr
      have a := tripleAddr recipe t ht
      obtain ⟨s1,s2,s3,s4,s5,s6⟩ := shaped v hv recipe hr' t ht
      rw [carried v hv recipe hr' _ a.1,carried v hv recipe hr' _ a.2]
      exact ⟨s1,s2,s3,s4,fun h => by rw [ext]; exact (s5 h).append more,s6⟩
    · exact ((new.2 recipe hr).2 t ht).2

/-- **Port words under a renaming** (for Lemma 14.13): a node renamed by a map that keeps the words of its ports has the
same words at its ports. -/
theorem portWords_rename (σ : ℕ → ℕ) (d d' : Macro) (v : MacroVertex)
    (same : ∀ p ∈ v.2, macroWord d' (σ p.1) = macroWord d p.1) :
    (renameNode σ v).2.flatMap (portWord (macroWord d')) = v.2.flatMap (portWord (macroWord d)) := by
  simp only [renameNode,List.flatMap_map]
  refine List.flatMap_congr fun p hp => ?_
  simp only [portWord,same p hp]

end SymPlGH.Record.Direct
