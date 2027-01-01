module

public import SymPlGH.Even.Direct.Route.RouteDatum
public import SymPlGH.Even.Direct.CatalogueTables
public import SymPlGH.Even.Direct.Even.EvenRouteCompile
public import SymPlGH.Even.Direct.Even.EvenRouteFits
public import SymPlGH.Even.Direct.Compile.CompileShapes
public import SymPlGH.Even.Direct.RecordInterface
public import SymPlGH.Even.Direct.RouteCore.RouteCoreKinds

/-!
# Every node of a terminal state is represented by its expression

Section 14 (an occurrence of kind F is a datum coupon, the coupons of list
`1` are table entries), Lemma 14.37 (an island owner is read through its recipe with the scale `1`), Theorem 14.1.

Over the datum of the route with the coupons of the route catalogue, the node tables of the compilation are those
of the catalogue (`routeNodeTables`, list `1` at the two strips, COPY, the transport label and the charts; the datum
letter of a letter; the fresh outputs read by a variable of the text at the first output of a transport and of a chart,
on a letter of a reader line, `routeFreshFlags`). At a terminal state whose occurrences sit at their listed types
(`MacroState.TypedOccurrences`), whose owners are typed on their ports (`Macro.OwnersTyped`), whose list-`1` coupons
have table entries with the entries of the table coupons, and whose fresh pieces are one letter, every node is
represented by its expression (`routeNodeRep`), with node scale `1`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} [StarRing L.K] {T : ReplayTable L.K} {κ : RouteKeyData (K := L.K)}
  {dimOf : ℕ → ℕ}

/-- A key of the catalogue has its occurrence at its index. -/
theorem Catalogue.occOf_of_mem {K : Type} (cat : Catalogue K) {l : ℕ} {u v : Word}
    (h : CouponKey.occ l u v ∈ cat.keys) :
    cat.occOf l u v = some (cat.index _ h) := by
  simp [Catalogue.occOf, h]

/-- The labels of list `1` of the route: the two strips, COPY, the transport label and the charts of both shores.
A chart belongs to the island coefficient `J_M = d_Q^(-1/2) u Λ_N`, a node of the hierarchy of Section 14, and carries
no list variable. -/
def routeListOne (T : ReplayTable L.K) (transportLabel : ℕ) : List ℕ :=
  [T.strip false, T.strip true, T.L.copy, transportLabel] ++ T.charts false ++ T.charts true

/-- **The charts of the route**: the labels of the charts of both shores, whose first output, the current of the
chart, is a letter of a reader line. -/
def routeChartL (T : ReplayTable L.K) (l : ℕ) : Bool := decide (l ∈ T.charts false ∨ l ∈ T.charts true)

/-- **A label apart from the transport label and the charts reads no fresh output**
(Lemmas 14.36 and 14.37: the coupons of the
island cores, COPY and the strips have their outputs on the physical rails or continuing a strand). -/
theorem routeFreshFlags_apart (T : ReplayTable L.K) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) {l : ℕ}
    (htr : l ≠ transportLabel) (hch : ∀ s, l ∉ T.charts s) :
    ∀ ns nt, ∀ b ∈ routeFreshFlags transportLabel coreOf (routeChartL T) l ns nt, b = false := by
  intro ns nt b hb
  unfold routeFreshFlags at hb
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp hb
  simp [lineOut, routeChartL, htr, hch]

/-- **The fresh pieces of the tables of the owners are letters** (for Lemma 14.13): at every table of list `1` of
an owner recipe, every piece of the spine of its target read by a variable of the text, and every piece of the spine of
its source read at its input, is one letter of the word program `ws` (recipe addresses at `ra`). -/
def FreshPiecesOne {n : ℕ} {S : CouponSignature n} (NT : NodeTables S) (ws : WordProgram) (ra : ℕ → ℕ) (m : Macro) :
    Prop :=
  ∀ v ∈ m.2.2, ∀ recipe, v.1 = .inr recipe → ∀ c ∈ recipeTriples recipe, NT.listOne c.1 = true →
    (∀ j x, (spinePieces ws (ra c.2.2))[j]? = some x →
      (pieceFlags NT ws c.1 (ra c.2.1) (ra c.2.2)).getD j false = true → (ws.word x).length = 1) ∧
    ∀ j x, (spinePieces ws (ra c.2.1))[j]? = some x →
      (pieceInFlags NT ws c.1 (ra c.2.1) (ra c.2.2)).getD j false = true → (ws.word x).length = 1

namespace RouteCoupons

variable {C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} (H : RouteCoupons κ (T := T) C)
  (f : ℂ → L.K) (conj : L.K →+* L.K)

/-- **The node tables of the route** (for Lemma 14.13): those of the catalogue, list `1` at the strips, COPY, the
transport label and the charts, the datum letters, and the fresh outputs read at the first output of a transport and
of a chart (Lemma 14.24), the island core coupons of the kinds `coreOf` reading none. -/
def routeNodeTables (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) : NodeTables (C.datum f conj).signature :=
  catalogueTables (routeCatalogue κ (T := T)) (C.catIdx (f := f) (conj := conj) (routeCatalogue κ (T := T)) H.coupons)
    (routeListOne T transportLabel) C.lo (routeFreshFlags transportLabel coreOf (routeChartL T))

/-- The list-one labels of the route node tables are the route list-one labels. -/
theorem routeNodeTables_listOne (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (l : ℕ) :
    (H.routeNodeTables f conj transportLabel coreOf).listOne l = decide (l ∈ routeListOne T transportLabel) := rfl

/-- An old label is not of list `1`. -/
theorem listOne_old (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (transportOld : transportLabel ∉ T.oldLabels)
    {l : ℕ} (hl : l ∈ T.oldLabels) : (H.routeNodeTables f conj transportLabel coreOf).listOne l = false := by
  rw [routeNodeTables_listOne, decide_eq_false_iff_not]
  intro h
  simp only [routeListOne, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with ((rfl | rfl | rfl | rfl) | h) | h
  · exact (T.stripDistinct.2 false).2.2.2 hl
  · exact (T.stripDistinct.2 true).2.2.2 hl
  · exact T.physicalLabels.1 hl
  · exact transportOld hl
  · exact (T.chartsApart false _ h).1 hl
  · exact (T.chartsApart true _ h).1 hl

/-- **An occurrence at a listed type is a datum coupon with the entries of its table coupon** (for Lemma 14.13). -/
theorem occ_rep (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z) (transportLabel : ℕ)
    (coreOf : ℕ → Option CoreKind) {l : ℕ}
    {u v : Word} (hl : l ∈ T.oldLabels ∨ l ∈ κ.extraLabels) (ht : (u, v) ∈ routeTypes T κ.couponType κ.extraTypes l) :
    ∃ k, (H.routeNodeTables f conj transportLabel coreOf).occOf l u v = some k ∧
      (C.datum f conj).signature.input k = u.map C.lo ∧ (C.datum f conj).signature.output k = v.map C.lo ∧
      MapRep (C.datum f conj).letterDim (C.datum f conj).signatureMat
        (SymPlGH.Evaluation.Odd.Record.Expr.coupon k) (T.alphabet.coupon l u v) := by
  have hm : CouponKey.occ l u v ∈ (routeCatalogue κ (T := T)).keys := (mem_keys_occ κ).mpr ⟨hl, ht⟩
  have ho := (routeCatalogue κ (T := T)).occOf_of_mem hm
  obtain ⟨hin, hout, rep⟩ := C.occOf_rep (f := f) (conj := conj) (routeCatalogue κ (T := T)) H.coupons H.words H.table
    hf ho (T.alphabet.coupon l u v) rfl rfl
  refine ⟨_, ?_, hin, hout, rep⟩
  change ((routeCatalogue κ (T := T)).occOf l u v).map _ = _
  rw [ho]
  rfl


/-- Every letter of a port word comes from a letter of the ribbon word with the same name. -/
theorem mem_portWord_fst {word : ℕ → Word} {port : ℕ × Bool} {a : Letter} (ha : a ∈ portWord word port) :
    ∃ a' ∈ word port.1, a'.1 = a.1 := by
  unfold portWord at ha
  split at ha
  · simp only [WordNode.dualWord, List.mem_map, List.mem_reverse] at ha
    obtain ⟨a', h', rfl⟩ := ha
    exact ⟨a', h', rfl⟩
  · exact ⟨a, ha, rfl⟩

/-- The letters at the ports of a node of a terminal state are old letters. -/
theorem old_of_mem_ports {p : MacroState} (terminal : TerminalState T p) {v : MacroVertex} (hv : v ∈ p.1.2.2)
    {a : Letter} (ha : a ∈ v.2.flatMap (portWord (macroWord p.1))) : a.1 ∈ T.oldLetters := by
  obtain ⟨port, hp, ha'⟩ := List.mem_flatMap.mp ha
  obtain ⟨a', h', e⟩ := mem_portWord_fst ha'
  rw [← e]
  exact terminal.oldLetters _ (terminal.wellFormed.ports v hv port hp) a' h'

end RouteCoupons

end SymPlGH.Record.Direct
