module

public import SymPlGH.Even.Direct.RouteCore.RouteCoreEntries
public import SymPlGH.Even.Direct.RouteCore.RouteCoreKinds

/-!
# The table of the route with the coupons of the island cores

Lemma 14.34 (the tables), Lemma 14.37 (the enlarged
recipe of an island owner).

The coupons of the island cores carry labels of five kinds (`CoreKind`): the closure of a chart, the unit and the split
of the enlarged COPY, the enlarged strip and the enlarged leaf, each on one side of the strand. Their labels do not see
the words of the strips and the leaves nor the current of the closure (`coreLabel`). The table reads all five
(`coreKinds`, the closures over the charts of each side); the kind of a label is read off a finite list (`coreList`,
`coreKindAt`). The closure is one more bounded local map before the row is read on the input lines (Lemma 14.37): a
coupon of the table of list `1`, whose entry is the coupon of the catalogue at its closure types (`clAtOf`), carrying
the entries of the replay table at its label.

The table of the route with the island cores (`routeCoreTable`) reads a core label by the entry of its kind at its
shape (`coreAt`): the unit and the split of `RouteCoreEntries`, the strips, the leaves and the closures by given entries
`slAt`, `dlAt` and `clAt`; every other label by the table with the charts. Under the laws of the coupons of the enlarged
recipe (Lemma 14.37) every core entry represents the coupon of the table at its label (`routeCoreTable_core_mapRep`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The labels of the island cores -/

section Labels

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (lab : IslandShape → ℕ)

/-- **The label of a kind of island core coupon** (Lemma 14.37): the label of its shape on the strand of its side,
with the empty word and the current `0`. -/
def coreLabel : CoreKind → ℕ
  | .cu s => lab (.cu (T.L.strand s))
  | .dp s => lab (.dp (T.L.strand s))
  | .sl s => lab (.sl (T.L.strand s) [])
  | .dl s => lab (.dl (T.L.strand s) [])
  | .cl s ch => lab (.cl (T.L.strand s) 0 ch)

/-- The kinds of the island core coupons read by the table: on each side the unit, the split, the strip, the leaf and
the closure of every chart of the side. -/
def coreKinds : List CoreKind :=
  [false, true].flatMap fun s => [.cu s, .dp s, .sl s, .dl s] ++ (T.charts s).map (.cl s)

/-- The labels of the island core coupons read by the table, with their kinds. -/
def coreList : List (ℕ × CoreKind) :=
  (coreKinds T).map fun k => (coreLabel T lab k, k)

end Labels

/-- The kind of the first entry of a list at a label. -/
def coreKindAt : List (ℕ × CoreKind) → ℕ → Option CoreKind
  | [], _ => none
  | p :: ps, l => if p.1 = l then some p.2 else coreKindAt ps l

theorem coreKindAt_mem : ∀ {ps : List (ℕ × CoreKind)} {l : ℕ} {k : CoreKind}, coreKindAt ps l = some k → (l, k) ∈ ps
  | [], _, _, h => by simp [coreKindAt] at h
  | p :: ps, l, k, h => by
      unfold coreKindAt at h
      split_ifs at h with hp
      · cases h
        rw [← hp]
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (coreKindAt_mem h)

theorem coreKindAt_of_mem : ∀ {ps : List (ℕ × CoreKind)}, (ps.map Prod.fst).Nodup → ∀ {l : ℕ} {k : CoreKind},
    (l, k) ∈ ps → coreKindAt ps l = some k
  | [], _, _, _, h => by simp at h
  | p :: ps, hnd, l, k, h => by
      rw [List.map_cons, List.nodup_cons] at hnd
      unfold coreKindAt
      rcases List.mem_cons.mp h with h | h
      · subst h
        simp
      · have hne : p.1 ≠ l := fun e => hnd.1 (e ▸ List.mem_map_of_mem h)
        simp only [hne, ↓reduceIte]
        exact coreKindAt_of_mem hnd.2 h

section Labels

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (lab : IslandShape → ℕ)

/-- **The kind of a label of the route** (Lemma 14.37): the kind of the island core coupon with this label. -/
def routeCoreOf : ℕ → Option CoreKind := coreKindAt (coreList T lab)

variable {T lab}

theorem routeCoreOf_mem {l : ℕ} {k : CoreKind} (h : routeCoreOf T lab l = some k) :
    l = coreLabel T lab k ∧ k ∈ coreKinds T := by
  have hm := coreKindAt_mem h
  unfold coreList at hm
  obtain ⟨k', hk', e⟩ := List.mem_map.mp hm
  simp only [Prod.mk.injEq] at e
  rw [← e.1, e.2]
  exact ⟨rfl, e.2 ▸ hk'⟩

theorem routeCoreOf_label {l : ℕ} {k : CoreKind} (h : routeCoreOf T lab l = some k) : l = coreLabel T lab k :=
  (routeCoreOf_mem h).1

theorem routeCoreOf_coreLabel (hnd : ((coreList T lab).map Prod.fst).Nodup) {k : CoreKind}
    (hk : k ∈ coreKinds T) : routeCoreOf T lab (coreLabel T lab k) = some k :=
  coreKindAt_of_mem hnd (List.mem_map.mpr ⟨k, hk, rfl⟩)

end Labels

/-! ## The table -/

variable {L : ExactFieldPresentation} [StarRing L.K] {T : ReplayTable L.K} {κ : RouteKeyData (K := L.K)}
  {dimOf : ℕ → ℕ}

namespace RouteCoupons

variable {C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} (H : RouteCoupons κ (T := T) C)
  (f : ℂ → L.K) (conj : L.K →+* L.K) (nodup : κ.names.Nodup)
  (chartAt : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)))
  (slAt : ∀ (s : Bool) (Y : Word), Option (OExpr (C.datum f conj).signature
    ((enlargedLegWord (T.L.strand s)).map C.lo)
    ((Y ++ (enlargedLegWord (T.L.strand s) ++ WordNode.dualWord Y)).map C.lo)))
  (dlAt : ∀ (s : Bool) (Z : Word), Option (OExpr (C.datum f conj).signature
    (([(T.L.strand s, true)] ++ (Z ++ [(T.L.strand s, false)])).map C.lo) (Z.map C.lo)))
  (clAt : Bool → ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)))

/-- The far word of an enlarged strip read off its output word `Y ++ (leg ++ Yᵛ)`. -/
def farWordOf (v : Word) : Word := v.take ((v.length - 3) / 2)

/-- **The entry of an island core coupon at its shape** (Lemma 14.37): the unit and the split of the enlarged COPY,
the strip, the leaf and the closure by their given entries; `none` off the shapes. -/
def coreAt : CoreKind → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo))
  | .cu s, u, v =>
      if h : u = [(T.L.strand s, true), (T.L.strand s, false)] ∧ v = enlargedLegWord (T.L.strand s) then
        if hj : nameLetterOf (κ := κ) (C.lo (T.L.strand s, true)) ∈ κ.railLetters ∧
            (nameLetterOf (κ := κ) (C.lo (T.L.strand s, true))).1 = T.L.strand s then
          some (castSource (by rw [h.1]) (castTarget (by rw [h.2]) (H.cuEntry f conj nodup (T.L.strand s) hj)))
        else none
      else none
  | .dp s, u, v =>
      if h : u = enlargedLegWord (T.L.strand s) ∧
          v = enlargedLegWord (T.L.strand s) ++ enlargedLegWord (T.L.strand s) then
        if hj : nameLetterOf (κ := κ) (C.lo (T.L.strand s, true)) ∈ κ.railLetters ∧
            (nameLetterOf (κ := κ) (C.lo (T.L.strand s, true))).1 = T.L.strand s then
          some (castSource (by rw [h.1]) (castTarget (by rw [h.2]) (H.dpEntry f conj nodup (T.L.strand s) hj)))
        else none
      else none
  | .cl s ch, u, v => clAt s ch u v
  | .sl s, u, v =>
      if h : u = enlargedLegWord (T.L.strand s) ∧
          v = farWordOf v ++ (enlargedLegWord (T.L.strand s) ++ WordNode.dualWord (farWordOf v)) then
        (slAt s (farWordOf v)).map fun e => castSource (by rw [h.1]) (castTarget (by rw [← h.2]) e)
      else none
  | .dl s, u, v =>
      if h : u = [(T.L.strand s, true)] ++ (v ++ [(T.L.strand s, false)]) then
        (dlAt s v).map fun e => castSource (by rw [h]) e
      else none

variable (rail : Letter → Bool) (transportLabel : ℕ)
  (stripAt : Bool → (u v : Word) →
    Option (SymPlGH.Evaluation.Odd.Record.Expr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)))
  (coreOf : ℕ → Option CoreKind)

/-- **The table of the route with the island cores** (Lemmas 14.34 and 14.37): a label of an island core coupon is
read by the entry of its kind, every other label by the table with the charts. -/
def routeCoreTable (l : ℕ) (u v : Word) : Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)) :=
  match coreOf l with
  | some k => H.coreAt f conj nodup slAt dlAt clAt k u v
  | none => H.routeChartTable f conj nodup rail transportLabel stripAt chartAt l u v

theorem routeCoreTable_of_none {l : ℕ} (h : coreOf l = none) (u v : Word) :
    H.routeCoreTable f conj nodup chartAt slAt dlAt clAt rail transportLabel stripAt coreOf l u v =
      H.routeChartTable f conj nodup rail transportLabel stripAt chartAt l u v := by
  simp [routeCoreTable, h]

theorem routeCoreTable_of_some {l : ℕ} {k : CoreKind} (h : coreOf l = some k) (u v : Word) :
    H.routeCoreTable f conj nodup chartAt slAt dlAt clAt rail transportLabel stripAt coreOf l u v =
      H.coreAt f conj nodup slAt dlAt clAt k u v := by
  simp [routeCoreTable, h]

/-! ## The closure entries -/

/-- **The closure entries of the route** (Lemma 14.37): at a closure type of the label of the closure of a chart on a
side, with output the two rails `[Aᵛ, A]` of the side, the coupon of the catalogue at that type; `none` at other
words. -/
def clAtOf (lab : IslandShape → ℕ) (s : Bool) (ch : ℕ) (u v : Word) :
    Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)) :=
  if h : CouponKey.occ (lab (.cl (T.L.strand s) 0 ch)) u v ∈ κ.keys (T := T) ∧
      v = [(T.L.strand s, true), (T.L.strand s, false)] then
    some (castTarget (v' := v.map C.lo) (H.idx_output (f := f) (conj := conj) _ h.1)
      (castSource (u' := u.map C.lo) (H.idx_input (f := f) (conj := conj) _ h.1)
        (SymPlGH.Evaluation.Odd.Record.Expr.coupon (C.tableCoupon f conj (H.idx _ h.1)))))
  else none

variable {f conj} in
/-- A closure entry has the two rails of its side as output. -/
theorem clAtOf_target {lab : IslandShape → ℕ} {s : Bool} {ch : ℕ} {u v : Word}
    {e : OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)} (he : H.clAtOf f conj lab s ch u v = some e) :
    v = [(T.L.strand s, true), (T.L.strand s, false)] := by
  unfold clAtOf at he
  split_ifs at he with h
  exact h.2

variable {f conj} in
/-- **The closure entries represent the coupons of the table at their labels** (Lemmas 14.34 and 14.37). -/
theorem clAtOf_mapRep (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z) (lab : IslandShape → ℕ) :
    ∀ s ch u v e, H.clAtOf f conj lab s ch u v = some e → MapRep (C.datum f conj).letterDim
      (C.datum f conj).signatureMat e (T.alphabet.coupon (lab (.cl (T.L.strand s) 0 ch)) u v) := by
  intro s ch u v e he
  unfold clAtOf at he
  split_ifs at he with h
  cases he
  exact (mapRep_castTarget _ _ _).mpr ((mapRep_castSource _ _ _).mpr (H.mapRep_idx hf _ h.1))

variable {f conj} in
/-- **A closure entry has no reader slot** (Lemma 14.37: the closure is one bounded local map): it is one coupon of
the catalogue, read by no reader layer, so it has no turn slot. -/
theorem readSlots_clAtOf {lab : IslandShape → ℕ} {s : Bool} {ch : ℕ} {u v : Word}
    {e : OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)} (he : H.clAtOf f conj lab s ch u v = some e) :
    readSlots e = [] := by
  unfold clAtOf at he
  split_ifs at he with h
  cases he
  exact (readSlots_castTarget _ _).trans ((readSlots_castSource _ _).trans rfl)

/-! ## The entries of the core coupons -/

variable {f conj nodup chartAt slAt dlAt clAt}

/-- **The entries of the island core coupons represent the coupons of the table** (Lemma 14.37): under the laws of
the unit and the split, with labels blind to the words of the strips and the leaves, with strip and leaf entries
representing their coupons. -/
theorem coreAt_mapRep (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z) {lab : IslandShape → ℕ}
    (hcu : ∀ s, T.EnlargedUnitLaw lab s) (hdp : ∀ s, T.EnlargedSplitLaw lab s)
    (hsl0 : ∀ a Y, lab (.sl a Y) = lab (.sl a [])) (hdl0 : ∀ a Z, lab (.dl a Z) = lab (.dl a []))
    (slRep : ∀ s Y e, slAt s Y = some e → MapRep (C.datum f conj).letterDim (C.datum f conj).signatureMat e
      (T.alphabet.coupon (lab (.sl (T.L.strand s) Y)) (enlargedLegWord (T.L.strand s))
        (Y ++ (enlargedLegWord (T.L.strand s) ++ WordNode.dualWord Y))))
    (dlRep : ∀ s Z e, dlAt s Z = some e → MapRep (C.datum f conj).letterDim (C.datum f conj).signatureMat e
      (T.alphabet.coupon (lab (.dl (T.L.strand s) Z)) ([(T.L.strand s, true)] ++ (Z ++ [(T.L.strand s, false)])) Z))
    (clRep : ∀ s ch u v e, clAt s ch u v = some e → MapRep (C.datum f conj).letterDim (C.datum f conj).signatureMat e
      (T.alphabet.coupon (lab (.cl (T.L.strand s) 0 ch)) u v))
    (k : CoreKind) (u v : Word)
    (e : OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo))
    (he : H.coreAt f conj nodup slAt dlAt clAt k u v = some e) :
    MapRep (C.datum f conj).letterDim (C.datum f conj).signatureMat e (T.alphabet.coupon (coreLabel T lab k) u v) := by
  cases k with
  | cu s =>
      simp only [coreAt] at he
      split_ifs at he with h hj
      cases he
      obtain ⟨rfl, rfl⟩ := h
      rw [mapRep_castSource, mapRep_castTarget]
      exact H.mapRep_cuEntry hf (hcu s) hj
  | dp s =>
      simp only [coreAt] at he
      split_ifs at he with h hj
      cases he
      obtain ⟨rfl, rfl⟩ := h
      rw [mapRep_castSource, mapRep_castTarget]
      exact H.mapRep_dpEntry hf (hdp s) hj
  | cl s ch => exact clRep s ch u v e he
  | sl s =>
      simp only [coreAt] at he
      by_cases h : u = enlargedLegWord (T.L.strand s) ∧
          v = farWordOf v ++ (enlargedLegWord (T.L.strand s) ++ WordNode.dualWord (farWordOf v))
      · rw [dite_eq_left h] at he
        obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.mp he
        rw [mapRep_castSource, mapRep_castTarget]
        refine (slRep s _ e' he').congr fun y x => ?_
        simp only [coreLabel]
        rw [hsl0, h.1]
        exact (congrArg (fun w => T.alphabet.coupon (lab (.sl (T.L.strand s) [])) (enlargedLegWord (T.L.strand s)) w
          _ _) h.2).symm
      · rw [dite_eq_right h] at he
        cases he
  | dl s =>
      simp only [coreAt] at he
      by_cases h : u = [(T.L.strand s, true)] ++ (v ++ [(T.L.strand s, false)])
      · rw [dite_eq_left h] at he
        obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.mp he
        subst h
        rw [mapRep_castSource]
        refine (dlRep s _ e' he').congr fun y x => ?_
        simp only [coreLabel]
        rw [hdl0]
      · rw [dite_eq_right h] at he
        cases he

/-! ## The forcing of the core entries -/

/-! ## The table at every label -/

/-- **The core entries of the table represent the coupons of the table** (Lemma 14.37) at the labels of the island
core coupons read by the table. -/
theorem routeCoreTable_core_mapRep (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
    {lab : IslandShape → ℕ} (hlab : ∀ l k, coreOf l = some k → l = coreLabel T lab k)
    (hcu : ∀ s, T.EnlargedUnitLaw lab s) (hdp : ∀ s, T.EnlargedSplitLaw lab s)
    (hsl0 : ∀ a Y, lab (.sl a Y) = lab (.sl a [])) (hdl0 : ∀ a Z, lab (.dl a Z) = lab (.dl a []))
    (slRep : ∀ s Y e, slAt s Y = some e → MapRep (C.datum f conj).letterDim (C.datum f conj).signatureMat e
      (T.alphabet.coupon (lab (.sl (T.L.strand s) Y)) (enlargedLegWord (T.L.strand s))
        (Y ++ (enlargedLegWord (T.L.strand s) ++ WordNode.dualWord Y))))
    (dlRep : ∀ s Z e, dlAt s Z = some e → MapRep (C.datum f conj).letterDim (C.datum f conj).signatureMat e
      (T.alphabet.coupon (lab (.dl (T.L.strand s) Z)) ([(T.L.strand s, true)] ++ (Z ++ [(T.L.strand s, false)])) Z))
    (clRep : ∀ s ch u v e, clAt s ch u v = some e → MapRep (C.datum f conj).letterDim (C.datum f conj).signatureMat e
      (T.alphabet.coupon (lab (.cl (T.L.strand s) 0 ch)) u v))
    {l : ℕ} {k : CoreKind} (hk : coreOf l = some k) (u v : Word)
    (e : OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo))
    (he : H.routeCoreTable f conj nodup chartAt slAt dlAt clAt rail transportLabel stripAt coreOf l u v = some e) :
    MapRep (C.datum f conj).letterDim (C.datum f conj).signatureMat e (T.alphabet.coupon l u v) := by
  rw [H.routeCoreTable_of_some f conj nodup chartAt slAt dlAt clAt rail transportLabel stripAt coreOf hk] at he
  rw [hlab l k hk]
  exact H.coreAt_mapRep hf hcu hdp hsl0 hdl0 slRep dlRep clRep k u v e he

/-- **The transport entries of the table with the island cores are the transport reads** (Lemma 14.37), when
the transport label is no chart and no core label. -/
theorem routeCoreTable_transportTable (tNot : ∀ s, transportLabel ∉ T.charts s) (hco : coreOf transportLabel = none) :
    TransportTableRead (C.routeExpansion f conj rail
        (H.routeCoreTable f conj nodup chartAt slAt dlAt clAt rail transportLabel stripAt coreOf))
      (fun N => C.lo (N, false)) (routeTr κ) (H.tp f conj) (H.tp_input f conj) (H.tp_output f conj) transportLabel := by
  intro u v e he
  change H.routeCoreTable f conj nodup chartAt slAt dlAt clAt rail transportLabel stripAt coreOf transportLabel u v =
    some e at he
  rw [H.routeCoreTable_of_none f conj nodup chartAt slAt dlAt clAt rail transportLabel stripAt coreOf hco] at he
  exact H.routeChartTable_transportTable f conj nodup rail transportLabel stripAt chartAt tNot u v e he

end RouteCoupons

/-! ## The labels of list `1` -/

/-- **The labels of list `1` of the route with the island cores** (Lemma 14.34): those of the route and the labels of
the island core coupons read by the table (the unit, the split, the strip, the leaf and the closures). -/
def routeCoreListOne (T : ReplayTable L.K) (transportLabel : ℕ) (lab : IslandShape → ℕ) : List ℕ :=
  routeListOne T transportLabel ++ (coreList T lab).map Prod.fst

namespace RouteCoupons

variable {C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} (H : RouteCoupons κ (T := T) C)
  (f : ℂ → L.K) (conj : L.K →+* L.K)

/-- **The node tables of the route with the island cores** (Lemmas 14.34 and 14.37): those of the catalogue, list
`1` at the labels of the route and of the island core coupons, the fresh outputs those of the route over the kinds
of the island core coupons (`routeCoreOf`), the decoders at the decoder labels of the two islands, and a transport
read at its old current (`routeInFlags`). -/
def routeCoreNodeTables (transportLabel : ℕ) (lab : IslandShape → ℕ) : NodeTables (C.datum f conj).signature :=
  { NodeTables.withDecoders
      (catalogueTables (routeCatalogue κ (T := T))
        (C.catIdx (f := f) (conj := conj) (routeCatalogue κ (T := T)) H.coupons)
        (routeCoreListOne T transportLabel lab) C.lo
        (routeFreshFlags transportLabel (routeCoreOf T lab) (routeChartL T)))
      (T.decoders false ++ T.decoders true) with
    inFlags := routeInFlags transportLabel }

/-- **The node tables of the route with the island cores read a transport at its old current.** -/
theorem routeCoreNodeTables_inFlags (transportLabel : ℕ) (lab : IslandShape → ℕ) :
    (H.routeCoreNodeTables f conj transportLabel lab).inFlags = routeInFlags transportLabel := rfl

theorem routeCoreNodeTables_listOne (transportLabel : ℕ) (lab : IslandShape → ℕ) (l : ℕ) :
    (H.routeCoreNodeTables f conj transportLabel lab).listOne l =
      decide (l ∈ routeCoreListOne T transportLabel lab) := rfl

/-- **The decoders of the route with the island cores are the decoder labels of the islands** (Lemma 14.37). -/
theorem routeCoreNodeTables_decoder (transportLabel : ℕ) (lab : IslandShape → ℕ) (l : ℕ) :
    (H.routeCoreNodeTables f conj transportLabel lab).decoder l = decide (l ∈ T.decoders false ++ T.decoders true) :=
  rfl

/-- **A decoder of an island at its words** (Lemma 14.37): a decoder label of one of the islands, not of list `1`,
whose occurrence is the datum coupon of its words, at a target written as the concatenation of a word with a word of
one letter, the last output letter of the occurrence. -/
def IslandDecOK (transportLabel : ℕ) (lab : IslandShape → ℕ) (ws : WordProgram) (ra : ℕ → ℕ) (d s t : ℕ) : Prop :=
  d ∈ T.decoders false ++ T.decoders true ∧ (H.routeCoreNodeTables f conj transportLabel lab).listOne d = false ∧
    ∃ k c r x, (H.routeCoreNodeTables f conj transportLabel lab).occOf d (ws.word (ra s)) (ws.word (ra t)) = some k ∧
      ws.getD (ra t) .empty = .cat c r ∧ c < ra t ∧ r < ra t ∧ (ws.word r).map C.lo = [x] ∧
      ((C.datum f conj).signature.output k).getLast? = some x

/-- **The decoders of the islands are read beside the identities of their legs** (Lemma 14.37) over the node tables
with the island cores: the hypothesis `hdec` of the island forms (`enlargedC_translate`, `islandCoreC_translate`). -/
theorem islandDec_routeCore (transportLabel : ℕ) (lab : IslandShape → ℕ) (ws : WordProgram) (ra : ℕ → ℕ) :
    ∀ d s t, H.IslandDecOK f conj transportLabel lab ws ra d s t →
      ∃ k r, couponExpr (H.routeCoreNodeTables f conj transportLabel lab) ws d (ra s) (ra t) = decoderExpr k r := by
  rintro d s t ⟨hd, hL, k, c, r, x, hk, ht, hc, hr, hx, hlast⟩
  exact ⟨k, r, couponExpr_decoder_of_cat hL hk (by rw [routeCoreNodeTables_decoder]; exact decide_eq_true hd) ht hc
    hr hx hlast⟩

/-- **The island core coupons read by the table are of list `1`** (Lemma 14.37: they belong to the island
coefficient). -/
theorem routeCoreNodeTables_listOne_core (transportLabel : ℕ) (lab : IslandShape → ℕ) {k : CoreKind}
    (hk : k ∈ coreKinds T) : (H.routeCoreNodeTables f conj transportLabel lab).listOne (coreLabel T lab k) = true := by
  rw [routeCoreNodeTables_listOne, decide_eq_true_iff]
  exact List.mem_append_right _ (List.mem_map.mpr ⟨(coreLabel T lab k, k), List.mem_map.mpr ⟨k, hk, rfl⟩, rfl⟩)

end RouteCoupons

end SymPlGH.Record.Direct
