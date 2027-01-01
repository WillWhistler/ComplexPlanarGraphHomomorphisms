module

public import SymPlGH.Even.Direct.OrbitKeysBudget

/-!
# The straight-line program of the keys of a state

Lemma 14.34 (the recipe words are references to
earlier words, of polynomial size).

The nodes of the state are written node by node of the state (`vertStep`, `keyWord`): from the sources, every owner
writes the nodes of its cut band system, its intervals of copies and the roots of its words, and every node of the state
moves the start of its port places by its ports. The roots of every recipe word of an owner then read the keys of its
letters, every interval of copies lies in a recipe word of an owner with its letters keyed by their own copies, and the
roots are in the order of the recipe words (`keyWord_ok`: `KeySLPOK` for the keys `termKey`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.OrbitKeys

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct SymPlGH.Algorithm.Bands SymPlGH.Record.Direct.KeyRuns

variable {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {p : MacroState}

/-- The state of the writing of the keys of a state: nodes, intervals of copies, roots, start of the port places. -/
abbrev WSt := List KNode × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ) × ℕ

/-- **One node of the state**: an owner writes its nodes, intervals of copies and roots; every node moves the start of
the port places by its ports. -/
def vertStep (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (TP : TablePieces listOne tsrc) (p : MacroState)
    (acc : WSt) (v : MacroVertex) : WSt :=
  match v.1 with
  | .inl _ => (acc.1, acc.2.1, acc.2.2.1, acc.2.2.2 + (portSegsZero p v).length)
  | .inr r =>
      ((ownerNodes listOne tsrc TP p acc.2.2.2 r acc.1 acc.2.1).1,
        (ownerNodes listOne tsrc TP p acc.2.2.2 r acc.1 acc.2.1).2.1,
        acc.2.2.1 ++ (ownerNodes listOne tsrc TP p acc.2.2.2 r acc.1 acc.2.1).2.2,
        acc.2.2.2 + (portSegsZero p v).length)

/-- The writing of the keys of all nodes of a state, from the sources. -/
def keyFold (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (TP : TablePieces listOne tsrc)
    (p : MacroState) : WSt :=
  p.1.2.2.foldl (vertStep listOne tsrc TP p) (sourceNodes, [], [], 0)

/-- **The straight-line program of the keys of the recipe words of a state** (Lemma 14.34). -/
def keyWord (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (TP : TablePieces listOne tsrc)
    (p : MacroState) : KeySLP :=
  ((keyFold listOne tsrc TP p).1, (keyFold listOne tsrc TP p).2.1, (keyFold listOne tsrc TP p).2.2.1)

/-! ## The intervals of copies only grow -/

/-- The owner nodes extend the representatives. -/
theorem ownerNodes_reps_ext (TP : TablePieces listOne tsrc) (pb : ℕ) (r : SymPlGH.Record.Direct.Expr)
    (ns : List KNode) (reps : List (ℕ × ℕ × ℕ)) :
    ∃ e, (ownerNodes listOne tsrc TP p pb r ns reps).2.1 = reps ++ e :=
  recFold_reps_ext _ _ _

/-- The vertex step extends the representatives. -/
theorem vertStep_reps_ext (TP : TablePieces listOne tsrc) (acc : WSt) (v : MacroVertex) :
    ∃ e, (vertStep listOne tsrc TP p acc v).2.1 = acc.2.1 ++ e := by
  unfold vertStep
  cases v.1 with
  | inl _ => exact ⟨[], by simp⟩
  | inr r => exact ownerNodes_reps_ext TP _ r _ _

/-- Folding the vertex step extends the representatives. -/
theorem foldl_vertStep_reps_ext (TP : TablePieces listOne tsrc) : ∀ (vs : List MacroVertex) (acc : WSt),
    ∃ e, (vs.foldl (vertStep listOne tsrc TP p) acc).2.1 = acc.2.1 ++ e
  | [], acc => ⟨[], by simp⟩
  | v :: vs, acc => by
      obtain ⟨e1, h1⟩ := vertStep_reps_ext (p := p) TP acc v
      obtain ⟨e2, h2⟩ := foldl_vertStep_reps_ext TP vs (vertStep listOne tsrc TP p acc v)
      exact ⟨e1 ++ e2, by rw [List.foldl_cons, h2, h1, List.append_assoc]⟩

/-! ## The port places of a node among the port places of the state -/

/-- **The port places of a node** follow the port places of the nodes before it. -/
theorem portKeysOf_offset {pre post : List MacroVertex} {v : MacroVertex} (hsplit : p.1.2.2 = pre ++ v :: post) :
    ∀ i < (portSegsZero p v).length, (portKeysOf p)[(pre.flatMap (portSegsZero p)).length + i]? =
      ((portSegsZero p v)[i]?).map fun s => (s.1, s.2.1) := by
  intro i hi
  unfold portKeysOf
  rw [hsplit, List.flatMap_append, List.flatMap_cons, List.getElem?_map, List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left, List.getElem?_append_left hi]

/-! ## The invariant of the writing -/

/-- **The invariant of the writing of the keys of a state**, after the nodes `pre`, for the final copies `Rk`: the
sources in place, the copies counted, the start of the port places after the ports of `pre`, the roots of the recipe
words of the owners of `pre` reading the keys of their letters, and the intervals of copies in recipe words of owners
of `pre`, their letters keyed by their own copies. -/
structure StInv (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (p : MacroState) (Rk : List (ℕ × Bool))
    (pre : List MacroVertex) (acc : WSt) : Prop where
  ports : PairOK (portKeysOf p) Rk acc.1 (0, 1) (portKeysOf p)
  repsSrc : PairOK (portKeysOf p) Rk acc.1 (2, 3) Rk
  count : (repKeys p acc.2.1).length = repLen acc.2.1
  pb : acc.2.2.2 = (pre.flatMap (portSegsZero p)).length
  addrs : acc.2.2.1.map Prod.fst = pre.flatMap ownerAddrs
  roots : ∀ wi ∈ acc.2.2.1, ∃ v ∈ pre, ∃ r, v.1 = .inr r ∧ wi.1 ∈ r.addresses ∧ wi.2 < acc.1.length ∧
    kw (portKeysOf p) Rk acc.1 wi.2 = (Expr.posWord p.1.1 wi.1).map (termKey listOne tsrc p v r)
  reps : ∀ iv ∈ acc.2.1, ∃ v ∈ pre, ∃ r, v.1 = .inr r ∧ iv.1 ∈ r.addresses ∧
    iv.2.1 + iv.2.2 ≤ (p.1.1.word iv.1).length ∧ ∀ i, iv.2.1 ≤ i → i < iv.2.1 + iv.2.2 →
      termKey listOne tsrc p v r (iv.1, i) = (chainOccs p iv.1).getD i (0, false)
  lnodup : (lettersOf acc.2.1).Nodup
  laddr : ∀ z ∈ lettersOf acc.2.1, z.1 ∈ pre.flatMap ownerAddrs

/-- The owner addresses of an owner vertex are the addresses of its recipe. -/
theorem ownerAddrs_inr {v : MacroVertex} {r : SymPlGH.Record.Direct.Expr} (h : v.1 = .inr r) :
    ownerAddrs v = r.addresses := by
  unfold ownerAddrs
  rw [h]

/-- A coupon vertex has no owner addresses. -/
theorem ownerAddrs_inl {v : MacroVertex} {l : ℕ} (h : v.1 = .inl l) : ownerAddrs v = [] := by
  unfold ownerAddrs
  rw [h]

/-- **One node of the state keeps the invariant.** -/
theorem vertStep_inv (TP : TablePieces listOne tsrc) (hF : SegFacts listOne tsrc p)
    (hown : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → r.CircleTyped p.1.1 listOne tsrc)
    {Rk : List (ℕ × Bool)} {pre post : List MacroVertex} {v : MacroVertex} (hsplit : p.1.2.2 = pre ++ v :: post)
    {acc : WSt} (hI : StInv listOne tsrc p Rk pre acc)
    (hRk : ∃ rest, Rk = repKeys p (vertStep listOne tsrc TP p acc v).2.1 ++ rest) :
    StInv listOne tsrc p Rk (pre ++ [v]) (vertStep listOne tsrc TP p acc v) := by
  have hv : v ∈ p.1.2.2 := by rw [hsplit]; simp
  have hpre : ∀ u ∈ pre, u ∈ pre ++ [v] := fun u hu => List.mem_append_left _ hu
  cases hv1 : v.1 with
  | inl l =>
      have hst : vertStep listOne tsrc TP p acc v =
          (acc.1, acc.2.1, acc.2.2.1, acc.2.2.2 + (portSegsZero p v).length) := by
        simp [vertStep, hv1]
      rw [hst]
      refine ⟨hI.ports, hI.repsSrc, hI.count, by simp [hI.pb], by simp [hI.addrs, ownerAddrs_inl hv1], ?_, ?_,
        hI.lnodup, fun z hz => by simpa using Or.inl (hI.laddr z hz)⟩
      · intro wi hwi
        obtain ⟨u, hu, r, h1, h2, h3, h4⟩ := hI.roots wi hwi
        exact ⟨u, hpre u hu, r, h1, h2, h3, h4⟩
      · intro iv hiv
        obtain ⟨u, hu, r, h1, h2, h3, h4⟩ := hI.reps iv hiv
        exact ⟨u, hpre u hu, r, h1, h2, h3, h4⟩
  | inr r =>
      have hct := hown v hv r hv1
      have hAddr : AddrsIn p.1.1 r := addresses_lt _ r (hF.wf.recipes v hv r hv1)
      have hrec : ∀ a ∈ r.addresses, a ∈ recipeAddrs p := by
        intro a ha
        unfold recipeAddrs
        rw [List.mem_dedup, List.mem_flatMap]
        exact ⟨v, hv, by rw [hv1]; exact ha⟩
      have hpb : ∀ i < (portSegsZero p v).length,
          (portKeysOf p)[acc.2.2.2 + i]? = ((portSegsZero p v)[i]?).map fun s => (s.1, s.2.1) := by
        rw [hI.pb]
        exact portKeysOf_offset hsplit
      have hst : vertStep listOne tsrc TP p acc v =
          ((ownerNodes listOne tsrc TP p acc.2.2.2 r acc.1 acc.2.1).1,
            (ownerNodes listOne tsrc TP p acc.2.2.2 r acc.1 acc.2.1).2.1,
            acc.2.2.1 ++ (ownerNodes listOne tsrc TP p acc.2.2.2 r acc.1 acc.2.1).2.2,
            acc.2.2.2 + (portSegsZero p v).length) := by
        simp [vertStep, hv1]
      rw [hst] at hRk ⊢
      obtain ⟨o1, ⟨e, he⟩, o3, o4, o5, o6⟩ :=
        ownerNodes_ok TP hF hv hv1 hAddr hct hrec hpb hI.ports hI.repsSrc hI.count hRk
      obtain ⟨ln, lz⟩ := ownerNodes_letters TP hF hv hv1 hAddr hct hrec hpb hI.ports hI.repsSrc hI.count hRk e he
      have hdis : ∀ a ∈ pre.flatMap ownerAddrs, a ∉ r.addresses := by
        intro a ha har
        have hnd : (p.1.2.2.flatMap ownerAddrs).Nodup := hF.nodup
        rw [hsplit, List.flatMap_append, List.flatMap_cons, List.nodup_append] at hnd
        exact hnd.2.2 a ha a (List.mem_append_left _ (by rw [ownerAddrs_inr hv1]; exact har)) rfl
      refine ⟨hI.ports.mono o1, hI.repsSrc.mono o1, o3, by simp [hI.pb], ?_, ?_, ?_, ?_, ?_⟩
      · simp [hI.addrs, o4, ownerAddrs_inr hv1]
      · intro wi hwi
        rcases List.mem_append.mp hwi with hw | hw
        · obtain ⟨u, hu, r', h1, h2, h3, h4⟩ := hI.roots wi hw
          obtain ⟨e, he⟩ := o1
          refine ⟨u, hpre u hu, r', h1, h2, by rw [he]; simp; omega, ?_⟩
          simp only
          rw [he, kw_append _ _ h3, h4]
        · obtain ⟨h3, h4⟩ := o5 wi hw
          exact ⟨v, by simp, r, hv1, by rw [← o4]; exact List.mem_map_of_mem hw, h3, h4⟩
      · intro iv hiv
        rcases o6 iv hiv with h | ⟨h1, h2, h3⟩
        · obtain ⟨u, hu, r', g1, g2, g3, g4⟩ := hI.reps iv h
          exact ⟨u, hpre u hu, r', g1, g2, g3, g4⟩
        · exact ⟨v, by simp, r, hv1, h1, h2, h3⟩
      · rw [he, lettersOf_append, List.nodup_append]
        refine ⟨hI.lnodup, ln, fun z hz z' hz' hzz => ?_⟩
        subst hzz
        exact hdis z.1 (hI.laddr z hz) (Expr.addr_of_mem_positions _ (lz z hz'))
      · intro z hz
        rw [he, lettersOf_append] at hz
        rcases List.mem_append.mp hz with hz | hz
        · simpa using Or.inl (hI.laddr z hz)
        · have := Expr.addr_of_mem_positions _ (lz z hz)
          simp [ownerAddrs_inr hv1, this]

/-- **The nodes of the state keep the invariant.** -/
theorem foldl_vertStep_inv (TP : TablePieces listOne tsrc) (hF : SegFacts listOne tsrc p)
    (hown : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → r.CircleTyped p.1.1 listOne tsrc)
    {Rk : List (ℕ × Bool)} : ∀ (vs pre : List MacroVertex) (acc : WSt), p.1.2.2 = pre ++ vs →
      StInv listOne tsrc p Rk pre acc →
      (∃ rest, Rk = repKeys p (vs.foldl (vertStep listOne tsrc TP p) acc).2.1 ++ rest) →
      StInv listOne tsrc p Rk (pre ++ vs) (vs.foldl (vertStep listOne tsrc TP p) acc)
  | [], pre, acc, _, hI, _ => by simpa using hI
  | v :: vs, pre, acc, hsplit, hI, hRk => by
      obtain ⟨e, he⟩ := foldl_vertStep_reps_ext (p := p) TP vs (vertStep listOne tsrc TP p acc v)
      have hRk1 : ∃ rest, Rk = repKeys p (vertStep listOne tsrc TP p acc v).2.1 ++ rest := by
        obtain ⟨rest, hrest⟩ := hRk
        refine ⟨repKeys p e ++ rest, ?_⟩
        rw [hrest, List.foldl_cons, he]
        simp [repKeys, List.flatMap_append]
      have hI1 := vertStep_inv TP hF hown hsplit hI hRk1
      have := foldl_vertStep_inv TP hF hown vs (pre ++ [v]) _ (by rw [hsplit]; simp) hI1 (by simpa using hRk)
      simpa using this

/-- A table with distinct keys looks a key up at its pair. -/
theorem lookup_of_mem : ∀ {l : List (ℕ × ℕ)}, (l.map Prod.fst).Nodup → ∀ {a b : ℕ}, (a, b) ∈ l → l.lookup a = some b
  | [], _, _, _, h => by simp at h
  | q :: l, hnd, a, b, h => by
      simp only [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp h with rfl | h
      · simp [List.lookup]
      · have hq : q.1 ≠ a := fun e => hnd.1 (e ▸ List.mem_map_of_mem (f := Prod.fst) h)
        have hq' : (a == q.1) = false := by simpa using fun e => hq e.symm
        rw [show (q :: l).lookup a = l.lookup a by
          obtain ⟨k, c⟩ := q
          simp only [List.lookup] at hq' ⊢
          rw [hq']]
        exact lookup_of_mem hnd.2 h

/-- **The owner of a recipe word is unique**, the recipe words of the owners being distinct. -/
theorem eq_of_mem_ownerAddrs : ∀ {vs : List MacroVertex}, (vs.flatMap ownerAddrs).Nodup →
    ∀ {u u' : MacroVertex}, u ∈ vs → u' ∈ vs → ∀ {w : ℕ}, w ∈ ownerAddrs u → w ∈ ownerAddrs u' → u = u'
  | [], _, _, _, hu, _, _, _, _ => by simp at hu
  | x :: vs, hnd, u, u', hu, hu', w, hw, hw' => by
      rw [List.flatMap_cons, List.nodup_append] at hnd
      obtain ⟨-, hnd2, hdis⟩ := hnd
      have hin : ∀ y ∈ vs, w ∈ ownerAddrs y → w ∉ ownerAddrs x := fun y hy hwy hwx =>
        hdis w hwx w (List.mem_flatMap.mpr ⟨y, hy, hwy⟩) rfl
      rcases List.mem_cons.mp hu with h1 | h1
      · rcases List.mem_cons.mp hu' with h2 | h2
        · rw [h1, h2]
        · subst h1
          exact absurd hw (hin u' h2 hw')
      · rcases List.mem_cons.mp hu' with h2 | h2
        · subst h2
          exact absurd hw' (hin u h1 hw)
        · exact eq_of_mem_ownerAddrs hnd2 h1 h2 hw hw'

/-- **The straight-line program of the keys of a state gives the keys of its recipe words** (Lemma 14.34): at a state
with the segment facts whose owners read addresses of the word program and are typed for their circles, the roots are
in the order of the recipe words, every interval of copies lies in a recipe word of an owner with its letters keyed by
their own copies, and the root of every recipe word of an owner reads the keys `termKey` of its letters. -/
theorem keyWord_ok (TP : TablePieces listOne tsrc) (hF : SegFacts listOne tsrc p)
    (hown : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → r.CircleTyped p.1.1 listOne tsrc) :
    KeySLPOK p (termKey listOne tsrc p) (keyWord listOne tsrc TP p) := by
  set Rk := repKeys p (keyFold listOne tsrc TP p).2.1 with hRkdef
  have h0 : StInv listOne tsrc p Rk [] (sourceNodes, [], [], 0) :=
    ⟨ports_ok, reps_ok, rfl, rfl, rfl, by simp, by simp, by simp [lettersOf], by simp [lettersOf]⟩
  have hI' := foldl_vertStep_inv TP hF hown p.1.2.2 [] _ (by simp) h0 ⟨[], by simp [hRkdef, keyFold]⟩
  simp only [List.nil_append] at hI'
  have hI : StInv listOne tsrc p Rk p.1.2.2 (keyFold listOne tsrc TP p) := hI'
  have hnd : (p.1.2.2.flatMap ownerAddrs).Nodup := hF.nodup
  have hrec : recipeAddrs p = p.1.2.2.flatMap ownerAddrs := by
    unfold recipeAddrs
    exact hnd.dedup
  refine ⟨?_, fun iv hiv => hI.reps iv hiv, ?_⟩
  · show (keyFold listOne tsrc TP p).2.2.1.map Prod.fst = recipeAddrs p
    rw [hI.addrs, hrec]
  · intro v hv e he w hw
    have hwmem : w ∈ (keyFold listOne tsrc TP p).2.2.1.map Prod.fst := by
      rw [hI.addrs]
      exact List.mem_flatMap.mpr ⟨v, hv, by rw [ownerAddrs_inr he]; exact hw⟩
    obtain ⟨wi, hwi, hwi1⟩ := List.mem_map.mp hwmem
    obtain ⟨v', hv', r', hr', hw', hi, hkw⟩ := hI.roots wi hwi
    have hwi' : (w, wi.2) ∈ (keyFold listOne tsrc TP p).2.2.1 := by
      rw [← hwi1]
      exact hwi
    have hroot : rootOf (keyWord listOne tsrc TP p) w = wi.2 := by
      show ((keyFold listOne tsrc TP p).2.2.1.lookup w).getD 0 = wi.2
      rw [lookup_of_mem (by rw [hI.addrs]; exact hnd) hwi', Option.getD_some]
    have hvv : v' = v := eq_of_mem_ownerAddrs hnd hv' hv (by rw [ownerAddrs_inr hr', hwi1] at *; exact hw')
      (by rw [ownerAddrs_inr he]; exact hw)
    subst hvv
    have hre : r' = e := by
      rw [hr'] at he
      exact Sum.inr.inj he
    subst hre
    show (slpReadsOf (portKeysOf p) Rk (keyFold listOne tsrc TP p).1).getD
      (rootOf (keyWord listOne tsrc TP p) w) [] = _
    rw [hroot, getD_slpReadsOf, hkw, hwi1]

/-- **The copies written by the straight-line program of the keys are at most the letters keyed by their own copies**
(Lemma 14.34): the intervals of copies have distinct letters, each keyed by its own copy. -/
theorem keyWord_budget (TP : TablePieces listOne tsrc) (hF : SegFacts listOne tsrc p)
    (hown : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → r.CircleTyped p.1.1 listOne tsrc) :
    ((keyWord listOne tsrc TP p).2.1.map fun r => r.2.2).sum ≤ (repLetters listOne tsrc p).length := by
  set Rk := repKeys p (keyFold listOne tsrc TP p).2.1 with hRkdef
  have h0 : StInv listOne tsrc p Rk [] (sourceNodes, [], [], 0) :=
    ⟨ports_ok, reps_ok, rfl, rfl, rfl, by simp, by simp, by simp [lettersOf], by simp [lettersOf]⟩
  have hI' := foldl_vertStep_inv TP hF hown p.1.2.2 [] _ (by simp) h0 ⟨[], by simp [hRkdef, keyFold]⟩
  simp only [List.nil_append] at hI'
  have hI : StInv listOne tsrc p Rk p.1.2.2 (keyFold listOne tsrc TP p) := hI'
  show ((keyFold listOne tsrc TP p).2.1.map fun r => r.2.2).sum ≤ _
  rw [← length_lettersOf]
  refine (hI.lnodup.subperm fun z hz => ?_).length_le
  obtain ⟨iv, hiv, hz'⟩ := List.mem_flatMap.mp hz
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hz'
  have hj' : j < iv.2.2 := List.mem_range.mp hj
  obtain ⟨v, hv, r, hrv, ha, hfit, hkey⟩ := hI.reps iv hiv
  unfold repLetters
  refine List.mem_flatMap.mpr ⟨v, hv, ?_⟩
  simp only [hrv]
  refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨iv.1, ha, (Expr.mem_posWord _).mpr ⟨rfl, by omega⟩⟩, ?_⟩
  rw [hkey (iv.2.1 + j) (by omega) (by omega)]
  simp

end SymPlGH.Record.Direct.OrbitKeys
