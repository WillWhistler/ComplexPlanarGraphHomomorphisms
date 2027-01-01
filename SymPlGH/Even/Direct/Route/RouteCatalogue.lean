module

public import SymPlGH.Even.Direct.DatumCatalogue
public import SymPlGH.Even.Direct.Compile.CompileRecipes
public import SymPlGH.Even.Direct.Regions

/-!
# The catalogue of the coupons of the even route from the replay table

Theorem 14.1 (the value of a replay state is read from a table fixed
with the datum), Lemma 14.34 (an occurrence of kind F is a datum coupon), Lemma 14.37 (the rail
passages, COPY of the rails), Lemma 14.13 (the letter transports).

The coupons of the datum of the route are the keys of one finite catalogue (`routeCatalogue`):

* the occurrences `occ l u v` of the labels that are no list-`1` labels, at their listed types: an old label at
  its own type `couponType l` (the table entry of an old coupon vanishes off it), any other label (a decoder at its
  input words, a corner) at the types `extraTypes l`;
* the passages of the rails through the letters of the names, from the left (`rail s x`) and, for the dual
  rail, from the right (`rot s z`), COPY of the rail letters (`one a`, `dup a b` with `a`, `b` on one strand; a COPY
  is of one physical strand, and at an old letter the unit state would be the all-ones vector of its coordinates, not
  an actual coupon), and the letter transports `trans x M` of the currents `M` among the names.

A replay state has **typed occurrences** (`MacroState.TypedOccurrences`) when every coupon node and every coupon
of an owner recipe whose label is not of list `1` sits at a listed type of its label. On such states the
occurrences are keys of the catalogue (`mem_routeKeys_of_typed`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH

/-! ## Typed occurrences of a replay state -/

/-- The coupons of a drawing with their types: a coupon node is a state on the concatenation of its ports, a coupon
of an owner recipe goes from the word at its source address to the word at its target address. -/
def macroTypedCoupons (m : Macro) : List (ℕ × (Word × Word)) :=
  m.2.2.flatMap fun v =>
    match v.1 with
    | .inl label => [(label, ([], v.2.flatMap (portWord (macroWord m))))]
    | .inr recipe => (recipeTriples recipe).map fun c => (c.1, (m.1.word c.2.1, m.1.word c.2.2))

/-- **Typed occurrences** (for Lemma 14.13): every coupon of the drawing whose label is not of list `1` sits at
one of the listed types of its label. -/
def MacroState.TypedOccurrences (listOne : ℕ → Bool) (types : ℕ → List (Word × Word)) (m : MacroState) : Prop :=
  ∀ c ∈ macroTypedCoupons m.1, listOne c.1 = false → c.2 ∈ types c.1

/-- A coupon node gives a typed coupon of the drawing. -/
theorem mem_macroTypedCoupons_node {m : Macro} {v : MacroVertex} (hv : v ∈ m.2.2) {l : ℕ} (hl : v.1 = .inl l) :
    (l, (([] : Word), v.2.flatMap (portWord (macroWord m)))) ∈ macroTypedCoupons m := by
  unfold macroTypedCoupons
  refine List.mem_flatMap.mpr ⟨v, hv, ?_⟩
  rw [hl]
  exact List.mem_singleton_self _

/-- A triple of an owner gives a typed coupon of the drawing. -/
theorem mem_macroTypedCoupons_recipe {m : Macro} {v : MacroVertex} (hv : v ∈ m.2.2) {recipe : Expr}
    (hr : v.1 = .inr recipe) {c : ℕ × ℕ × ℕ} (hc : c ∈ recipeTriples recipe) :
    (c.1, (m.1.word c.2.1, m.1.word c.2.2)) ∈ macroTypedCoupons m := by
  unfold macroTypedCoupons
  refine List.mem_flatMap.mpr ⟨v, hv, ?_⟩
  rw [hr]
  exact List.mem_map.mpr ⟨c, hc, rfl⟩

/-! ## The catalogue -/

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The letters of the names, in both orientations. -/
def nameLetters (names : List ℕ) : List Letter := names.flatMap fun n => [(n, false), (n, true)]

/-- A letter is a name letter exactly when its name is listed. -/
theorem mem_nameLetters {names : List ℕ} {x : Letter} : x ∈ nameLetters names ↔ x.1 ∈ names := by
  unfold nameLetters
  constructor
  · intro h
    obtain ⟨n, hn, hx⟩ := List.mem_flatMap.mp h
    rcases List.mem_pair.mp hx with rfl | rfl <;> exact hn
  · intro h
    refine List.mem_flatMap.mpr ⟨x.1, h, ?_⟩
    obtain ⟨n, o⟩ := x
    cases o <;> simp

/-- **The listed types of a label** (Theorem 14.1): the own type of an old label, the extra types of any other. -/
def routeTypes (couponType : ℕ → Word × Word) (extraTypes : ℕ → List (Word × Word)) (l : ℕ) : List (Word × Word) :=
  if l ∈ T.oldLabels then [couponType l] else extraTypes l

/-- The data of the route catalogue beyond the table: the own types of the old labels, the further occurrence
labels with their types, the names, the letters of the physical strands (the rail letters, at which COPY is a
coupon), the true transport of a current through a letter, the entries of the letter
transports, the words and entries of the passages of the dual rails from the right, and the currents of the
transports. -/
structure RouteKeyData where
  couponType : ℕ → Word × Word
  extraLabels : List ℕ
  extraTypes : ℕ → List (Word × Word)
  names : List ℕ
  railLetters : List Letter
  tr : Letter → ℕ → ℕ
  transE : Letter → ℕ → List ℕ → List ℕ → K
  rotW : Bool → Letter → Word × Word
  rotE : Bool → Letter → List ℕ → List ℕ → K
  /-- The currents of the transports (Lemmas 14.13 and 14.24: a transport carries a saturated
  current, a member of a bank;
  a transport key whose second key is no current carries the zero tensor and is discarded). -/
  isCurrent : ℕ → Bool := fun _ => true

/-- **The guard of the transports at the currents** (for Lemma 14.13): a letter is excluded as a running current
when it is a rail letter or its name is no current. -/
def RouteKeyData.transportRail (κ : RouteKeyData (K := K)) (rail : Letter → Bool) (a : Letter) : Bool :=
  rail a || !κ.isCurrent a.1

omit [Field K] [StarRing K] in
/-- A running current off the guard of the transports is off the rails. -/
theorem RouteKeyData.rail_eq_false_of_transportRail {κ : RouteKeyData (K := K)} {rail : Letter → Bool} {a : Letter}
    (h : κ.transportRail rail a = false) : rail a = false :=
  (Bool.or_eq_false_iff.mp h).1

omit [Field K] [StarRing K] in
/-- A running current off the guard of the transports is a current. -/
theorem RouteKeyData.isCurrent_of_transportRail {κ : RouteKeyData (K := K)} {rail : Letter → Bool} {a : Letter}
    (h : κ.transportRail rail a = false) : κ.isCurrent a.1 = true := by
  have h2 := (Bool.or_eq_false_iff.mp h).2
  simpa using h2

omit [Field K] [StarRing K] in
/-- A current off the rails is off the guard of the transports. -/
theorem RouteKeyData.transportRail_eq_false {κ : RouteKeyData (K := K)} {rail : Letter → Bool} {a : Letter}
    (hr : rail a = false) (hc : κ.isCurrent a.1 = true) : κ.transportRail rail a = false := by
  simp [RouteKeyData.transportRail, hr, hc]

variable {T} (κ : RouteKeyData (K := K))

/-- The occurrence keys of the catalogue. -/
def RouteKeyData.occKeys : List CouponKey :=
  (T.oldLabels ++ κ.extraLabels).flatMap fun l =>
    (routeTypes T κ.couponType κ.extraTypes l).map fun t => CouponKey.occ l t.1 t.2

/-- **The keys of the route catalogue**. -/
def RouteKeyData.keys : List CouponKey :=
  κ.occKeys (T := T) ++
    ([false, true].flatMap fun s => (nameLetters κ.names).map fun x => CouponKey.rail s x) ++
    ([false, true].flatMap fun s => (nameLetters κ.names).map fun z => CouponKey.rot s z) ++
    κ.railLetters.map CouponKey.one ++
    (κ.railLetters.flatMap fun a => (κ.railLetters.filter fun b => b.1 = a.1).map fun b => CouponKey.dup a b) ++
    ((nameLetters κ.names).flatMap fun x => κ.names.map fun M => CouponKey.trans x M)

/-- **The words of the keys**: an occurrence between its words, the rail of the shore `s` passing `x` from the
left (`[A_s, x] → [x, A_s]`), the dual rail from the right (`rotW`), the unit state and the duplication of COPY,
the transport of the current `M` through `x` (`[x, M] → [tr x M, x]`). -/
def RouteKeyData.words : CouponKey → Word × Word
  | .occ _ u v => (u, v)
  | .rail s x => ([(T.L.strand s, false), x], [x, (T.L.strand s, false)])
  | .rot s z => κ.rotW s z
  | .one a => ([], [a])
  | .dup a b => ([a], [a, b])
  | .trans x M => ([x, (M, false)], [(κ.tr x M, false), x])

/-- **The entries of the keys**: an occurrence has the entries of its table coupon; the rail passage at the output
`(a', j)` and the input `(i, a)` the strand block `h^x_(j i)(a', a)`; COPY the entry `1` on equal legs. -/
def RouteKeyData.table : CouponKey → List ℕ → List ℕ → K
  | .occ l u v => T.alphabet.coupon l u v
  | .rail s x => fun o i => T.pass s x (o.getD 1 0) (i.headD 0) (o.headD 0) (i.getD 1 0)
  | .rot s z => κ.rotE s z
  | .one _ => fun _ _ => 1
  | .dup _ _ => fun o i => if o = i ++ i then 1 else 0
  | .trans x M => κ.transE x M

/-- **The catalogue of the coupons of the route** (for Lemma 14.32). -/
def routeCatalogue : Catalogue K where
  keys := κ.keys (T := T)
  words := κ.words (T := T)
  table := κ.table (T := T)

/-- An occurrence key is a key exactly when its label is old or extra and its type is a route type. -/
theorem mem_routeOccKeys {l : ℕ} {u v : Word} :
    CouponKey.occ l u v ∈ κ.occKeys (T := T) ↔
      (l ∈ T.oldLabels ∨ l ∈ κ.extraLabels) ∧ (u, v) ∈ routeTypes T κ.couponType κ.extraTypes l := by
  unfold RouteKeyData.occKeys
  constructor
  · intro h
    obtain ⟨l', hl', ht⟩ := List.mem_flatMap.mp h
    obtain ⟨t, ht', he⟩ := List.mem_map.mp ht
    cases he
    exact ⟨List.mem_append.mp hl', ht'⟩
  · rintro ⟨hl, ht⟩
    exact List.mem_flatMap.mpr ⟨l, List.mem_append.mpr hl, List.mem_map.mpr ⟨(u, v), ht, rfl⟩⟩

/-- An occurrence key is in the keys exactly when its label is old or extra and its type is a route
type. -/
theorem mem_keys_occ {l : ℕ} {u v : Word} :
    CouponKey.occ l u v ∈ κ.keys (T := T) ↔
      (l ∈ T.oldLabels ∨ l ∈ κ.extraLabels) ∧ (u, v) ∈ routeTypes T κ.couponType κ.extraTypes l := by
  rw [← mem_routeOccKeys]
  unfold RouteKeyData.keys
  simp

/-- Rotation keys of listed names are keys. -/
theorem mem_keys_rot (s : Bool) {z : Letter} (hz : z.1 ∈ κ.names) : CouponKey.rot s z ∈ κ.keys (T := T) := by
  unfold RouteKeyData.keys
  have : CouponKey.rot s z ∈ [false, true].flatMap fun s => (nameLetters κ.names).map fun z => CouponKey.rot s z :=
    List.mem_flatMap.mpr ⟨s, by cases s <;> simp, List.mem_map.mpr ⟨z, mem_nameLetters.mpr hz, rfl⟩⟩
  simp only [List.mem_append]
  tauto

/-- One keys of rail letters are keys. -/
theorem mem_keys_one {a : Letter} (ha : a ∈ κ.railLetters) : CouponKey.one a ∈ κ.keys (T := T) := by
  unfold RouteKeyData.keys
  have : CouponKey.one a ∈ κ.railLetters.map CouponKey.one :=
    List.mem_map.mpr ⟨a, ha, rfl⟩
  simp only [List.mem_append]
  tauto

/-- Duplication keys of rail letters with the same name are keys. -/
theorem mem_keys_dup {a b : Letter} (ha : a ∈ κ.railLetters) (hb : b ∈ κ.railLetters) (hab : b.1 = a.1) :
    CouponKey.dup a b ∈ κ.keys (T := T) := by
  unfold RouteKeyData.keys
  have : CouponKey.dup a b ∈ κ.railLetters.flatMap fun a => (κ.railLetters.filter fun b => b.1 = a.1).map fun b =>
      CouponKey.dup a b :=
    List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨b, List.mem_filter.mpr ⟨hb, by simp [hab]⟩, rfl⟩⟩
  simp only [List.mem_append]
  tauto

/-- Transport keys of listed names are keys. -/
theorem mem_keys_trans {x : Letter} {M : ℕ} (hx : x.1 ∈ κ.names) (hM : M ∈ κ.names) :
    CouponKey.trans x M ∈ κ.keys (T := T) := by
  unfold RouteKeyData.keys
  have : CouponKey.trans x M ∈ (nameLetters κ.names).flatMap fun x => κ.names.map fun M => CouponKey.trans x M :=
    List.mem_flatMap.mpr ⟨x, mem_nameLetters.mpr hx, List.mem_map.mpr ⟨M, hM, rfl⟩⟩
  simp only [List.mem_append]
  tauto

/-- **The occurrences of a state with typed occurrences are keys of the catalogue** (Lemma 14.34 and
Section 14): a coupon
of the drawing at a listed type of an old or extra label is an occurrence key. -/
theorem mem_routeKeys_of_typed {listOne : ℕ → Bool} {m : MacroState}
    (typed : m.TypedOccurrences listOne (routeTypes T κ.couponType κ.extraTypes))
    (labels : ∀ c ∈ macroTypedCoupons m.1, listOne c.1 = false → c.1 ∈ T.oldLabels ∨ c.1 ∈ κ.extraLabels)
    {c : ℕ × (Word × Word)} (hc : c ∈ macroTypedCoupons m.1) (hl : listOne c.1 = false) :
    CouponKey.occ c.1 c.2.1 c.2.2 ∈ (routeCatalogue κ (T := T)).keys :=
  (mem_keys_occ κ).mpr ⟨labels c hc hl, typed c hc hl⟩

/-- The words of the route catalogue are the key words. -/
@[simp] theorem routeCatalogue_words (key : CouponKey) :
    (routeCatalogue κ (T := T)).words key = κ.words (T := T) key := rfl

/-- The tables of the route catalogue are the key tables. -/
@[simp] theorem routeCatalogue_table (key : CouponKey) :
    (routeCatalogue κ (T := T)).table key = κ.table (T := T) key := rfl

end SymPlGH.Record.Direct
