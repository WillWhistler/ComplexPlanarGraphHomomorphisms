module

public import SymPlGH.Even.Direct.Replay.ReplayPortLabels
public import SymPlGH.Even.Direct.Replay.ReplayOwnerLabelsTrace
public import SymPlGH.Even.Direct.RegionStepLabels

/-!
# The passages of the labelled strands have no cycle

Lemma 14.34 (a strand is a path through the nodes with one start; no event copies
a strand) and Lemma 14.36 (the rank counts the passages of the strand
through owners and increases on the ribbons).

A step of a strand through an owner joins a letter entering the owner to a letter leaving it, on one strand of its
recipe (`OwnerStep`). Every letter lies at the two ends of its ribbon, so at no more than two places among the ports of
the nodes (`place_cases`), and a strand of a recipe joins a place to at most one other (`Expr.traceStrand_of_conn`). So
a letter that leaves an owner on one step and enters an owner on another is joined by the passages of the drawing only
to the letters of these two steps (`passesAt_of_steps`), and a cycle of owner steps is a union of passage components.
When the old letters of one label form one passage component (`LabelComponents`), a cycle holds the read start of its
label; a relation of owner steps that never steps onto a read start has no cycle (`ownerSteps_acyclic`), and the
passages of the decorated replay have no cycle when its passages are owner steps (`passagesAcyclic_of_components`).

A coupon node that is no strip and no host passage starts its strands at the leaving letters of its ports, with their
labels (`nodeStartLetters_coupon`). So when every owner starts its strands at its places of `nodeStartsAt` and at fresh
letters of its own, the node starts carry distinct labels by the second clause of `LabelComponents`
(`nodeStartLabelsDistinct_of_components`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

/-! ## The places of a letter among the ports -/

/-- A position of a concatenation of blocks lies in one block, at its offset. -/
theorem exists_of_getElem?_flatMap {α β : Type} (F : α → List β) :
    ∀ (l : List α) (j : ℕ) (s : β), (l.flatMap F)[j]? = some s →
      ∃ k i q, l[k]? = some q ∧ (F q)[i]? = some s ∧ j = ((l.take k).map fun a => (F a).length).sum + i
  | [], j, s, h => by simp at h
  | a :: l, j, s, h => by
      rw [List.flatMap_cons] at h
      by_cases hj : j < (F a).length
      · rw [List.getElem?_append_left hj] at h
        exact ⟨0, j, a, rfl, h, by simp⟩
      · rw [List.getElem?_append_right (by omega)] at h
        obtain ⟨k, i, q, hk, hi, hji⟩ := exists_of_getElem?_flatMap F l _ s h
        refine ⟨k + 1, i, q, by simpa using hk, hi, ?_⟩
        simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
        omega

/-- Two nodes with one port are one node, when the ports of the nodes are distinct. -/
theorem node_eq_of_port {L : List MacroVertex} (h : (L.flatMap Prod.snd).Nodup) {v v' : MacroVertex} (hv : v ∈ L)
    (hv' : v' ∈ L) {q : ℕ × Bool} (hq : q ∈ v.2) (hq' : q ∈ v'.2) : v = v' := by
  induction L with
  | nil => exact absurd hv List.not_mem_nil
  | cons a L ih =>
      rw [List.flatMap_cons, List.nodup_append] at h
      rcases List.mem_cons.mp hv with e | hvL <;> rcases List.mem_cons.mp hv' with e' | hvL'
      · rw [e, e']
      · rw [e] at hq
        exact absurd rfl (h.2.2 q hq q (List.mem_flatMap.mpr ⟨v', hvL', hq'⟩))
      · rw [e'] at hq'
        exact absurd rfl (h.2.2 q hq' q (List.mem_flatMap.mpr ⟨v, hvL, hq⟩))
      · exact ih h.2.1 hvL hvL'

/-- The port places of a port have no repeats. -/
theorem nodup_portPlaces (p : MacroState) (q : ℕ × Bool) : (portPlaces p q).Nodup := by
  have h : ((List.range (macroWord p.1 q.1).length).map fun j => (q.1, j)).Nodup :=
    List.Nodup.map (fun a b e => (Prod.mk.inj e).2) List.nodup_range
  unfold portPlaces
  split_ifs
  · exact List.nodup_reverse.mpr h
  · exact h

/-- Every index below the length of the word gives a port place. -/
theorem mem_portPlaces_of_lt {p : MacroState} (q : ℕ × Bool) {k : ℕ} (hk : k < (macroWord p.1 q.1).length) :
    (q.1, k) ∈ portPlaces p q := by
  unfold portPlaces
  split_ifs <;> simp [hk]

/-- In a list with no repeats an element occurs at only one index. -/
theorem idx_eq_of_nodup {α : Type} {l : List α} (h : l.Nodup) {k k' : ℕ} {a : α} (hk : l[k]? = some a)
    (hk' : l[k']? = some a) : k = k' := by
  obtain ⟨hk1, hk2⟩ := List.getElem?_eq_some_iff.mp hk
  obtain ⟨hk1', hk2'⟩ := List.getElem?_eq_some_iff.mp hk'
  exact (List.Nodup.getElem_inj_iff h).mp (hk2.trans hk2'.symm)

/-- **One place per end of the ribbon**: two places of a letter at ports of nodes at the same end of its ribbon are one
place, when the ports of the nodes are distinct. -/
theorem place_eq_of_end {p : MacroState} (hports : (p.1.2.2.flatMap Prod.snd).Nodup) {c : ℕ × ℕ}
    {v v' : MacroVertex} (hv : v ∈ p.1.2.2) (hv' : v' ∈ p.1.2.2) {k i k' i' : ℕ} {q q' : ℕ × Bool}
    (hk : v.2[k]? = some q) (hi : (portPlaces p q)[i]? = some c) (hk' : v'.2[k']? = some q')
    (hi' : (portPlaces p q')[i']? = some c) (hb : q.2 = q'.2) :
    v = v' ∧ ((v.2.take k).map fun a => (portPlaces p a).length).sum + i =
      ((v'.2.take k').map fun a => (portPlaces p a).length).sum + i' := by
  have hq : q = q' := by
    have h1 := (mem_portPlaces (List.mem_of_getElem? hi)).1
    have h2 := (mem_portPlaces (List.mem_of_getElem? hi')).1
    exact Prod.ext (h1.symm.trans h2) hb
  subst hq
  have hvv := node_eq_of_port hports hv hv' (List.mem_of_getElem? hk) (List.mem_of_getElem? hk')
  subst hvv
  have hkk : k = k' := idx_eq_of_nodup ((List.nodup_flatMap.mp hports).1 v hv) hk hk'
  have hii : i = i' := idx_eq_of_nodup (nodup_portPlaces p q) hi hi'
  subst hkk
  subst hii
  exact ⟨rfl, rfl⟩

/-- **A letter has at most two places among the ports of the nodes**: a third place of it is one of two distinct
places. -/
theorem place_cases {p : MacroState} (hports : (p.1.2.2.flatMap Prod.snd).Nodup) {c : ℕ × ℕ}
    {v₁ v₀ v : MacroVertex} {j₁ j₀ j : ℕ} (hv₁ : v₁ ∈ p.1.2.2) (hv₀ : v₀ ∈ p.1.2.2) (hv : v ∈ p.1.2.2)
    (h₁ : (v₁.2.flatMap (portPlaces p))[j₁]? = some c) (h₀ : (v₀.2.flatMap (portPlaces p))[j₀]? = some c)
    (h : (v.2.flatMap (portPlaces p))[j]? = some c) (hne : ¬ (v₁ = v₀ ∧ j₁ = j₀)) :
    (v = v₁ ∧ j = j₁) ∨ (v = v₀ ∧ j = j₀) := by
  obtain ⟨k₁, i₁, q₁, hk₁, hi₁, rfl⟩ := exists_of_getElem?_flatMap _ _ _ _ h₁
  obtain ⟨k₀, i₀, q₀, hk₀, hi₀, rfl⟩ := exists_of_getElem?_flatMap _ _ _ _ h₀
  obtain ⟨k, i, q, hk, hi, rfl⟩ := exists_of_getElem?_flatMap _ _ _ _ h
  by_cases e1 : q.2 = q₁.2
  · exact Or.inl (place_eq_of_end hports hv hv₁ hk hi hk₁ hi₁ e1)
  · by_cases e0 : q.2 = q₀.2
    · exact Or.inr (place_eq_of_end hports hv hv₀ hk hi hk₀ hi₀ e0)
    · exfalso
      apply hne
      have e10 : q₁.2 = q₀.2 := by
        cases hq : q.2 <;> cases hq₁ : q₁.2 <;> cases hq₀ : q₀.2 <;> simp_all
      exact place_eq_of_end hports hv₁ hv₀ hk₁ hi₁ hk₀ hi₀ e10

/-- Every label of a position is a start. -/
theorem positionLabel_mem_strands {p : MacroState} {s l : StrandStart} (h : positionLabel p s = some l) :
    l ∈ p.strands := by
  unfold positionLabel at h
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨e, u, hu, hul⟩ := replayRecord_labels (startsLabelled p.strands) p.wiring s.1 t (List.mem_of_getElem? ht)
  unfold startsLabelled at hu
  obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hu
  rw [← hul]
  exact (List.mem_filter.mp hs').1

/-! ## Owner steps -/

section Steps

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- **A step of a strand through an owner** (Lemmas 14.34 and 14.36): the letter `y` enters the owner and the letter `x`
leaves it, the two on one strand of its recipe. -/
def OwnerStep (p : MacroState) (x y : ℕ × ℕ) : Prop :=
  ∃ v ∈ p.1.2.2, ∃ recipe, v.1 = .inr recipe ∧ ∃ j j', (v.2.flatMap (portPlaces p))[j]? = some x ∧
    (v.2.flatMap (portPlaces p))[j']? = some y ∧ recipe.Conn p.1.1 listOne tsrc (true, j) (true, j') ∧
    ((v.2.flatMap (portLabels p))[j]?.map fun z => z.2.2) = some true ∧
    ((v.2.flatMap (portLabels p))[j']?.map fun z => z.2.2) = some false

/-- **A letter between two owner steps has no other passage**: a letter that leaves an owner towards `c'` and enters an
owner from `c''` is joined by the passages of the nodes only to `c'`, `c''` or itself. -/
theorem passesAt_of_steps {p : MacroState} (hports : (p.1.2.2.flatMap Prod.snd).Nodup)
    (hT : ∀ v ∈ p.1.2.2, ∀ recipe, v.1 = .inr recipe → recipe.TablesOnce p.1.1 listOne tsrc)
    {c c' c'' d : ℕ × ℕ} (hc : OldPlace T p c) (h1 : OwnerStep listOne tsrc p c c')
    (h0 : OwnerStep listOne tsrc p c'' c) {v : MacroVertex} (hv : v ∈ p.1.2.2)
    (hd : PassesAt T listOne tsrc p v c d ∨ PassesAt T listOne tsrc p v d c) : d = c ∨ d = c' ∨ d = c'' := by
  obtain ⟨v₁, hv₁, r₁, hr₁, j₁, j₁', hx₁, hy₁, hC₁, hf₁, hf₁'⟩ := h1
  obtain ⟨v₀, hv₀, r₀, hr₀, j₀', j₀, hx₀, hy₀, hC₀, hf₀', hf₀⟩ := h0
  have hne : ¬ (v₁ = v₀ ∧ j₁ = j₀) := by
    rintro ⟨rfl, rfl⟩
    rw [hf₁] at hf₀
    exact absurd hf₀ (by simp)
  have hcases : ∀ {w : MacroVertex} {j : ℕ}, w ∈ p.1.2.2 → (w.2.flatMap (portPlaces p))[j]? = some c →
      (w = v₁ ∧ j = j₁) ∨ (w = v₀ ∧ j = j₀) := fun hw h => place_cases hports hv₁ hv₀ hw hx₁ hy₀ h hne
  have hcoupon : ∀ (b : Bool) (l : ℕ), v.1 = .inl l → (c.1, b) ∈ v.2 → c.2 < (macroWord p.1 c.1).length → False := by
    intro b l hl hq hk
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp
      (List.mem_flatMap.mpr ⟨(c.1, b), hq, mem_portPlaces_of_lt (c.1, b) hk⟩ : c ∈ v.2.flatMap (portPlaces p))
    rcases hcases hv hj with ⟨hw, -⟩ | ⟨hw, -⟩
    · rw [hw, hr₁] at hl
      cases hl
    · rw [hw, hr₀] at hl
      cases hl
  have hlen : c.2 < (macroWord p.1 c.1).length := by
    obtain ⟨a, ha, -⟩ := hc
    exact (List.getElem?_eq_some_iff.mp ha).1
  have partner : ∀ (r : SymPlGH.Record.Direct.Expr) (j j' : ℕ), v.1 = .inr r →
      (v.2.flatMap (portPlaces p))[j]? = some c → (v.2.flatMap (portPlaces p))[j']? = some d →
      r.Conn p.1.1 listOne tsrc (true, j) (true, j') → d = c ∨ d = c' ∨ d = c'' := by
    intro r j j' hr hj hj' hC
    rcases hcases hv hj with ⟨hw, hjj1⟩ | ⟨hw, hjj0⟩
    · have hrr : r = r₁ := by
        rw [hw, hr₁] at hr
        exact (Sum.inr.inj hr).symm
      rw [hrr, hjj1] at hC
      rw [hw] at hj'
      by_cases hjj : j' = j₁
      · rw [hjj, hx₁] at hj'
        exact Or.inl (Option.some.inj hj').symm
      · have hj1 : j₁' ≠ j₁ := by
          intro e
          rw [e, hf₁] at hf₁'
          exact absurd hf₁' (by simp)
        have t1 := Expr.traceStrand_of_conn p.1.1 listOne tsrc r₁ (hT _ hv₁ r₁ hr₁) hC
          (fun e => hjj (congrArg Prod.snd e))
        have t2 := Expr.traceStrand_of_conn p.1.1 listOne tsrc r₁ (hT _ hv₁ r₁ hr₁) hC₁
          (fun e => hj1 (congrArg Prod.snd e))
        have e : j' = j₁' := congrArg Prod.snd (Option.some.inj (t1.symm.trans t2))
        rw [e, hy₁] at hj'
        exact Or.inr (Or.inl (Option.some.inj hj').symm)
    · have hrr : r = r₀ := by
        rw [hw, hr₀] at hr
        exact (Sum.inr.inj hr).symm
      rw [hrr, hjj0] at hC
      rw [hw] at hj'
      have hC₀' := Expr.conn_symm p.1.1 listOne tsrc r₀ hC₀
      by_cases hjj : j' = j₀
      · rw [hjj, hy₀] at hj'
        exact Or.inl (Option.some.inj hj').symm
      · have hj0 : j₀' ≠ j₀ := by
          intro e
          rw [e, hf₀] at hf₀'
          exact absurd hf₀' (by simp)
        have t1 := Expr.traceStrand_of_conn p.1.1 listOne tsrc r₀ (hT _ hv₀ r₀ hr₀) hC
          (fun e => hjj (congrArg Prod.snd e))
        have t2 := Expr.traceStrand_of_conn p.1.1 listOne tsrc r₀ (hT _ hv₀ r₀ hr₀) hC₀'
          (fun e => hj0 (congrArg Prod.snd e))
        have e : j' = j₀' := congrArg Prod.snd (Option.some.inj (t1.symm.trans t2))
        rw [e, hx₀] at hj'
        exact Or.inr (Or.inr (Option.some.inj hj').symm)
  rcases hd with hd | hd
  · rcases hd with ⟨r, hr, j, j', hj, hj', hC⟩ | ⟨yIn, yOut, k, hnode, hcy, hdy, hk⟩
    · exact partner r j j' hr hj hj' hC
    · exfalso
      rcases hnode with ⟨s, legIn, legOut, rfl⟩ | ⟨g, hgi, -, rfl⟩
      · exact hcoupon false _ rfl (by rw [hcy]; simp [stripNode]) hlen
      · exact hcoupon false _ rfl (by rw [hcy, ← hgi]; simp [hostPassNode]) hlen
  · rcases hd with ⟨r, hr, j, j', hj, hj', hC⟩ | ⟨yIn, yOut, k, hnode, hdy, hcy, hk⟩
    · exact partner r j' j hr hj' hj (Expr.conn_symm p.1.1 listOne tsrc r hC)
    · exfalso
      rcases hnode with ⟨s, legIn, legOut, rfl⟩ | ⟨g, -, hgo, rfl⟩
      · exact hcoupon true _ rfl (by rw [hcy]; simp [stripNode]) hlen
      · exact hcoupon true _ rfl (by rw [hcy, ← hgo]; simp [hostPassNode]) hlen

/-- **A relation of owner steps that steps onto a read start only at a started label has no cycle**
(Lemmas 14.34 and 14.36), when the old letters of one label form one passage component, the read starts are old letters
and every started label carried by an old letter is carried by an old letter that no step leaves: a cycle holds every
old letter of its label, among them the read start of the label, so the label is started, and a letter of it that no
step leaves lies on the cycle. -/
theorem ownerSteps_acyclic_started {p : MacroState} (hLC : LabelComponents T listOne tsrc p)
    (hports : (p.1.2.2.flatMap Prod.snd).Nodup)
    (hT : ∀ v ∈ p.1.2.2, ∀ recipe, v.1 = .inr recipe → recipe.TablesOnce p.1.1 listOne tsrc)
    (hread : ∀ r ∈ labelStarts p, OldPlace T p r) (started : StrandStart → Prop) (S : ℕ × ℕ → ℕ × ℕ → Prop)
    (hS : ∀ x y, S x y → OwnerStep listOne tsrc p x y ∧ y ∈ drawingPositions p.1 ∧ OldPlace T p y ∧
      (positionLabel p y).isSome ∧ (y ∈ labelStarts p → ∀ l ∈ positionLabel p y, started l))
    (hstart : ∀ l, started l → ∀ x ∈ drawingPositions p.1, OldPlace T p x → positionLabel p x = some l →
      ∃ x₀ ∈ drawingPositions p.1, OldPlace T p x₀ ∧ positionLabel p x₀ = some l ∧ ∀ z, ¬ S x₀ z) :
    ∀ x, ¬ Relation.TransGen S x x := by
  intro x hx
  let Z : ℕ × ℕ → Prop := fun z => Relation.TransGen S x z ∧ Relation.TransGen S z x
  have hxZ : Z x := ⟨hx, hx⟩
  have hout : ∀ z, Z z → ∃ z', Z z' ∧ S z z' := by
    rintro z ⟨h1, h2⟩
    obtain ⟨z', hz', hz'x⟩ := Relation.TransGen.head'_iff.mp h2
    refine ⟨z', ⟨h1.tail hz', ?_⟩, hz'⟩
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp hz'x with e | h
    · rw [← e]
      exact hx
    · exact h
  have hin : ∀ z, Z z → ∃ z'', Z z'' ∧ S z'' z := by
    rintro z ⟨h1, h2⟩
    obtain ⟨z'', hxz'', hz''⟩ := Relation.TransGen.tail'_iff.mp h1
    refine ⟨z'', ⟨?_, Relation.TransGen.head hz'' h2⟩, hz''⟩
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp hxz'' with e | h
    · rw [e]
      exact hx
    · exact h
  have hold : ∀ z, Z z → OldPlace T p z := fun z hz => by
    obtain ⟨z'', -, h⟩ := hin z hz
    exact (hS z'' z h).2.2.1
  have hclosed : ∀ c d, Z c → (∃ v ∈ p.1.2.2, PassesAt T listOne tsrc p v c d ∨ PassesAt T listOne tsrc p v d c) →
      Z d := by
    rintro c d hc ⟨v, hv, hd⟩
    obtain ⟨c', hc', h1⟩ := hout c hc
    obtain ⟨c'', hc'', h0⟩ := hin c hc
    rcases passesAt_of_steps T listOne tsrc hports hT (hold c hc) (hS c c' h1).1 (hS c'' c h0).1 hv hd with
      rfl | rfl | rfl
    · exact hc
    · exact hc'
    · exact hc''
  have heqv : ∀ a b, Relation.EqvGen (Passes T listOne tsrc p) a b → (Z a ↔ Z b) := by
    intro a b h
    induction h with
    | rel a b hab =>
        obtain ⟨-, -, v, hv, hP⟩ := hab
        exact ⟨fun ha => hclosed a b ha ⟨v, hv, Or.inl hP⟩, fun hb => hclosed b a hb ⟨v, hv, Or.inr hP⟩⟩
    | refl a => exact Iff.rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2
  obtain ⟨x'', -, hx''⟩ := hin x hxZ
  obtain ⟨-, hxD, hxO, hxL, -⟩ := hS x'' x hx''
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp hxL
  obtain ⟨r, hr, hrl⟩ := labelStarts_cover hxD (positionLabel_mem_strands hl) hl
  have hr_z : Z r := (heqv x r (hLC.1 x hxD r (labelStarts_mem hr) hxO (hread r hr) l hl hrl)).mp hxZ
  obtain ⟨r'', -, hr''⟩ := hin r hr_z
  have hst : started l := (hS r'' r hr'').2.2.2.2 hr l (Option.mem_def.mpr hrl)
  obtain ⟨x₀, hx₀D, hx₀O, hx₀l, hno⟩ := hstart l hst x hxD hxO hl
  have hx₀Z : Z x₀ := (heqv x x₀ (hLC.1 x hxD x₀ hx₀D hxO hx₀O l hl hx₀l)).mp hxZ
  obtain ⟨z', -, hz'⟩ := hout x₀ hx₀Z
  exact hno z' hz'

end Steps

/-! ## The passages of the decorated replay -/

section Derived

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)
  {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} (NT : NodeTables R.signature)
  (dd : MacroState → RecipeDatum)

/-- **The passages of the decorated replay have no cycle** (`PassagesAcyclic`, Lemmas 14.34 and 14.36) when each
of them is an owner step onto a labelled old letter that is a read start only at a started label, the old letters of
one label form one passage component, the read starts are old letters and every started label carried by an old letter
is carried by an old letter that no passage leaves. -/
theorem passagesAcyclic_of_started {p : MacroState} (hLC : LabelComponents T listOne tsrc p)
    (hports : (p.1.2.2.flatMap Prod.snd).Nodup)
    (hT : ∀ v ∈ p.1.2.2, ∀ recipe, v.1 = .inr recipe → recipe.TablesOnce p.1.1 listOne tsrc)
    (hread : ∀ r ∈ labelStarts p, OldPlace T p r) (started : StrandStart → Prop)
    (hB : ∀ x y, Behind NT dd p x y → OwnerStep listOne tsrc p x y ∧ y ∈ drawingPositions p.1 ∧ OldPlace T p y ∧
      (positionLabel p y).isSome ∧ (y ∈ labelStarts p → ∀ l ∈ positionLabel p y, started l))
    (hstart : ∀ l, started l → ∀ x ∈ drawingPositions p.1, OldPlace T p x → positionLabel p x = some l →
      ∃ x₀ ∈ drawingPositions p.1, OldPlace T p x₀ ∧ positionLabel p x₀ = some l ∧ ∀ z, ¬ Behind NT dd p x₀ z) :
    PassagesAcyclic NT dd p := fun x _ hx =>
  ownerSteps_acyclic_started T listOne tsrc hLC hports hT hread started
    (RelDepth.Step (ribbonLetters dd p) (Behind NT dd p)) (fun a b h => hB a b h.2)
    (fun l hl x hxD hxO hxl => by
      obtain ⟨x₀, hx₀D, hx₀O, hx₀l, hno⟩ := hstart l hl x hxD hxO hxl
      exact ⟨x₀, hx₀D, hx₀O, hx₀l, fun z h => hno z h.2⟩) x hx

end Derived

/-! ## The node starts of the decorated replay -/

/-- A list of distinct elements whose images under a partial map agree only at equal elements has distinct images. -/
theorem nodup_filterMap_of {α β : Type} {f : α → Option β} :
    ∀ {l : List α}, l.Nodup → (∀ a ∈ l, ∀ a' ∈ l, ∀ b, f a = some b → f a' = some b → a = a') → (l.filterMap f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: l, h, hf => by
      obtain ⟨ha, hl⟩ := List.nodup_cons.mp h
      have ih := nodup_filterMap_of hl fun x hx y hy b hxb hyb =>
        hf x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) b hxb hyb
      rw [List.filterMap_cons]
      cases hfa : f a with
      | none => exact ih
      | some b =>
          refine List.nodup_cons.mpr ⟨fun hb => ?_, ih⟩
          obtain ⟨a', ha', hfa'⟩ := List.mem_filterMap.mp hb
          exact ha ((hf a List.mem_cons_self a' (List.mem_cons_of_mem _ ha') b hfa hfa').symm ▸ ha')

/-- The images of a function given by two maps of two lists agreeing elementwise. -/
theorem forall₂_of_map_eq {α β γ : Type} {f : α → γ} {g : β → γ} :
    ∀ {l₁ : List α} {l₂ : List β}, l₁.map f = l₂.map g → List.Forall₂ (fun a b => f a = g b) l₁ l₂
  | [], [], _ => .nil
  | _ :: _, _ :: _, h => by
      simp only [List.map_cons, List.cons.injEq] at h
      exact .cons h.1 (forall₂_of_map_eq h.2)
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

/-- **The places at which the starting letters of a port lie carry the labels of the port**, read at the leaving
letters. -/
theorem filterMap_zip_starts {A : List (ℕ × ℕ)} {B : List LabelSeg} {f : ℕ × ℕ → Option StrandStart}
    (h : List.Forall₂ (fun a b => f a = b.1) A B) :
    ((A.zip B).filterMap fun z => if z.2.2.2 then some z.1 else none).filterMap f =
      (B.filter fun z => z.2.2).filterMap fun z => z.1 := by
  induction h with
  | nil => rfl
  | @cons a b A B hab _ ih =>
      cases hb : b.2.2
      · simp only [List.zip_cons_cons, List.filterMap_cons, hb, Bool.false_eq_true, ↓reduceIte, List.filter_cons]
        exact ih
      · simp only [List.zip_cons_cons, List.filterMap_cons, hb, ↓reduceIte, List.filter_cons, hab]
        cases b.1 with
        | none => exact ih
        | some x => exact congrArg (x :: ·) ih

/-- With the labels of a port as many as its letters, the label of the place of a letter of the port is the label of
the letter. -/
theorem map_positionLabel_portPlaces (p : MacroState) (q : ℕ × Bool)
    (hlen : (portLabels p q).length = (portPlaces p q).length) :
    (portPlaces p q).map (positionLabel p) = (portLabels p q).map fun z => z.1 := by
  have hL : (portLabels p q).length = (replayRecord (startsLabelled p.strands) p.wiring q.1).length := by
    unfold portLabels
    split_ifs <;> simp [dualLabels]
  have hP : (portPlaces p q).length = (macroWord p.1 q.1).length := by
    unfold portPlaces
    split_ifs <;> simp
  have hfw : ((List.range (macroWord p.1 q.1).length).map fun j => (q.1, j)).map (positionLabel p) =
      (replayRecord (startsLabelled p.strands) p.wiring q.1).map fun t => some t.2 := by
    refine List.ext_getElem (by simp; omega) fun i h₁ h₂ => ?_
    have hi : i < (replayRecord (startsLabelled p.strands) p.wiring q.1).length := by simpa using h₂
    simp [positionLabel, List.getElem?_eq_getElem hi]
  unfold portPlaces portLabels
  cases hq : q.2
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hfw, List.map_map]
    rfl
  · simp only [↓reduceIte, List.map_reverse]
    rw [hfw]
    simp [dualLabels, List.map_reverse, List.map_map, LabelSeg.dual, Function.comp_def]

section Starts

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)
  {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} (NT : NodeTables R.signature)
  (dd : MacroState → RecipeDatum) (tableSrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- **The start letters of a coupon node carry the labels of its leaving places** (Lemma 14.34): with the labels of its
ports as many as their letters, a coupon node that is no strip and no host passage starts its strands at the leaving
letters of its ports. -/
theorem nodeStartLetters_coupon (p : MacroState) {v : MacroVertex} {l : ℕ} (hl : v.1 = .inl l)
    (hs : ¬ (l = T.hostPass ∨ l = T.strip false ∨ l = T.strip true))
    (hq : ∀ q ∈ v.2, q.1 ∈ p.1.2.1.map Prod.fst ∧ (portLabels p q).length = (portPlaces p q).length) :
    ((derivedDeco NT dd).nodeStartLetters NT tableSrc p v).map (fun t => t.2.1) =
      (nodeStartsAt T listOne tsrc p v).filterMap (positionLabel p) := by
  unfold ReplayDeco.nodeStartLetters nodeStartsAt
  rw [hl]
  simp only [hs, ↓reduceIte, List.map_flatMap, List.filterMap_flatMap]
  refine List.flatMap_congr fun q hqv => ?_
  obtain ⟨hrib, hlen⟩ := hq q hqv
  have hL : ∀ s ∈ ((derivedDeco NT dd).portSegs p q).filter (fun s => s.2.2.1),
      ((decoWordAt ((derivedDeco NT dd).prog p) s.1 s.2.1).map fun t => t.2.1) = [nodeLabel p s.1] := by
    intro s hs'
    obtain ⟨m, hm, hml⟩ := portSeg_label NT dd p (List.mem_filter.mp hs').1
    show ((decoWordAt (compressDeco (derivedProg dd) wrapperAddr p) s.1 s.2.1).map fun t => t.2.1) = _
    rw [decoWordAt_of_letter hm]
    simp only [orientedLetter, hm, List.map_cons, List.map_nil, List.cons.injEq, and_true]
    split_ifs <;> exact hml
  rw [filterMap_zip_starts (forall₂_of_map_eq (map_positionLabel_portPlaces p q hlen)),
    portLabels_eq_portSegs NT dd p hrib, List.flatMap_congr hL, ← List.map_eq_flatMap]
  simp [List.filter_map, List.filterMap_map, Function.comp_def]

/-- **Distinct node starts carry distinct labels** (`NodeStartLabelsDistinct`, Lemma 14.34): the old letters
at which nodes start strands carry distinct labels (`LabelComponents`), the coupon nodes are no strips and no host
passages and read their ports in full, the start labels of every owner are among the labels of its starting places and
its fresh labels, each counted once, and the fresh labels are distinct. -/
theorem nodeStartLabelsDistinct_of_components {p : MacroState} (hLC : LabelComponents T listOne tsrc p)
    (hnodup : (nodeStartPlaces T listOne tsrc p).Nodup)
    (hold : ∀ x ∈ nodeStartPlaces T listOne tsrc p, OldPlace T p x)
    (hcoupon : ∀ v ∈ p.1.2.2, ∀ l, v.1 = .inl l → ¬ (l = T.hostPass ∨ l = T.strip false ∨ l = T.strip true) ∧
      ∀ q ∈ v.2, q.1 ∈ p.1.2.1.map Prod.fst ∧ (portLabels p q).length = (portPlaces p q).length)
    (freshAt : MacroVertex → List StrandStart) (hfresh0 : ∀ v ∈ p.1.2.2, ∀ l, v.1 = .inl l → freshAt v = [])
    (hown : ∀ v ∈ p.1.2.2, ∀ recipe, v.1 = .inr recipe →
      (((derivedDeco NT dd).nodeStartLetters NT tableSrc p v).map fun t => t.2.1).Subperm
        ((nodeStartsAt T listOne tsrc p v).filterMap (positionLabel p) ++ freshAt v))
    (hfresh : (p.1.2.2.flatMap freshAt).Nodup) (hfreshR : ∀ v ∈ p.1.2.2, ∀ l ∈ freshAt v, l.1 = freshRibbon p) :
    (derivedDeco NT dd).NodeStartLabelsDistinct NT tableSrc p := by
  have hv : ∀ v ∈ p.1.2.2, (((derivedDeco NT dd).nodeStartLetters NT tableSrc p v).map fun t => t.2.1).Subperm
      ((nodeStartsAt T listOne tsrc p v).filterMap (positionLabel p) ++ freshAt v) := by
    intro v hvp
    rcases hk : v.1 with l | recipe
    · obtain ⟨hs, hq⟩ := hcoupon v hvp l hk
      rw [nodeStartLetters_coupon T listOne tsrc NT dd tableSrc p hk hs hq, hfresh0 v hvp l hk, List.append_nil]
    · exact hown v hvp recipe hk
  have hsub :
      (p.1.2.2.flatMap fun v => ((derivedDeco NT dd).nodeStartLetters NT tableSrc p v).map fun t => t.2.1).Subperm
      ((nodeStartPlaces T listOne tsrc p).filterMap (positionLabel p) ++ p.1.2.2.flatMap freshAt) := by
    rw [nodeStartPlaces_eq, List.filterMap_flatMap]
    exact (subperm_flatMap _ _ _ hv).trans (perm_flatMap_append _ _ _).subperm
  have hplaces : ((nodeStartPlaces T listOne tsrc p).filterMap (positionLabel p)).Nodup :=
    nodup_filterMap_of hnodup fun x hx y hy b hxb hyb =>
      hLC.2 x hx y hy (hold x hx) (hold y hy) (hxb.trans hyb.symm)
  have hdisj : ∀ a ∈ (nodeStartPlaces T listOne tsrc p).filterMap (positionLabel p),
      ∀ b ∈ p.1.2.2.flatMap freshAt, a ≠ b := by
    intro a ha b hb hab
    obtain ⟨x, -, hxa⟩ := List.mem_filterMap.mp ha
    obtain ⟨v, hvp, hbv⟩ := List.mem_flatMap.mp hb
    have h1 := lt_freshRibbon (positionLabel_mem_strands hxa)
    rw [hab, hfreshR v hvp b hbv] at h1
    exact lt_irrefl _ h1
  unfold ReplayDeco.NodeStartLabelsDistinct ReplayDeco.nodesStartLetters
  rw [List.map_flatMap]
  obtain ⟨l, hl, hls⟩ := hsub
  exact hl.nodup_iff.mp ((List.nodup_append.mpr ⟨hplaces, hfresh, hdisj⟩).sublist hls)

end Starts

end SymPlGH.Record.Direct
