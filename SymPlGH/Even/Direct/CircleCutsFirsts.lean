module

public import SymPlGH.Even.Direct.CircleOrbits
public import SymPlGH.Even.Direct.RankSort

/-!
# The cuts of the circles from the first read cap letters of the orbits

Lemmas 14.23 and 14.34 (a circle inside an owner is cut at its first read;
the positions are computed without expanding the words).

The orbits of the doubled ends off the rails of a recipe (`CircleOrbits`) carry identifiers (`OrbitIds`): `0` exactly on
the marked orbits, two unmarked states with one identifier exactly when they lie on one orbit, the identifiers being
`1, …, count`. For every identifier the first read cap letter whose state of kind `false` at its first end carries it,
and the first whose state of kind `true` carries it, are read off the identifiers (`capFirsts`). An identifier selects
its first letter of kind `false` when it comes before its first of kind `true` (`selectCut`); the selected letters,
sorted in the order of the read cap letters (`capLt`, by ranks, `rankSort`), are the cuts of the circles of the
recipe (`ownerCuts_capFirsts`), since the two orbits of a circle carry its cut letter in the two kinds and the first
read cap letter of the circle is its cut. There are at most twice as many identifiers as cuts (`count_le`), so a bound
on the cuts of a state bounds the identifiers of each owner, and the cuts of a state are those of its owners in node
order (`stateCuts_eq`). The canonical identifiers number every unmarked orbit by the place of its cut and its kind
(`canonicalOrbitIds`), so identifiers with these properties exist on every recipe typed for its circles.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-! ## Lists in the order of their indices -/

/-- In a list with no repeats, earlier members have smaller indices. -/
theorem pairwise_idxOf_lt {β : Type} [DecidableEq β] : ∀ (l : List β), l.Nodup →
    l.Pairwise fun a b => l.idxOf a < l.idxOf b
  | [], _ => List.Pairwise.nil
  | a :: l, hnd => by
      obtain ⟨hal, hnd'⟩ := List.nodup_cons.mp hnd
      refine List.Pairwise.cons ?_ ((pairwise_idxOf_lt l hnd').imp_of_mem ?_)
      · intro b hb
        have hba : a ≠ b := fun h => hal (h ▸ hb)
        rw [List.idxOf_cons_self, List.idxOf_cons_ne _ hba]
        omega
      · intro x y hx hy hxy
        have hax : a ≠ x := fun h => hal (h ▸ hx)
        have hay : a ≠ y := fun h => hal (h ▸ hy)
        rw [List.idxOf_cons_ne _ hax, List.idxOf_cons_ne _ hay]
        omega

/-- **The first element of a list of distinct elements with a property**, by the indices. -/
theorem find?_eq_some_iff_idxOf {β : Type} [DecidableEq β] {p : β → Bool} :
    ∀ {l : List β}, l.Nodup → ∀ {x : β},
      l.find? p = some x ↔ x ∈ l ∧ p x = true ∧ ∀ y ∈ l, l.idxOf y < l.idxOf x → p y = false
  | [], _, x => by simp
  | a :: l, hnd, x => by
      obtain ⟨hal, hnd'⟩ := List.nodup_cons.mp hnd
      rw [List.find?_cons]
      cases hpa : p a with
      | true =>
        simp only
        constructor
        · rintro ⟨⟩
          refine ⟨List.mem_cons_self, hpa, fun y _ hy => ?_⟩
          rw [List.idxOf_cons_self] at hy
          omega
        · rintro ⟨hx, hpx, hfirst⟩
          by_contra hne
          have hne' : a ≠ x := fun h => hne (by rw [h])
          have := hfirst a List.mem_cons_self (by rw [List.idxOf_cons_self, List.idxOf_cons_ne _ hne']; omega)
          rw [hpa] at this
          exact absurd this (by simp)
      | false =>
        simp only
        rw [find?_eq_some_iff_idxOf hnd']
        constructor
        · rintro ⟨hx, hpx, hfirst⟩
          have hax : a ≠ x := fun h => hal (h ▸ hx)
          refine ⟨List.mem_cons_of_mem _ hx, hpx, fun y hy hyx => ?_⟩
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact hpa
          · have hay : a ≠ y := fun h => hal (h ▸ hy')
            rw [List.idxOf_cons_ne _ hay, List.idxOf_cons_ne _ hax] at hyx
            exact hfirst y hy' (by omega)
        · rintro ⟨hx, hpx, hfirst⟩
          have hxl : x ∈ l := by
            rcases List.mem_cons.mp hx with rfl | hx'
            · rw [hpa] at hpx; exact absurd hpx (by simp)
            · exact hx'
          have hax : a ≠ x := fun h => hal (h ▸ hxl)
          refine ⟨hxl, hpx, fun y hy hyx => ?_⟩
          have hay : a ≠ y := fun h => hal (h ▸ hy)
          exact hfirst y (List.mem_cons_of_mem _ hy) (by rw [List.idxOf_cons_ne _ hay, List.idxOf_cons_ne _ hax]; omega)

/-! ## The order of the read cap letters -/

/-- **The order of the read cap letters**: by the place of the cap word, then by the index in it. -/
def capLt (ca : List ℕ) (x y : ℕ × ℕ) : Bool :=
  decide (ca.idxOf x.1 < ca.idxOf y.1) || (decide (ca.idxOf x.1 = ca.idxOf y.1) && decide (x.2 < y.2))

/-- The cap order compares first the indices of the addresses and then the offsets. -/
theorem capLt_iff (ca : List ℕ) (x y : ℕ × ℕ) :
    capLt ca x y = true ↔ ca.idxOf x.1 < ca.idxOf y.1 ∨ (ca.idxOf x.1 = ca.idxOf y.1 ∧ x.2 < y.2) := by
  simp [capLt]

namespace Expr

variable (ws : WordProgram) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool)

/-- The cap words of a recipe are among its words, in their order. -/
theorem capAddrs_sublist : ∀ r : SymPlGH.Record.Direct.Expr, (capAddrs r).Sublist r.addresses
  | .coupon _ _ _ => List.nil_sublist _
  | .identity _ => List.nil_sublist _
  | .cup _ => List.nil_sublist _
  | .cap _ => List.Sublist.refl _
  | .comp f g => (capAddrs_sublist f).append (capAddrs_sublist g)
  | .tensor f g => (capAddrs_sublist f).append (capAddrs_sublist g)

variable {ws rail}

/-- **The read cap letters are in the order of the cap words and of their letters.** -/
theorem capLetters_pairwise {r : SymPlGH.Record.Direct.Expr} (hnd : (capAddrs r).Nodup) :
    (capLetters ws rail r).Pairwise fun x y => capLt (capAddrs r) x y = true := by
  unfold capLetters
  refine List.Pairwise.filter _ ?_
  rw [List.pairwise_flatMap]
  refine ⟨fun w _ => ?_, (pairwise_idxOf_lt _ hnd).imp fun hab x hx y hy => ?_⟩
  · unfold posWord
    rw [List.pairwise_map]
    refine (List.pairwise_lt_range (n := (ws.word w).length)).imp fun hij => ?_
    rw [capLt_iff]
    exact Or.inr ⟨rfl, hij⟩
  · obtain ⟨rfl, -⟩ := (mem_posWord ws).mp hx
    obtain ⟨rfl, -⟩ := (mem_posWord ws).mp hy
    rw [capLt_iff]
    exact Or.inl hab

/-- **The order of the read cap letters is strict and total on them.** -/
theorem capLt_strictOn {r : SymPlGH.Record.Direct.Expr} {l : List (ℕ × ℕ)}
    (hl : ∀ x ∈ l, x ∈ capLetters ws rail r) : StrictOn (capLt (capAddrs r)) l where
  irrefl x _ := by simp [capLt]
  trans x _ y _ z _ hxy hyz := by
    rw [capLt_iff] at hxy hyz ⊢
    omega
  total x hx y hy hne := by
    rw [capLt_iff, capLt_iff]
    have hx1 := ((mem_capLetters ws rail).mp (hl x hx)).1
    have hy1 := ((mem_capLetters ws rail).mp (hl y hy)).1
    by_cases h1 : (capAddrs r).idxOf x.1 = (capAddrs r).idxOf y.1
    · have he : x.1 = y.1 := (List.idxOf_inj hx1).mp h1
      have h2 : x.2 ≠ y.2 := fun h => hne (Prod.ext he h)
      omega
    · omega

end Expr

/-! ## Identifiers of the orbits -/

namespace Expr

/-- **The typing of a recipe for its circles**: distinct addresses, tables reading every place once, typed by labels
and on words, tables continuing their letters. -/
structure CircleTyped (ws : WordProgram) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)
    (r : SymPlGH.Record.Direct.Expr) : Prop where
  nodup : r.addresses.Nodup
  once : r.TablesOnce ws listOne tsrc
  labels : ∃ lab : ℕ → List LabelSeg, r.LabelTyped lab ws listOne tsrc
  typed : r.Typed ws
  tables : TablesContinue ws listOne tsrc r

end Expr

/-- **Identifiers of the orbits of the doubled ends of the recipes** (the interval calculation of Lemma 14.23 on the
doubled ends), on every recipe typed for its circles, the rails closed under the dual: `0` exactly on the marked
orbits, two unmarked states with one identifier exactly when they lie on one orbit, and the identifiers
`1, …, count`. -/
structure OrbitIds (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool) where
  idOf : WordProgram → SymPlGH.Record.Direct.Expr → ((ℕ × ℕ) × Bool) × Bool → ℕ
  count : WordProgram → SymPlGH.Record.Direct.Expr → ℕ
  zero_iff : ∀ ws r, r.CircleTyped ws listOne tsrc → (∀ a, rail (dualLetter a) = rail a) →
    ∀ t, Expr.OffRailEnd ws rail r t.1 → (idOf ws r t = 0 ↔ OrbitMarked (Expr.endPartner ws listOne tsrc r) t)
  eq_iff : ∀ ws r, r.CircleTyped ws listOne tsrc → (∀ a, rail (dualLetter a) = rail a) →
    ∀ t t', Expr.OffRailEnd ws rail r t.1 → Expr.OffRailEnd ws rail r t'.1 →
      ¬ OrbitMarked (Expr.endPartner ws listOne tsrc r) t →
        (idOf ws r t = idOf ws r t' ↔ StepOrbit (Expr.endPartner ws listOne tsrc r) t t')
  le_count : ∀ ws r, r.CircleTyped ws listOne tsrc → (∀ a, rail (dualLetter a) = rail a) →
    ∀ t, Expr.OffRailEnd ws rail r t.1 → idOf ws r t ≤ count ws r
  attained : ∀ ws r, r.CircleTyped ws listOne tsrc → (∀ a, rail (dualLetter a) = rail a) →
    ∀ i, 1 ≤ i → i ≤ count ws r → ∃ t, Expr.OffRailEnd ws rail r t.1 ∧ idOf ws r t = i

/-! ## The canonical identifiers -/

section Canonical

variable (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool)

variable {listOne tsrc rail}

end Canonical

/-- **The first read cap letters of the identifiers `1, …, d`**: for every identifier, the first read cap letter whose
state of kind `false` at its first end carries it, and the first whose state of kind `true` carries it. -/
def capFirsts (idOf : ((ℕ × ℕ) × Bool) × Bool → ℕ) (ws : WordProgram) (rail : Letter → Bool)
    (r : SymPlGH.Record.Direct.Expr) (d : ℕ) : List (Option (ℕ × ℕ) × Option (ℕ × ℕ)) :=
  (List.range d).map fun i => ((Expr.capLetters ws rail r).find? fun x => idOf ((x, false), false) = i + 1,
    (Expr.capLetters ws rail r).find? fun x => idOf ((x, false), true) = i + 1)

/-- **The cut selected by an identifier**: its first read cap letter of kind `false`, when it comes before its first of
kind `true`. -/
def selectCut (ca : List ℕ) : Option (ℕ × ℕ) × Option (ℕ × ℕ) → Option (ℕ × ℕ)
  | (some x, none) => some x
  | (some x, some y) => if capLt ca x y then some x else none
  | (none, _) => none

/-- **The cuts of the circles of a recipe from the first read cap letters of its identifiers**: the selected letters in
the order of the read cap letters. -/
def ownerCuts (ca : List ℕ) (firsts : List (Option (ℕ × ℕ) × Option (ℕ × ℕ))) : List (ℕ × ℕ) :=
  rankSort (capLt ca) (firsts.filterMap (selectCut ca))

/-- Two elements of a list of distinct elements in the order of a relation are related in the order of their
indices. -/
theorem rel_of_idxOf_lt {β : Type} [DecidableEq β] {R : β → β → Prop} {l : List β} (hpw : l.Pairwise R) {x y : β}
    (hx : x ∈ l) (hy : y ∈ l) (h : l.idxOf x < l.idxOf y) : R x y := by
  have hxl : l.idxOf x < l.length := List.idxOf_lt_length_iff.mpr hx
  have hyl : l.idxOf y < l.length := List.idxOf_lt_length_iff.mpr hy
  have := List.pairwise_iff_getElem.mp hpw (l.idxOf x) (l.idxOf y) hxl hyl h
  rwa [List.getElem_idxOf, List.getElem_idxOf] at this

section Select

variable {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool}

/-- On the read cap letters the order of the indices is the order of the read cap letters. -/
theorem idxOf_lt_iff_capLt {ws : WordProgram} {r : SymPlGH.Record.Direct.Expr} (hcnd : (Expr.capAddrs r).Nodup)
    {x y : ℕ × ℕ} (hx : x ∈ Expr.capLetters ws rail r) (hy : y ∈ Expr.capLetters ws rail r) :
    (Expr.capLetters ws rail r).idxOf x < (Expr.capLetters ws rail r).idxOf y ↔ capLt (Expr.capAddrs r) x y = true := by
  have hpw := Expr.capLetters_pairwise (ws := ws) (rail := rail) hcnd
  have hso := Expr.capLt_strictOn (ws := ws) (rail := rail) (r := r) (l := Expr.capLetters ws rail r) fun _ h => h
  constructor
  · exact rel_of_idxOf_lt hpw hx hy
  · intro hxy
    rcases lt_trichotomy ((Expr.capLetters ws rail r).idxOf x) ((Expr.capLetters ws rail r).idxOf y) with h | h | h
    · exact h
    · have he : x = y := (List.idxOf_inj hx).mp h
      rw [he, hso.irrefl y hy] at hxy
      exact absurd hxy (by simp)
    · have := rel_of_idxOf_lt hpw hy hx h
      rw [hso.asymm hx hy hxy] at this
      exact absurd this (by simp)

/-- **An identifier selects a letter exactly when the letter is a cut whose state of kind `false` carries the
identifier.** -/
theorem selectCut_iff (I : OrbitIds listOne tsrc rail) (hrail : ∀ a, rail (dualLetter a) = rail a)
    {ws : WordProgram} {r : SymPlGH.Record.Direct.Expr} (hr : r.CircleTyped ws listOne tsrc) (i : ℕ) (x : ℕ × ℕ) :
    selectCut (Expr.capAddrs r)
        ((Expr.capLetters ws rail r).find? (fun y => I.idOf ws r ((y, false), false) = i + 1),
          (Expr.capLetters ws rail r).find? (fun y => I.idOf ws r ((y, false), true) = i + 1)) = some x ↔
      x ∈ Expr.circleCutsOf ws listOne tsrc rail r ∧ I.idOf ws r ((x, false), false) = i + 1 := by
  obtain ⟨hnd, hOnce, ⟨lab, hL⟩, hT, hC⟩ := hr
  have hr : r.CircleTyped ws listOne tsrc := ⟨hnd, hOnce, ⟨lab, hL⟩, hT, hC⟩
  have hcnd : (Expr.capAddrs r).Nodup := hnd.sublist (Expr.capAddrs_sublist r)
  have hso := Expr.capLt_strictOn (ws := ws) (rail := rail) (r := r) (l := Expr.capLetters ws rail r) fun _ h => h
  have hLnd : (Expr.capLetters ws rail r).Nodup :=
    (Expr.capLetters_pairwise (ws := ws) (rail := rail) hcnd).imp_of_mem fun hx _ hxy he => by
      rw [he, hso.irrefl _ (by rwa [← he])] at hxy
      exact absurd hxy (by simp)
  have hord := fun {x y : ℕ × ℕ} (hx : x ∈ Expr.capLetters ws rail r) (hy : y ∈ Expr.capLetters ws rail r) =>
    idxOf_lt_iff_capLt (ws := ws) (rail := rail) hcnd hx hy
  constructor
  · intro hsel
    -- the first letter of kind `false`
    obtain ⟨hf0, hf1⟩ : (Expr.capLetters ws rail r).find? (fun y => I.idOf ws r ((y, false), false) = i + 1) =
        some x ∧ ∀ z, (Expr.capLetters ws rail r).find? (fun y => I.idOf ws r ((y, false), true) = i + 1) = some z →
          capLt (Expr.capAddrs r) x z = true := by
      revert hsel
      cases (Expr.capLetters ws rail r).find? (fun y => I.idOf ws r ((y, false), false) = i + 1) with
      | none => simp [selectCut]
      | some x0 =>
        cases hf : (Expr.capLetters ws rail r).find? (fun y => I.idOf ws r ((y, false), true) = i + 1) with
        | none =>
          intro h
          simp only [selectCut, Option.some.injEq] at h
          exact ⟨by rw [h], fun z hz => by simp at hz⟩
        | some y0 =>
          intro h
          simp only [selectCut] at h
          split_ifs at h with hlt
          · simp only [Option.some.injEq] at h
            subst h
            exact ⟨rfl, fun z hz => by simp only [Option.some.injEq] at hz; rw [← hz]; exact hlt⟩
    obtain ⟨hxL, hidx, hfirst⟩ := (find?_eq_some_iff_idxOf hLnd).mp hf0
    have hidx' : I.idOf ws r ((x, false), false) = i + 1 := by simpa using hidx
    have hxoff := Expr.offRailEnd_of_mem_capLetters hxL false
    have hunm : ¬ OrbitMarked (Expr.endPartner ws listOne tsrc r) ((x, false), false) := by
      rw [← I.zero_iff ws r hr hrail _ hxoff, hidx']
      omega
    refine ⟨(Expr.mem_circleCutsOf_iff_orbit hnd hOnce hL hT hC hrail).mpr ⟨hxL, hunm, fun y hy hyx => ⟨?_, ?_⟩⟩,
      hidx'⟩
    · intro hst
      have := (I.eq_iff ws r hr hrail _ _ hxoff (Expr.offRailEnd_of_mem_capLetters hy false) hunm).mpr hst
      have hfy := hfirst y hy hyx
      simp only [decide_eq_false_iff_not] at hfy
      exact hfy (by rw [← this, hidx'])
    · intro hst
      have hy1 : I.idOf ws r ((y, false), true) = i + 1 := by
        rw [← (I.eq_iff ws r hr hrail _ _ hxoff (Expr.offRailEnd_of_mem_capLetters hy false) hunm).mpr hst, hidx']
      -- the first letter of kind `true` comes no later than `y`
      cases hz : (Expr.capLetters ws rail r).find? (fun y => I.idOf ws r ((y, false), true) = i + 1) with
      | none =>
        rw [List.find?_eq_none] at hz
        exact hz y hy (by simpa using hy1)
      | some z =>
        obtain ⟨hzL, -, hzfirst⟩ := (find?_eq_some_iff_idxOf hLnd).mp hz
        have hxz := (hord hxL hzL).mpr (hf1 z hz)
        have hzy : (Expr.capLetters ws rail r).idxOf z ≤ (Expr.capLetters ws rail r).idxOf y := by
          by_contra hc
          push Not at hc
          have := hzfirst y hy hc
          simp only [decide_eq_false_iff_not] at this
          exact this hy1
        omega
  · rintro ⟨hxc, hidx⟩
    obtain ⟨hxL, hunm, hmin⟩ := (Expr.mem_circleCutsOf_iff_orbit hnd hOnce hL hT hC hrail).mp hxc
    have hxoff := Expr.offRailEnd_of_mem_capLetters hxL false
    have hin : Expr.InnerLetter ws listOne tsrc r x := ((Expr.mem_circleCutsOf ws listOne tsrc rail).mp hxc).2.1
    have hf0 : (Expr.capLetters ws rail r).find? (fun y => I.idOf ws r ((y, false), false) = i + 1) = some x := by
      refine (find?_eq_some_iff_idxOf hLnd).mpr ⟨hxL, by simpa using hidx, fun y hy hyx => ?_⟩
      simp only [decide_eq_false_iff_not]
      intro hy0
      exact (hmin y hy hyx).1 ((I.eq_iff ws r hr hrail _ _ hxoff (Expr.offRailEnd_of_mem_capLetters hy false)
        hunm).mp (by rw [hidx, hy0]))
    rw [hf0]
    cases hf1 : (Expr.capLetters ws rail r).find? (fun y => I.idOf ws r ((y, false), true) = i + 1) with
    | none => rfl
    | some y =>
      obtain ⟨hyL, hy1, -⟩ := (find?_eq_some_iff_idxOf hLnd).mp hf1
      have hy1' : I.idOf ws r ((y, false), true) = i + 1 := by simpa using hy1
      have hst : StepOrbit (Expr.endPartner ws listOne tsrc r) ((x, false), false) ((y, false), true) :=
        (I.eq_iff ws r hr hrail _ _ hxoff (Expr.offRailEnd_of_mem_capLetters hyL false) hunm).mp
          (by rw [hidx, hy1'])
      have hne : x ≠ y := by
        rintro rfl
        exact Expr.not_stepOrbit_swap_of_inner hnd hL hT hC hin false false hst
      have hlt : (Expr.capLetters ws rail r).idxOf x < (Expr.capLetters ws rail r).idxOf y := by
        rcases lt_trichotomy ((Expr.capLetters ws rail r).idxOf x) ((Expr.capLetters ws rail r).idxOf y)
          with h | h | h
        · exact h
        · exact absurd ((List.idxOf_inj hxL).mp h) hne
        · exact absurd hst (hmin y hyL h).2
      simp [selectCut, (hord hxL hyL).mp hlt]

/-- **The selected letters are the cuts**, each selected once, when the identifiers are counted. -/
theorem mem_filterMap_selectCut (I : OrbitIds listOne tsrc rail) (hrail : ∀ a, rail (dualLetter a) = rail a)
    {ws : WordProgram} {r : SymPlGH.Record.Direct.Expr} (hr : r.CircleTyped ws listOne tsrc) {d : ℕ}
    (hd : I.count ws r ≤ d) (x : ℕ × ℕ) :
    x ∈ (capFirsts (I.idOf ws r) ws rail r d).filterMap (selectCut (Expr.capAddrs r)) ↔
      x ∈ Expr.circleCutsOf ws listOne tsrc rail r := by
  unfold capFirsts
  rw [List.filterMap_map, List.mem_filterMap]
  constructor
  · rintro ⟨i, -, hi⟩
    exact ((selectCut_iff I hrail hr i x).mp hi).1
  · intro hxc
    have hxL := ((Expr.mem_circleCutsOf ws listOne tsrc rail).mp hxc).1
    have hxoff := Expr.offRailEnd_of_mem_capLetters hxL false
    have hunm := Expr.not_orbitMarked_of_mem_circleCutsOf hr.nodup hr.once hr.labels.choose_spec hr.typed hr.tables
      hrail hxc false false
    have hne : I.idOf ws r ((x, false), false) ≠ 0 := fun h => hunm ((I.zero_iff ws r hr hrail _ hxoff).mp h)
    have hle := I.le_count ws r hr hrail ((x, false), false) hxoff
    refine ⟨I.idOf ws r ((x, false), false) - 1, List.mem_range.mpr (by omega), ?_⟩
    exact (selectCut_iff I hrail hr _ x).mpr ⟨hxc, by omega⟩

/-- The selected cuts of the first read cap letters have no repeats. -/
theorem nodup_filterMap_selectCut (I : OrbitIds listOne tsrc rail) (hrail : ∀ a, rail (dualLetter a) = rail a)
    {ws : WordProgram} {r : SymPlGH.Record.Direct.Expr} (hr : r.CircleTyped ws listOne tsrc) (d : ℕ) :
    ((capFirsts (I.idOf ws r) ws rail r d).filterMap (selectCut (Expr.capAddrs r))).Nodup := by
  unfold capFirsts
  rw [List.filterMap_map]
  refine List.Nodup.filterMap ?_ List.nodup_range
  intro i j x hi hj
  have h1 := ((selectCut_iff I hrail hr i x).mp hi).2
  have h2 := ((selectCut_iff I hrail hr j x).mp hj).2
  omega

/-- **The cuts of the circles of a recipe are the selected letters in the order of the read cap letters**
(Lemma 14.34). -/
theorem ownerCuts_capFirsts (I : OrbitIds listOne tsrc rail) (hrail : ∀ a, rail (dualLetter a) = rail a)
    {ws : WordProgram} {r : SymPlGH.Record.Direct.Expr} (hr : r.CircleTyped ws listOne tsrc) {d : ℕ}
    (hd : I.count ws r ≤ d) :
    ownerCuts (Expr.capAddrs r) (capFirsts (I.idOf ws r) ws rail r d) = Expr.circleCutsOf ws listOne tsrc rail r := by
  have hcnd : (Expr.capAddrs r).Nodup := hr.nodup.sublist (Expr.capAddrs_sublist r)
  have hsub : ∀ x ∈ (capFirsts (I.idOf ws r) ws rail r d).filterMap (selectCut (Expr.capAddrs r)),
      x ∈ Expr.capLetters ws rail r := fun x hx =>
    ((Expr.mem_circleCutsOf ws listOne tsrc rail).mp ((mem_filterMap_selectCut I hrail hr hd x).mp hx)).1
  have hpw := Expr.capLetters_pairwise (ws := ws) (rail := rail) hcnd
  have hso := Expr.capLt_strictOn (ws := ws) (rail := rail) (r := r) (l := Expr.capLetters ws rail r) fun _ h => h
  have hLnd : (Expr.capLetters ws rail r).Nodup :=
    hpw.imp_of_mem fun hx _ hxy he => by
      rw [he, hso.irrefl _ (by rwa [← he])] at hxy
      exact absurd hxy (by simp)
  unfold ownerCuts
  refine rankSort_eq_of_pairwise (Expr.capLt_strictOn hsub) (nodup_filterMap_selectCut I hrail hr d) ?_ ?_
  · refine (List.perm_ext_iff_of_nodup (hLnd.filter _) (nodup_filterMap_selectCut I hrail hr d)).mpr fun x => ?_
    rw [mem_filterMap_selectCut I hrail hr hd x]
    rfl
  · exact hpw.filter _

/-- **There are at most twice as many identifiers as cuts.** -/
theorem count_le (I : OrbitIds listOne tsrc rail) (hrail : ∀ a, rail (dualLetter a) = rail a)
    {ws : WordProgram} {r : SymPlGH.Record.Direct.Expr} (hr : r.CircleTyped ws listOne tsrc) :
    I.count ws r ≤ 2 * (Expr.circleCutsOf ws listOne tsrc rail r).length := by
  classical
  obtain ⟨lab, hL⟩ := hr.labels
  have hsub : Finset.Icc 1 (I.count ws r) ⊆ ((Expr.circleCutsOf ws listOne tsrc rail r).toFinset ×ˢ
      (Finset.univ : Finset Bool)).image fun cv => I.idOf ws r ((cv.1, false), cv.2) := by
    intro i hi
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hi
    obtain ⟨t, ht, hti⟩ := I.attained ws r hr hrail i h1 h2
    have hunm : ¬ OrbitMarked (Expr.endPartner ws listOne tsrc r) t := fun hm =>
      absurd ((I.zero_iff ws r hr hrail t ht).mpr hm) (by omega)
    obtain ⟨⟨c, v⟩, ⟨hc, hcv⟩, -⟩ :=
      Expr.existsUnique_cut_of_unmarked hr.nodup hr.once hL hr.typed hr.tables hrail ht hunm
    have hcoff := Expr.offRailEnd_of_mem_capLetters ((Expr.mem_circleCutsOf ws listOne tsrc rail).mp hc).1 false
    have hcunm := Expr.not_orbitMarked_of_mem_circleCutsOf hr.nodup hr.once hL hr.typed hr.tables hrail hc false v
    refine Finset.mem_image.mpr ⟨(c, v), Finset.mem_product.mpr ⟨List.mem_toFinset.mpr hc, Finset.mem_univ _⟩, ?_⟩
    rw [(I.eq_iff ws r hr hrail _ _ hcoff ht hcunm).mpr hcv, hti]
  have hc1 := Finset.card_le_card hsub
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hc1
  refine hc1.trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_product, Finset.card_univ, Fintype.card_bool]
  have := List.toFinset_card_le (Expr.circleCutsOf ws listOne tsrc rail r)
  omega

end Select

/-! ## The cuts of a state -/

/-- **The cuts of the circles inside the owners of a state from the identifiers**, every owner read with the first
read cap letters of the identifiers below `d`, owner by owner in node order. -/
def stateCuts (idOf : WordProgram → SymPlGH.Record.Direct.Expr → ((ℕ × ℕ) × Bool) × Bool → ℕ)
    (rail : Letter → Bool) (d : ℕ) (p : MacroState) : List (ℕ × ℕ) :=
  p.1.2.2.flatMap fun v => match v.1 with
    | .inl _ => []
    | .inr r => ownerCuts (Expr.capAddrs r) (capFirsts (idOf p.1.1 r) p.1.1 rail r d)

/-- The length of `f a` is at most the length of the flat map over a list containing `a`. -/
theorem length_le_length_flatMap {α β : Type} (f : α → List β) {a : α} :
    ∀ {l : List α}, a ∈ l → (f a).length ≤ (l.flatMap f).length
  | b :: l, h => by
    rw [List.flatMap_cons, List.length_append]
    rcases List.mem_cons.mp h with rfl | h'
    · omega
    · have := length_le_length_flatMap f h'
      omega

/-- **The cuts of a state from the identifiers are the cuts of its circles**, when the owners are typed for their
circles and the cuts are at most half the bound of the identifiers. -/
theorem stateCuts_eq {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool}
    (I : OrbitIds listOne tsrc rail) (hrail : ∀ a, rail (dualLetter a) = rail a) {p : MacroState}
    (hp : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → r.CircleTyped p.1.1 listOne tsrc) {d : ℕ}
    (hd : 2 * (circleCuts listOne tsrc rail p).length ≤ d) :
    stateCuts I.idOf rail d p = circleCuts listOne tsrc rail p := by
  unfold stateCuts
  refine List.flatMap_congr fun v hv => ?_
  obtain ⟨kind, row⟩ := v
  cases kind with
  | inl l => rfl
  | inr r =>
    have hle : (Expr.circleCutsOf p.1.1 listOne tsrc rail r).length ≤ (circleCuts listOne tsrc rail p).length :=
      length_le_length_flatMap (nodeCircleCuts listOne tsrc rail p.1.1) hv
    have hr := hp _ hv r rfl
    exact ownerCuts_capFirsts I hrail hr ((count_le I hrail hr).trans
      (show 2 * (Expr.circleCutsOf p.1.1 listOne tsrc rail r).length ≤ d by omega))

end SymPlGH.Record.Direct
