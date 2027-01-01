module

public import SymPlGH.Even.Direct.EndBands
public import SymPlGH.Even.Direct.BandMarkOne
public import SymPlGH.Even.Direct.TerminalSegs
public import SymPlGH.Algorithm.Bands.FirstReturn

/-!
# The strand of a letter found on one marked orbit

Lemma 14.34 (the positions are computed from the finished diagram, without
scanning the expanded list). On the band system of the doubled ends of a recipe with no letter on the rails, one
state of a letter is marked alone (`System.markOne`): the marked coordinates are the states of the orbit of that state
(`markOne_marked_iff`). So the first place of the target on the strand of the letter is the first marked end of the
target (`portIndex_eq_find`), the first letter of its strand is the first letter with a marked state at its first end
(`strandRep_eq_find`), and the ends without a partner on its strand are the marked ones among the marked coordinates of
the system (`mem_freeHits_iff`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Algorithm.Bands.System

open Classical in
/-- **The first marked coordinate of a system on a list of coordinates.** -/
def firstHit (S : System Bool) (l : List ℕ) : Option ℕ := l.find? fun c => decide (c < S.size ∧ S.Marked c)

end SymPlGH.Algorithm.Bands.System

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Algorithm.Bands

/-! ## Lists -/

/-- The first entry of a list with a property, read as its index. -/
theorem find?_map_idxOf {p : ℕ → Bool} : ∀ L : List ℕ,
    (L.find? p).map L.idxOf = (List.range L.length).find? fun k => p (L.getD k 0)
  | [] => rfl
  | a :: L => by
      rw [List.find?_cons, List.length_cons, List.range_succ_eq_map, List.find?_cons]
      simp only [List.getD_cons_zero]
      cases hpa : p a
      · simp only
        rw [List.find?_map]
        have e : ((fun k => p ((a :: L).getD k 0)) ∘ Nat.succ) = fun k => p (L.getD k 0) := by
          funext k
          simp
        rw [e, ← find?_map_idxOf L]
        cases hf : L.find? p with
        | none => rfl
        | some c =>
            have hc : p c = true := List.find?_some hf
            have hne : a ≠ c := by
              rintro rfl
              rw [hpa] at hc
              exact Bool.false_ne_true hc
            simp [List.idxOf_cons, hne]
      · simp

/-- Two properties agreeing on a list find one entry. -/
theorem find?_congr_mem {α : Type} {p q : α → Bool} : ∀ {l : List α}, (∀ a ∈ l, p a = q a) → l.find? p = l.find? q
  | [], _ => rfl
  | a :: l, h => by
      rw [List.find?_cons, List.find?_cons, h a List.mem_cons_self,
        find?_congr_mem fun b hb => h b (List.mem_cons_of_mem _ hb)]

/-- The first entry of a list with a property, through its index. -/
theorem find?_eq_map_getD {α : Type} (d : α) {p : α → Bool} : ∀ L : List α,
    L.find? p = ((List.range L.length).find? fun k => p (L.getD k d)).map fun k => L.getD k d
  | [] => rfl
  | a :: L => by
      rw [List.find?_cons, List.length_cons, List.range_succ_eq_map, List.find?_cons]
      simp only [List.getD_cons_zero]
      cases p a
      · simp only
        rw [List.find?_map, find?_eq_map_getD d L, Option.map_map]
        have e : ((fun k => p ((a :: L).getD k d)) ∘ Nat.succ) = fun k => p (L.getD k d) := by
          funext k
          simp
        rw [e]
        rfl
      · rfl

/-- The first entry of a list of pairs of numbers `i, 2n + i` with a property, read through a map giving both numbers
of a pair one value. -/
theorem find?_pairs_map {α : Type} (n : ℕ) (q : ℕ → Bool) (g f : ℕ → α) (Lk : ℕ → Bool)
    (hg0 : ∀ i < n, g i = f i) (hg1 : ∀ i < n, g (2 * n + i) = f i) (hL : ∀ i < n, Lk i = (q i || q (2 * n + i))) :
    ∀ l : List ℕ, (∀ i ∈ l, i < n) → ((l.flatMap fun i => [i, 2 * n + i]).find? q).map g = (l.find? Lk).map f
  | [], _ => rfl
  | i :: l, hl => by
      have hi : i < n := hl i List.mem_cons_self
      have ih := find?_pairs_map n q g f Lk hg0 hg1 hL l fun j hj => hl j (List.mem_cons_of_mem _ hj)
      rw [List.flatMap_cons, List.find?_append]
      simp only [List.find?_cons, List.find?_nil, hL i hi]
      cases hq0 : q i
      · cases hq1 : q (2 * n + i)
        · simpa using ih
        · simp [hg1 i hi]
      · simp [hg0 i hi]

namespace Expr

variable {ws : WordProgram} {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {r : SymPlGH.Record.Direct.Expr}

/-! ## No letter on the rails -/

/-- With no letter on the rails every letter is retained. -/
theorem retained_noRail (ws : WordProgram) (r : SymPlGH.Record.Direct.Expr) :
    retained ws (fun _ => false) r = positions ws r := by
  simp [retained]

/-- Without rails an end is off the rails exactly when it is at a position. -/
theorem offRailEnd_noRail {e : (ℕ × ℕ) × Bool} : OffRailEnd ws (fun _ => false) r e ↔ e.1 ∈ positions ws r :=
  ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩

/-- Without rails duals are off the rails as well. -/
theorem noRail_dual (a : Letter) : (fun _ : Letter => false) (dualLetter a) = (fun _ : Letter => false) a := rfl

/-- **The states of a recipe typed for its circles return to themselves**, so the orbit relation is symmetric. -/
theorem stepOrbit_comm (hr : r.CircleTyped ws listOne tsrc) {s t : ((ℕ × ℕ) × Bool) × Bool}
    (hs : s.1.1 ∈ positions ws r) (h : StepOrbit (endPartner ws listOne tsrc r) s t) :
    StepOrbit (endPartner ws listOne tsrc r) t s :=
  h.symm (endStep_returns (partners_involutive hr.nodup hr.once) (offRailEnd_finite ws (fun _ => false) r)
    (offRailEnd_partner (rail := fun _ => false) hr.labels.choose_spec hr.typed hr.tables noRail_dual) (s := s)
    (offRailEnd_noRail.mpr hs))

/-- **A strand with an end without a partner has one orbit through it**: every state of a letter of the strand reaches
the state of that end with the kind of its missing partner. -/
theorem stepOrbit_freeEnd (hr : r.CircleTyped ws listOne tsrc) {s : ((ℕ × ℕ) × Bool) × Bool}
    (hs : s.1.1 ∈ positions ws r) {e : (ℕ × ℕ) × Bool} (hl : Linked ws listOne tsrc r s.1.1 e.1)
    (he : joinPartner ws listOne tsrc r e = none) : StepOrbit (endPartner ws listOne tsrc r) (e, false) s := by
  have hcl : EndClass (endPartner ws listOne tsrc r) s.1 e := by
    obtain ⟨⟨x, a⟩, u⟩ := s
    obtain ⟨y, b⟩ := e
    exact (endClass_iff_linked hr.nodup a b).mpr hl
  have h := (stepOrbit_swap_of_missing (partners_involutive hr.nodup hr.once)
    (offRailEnd_finite ws (fun _ => false) r)
    (offRailEnd_partner (rail := fun _ => false) hr.labels.choose_spec hr.typed hr.tables noRail_dual) (s := s)
    (offRailEnd_noRail.mpr hs)
    hcl (u := false) (by simpa [endPartner] using he)).2
  exact stepOrbit_comm hr hs h

/-! ## One marked state -/

variable (TP : TablePieces listOne tsrc)

/-- **The band system with no letter on the rails** is well formed, of size four times the number of letters. -/
theorem endBands_noRail (hr : r.CircleTyped ws listOne tsrc) :
    (endBands ws (fun _ => false) TP r).WF ∧
      (endBands ws (fun _ => false) TP r).size = 4 * (positions ws r).length := by
  obtain ⟨hwf, hsize, -⟩ := endBands_spec (TP := TP) (rail := fun _ => false) hr noRail_dual
  rw [retained_noRail] at hsize
  exact ⟨hwf, hsize⟩

/-- The state coordinate of a state at a position is below the size of the band system. -/
theorem stateCoord_noRail_lt (hr : r.CircleTyped ws listOne tsrc) {s : ((ℕ × ℕ) × Bool) × Bool}
    (hs : s.1.1 ∈ positions ws r) :
    stateCoord ws (fun _ => false) r s < (endBands ws (fun _ => false) TP r).size := by
  rw [(endBands_noRail TP hr).2, ← retained_noRail ws r]
  exact stateCoord_lt (by rw [retained_noRail]; exact hs)

/-- **One state marked alone**: a state is marked exactly when it reaches the marked state. -/
theorem markOne_marked_iff (hr : r.CircleTyped ws listOne tsrc) {s t : ((ℕ × ℕ) × Bool) × Bool}
    (hs : s.1.1 ∈ positions ws r) (ht : t.1.1 ∈ positions ws r) :
    ((endBands ws (fun _ => false) TP r).markOne (stateCoord ws (fun _ => false) r s)).Marked
        (stateCoord ws (fun _ => false) r t) ↔ StepOrbit (endPartner ws listOne tsrc r) t s := by
  have hwf := (endBands_noRail TP hr).1
  obtain ⟨-, -, -, hmark⟩ := System.markOne_spec hwf (stateCoord_noRail_lt TP hr hs)
  rw [hmark _ (stateCoord_noRail_lt TP hr ht)]
  exact (bandModel_laws (ws := ws) (rail := fun _ => false) (TP := TP) hr noRail_dual).sameOrbit_iff hr noRail_dual
    (offRailEnd_noRail.mpr ht) (offRailEnd_noRail.mpr hs)

/-- After marking one state coordinate, the end band system without rails has size four times the
    number of positions of the recipe. -/
theorem size_markOne_noRail (hr : r.CircleTyped ws listOne tsrc) {s : ((ℕ × ℕ) × Bool) × Bool}
    (hs : s.1.1 ∈ positions ws r) :
    ((endBands ws (fun _ => false) TP r).markOne (stateCoord ws (fun _ => false) r s)).size =
      4 * (positions ws r).length := by
  obtain ⟨-, h, -⟩ := System.markOne_spec (endBands_noRail TP hr).1 (stateCoord_noRail_lt TP hr hs)
  rw [h, (endBands_noRail TP hr).2]

variable (ws) in
/-- **The system marked alone at the first end of a letter followed through it**: the band system of the doubled ends
of a recipe with no letter on the rails, every mark cleared and that state marked. -/
def strandMarks (r : SymPlGH.Record.Direct.Expr) (x : ℕ × ℕ) : System Bool :=
  (endBands ws (fun _ => false) TP r).markOne (stateCoord ws (fun _ => false) r ((x, false), true))

/-! ## The first place of the target on a strand -/

/-- The numbers of the ends of the target of a recipe with the kind of their missing partner. -/
def tgtEndCoords (ws : WordProgram) (r : SymPlGH.Record.Direct.Expr) : List ℕ :=
  (tgtEnds ws r).map fun e => stateCoord ws (fun _ => false) r (e, false)

open Classical in
/-- **The first place of the target on the strand of a letter is its first marked end**, with the first end of the
letter followed through the letter marked alone. -/
theorem portIndex_eq_find (hr : r.CircleTyped ws listOne tsrc) {x : ℕ × ℕ} (hx : x ∈ positions ws r) :
    ((strandMarks ws TP r x).firstHit (tgtEndCoords ws r)).map (tgtEndCoords ws r).idxOf =
      portIndex listOne tsrc ws r x := by
  unfold System.firstHit portIndex strandMarks
  rw [find?_map_idxOf]
  have hlen : (tgtEndCoords ws r).length = (r.tgtPos ws).length := by simp [tgtEndCoords, tgtEnds]
  rw [hlen]
  refine find?_congr_mem fun k hk => ?_
  have hk' : k < (r.tgtPos ws).length := List.mem_range.mp hk
  obtain ⟨⟨y, b⟩, hyb⟩ : ∃ yb, (r.tgtPos ws)[k]? = some yb := ⟨_, List.getElem?_eq_getElem hk'⟩
  have hend := tgtEnds_of_tgtPos ws hyb
  have hmem : ((y, !b) : (ℕ × ℕ) × Bool) ∈ tgtEnds ws r := List.mem_of_getElem? hend
  have hy : y ∈ positions ws r := mem_positions_of_tgtEnds ws hmem
  have hget : (tgtEndCoords ws r).getD k 0 = stateCoord ws (fun _ => false) r (((y, !b), false)) := by
    unfold tgtEndCoords
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, hend]
    rfl
  rw [hget, size_markOne_noRail TP hr (s := ((x, false), true)) hx]
  have hlt : stateCoord ws (fun _ => false) r (((y, !b), false)) < 4 * (positions ws r).length := by
    rw [← (endBands_noRail TP hr).2]
    exact stateCoord_noRail_lt TP hr hy
  have key : ((endBands ws (fun _ => false) TP r).markOne (stateCoord ws (fun _ => false) r ((x, false), true))).Marked
      (stateCoord ws (fun _ => false) r (((y, !b), false))) ↔ Linked ws listOne tsrc r x y := by
    rw [markOne_marked_iff TP hr (s := ((x, false), true)) hx hy]
    constructor
    · intro h
      exact Relation.EqvGen.symm _ _ (linked_of_stepOrbit h)
    · intro h
      exact stepOrbit_freeEnd hr (s := ((x, false), true)) hx h
        (joinPartner_boundary ws listOne tsrc r hr.nodup _ (Or.inr hmem))
  have rhs : (∃ y' b', (r.tgtPos ws)[k]? = some (y', b') ∧ r.Linked ws listOne tsrc x y') ↔
      Linked ws listOne tsrc r x y := by
    rw [hyb]
    constructor
    · rintro ⟨y', b', h, hl⟩
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
      exact hl
    · exact fun h => ⟨y, b, rfl, h⟩
  simp only [hlt, true_and, key, rhs]

/-! ## The first letter of a strand -/

/-- The numbers of the states of the first ends of the letters, by letter. -/
def firstEndCoords (n : ℕ) : List ℕ := (List.range n).flatMap fun i => [i, 2 * n + i]

open Classical in
/-- **The first letter of the strand of a letter is the first letter with a marked state at its first end**, with the
first end of the letter followed through the letter marked alone. -/
theorem strandRep_eq_find (hr : r.CircleTyped ws listOne tsrc) {x : ℕ × ℕ} (hx : x ∈ positions ws r) :
    (((strandMarks ws TP r x).firstHit (firstEndCoords (positions ws r).length)).map
      (retainedAt ws (fun _ => false) r)).getD x = strandRep listOne tsrc ws r x := by
  set n := (positions ws r).length with hn
  set M := strandMarks ws TP r x with hM
  have hsize : M.size = 4 * n := size_markOne_noRail TP hr (s := ((x, false), true)) hx
  -- the two states of the first end of a letter
  have hcoord : ∀ i < n, ∀ u : Bool, stateCoord ws (fun _ => false) r ((((positions ws r).getD i (0, 0)), false), u) =
      (if u then 2 * n else 0) + i := by
    intro i hi u
    have hnd : (retained ws (fun _ => false) r).Nodup := nodup_retained hr.nodup
    rw [retained_noRail] at hnd
    unfold stateCoord endCoord
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, retained_noRail]
    rw [List.getD_eq_getElem _ _ hi, idxOf_getElem_of_nodup hnd hi]
  have hgetmem : ∀ i < n, (positions ws r).getD i (0, 0) ∈ positions ws r := fun i hi => by
    rw [List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem hi
  have hret : ∀ i < n, (positions ws r).getD i (0, 0) ∈ retained ws (fun _ => false) r := fun i hi => by
    rw [retained_noRail]
    exact hgetmem i hi
  -- a letter is on the strand exactly when a state of its first end is marked
  have hletter : ∀ i < n, decide (Linked ws listOne tsrc r x ((positions ws r).getD i (0, 0))) =
      (decide (i < M.size ∧ M.Marked i) || decide (2 * n + i < M.size ∧ M.Marked (2 * n + i))) := by
    intro i hi
    have h0 := hcoord i hi false
    have h1 := hcoord i hi true
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at h0 h1
    have hy := hgetmem i hi
    have hm0 : M.Marked i ↔ StepOrbit (endPartner ws listOne tsrc r)
        (((positions ws r).getD i (0, 0), false), false) ((x, false), true) := by
      have := markOne_marked_iff TP hr (s := ((x, false), true)) hx
        (t := (((positions ws r).getD i (0, 0), false), false)) hy
      rw [h0] at this
      exact this
    have hm1 : M.Marked (2 * n + i) ↔ StepOrbit (endPartner ws listOne tsrc r)
        (((positions ws r).getD i (0, 0), false), true) ((x, false), true) := by
      have := markOne_marked_iff TP hr (s := ((x, false), true)) hx
        (t := (((positions ws r).getD i (0, 0), false), true)) hy
      rw [h1] at this
      exact this
    have hl0 : i < M.size := by rw [hsize]; omega
    have hl1 : 2 * n + i < M.size := by rw [hsize]; omega
    simp only [hl0, hl1, true_and, hm0, hm1]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · intro h
      rcases stepOrbit_of_linked (rail := fun _ => false) hr.nodup hr.once hr.labels.choose_spec hr.typed hr.tables
          noRail_dual (a := false) (offRailEnd_noRail.mpr hx) h true false false with h' | h'
      · exact Or.inl (stepOrbit_comm hr hx h')
      · exact Or.inr (stepOrbit_comm hr hx h')
    · rintro (h | h)
      · exact Relation.EqvGen.symm _ _ (linked_of_stepOrbit h)
      · exact Relation.EqvGen.symm _ _ (linked_of_stepOrbit h)
  -- the search over the letters
  have hg0 : ∀ i < n, retainedAt ws (fun _ => false) r i = (positions ws r).getD i (0, 0) := by
    intro i hi
    have h0 := hcoord i hi false
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at h0
    have := retainedAt_stateCoord (hret i hi) false
    rw [h0] at this
    exact this
  have hg1 : ∀ i < n, retainedAt ws (fun _ => false) r (2 * n + i) = (positions ws r).getD i (0, 0) := by
    intro i hi
    have h1 := hcoord i hi true
    simp only [↓reduceIte] at h1
    have := retainedAt_stateCoord (hret i hi) true
    rw [h1] at this
    exact this
  have hpos : r.addresses.flatMap (posWord ws) = positions ws r := rfl
  unfold System.firstHit firstEndCoords strandRep
  rw [hpos, find?_eq_map_getD (0, 0) (positions ws r),
    find?_pairs_map n _ (retainedAt ws (fun _ => false) r) (fun i => (positions ws r).getD i (0, 0)) _ hg0 hg1
      hletter (List.range n) fun i hi => List.mem_range.mp hi]

end Expr

end SymPlGH.Record.Direct
