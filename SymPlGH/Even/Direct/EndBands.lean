module

public import SymPlGH.Even.Direct.EndPiecesLaws
public import SymPlGH.Algorithm.Bands.IdsRun

/-!
# The band system of the doubled ends of a recipe

Lemma 14.37 with the interval calculation on the doubled ends: the states
`(e, u)` of the ends off the rails, an end and the kind of partner to follow next, sent to `(P_u(e), 1 − u)` with
`P_u(e) = e` at a missing partner, numbered by `Expr.stateCoord`, form a band system (`Expr.endBands`): the normalized
pieces of the joins and the gaps (marked) on the states of the first kind, the two letter bands on the others. The
interval calculation of operation 1 on it gives identifiers of the orbits of the doubled ends.

* `Expr.endBands_spec`: the system is well formed, of size `4R`, its permutation is conjugate by the numbering to the
  step of the doubled ends, and a number is marked exactly when its state has no partner of its kind;
* `Expr.bandModel`, `Expr.bandModel_laws`: the numbered model of the recipe and its laws (`OrbitModel.Laws`), from
  `endBands_spec` and `idWord_spec`;
* `bandOrbitIds`: identifiers of the orbits of the doubled ends of every recipe typed for its circles
  (`orbitIdsOfModels`), and the first read cap letters of the identifiers read off two first-occurrence searches over
  the cap blocks (`Expr.capFirsts_band`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Algorithm.Bands

namespace Expr

variable (ws : WordProgram) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool)

/-- The end off the rails with a number. -/
def endAt (r : SymPlGH.Record.Direct.Expr) (c : ℕ) : (ℕ × ℕ) × Bool :=
  if c < (retained ws rail r).length then ((retained ws rail r).getD c (0, 0), false)
  else ((retained ws rail r).getD (c - (retained ws rail r).length) (0, 0), true)

/-- **The partner through a join on the numbers of the ends off the rails.** -/
def partnerOnCoords (r : SymPlGH.Record.Direct.Expr) (c : ℕ) : Option ℕ :=
  if c < 2 * (retained ws rail r).length then
    (joinPartner ws listOne tsrc r (endAt ws rail r c)).map (endCoord ws rail r)
  else none

/-- **The band system of the doubled ends off the rails of a recipe**: the normalized pieces of its joins, doubled. -/
def endBands {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} (TP : TablePieces listOne tsrc)
    (r : SymPlGH.Record.Direct.Expr) : System Bool :=
  doubled (retained ws rail r).length (normalize (joinPieces ws rail TP r r))

variable {ws listOne tsrc rail}

/-- The end at the coordinate of a retained end is that end. -/
theorem endAt_endCoord {r : SymPlGH.Record.Direct.Expr} {e : (ℕ × ℕ) × Bool} (he : e.1 ∈ retained ws rail r) :
    endAt ws rail r (endCoord ws rail r e) = e := by
  have hlt := idxOf_lt_of_mem he
  obtain ⟨x, b⟩ := e
  simp only at he hlt
  have hx : (retained ws rail r).getD ((retained ws rail r).idxOf x) (0, 0) = x := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some, List.getElem_idxOf hlt]
  unfold endAt endCoord
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    rw [ite_eq_left hlt, hx]
  · simp only [↓reduceIte]
    rw [ite_eq_right (by omega), Nat.add_sub_cancel_left, hx]

/-- Every coordinate below twice the retained count is the coordinate of a retained end. -/
theorem endAt_spec {r : SymPlGH.Record.Direct.Expr} (hnd : r.addresses.Nodup) {c : ℕ}
    (hc : c < 2 * (retained ws rail r).length) :
    (endAt ws rail r c).1 ∈ retained ws rail r ∧ endCoord ws rail r (endAt ws rail r c) = c := by
  obtain ⟨e, he, rfl⟩ := exists_endCoord (ws := ws) (rail := rail) hnd hc
  rw [endAt_endCoord he]
  exact ⟨he, rfl⟩

/-- A circle-typed recipe preserves the rails, when duals have the same rail. -/
theorem railPres_of_circleTyped {r : SymPlGH.Record.Direct.Expr} (hr : r.CircleTyped ws listOne tsrc)
    (hrail : ∀ a, rail (dualLetter a) = rail a) : RailPres ws listOne tsrc rail r :=
  fun _ _ hJ => rail_eq_of_joinPartner hr.labels.choose_spec hr.typed hr.tables hrail hJ

/-- **The pieces of the joins are consistent with the partner on the numbers.** -/
theorem consistent_joinPieces {TP : TablePieces listOne tsrc} {r : SymPlGH.Record.Direct.Expr}
    (hnd : r.addresses.Nodup) (hT : r.TablesOnce ws listOne tsrc) (hrp : RailPres ws listOne tsrc rail r) :
    Consistent (2 * (retained ws rail r).length) (partnerOnCoords ws listOne tsrc rail r)
      (joinPieces ws rail TP r r) where
  agree p hp x y hxy := by
    obtain ⟨e, e', he, rfl, hJ, rfl⟩ := joinPieces_agree r hnd hT (fun _ hw => hw) hrp p hp x y hxy
    refine ⟨endCoord_lt he, ?_⟩
    unfold partnerOnCoords
    rw [ite_eq_left (endCoord_lt he), endAt_endCoord he, hJ]
    rfl
  cover x hx hQ := by
    obtain ⟨he, hex⟩ := endAt_spec (ws := ws) (rail := rail) hnd hx
    have hJ : joinPartner ws listOne tsrc r (endAt ws rail r x) ≠ none := by
      intro hn
      unfold partnerOnCoords at hQ
      rw [ite_eq_left hx, hn] at hQ
      exact hQ rfl
    obtain ⟨p, hp, hin⟩ := joinPieces_cover (TP := TP) r hnd (fun _ hw => hw) hrp _ he hJ
    rw [hex] at hin
    exact ⟨p, hp, hin⟩

/-- **The partner on the numbers is a partial involution.** -/
theorem partialInvol_partnerOnCoords {r : SymPlGH.Record.Direct.Expr} (hnd : r.addresses.Nodup)
    (hT : r.TablesOnce ws listOne tsrc) (hrp : RailPres ws listOne tsrc rail r) :
    PartialInvol (2 * (retained ws rail r).length) (partnerOnCoords ws listOne tsrc rail r) := by
  intro x hx y hy
  obtain ⟨he, hex⟩ := endAt_spec (ws := ws) (rail := rail) hnd hx
  unfold partnerOnCoords at hy
  rw [ite_eq_left hx] at hy
  obtain ⟨e', hJ, rfl⟩ := Option.map_eq_some_iff.mp hy
  have he' := retained_of_partner (fun _ hw => hw) hrp he hJ
  refine ⟨endCoord_lt he', ?_⟩
  unfold partnerOnCoords
  rw [ite_eq_left (endCoord_lt he'), endAt_endCoord he', joinPartner_inv ws listOne tsrc r hnd hT hJ]
  simp only [Option.map_some, hex]

/-- **The band system of the doubled ends**: well formed, of size `4R`, conjugate by the numbering to the step of the
doubled ends, marked exactly at the states without a partner of their kind. -/
theorem endBands_spec {TP : TablePieces listOne tsrc} {r : SymPlGH.Record.Direct.Expr}
    (hr : r.CircleTyped ws listOne tsrc) (hrail : ∀ a, rail (dualLetter a) = rail a) :
    (endBands ws rail TP r).WF ∧ (endBands ws rail TP r).size = 4 * (retained ws rail r).length ∧
      ∀ s : ((ℕ × ℕ) × Bool) × Bool, OffRailEnd ws rail r s.1 →
        (endBands ws rail TP r).perm (stateCoord ws rail r s) =
            stateCoord ws rail r (endStep (endPartner ws listOne tsrc r) s) ∧
          ((endBands ws rail TP r).markAt (stateCoord ws rail r s) = true ↔
            endPartner ws listOne tsrc r s.2 s.1 = none) := by
  have hrp := railPres_of_circleTyped hr hrail
  obtain ⟨hlaws, hmap⟩ := normalize_spec (consistent_joinPieces (TP := TP) hr.nodup hr.once hrp)
    (partialInvol_partnerOnCoords hr.nodup hr.once hrp)
  obtain ⟨hwf, hsize, hfirst, hsecond⟩ := doubled_spec hlaws
  refine ⟨hwf, hsize, ?_⟩
  rintro ⟨e, u⟩ hs
  have he : e ∈ {e | e.1 ∈ retained ws rail r} := offRailEnd_iff.mp hs
  have he' : e.1 ∈ retained ws rail r := he
  have hc := endCoord_lt he'
  cases u
  · have hst : stateCoord ws rail r (e, false) = endCoord ws rail r e := by
      unfold stateCoord
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    have hQ : partnerOnCoords ws listOne tsrc rail r (endCoord ws rail r e) =
        (joinPartner ws listOne tsrc r e).map (endCoord ws rail r) := by
      unfold partnerOnCoords
      rw [ite_eq_left hc, endAt_endCoord he']
    obtain ⟨hp1, hp2⟩ := hfirst _ hc
    rw [hmap _ hc, hQ] at hp1 hp2
    refine ⟨?_, ?_⟩
    · show (endBands ws rail TP r).perm _ = _
      unfold endBands
      rw [hst, hp1]
      unfold stateCoord endStep endPartner
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      cases hJ : joinPartner ws listOne tsrc r e with
      | none => rfl
      | some e' => rfl
    · show (endBands ws rail TP r).markAt _ = true ↔ _
      unfold endBands
      rw [hst, hp2]
      unfold endPartner
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases joinPartner ws listOne tsrc r e with
      | none => simp
      | some e' => simp
  · have hst : stateCoord ws rail r (e, true) = 2 * (retained ws rail r).length + endCoord ws rail r e := by
      unfold stateCoord
      simp only [↓reduceIte]
    obtain ⟨hp1, hp2⟩ := hsecond _ hc
    refine ⟨?_, ?_⟩
    · show (endBands ws rail TP r).perm _ = _
      unfold endBands
      rw [hst, hp1]
      unfold endStep endPartner
      simp only [↓reduceIte, Option.getD_some, Bool.not_true]
      unfold stateCoord
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      exact (endCoord_flip he').symm
    · show (endBands ws rail TP r).markAt _ = true ↔ _
      unfold endBands
      rw [hst, hp2]
      unfold endPartner
      simp

/-! ## The numbered model and its laws -/

variable (ws rail) in
/-- **The numbered model of the doubled ends of a recipe** from its band system. -/
def bandModel (TP : TablePieces listOne tsrc) (r : SymPlGH.Record.Direct.Expr) : OrbitModel where
  size := 4 * (retained ws rail r).length
  coord := stateCoord ws rail r
  perm := (endBands ws rail TP r).perm
  mark := (endBands ws rail TP r).markAt
  ids := idAt (endBands ws rail TP r)
  count := unmarkedCount (endBands ws rail TP r)

/-- **The laws of the numbered model** of a recipe typed for its circles, the rails closed under the dual. -/
theorem bandModel_laws {TP : TablePieces listOne tsrc} {r : SymPlGH.Record.Direct.Expr}
    (hr : r.CircleTyped ws listOne tsrc) (hrail : ∀ a, rail (dualLetter a) = rail a) :
    (bandModel ws rail TP r).Laws ws listOne tsrc rail r := by
  obtain ⟨hwf, hsize, hspec⟩ := endBands_spec (TP := TP) hr hrail
  obtain ⟨-, hzero, heq, hle, hatt⟩ := idWord_spec hwf
  rw [hsize] at hzero heq hle hatt
  simp only [System.Marked, System.SameOrbit] at hzero heq
  refine ⟨fun s hs => ?_, fun s hs s' hs' h => ?_, fun x hx => ?_, fun s hs => ?_, fun s hs => ?_, fun x hx => ?_,
    fun x hx y hy hm => ?_, fun x hx => ?_, fun i h1 h2 => ?_⟩ <;> simp only [bandModel] at *
  · exact stateCoord_lt (offRailEnd_iff.mp hs)
  · exact stateCoord_inj (offRailEnd_iff.mp hs) (offRailEnd_iff.mp hs') h
  · obtain ⟨s, hs, hsx⟩ := exists_stateCoord (ws := ws) (rail := rail) hr.nodup hx
    exact ⟨s, offRailEnd_iff.mpr hs, hsx⟩
  · exact (hspec s hs).1
  · exact (hspec s hs).2
  · exact hzero x hx
  · exact heq x hx y hy hm
  · exact hle x hx
  · exact hatt i h1 h2

end Expr

/-- **Identifiers of the orbits of the doubled ends from the band systems** of the recipes (the interval calculation of
Lemma 14.37, operation 1), on every recipe typed for its circles with the rails closed under the dual. -/
noncomputable def bandOrbitIds {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} (rail : Letter → Bool)
    (TP : TablePieces listOne tsrc) : OrbitIds listOne tsrc rail :=
  orbitIdsOfModels (fun ws r => Expr.bandModel ws rail TP r) (fun _ _ hr hrail => Expr.bandModel_laws hr hrail)

namespace Expr

variable {ws : WordProgram} {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool}

/-- Every cap letter is retained. -/
theorem capLetters_sub {r : SymPlGH.Record.Direct.Expr} {x : ℕ × ℕ} (hx : x ∈ capLetters ws rail r) :
    x ∈ retained ws rail r := offRailEnd_iff.mp (offRailEnd_of_mem_capLetters hx false)

/-- **The first read cap letters of the identifiers from two first-occurrence searches**: over the cap blocks of the
states of kind `false` and of kind `true`, the letters read back from the numbers. -/
theorem capFirsts_band (TP : TablePieces listOne tsrc) (ws : WordProgram) (r : SymPlGH.Record.Direct.Expr) (d : ℕ) :
    capFirsts ((bandOrbitIds rail TP).idOf ws r) ws rail r d =
      List.zipWith (fun a b => (a.map (retainedAt ws rail r), b.map (retainedAt ws rail r)))
        (firstOcc (idWord (endBands ws rail TP r)).1 (idWord (endBands ws rail TP r)).2 d
          (capBlocks (ws := ws) (rail := rail) r false))
        (firstOcc (idWord (endBands ws rail TP r)).1 (idWord (endBands ws rail TP r)).2 d
          (capBlocks (ws := ws) (rail := rail) r true)) := by
  have h := capFirsts_of_coords (ws := ws) (rail := rail) (r := r) (stateCoord ws rail r)
    (idAt (endBands ws rail TP r)) (retainedAt ws rail r) (blockCoords (capBlocks (ws := ws) (rail := rail) r false))
    (blockCoords (capBlocks (ws := ws) (rail := rail) r true)) (capLetters_coords r false).symm
    (capLetters_coords r true).symm
    (fun x hx => retainedAt_stateCoord (capLetters_sub hx) false)
    (fun x hx => retainedAt_stateCoord (capLetters_sub hx) true) d
  rw [show (bandOrbitIds rail TP).idOf ws r = fun t => idAt (endBands ws rail TP r) (stateCoord ws rail r t) from rfl,
    h, firstOcc_spec, firstOcc_spec, List.zipWith_map, List.zipWith_self]
  rfl

end Expr

end SymPlGH.Record.Direct
