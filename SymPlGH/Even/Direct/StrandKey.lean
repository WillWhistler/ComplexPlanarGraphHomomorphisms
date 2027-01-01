module

public import SymPlGH.Even.Direct.StrandDir

/-!
# The key of a letter of an owner recipe by searches on its band system

Lemmas 14.23 and 14.34 (an owner recipe has empty source
and target equal to the concatenation of its ordered port words; each segment references a ribbon interval forward or
in reversed dual order, or starts a fresh letter; every strand has a chosen start, with a variable).

The key of a letter of an owner recipe (`letterKey`) is computed by searches on the band system of the doubled ends of
the recipe with no letter on the rails (`Expr.searchKey`, `searchKey_eq`):

* the first place of the target on the strand of the letter (`Expr.portIndex_eq_find`); on a strand meeting it, the
  direction of the letter from that end of the target and the other end without a partner of the strand, crossed with
  it (`Expr.pathDir_eq`), and the orientation equal to the direction, as in the labels of the ports;
* on a strand meeting no place of the target, its first letter (`Expr.strandRep_eq_find`), and the direction from the
  preferred one of its two ends without a partner, at which it enters its letter (`Expr.OutStarts`), or on a circle
  from its first letter, which it leaves at its second end (`Expr.circleDir_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Algorithm.Bands

namespace Expr

variable {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} (TP : TablePieces listOne tsrc)
  (ws : WordProgram) (r : SymPlGH.Record.Direct.Expr)

/-- **The direction test with two ends crossed**: the first end of a letter followed through it is marked, with the
ends `T` and `f` crossed and the state `(T, 1)` marked alone. -/
def crossDir (T f : (ℕ × ℕ) × Bool) (z : ℕ × ℕ) : Bool :=
  ((((endBands ws (fun _ => false) TP r).crossTwo (stateCoord ws (fun _ => false) r (T, false))
    (stateCoord ws (fun _ => false) r (f, false))).markOne (stateCoord ws (fun _ => false) r (T, true))).firstHit
      [stateCoord ws (fun _ => false) r ((z, false), true)]).isSome

/-- **The direction test on a circle**: the first end of a letter followed through it is marked, with that of `y`
marked alone. -/
def circDir (y z : ℕ × ℕ) : Bool :=
  ((strandMarks ws TP r y).firstHit [stateCoord ws (fun _ => false) r ((z, false), true)]).isSome

/-- **The key of a letter of a recipe by the searches**, from the directions `pd` and the letter nodes `node` of the
places of the target, the copies `occ` of the letters of the recipe words and the preference `pref` of the starts. -/
def searchKey (pd : ℕ → Bool) (node : ℕ → ℕ) (occ : ℕ × ℕ → ℕ × Bool)
    (pref : (ℕ × ℕ) × Bool → (ℕ × ℕ) × Bool → Bool) (x : ℕ × ℕ) : ℕ × Bool × Bool :=
  match ((strandMarks ws TP r x).firstHit (blockCoords (tgtCoordBlocks ws r))).map (blockIdx (tgtCoordBlocks ws r)) with
  | some k =>
      let T := (tgtEnds ws r).getD k ((0, 0), false)
      let h1 := ((strandMarks ws TP r x).firstHit (freeCoords ws TP r)).getD 0
      let h2 := ((strandMarks ws TP r x).firstHit (freeCoords ws TP r).reverse).getD 0
      let f := endAt ws (fun _ => false) r (if h1 = stateCoord ws (fun _ => false) r (T, false) then h2 else h1)
      let d := crossDir TP ws r T f x != pd k
      (node k, d, d)
  | none =>
      let y := ((optMin ((strandMarks ws TP r x).firstHit (List.range' 0 (positions ws r).length))
        (((strandMarks ws TP r x).firstHit (List.range' (2 * (positions ws r).length) (positions ws r).length)).map
          (· - 2 * (positions ws r).length))).map (retainedAt ws (fun _ => false) r)).getD x
      match (strandMarks ws TP r x).firstHit (freeCoords ws TP r) with
      | none =>
          let d := circDir TP ws r y x
          ((occ y).1, if d then (occ y).2 else !(occ y).2, d)
      | some h1 =>
          let e1 := endAt ws (fun _ => false) r h1
          let e2 := endAt ws (fun _ => false) r
            (((strandMarks ws TP r x).firstHit (freeCoords ws TP r).reverse).getD 0)
          let T := if pref e1 e2 then e1 else e2
          let f := if pref e1 e2 then e2 else e1
          let dx := crossDir TP ws r T f x
          ((occ y).1, if dx = crossDir TP ws r T f y then (occ y).2 else !(occ y).2, dx)

variable {TP ws r}

open Classical in
/-- A singleton search hits exactly when the coordinate is marked. -/
theorem firstHit_singleton_isSome (S : System Bool) (c : ℕ) :
    (S.firstHit [c]).isSome = decide (c < S.size ∧ S.Marked c) := by
  unfold System.firstHit
  simp only [List.find?_cons, List.find?_nil]
  cases decide (c < S.size ∧ S.Marked c) <;> rfl

open Classical in
/-- The crossing direction, in terms of the strand marks. -/
theorem crossDir_eq (hr : r.CircleTyped ws listOne tsrc) {T f : (ℕ × ℕ) × Bool} (hT : T.1 ∈ positions ws r)
    (hf : f.1 ∈ positions ws r) (hne : T ≠ f) {z : ℕ × ℕ} (hz : z ∈ positions ws r) :
    crossDir TP ws r T f z = decide ((((endBands ws (fun _ => false) TP r).crossTwo
        (stateCoord ws (fun _ => false) r (T, false)) (stateCoord ws (fun _ => false) r (f, false))).markOne
          (stateCoord ws (fun _ => false) r (T, true))).Marked
            (stateCoord ws (fun _ => false) r ((z, false), true))) := by
  have hE := endBands_noRail TP hr
  have hret : ∀ {e : (ℕ × ℕ) × Bool}, e.1 ∈ positions ws r → e.1 ∈ retained ws (fun _ => false) r := fun h => by
    rw [retained_noRail]; exact h
  have hcT := stateCoord_noRail_lt TP hr (s := (T, false)) hT
  have hcf := stateCoord_noRail_lt TP hr (s := (f, false)) hf
  have hcne : stateCoord ws (fun _ => false) r (T, false) ≠ stateCoord ws (fun _ => false) r (f, false) :=
    fun e => hne (congrArg Prod.fst (stateCoord_inj (hret hT) (hret hf) e))
  obtain ⟨hCwf, hCsize, -⟩ := System.crossTwo_spec hE.1 hcT hcf hcne
  have hT1 : stateCoord ws (fun _ => false) r (T, true) <
      ((endBands ws (fun _ => false) TP r).crossTwo (stateCoord ws (fun _ => false) r (T, false))
        (stateCoord ws (fun _ => false) r (f, false))).size := by
    rw [hCsize]; exact stateCoord_noRail_lt TP hr (s := (T, true)) hT
  obtain ⟨-, hMsize, -⟩ := System.markOne_spec hCwf hT1
  unfold crossDir
  rw [firstHit_singleton_isSome, hMsize, hCsize]
  have hz' := stateCoord_noRail_lt TP hr (s := ((z, false), true)) hz
  simp only [hz', true_and]

open Classical in
/-- The circle direction, in terms of the strand marks. -/
theorem circDir_eq (hr : r.CircleTyped ws listOne tsrc) {y z : ℕ × ℕ} (hy : y ∈ positions ws r)
    (hz : z ∈ positions ws r) :
    circDir TP ws r y z =
      decide ((strandMarks ws TP r y).Marked (stateCoord ws (fun _ => false) r ((z, false), true))) := by
  unfold circDir
  rw [firstHit_singleton_isSome]
  have hs : (strandMarks ws TP r y).size = (endBands ws (fun _ => false) TP r).size := by
    unfold strandMarks
    rw [size_markOne_noRail TP hr (s := ((y, false), true)) hy, (endBands_noRail TP hr).2]
  rw [hs]
  have hz' := stateCoord_noRail_lt TP hr (s := ((z, false), true)) hz
  simp only [hz', true_and]

/-- The end with the number of an end with the kind of its missing partner. -/
theorem endAt_stateCoord_false {e : (ℕ × ℕ) × Bool} (he : e.1 ∈ positions ws r) :
    endAt ws (fun _ => false) r (stateCoord ws (fun _ => false) r (e, false)) = e := by
  rw [stateCoord_false]
  exact endAt_endCoord (by rw [retained_noRail]; exact he)

end Expr

/-! ## The two ends without a partner found by the searches -/

namespace Expr

variable {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} (TP : TablePieces listOne tsrc) {ws : WordProgram}
  {r : SymPlGH.Record.Direct.Expr}

open Classical in
/-- **The ends of a strand meeting the target found by the searches**: the end `T` of the first place of the target
on it and the other end `f` of the strand without a partner, of the other direction. -/
theorem port_ends (hr : r.CircleTyped ws listOne tsrc) {lab : ℕ → List LabelSeg}
    (hL : r.LabelTyped lab ws listOne tsrc) {x : ℕ × ℕ} (hx : x ∈ positions ws r) {k : ℕ}
    (hk : portIndex listOne tsrc ws r x = some k) :
    ((tgtEnds ws r).getD k ((0, 0), false)).1 ∈ positions ws r ∧
      joinPartner ws listOne tsrc r ((tgtEnds ws r).getD k ((0, 0), false)) = none ∧
      Linked ws listOne tsrc r x ((tgtEnds ws r).getD k ((0, 0), false)).1 ∧
      (endAt ws (fun _ => false) r
          (if ((strandMarks ws TP r x).firstHit (freeCoords ws TP r)).getD 0 =
              stateCoord ws (fun _ => false) r ((tgtEnds ws r).getD k ((0, 0), false), false)
            then ((strandMarks ws TP r x).firstHit (freeCoords ws TP r).reverse).getD 0
            else ((strandMarks ws TP r x).firstHit (freeCoords ws TP r)).getD 0)).1 ∈ positions ws r ∧
      joinPartner ws listOne tsrc r (endAt ws (fun _ => false) r
          (if ((strandMarks ws TP r x).firstHit (freeCoords ws TP r)).getD 0 =
              stateCoord ws (fun _ => false) r ((tgtEnds ws r).getD k ((0, 0), false), false)
            then ((strandMarks ws TP r x).firstHit (freeCoords ws TP r).reverse).getD 0
            else ((strandMarks ws TP r x).firstHit (freeCoords ws TP r)).getD 0)) = none ∧
      (tgtEnds ws r).getD k ((0, 0), false) ≠ endAt ws (fun _ => false) r
          (if ((strandMarks ws TP r x).firstHit (freeCoords ws TP r)).getD 0 =
              stateCoord ws (fun _ => false) r ((tgtEnds ws r).getD k ((0, 0), false), false)
            then ((strandMarks ws TP r x).firstHit (freeCoords ws TP r).reverse).getD 0
            else ((strandMarks ws TP r x).firstHit (freeCoords ws TP r)).getD 0) := by
  obtain ⟨y, b, hyb, hxy⟩ := portIndex_some (listOne := listOne) (tsrc := tsrc) hk
  have hend := tgtEnds_of_tgtPos ws hyb
  have hmem : ((y, !b) : (ℕ × ℕ) × Bool) ∈ tgtEnds ws r := List.mem_of_getElem? hend
  have hypos : y ∈ positions ws r := mem_positions_of_tgtEnds ws hmem
  have hTfree := joinPartner_boundary ws listOne tsrc r hr.nodup _ (Or.inr hmem)
  have hTk : (tgtEnds ws r).getD k ((0, 0), false) = (y, !b) := by
    rw [List.getD_eq_getElem?_getD, hend, Option.getD_some]
  rw [hTk]
  obtain ⟨b0, hb0pos, hb0, -, -, hne, hcase⟩ := freeHits_pair TP hr hL hx (a := (y, !b)) hypos hTfree hxy
  have hcne : stateCoord ws (fun _ => false) r ((y, !b), false) ≠ stateCoord ws (fun _ => false) r (b0, false) := by
    intro e
    have := stateCoord_inj (ws := ws) (rail := fun _ => false) (r := r) (s := ((y, !b), false)) (s' := (b0, false))
      (by rw [retained_noRail]; exact hypos) (by rw [retained_noRail]; exact hb0pos) e
    exact hne (congrArg Prod.fst this).symm
  have hf : endAt ws (fun _ => false) r
      (if ((strandMarks ws TP r x).firstHit (freeCoords ws TP r)).getD 0 =
          stateCoord ws (fun _ => false) r ((y, !b), false)
        then ((strandMarks ws TP r x).firstHit (freeCoords ws TP r).reverse).getD 0
        else ((strandMarks ws TP r x).firstHit (freeCoords ws TP r)).getD 0) = b0 := by
    rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
      simp only [Option.getD_some, ↓reduceIte]
      exact endAt_stateCoord_false hb0pos
    · rw [h1]
      simp only [Option.getD_some, ite_eq_right (Ne.symm hcne)]
      exact endAt_stateCoord_false hb0pos
  rw [hf]
  exact ⟨hypos, hTfree, hxy, hb0pos, hb0, fun e => hne e.symm⟩

open Classical in
/-- **The two ends without a partner of a strand meeting no place of the target found by the searches.** -/
theorem path_ends (hr : r.CircleTyped ws listOne tsrc) {lab : ℕ → List LabelSeg}
    (hL : r.LabelTyped lab ws listOne tsrc) {x : ℕ × ℕ} (hx : x ∈ positions ws r) {h1 : ℕ}
    (hh : (strandMarks ws TP r x).firstHit (freeCoords ws TP r) = some h1) :
    ∃ a b0 : (ℕ × ℕ) × Bool, endAt ws (fun _ => false) r h1 = a ∧
      endAt ws (fun _ => false) r (((strandMarks ws TP r x).firstHit (freeCoords ws TP r).reverse).getD 0) = b0 ∧
      a.1 ∈ positions ws r ∧ b0.1 ∈ positions ws r ∧ joinPartner ws listOne tsrc r a = none ∧
      joinPartner ws listOne tsrc r b0 = none ∧ Linked ws listOne tsrc r x a.1 ∧ Linked ws listOne tsrc r x b0.1 ∧
      a ≠ b0 := by
  have hh' : (freeCoords ws TP r).find? (fun c =>
      decide (c < (strandMarks ws TP r x).size ∧ (strandMarks ws TP r x).Marked c)) = some h1 := hh
  have hm := List.find?_some hh'
  have hh1 : h1 ∈ (freeCoords ws TP r).filter (fun c =>
      decide (c < (strandMarks ws TP r x).size ∧ (strandMarks ws TP r x).Marked c)) :=
    List.mem_filter.mpr ⟨List.mem_of_find?_eq_some hh', hm⟩
  obtain ⟨a, hapos, ha, hxa, rfl⟩ := (mem_freeHits_iff TP hr hx).mp hh1
  obtain ⟨b0, hb0pos, hb0, hxb0, -, hne, hcase⟩ := freeHits_pair TP hr hL hx hapos ha hxa
  have hcne : stateCoord ws (fun _ => false) r (a, false) ≠ stateCoord ws (fun _ => false) r (b0, false) := by
    intro e
    have := stateCoord_inj (ws := ws) (rail := fun _ => false) (r := r) (s := (a, false)) (s' := (b0, false))
      (by rw [retained_noRail]; exact hapos) (by rw [retained_noRail]; exact hb0pos) e
    exact hne (congrArg Prod.fst this).symm
  have hlast : (strandMarks ws TP r x).firstHit (freeCoords ws TP r).reverse =
      some (stateCoord ws (fun _ => false) r (b0, false)) := by
    rcases hcase with ⟨-, h2⟩ | ⟨h1', -⟩
    · exact h2
    · rw [hh] at h1'
      exact absurd (Option.some.inj h1') hcne
  refine ⟨a, b0, endAt_stateCoord_false hapos, ?_, hapos, hb0pos, ha, hb0, hxa, hxb0, fun e => hne e.symm⟩
  rw [hlast, Option.getD_some]
  exact endAt_stateCoord_false hb0pos

end Expr

/-! ## The key of a letter -/

/-- The labels of a port have the orientation of their direction. -/
theorem portLabels_orient (p : MacroState) (q : ℕ × Bool) : ∀ z ∈ portLabels p q, z.2.1 = z.2.2 := by
  intro z hz
  unfold portLabels at hz
  split_ifs at hz
  · unfold dualLabels at hz
    rw [List.mem_reverse, List.map_map, List.mem_map] at hz
    obtain ⟨t, -, rfl⟩ := hz
    rfl
  · rw [List.mem_map] at hz
    obtain ⟨t, -, rfl⟩ := hz
    rfl

/-- Flipping a label segment flips its orientation by `b`. -/
theorem flip_orient (b : Bool) (z : LabelSeg) : (LabelSeg.flip b z).2.1 = (z.2.1 != b) := by
  cases b <;> simp [LabelSeg.flip, LabelSeg.dual]

/-- Flipping a label segment flips its direction by `b`. -/
theorem flip_dir (b : Bool) (z : LabelSeg) : (LabelSeg.flip b z).2.2 = (z.2.2 != b) := by
  cases b <;> simp [LabelSeg.flip, LabelSeg.dual]

section Key

variable {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} (TP : TablePieces listOne tsrc)

open Classical in
/-- **The key of a letter of an owner recipe is the key by the searches** (Lemma 14.34), with the directions and the
letter nodes of the places of the target, the copies of the letters of the recipe words and the preference of the
starts. -/
theorem searchKey_eq {p : MacroState} (hF : SegFacts listOne tsrc p) {v : MacroVertex} (hv : v ∈ p.1.2.2)
    {r : SymPlGH.Record.Direct.Expr} (hr : v.1 = .inr r) (hct : r.CircleTyped p.1.1 listOne tsrc)
    {pd : ℕ → Bool}
    (hpd : ∀ k < (r.tgtPos p.1.1).length, pd k = ((v.2.flatMap (portLabels p)).getD k (none, false, false)).2.2)
    {node : ℕ → ℕ} (hnode : ∀ k < (r.tgtPos p.1.1).length, node k = ((portSegsZero p v).getD k (0, false, false, 0)).1)
    {occ : ℕ × ℕ → ℕ × Bool} (hocc : ∀ y ∈ Expr.positions p.1.1 r, occ y = (chainOccs p y.1).getD y.2 (0, false))
    {pref : (ℕ × ℕ) × Bool → (ℕ × ℕ) × Bool → Bool}
    (hpref : ∀ e e' : (ℕ × ℕ) × Bool, e.1 ∈ Expr.positions p.1.1 r → e'.1 ∈ Expr.positions p.1.1 r →
      pref e e' = decide (Expr.StartPref p.1.1 listOne tsrc r e e'))
    {x : ℕ × ℕ} (hx : x ∈ Expr.positions p.1.1 r) :
    Expr.searchKey TP p.1.1 r pd node occ pref x = letterKey listOne tsrc p v r x := by
  obtain ⟨hL, hs, ht⟩ := ownerLab_spec (listOne := listOne) (tsrc := tsrc) hF hv hr
  have hO := ownerLab_outStarts (listOne := listOne) (tsrc := tsrc) hF hv hr hct.nodup hct.once hct.typed hct.tables
  have hpi := Expr.portIndex_eq_blocks TP hct hx
  unfold Expr.searchKey letterKey
  rw [hpi]
  set lab := ownerLab listOne tsrc p v with hlab
  -- the orientation follows the direction along a strand
  have horient : ∀ {z z' : ℕ × ℕ}, Expr.Linked p.1.1 listOne tsrc r z z' →
      (((Expr.labOf lab z).2.1 = (Expr.labOf lab z').2.1) ↔ ((Expr.labOf lab z).2.2 = (Expr.labOf lab z').2.2)) := by
    intro z z' h
    obtain ⟨φ, hφ, -⟩ := Expr.labLetter_of_linked p.1.1 listOne tsrc lab hL hct.typed hct.tables h
    rw [hφ, flip_orient, flip_dir]
    cases φ <;> cases (Expr.labOf lab z').2.1 <;> cases (Expr.labOf lab z').2.2 <;> simp
  cases hk : portIndex listOne tsrc p.1.1 r x with
  | some k =>
      simp only
      obtain ⟨y, b, hyb, hxy⟩ := portIndex_some (listOne := listOne) (tsrc := tsrc) hk
      have hend := Expr.tgtEnds_of_tgtPos p.1.1 hyb
      have hmem : ((y, !b) : (ℕ × ℕ) × Bool) ∈ Expr.tgtEnds p.1.1 r := List.mem_of_getElem? hend
      have hypos : y ∈ Expr.positions p.1.1 r := Expr.mem_positions_of_tgtEnds p.1.1 hmem
      have hTfree := Expr.joinPartner_boundary p.1.1 listOne tsrc r hct.nodup _ (Or.inr hmem)
      have hTk : (Expr.tgtEnds p.1.1 r).getD k ((0, 0), false) = (y, !b) := by
        rw [List.getD_eq_getElem?_getD, hend, Option.getD_some]
      rw [hTk]
      obtain ⟨b0, hb0pos, hb0, hxb0, -, hne, hcase⟩ :=
        Expr.freeHits_pair TP hct hL hx (a := (y, !b)) hypos hTfree hxy
      have hcne : Expr.stateCoord p.1.1 (fun _ => false) r ((y, !b), false) ≠
          Expr.stateCoord p.1.1 (fun _ => false) r (b0, false) := by
        intro e
        have := Expr.stateCoord_inj (ws := p.1.1) (rail := fun _ => false) (r := r) (s := ((y, !b), false))
          (s' := (b0, false)) (by rw [Expr.retained_noRail]; exact hypos) (by rw [Expr.retained_noRail]; exact hb0pos) e
        exact hne (congrArg Prod.fst this).symm
      have hf : Expr.endAt p.1.1 (fun _ => false) r
          (if (((Expr.strandMarks p.1.1 TP r x).firstHit (Expr.freeCoords p.1.1 TP r)).getD 0) =
              Expr.stateCoord p.1.1 (fun _ => false) r ((y, !b), false)
            then ((Expr.strandMarks p.1.1 TP r x).firstHit (Expr.freeCoords p.1.1 TP r).reverse).getD 0
            else ((Expr.strandMarks p.1.1 TP r x).firstHit (Expr.freeCoords p.1.1 TP r)).getD 0) = b0 := by
        rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]
          simp only [Option.getD_some, ↓reduceIte]
          exact Expr.endAt_stateCoord_false hb0pos
        · rw [h1]
          simp only [Option.getD_some, ite_eq_right (Ne.symm hcne)]
          exact Expr.endAt_stateCoord_false hb0pos
      rw [hf]
      have hTb0 : Expr.Linked p.1.1 listOne tsrc r y b0.1 :=
        Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hxy) hxb0
      have hdir := Expr.pathDir_eq TP hct hL (T := (y, !b)) (f := b0) hypos hb0pos hTfree hb0 hTb0
        (fun e => hne e.symm) (Relation.EqvGen.symm _ _ hxy)
      rw [← Expr.crossDir_eq hct hypos hb0pos (fun e => hne e.symm) hx] at hdir
      -- the direction of the end of the target
      have hPL : (v.2.flatMap (portLabels p)).getD k (none, false, false) = LabelSeg.flip b (Expr.labOf lab y) := by
        rw [← ht, Expr.lblTgt_eq p.1.1 listOne tsrc lab r hL, List.getD_eq_getElem?_getD, List.getElem?_map, hyb]
        rfl
      have hpdk : pd k = Expr.endOut lab (y, !b) := by
        rw [hpd k (List.getElem?_eq_some_iff.mp hyb).1, hPL, flip_dir]
        simp only [Expr.endOut]
        cases (Expr.labOf lab y).2.2 <;> cases b <;> rfl
      have hd : (Expr.crossDir TP p.1.1 r (y, !b) b0 x != pd k) = (Expr.labOf lab x).2.2 := by
        rw [hdir, hpdk]
      -- the orientation is the direction
      have hkl : k < (v.2.flatMap (portLabels p)).length := by
        rw [← ht, Expr.lblTgt_eq p.1.1 listOne tsrc lab r hL, List.length_map]
        exact (List.getElem?_eq_some_iff.mp hyb).1
      have hor : (LabelSeg.flip b (Expr.labOf lab y)).2.1 = (LabelSeg.flip b (Expr.labOf lab y)).2.2 := by
        rw [← hPL, List.getD_eq_getElem _ _ hkl]
        obtain ⟨q, hq, hzq⟩ := List.mem_flatMap.mp (List.getElem_mem hkl)
        exact portLabels_orient p q _ hzq
      rw [flip_orient, flip_dir] at hor
      have hy' : (Expr.labOf lab y).2.1 = (Expr.labOf lab y).2.2 := by
        revert hor
        cases (Expr.labOf lab y).2.1 <;> cases (Expr.labOf lab y).2.2 <;> cases b <;> simp
      have hox : (Expr.labOf lab x).2.1 = (Expr.labOf lab x).2.2 := by
        obtain ⟨φ, hφ, -⟩ := Expr.labLetter_of_linked p.1.1 listOne tsrc lab hL hct.typed hct.tables hxy
        rw [hφ, flip_orient, flip_dir, hy']
      rw [hd, hnode k (List.getElem?_eq_some_iff.mp hyb).1, ← hox]
  | none =>
      simp only
      have hy := Expr.strandRep_eq_blocks TP hct hx
      rw [hy]
      obtain ⟨hypos, hxy⟩ := strandRep_spec (listOne := listOne) (tsrc := tsrc) (ws := p.1.1) hx
      set y := strandRep listOne tsrc p.1.1 r x with hydef
      rw [hocc y hypos]
      have hor := horient hxy
      cases hh : (Expr.strandMarks p.1.1 TP r x).firstHit (Expr.freeCoords p.1.1 TP r) with
      | none =>
          simp only
          have hh' : (Expr.freeCoords p.1.1 TP r).find? (fun c =>
              decide (c < (Expr.strandMarks p.1.1 TP r x).size ∧ (Expr.strandMarks p.1.1 TP r x).Marked c)) =
              none := hh
          -- no end without a partner on the strand
          have hnofree : ∀ e : (ℕ × ℕ) × Bool, e.1 ∈ Expr.positions p.1.1 r →
              Expr.joinPartner p.1.1 listOne tsrc r e = none → ¬ Expr.Linked p.1.1 listOne tsrc r x e.1 := by
            intro e he hj hl
            have hm := (Expr.mem_freeHits_iff TP hct hx).mpr ⟨e, he, hj, hl, rfl⟩
            rw [List.mem_filter] at hm
            have := List.find?_eq_none.mp hh' _ hm.1
            exact this hm.2
          have hin : ∀ e : (ℕ × ℕ) × Bool, Expr.Linked p.1.1 listOne tsrc r y e.1 →
              Expr.joinPartner p.1.1 listOne tsrc r e ≠ none := by
            intro e he hj
            have hl : Expr.Linked p.1.1 listOne tsrc r x e.1 := Relation.EqvGen.trans _ _ _ hxy he
            exact hnofree e ((Expr.mem_positions_iff_of_linked hl).mp hx) hj hl
          -- the first letter of a circle leaves at its second end
          have hfind : (Expr.positions p.1.1 r).find? (fun z => decide (Expr.Linked p.1.1 listOne tsrc r y z)) =
              some y := by
            have e1 : (fun z => decide (Expr.Linked p.1.1 listOne tsrc r y z)) =
                fun z => decide (Expr.Linked p.1.1 listOne tsrc r x z) := by
              funext z
              exact decide_eq_decide.mpr ⟨fun h => Relation.EqvGen.trans _ _ _ hxy h,
                fun h => Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hxy) h⟩
            rw [e1]
            cases hf : (Expr.positions p.1.1 r).find? (fun z => decide (Expr.Linked p.1.1 listOne tsrc r x z)) with
            | none =>
                have := List.find?_eq_none.mp hf x hx
                simp only [decide_eq_true_eq] at this
                exact absurd (Relation.EqvGen.refl x) this
            | some y' =>
                have : strandRep listOne tsrc p.1.1 r x = y' := by
                  unfold strandRep
                  rw [show r.addresses.flatMap (Expr.posWord p.1.1) = Expr.positions p.1.1 r from rfl, hf]
                  rfl
                rw [← this]
          have hcirc : ∀ e, Relation.EqvGen (fun e e' => ∃ u, Expr.endPartner p.1.1 listOne tsrc r u e = some e')
              (y, false) e → Expr.joinPartner p.1.1 listOne tsrc r e ≠ none :=
            fun e he => hin e (Expr.linked_of_endClass he)
          have hdy : (Expr.labOf lab y).2.2 = true := hO.2 y hypos hcirc hfind
          have hdx := Expr.circleDir_eq TP hct hL hypos hin (Relation.EqvGen.symm _ _ hxy)
          rw [← Expr.circDir_eq hct hypos hx, hdy] at hdx
          have hd : Expr.circDir TP p.1.1 r y x = (Expr.labOf lab x).2.2 := by
            rw [hdx, beq_true]
          rw [hd]
          generalize (chainOccs p y.1).getD y.2 (0, false) = c
          generalize (Expr.labOf lab x).2.2 = dX at hor ⊢
          generalize (Expr.labOf lab y).2.2 = dY at hor hdy
          generalize (Expr.labOf lab x).2.1 = oX at hor ⊢
          generalize (Expr.labOf lab y).2.1 = oY at hor ⊢
          subst hdy
          cases dX <;> cases oX <;> cases oY <;> simp at hor ⊢
      | some h1 =>
          simp only
          -- the two ends without a partner of the strand
          have hh' : (Expr.freeCoords p.1.1 TP r).find? (fun c =>
              decide (c < (Expr.strandMarks p.1.1 TP r x).size ∧ (Expr.strandMarks p.1.1 TP r x).Marked c)) =
              some h1 := hh
          have hm := List.find?_some hh'
          have hh1 : h1 ∈ (Expr.freeCoords p.1.1 TP r).filter (fun c =>
              decide (c < (Expr.strandMarks p.1.1 TP r x).size ∧ (Expr.strandMarks p.1.1 TP r x).Marked c)) :=
            List.mem_filter.mpr ⟨List.mem_of_find?_eq_some hh', hm⟩
          obtain ⟨a, hapos, ha, hxa, rfl⟩ := (Expr.mem_freeHits_iff TP hct hx).mp hh1
          obtain ⟨b0, hb0pos, hb0, hxb0, -, hne, hcase⟩ := Expr.freeHits_pair TP hct hL hx hapos ha hxa
          have hcne : Expr.stateCoord p.1.1 (fun _ => false) r (a, false) ≠
              Expr.stateCoord p.1.1 (fun _ => false) r (b0, false) := by
            intro e
            have := Expr.stateCoord_inj (ws := p.1.1) (rail := fun _ => false) (r := r) (s := (a, false))
              (s' := (b0, false)) (by rw [Expr.retained_noRail]; exact hapos)
              (by rw [Expr.retained_noRail]; exact hb0pos) e
            exact hne (congrArg Prod.fst this).symm
          have hlast : (Expr.strandMarks p.1.1 TP r x).firstHit (Expr.freeCoords p.1.1 TP r).reverse =
              some (Expr.stateCoord p.1.1 (fun _ => false) r (b0, false)) := by
            rcases hcase with ⟨-, h2⟩ | ⟨h1', -⟩
            · exact h2
            · rw [hh] at h1'
              exact absurd (Option.some.inj h1') hcne
          rw [hlast, Option.getD_some, Expr.endAt_stateCoord_false hapos, Expr.endAt_stateCoord_false hb0pos]
          -- the preferred end
          have hsrc : Expr.srcEnds p.1.1 r = [] := by
            have h := hs
            rw [Expr.lblSrc_eq p.1.1 listOne tsrc lab r hL, List.map_eq_nil_iff] at h
            exact h
          have hnotgt : ∀ e : (ℕ × ℕ) × Bool, Expr.Linked p.1.1 listOne tsrc r x e.1 → e ∉ Expr.tgtEnds p.1.1 r := by
            intro e hl he
            obtain ⟨k, hk'⟩ := List.getElem?_of_mem he
            exact portIndex_none (listOne := listOne) (tsrc := tsrc) hk (Expr.tgtPos_of_tgtEnds p.1.1 hk') hl
          have key : ∀ T f : (ℕ × ℕ) × Bool, T.1 ∈ Expr.positions p.1.1 r → f.1 ∈ Expr.positions p.1.1 r →
              Expr.joinPartner p.1.1 listOne tsrc r T = none → Expr.joinPartner p.1.1 listOne tsrc r f = none →
              Expr.Linked p.1.1 listOne tsrc r x T.1 → Expr.Linked p.1.1 listOne tsrc r x f.1 → T ≠ f →
              Expr.StartPref p.1.1 listOne tsrc r T f →
              (Expr.labOf lab x).2.2 = Expr.crossDir TP p.1.1 r T f x ∧
                (Expr.labOf lab y).2.2 = Expr.crossDir TP p.1.1 r T f y := by
            intro T f hTpos hfpos hTj hfj hxT hxf hTne hpr
            have hTf' : Expr.Linked p.1.1 listOne tsrc r T.1 f.1 :=
              Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hxT) hxf
            have hlink : Relation.EqvGen (fun e e' => ∃ u, Expr.endPartner p.1.1 listOne tsrc r u e = some e') T f := by
              have := Expr.eqvGen_ends p.1.1 listOne tsrc hct.nodup hTf' T.2 f.2
              simpa using this
            have hout : Expr.endOut lab T = false :=
              (hO.start_iff hct.nodup hct.once hct.typed hL hct.tables hTne hTj hfj hTpos hlink
                (by rw [hsrc]; exact List.not_mem_nil) (hnotgt T hxT) (by rw [hsrc]; exact List.not_mem_nil)
                (hnotgt f hxf)).mpr hpr
            have hdx := Expr.pathDir_eq TP hct hL hTpos hfpos hTj hfj hTf' hTne (Relation.EqvGen.symm _ _ hxT)
            have hdy := Expr.pathDir_eq TP hct hL hTpos hfpos hTj hfj hTf' hTne
              (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hxT) hxy)
            rw [← Expr.crossDir_eq hct hTpos hfpos hTne hx, hout] at hdx
            rw [← Expr.crossDir_eq hct hTpos hfpos hTne hypos, hout] at hdy
            refine ⟨hdx.trans ?_, hdy.trans ?_⟩
            · cases Expr.crossDir TP p.1.1 r T f x <;> rfl
            · cases Expr.crossDir TP p.1.1 r T f y <;> rfl
          have hfin : ∀ T f : (ℕ × ℕ) × Bool, (Expr.labOf lab x).2.2 = Expr.crossDir TP p.1.1 r T f x →
              (Expr.labOf lab y).2.2 = Expr.crossDir TP p.1.1 r T f y →
              (((chainOccs p y.1).getD y.2 (0, false)).1,
                if Expr.crossDir TP p.1.1 r T f x = Expr.crossDir TP p.1.1 r T f y
                  then ((chainOccs p y.1).getD y.2 (0, false)).2 else !((chainOccs p y.1).getD y.2 (0, false)).2,
                Expr.crossDir TP p.1.1 r T f x) =
              (((chainOccs p y.1).getD y.2 (0, false)).1,
                if (Expr.labOf lab x).2.1 = (Expr.labOf lab y).2.1
                  then ((chainOccs p y.1).getD y.2 (0, false)).2 else !((chainOccs p y.1).getD y.2 (0, false)).2,
                (Expr.labOf lab x).2.2) := by
            intro T f hdx hdy
            rw [← hdx, ← hdy]
            generalize (chainOccs p y.1).getD y.2 (0, false) = c
            generalize (Expr.labOf lab x).2.2 = dX at hor ⊢
            generalize (Expr.labOf lab y).2.2 = dY at hor ⊢
            generalize (Expr.labOf lab x).2.1 = oX at hor ⊢
            generalize (Expr.labOf lab y).2.1 = oY at hor ⊢
            cases dX <;> cases dY <;> cases oX <;> cases oY <;> simp at hor ⊢
          by_cases hp : pref a b0 = true
          · have hpr : Expr.StartPref p.1.1 listOne tsrc r a b0 := by
              rw [hpref a b0 hapos hb0pos] at hp
              exact of_decide_eq_true hp
            obtain ⟨hdx, hdy⟩ := key a b0 hapos hb0pos ha hb0 hxa hxb0 (fun e => hne e.symm) hpr
            rw [ite_eq_left hp, ite_eq_left hp]
            exact hfin a b0 hdx hdy
          · have hn : ¬ Expr.StartPref p.1.1 listOne tsrc r a b0 := by
              rw [hpref a b0 hapos hb0pos] at hp
              exact fun h => hp (decide_eq_true h)
            have hpr : Expr.StartPref p.1.1 listOne tsrc r b0 a :=
              (Expr.startPref_total hapos (fun e => hne e.symm)).resolve_left hn
            obtain ⟨hdx, hdy⟩ := key b0 a hb0pos hapos hb0 ha hxb0 hxa hne hpr
            rw [ite_eq_right hp, ite_eq_right hp]
            exact hfin b0 a hdx hdy

end Key

end SymPlGH.Record.Direct
