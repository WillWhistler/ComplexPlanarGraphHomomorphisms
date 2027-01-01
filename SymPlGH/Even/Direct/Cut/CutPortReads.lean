module

public import SymPlGH.Even.Direct.Cut.CutPiecesB2
public import SymPlGH.Even.Direct.Cut.CutItems

/-!
# The letters read at the ports as runs of the values

See Lemmas 14.34 and 14.37. The values on a whole ribbon, or on an interval on either side of a crossing, are read
by the same operations with the port prefixes applied there. The exposed ends of a port, read under a prefix and
dualized when the flag differs from their end bits (`portItems`), are runs of the values at the states of kind `false`:
the runs of the port (`portRuns`) cut at the blocks of the owners (`refineRuns`, `blockBounds`), on each of which the
end bits are constant (`portSegs`, `portSegs_spec`). The letters read at the cup and the cap of a rotation and at the
cap of a ribbon follow (`portOriginSegs`, `portOriginSegs_spec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Algorithm.Bands

/-! ## Runs cut at points -/

/-- **A run cut at a point strictly inside it**, the two parts in the order of the run. -/
def splitRun (z : ℕ) (a : Run) : List Run :=
  if a.1 < z ∧ z < a.1 + a.2.1 then
    if a.2.2 then [(z, a.1 + a.2.1 - z, true), (a.1, z - a.1, true)]
    else [(a.1, z - a.1, false), (z, a.1 + a.2.1 - z, false)]
  else [a]

/-- **Runs cut at points**, one point after the other. -/
def refineRuns (zs : List ℕ) (rs : List Run) : List Run :=
  zs.foldl (fun acc z => acc.flatMap (splitRun z)) rs

/-- Refining runs at a list of points headed by `z` splits at `z` first. -/
theorem refineRuns_cons (z : ℕ) (zs : List ℕ) (rs : List Run) :
    refineRuns (z :: zs) rs = refineRuns zs (rs.flatMap (splitRun z)) := rfl

/-- The range of `l` splits at `m ≤ l` into the range of `m` and the shifted rest. -/
theorem range_split {l : ℕ} (m : ℕ) (hm : m ≤ l) :
    List.range l = List.range m ++ (List.range (l - m)).map (m + ·) := by
  conv_lhs => rw [← Nat.add_sub_cancel' hm]
  exact List.range_add

/-- The coordinate of a run at a place inside it lies in the interval of the run. -/
theorem runAt_inIv (a : Run) {t : ℕ} (ht : t < a.2.1) : a.1 ≤ runAt a t ∧ runAt a t < a.1 + a.2.1 := by
  obtain ⟨s, l, b⟩ := a
  dsimp only at ht ⊢
  cases b <;> simp only [runAt, Bool.false_eq_true, ↓reduceIte] <;> omega

/-- **Cutting a run keeps its coordinates.** -/
theorem runsList_splitRun (z : ℕ) (a : Run) : runsList (splitRun z a) = runsList [a] := by
  obtain ⟨s, l, b⟩ := a
  by_cases h : s < z ∧ z < s + l
  · cases b with
    | false =>
        simp only [splitRun, h, and_self, ↓reduceIte, Bool.false_eq_true, runsList, List.flatMap_cons,
          List.flatMap_nil, List.append_nil]
        rw [range_split (l := l) (z - s) (by omega), List.map_append, List.map_map,
          show l - (z - s) = s + l - z by omega]
        congr 1
        all_goals refine List.map_congr_left fun t _ => ?_
        all_goals simp only [runAt, Bool.false_eq_true, ↓reduceIte, Function.comp_apply]
        all_goals omega
    | true =>
        simp only [splitRun, h, and_self, ↓reduceIte, runsList, List.flatMap_cons, List.flatMap_nil,
          List.append_nil]
        rw [range_split (l := l) (s + l - z) (by omega), List.map_append, List.map_map,
          show l - (s + l - z) = z - s by omega]
        congr 1
        · exact List.map_congr_left fun t _ => by
            simp only [runAt, ↓reduceIte]
            omega
        · exact List.map_congr_left fun t _ => by
            simp only [runAt, ↓reduceIte, Function.comp_apply]
            omega
  · simp only [splitRun, h, ↓reduceIte]

/-- A part of a cut run lies inside the run, and the point is not strictly inside the part. -/
theorem mem_splitRun {z : ℕ} {a ρ : Run} (h : ρ ∈ splitRun z a) :
    (a.1 ≤ ρ.1 ∧ ρ.1 + ρ.2.1 ≤ a.1 + a.2.1) ∧ ¬ (ρ.1 < z ∧ z < ρ.1 + ρ.2.1) := by
  obtain ⟨s, l, b⟩ := a
  obtain ⟨s', l', b'⟩ := ρ
  dsimp only
  by_cases hz : s < z ∧ z < s + l
  · cases b <;> simp only [splitRun, hz, and_self, ↓reduceIte, Bool.false_eq_true, List.mem_cons, Prod.mk.injEq,
      List.not_mem_nil, or_false] at h <;> rcases h with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> omega
  · simp only [splitRun, hz, ↓reduceIte, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    obtain ⟨rfl, rfl, -⟩ := h
    omega

/-- The run list of a flat map of runs is the flat map of the run lists. -/
theorem runsList_flatMap (rs : List Run) (f : Run → List Run) :
    runsList (rs.flatMap f) = rs.flatMap fun a => runsList (f a) := by
  unfold runsList
  rw [List.flatMap_assoc]

/-- **Cutting runs keeps their coordinates.** -/
theorem runsList_refineRuns : ∀ (zs : List ℕ) (rs : List Run), runsList (refineRuns zs rs) = runsList rs
  | [], _ => rfl
  | z :: zs, rs => by
      rw [refineRuns_cons, runsList_refineRuns zs, runsList_flatMap]
      simp only [runsList_splitRun]
      simp only [runsList, List.flatMap_singleton]

/-- A cut run lies inside a run cut. -/
theorem refineRuns_sub : ∀ (zs : List ℕ) (rs : List Run), ∀ ρ ∈ refineRuns zs rs,
    ∃ a ∈ rs, a.1 ≤ ρ.1 ∧ ρ.1 + ρ.2.1 ≤ a.1 + a.2.1
  | [], _, ρ, h => ⟨ρ, h, le_rfl, le_rfl⟩
  | z :: zs, rs, ρ, h => by
      rw [refineRuns_cons] at h
      obtain ⟨a', ha', h1, h2⟩ := refineRuns_sub zs _ ρ h
      obtain ⟨a, ha, ha'a⟩ := List.mem_flatMap.mp ha'
      obtain ⟨⟨h3, h4⟩, -⟩ := mem_splitRun ha'a
      exact ⟨a, ha, by omega, by omega⟩

/-- **No point of the cuts lies strictly inside a cut run.** -/
theorem refineRuns_noBound : ∀ (zs : List ℕ) (rs : List Run), ∀ ρ ∈ refineRuns zs rs, ∀ z ∈ zs,
    ¬ (ρ.1 < z ∧ z < ρ.1 + ρ.2.1)
  | [], _, _, _, _, hz => absurd hz List.not_mem_nil
  | z :: zs, rs, ρ, h, z', hz' => by
      rw [refineRuns_cons] at h
      rcases List.mem_cons.mp hz' with rfl | hz'
      · obtain ⟨a', ha', h1, h2⟩ := refineRuns_sub zs _ ρ h
        obtain ⟨a, -, ha'a⟩ := List.mem_flatMap.mp ha'
        obtain ⟨-, h3⟩ := mem_splitRun ha'a
        omega
      · exact refineRuns_noBound zs _ ρ h z' hz'

/-- **Reading runs with a flag constant on each run** reads the coordinates of the runs, each with its flag. -/
theorem flatMap_runs_const {α : Type} (H : Bool → ℕ → α) (c : ℕ → Bool) (fl : Run → Bool) :
    ∀ rs : List Run, (∀ a ∈ rs, ∀ t < a.2.1, fl a = c (runAt a t)) →
      (rs.flatMap fun a => (List.range a.2.1).map fun t => H (fl a) (runAt a t)) =
        (runsList rs).map fun y => H (c y) y
  | [], _ => rfl
  | a :: rs, h => by
      rw [List.flatMap_cons, runsList_cons', List.map_append, flatMap_runs_const H c fl rs
        (fun b hb => h b (List.mem_cons_of_mem _ hb)), List.map_map]
      congr 1
      exact List.map_congr_left fun t ht => by
        rw [Function.comp_apply, h a List.mem_cons_self t (List.mem_range.mp ht)]

end SymPlGH.Algorithm.Bands

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted
  FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Algorithm.Bands
open PlanarCounting.Statement (ExactFieldPresentation)

namespace CutGraph

section Runs

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- A segment read backwards. -/
def flipSeg : ReadSeg R → ReadSeg R
  | .run st len rev d g => .run st len (!rev) d g
  | .lit s => .lit s

/-- **Segments read backwards**: in the reverse order, each read backwards. -/
def revSegs (segs : List (ReadSeg R)) : List (ReadSeg R) := (segs.map flipSeg).reverse


/-! ### The slots of runs in any group -/

/-- **A forward run has the slots of the values at its coordinates**, in any group. -/
theorem segSlots_run_fwd {G : Type} [Group G] (leaf : ℕ → G) {vals : List (CutValG G)} (u : ℕ → CutValG G)
    (d : Bool) (g : AccTerm) : ∀ (l st : ℕ), (∀ t < l, vals[st + t]? = some (u t)) →
      segSlots leaf vals (.run st l false d g) =
        (List.range l).map fun t => valSlot (R := R) (g.eval leaf (fun _ => 1)) (if d then dualV (u t) else u t)
  | 0, _, _ => by simp [segSlots]
  | l + 1, st, h => by
      rw [segSlots_run_append leaf vals st l 1 d g, segSlots_run_fwd leaf u d g l st fun t ht => h t (by omega),
        segSlots_run_one leaf (h l (by omega)) d g, List.range_succ, List.map_append, List.map_singleton]

/-- **A run has the slots of the values at its coordinates in the order of the run**, in any group. -/
theorem segSlots_run_eq {G : Type} [Group G] (leaf : ℕ → G) {vals : List (CutValG G)} (w : ℕ → CutValG G)
    (N : ℕ) (a : Run) (hw : ∀ t < a.2.1, vals[N + runAt a t]? = some (w (runAt a t))) (d : Bool) (g : AccTerm) :
    segSlots leaf vals (.run (N + a.1) a.2.1 a.2.2 d g) =
      (List.range a.2.1).map fun t =>
        valSlot (R := R) (g.eval leaf (fun _ => 1)) (if d then dualV (w (runAt a t)) else w (runAt a t)) := by
  obtain ⟨s, l, b⟩ := a
  dsimp only at hw ⊢
  cases b with
  | false =>
      have hra : ∀ t, runAt (s, l, false) t = s + t := fun t => by simp only [runAt, Bool.false_eq_true, ↓reduceIte]
      simp only [hra] at hw ⊢
      exact segSlots_run_fwd leaf (fun t => w (s + t)) d g l (N + s) fun t ht => by
        rw [Nat.add_assoc]
        exact hw t ht
  | true =>
      have hra : ∀ t, runAt (s, l, true) t = s + l - 1 - t := fun t => by simp only [runAt, ↓reduceIte]
      simp only [hra] at hw ⊢
      rw [segSlots_run_rev, segSlots_run_fwd leaf (fun t => w (s + t)) d g l (N + s) fun t ht => by
        have := hw (l - 1 - t) (by omega)
        rwa [show s + l - 1 - (l - 1 - t) = s + t by omega, ← Nat.add_assoc] at this]
      refine List.ext_getElem (by simp) fun t h1 h2 => ?_
      simp only [List.length_reverse, List.length_map, List.length_range] at h1
      simp only [List.getElem_reverse, List.getElem_map, List.getElem_range, List.length_map, List.length_range]
      rw [show s + (l - 1 - t) = s + l - 1 - t by omega]

/-- The slots of a flipped segment are the reversed slots. -/
theorem segSlots_flipSeg {G : Type} [Group G] (leaf : ℕ → G) (vals : List (CutValG G)) (s : ReadSeg R) :
    segSlots leaf vals (flipSeg s) = (segSlots leaf vals s).reverse := by
  cases s with
  | lit s => rfl
  | run st len rev d g =>
      cases rev <;> simp only [flipSeg, segSlots, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        List.reverse_reverse]

/-- **Segments read backwards have the reversed slots.** -/
theorem flatMap_revSegs_slots {G : Type} [Group G] (leaf : ℕ → G) (vals : List (CutValG G)) (segs : List (ReadSeg R)) :
    (revSegs segs).flatMap (segSlots leaf vals) = (segs.flatMap (segSlots leaf vals)).reverse := by
  induction segs with
  | nil => rfl
  | cons s segs ih =>
      rw [revSegs, List.map_cons, List.reverse_cons, List.flatMap_append, ← revSegs, ih]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, segSlots_flipSeg, List.reverse_append]

end Runs

section Ports

variable {L : ExactFieldPresentation} {R : RecordDatum L} (rail : Letter → Bool) (p : MacroState)
  {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ}

/-- **The runs of a port cut at the blocks of the owners.** -/
def portRunsCut (v k : ℕ) : List Run := refineRuns (blockBounds rail p) (portRuns rail p v k)

/-- **The segments of the exposed ends of a port**, under a group term and dualized when the flag differs from their
end bits: the runs of the port cut at the blocks of the owners, at the states of kind `false`. -/
def portSegs (q : ℕ × Bool) (d : Bool) (g : AccTerm) : List (ReadSeg R) :=
  match portVertex p q with
  | some vk => (portRunsCut rail p vk.1 vk.2).map fun a =>
      .run (endTotal rail p + a.1) a.2.1 a.2.2 (d == endBit (endOfPos rail p (runAt a 0))) g
  | none => []

/-- **The segments read at the cup and the cap of a rotation and at the cap of a ribbon**: the exposed ends of the port
reversed and dualized, then in order, under the prefix; the exposed ends of the two ports of the ribbon in order, each
under its prefix. -/
def portOriginSegs : KeyOrigin → List (ReadSeg R)
  | .word _ _ => []
  | .rotCup q P => revSegs (portSegs rail p q true P) ++ portSegs rail p q false P
  | .rotCap q P => revSegs (portSegs rail p q true P) ++ portSegs rail p q false P
  | .ribCap q₀ P₀ q₁ P₁ => portSegs rail p q₀ false P₀ ++ portSegs rail p q₁ false P₁

variable {rail p}

/-! ### The slots of the ports in any group -/

/-- **The exposed ends of a port have the slots of runs of the values**, at every leaf assignment in every group, the
values at the ends off the rails being those at their states of kind `false`. -/
theorem portSegs_slots (hF : PortFacts listOne tsrc p) (hRl : RailFacts listOne tsrc rail p) (hpr : PortsOff rail p)
    {G : Type} [Group G] (leaf : ℕ → G) {w : CEnd → CutValG G} {vals : List (CutValG G)}
    (hvals : ∀ e ∈ endsOf rail p, vals[cutCoord rail p e false]? = some (w e)) (q : ℕ × Bool) (d : Bool)
    (g : AccTerm) :
    (portItems (R := R) p q d g).flatMap (readSlot leaf w) = (portSegs rail p q d g).flatMap (segSlots leaf vals) := by
  unfold portItems portSegs
  cases hpv : portVertex p q with
  | none => rfl
  | some vk =>
      obtain ⟨v, k⟩ := vk
      obtain ⟨hv, hk, rfl⟩ := portVertex_spec hpv
      dsimp only
      have hmem : ∀ i < portLen p (portOf p v k), exposedEnd p v k i ∈ endsOf rail p := fun i hi =>
        exposedEnd_mem hF hRl hv hk hi (hpr v hv k hk i hi)
      have hrl : runsList (portRunsCut rail p v k) =
          (List.range (portLen p (portOf p v k))).map fun i => endPos rail p (exposedEnd p v k i) := by
        rw [portRunsCut, runsList_refineRuns, runsList_portRuns hF hRl hpr hv hk]
      -- every coordinate of a cut run is that of an exposed end
      have hcoord : ∀ a ∈ portRunsCut rail p v k, ∀ t < a.2.1, ∃ i < portLen p (portOf p v k),
          endPos rail p (exposedEnd p v k i) = runAt a t := by
        intro a ha t ht
        have hy : runAt a t ∈ runsList (portRunsCut rail p v k) :=
          List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩⟩
        rw [hrl] at hy
        obtain ⟨i, hi, he⟩ := List.mem_map.mp hy
        exact ⟨i, List.mem_range.mp hi, he⟩
      -- the end bits are constant on a cut run
      have hbit : ∀ a ∈ portRunsCut rail p v k, ∀ t < a.2.1,
          endBit (endOfPos rail p (runAt a 0)) = endBit (endOfPos rail p (runAt a t)) := by
        intro a ha t ht
        obtain ⟨i, hi, hei⟩ := hcoord a ha 0 (by omega)
        obtain ⟨j, hj, hej⟩ := hcoord a ha t ht
        have hnb := refineRuns_noBound _ _ a ha
        have h0 := runAt_inIv a (t := 0) (by omega)
        have ht' := runAt_inIv a ht
        rw [← hei, ← hej, endOfPos_endPos hF.addrs (hmem i hi), endOfPos_endPos hF.addrs (hmem j hj)]
        rcases le_total (endPos rail p (exposedEnd p v k i)) (endPos rail p (exposedEnd p v k j)) with hle | hle
        · exact endBit_eq_of_noBound hF hRl hpr (Or.inl rfl) hv hk hi hj hle fun z hz ⟨c1, c2⟩ =>
            hnb z hz ⟨by omega, by omega⟩
        · exact (endBit_eq_of_noBound hF hRl hpr (Or.inl rfl) hv hk hj hi hle fun z hz ⟨c1, c2⟩ =>
            hnb z hz ⟨by omega, by omega⟩).symm
      -- the values at the coordinates of the cut runs
      have hw : ∀ a ∈ portRunsCut rail p v k, ∀ t < a.2.1,
          vals[endTotal rail p + runAt a t]? = some (w (endOfPos rail p (runAt a t))) := by
        intro a ha t ht
        obtain ⟨i, hi, hei⟩ := hcoord a ha t ht
        rw [← hei, endOfPos_endPos hF.addrs (hmem i hi)]
        have := hvals _ (hmem i hi)
        simpa only [cutCoord, Bool.false_eq_true, ↓reduceIte] using this
      rw [List.flatMap_map, List.flatMap_map]
      simp only [readSlot_letter]
      rw [← List.map_eq_flatMap]
      rw [List.flatMap_congr (fun a ha => segSlots_run_eq leaf (fun y => w (endOfPos rail p y)) (endTotal rail p)
        a (hw a ha) _ g)]
      rw [flatMap_runs_const (fun fl y => valSlot (R := R) (g.eval leaf (fun _ => 1))
          (if fl then dualV (w (endOfPos rail p y)) else w (endOfPos rail p y)))
        (fun y => d == endBit (endOfPos rail p y)) (fun a => d == endBit (endOfPos rail p (runAt a 0)))
        _ fun a ha t ht => by rw [hbit a ha t ht], hrl, List.map_map]
      refine List.map_congr_left fun i hi => ?_
      simp only [Function.comp_apply, endOfPos_endPos hF.addrs (hmem i (List.mem_range.mp hi))]

/-- **The slots of the letters read at the cup and the cap of a rotation and at the cap of a ribbon are those of runs
of the values.**
-/
theorem portOriginSegs_slots {X : CompressedExpansion R.signature} {NT : NodeTables R.signature} {Dd : ReplayDeco}
    {hpos : ∀ a, 0 < R.readerCount a} {transportLabel : ℕ} {coreOf : ℕ → Option CoreKind}
    (hF : PortFacts listOne tsrc p) (hRl : RailFacts listOne tsrc rail p) (hpr : PortsOff rail p)
    {G : Type} [Group G] (leaf : ℕ → G) {w : CEnd → CutValG G} {vals : List (CutValG G)}
    (hvals : ∀ e ∈ endsOf rail p, vals[cutCoord rail p e false]? = some (w e)) {o : KeyOrigin}
    (ho : ∀ v k, o ≠ .word v k) :
    (originRead X NT Dd hpos transportLabel coreOf rail p o).flatMap (readSlot leaf w) =
      (portOriginSegs rail p o).flatMap (segSlots leaf vals) := by
  cases o with
  | word v k => exact absurd rfl (ho v k)
  | rotCup q P =>
      simp only [originRead, portOriginSegs, List.flatMap_append, flatMap_reverse_readSlot, flatMap_revSegs_slots,
        portSegs_slots hF hRl hpr leaf hvals]
  | rotCap q P =>
      simp only [originRead, portOriginSegs, List.flatMap_append, flatMap_reverse_readSlot, flatMap_revSegs_slots,
        portSegs_slots hF hRl hpr leaf hvals]
  | ribCap q₀ P₀ q₁ P₁ =>
      simp only [originRead, portOriginSegs, List.flatMap_append, portSegs_slots hF hRl hpr leaf hvals]

/-- **The letters read at the cup and the cap of a rotation and at the cap of a ribbon are runs of the values.**
-/
theorem portOriginSegs_spec {X : CompressedExpansion R.signature} {NT : NodeTables R.signature} {Dd : ReplayDeco}
    {hpos : ∀ a, 0 < R.readerCount a} {transportLabel : ℕ} {coreOf : ℕ → Option CoreKind}
    (hF : PortFacts listOne tsrc p) (hRl : RailFacts listOne tsrc rail p) (hpr : PortsOff rail p)
    (D : DecoReading R) (leaf : ℕ → R.Perms) {w : CEnd → CutVal R} {vals : List (CutVal R)}
    (hvals : ∀ e ∈ endsOf rail p, vals[cutCoord rail p e false]? = some (w e)) {o : KeyOrigin}
    (ho : ∀ v k, o ≠ .word v k) :
    (originRead X NT Dd hpos transportLabel coreOf rail p o).flatMap (readItem D leaf w) =
      (portOriginSegs rail p o).flatMap (segLetters D leaf vals) := by
  rw [flatMap_readItem_eq_map, portOriginSegs_slots hF hRl hpr leaf hvals ho]
  rw [List.map_flatMap]
  congr 1
  funext s
  exact (segLetters_eq_map_segSlots D leaf vals s).symm

end Ports

end CutGraph

end SymPlGH.Record.Direct
