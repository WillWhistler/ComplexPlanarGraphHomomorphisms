module

public import SymPlGH.Even.Direct.Cut.CutPortRuns
public import SymPlGH.Even.Direct.Cut.CutPiecesB1

/-!
# The steps across the ribbons

See Lemma 14.34. Across a ribbon the two exposed lists are paired in reverse order, by scanning their
lengths and splitting at the smaller remaining length, and the positions read at the starts are removed. On the states
of kind `true` of the exposed ends of a port (coordinates the runs of the port, `portRuns`), the step goes to the state
of kind `false` of the exposed end at the reflected position of the other end of the ribbon (`partnerRuns`, the runs of
that port read backwards and placed at the states `false`). The pieces pair the two lists of runs (`pairRuns`),
normalized, with the read positions removed (`cutAllIv`), given as intervals of port positions in any order
(`ReadsList`) and moved to coordinates along the runs of the port (`readIvs`, `mem_readIvs_iff`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Algorithm.Bands

variable {B : Type}

/-- **Piece sets with disjoint covered sets together.** -/
theorem pieceSet_flatMap {α : Type} {F : ℕ → ℕ} {D : α → ℕ → Prop} {ps : α → List (CPiece B)} :
    ∀ (xs : List α), (∀ a ∈ xs, PieceSet (D a) F (ps a)) → xs.Pairwise (fun a b => ∀ x, ¬ (D a x ∧ D b x)) →
      PieceSet (fun x => ∃ a ∈ xs, D a x) F (xs.flatMap ps)
  | [], _, _ => ⟨fun q hq => absurd hq (by simp), by simp, fun x => by simp, fun q hq => absurd hq (by simp)⟩
  | a :: xs, h, hdisj => by
      have ha := h a List.mem_cons_self
      have ih := pieceSet_flatMap xs (fun b hb => h b (List.mem_cons_of_mem _ hb)) (List.pairwise_cons.mp hdisj).2
      have hab := (List.pairwise_cons.mp hdisj).1
      rw [List.flatMap_cons]
      refine ⟨fun q hq => ?_, ?_, fun x => ?_, fun q hq => ?_⟩
      · rcases List.mem_append.mp hq with hq | hq
        · exact ha.pos q hq
        · exact ih.pos q hq
      · refine List.pairwise_append.mpr ⟨ha.dom_disj, ih.dom_disj, fun q hq q' hq' y ⟨hy, hy'⟩ => ?_⟩
        have h1 : D a y := (ha.cover y).mp ⟨q, hq, hy⟩
        obtain ⟨b, hb, h2⟩ := (ih.cover y).mp ⟨q', hq', hy'⟩
        exact hab b hb y ⟨h1, h2⟩
      · constructor
        · rintro ⟨q, hq, hx⟩
          rcases List.mem_append.mp hq with hq | hq
          · exact ⟨a, List.mem_cons_self, (ha.cover x).mp ⟨q, hq, hx⟩⟩
          · obtain ⟨b, hb, hbx⟩ := (ih.cover x).mp ⟨q, hq, hx⟩
            exact ⟨b, List.mem_cons_of_mem _ hb, hbx⟩
        · rintro ⟨b, hb, hbx⟩
          rcases List.mem_cons.mp hb with rfl | hb
          · obtain ⟨q, hq, hx⟩ := (ha.cover x).mpr hbx
            exact ⟨q, List.mem_append_left _ hq, hx⟩
          · obtain ⟨q, hq, hx⟩ := (ih.cover x).mpr ⟨b, hb, hbx⟩
            exact ⟨q, List.mem_append_right _ hq, hx⟩
      · rcases List.mem_append.mp hq with hq | hq
        · exact ha.agree q hq
        · exact ih.agree q hq

/-- **A piece set for a map is one for every map agreeing with it on the covered set.** -/
theorem PieceSet.congr {D : ℕ → Prop} {F G : ℕ → ℕ} {ps : List (CPiece B)} (h : PieceSet D F ps)
    (hFG : ∀ x, D x → F x = G x) : PieceSet D G ps :=
  ⟨h.pos, h.dom_disj, h.cover, fun q hq x hx => by
    rw [h.agree q hq x hx, hFG x ((h.cover x).mp ⟨q, hq, hx⟩)]⟩

/-- **A piece set covering a smaller set** keeps its pieces inside the covered parts. -/
theorem PieceSet.mono_cover {D D' : ℕ → Prop} {F : ℕ → ℕ} {ps : List (CPiece B)} (h : PieceSet D F ps)
    (hD : ∀ x, D x ↔ D' x) : PieceSet D' F ps :=
  ⟨h.pos, h.dom_disj, fun x => (h.cover x).trans (hD x), h.agree⟩

/-- **A piece set with its codes changed.** -/
theorem PieceSet.recode {C : Type} {D : ℕ → Prop} {F : ℕ → ℕ} {ps : List (CPiece B)} (h : PieceSet D F ps)
    (f : CPiece B → C) : PieceSet D F (ps.map fun q => (q.1, f q)) := by
  refine ⟨fun q hq => ?_, ?_, fun x => ?_, fun q hq x hx => ?_⟩
  · obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
    exact h.pos q₀ hq₀
  · rw [List.pairwise_map]
    exact h.dom_disj.imp fun hab y hy => hab y hy
  · rw [← h.cover x]
    constructor
    · rintro ⟨q, hq, hx⟩
      obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
      exact ⟨q₀, hq₀, hx⟩
    · rintro ⟨q₀, hq₀, hx⟩
      exact ⟨(q₀.1, f q₀), List.mem_map.mpr ⟨q₀, hq₀, rfl⟩, hx⟩
  · obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
    exact h.agree q₀ hq₀ x hx

/-- **The coordinates of a list of runs** are those of the intervals of its runs. -/
theorem mem_runsList_iff {rs : List Run} {x : ℕ} : x ∈ runsList rs ↔ ∃ r ∈ rs, InIv x (r.1, r.2.1) := by
  unfold runsList
  simp only [List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨r, hr, k, hk, rfl⟩
    refine ⟨r, hr, ?_⟩
    unfold runAt
    split_ifs <;> simp only [InIv] <;> omega
  · rintro ⟨r, hr, h1, h2⟩
    refine ⟨r, hr, ?_⟩
    by_cases hd : r.2.2 = true
    · exact ⟨r.1 + r.2.1 - 1 - x, by omega, by simp only [runAt, hd, ↓reduceIte]; omega⟩
    · exact ⟨x - r.1, by omega, by simp only [runAt, hd, Bool.false_eq_true, ↓reduceIte]; omega⟩

/-- The entries of a slice of the images of the first `n` numbers. -/
theorem mem_take_drop_map_range {f : ℕ → ℕ} {n a l x : ℕ} :
    x ∈ (((List.range n).map f).drop a).take l ↔ ∃ j, a ≤ j ∧ j < a + l ∧ j < n ∧ f j = x := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨t, ht, rfl⟩
    simp only [List.length_take, List.length_drop, List.length_map, List.length_range] at ht
    exact ⟨a + t, by omega, by omega, by omega, by
      simp only [List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range]⟩
  · rintro ⟨j, h1, h2, h3, rfl⟩
    refine ⟨j - a, by simp only [List.length_take, List.length_drop, List.length_map, List.length_range]; omega, ?_⟩
    simp only [List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range]
    congr 1
    omega

end SymPlGH.Algorithm.Bands

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Algorithm.Bands SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
open PlanarCounting.Statement (ExactFieldPresentation)

namespace CutGraph

variable {L : ExactFieldPresentation} {R : RecordDatum L} (NT : NodeTables R.signature) (Dd : ReplayDeco) (rail :
    Letter → Bool) (p : MacroState)
  {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ}

/-- **The coordinates of the partners across the ribbon of a port**: the runs of the other end of the ribbon read
backwards, placed at the states `false`. -/
def partnerRuns (v k : ℕ) : List Run :=
  match portVertex p ((portOf p v k).1, !(portOf p v k).2) with
  | some uk => (revRuns (portRuns rail p uk.1 uk.2)).map (shiftRun (endTotal rail p))
  | none => []

/-- **The ribbon map of a port** on coordinates: the coordinate of the paired state. -/
def ribbonMap (v k x : ℕ) : ℕ :=
  (((runsList (portRuns rail p v k)).zip (runsList (partnerRuns rail p v k))).lookup x).getD 0

/-- **The read lists**: at every port of every vertex, intervals `(a, l)` of port positions covering exactly the read
positions. -/
def ReadsList (rd : ℕ → ℕ → List (ℕ × ℕ)) : Prop :=
  ∀ v < p.1.2.2.length, ∀ k < (vertexAt p v).2.length, ∀ i < portLen p (portOf p v k),
    (∃ iv ∈ rd v k, iv.1 ≤ i ∧ i < iv.1 + iv.2) ↔ readAt NT Dd p (portOf p v k) i = true

/-- **The read positions of a port as intervals of coordinates**: the runs of the exposed ends at the port positions
of each read interval. -/
def readIvs (rd : ℕ → ℕ → List (ℕ × ℕ)) (v k : ℕ) : List (ℕ × ℕ) :=
  (rd v k).flatMap fun iv => (sliceRuns iv.1 iv.2 (portRuns rail p v k)).map fun r => (r.1, r.2.1)

/-- **The pieces across the ribbon of a port**: the pairing of its runs with the runs of the partners, normalized, the
read positions removed. -/
def ribbonPortPieces (rd : ℕ → ℕ → List (ℕ × ℕ)) (v k : ℕ) : List (CPiece Unit) :=
  cutAllIv (readIvs rail p rd v k)
    ((normalize (pairRuns (portRuns rail p v k) (partnerRuns rail p v k))).map fun q => (q, ()))

variable {NT Dd rail p}

/-- **The coordinates of the read intervals of a port**: those of its exposed ends at the positions of the intervals. -/
theorem mem_readIvs_iff {rd : ℕ → ℕ → List (ℕ × ℕ)} {v k x : ℕ}
    (hdom : runsList (portRuns rail p v k) = (List.range (portLen p (portOf p v k))).map fun i =>
      endPos rail p (exposedEnd p v k i)) :
    (∃ dv ∈ readIvs rail p rd v k, InIv x dv) ↔ ∃ iv ∈ rd v k, ∃ j, iv.1 ≤ j ∧ j < iv.1 + iv.2 ∧
      j < portLen p (portOf p v k) ∧ endPos rail p (exposedEnd p v k j) = x := by
  unfold readIvs
  simp only [List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨dv, ⟨iv, hiv, r, hr, rfl⟩, hx⟩
    have hx' : x ∈ runsList (sliceRuns iv.1 iv.2 (portRuns rail p v k)) := mem_runsList_iff.mpr ⟨r, hr, hx⟩
    rw [sliceRuns, runsList_takeRuns, runsList_dropRuns, hdom] at hx'
    exact ⟨iv, hiv, mem_take_drop_map_range.mp hx'⟩
  · rintro ⟨iv, hiv, hj⟩
    have hx' : x ∈ runsList (sliceRuns iv.1 iv.2 (portRuns rail p v k)) := by
      rw [sliceRuns, runsList_takeRuns, runsList_dropRuns, hdom]
      exact mem_take_drop_map_range.mpr hj
    obtain ⟨r, hr, hx⟩ := mem_runsList_iff.mp hx'
    exact ⟨(r.1, r.2.1), ⟨iv, hiv, r, hr, rfl⟩, hx⟩

/-- **The exposed ends of the ports are distinct.** -/
theorem exposedEnd_inj (hF : PortFacts listOne tsrc p) {v k i v' k' i' : ℕ} (hv : v < p.1.2.2.length)
    (hk : k < (vertexAt p v).2.length) (hi : i < portLen p (portOf p v k)) (hv' : v' < p.1.2.2.length)
    (hk' : k' < (vertexAt p v').2.length) (hi' : i' < portLen p (portOf p v' k'))
    (h : exposedEnd p v k i = exposedEnd p v' k' i') : v = v' ∧ k = k' ∧ i = i' := by
  cases hvt : (vertexAt p v).1 with
  | inl c =>
      cases hvt' : (vertexAt p v').1 with
      | inl c' =>
          rw [exposedEnd_inl hvt, exposedEnd_inl hvt'] at h
          cases h
          exact ⟨rfl, rfl, rfl⟩
      | inr r' =>
          obtain ⟨hlt', he'⟩ := exposedEnd_owner hF hv' hvt' hk' hi'
          rw [exposedEnd_inl hvt, he'] at h
          cases h
  | inr r =>
      obtain ⟨hlt, he⟩ := exposedEnd_owner hF hv hvt hk hi
      cases hvt' : (vertexAt p v').1 with
      | inl c' =>
          rw [he, exposedEnd_inl hvt'] at h
          cases h
      | inr r' =>
          obtain ⟨hlt', he'⟩ := exposedEnd_owner hF hv' hvt' hk' hi'
          rw [he, he'] at h
          simp only [CEnd.own.injEq] at h
          have h1 := recPort_tgt hF hv hvt hk hi hlt
          have h2 := recPort_tgt hF hv' hvt' hk' hi' hlt'
          rw [h.1, h.2, h2] at h1
          simp only [Option.some.injEq, Prod.mk.injEq] at h1
          exact ⟨h1.1.symm, h1.2.1.symm, h1.2.2.symm⟩

/-- The coordinates of the exposed ends of a port are distinct. -/
theorem nodup_portRuns (hF : PortFacts listOne tsrc p) (hRl : RailFacts listOne tsrc rail p) (hpr : PortsOff rail p)
    {v k : ℕ} (hv : v < p.1.2.2.length) (hk : k < (vertexAt p v).2.length) :
    (runsList (portRuns rail p v k)).Nodup := by
  rw [runsList_portRuns hF hRl hpr hv hk]
  refine List.nodup_range.map_on fun i hi j hj hij => ?_
  have hi' := List.mem_range.mp hi
  have hj' := List.mem_range.mp hj
  have hmi := exposedEnd_mem hF hRl hv hk hi' (hpr v hv k hk i hi')
  have hmj := exposedEnd_mem hF hRl hv hk hj' (hpr v hv k hk j hj')
  exact (exposedEnd_inj hF hv hk hi' hv hk hj' (endPos_inj hF.addrs hmi hmj hij)).2.2

/-- **The coordinates of the partners across the ribbon of a port.** -/
theorem runsList_partnerRuns (hF : PortFacts listOne tsrc p) (hRl : RailFacts listOne tsrc rail p)
    (hpr : PortsOff rail p) {v k : ℕ} (hv : v < p.1.2.2.length) (hk : k < (vertexAt p v).2.length) :
    ∃ u k', portVertex p ((portOf p v k).1, !(portOf p v k).2) = some (u, k') ∧ u < p.1.2.2.length ∧
      k' < (vertexAt p u).2.length ∧ portOf p u k' = ((portOf p v k).1, !(portOf p v k).2) ∧
      runsList (partnerRuns rail p v k) = (List.range (portLen p (portOf p v k))).map fun i =>
        endTotal rail p + endPos rail p (exposedEnd p u k' (portLen p (portOf p v k) - 1 - i)) := by
  obtain ⟨u, k', hpv, hu, hk', hq⟩ := exists_portVertex_dual hF.dual hF.ports hv hk
  refine ⟨u, k', hpv, hu, hk', hq, ?_⟩
  have hlen : portLen p (portOf p u k') = portLen p (portOf p v k) := by rw [hq, portLen_dual]
  unfold partnerRuns
  rw [hpv]
  simp only
  rw [runsList_shift, runsList_revRuns, runsList_portRuns hF hRl hpr hu hk', hlen]
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.length_map, List.length_reverse, List.length_range] at h1
  rw [List.getElem_map, List.getElem_reverse, List.getElem_map, List.getElem_map, List.getElem_range,
    List.getElem_range]
  simp only [List.length_map, List.length_range]
  omega

/-- Looking up the `i`-th key of a zip with distinct keys gives the `i`-th value. -/
theorem lookup_zip_getElem {as bs : List ℕ} (hnd : as.Nodup) {i : ℕ} (ha : i < as.length) (hb : i < bs.length) :
    (as.zip bs).lookup as[i] = some bs[i] := by
  induction as generalizing bs i with
  | nil => exact absurd ha (Nat.not_lt_zero _)
  | cons a as ih =>
      cases bs with
      | nil => exact absurd hb (Nat.not_lt_zero _)
      | cons b bs =>
          rw [List.zip_cons_cons]
          rcases i with _ | i
          · simp [List.lookup]
          · have ha' : i < as.length := by simpa using ha
            have hne : as[i] ≠ a := fun h => (List.nodup_cons.mp hnd).1 (h ▸ List.getElem_mem ha')
            have hbeq : (as[i] == a) = false := by simpa using hne
            simp only [List.getElem_cons_succ, List.lookup, hbeq]
            exact ih (List.nodup_cons.mp hnd).2 ha' (by simpa using hb)

/-- **The pieces across the ribbon of a port**: they cover the coordinates of the exposed ends of the port at the
positions not read, and send each to the coordinate of the state `false` of its partner across the ribbon, each inside a
piece of the pairing of the runs. -/
theorem ribbonPortPieces_spec (hF : PortFacts listOne tsrc p) (hRl : RailFacts listOne tsrc rail p)
    (hpr : PortsOff rail p) {rd : ℕ → ℕ → List (ℕ × ℕ)} (hrd : ReadsList NT Dd p rd) {v k : ℕ}
    (hv : v < p.1.2.2.length) (hk : k < (vertexAt p v).2.length) :
    PieceSet (fun x => ∃ i < portLen p (portOf p v k), readAt NT Dd p (portOf p v k) i = false ∧
        x = endPos rail p (exposedEnd p v k i)) (cutStep NT Dd rail listOne tsrc p) (ribbonPortPieces rail p rd v k) ∧
      ∀ q' ∈ ribbonPortPieces rail p rd v k, ∃ pc ∈ pairRuns (portRuns rail p v k) (partnerRuns rail p v k),
        pc.1 ≤ q'.1.1 ∧ q'.1.1 + q'.1.2.2.1 ≤ pc.1 + pc.2.2.1 := by
  have hdom := runsList_portRuns hF hRl hpr hv hk
  obtain ⟨u, k', hpv, hu, hk', hq, himg⟩ := runsList_partnerRuns hF hRl hpr hv hk
  have hnd := nodup_portRuns hF hRl hpr hv hk
  have hlen1 : (runsList (portRuns rail p v k)).length = portLen p (portOf p v k) := by rw [hdom]; simp
  have hlen2 : (runsList (partnerRuns rail p v k)).length = portLen p (portOf p v k) := by rw [himg]; simp
  have hdomi : ∀ i (h : i < (runsList (portRuns rail p v k)).length),
      (runsList (portRuns rail p v k))[i] = endPos rail p (exposedEnd p v k i) := by
    intro i h
    simp only [hdom, List.getElem_map, List.getElem_range]
  have himgi : ∀ i (h : i < (runsList (partnerRuns rail p v k)).length),
      (runsList (partnerRuns rail p v k))[i] =
        endTotal rail p + endPos rail p (exposedEnd p u k' (portLen p (portOf p v k) - 1 - i)) := by
    intro i h
    simp only [himg, List.getElem_map, List.getElem_range]
  -- the pairing agrees with the ribbon map
  have hag : ∀ pc ∈ pairRuns (portRuns rail p v k) (partnerRuns rail p v k), ∀ x, InIv x (pc.1, pc.2.2.1) →
      pieceAt x pc = some (ribbonMap rail p v k x) := by
    intro pc hpc x hx
    obtain ⟨y, hy⟩ : ∃ y, pieceAt x pc = some y := ⟨_, pieceAt_eq_some_iff.mpr ⟨hx, rfl⟩⟩
    obtain ⟨j, hj1, hj2, hjx, hjy⟩ := pairRuns_agree hpc hy
    rw [List.getElem?_eq_getElem hj1, Option.some.injEq] at hjx
    rw [List.getElem?_eq_getElem hj2, Option.some.injEq] at hjy
    rw [hy, ribbonMap, ← hjx, lookup_zip_getElem hnd hj1 hj2, Option.getD_some, hjy]
  obtain ⟨h1, h1'⟩ := pieceSet_normalize hag
  obtain ⟨h2, h2'⟩ := pieceSet_cutAllIv (readIvs rail p rd v k) h1
  -- the covered set
  have hmemDom : ∀ x, (∃ pc ∈ pairRuns (portRuns rail p v k) (partnerRuns rail p v k), InIv x (pc.1, pc.2.2.1)) ↔
      ∃ i < portLen p (portOf p v k), x = endPos rail p (exposedEnd p v k i) := by
    intro x
    constructor
    · rintro ⟨pc, hpc, hx⟩
      have hy := pieceAt_eq_some_iff.mpr ⟨hx, rfl⟩
      obtain ⟨j, hj1, -, hjx, -⟩ := pairRuns_agree hpc hy
      rw [List.getElem?_eq_getElem hj1, Option.some.injEq] at hjx
      exact ⟨j, by omega, by rw [← hjx, hdomi]⟩
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨pc, hpc, hpx⟩ := pairRuns_cover (as := portRuns rail p v k) (bs := partnerRuns rail p v k)
        (k := i) (by omega) (by omega)
      have hx := (pieceAt_eq_some_iff.mp hpx).1
      rw [hdomi] at hx
      exact ⟨pc, hpc, hx⟩
  have hmem : ∀ i < portLen p (portOf p v k), exposedEnd p v k i ∈ endsOf rail p := fun i hi =>
    exposedEnd_mem hF hRl hv hk hi (hpr v hv k hk i hi)
  have hcov : ∀ x, ((∃ pc ∈ pairRuns (portRuns rail p v k) (partnerRuns rail p v k), InIv x (pc.1, pc.2.2.1)) ∧
      ∀ dv ∈ readIvs rail p rd v k, ¬ InIv x dv) ↔ ∃ i < portLen p (portOf p v k),
        readAt NT Dd p (portOf p v k) i = false ∧ x = endPos rail p (exposedEnd p v k i) := by
    intro x
    rw [hmemDom]
    constructor
    · rintro ⟨⟨i, hi, rfl⟩, hno⟩
      refine ⟨i, hi, ?_, rfl⟩
      by_contra hread
      have hread' : readAt NT Dd p (portOf p v k) i = true := by simpa using hread
      obtain ⟨iv, hiv, h1, h2⟩ := (hrd v hv k hk i hi).mpr hread'
      obtain ⟨dv, hdv, hin⟩ := (mem_readIvs_iff hdom).mpr ⟨iv, hiv, i, h1, h2, hi, rfl⟩
      exact hno dv hdv hin
    · rintro ⟨i, hi, hread, rfl⟩
      refine ⟨⟨i, hi, rfl⟩, fun dv hdv hin => ?_⟩
      obtain ⟨iv, hiv, j, hj1, hj2, hjl, hx⟩ := (mem_readIvs_iff hdom).mp ⟨dv, hdv, hin⟩
      have := (exposedEnd_inj hF hv hk hi hv hk hjl (endPos_inj hF.addrs (hmem i hi) (hmem j hjl) hx.symm)).2.2
      subst this
      have := (hrd v hv k hk i hi).mp ⟨iv, hiv, hj1, hj2⟩
      rw [hread] at this
      exact absurd this (by simp)
  have h3 := h2.mono_cover hcov
  refine ⟨h3.congr fun x ⟨i, hi, hread, hx⟩ => ?_, fun q' hq' => ?_⟩
  · subst hx
    have hlt := endPos_lt hF.addrs (hmem i hi)
    obtain ⟨u₀, k₀, hpv₀, -, -, -, hc⟩ := crossPartner_eq NT Dd hF hv hk i
    rw [hpv] at hpv₀
    simp only [Option.some.injEq, Prod.mk.injEq] at hpv₀
    obtain ⟨rfl, rfl⟩ := hpv₀
    unfold cutStep
    rw [ite_eq_left hlt, endOfPos_endPos hF.addrs (hmem i hi), bPartner_exposed NT Dd hF hv hk hi, hc, hread]
    simp only [Bool.false_eq_true, ↓reduceIte, Option.getD_some]
    have hil : i < (runsList (portRuns rail p v k)).length := by omega
    rw [ribbonMap, ← hdomi i hil, lookup_zip_getElem hnd hil (by omega), Option.getD_some, himgi]
  · obtain ⟨q, hq, hq1, hq2, -⟩ := h2' q' hq'
    obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
    obtain ⟨pc, hpc, hp1, hp2⟩ := h1' q₀ hq₀
    exact ⟨pc, hpc, by simp only at hq1; omega, by simp only at hq2; omega⟩

variable (rail p) in
/-- **The first numbers of the blocks of the ends of every owner**, at the states of both kinds. -/
def blockBounds : List ℕ :=
  (List.range p.1.2.2.length).flatMap fun v =>
    match (vertexAt p v).1 with
    | .inr r => (Expr.endBounds p.1.1 rail r).flatMap fun z =>
        [vertexOff rail p v + z, endTotal rail p + vertexOff rail p v + z]
    | .inl _ => []

/-- Every end bound of a recipe vertex, shifted by its offset, is a block bound. -/
theorem mem_blockBounds {w : ℕ} (hw : w < p.1.2.2.length) {r : SymPlGH.Record.Direct.Expr}
    (hr : (vertexAt p w).1 = .inr r) {z : ℕ} (hz : z ∈ Expr.endBounds p.1.1 rail r) :
    vertexOff rail p w + z ∈ blockBounds rail p ∧ endTotal rail p + vertexOff rail p w + z ∈ blockBounds rail p := by
  unfold blockBounds
  constructor <;> refine List.mem_flatMap.mpr ⟨w, List.mem_range.mpr hw, ?_⟩ <;> rw [hr] <;>
    exact List.mem_flatMap.mpr ⟨z, hz, by simp⟩

/-- **Two exposed ends of a port with no first number of a block between their coordinates have one end bit**, the
coordinates read at the states of either kind (`off` zero or the number of ends). -/
theorem endBit_eq_of_noBound (hF : PortFacts listOne tsrc p) (hRl : RailFacts listOne tsrc rail p)
    (hpr : PortsOff rail p) {off : ℕ} (hoff : off = 0 ∨ off = endTotal rail p) {w kk i j : ℕ}
    (hw : w < p.1.2.2.length) (hkk : kk < (vertexAt p w).2.length) (hi : i < portLen p (portOf p w kk))
    (hj : j < portLen p (portOf p w kk))
    (hle : endPos rail p (exposedEnd p w kk i) ≤ endPos rail p (exposedEnd p w kk j))
    (hz : ∀ z ∈ blockBounds rail p, ¬ (off + endPos rail p (exposedEnd p w kk i) < z ∧
      z ≤ off + endPos rail p (exposedEnd p w kk j))) :
    endBit (exposedEnd p w kk i) = endBit (exposedEnd p w kk j) := by
  cases hwt : (vertexAt p w).1 with
  | inl c =>
      rw [exposedEnd_inl hwt, exposedEnd_inl hwt]
      rfl
  | inr r =>
      obtain ⟨hlti, hei⟩ := exposedEnd_owner hF hw hwt hkk hi
      obtain ⟨hltj, hej⟩ := exposedEnd_owner hF hw hwt hkk hj
      have hnd := addresses_nodup_of_owner hF hw hwt
      have hret : ∀ (m : ℕ) (hm : m < (Expr.tgtEnds p.1.1 r).length),
          (Expr.tgtEnds p.1.1 r)[m].1 ∈ Expr.retained p.1.1 rail r := fun m hm =>
        Expr.mem_retained.mpr ⟨Expr.mem_positions_of_tgtEnds p.1.1 (List.getElem_mem hm),
          by rw [tgtEnds_offRail hF hRl hpr hw hwt _ (List.getElem_mem hm)]⟩
      have hown : ∀ (m : ℕ) (hm : m < (Expr.tgtEnds p.1.1 r).length),
          ownerOf p (Expr.tgtEnds p.1.1 r)[m].1.1 = some (w, r) := fun m hm =>
        ownerOf_vertex hF.addrs hw hwt (addr_of_retained (hret m hm))
      rw [hei, hej] at hle hz ⊢
      rw [endPos_own (hown _ hlti), endPos_own (hown _ hltj)] at hle hz
      simp only [endBit]
      have hb := (Expr.endAt_block (ws := p.1.1) (rail := rail) hnd (Nat.le_of_add_le_add_left hle)
        (Expr.endCoord_lt (hret _ hltj)) fun z hz' ⟨h1, h2⟩ => by
          obtain ⟨m1, m2⟩ := mem_blockBounds (rail := rail) hw hwt hz'
          rcases hoff with rfl | rfl
          · exact hz _ m1 ⟨by omega, by omega⟩
          · exact hz _ m2 ⟨by omega, by omega⟩).2
      rw [Expr.endAt_endCoord (hret _ hlti), Expr.endAt_endCoord (hret _ hltj)] at hb
      exact hb

section State

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K) (Dd : ReplayDeco)
  (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (rail : Letter → Bool)
  (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (p : MacroState)

/-- **The coded pieces across the ribbon of a port**: cut at the blocks of the owners, each with the code of the step
at its first end. -/
def ribbonCoded (rd : ℕ → ℕ → List (ℕ × ℕ)) (v k : ℕ) : List (CPiece CutCode) :=
  (refineAll (blockBounds rail p) (ribbonPortPieces rail p rd v k)).map fun q =>
    (q.1, joinCodeAt X NT T Dd hpos transportLabel coreOf rail listOne tsrc p (endOfPos rail p q.1.1))

variable {X NT T Dd hpos transportLabel coreOf rail listOne tsrc p}

/-- **The weight of the step from an exposed end is the prefix ratio of its port.** -/
theorem joinWeight_exposedEnd (hF : PortFacts listOne tsrc p) {v k i : ℕ} (hv : v < p.1.2.2.length)
    (hk : k < (vertexAt p v).2.length) (hi : i < portLen p (portOf p v k)) :
    joinWeight X NT T Dd hpos transportLabel coreOf rail listOne tsrc p (exposedEnd p v k i) =
      AccTerm.mul (.inv (capPrefix X NT T Dd hpos transportLabel coreOf rail p
        ((portOf p v k).1, !(portOf p v k).2)))
        (capPrefix X NT T Dd hpos transportLabel coreOf rail p (portOf p v k)) := by
  cases hvt : (vertexAt p v).1 with
  | inl c =>
      rw [exposedEnd_inl hvt]
      rfl
  | inr r =>
      obtain ⟨hlt, he⟩ := exposedEnd_owner hF hv hvt hk hi
      have hnd := addresses_nodup_of_owner hF hv hvt
      have hx : (Expr.tgtEnds p.1.1 r)[portOffset p v k + i].1.1 ∈ r.addresses :=
        Expr.addr_of_mem_positions p.1.1 (Expr.mem_positions_of_tgtEnds p.1.1 (List.getElem_mem hlt))
      have hjp : Expr.joinPartner p.1.1 listOne tsrc r ((Expr.tgtEnds p.1.1 r)[portOffset p v k + i].1,
          (Expr.tgtEnds p.1.1 r)[portOffset p v k + i].2) = none := by
        rw [Prod.mk.eta]
        exact Expr.joinPartner_boundary p.1.1 listOne tsrc r hnd _ (Or.inr (List.getElem_mem hlt))
      rw [he]
      simp only [joinWeight, ownerOf_vertex hF.addrs hv hvt hx, hjp, Option.isSome_none, Bool.false_eq_true,
        ↓reduceIte, recPort_tgt hF hv hvt hk hi hlt]

/-- **The step and the code at an exposed end of a port position not read**: across the ribbon to the reflected
position of the other end, with the end bits of the two ends and the prefix ratio of the port. -/
theorem exposed_step (hF : PortFacts listOne tsrc p) (hRl : RailFacts listOne tsrc rail p) (hpr : PortsOff rail p)
    {v k i : ℕ} (hv : v < p.1.2.2.length) (hk : k < (vertexAt p v).2.length) (hi : i < portLen p (portOf p v k))
    (hread : readAt NT Dd p (portOf p v k) i = false) :
    ∃ u k', portVertex p ((portOf p v k).1, !(portOf p v k).2) = some (u, k') ∧ u < p.1.2.2.length ∧
      k' < (vertexAt p u).2.length ∧ portOf p u k' = ((portOf p v k).1, !(portOf p v k).2) ∧
      cutStep NT Dd rail listOne tsrc p (endPos rail p (exposedEnd p v k i)) =
        endTotal rail p + endPos rail p (exposedEnd p u k' (portLen p (portOf p v k) - 1 - i)) ∧
      joinCodeAt X NT T Dd hpos transportLabel coreOf rail listOne tsrc p (exposedEnd p v k i) =
        .act (endBit (exposedEnd p v k i) == endBit (exposedEnd p u k' (portLen p (portOf p v k) - 1 - i)))
          (AccTerm.mul (.inv (capPrefix X NT T Dd hpos transportLabel coreOf rail p
            ((portOf p v k).1, !(portOf p v k).2))) (capPrefix X NT T Dd hpos transportLabel coreOf rail p
              (portOf p v k))) := by
  obtain ⟨u, k', hpv, hu, hk', hq, hc⟩ := crossPartner_eq NT Dd hF hv hk i
  have hmem := exposedEnd_mem hF hRl hv hk hi (hpr v hv k hk i hi)
  have hb : bPartner NT Dd listOne tsrc p (exposedEnd p v k i) =
      some (exposedEnd p u k' (portLen p (portOf p v k) - 1 - i)) := by
    rw [bPartner_exposed NT Dd hF hv hk hi, hc, hread]
    rfl
  refine ⟨u, k', hpv, hu, hk', hq, ?_, ?_⟩
  · unfold cutStep
    rw [ite_eq_left (endPos_lt hF.addrs hmem), endOfPos_endPos hF.addrs hmem, hb]
    rfl
  · rw [joinCodeAt, hb, joinWeight_exposedEnd hF hv hk hi]

/-- **The coded pieces across the ribbon of a port**: a piece set for the step on the coordinates of the exposed ends
at the positions not read, each piece with the code of the step at every coordinate of it. -/
theorem ribbonCoded_spec (hF : PortFacts listOne tsrc p) (hRl : RailFacts listOne tsrc rail p) (hpr : PortsOff rail p)
    {rd : ℕ → ℕ → List (ℕ × ℕ)} (hrd : ReadsList NT Dd p rd) {v k : ℕ} (hv : v < p.1.2.2.length)
    (hk : k < (vertexAt p v).2.length) :
    PieceSet (fun x => ∃ i < portLen p (portOf p v k), readAt NT Dd p (portOf p v k) i = false ∧
        x = endPos rail p (exposedEnd p v k i)) (cutStep NT Dd rail listOne tsrc p)
        (ribbonCoded X NT T Dd hpos transportLabel coreOf rail listOne tsrc p rd v k) ∧
      ∀ q ∈ ribbonCoded X NT T Dd hpos transportLabel coreOf rail listOne tsrc p rd v k, ∀ x, InIv x (cdom q) →
        q.2 = joinCodeAt X NT T Dd hpos transportLabel coreOf rail listOne tsrc p (endOfPos rail p x) := by
  obtain ⟨h1, -⟩ := ribbonPortPieces_spec (Dd := Dd) (listOne := listOne) (tsrc := tsrc) hF hRl hpr hrd hv hk
  obtain ⟨h2, h2'⟩ := pieceSet_refineAll (blockBounds rail p) h1
  refine ⟨h2.recode _, fun q hq x hx => ?_⟩
  obtain ⟨q'', hq'', rfl⟩ := List.mem_map.mp hq
  have hx' : InIv x (cdom q'') := hx
  have hqp := h2.pos q'' hq''
  have hx0 : InIv q''.1.1 (cdom q'') := by simp only [InIv]; omega
  obtain ⟨i0, hi0, hr0, he0⟩ := (h2.cover _).mp ⟨q'', hq'', hx0⟩
  obtain ⟨i, hi, hr, he⟩ := (h2.cover x).mp ⟨q'', hq'', hx'⟩
  obtain ⟨-, -, -, hbd⟩ := h2' q'' hq''
  have hmem : ∀ j < portLen p (portOf p v k), exposedEnd p v k j ∈ endsOf rail p := fun j hj =>
    exposedEnd_mem hF hRl hv hk hj (hpr v hv k hk j hj)
  obtain ⟨u, k', hpv, hu, hk', hq', hs0, hc0⟩ := exposed_step (X := X) (NT := NT) (T := T) (hpos := hpos)
    (transportLabel := transportLabel) (coreOf := coreOf) hF hRl hpr hv hk hi0 hr0
  obtain ⟨u₁, k₁, hpv₁, -, -, -, hs, hc⟩ := exposed_step (X := X) (NT := NT) (T := T) (hpos := hpos)
    (transportLabel := transportLabel) (coreOf := coreOf) hF hRl hpr hv hk hi hr
  rw [hpv] at hpv₁
  simp only [Option.some.injEq, Prod.mk.injEq] at hpv₁
  obtain ⟨rfl, rfl⟩ := hpv₁
  show joinCodeAt X NT T Dd hpos transportLabel coreOf rail listOne tsrc p (endOfPos rail p q''.1.1) = _
  rw [he0, he, endOfPos_endPos hF.addrs (hmem i0 hi0), endOfPos_endPos hF.addrs (hmem i hi), hc0, hc]
  simp only [InIv] at hx'
  -- the end bits at the exposed ends
  have hb1 : endBit (exposedEnd p v k i0) = endBit (exposedEnd p v k i) :=
    endBit_eq_of_noBound hF hRl hpr (Or.inl rfl) hv hk hi0 hi (by omega) fun z hz ⟨c1, c2⟩ =>
      (hbd z hz).1 ⟨by omega, by omega⟩
  -- the end bits at the partners
  have hlen : portLen p (portOf p u k') = portLen p (portOf p v k) := by rw [hq', portLen_dual]
  have hy0 := h2.agree q'' hq'' _ hx0
  have hy := h2.agree q'' hq'' x (by simp only [InIv]; omega)
  rw [he0, hs0] at hy0
  rw [he, hs] at hy
  obtain ⟨-, hy0'⟩ := pieceAt_eq_some_iff.mp hy0
  obtain ⟨-, hy'⟩ := pieceAt_eq_some_iff.mp hy
  have hb2 : endBit (exposedEnd p u k' (portLen p (portOf p v k) - 1 - i0)) =
      endBit (exposedEnd p u k' (portLen p (portOf p v k) - 1 - i)) := by
    have hj0 : portLen p (portOf p v k) - 1 - i0 < portLen p (portOf p u k') := by omega
    have hj : portLen p (portOf p v k) - 1 - i < portLen p (portOf p u k') := by omega
    rcases le_total (endPos rail p (exposedEnd p u k' (portLen p (portOf p v k) - 1 - i0)))
      (endPos rail p (exposedEnd p u k' (portLen p (portOf p v k) - 1 - i))) with hab | hab
    · exact endBit_eq_of_noBound hF hRl hpr (Or.inr rfl) hu hk' hj0 hj hab fun z hz ⟨c1, c2⟩ =>
        (hbd z hz).2 ⟨by split_ifs at hy0' hy' <;> omega, by split_ifs at hy0' hy' <;> omega⟩
    · exact (endBit_eq_of_noBound hF hRl hpr (Or.inr rfl) hu hk' hj hj0 hab fun z hz ⟨c1, c2⟩ =>
        (hbd z hz).2 ⟨by split_ifs at hy0' hy' <;> omega, by split_ifs at hy0' hy' <;> omega⟩).symm
  rw [hb1, hb2]

end State

end CutGraph

end SymPlGH.Record.Direct
