module

public import SymPlGH.Even.Direct.Cut.CutCoords
public import SymPlGH.Even.Direct.Cut.CutGraphPartners
public import SymPlGH.Algorithm.Bands.RunPairs
public import SymPlGH.Even.Direct.EndPieces

/-!
# The coordinates of the exposed ends of a port as runs

See Lemma 14.34. Each list exposed by a subrecipe consists of intervals of leaf lists, and two lists are
paired by scanning their lengths and splitting at the smaller remaining length. With the ports off the rails
(`PortsOff`), the coordinates of the exposed ends of a port are a list of runs (`portRuns`, `runsList_portRuns`): one
run at a coupon node, the runs of the target ends of the owner recipe (`Expr.tgtRuns`) between the offset of the port
and its end at an owner, placed at the block of the vertex. Runs are moved (`shiftRun`) and read backwards (`revRuns`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Algorithm.Bands

/-! ## Moved and reversed runs -/

/-- A run moved by `off`. -/
def shiftRun (off : ℕ) (r : Run) : Run := (r.1 + off, r.2.1, r.2.2)

/-- A run read backwards. -/
def flipRun (r : Run) : Run := (r.1, r.2.1, !r.2.2)

/-- **Runs read backwards**: the runs in the reverse order, each read backwards. -/
def revRuns (rs : List Run) : List Run := (rs.map flipRun).reverse

/-- The runs of `l` coordinates after the first `s`. -/
def sliceRuns (s l : ℕ) (rs : List Run) : List Run := takeRuns l (dropRuns s rs)

/-- The run list of a list headed by a run starts with the positions of that run. -/
alias runsList_cons' := SymPlGH.Algorithm.Bands.runsList_cons

/-- Shifting a run shifts its positions. -/
theorem runAt_shift (off : ℕ) (a : Run) {k : ℕ} (hk : k < a.2.1) : runAt (shiftRun off a) k = runAt a k + off := by
  obtain ⟨s, n, b⟩ := a
  simp only at hk
  cases b <;> simp only [shiftRun, runAt, Bool.false_eq_true, ↓reduceIte] <;> omega

/-- Shifting all runs shifts the run list. -/
theorem runsList_shift (off : ℕ) : ∀ rs : List Run, runsList (rs.map (shiftRun off)) = (runsList rs).map (· + off)
  | [] => rfl
  | a :: rs => by
      rw [List.map_cons, runsList_cons', runsList_cons', runsList_shift off rs, List.map_append, List.map_map]
      congr 1
      exact List.map_congr_left fun k hk => runAt_shift off a (List.mem_range.mp hk)

/-- Flipping a run reverses its positions. -/
theorem runAt_flip (a : Run) {k : ℕ} (hk : k < a.2.1) : runAt (flipRun a) k = runAt a (a.2.1 - 1 - k) := by
  obtain ⟨s, n, b⟩ := a
  simp only at hk
  cases b <;> simp only [flipRun, runAt, Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true] <;> omega

/-- The positions of a flipped run are the reversed positions. -/
theorem runsList_flip (a : Run) :
    (List.range a.2.1).map (runAt (flipRun a)) = ((List.range a.2.1).map (runAt a)).reverse := by
  refine List.ext_getElem (by simp) fun k h1 h2 => ?_
  simp only [List.length_map, List.length_range] at h1
  rw [List.getElem_map, List.getElem_range, List.getElem_reverse, List.getElem_map, List.getElem_range,
    runAt_flip a h1]
  simp only [List.length_map, List.length_range]

/-- The run list of reversed runs is the reversed run list. -/
theorem runsList_revRuns : ∀ rs : List Run, runsList (revRuns rs) = (runsList rs).reverse
  | [] => rfl
  | a :: rs => by
      unfold revRuns
      rw [List.map_cons, List.reverse_cons, runsList, List.flatMap_append, ← runsList, ← revRuns, runsList_revRuns rs,
        runsList_cons', List.reverse_append, List.flatMap_singleton]
      simp only [flipRun]
      rw [show runAt (a.1, a.2.1, !a.2.2) = runAt (flipRun a) from rfl, runsList_flip]

/-- The run list of a slice of runs is the slice of the run list. -/
theorem runsList_sliceRuns (s l : ℕ) (rs : List Run) : runsList (sliceRuns s l rs) = ((runsList rs).drop s).take l := by
  rw [sliceRuns, runsList_takeRuns, runsList_dropRuns]

end SymPlGH.Algorithm.Bands

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Algorithm.Bands

namespace CutGraph

variable (rail : Letter → Bool) (p : MacroState) {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ}

/-- **The ports are off the rails**: every port position of every vertex has a letter off the rails. -/
def PortsOff : Prop :=
  ∀ v < p.1.2.2.length, ∀ k < (vertexAt p v).2.length, ∀ i < portLen p (portOf p v k),
    rail (portLetter p (portOf p v k) i) = false

/-- **The coordinates of the exposed ends of a port as runs**: one run at a coupon node, the runs of the target ends of
the owner recipe at the positions of the port at an owner, placed at the block of the vertex. -/
def portRuns (v k : ℕ) : List Run :=
  match (vertexAt p v).1 with
  | .inl _ => [(vertexOff rail p v + portOffset p v k, portLen p (portOf p v k), false)]
  | .inr r => (sliceRuns (portOffset p v k) (portLen p (portOf p v k)) (Expr.tgtRuns p.1.1 rail r r)).map
      (shiftRun (vertexOff rail p v))

variable {rail p}

/-- Taking `k` entries is reading the first `k` entries with default. -/
theorem take_eq_map_range {α : Type} (l : List α) (d : α) {k : ℕ} (hk : k ≤ l.length) :
    l.take k = (List.range k).map fun i => l.getD i d := by
  refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
  simp only [List.length_take] at h1
  rw [List.getElem_take, List.getElem_map, List.getElem_range, List.getD_eq_getElem]

/-- The port offset of `k` is the sum of the lengths of the first `k` ports. -/
theorem portOffset_eq_range {v k : ℕ} (hk : k ≤ (vertexAt p v).2.length) :
    portOffset p v k = ((List.range k).map fun k' => portLen p (portOf p v k')).sum := by
  unfold portOffset
  rw [take_eq_map_range _ (0, false) hk, List.map_map]
  rfl

/-- When all ports are off the rails, the off-rail offsets of a port are all its offsets. -/
theorem portOff_eq_range (hpr : PortsOff rail p) {v k : ℕ} (hv : v < p.1.2.2.length)
    (hk : k < (vertexAt p v).2.length) :
    portOff rail p (portOf p v k) = List.range (portLen p (portOf p v k)) := by
  unfold portOff
  refine List.filter_eq_self.mpr fun i hi => ?_
  rw [hpr v hv k hk i (List.mem_range.mp hi)]
  rfl

/-- When all ports are off the rails, the port coordinate is the port offset plus the index. -/
theorem portCoord_eq (hpr : PortsOff rail p) {v k i : ℕ} (hv : v < p.1.2.2.length) (hk : k < (vertexAt p v).2.length)
    (hi : i < portLen p (portOf p v k)) : portCoord rail p v k i = portOffset p v k + i := by
  have hidx : (List.range (portLen p (portOf p v k))).idxOf i = i := by
    have h := List.nodup_range.idxOf_getElem i (by simpa using hi)
    simpa only [List.getElem_range] using h
  unfold portCoord
  rw [portOffset_eq_range hk.le, portOff_eq_range hpr hv hk, hidx]
  congr 1
  refine congrArg List.sum (List.map_congr_left fun k' hk' => ?_)
  rw [portOff_eq_range hpr hv (Nat.lt_trans (List.mem_range.mp hk') hk), List.length_range]

/-- With the ports off the rails, every target end of an owner is off the rails. -/
theorem tgtEnds_offRail (hF : PortFacts listOne tsrc p) (hRl : RailFacts listOne tsrc rail p) (hpr : PortsOff rail p)
    {v : ℕ} (hv : v < p.1.2.2.length) {r : SymPlGH.Record.Direct.Expr} (hr : (vertexAt p v).1 = .inr r) :
    ∀ e ∈ Expr.tgtEnds p.1.1 r, rail (Expr.letterOf p.1.1 e.1) = false := by
  intro e he
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
  have hlen := hF.tgt _ (vertexAt_mem p hv) r hr
  have hsum : ((vertexAt p v).2.map (portLen p)).sum =
      ((List.range (vertexAt p v).2.length).map fun k' => portLen p (portOf p v k')).sum := by
    rw [← portOffset_eq_range le_rfl]
    unfold portOffset
    rw [List.take_length]
  obtain ⟨k, hk, h1, h2⟩ := exists_block (fun k' => portLen p (portOf p v k')) (vertexAt p v).2.length j
    (by rw [← hsum, ← hlen]; exact hj)
  rw [← portOffset_eq_range hk.le] at h1 h2
  have hidx : j = portOffset p v k + (j - portOffset p v k) := by omega
  have hrl := hRl.tgt v hv r hr k hk (j - portOffset p v k) (by omega) (by rw [← hidx]; exact hj)
  simp only [← hidx] at hrl
  rw [hrl]
  exact hpr v hv k hk _ (by omega)

/-- **The coordinates of the exposed ends of a port are its runs.** -/
theorem runsList_portRuns (hF : PortFacts listOne tsrc p) (hRl : RailFacts listOne tsrc rail p) (hpr : PortsOff rail p)
    {v k : ℕ} (hv : v < p.1.2.2.length) (hk : k < (vertexAt p v).2.length) :
    runsList (portRuns rail p v k) =
      (List.range (portLen p (portOf p v k))).map fun i => endPos rail p (exposedEnd p v k i) := by
  unfold portRuns
  cases hvt : (vertexAt p v).1 with
  | inl c =>
      simp only [runsList, List.flatMap_singleton]
      refine List.map_congr_left fun i hi => ?_
      rw [exposedEnd_inl hvt, endPos_term, portCoord_eq hpr hv hk (List.mem_range.mp hi)]
      simp only [runAt, Bool.false_eq_true, ↓reduceIte]
      omega
  | inr r =>
      rw [runsList_shift, runsList_sliceRuns, ← Expr.tgtRuns_spec r (fun w hw => hw),
        List.filter_eq_self.mpr (fun e he => by rw [tgtEnds_offRail hF hRl hpr hv hvt e he]; rfl)]
      have hlen := hF.tgt _ (vertexAt_mem p hv) r hvt
      have hle : portOffset p v k + portLen p (portOf p v k) ≤ (Expr.tgtEnds p.1.1 r).length := by
        rw [hlen, ← portOffset_succ p hk]
        exact portOffset_le_sum p v (k + 1)
      have hl2 : (List.map (· + vertexOff rail p v) ((((Expr.tgtEnds p.1.1 r).map (Expr.endCoord p.1.1 rail r)).drop
          (portOffset p v k)).take (portLen p (portOf p v k)))).length =
          ((List.range (portLen p (portOf p v k))).map fun i => endPos rail p (exposedEnd p v k i)).length := by
        simp only [List.length_map, List.length_take, List.length_drop, List.length_range]
        omega
      refine List.ext_getElem hl2 fun i h1 h2 => ?_
      simp only [List.length_map, List.length_range] at h2
      obtain ⟨hlt, he⟩ := exposedEnd_owner hF hv hvt hk h2
      have hx : (Expr.tgtEnds p.1.1 r)[portOffset p v k + i].1.1 ∈ r.addresses :=
        Expr.addr_of_mem_positions p.1.1 (Expr.mem_positions_of_tgtEnds p.1.1 (List.getElem_mem hlt))
      rw [List.getElem_map, List.getElem_map, List.getElem_range, he,
        endPos_own (ownerOf_vertex hF.addrs hv hvt hx), List.getElem_take, List.getElem_drop, List.getElem_map]
      simp only [Prod.mk.eta]
      omega

end CutGraph

end SymPlGH.Record.Direct
