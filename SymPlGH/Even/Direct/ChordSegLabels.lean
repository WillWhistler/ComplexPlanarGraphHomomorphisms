module

public import SymPlGH.Even.Direct.LabelCarrySteps
public import SymPlGH.Even.Direct.MergeRegionLabels
public import SymPlGH.Even.Direct.ChordJunctionOwnerLabels
public import SymPlGH.Even.Direct.White.WhiteBigonChordFlags
public import SymPlGH.Even.Direct.StepOwners
public import SymPlGH.Even.Direct.UnglueLabels

/-!
# The label invariants through the writer of a white bigon read as one chord

Theorem 14.10 and Lemmas 14.23 and 14.34.
The writer of the chord (`ReplayTable.tag3WriteChordSeg`) replaces the old region of the chord and the corners of the
rest of the segment by the unfolded new region, with the continuations of the outer ribbon `e₃` of the deleted `Q`
stem onto every new `Y` ribbon. On a state with the hypotheses of the writer (`ReplayTable.ChordSegHyps`) it is a step
in region form (`ReplayTable.ChordSegHyps.regionStep`) that carries the label invariants of a state
(`ReplayTable.ChordSegHyps.routeStep`). The renamed interior joins and starts what it joined and started, with the
letters of `e₁` in place of those of `u`, which the strip of the deleted `P` joined. The strip of the deleted `Q`
joined `w` to `e₃`; the strips and grouping junctions of the unfolded segment join them (`unfoldNodes_joins`), every
new `Y` ribbon replaying the labelled word of `e₃`. The unfolded segment starts no strand at an old letter
(`unfoldNodes_starts`); its strips carry equal replays, and its junctions are typed by their labels
(`unfoldJunctions_ownerLabels`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- The renaming of the interior of the chord: `u` goes to `e₁`. -/
def chordInteriorRename (n : ChordNames) : ℕ → ℕ := fun e => if e = n.u then n.e₁ else e

/-- The outputs of continuations are their targets. -/
theorem outNames_contEvents (src n : ℕ) : ∀ outs : List ℕ, outNames (contEvents src n outs) = outs
  | [] => rfl
  | w :: outs => by
      have ih := outNames_contEvents src n outs
      simp only [outNames, contEvents, List.map_cons, List.flatMap_cons] at ih ⊢
      rw [ih]
      simp [WiringEvent.outputs, WiringEvent.inputCount, WiringEvent.continuation, WiringEvent.join]

/-- A corner of a segment reads the leg of its term, the host ribbon before it and writes its own. -/
theorem mem_segCorners (L : PhysicalLabels) : ∀ (start : ℕ) (ts : List SegTerm), ∀ v ∈ segCorners L start ts,
    ∃ t ∈ ts, ∃ st, v = cornerNode (L.corner t.shore) t.r st t.out ∧ (st = start ∨ st ∈ ts.map SegTerm.out)
  | _, [], _, hv => absurd hv List.not_mem_nil
  | start, t :: ts, v, hv => by
      rcases List.mem_cons.mp hv with rfl | hv
      · exact ⟨t, List.mem_cons_self, start, rfl, Or.inl rfl⟩
      · obtain ⟨t', ht', st, rfl, hst⟩ := mem_segCorners L t.out ts v hv
        refine ⟨t', List.mem_cons_of_mem _ ht', st, rfl, ?_⟩
        rcases hst with rfl | hst
        · exact Or.inr (by simp)
        · exact Or.inr (List.mem_cons_of_mem _ hst)

/-- The strips of an unfolded segment: each term has one, reading some `Y` ribbon and writing its outer one. -/
theorem strip_mem_unfoldNodes {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (e₀ aW : ℕ) :
    ∀ (h yIn b yOut : ℕ) (ts : List SegTerm), ∀ t ∈ ts,
      ∃ y', stripNode (T.strip t.shore) t.r y' t.yo t.ℓ ∈ T.unfoldNodes e₀ aW h yIn b yOut ts
  | _, _, _, _, [], _, ht => absurd ht List.not_mem_nil
  | h, yIn, b, yOut, [t], t', ht => by
      rw [List.mem_singleton.mp ht]
      exact ⟨yIn, by simp [ReplayTable.unfoldNodes]⟩
  | h, yIn, b, yOut, t :: t' :: ts, t'', ht => by
      rcases List.mem_cons.mp ht with rfl | ht
      · exact ⟨yIn, by simp [ReplayTable.unfoldNodes]⟩
      · obtain ⟨y', hy'⟩ := strip_mem_unfoldNodes T e₀ aW t.x t.y b yOut (t' :: ts) t'' ht
        exact ⟨y', by simp only [ReplayTable.unfoldNodes]; exact List.mem_append_right _ hy'⟩

/-- The first corner of an unfolded segment reads the host ribbon the segment starts at. -/
theorem start_mem_unfoldNodes {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (e₀ aW h yIn b yOut : ℕ) :
    ∀ ts : List SegTerm, ts ≠ [] → ∃ v ∈ T.unfoldNodes e₀ aW h yIn b yOut ts, (h, false) ∈ v.2
  | [], ne => absurd rfl ne
  | [t], _ => ⟨cornerNode (T.L.corner t.shore) t.ℓ h b, by simp [ReplayTable.unfoldNodes], by simp [cornerNode]⟩
  | t :: t' :: ts, _ => ⟨cornerNode (T.L.corner t.shore) t.ℓ h t.x, by simp [ReplayTable.unfoldNodes],
      by simp [cornerNode]⟩

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The hypotheses of the writer of the chord on a state** (Section 14): those of `tag3WriteChordSeg_value`
on the drawing of the state, the addresses of the empty word and of the word `W` in its program, the legs of the
segment ribbons of the drawing, the ends of the old ribbons with both flags, the interior reading `u` unflagged and made
of owners and old coupons, and the legs of the two COPY nodes carrying no old letter. -/
structure ChordSegHyps (p : MacroState) (legsX legsY IO : List ℕ) (Oold : List MacroVertex) (n : ChordNames)
    (U W : Word) (e₀ aW : ℕ) (t₁ : SegTerm) (rest : List SegTerm) : Prop where
  wf : p.1.WellFormed
  empty : p.1.1.word e₀ = []
  hW : p.1.1.word aW = W
  he₀ : e₀ < p.1.1.length
  haW : aW < p.1.1.length
  r₁ : t₁.r = n.lx₂
  o₁ : t₁.out = n.d
  last : segFinish n.a' (t₁ :: rest) = n.c
  sub : (segCorners T.L n.d rest ++ T.chordOld legsX legsY Oold n).Subperm p.1.2.2
  Oports : (portList Oold).Perm (IO ++ (IO ++ [n.u,n.w]))
  freshSeg : ∀ t ∈ t₁ :: rest, t.ℓ ∉ p.1.ribbonNames ∧ t.x ∉ p.1.ribbonNames ∧ t.yo ∉ p.1.ribbonNames ∧
    t.y ∉ p.1.ribbonNames
  ndX : legsX.Nodup
  rxX : n.rx ∈ legsX
  ndY : legsY.Nodup
  ryY : n.ry ∈ legsY
  segNd : (n.c' :: n.e₃ :: n.a :: n.w :: n.a' :: (t₁ :: rest).flatMap SegTerm.names).Nodup
  rAddr : ∀ t ∈ t₁ :: rest, t.r ∈ p.1.ribbonNames
  wu : macroWord p.1 n.u = U
  we₁ : macroWord p.1 n.e₁ = U
  ww : macroWord p.1 n.w = W
  we₃ : macroWord p.1 n.e₃ = W
  oldU : ∀ a ∈ U, a.1 ∈ T.oldLetters
  oldW : ∀ a ∈ W, a.1 ∈ T.oldLetters
  uFlag : (n.u,false) ∈ Oold.flatMap Prod.snd
  kindsO : ∀ v ∈ Oold, (∃ recipe, v.1 = .inr recipe) ∨ ∃ l ∈ T.oldLabels, v.1 = .inl l
  ysNd : (segYs (t₁ :: rest)).Nodup
  wts : ∀ t ∈ t₁ :: rest, macroWord p.1 t.r = [(T.L.strand t.shore,false)] ∧
    macroWord p.1 t.out = [(T.L.host,false)]
  lyY : n.ly₁ ∈ legsY
  wa : macroWord p.1 n.a = [(T.L.host,false)]
  wb : macroWord p.1 n.b = [(T.L.host,false)]
  physX : ∀ l ∈ legsX, ∀ a ∈ macroWord p.1 l, a.1 ∉ T.oldLetters
  physY : ∀ l ∈ legsY, ∀ a ∈ macroWord p.1 l, a.1 ∉ T.oldLetters
  opp : OldOpposite T.oldLetters p.1
  oldO : ∀ v ∈ Oold, ∀ q ∈ v.2, ∀ a ∈ macroWord p.1 q.1, a.1 ∈ T.oldLetters

variable {T}

section Seg

variable {p : MacroState} {legsX legsY IO : List ℕ} {Oold : List MacroVertex} {n : ChordNames} {U W : Word}
  {e₀ aW : ℕ} {t₁ : SegTerm} {rest : List SegTerm}

/-- The names of the writer: the summed ribbons distinct and apart from the boundary, the new ribbons distinct. -/
theorem ChordSegHyps.names (H : T.ChordSegHyps p legsX legsY IO Oold n U W e₀ aW t₁ rest) :
    ((t₁ :: rest).map SegTerm.out ++ n.oldInner IO).Nodup ∧
      (∀ e ∈ (t₁ :: rest).map SegTerm.out ++ n.oldInner IO, e ∉ chordSegBoundary n legsX legsY rest) ∧
      (∀ e ∈ (t₁ :: rest).map SegTerm.out ++ n.oldInner IO, e ∈ p.1.ribbonNames) ∧
      (∀ e ∈ chordSegBoundary n legsX legsY rest, e ∈ p.1.ribbonNames) ∧
      (chordUnfoldedInner n IO (t₁ :: rest)).Nodup ∧
      (∀ e ∈ chordUnfoldedInner n IO (t₁ :: rest), e ∈ p.1.ribbonNames →
        e ∈ (t₁ :: rest).map SegTerm.out ++ n.oldInner IO) ∧
      (∀ e ∈ chordUnfoldedInner n IO (t₁ :: rest), e ∉ chordSegBoundary n legsX legsY rest) ∧
      n.u ∉ IO ∧ n.u ≠ n.w :=
  T.tag3WriteChordSeg_names p.1 H.wf legsX legsY IO Oold n t₁ rest H.o₁ H.last H.sub H.Oports H.freshSeg H.rxX
    H.ryY H.segNd

/-- The ribbons summed by the writer each have both ends in the old region. -/
theorem ChordSegHyps.count_two (H : T.ChordSegHyps p legsX legsY IO Oold n U W e₀ aW t₁ rest) {e : ℕ}
    (he : e ∈ (t₁ :: rest).map SegTerm.out ++ n.oldInner IO) :
    (portList (segCorners T.L n.d rest ++ T.chordOld legsX legsY Oold n)).count e = 2 := by
  obtain ⟨ndI, IBd, -⟩ := H.names
  have PO := T.chordSeg_portsOld n legsX legsY IO Oold t₁ rest H.o₁ H.last H.rxX H.ryY H.Oports
  rw [PO.count_eq]
  generalize (t₁ :: rest).map SegTerm.out ++ n.oldInner IO = I at ndI IBd he ⊢
  rw [List.count_append, List.count_append, List.count_eq_one_of_mem ndI he,
    List.count_eq_zero_of_not_mem (IBd e he)]

/-- The new `Y` ribbons are new ribbons of the writer. -/
theorem segYs_mem_inner (m : Macro) (aW' : ℕ) (n : ChordNames) (IO : List ℕ) (ts : List SegTerm) :
    ∀ y ∈ segYs ts, y ∈ chordUnfoldedInner n IO ts := by
  intro y hy
  have hf : ∀ a, (y, a) ∈ unfoldFresh m aW' (ts.map SegTerm.xOut) → y ∈ chordUnfoldedInner n IO ts := fun a ha => by
    rw [chordUnfoldedInner, ← unfoldFresh_fst m aW']
    exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_map_of_mem (f := Prod.fst) ha))
  rcases List.mem_append.mp hy with hy | hy
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hy
    exact hf aW' (mem_unfoldFresh_ℓyo m aW' (ts.map SegTerm.xOut) t.xOut (List.mem_map_of_mem ht)).2
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hy
    have ht' : t.xOut ∈ (ts.map SegTerm.xOut).dropLast := by
      rw [← List.map_dropLast]
      exact List.mem_map_of_mem ht
    exact hf aW' (mem_unfoldFresh_xy m aW' (ts.map SegTerm.xOut) t.xOut ht').2

/-- The names of a segment include its `Y` ribbons. -/
theorem segYs_names {ts : List SegTerm} {y : ℕ} (hy : y ∈ segYs ts) :
    ∃ t ∈ ts, y = t.yo ∨ y = t.y := by
  rcases List.mem_append.mp hy with hy | hy
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hy
    exact ⟨t, ht, Or.inl rfl⟩
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hy
    exact ⟨t, List.dropLast_subset _ ht, Or.inr rfl⟩

/-- **The writer of the chord is a step in region form** (Section 14) on a state with its hypotheses: the old
region replaced by the unfolded new one, the summed ribbons removed, `w`, the interior and `c` entering again at their
addresses and the new ribbons of the segment fresh, with the continuations of `e₃` onto the new `Y` ribbons. -/
theorem ChordSegHyps.regionStep (H : T.ChordSegHyps p legsX legsY IO Oold n U W e₀ aW t₁ rest)
    (rec : WiringWellFormed (p.wiring ++ contEvents n.e₃ W.length (segYs (t₁ :: rest)))) :
    RegionStep p (p.afterMove (T.tag3WriteChordSeg legsX legsY IO Oold n e₀ aW t₁ rest p.1)
        (contEvents n.e₃ W.length (segYs (t₁ :: rest)))) (contEvents n.e₃ W.length (segYs (t₁ :: rest))) []
      (segCorners T.L n.d rest ++ T.chordOld legsX legsY Oold n)
      (T.chordUnfolded legsX legsY (chordInterior n Oold) n e₀ aW (t₁ :: rest))
      ((t₁ :: rest).map SegTerm.out ++ n.oldInner IO) (chordSegFresh p.1 n IO aW (t₁ :: rest)) := by
  obtain ⟨ndI, IBd, inI, bdName, ndN, newOut, FBd, uIO, uw⟩ := H.names
  set I := (t₁ :: rest).map SegTerm.out ++ n.oldInner IO with hI
  set Y := segYs (t₁ :: rest) with hY
  have colI : ∀ e ∈ [n.w, n.lx₁, n.ly₂, n.u, n.rx, n.ry, n.h₁, n.h₂], e ∈ I := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [hI, ChordNames.oldInner, ChordNames.colourSums]
  have ioI : ∀ e ∈ IO, e ∈ I := fun e he => by simp [hI, ChordNames.oldInner, he]
  have outI : ∀ t ∈ t₁ :: rest, t.out ∈ I := fun t ht => List.mem_append_left _ (List.mem_map_of_mem ht)
  have cI : n.c ∈ I := by
    rw [← H.last]
    exact List.mem_append_left _ (segFinish_mem _ _ (List.cons_ne_nil _ _))
  have dI : n.d ∈ I := by rw [← H.o₁]; exact outI t₁ List.mem_cons_self
  have YNew : ∀ y ∈ Y, y ∉ p.1.ribbonNames := fun y hy => by
    obtain ⟨t, ht, rfl | rfl⟩ := segYs_names hy
    · exact (H.freshSeg t ht).2.2.1
    · exact (H.freshSeg t ht).2.2.2
  have e₃In : n.e₃ ∈ p.1.ribbonNames := bdName _ (by simp [chordSegBoundary])
  have e₃Y : n.e₃ ∉ Y := fun h => YNew _ h e₃In
  -- the outputs of the continuations are the new `Y` ribbons
  have outY : ∀ ev ∈ contEvents n.e₃ W.length Y, ∀ iv ∈ ev.outputs, iv.1 ∈ Y := fun ev hev iv hiv => by
    have h₁ : iv.1 ∈ outNames (contEvents n.e₃ W.length Y) := mem_outNames.mpr ⟨ev, hev, iv, hiv, rfl⟩
    rwa [outNames_contEvents] at h₁
  -- the members of the new region
  have unfR' : ∀ v ∈ T.unfoldNodes e₀ aW n.a n.w n.c n.e₃ ((t₁ :: rest).map SegTerm.xOut),
      v ∈ T.chordUnfolded legsX legsY (chordInterior n Oold) n e₀ aW (t₁ :: rest) := fun v hv => by
    simp only [chordUnfolded, List.mem_append, List.mem_cons]
    exact Or.inr (Or.inr hv)
  have intR' : ∀ v ∈ chordInterior n Oold,
      v ∈ T.chordUnfolded legsX legsY (chordInterior n Oold) n e₀ aW (t₁ :: rest) := fun v hv => by
    simp only [chordUnfolded, List.mem_append, List.mem_cons]
    exact Or.inl (Or.inr hv)
  have ne' : (t₁ :: rest).map SegTerm.xOut ≠ [] := by simp
  obtain ⟨-, e₃F, -⟩ := unfoldNodes_flags T e₀ aW n.a n.w n.c n.e₃ _ ne'
  refine
    { drawing := by rw [Macro.extendWords_nil]; rfl
      strands := rfl
      wiring := rfl
      record := rec
      once := writesOnce_of_outNames (by rw [outNames_contEvents]; exact H.ysNd)
      wf := H.wf
      wf' := T.tag3WriteChordSeg_wellFormed p.1 H.wf legsX legsY IO Oold n e₀ aW H.he₀ H.haW t₁ rest H.r₁ H.o₁
        H.last H.sub H.Oports H.freshSeg H.rxX H.ryY H.segNd H.rAddr
      nodes := fun v hv => H.sub.subset hv
      outside := fun v hvs hvR q hq hqI => ?_
      outputs := fun ev hev iv hiv _ => by
        rw [chordSegFresh_fst]
        exact segYs_mem_inner p.1 aW n IO _ _ (outY ev hev iv hiv)
      inputs := fun ev hev iv hiv => by
        simp only [contEvents, List.mem_map] at hev
        obtain ⟨y, -, rfl⟩ := hev
        simp only [WiringEvent.inputs, WiringEvent.inputCount, WiringEvent.continuation, WiringEvent.join] at hiv
        simp at hiv
        rw [hiv]
        exact Or.inr (Or.inl ⟨stripNode (T.strip true) n.ly₂ n.w n.e₃ n.ry, by simp [chordOld, chordFrame],
          (n.e₃, true), by simp [stripNode], rfl⟩)
      ports := fun v hv q hq hqI => ?_
      new := fun r hr => ?_ }
  · -- a node outside the region reads no summed ribbon
    have keep : v ∈ eraseAll p.1.2.2 (segCorners T.L n.d rest ++ T.chordOld legsX legsY Oold n) :=
      mem_eraseAll_of_subperm p.1.2.2 _ v (List.cons_subperm_of_not_mem_of_mem hvR hvs H.sub)
    exact eraseAll_away p.1 H.wf _ H.sub q.1 (H.count_two hqI) v keep (List.mem_map_of_mem hq)
  · -- a port of the old region on a kept ribbon is a port of the new region
    rcases List.mem_append.mp hv with hv | hv
    · obtain ⟨t, ht, st, rfl, hst⟩ := mem_segCorners T.L n.d rest v hv
      simp only [cornerNode, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · obtain ⟨y', hy'⟩ := strip_mem_unfoldNodes T e₀ aW n.a n.w n.c n.e₃ _ t.xOut
          (List.mem_map_of_mem (List.mem_cons_of_mem _ ht))
        exact ⟨_, unfR' _ hy', by simp [stripNode, SegTerm.xOut]⟩
      · exfalso
        rcases hst with rfl | hst
        · exact hqI dI
        · obtain ⟨t', ht', e⟩ := List.mem_map.mp hst
          exact hqI (e ▸ outI t' (List.mem_cons_of_mem _ ht'))
      · exact absurd (outI t (List.mem_cons_of_mem _ ht)) hqI
    · simp only [chordOld, chordFrame, chordCorners, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false] at hv
      rcases hv with ((rfl | rfl | rfl | rfl) | hvO) | (rfl | rfl | rfl | rfl)
      · -- the COPY node at `x`
        simp only [copyNode, List.mem_map] at hq
        obtain ⟨l, hl, rfl⟩ := hq
        have ne : l ≠ n.rx := fun e => hqI (e ▸ colI n.rx (by simp))
        exact ⟨copyNode T.L (legsX.erase n.rx), by simp [chordUnfolded],
          by simp [copyNode, (List.mem_erase_of_ne ne).mpr hl]⟩
      · -- the COPY node at `y`
        simp only [copyNode, List.mem_map] at hq
        obtain ⟨l, hl, rfl⟩ := hq
        have ne : l ≠ n.ry := fun e => hqI (e ▸ colI n.ry (by simp))
        exact ⟨copyNode T.L (legsY.erase n.ry), by simp [chordUnfolded],
          by simp [copyNode, (List.mem_erase_of_ne ne).mpr hl]⟩
      · -- the strip of the deleted `P`: its `Y` ribbon `e₁` is read by the interior in place of `u`
        simp only [stripNode, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · exact absurd (colI n.rx (by simp)) hqI
        · obtain ⟨v₀, hv₀, hu₀⟩ := List.mem_flatMap.mp H.uFlag
          refine ⟨renameNode (chordInteriorRename n) v₀, intR' _ (List.mem_map_of_mem hv₀), ?_⟩
          exact List.mem_map.mpr ⟨(n.u, false), hu₀, by simp [chordInteriorRename]⟩
        · exact absurd (colI n.lx₁ (by simp)) hqI
        · exact absurd (colI n.u (by simp)) hqI
      · -- the strip of the deleted `Q`: its outer ribbon `e₃` is written by the last junction
        simp only [stripNode, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · exact absurd (colI n.ly₂ (by simp)) hqI
        · exact absurd (colI n.w (by simp)) hqI
        · exact absurd (colI n.ry (by simp)) hqI
        · obtain ⟨v', hv', hq'⟩ := List.mem_flatMap.mp e₃F
          exact ⟨v', unfR' _ hv', hq'⟩
      · -- the interior reads summed ribbons only
        exfalso
        have hp : q.1 ∈ portList Oold := List.mem_flatMap.mpr ⟨v, hvO, List.mem_map_of_mem hq⟩
        rcases List.mem_append.mp (H.Oports.subset hp) with h | h
        · exact hqI (ioI _ h)
        · rcases List.mem_append.mp h with h | h
          · exact hqI (ioI _ h)
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
            rcases h with h | h
            · exact hqI (h ▸ colI n.u (by simp))
            · exact hqI (h ▸ colI n.w (by simp))
      · -- the deleted `P`: the host ribbon `a` is read by the first new corner
        simp only [cornerNode, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · exact absurd (colI n.lx₁ (by simp)) hqI
        · obtain ⟨v', hv', hq'⟩ := start_mem_unfoldNodes T e₀ aW n.a n.w n.c n.e₃ _ ne'
          exact ⟨v', unfR' _ hv', hq'⟩
        · exact absurd (colI n.h₁ (by simp)) hqI
      · -- the surviving `Q`: read again with the host ribbon `c`
        simp only [cornerNode, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · exact ⟨cornerNode (T.L.corner true) n.ly₁ n.c n.b, by simp [chordUnfolded], by simp [cornerNode]⟩
        · exact absurd (colI n.h₁ (by simp)) hqI
        · exact ⟨cornerNode (T.L.corner true) n.ly₁ n.c n.b, by simp [chordUnfolded], by simp [cornerNode]⟩
      · -- the deleted `Q`
        simp only [cornerNode, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · exact absurd (colI n.ly₂ (by simp)) hqI
        · exact absurd cI hqI
        · exact absurd (colI n.h₂ (by simp)) hqI
      · -- the surviving `P`: its leg is read by the first new strip
        simp only [cornerNode, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · obtain ⟨y', hy'⟩ := strip_mem_unfoldNodes T e₀ aW n.a n.w n.c n.e₃ _ t₁.xOut
            (List.mem_map_of_mem List.mem_cons_self)
          refine ⟨_, unfR' _ hy', ?_⟩
          simp [stripNode, SegTerm.xOut, H.r₁]
        · exact absurd (colI n.h₂ (by simp)) hqI
        · exact absurd dI hqI
  · -- the fresh ribbons: new names, or summed ones entering again at their addresses that no event writes
    have notOut : ∀ e ∈ p.1.ribbonNames, ∀ ev ∈ contEvents n.e₃ W.length Y, ∀ iv ∈ ev.outputs, iv.1 ≠ e :=
      fun e he ev hev iv hiv h => YNew _ (outY ev hev iv hiv) (h ▸ he)
    simp only [chordSegFresh, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hr
    rcases hr with (rfl | ⟨e, he, rfl⟩) | rfl | hr
    · exact Or.inr ⟨rfl, notOut _ (inI _ (colI n.w (by simp)))⟩
    · exact Or.inr ⟨rfl, notOut _ (inI _ (ioI e he))⟩
    · exact Or.inr ⟨rfl, notOut _ (inI _ cI)⟩
    · obtain ⟨e, a⟩ := r
      rcases mem_unfoldFresh p.1 aW _ e a hr with ⟨t, ht, rfl, rfl⟩ | ⟨t, ht, rfl, rfl⟩ | ⟨⟨t, ht, he⟩, rfl⟩
      · obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
        exact Or.inl (H.freshSeg t' ht').1
      · obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
        exact Or.inr ⟨rfl, notOut _ (inI _ (outI t' ht'))⟩
      · obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
        rcases he with rfl | rfl
        · exact Or.inl (H.freshSeg t' ht').2.2.1
        · exact Or.inl (H.freshSeg t' ht').2.2.2

end Seg

section Joins

variable (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- A letter of a ribbon carrying a word of old letters is old. -/
theorem oldPlace_of_word {q : MacroState} {e : ℕ} {W : Word} (h : macroWord q.1 e = W)
    (oldW : ∀ a ∈ W, a.1 ∈ T.oldLetters) {k : ℕ} (hk : k < W.length) : OldPlace T q (e, k) :=
  ⟨W[k], by rw [h]; exact List.getElem?_eq_getElem hk, oldW _ (List.getElem_mem hk)⟩

/-- **The strips and junctions of an unfolded segment join the input wire, every `Y` ribbon and the
output** (Theorem 14.10 and Lemma 14.23) at every letter of the word `W` they carry: each strip
joins the ribbon it reads to its outer ribbon, and each
junction its outer ribbon to the ribbon it writes. -/
theorem unfoldNodes_joins (q : MacroState) (e₀ aW : ℕ) {W : Word} (hW : q.1.1.word aW = W)
    (oldW : ∀ a ∈ W, a.1 ∈ T.oldLetters) {R' : List MacroVertex} {k : ℕ} (hk : k < W.length) :
    ∀ (h yIn b yOut : ℕ) (ts : List SegTerm), ts ≠ [] →
      (∀ v ∈ T.unfoldNodes e₀ aW h yIn b yOut ts, v ∈ R') →
      macroWord q.1 yIn = W → macroWord q.1 yOut = W → (∀ t ∈ ts, macroWord q.1 t.yo = W) →
      (∀ t ∈ ts.dropLast, macroWord q.1 t.y = W) →
      Relation.EqvGen (fun a b => OldPlace T q a ∧ OldPlace T q b ∧ ∃ v ∈ R', PassesAt T listOne tsrc q v a b)
          (yIn, k) (yOut, k) ∧
        (∀ t ∈ ts, Relation.EqvGen (fun a b => OldPlace T q a ∧ OldPlace T q b ∧
          ∃ v ∈ R', PassesAt T listOne tsrc q v a b) (t.yo, k) (yOut, k)) ∧
        ∀ t ∈ ts.dropLast, Relation.EqvGen (fun a b => OldPlace T q a ∧ OldPlace T q b ∧
          ∃ v ∈ R', PassesAt T listOne tsrc q v a b) (t.y, k) (yOut, k)
  | _, _, _, _, [], ne, _, _, _, _, _ => absurd rfl ne
  | h, yIn, b, yOut, [t], _, inR, wIn, wOut, wyo, _ => by
      have wt := wyo t List.mem_cons_self
      have strip : Relation.EqvGen (fun a b => OldPlace T q a ∧ OldPlace T q b ∧
          ∃ v ∈ R', PassesAt T listOne tsrc q v a b) (yIn, k) (t.yo, k) :=
        Relation.EqvGen.rel _ _ ⟨oldPlace_of_word wIn oldW hk, oldPlace_of_word wt oldW hk,
          _, inR _ (by simp [ReplayTable.unfoldNodes]),
          passesAt_strip T listOne tsrc q t.shore t.r yIn t.yo t.ℓ (by rw [wIn]; exact hk)⟩
      have junc : Relation.EqvGen (fun a b => OldPlace T q a ∧ OldPlace T q b ∧
          ∃ v ∈ R', PassesAt T listOne tsrc q v a b) (t.yo, k) (yOut, k) :=
        Relation.EqvGen.rel _ _ ⟨oldPlace_of_word wt oldW hk, oldPlace_of_word wOut oldW hk,
          _, inR _ (by simp [ReplayTable.unfoldNodes]),
          passesAt_bundleOne T listOne tsrc q e₀ aW t.yo yOut (by rw [wt, hW]) (by rw [wOut, hW])
            (by rw [hW]; exact hk)⟩
      refine ⟨Relation.EqvGen.trans _ _ _ strip junc, fun t' ht' => ?_, fun t' ht' => absurd ht' (by simp)⟩
      rw [List.mem_singleton.mp ht']
      exact junc
  | h, yIn, b, yOut, t :: t' :: ts, _, inR, wIn, wOut, wyo, wy => by
      have wt := wyo t List.mem_cons_self
      have wty : macroWord q.1 t.y = W := wy t (by rw [List.dropLast_cons_cons]; exact List.mem_cons_self)
      have inR' : ∀ v ∈ T.unfoldNodes e₀ aW t.x t.y b yOut (t' :: ts), v ∈ R' := fun v hv =>
        inR v (by simp only [ReplayTable.unfoldNodes]; exact List.mem_append_right _ hv)
      obtain ⟨ih₁, ih₂, ih₃⟩ := unfoldNodes_joins q e₀ aW hW oldW hk t.x t.y b yOut (t' :: ts)
        (List.cons_ne_nil _ _) inR' wty wOut (fun u hu => wyo u (List.mem_cons_of_mem _ hu))
        (fun u hu => wy u (by rw [List.dropLast_cons_cons]; exact List.mem_cons_of_mem _ hu))
      have strip : Relation.EqvGen (fun a b => OldPlace T q a ∧ OldPlace T q b ∧
          ∃ v ∈ R', PassesAt T listOne tsrc q v a b) (yIn, k) (t.yo, k) :=
        Relation.EqvGen.rel _ _ ⟨oldPlace_of_word wIn oldW hk, oldPlace_of_word wt oldW hk,
          _, inR _ (by simp [ReplayTable.unfoldNodes]),
          passesAt_strip T listOne tsrc q t.shore t.r yIn t.yo t.ℓ (by rw [wIn]; exact hk)⟩
      have junc : Relation.EqvGen (fun a b => OldPlace T q a ∧ OldPlace T q b ∧
          ∃ v ∈ R', PassesAt T listOne tsrc q v a b) (t.yo, k) (t.y, k) :=
        Relation.EqvGen.rel _ _ ⟨oldPlace_of_word wt oldW hk, oldPlace_of_word wty oldW hk,
          _, inR _ (by simp [ReplayTable.unfoldNodes]),
          passesAt_bundleOne T listOne tsrc q e₀ aW t.yo t.y (by rw [wt, hW]) (by rw [wty, hW])
            (by rw [hW]; exact hk)⟩
      refine ⟨Relation.EqvGen.trans _ _ _ strip (Relation.EqvGen.trans _ _ _ junc ih₁), fun u hu => ?_,
        fun u hu => ?_⟩
      · rcases List.mem_cons.mp hu with rfl | hu
        · exact Relation.EqvGen.trans _ _ _ junc ih₁
        · exact ih₂ u hu
      · rw [List.dropLast_cons_cons] at hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact ih₁
        · exact ih₃ u hu

variable {p : MacroState} {legsX legsY IO : List ℕ} {Oold : List MacroVertex} {n : ChordNames} {U W : Word}
  {e₀ aW : ℕ} {t₁ : SegTerm} {rest : List SegTerm}

/-- **The words of the drawing written by the chord** (Theorem 14.10): `w` and the ribbons of the interior keep their
words, `e₁` and `e₃` are kept, and every new `Y` ribbon carries the word `W`; the inner ribbon `u` of the deleted `P`
stem is no ribbon of it. -/
theorem ChordSegHyps.words (H : T.ChordSegHyps p legsX legsY IO Oold n U W e₀ aW t₁ rest) :
    let m' := T.tag3WriteChordSeg legsX legsY IO Oold n e₀ aW t₁ rest p.1
    macroWord m' n.w = W ∧ (∀ e ∈ IO, macroWord m' e = macroWord p.1 e) ∧ macroWord m' n.e₁ = U ∧
      macroWord m' n.e₃ = W ∧ (∀ y ∈ segYs (t₁ :: rest), macroWord m' y = W) ∧ n.u ∉ m'.ribbonNames := by
  intro m'
  obtain ⟨ndI, IBd, inI, bdName, ndN, newOut, FBd, uIO, uw⟩ := H.names
  obtain ⟨ww', wIO', -, wseg, wseg'⟩ := T.macroWord_tag3WriteChordSeg_new p.1 H.wf legsX legsY IO Oold n e₀ aW t₁
    rest H.o₁ H.last H.sub H.Oports H.freshSeg H.rxX H.ryY H.segNd
  have e₁Bd : n.e₁ ∈ chordSegBoundary n legsX legsY rest := by simp [chordSegBoundary]
  have e₃Bd : n.e₃ ∈ chordSegBoundary n legsX legsY rest := by simp [chordSegBoundary]
  have kept : ∀ e ∈ chordSegBoundary n legsX legsY rest, macroWord m' e = macroWord p.1 e := fun e he =>
    T.macroWord_tag3WriteChordSeg_kept p.1 legsX legsY IO Oold n e₀ aW t₁ rest e (fun hI => IBd e hI he)
      (fun hN => FBd e hN he)
  refine ⟨ww'.trans H.ww, wIO', (kept _ e₁Bd).trans H.we₁, (kept _ e₃Bd).trans H.we₃, fun y hy => ?_, ?_⟩
  · rcases List.mem_append.mp hy with hy | hy
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hy
      exact (wseg t ht).2.trans H.hW
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hy
      exact (wseg' t ht).2.trans H.hW
  · -- `u` is summed and does not enter again
    have uI : n.u ∈ (t₁ :: rest).map SegTerm.out ++ n.oldInner IO := by
      simp [ChordNames.oldInner, ChordNames.colourSums]
    have uIn : n.u ∈ p.1.ribbonNames := inI _ uI
    intro hu
    have hu' := hu
    rw [show m'.ribbonNames = m'.2.1.map Prod.fst from rfl, T.ribbonNames_tag3WriteChordSeg] at hu'
    rcases List.mem_append.mp hu' with hu' | hu'
    · exact absurd uI (by simpa using (List.mem_filter.mp hu').2)
    · simp only [chordUnfoldedInner, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu'
      rcases hu' with (hu' | hu') | hu' | hu'
      · exact uw hu'
      · exact uIO hu'
      · -- `c` is a host ribbon of the segment, apart from the colours
        have cO : n.c ∈ (t₁ :: rest).map SegTerm.out := by
          rw [← H.last]; exact segFinish_mem _ _ (List.cons_ne_nil _ _)
        have uO : n.u ∈ n.oldInner IO := by simp [ChordNames.oldInner, ChordNames.colourSums]
        exact (List.nodup_append.mp ndI).2.2 _ (hu' ▸ cO) _ uO rfl
      · rcases unfoldInner_fields _ _ hu' with ⟨t, ht, e | e⟩ | ⟨t, ht, e | e⟩
        · obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
          exact (H.freshSeg t' ht').1 (e ▸ uIn)
        · obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
          exact (H.freshSeg t' ht').2.2.1 (e ▸ uIn)
        · rw [← List.map_dropLast] at ht
          obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
          have oO : t'.out ∈ (t₁ :: rest).map SegTerm.out := List.mem_map_of_mem (List.dropLast_subset _ ht')
          have uO : n.u ∈ n.oldInner IO := by simp [ChordNames.oldInner, ChordNames.colourSums]
          exact (List.nodup_append.mp ndI).2.2 _ oO _ uO e.symm
        · rw [← List.map_dropLast] at ht
          obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
          exact (H.freshSeg t' (List.dropLast_subset _ ht')).2.2.2 (e ▸ uIn)

/-- The outer and junction ribbons of the unfolded segment carry the word `W`. -/
theorem ChordSegHyps.words_x_out (H : T.ChordSegHyps p legsX legsY IO Oold n U W e₀ aW t₁ rest) :
    (∀ t ∈ (t₁ :: rest).map SegTerm.xOut,
      macroWord (T.tag3WriteChordSeg legsX legsY IO Oold n e₀ aW t₁ rest p.1) t.yo = W) ∧
    ∀ t ∈ ((t₁ :: rest).map SegTerm.xOut).dropLast,
      macroWord (T.tag3WriteChordSeg legsX legsY IO Oold n e₀ aW t₁ rest p.1) t.y = W := by
  obtain ⟨-, -, -, -, wY', -⟩ := H.words
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
    exact wY' t'.yo (List.mem_append_left _ (List.mem_map_of_mem (f := SegTerm.yo) ht'))
  · rw [← List.map_dropLast] at ht
    obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
    exact wY' t'.y (List.mem_append_right _ (List.mem_map_of_mem (f := SegTerm.y) ht'))

/-- **The unfolded new region joins what the old region joined** (Section 14): the interior, renamed,
joins the renamed letters; the strip of the deleted `P` joins `u` to `e₁`, which the renaming identifies; the strip
of the deleted `Q` joins `w` to `e₃`, which the strips and junctions of the unfolded segment join; and every letter of
a new `Y` ribbon comes from the letter of `e₃` at its place, joined to it through the segment. -/
theorem ChordSegHyps.localJoins (H : T.ChordSegHyps p legsX legsY IO Oold n U W e₀ aW t₁ rest) :
    LocalJoins T listOne tsrc p (p.afterMove (T.tag3WriteChordSeg legsX legsY IO Oold n e₀ aW t₁ rest p.1)
        (contEvents n.e₃ W.length (segYs (t₁ :: rest)))) (contEvents n.e₃ W.length (segYs (t₁ :: rest)))
      (segCorners T.L n.d rest ++ T.chordOld legsX legsY Oold n)
      (T.chordUnfolded legsX legsY (chordInterior n Oold) n e₀ aW (t₁ :: rest))
      (chordSegFresh p.1 n IO aW (t₁ :: rest)) := by
  set Y := segYs (t₁ :: rest) with hY
  set E := contEvents n.e₃ W.length Y with hE
  set m' := T.tag3WriteChordSeg legsX legsY IO Oold n e₀ aW t₁ rest p.1 with hm'
  set st' := p.afterMove m' E with hst'
  obtain ⟨ww', wIO', we₁', we₃', wY', uNot⟩ := H.words
  obtain ⟨wyo, wy⟩ := H.words_x_out
  obtain ⟨ndI, IBd, inI, bdName, ndN, newOut, FBd, uIO, uw⟩ := H.names
  have outsNd : (outNames E).Nodup := by rw [hE, outNames_contEvents]; exact H.ysNd
  have outY : ∀ ev ∈ E, ∀ iv ∈ ev.outputs, iv.1 ∈ Y := fun ev hev iv hiv => by
    have h₁ : iv.1 ∈ outNames E := mem_outNames.mpr ⟨ev, hev, iv, hiv, rfl⟩
    rwa [hE, outNames_contEvents] at h₁
  have YNew : ∀ y ∈ Y, y ∉ p.1.ribbonNames := fun y hy => by
    obtain ⟨t, ht, rfl | rfl⟩ := segYs_names hy
    · exact (H.freshSeg t ht).2.2.1
    · exact (H.freshSeg t ht).2.2.2
  have e₃In : n.e₃ ∈ p.1.ribbonNames := bdName _ (by simp [chordSegBoundary])
  have e₃Y : n.e₃ ∉ Y := fun h => YNew _ h e₃In
  have uI : n.u ∈ (t₁ :: rest).map SegTerm.out ++ n.oldInner IO := by
    simp [ChordNames.oldInner, ChordNames.colourSums]
  have e₃u : n.e₃ ≠ n.u := fun e => IBd _ uI (by rw [← e]; simp [chordSegBoundary])
  have e₁u : n.e₁ ≠ n.u := fun e => IBd _ uI (by rw [← e]; simp [chordSegBoundary])
  have repFix : ∀ x : ℕ × ℕ, x.1 ≠ n.u → renamePlace (chordInteriorRename n) x = x := fun x hx => by
    simp [renamePlace, chordInteriorRename, hx]
  have ne' : (t₁ :: rest).map SegTerm.xOut ≠ [] := by simp
  have unfR' : ∀ v ∈ T.unfoldNodes e₀ aW n.a n.w n.c n.e₃ ((t₁ :: rest).map SegTerm.xOut),
      v ∈ T.chordUnfolded legsX legsY (chordInterior n Oold) n e₀ aW (t₁ :: rest) := fun v hv => by
    simp only [chordUnfolded, List.mem_append, List.mem_cons]
    exact Or.inr (Or.inr hv)
  have intR' : ∀ v ∈ chordInterior n Oold,
      v ∈ T.chordUnfolded legsX legsY (chordInterior n Oold) n e₀ aW (t₁ :: rest) := fun v hv => by
    simp only [chordUnfolded, List.mem_append, List.mem_cons]
    exact Or.inl (Or.inr hv)
  have hW' : st'.1.1.word aW = W := H.hW
  have chain := fun k (hk : k < W.length) =>
    unfoldNodes_joins listOne tsrc st' e₀ aW hW' H.oldW hk n.a n.w n.c n.e₃ _ ne' unfR' ww' we₃' wyo wy
  -- the words of the ribbons of the interior after the renaming
  have hwO : ∀ v ∈ Oold, ∀ q ∈ v.2,
      macroWord st'.1 (chordInteriorRename n q.1) = macroWord p.1 q.1 := by
    intro v hv q hq
    have hp : q.1 ∈ portList Oold := List.mem_flatMap.mpr ⟨v, hv, List.mem_map_of_mem hq⟩
    rcases List.mem_append.mp (H.Oports.subset hp) with h | h
    · have hne : q.1 ≠ n.u := fun e => uIO (e ▸ h)
      simp only [chordInteriorRename, hne, ↓reduceIte]
      exact wIO' _ h
    · rcases List.mem_append.mp h with h | h
      · have hne : q.1 ≠ n.u := fun e => uIO (e ▸ h)
        simp only [chordInteriorRename, hne, ↓reduceIte]
        exact wIO' _ h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h
        · simp only [chordInteriorRename, h, ↓reduceIte]
          exact we₁'.trans H.wu.symm
        · have hne : n.w ≠ n.u := fun e => uw e.symm
          simp only [chordInteriorRename, h, hne, ↓reduceIte]
          exact ww'.trans H.ww.symm
  refine localJoins_of_rep T listOne tsrc (renamePlace (chordInteriorRename n)) (fun x hxR z hz => ?_)
    (fun a b oa ob hab => ?_)
  · obtain ⟨hxD, oX, -⟩ := hxR
    have hxR' : x.1 ∈ st'.1.ribbonNames := ribbon_of_mem_drawingPositions hxD
    have hxu : x.1 ≠ n.u := fun e => uNot (e ▸ hxR')
    by_cases hxY : x.1 ∈ Y
    · -- a letter of a new `Y` ribbon comes from the letter of `e₃` at its place
      have hlt : x.2 < W.length := by
        obtain ⟨a, ha, -⟩ := oX
        have := (List.getElem?_eq_some_iff.mp ha).1
        rwa [show macroWord st'.1 x.1 = W from wY' _ hxY] at this
      have z₀ : MoveOrigin E x (n.e₃, x.2) := Or.inr ⟨Relation.TransGen.single
        ⟨_, show _ ∈ contEvents n.e₃ W.length Y from List.mem_map.mpr ⟨x.1, hxY, rfl⟩,
          step_continuation.mpr ⟨x.2, hlt, rfl, rfl⟩⟩,
        fun ev hev iv hiv e => e₃Y ((show iv.1 = n.e₃ from e) ▸ outY ev hev iv hiv)⟩
      obtain rfl := moveOrigin_unique outsNd hz z₀
      rw [repFix _ e₃u]
      obtain ⟨-, c₂, c₃⟩ := chain x.2 hlt
      rcases List.mem_append.mp hxY with hyo | hyy
      · obtain ⟨t, ht, e⟩ := List.mem_map.mp hyo
        rw [show x = (t.xOut.yo, x.2) from Prod.ext e.symm rfl]
        exact c₂ t.xOut (List.mem_map_of_mem ht)
      · obtain ⟨t, ht, e⟩ := List.mem_map.mp hyy
        rw [show x = (t.xOut.y, x.2) from Prod.ext e.symm rfl]
        exact c₃ t.xOut (by rw [← List.map_dropLast]; exact List.mem_map_of_mem ht)
    · -- a letter no event writes is its own origin
      have notOut : ∀ ev ∈ E, ∀ iv ∈ ev.outputs, iv.1 ≠ x.1 := fun ev hev iv hiv e =>
        hxY (e ▸ outY ev hev iv hiv)
      obtain rfl := moveOrigin_unique outsNd hz (Or.inl ⟨notOut, rfl⟩)
      rw [repFix _ hxu]
      exact Relation.EqvGen.refl _
  · obtain ⟨v, hvR, hp⟩ := hab
    rcases List.mem_append.mp hvR with hv | hv
    · -- a corner of the segment joins no letters
      exfalso
      obtain ⟨t, -, st, rfl, -⟩ := mem_segCorners T.L n.d rest v hv
      exact not_passesAt_of_unflagged T listOne tsrc (l := T.L.corner t.shore) rfl (by simp [cornerNode]) a b hp
    · simp only [chordOld, chordFrame, chordCorners, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false] at hv
      rcases hv with ((rfl | rfl | rfl | rfl) | hvO) | (rfl | rfl | rfl | rfl)
      · exact absurd hp (not_passesAt_of_unflagged T listOne tsrc (l := T.L.copy) rfl (by simp [copyNode]) a b)
      · exact absurd hp (not_passesAt_of_unflagged T listOne tsrc (l := T.L.copy) rfl (by simp [copyNode]) a b)
      · -- the strip of the deleted `P` joins `e₁` to `u`, identified by the renaming
        rcases hp with ⟨recipe, hrec, -⟩ | ⟨yI, yO, k, hvk, rfl, rfl, -⟩
        · simp [stripNode] at hrec
        rcases hvk with ⟨s₁, lI, lO, hst⟩ | ⟨g', -, -, hg'⟩
        · simp only [stripNode, Prod.mk.injEq, List.cons.injEq, and_true] at hst
          obtain ⟨-, -, rfl, -, rfl⟩ := hst
          rw [repFix _ e₁u]
          simp only [renamePlace, chordInteriorRename, ↓reduceIte]
          exact Relation.EqvGen.refl _
        · simp [stripNode, hostPassNode] at hg'
      · -- the strip of the deleted `Q` joins `w` to `e₃`, as the unfolded segment does
        rcases hp with ⟨recipe, hrec, -⟩ | ⟨yI, yO, k, hvk, rfl, rfl, hk⟩
        · simp [stripNode] at hrec
        rcases hvk with ⟨s₁, lI, lO, hst⟩ | ⟨g', -, -, hg'⟩
        · simp only [stripNode, Prod.mk.injEq, List.cons.injEq, and_true] at hst
          obtain ⟨-, -, rfl, -, rfl⟩ := hst
          rw [repFix _ (fun e => uw e.symm), repFix _ e₃u]
          rw [H.ww] at hk
          exact (chain k hk).1
        · simp [stripNode, hostPassNode] at hg'
      · -- the interior, renamed, joins the renamed letters
        have hp' := passesAt_rename (T := T) (listOne := listOne) (tsrc := tsrc) (p := p) (p' := st')
          (chordInteriorRename n) (hwO v hvO) rfl hp
        obtain ⟨⟨qa, hqa, ea⟩, ⟨qb, hqb, eb⟩⟩ := passesAt_ports T listOne tsrc hp
        have oa' : OldPlace T st' (renamePlace (chordInteriorRename n) a) := by
          obtain ⟨c, hc, hold⟩ := oa
          refine ⟨c, ?_, hold⟩
          show (macroWord st'.1 (chordInteriorRename n a.1))[a.2]? = some c
          rw [← ea, hwO v hvO qa hqa, ea]
          exact hc
        have ob' : OldPlace T st' (renamePlace (chordInteriorRename n) b) := by
          obtain ⟨c, hc, hold⟩ := ob
          refine ⟨c, ?_, hold⟩
          show (macroWord st'.1 (chordInteriorRename n b.1))[b.2]? = some c
          rw [← eb, hwO v hvO qb hqb, eb]
          exact hc
        exact Relation.EqvGen.rel _ _ ⟨oa', ob', _, intR' _ (List.mem_map_of_mem hvO), hp'⟩
      all_goals exact absurd hp (not_passesAt_of_unflagged T listOne tsrc rfl (by simp [cornerNode]) a b)

/-- Two ports of one flag on ribbons replaying one labelled word carry the same labels. -/
theorem portLabels_of_replays {q q' : MacroState} {e e' : ℕ}
    (h : replayRecord (startsLabelled q'.strands) q'.wiring e' = replayRecord (startsLabelled q.strands) q.wiring e)
    (b : Bool) : portLabels q' (e', b) = portLabels q (e, b) := by
  unfold portLabels
  rw [h]

/-- **The replay after the writer of the chord** (Section 14): every new `Y` ribbon replays the labelled word of `e₃`,
every other name keeps its replay. -/
theorem ChordSegHyps.replay (H : T.ChordSegHyps p legsX legsY IO Oold n U W e₀ aW t₁ rest)
    (fY : ∀ y ∈ segYs (t₁ :: rest), replayRecord (startsLabelled p.strands) p.wiring y = [])
    (lenE₃ : (replayRecord (startsLabelled p.strands) p.wiring n.e₃).length = W.length) :
    (∀ y ∈ segYs (t₁ :: rest), replayRecord (startsLabelled (p.afterMove (T.tag3WriteChordSeg legsX legsY IO Oold n
        e₀ aW t₁ rest p.1) (contEvents n.e₃ W.length (segYs (t₁ :: rest)))).strands)
        (p.afterMove (T.tag3WriteChordSeg legsX legsY IO Oold n e₀ aW t₁ rest p.1)
          (contEvents n.e₃ W.length (segYs (t₁ :: rest)))).wiring y =
        replayRecord (startsLabelled p.strands) p.wiring n.e₃) ∧
      ∀ e, e ∉ segYs (t₁ :: rest) → replayRecord (startsLabelled (p.afterMove (T.tag3WriteChordSeg legsX legsY IO
        Oold n e₀ aW t₁ rest p.1) (contEvents n.e₃ W.length (segYs (t₁ :: rest)))).strands)
        (p.afterMove (T.tag3WriteChordSeg legsX legsY IO Oold n e₀ aW t₁ rest p.1)
          (contEvents n.e₃ W.length (segYs (t₁ :: rest)))).wiring e =
        replayRecord (startsLabelled p.strands) p.wiring e := by
  obtain ⟨-, -, -, bdName, -⟩ := H.names
  have YNew : ∀ y ∈ segYs (t₁ :: rest), y ∉ p.1.ribbonNames := fun y hy => by
    obtain ⟨t, ht, rfl | rfl⟩ := segYs_names hy
    · exact (H.freshSeg t ht).2.2.1
    · exact (H.freshSeg t ht).2.2.2
  have e₃Y : n.e₃ ∉ segYs (t₁ :: rest) := fun h => YNew _ h (bdName _ (by simp [chordSegBoundary]))
  obtain ⟨r₁, r₂⟩ := replay_contEvents n.e₃ W.length (segYs (t₁ :: rest))
    (replayRecord (startsLabelled p.strands) p.wiring) (le_of_eq lenE₃) e₃Y H.ysNd fY
  refine ⟨fun y hy => ?_, fun e he => ?_⟩
  · rw [MacroState.afterMove_strands, MacroState.wiring_afterMove, replayRecord_append]
    exact r₁ y hy
  · rw [MacroState.afterMove_strands, MacroState.wiring_afterMove, replayRecord_append]
    exact r₂ e he

/-- **The labelled old letters after the writer come from the drawing, with their labels** (Section 14): a letter of a
new `Y` ribbon from the letter of `e₃` at its place; the new legs carry no old letter. -/
theorem ChordSegHyps.origins (H : T.ChordSegHyps p legsX legsY IO Oold n U W e₀ aW t₁ rest)
    (rec : WiringWellFormed (p.wiring ++ contEvents n.e₃ W.length (segYs (t₁ :: rest))))
    (fY : ∀ y ∈ segYs (t₁ :: rest), replayRecord (startsLabelled p.strands) p.wiring y = [])
    (lenE₃ : (replayRecord (startsLabelled p.strands) p.wiring n.e₃).length = W.length) :
    OriginsInDrawing T p (p.afterMove (T.tag3WriteChordSeg legsX legsY IO Oold n e₀ aW t₁ rest p.1)
      (contEvents n.e₃ W.length (segYs (t₁ :: rest)))) (contEvents n.e₃ W.length (segYs (t₁ :: rest))) := by
  have h := H.regionStep rec
  set Y := segYs (t₁ :: rest) with hY
  set E := contEvents n.e₃ W.length Y with hE
  obtain ⟨-, -, -, -, wY', -⟩ := H.words
  obtain ⟨rY, -⟩ := H.replay fY lenE₃
  obtain ⟨-, -, inI, bdName, -⟩ := H.names
  obtain ⟨-, -, -, wseg, -⟩ := T.macroWord_tag3WriteChordSeg_new p.1 H.wf legsX legsY IO Oold n e₀ aW t₁ rest H.o₁
    H.last H.sub H.Oports H.freshSeg H.rxX H.ryY H.segNd
  have outY : ∀ ev ∈ E, ∀ iv ∈ ev.outputs, iv.1 ∈ Y := fun ev hev iv hiv => by
    have h₁ : iv.1 ∈ outNames E := mem_outNames.mpr ⟨ev, hev, iv, hiv, rfl⟩
    rwa [hE, outNames_contEvents] at h₁
  have e₃In : n.e₃ ∈ p.1.ribbonNames := bdName _ (by simp [chordSegBoundary])
  have YNew : ∀ y ∈ Y, y ∉ p.1.ribbonNames := fun y hy => by
    obtain ⟨t, ht, rfl | rfl⟩ := segYs_names hy
    · exact (H.freshSeg t ht).2.2.1
    · exact (H.freshSeg t ht).2.2.2
  have e₃Y : n.e₃ ∉ Y := fun h => YNew _ h e₃In
  have physLetter : ∀ sh : Bool, T.L.strand sh ∉ T.oldLetters := by
    intro sh
    cases sh
    · exact T.physicalLetters.1
    · exact T.physicalLetters.2.1
  refine h.origins_in_drawing T fun x hx hs old _ => ?_
  have hxR := ribbon_of_mem_drawingPositions hx
  have hf : x.1 ∈ chordUnfoldedInner n IO (t₁ :: rest) := by
    have := (h.names_sub hxR).resolve_left hs
    rwa [chordSegFresh_fst] at this
  have hxY : x.1 ∈ Y := by
    simp only [chordUnfoldedInner, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with (hf | hf) | hf | hf
    · exact absurd (hf ▸ inI _ (by simp [ChordNames.oldInner, ChordNames.colourSums])) hs
    · exact absurd (inI _ (by simp [ChordNames.oldInner, hf])) hs
    · exfalso
      refine hs (hf ▸ inI _ ?_)
      rw [← H.last]
      exact List.mem_append_left _ (segFinish_mem _ _ (List.cons_ne_nil _ _))
    · rcases unfoldInner_fields _ _ hf with ⟨t, ht, e | e⟩ | ⟨t, ht, e | e⟩
      · -- a new leg carries the strand letter of its corner
        exfalso
        obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
        obtain ⟨a, ha, hold⟩ := old
        rw [e] at ha
        change (macroWord (T.tag3WriteChordSeg legsX legsY IO Oold n e₀ aW t₁ rest p.1) t'.ℓ)[x.2]? = some a at ha
        rw [(wseg t' ht').1, (H.wts t' ht').1] at ha
        have : a = (T.L.strand t'.shore, false) := by
          have hm := List.mem_of_getElem? ha
          simpa using hm
        rw [this] at hold
        exact physLetter _ hold
      · obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
        rw [e]
        exact (show t'.yo ∈ Y from List.mem_append_left _ (List.mem_map_of_mem (f := SegTerm.yo) ht'))
      · exfalso
        rw [← List.map_dropLast] at ht
        obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
        exact hs (e ▸ inI _ (List.mem_append_left _ (List.mem_map_of_mem (List.dropLast_subset _ ht'))))
      · rw [← List.map_dropLast] at ht
        obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
        rw [e]
        exact (show t'.y ∈ Y from List.mem_append_right _ (List.mem_map_of_mem (f := SegTerm.y) ht'))
  have hlt : x.2 < W.length := by
    obtain ⟨a, ha, -⟩ := old
    have := (List.getElem?_eq_some_iff.mp ha).1
    change x.2 < (macroWord (T.tag3WriteChordSeg legsX legsY IO Oold n e₀ aW t₁ rest p.1) x.1).length at this
    rwa [wY' _ hxY] at this
  refine ⟨(n.e₃, x.2), Or.inr ⟨Relation.TransGen.single
      ⟨_, show _ ∈ contEvents n.e₃ W.length Y from List.mem_map.mpr ⟨x.1, hxY, rfl⟩,
        step_continuation.mpr ⟨x.2, hlt, rfl, rfl⟩⟩,
      fun ev hev iv hiv e => e₃Y ((show iv.1 = n.e₃ from e) ▸ outY ev hev iv hiv)⟩,
    mem_drawingPositions e₃In (by rw [H.we₃]; exact hlt), oldPlace_of_word H.we₃ H.oldW hlt, ?_⟩
  show ((replayRecord (startsLabelled _) _ x.1)[x.2]?).map Prod.snd =
    ((replayRecord (startsLabelled p.strands) p.wiring n.e₃)[x.2]?).map Prod.snd
  rw [rY x.1 hxY]

/-- **The strips of an unfolded segment** read the input wire or the ribbon written by the junction before them, and
write the outer ribbon of their term. -/
theorem unfoldNodes_strip {K : Type} [Field K] [StarRing K] {T : ReplayTable K} (e₀ aW : ℕ) :
    ∀ (h yIn b yOut : ℕ) (ts : List SegTerm), ∀ v ∈ T.unfoldNodes e₀ aW h yIn b yOut ts,
      ∀ (sh : Bool) (legIn y y' legOut : ℕ), v = stripNode (T.strip sh) legIn y y' legOut →
        (y = yIn ∨ ∃ t ∈ ts.dropLast, y = t.y) ∧ ∃ t ∈ ts, y' = t.yo
  | _, _, _, _, [], v, hv, _, _, _, _, _, _ => absurd hv List.not_mem_nil
  | h, yIn, b, yOut, [t], v, hv, sh, legIn, y, y', legOut, hvs => by
      simp only [ReplayTable.unfoldNodes, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl
      · simp only [stripNode, Prod.mk.injEq, List.cons.injEq, and_true] at hvs
        obtain ⟨-, -, rfl, -, rfl⟩ := hvs
        exact ⟨Or.inl rfl, t, List.mem_cons_self, rfl⟩
      · simp [bundleNode, stripNode] at hvs
      · exact absurd hvs (ne_stripNode_of_unflagged (by simp [cornerNode]) _ _ _ _ _)
  | h, yIn, b, yOut, t :: t' :: ts, v, hv, sh, legIn, y, y', legOut, hvs => by
      simp only [ReplayTable.unfoldNodes, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with (rfl | rfl | rfl) | hv
      · simp only [stripNode, Prod.mk.injEq, List.cons.injEq, and_true] at hvs
        obtain ⟨-, -, rfl, -, rfl⟩ := hvs
        exact ⟨Or.inl rfl, t, List.mem_cons_self, rfl⟩
      · simp [bundleNode, stripNode] at hvs
      · exact absurd hvs (ne_stripNode_of_unflagged (by simp [cornerNode]) _ _ _ _ _)
      · obtain ⟨hy, t₀, ht₀, hy'⟩ := unfoldNodes_strip e₀ aW t.x t.y b yOut (t' :: ts) v hv sh legIn y y' legOut hvs
        refine ⟨?_, t₀, List.mem_cons_of_mem _ ht₀, hy'⟩
        rw [List.dropLast_cons_cons]
        rcases hy with rfl | ⟨t₁, ht₁, rfl⟩
        · exact Or.inr ⟨t, List.mem_cons_self, rfl⟩
        · exact Or.inr ⟨t₁, List.mem_cons_of_mem _ ht₁, rfl⟩

/-- **The strips after the writer carry equal replays** (Lemma 14.23): the strips of the unfolded
segment read `w` or a new
`Y` ribbon and write a new one, all replaying the labelled word of `e₃`, as `w` does by the strip of the deleted `Q`;
no other new node is a strip. -/
theorem ChordSegHyps.stripLabels (H : T.ChordSegHyps p legsX legsY IO Oold n U W e₀ aW t₁ rest)
    (rec : WiringWellFormed (p.wiring ++ contEvents n.e₃ W.length (segYs (t₁ :: rest))))
    (fY : ∀ y ∈ segYs (t₁ :: rest), replayRecord (startsLabelled p.strands) p.wiring y = [])
    (lenE₃ : (replayRecord (startsLabelled p.strands) p.wiring n.e₃).length = W.length) (hs : StripLabels T p) :
    StripLabels T (p.afterMove (T.tag3WriteChordSeg legsX legsY IO Oold n e₀ aW t₁ rest p.1)
      (contEvents n.e₃ W.length (segYs (t₁ :: rest)))) := by
  have h := H.regionStep rec
  obtain ⟨rY, rOff⟩ := H.replay fY lenE₃
  obtain ⟨-, -, inI, -, -, -, -, -, uw⟩ := H.names
  have wY : n.w ∉ segYs (t₁ :: rest) := fun hy => by
    obtain ⟨t, ht, e | e⟩ := segYs_names hy
    · exact (H.freshSeg t ht).2.2.1 (e ▸ inI _ (by simp [ChordNames.oldInner, ChordNames.colourSums]))
    · exact (H.freshSeg t ht).2.2.2 (e ▸ inI _ (by simp [ChordNames.oldInner, ChordNames.colourSums]))
  have stripQ : stripNode (T.strip true) n.ly₂ n.w n.e₃ n.ry ∈ p.1.2.2 :=
    H.sub.subset (by simp [chordOld, chordFrame])
  have wE₃ := hs _ stripQ true n.ly₂ n.w n.e₃ n.ry rfl
  refine h.stripLabels hs fun v hv _ sh legIn yIn yOut legOut hvs => ?_
  simp only [chordUnfolded, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with ((rfl | rfl) | hv) | rfl | hv
  · exact absurd hvs (ne_stripNode_of_unflagged (by simp [copyNode]) _ _ _ _ _)
  · exact absurd hvs (ne_stripNode_of_unflagged (by simp [copyNode]) _ _ _ _ _)
  · -- a node of the interior is no strip
    exfalso
    obtain ⟨v₀, hv₀, rfl⟩ := List.mem_map.mp hv
    obtain ⟨a₀, y₀, y₀', c₀, e, -, -⟩ := renameNode_eq_stripNode hvs
    rcases H.kindsO v₀ hv₀ with ⟨recipe, hr⟩ | ⟨l, hl, el⟩
    · rw [e] at hr
      simp [stripNode] at hr
    · rw [e] at el
      simp only [stripNode, Sum.inl.injEq] at el
      exact T.strip_not_old sh (el ▸ hl)
  · exact absurd hvs (ne_stripNode_of_unflagged (by simp [cornerNode]) _ _ _ _ _)
  · obtain ⟨hy, t, ht, hy'⟩ := unfoldNodes_strip e₀ aW n.a n.w n.c n.e₃ _ v hv sh legIn yIn yOut legOut hvs
    have yoY : yOut ∈ segYs (t₁ :: rest) := by
      obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
      rw [hy']
      exact (show t'.yo ∈ segYs (t₁ :: rest) from
        List.mem_append_left _ (List.mem_map_of_mem (f := SegTerm.yo) ht'))
    rw [rY _ yoY]
    rcases hy with rfl | ⟨t₀, ht₀, rfl⟩
    · rw [rOff _ wY]
      exact wE₃
    · rw [← List.map_dropLast] at ht₀
      obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht₀
      exact rY _ (show t'.y ∈ segYs (t₁ :: rest) from
        List.mem_append_right _ (List.mem_map_of_mem (f := SegTerm.y) ht'))

/-- The strips of an unfolded segment are coupon nodes. -/
theorem unfoldStrips_inl {K : Type} [Field K] [StarRing K] (T : ReplayTable K) :
    ∀ (y : ℕ) (ts : List SegTerm), ∀ v ∈ unfoldStrips T y ts, ∃ l, v.1 = .inl l
  | _, [], _, hv => absurd hv List.not_mem_nil
  | y, t :: ts, v, hv => by
      rcases List.mem_cons.mp hv with rfl | hv
      · exact ⟨_, rfl⟩
      · exact unfoldStrips_inl T t.y ts v hv

/-- The corners of an unfolded segment are coupon nodes. -/
theorem unfoldCorners_inl (L : PhysicalLabels) :
    ∀ (b h : ℕ) (ts : List SegTerm), ∀ v ∈ unfoldCorners L b h ts, ∃ l, v.1 = .inl l
  | _, _, [], _, hv => absurd hv List.not_mem_nil
  | b, h, [t], v, hv => by
      rw [unfoldCorners, List.mem_singleton] at hv
      exact ⟨_, by rw [hv]; rfl⟩
  | b, h, t :: t' :: ts, v, hv => by
      rw [unfoldCorners] at hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact ⟨_, rfl⟩
      · exact unfoldCorners_inl L b t.x (t' :: ts) v hv

/-- **The owners after the writer are typed by their labels** (Lemma 14.34): the interior, renamed, reads the labels of
`e₁` where it read those of `u`, one replay by the strip of the deleted `P`; the grouping junctions of the unfolded
segment read the labelled word of `e₃` on their ribbons. -/
theorem ChordSegHyps.ownerLabels (H : T.ChordSegHyps p legsX legsY IO Oold n U W e₀ aW t₁ rest)
    (rec : WiringWellFormed (p.wiring ++ contEvents n.e₃ W.length (segYs (t₁ :: rest))))
    (fY : ∀ y ∈ segYs (t₁ :: rest), replayRecord (startsLabelled p.strands) p.wiring y = [])
    (lenE₃ : (replayRecord (startsLabelled p.strands) p.wiring n.e₃).length = W.length) (hs : StripLabels T p)
    (ho : OwnerLabels listOne tsrc p) :
    OwnerLabels listOne tsrc (p.afterMove (T.tag3WriteChordSeg legsX legsY IO Oold n e₀ aW t₁ rest p.1)
      (contEvents n.e₃ W.length (segYs (t₁ :: rest)))) := by
  have h := H.regionStep rec
  set st' := p.afterMove (T.tag3WriteChordSeg legsX legsY IO Oold n e₀ aW t₁ rest p.1)
    (contEvents n.e₃ W.length (segYs (t₁ :: rest))) with hst'
  obtain ⟨rY, rOff⟩ := H.replay fY lenE₃
  obtain ⟨-, IBd, inI, bdName, -, -, -, uIO, uw⟩ := H.names
  have pNotY : ∀ e ∈ p.1.ribbonNames, e ∉ segYs (t₁ :: rest) := fun e he hy => by
    obtain ⟨t, ht, e' | e'⟩ := segYs_names hy
    · exact (H.freshSeg t ht).2.2.1 (e' ▸ he)
    · exact (H.freshSeg t ht).2.2.2 (e' ▸ he)
  have stripP : stripNode (T.strip false) n.rx n.e₁ n.u n.lx₁ ∈ p.1.2.2 :=
    H.sub.subset (by simp [chordOld, chordFrame])
  have e₁u := hs _ stripP false n.rx n.e₁ n.u n.lx₁ rfl
  have e₁In : n.e₁ ∈ p.1.ribbonNames := bdName _ (by simp [chordSegBoundary])
  have e₃In : n.e₃ ∈ p.1.ribbonNames := bdName _ (by simp [chordSegBoundary])
  refine h.ownerLabels ho fun v hv recipe hr => ?_
  simp only [chordUnfolded, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with ((rfl | rfl) | hv) | rfl | hv
  · simp [copyNode] at hr
  · simp [copyNode] at hr
  · -- the renamed interior reads the same labels
    obtain ⟨v₀, hv₀, rfl⟩ := List.mem_map.mp hv
    have hv₀S : v₀ ∈ p.1.2.2 := H.sub.subset (by simp [chordOld, hv₀])
    have hr₀ : v₀.1 = .inr recipe := hr
    have labels : (renameNode (chordInteriorRename n) v₀).2.flatMap (portLabels st') =
        v₀.2.flatMap (portLabels p) := by
      show (v₀.2.map fun q => (chordInteriorRename n q.1, q.2)).flatMap (portLabels st') = _
      rw [List.flatMap_map]
      refine List.flatMap_congr fun q hq => ?_
      obtain ⟨q₁, q₂⟩ := q
      have hq₁ : q₁ ∈ p.1.ribbonNames := H.wf.ports v₀ hv₀S _ hq
      by_cases hu : q₁ = n.u
      · subst hu
        simp only [chordInteriorRename, ↓reduceIte]
        refine portLabels_of_replays ?_ q₂
        rw [rOff _ (pNotY _ e₁In)]
        exact e₁u
      · simp only [chordInteriorRename, hu, ↓reduceIte]
        exact portLabels_of_replays (rOff _ (pNotY _ hq₁)) q₂
    show OwnerTyped st'.1.1 listOne tsrc recipe
      ((renameNode (chordInteriorRename n) v₀).2.flatMap (portLabels st'))
    rw [labels]
    exact ho v₀ hv₀S recipe hr₀
  · simp [cornerNode] at hr
  · -- the grouping junctions read the labelled word of `e₃`
    have hv' := (unfoldNodes_perm T e₀ aW n.a n.w n.c n.e₃ _).subset hv
    rcases List.mem_append.mp hv' with hv' | hv'
    · rcases List.mem_append.mp hv' with hv' | hv'
      · obtain ⟨l, hl⟩ := unfoldStrips_inl T _ _ v hv'
        rw [hl] at hr
        cases hr
      · refine unfoldJunctions_ownerLabels listOne tsrc st' (show p.1.1.word e₀ = [] from H.empty)
          (replayRecord (startsLabelled p.strands) p.wiring n.e₃)
          (by rw [lenE₃]; exact (congrArg List.length H.hW).symm) (rOff _ (pNotY _ e₃In)) _ (fun t ht => ?_)
          (fun t ht => ?_) v hv' recipe hr
        · obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
          exact rY _ (show t'.yo ∈ segYs (t₁ :: rest) from
            List.mem_append_left _ (List.mem_map_of_mem (f := SegTerm.yo) ht'))
        · rw [← List.map_dropLast] at ht
          obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
          exact rY _ (show t'.y ∈ segYs (t₁ :: rest) from
            List.mem_append_right _ (List.mem_map_of_mem (f := SegTerm.y) ht'))
    · obtain ⟨l, hl⟩ := unfoldCorners_inl T.L _ _ _ v hv'
      rw [hl] at hr
      cases hr

/-- **The ribbons of the interior after the renaming keep their words**: `e₁` carries the word of `u`; no renamed port
is `u`. -/
theorem ChordSegHyps.renamed_word (H : T.ChordSegHyps p legsX legsY IO Oold n U W e₀ aW t₁ rest) :
    ∀ v ∈ Oold, ∀ q ∈ v.2,
      macroWord (T.tag3WriteChordSeg legsX legsY IO Oold n e₀ aW t₁ rest p.1) (chordInteriorRename n q.1) =
          macroWord p.1 q.1 ∧ chordInteriorRename n q.1 ≠ n.u := by
  obtain ⟨ww', wIO', we₁', -, -, -⟩ := H.words
  obtain ⟨-, IBd, -, -, -, -, -, uIO, uw⟩ := H.names
  have uI : n.u ∈ (t₁ :: rest).map SegTerm.out ++ n.oldInner IO := by
    simp [ChordNames.oldInner, ChordNames.colourSums]
  have e₁ne : n.e₁ ≠ n.u := fun e => IBd _ uI (by rw [← e]; simp [chordSegBoundary])
  intro v hv q hq
  have hp : q.1 ∈ portList Oold := List.mem_flatMap.mpr ⟨v, hv, List.mem_map_of_mem hq⟩
  by_cases hu : q.1 = n.u
  · rw [hu]
    simp only [chordInteriorRename, ↓reduceIte]
    exact ⟨we₁'.trans H.wu.symm, e₁ne⟩
  · simp only [chordInteriorRename, hu, ↓reduceIte]
    refine ⟨?_, hu⟩
    rcases List.mem_append.mp (H.Oports.subset hp) with h | h
    · exact wIO' _ h
    · rcases List.mem_append.mp h with h | h
      · exact wIO' _ h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h
        · exact absurd h hu
        · rw [h]; exact ww'.trans H.ww.symm

/-- **The ribbons of the interior after the renaming** keep their words and their replays: `e₁` carries the word and,
by the strip of the deleted `P`, the replay of `u`. -/
theorem ChordSegHyps.renamed (H : T.ChordSegHyps p legsX legsY IO Oold n U W e₀ aW t₁ rest)
    (fY : ∀ y ∈ segYs (t₁ :: rest), replayRecord (startsLabelled p.strands) p.wiring y = [])
    (lenE₃ : (replayRecord (startsLabelled p.strands) p.wiring n.e₃).length = W.length) (hs : StripLabels T p) :
    ∀ v ∈ Oold, ∀ q ∈ v.2,
      macroWord (T.tag3WriteChordSeg legsX legsY IO Oold n e₀ aW t₁ rest p.1) (chordInteriorRename n q.1) =
          macroWord p.1 q.1 ∧
        replayRecord (startsLabelled (p.afterMove (T.tag3WriteChordSeg legsX legsY IO Oold n e₀ aW t₁ rest p.1)
            (contEvents n.e₃ W.length (segYs (t₁ :: rest)))).strands)
          (p.afterMove (T.tag3WriteChordSeg legsX legsY IO Oold n e₀ aW t₁ rest p.1)
            (contEvents n.e₃ W.length (segYs (t₁ :: rest)))).wiring (chordInteriorRename n q.1) =
          replayRecord (startsLabelled p.strands) p.wiring q.1 ∧
        chordInteriorRename n q.1 ≠ n.u := by
  obtain ⟨ww', wIO', we₁', -, -, -⟩ := H.words
  obtain ⟨-, rOff⟩ := H.replay fY lenE₃
  obtain ⟨-, IBd, inI, bdName, -, -, -, uIO, uw⟩ := H.names
  have pNotY : ∀ e ∈ p.1.ribbonNames, e ∉ segYs (t₁ :: rest) := fun e he hy => by
    obtain ⟨t, ht, e' | e'⟩ := segYs_names hy
    · exact (H.freshSeg t ht).2.2.1 (e' ▸ he)
    · exact (H.freshSeg t ht).2.2.2 (e' ▸ he)
  have stripP : stripNode (T.strip false) n.rx n.e₁ n.u n.lx₁ ∈ p.1.2.2 :=
    H.sub.subset (by simp [chordOld, chordFrame])
  have e₁u := hs _ stripP false n.rx n.e₁ n.u n.lx₁ rfl
  have e₁In : n.e₁ ∈ p.1.ribbonNames := bdName _ (by simp [chordSegBoundary])
  have uI : n.u ∈ (t₁ :: rest).map SegTerm.out ++ n.oldInner IO := by
    simp [ChordNames.oldInner, ChordNames.colourSums]
  have e₁ne : n.e₁ ≠ n.u := fun e => IBd _ uI (by rw [← e]; simp [chordSegBoundary])
  intro v hv q hq
  have hp : q.1 ∈ portList Oold := List.mem_flatMap.mpr ⟨v, hv, List.mem_map_of_mem hq⟩
  have hvS : v ∈ p.1.2.2 := H.sub.subset (by simp [chordOld, hv])
  have hqIn : q.1 ∈ p.1.ribbonNames := H.wf.ports v hvS q hq
  by_cases hu : q.1 = n.u
  · rw [hu]
    simp only [chordInteriorRename, ↓reduceIte]
    exact ⟨we₁'.trans H.wu.symm, (rOff _ (pNotY _ e₁In)).trans e₁u, e₁ne⟩
  · simp only [chordInteriorRename, hu, ↓reduceIte]
    refine ⟨?_, rOff _ (pNotY _ hqIn), hu⟩
    rcases List.mem_append.mp (H.Oports.subset hp) with h | h
    · exact wIO' _ h
    · rcases List.mem_append.mp h with h | h
      · exact wIO' _ h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h
        · exact absurd h hu
        · rw [h]; exact ww'.trans H.ww.symm

/-- **The unfolded segment starts no strand at an old letter** (Section 14): the strips are passages, every grouping
junction joins each letter to its mirror, and the corners read no old letter. -/
theorem unfoldNodes_starts (q : MacroState) (e₀ aW : ℕ) {W : Word} (hW : q.1.1.word aW = W) :
    ∀ (h yIn b yOut : ℕ) (ts : List SegTerm),
      (∀ a ∈ macroWord q.1 h, a.1 ∉ T.oldLetters) → (∀ a ∈ macroWord q.1 b, a.1 ∉ T.oldLetters) →
      macroWord q.1 yOut = W →
      (∀ t ∈ ts, macroWord q.1 t.yo = W ∧ ∀ a ∈ macroWord q.1 t.ℓ, a.1 ∉ T.oldLetters) →
      (∀ t ∈ ts.dropLast, macroWord q.1 t.y = W ∧ ∀ a ∈ macroWord q.1 t.x, a.1 ∉ T.oldLetters) →
      ∀ v ∈ T.unfoldNodes e₀ aW h yIn b yOut ts, ∀ x ∈ nodeStartsAt T listOne tsrc q v, ¬ OldPlace T q x
  | _, _, _, _, [], _, _, _, _, _, _, hv => absurd hv List.not_mem_nil
  | h, yIn, b, yOut, [t], ph, pb, wOut, wt, _, v, hv => by
      obtain ⟨wyo, pℓ⟩ := wt t List.mem_cons_self
      simp only [ReplayTable.unfoldNodes, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl
      · intro x hx; rw [nodeStartsAt_strip] at hx; exact absurd hx List.not_mem_nil
      · intro x hx
        rw [show bundleNode e₀ aW t.yo [(yOut, false)] =
            ((.inr (junctionRecipe e₀ aW), [(t.yo, false), (yOut, true)]) : MacroVertex) from rfl,
          nodeStartsAt_junction T listOne tsrc q e₀ aW _ (by
            simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append,
              length_portPlaces, wyo, wOut, hW]
            omega)] at hx
        exact absurd hx List.not_mem_nil
      · refine fun x hx => not_oldPlace_of_ports T listOne tsrc (fun q' hq' a ha => ?_) hx
        simp only [cornerNode, List.mem_cons, List.not_mem_nil, or_false] at hq'
        rcases hq' with rfl | rfl | rfl
        · exact pℓ a ha
        · exact ph a ha
        · exact pb a ha
  | h, yIn, b, yOut, t :: t' :: ts, ph, pb, wOut, wt, wy, v, hv => by
      obtain ⟨wyo, pℓ⟩ := wt t List.mem_cons_self
      obtain ⟨wty, px⟩ := wy t (by rw [List.dropLast_cons_cons]; exact List.mem_cons_self)
      simp only [ReplayTable.unfoldNodes, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with (rfl | rfl | rfl) | hv
      · intro x hx; rw [nodeStartsAt_strip] at hx; exact absurd hx List.not_mem_nil
      · intro x hx
        rw [show bundleNode e₀ aW t.yo [(t.y, false)] =
            ((.inr (junctionRecipe e₀ aW), [(t.yo, false), (t.y, true)]) : MacroVertex) from rfl,
          nodeStartsAt_junction T listOne tsrc q e₀ aW _ (by
            simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append,
              length_portPlaces, wyo, wty, hW]
            omega)] at hx
        exact absurd hx List.not_mem_nil
      · refine fun x hx => not_oldPlace_of_ports T listOne tsrc (fun q' hq' a ha => ?_) hx
        simp only [cornerNode, List.mem_cons, List.not_mem_nil, or_false] at hq'
        rcases hq' with rfl | rfl | rfl
        · exact pℓ a ha
        · exact ph a ha
        · exact px a ha
      · exact unfoldNodes_starts q e₀ aW hW t.x t.y b yOut (t' :: ts) px pb wOut
          (fun u hu => wt u (List.mem_cons_of_mem _ hu))
          (fun u hu => wy u (by rw [List.dropLast_cons_cons]; exact List.mem_cons_of_mem _ hu)) v hv

/-- A node with no port on `u` is fixed by the renaming of the interior. -/
theorem renameNode_chordInterior_of {n : ChordNames} {v : MacroVertex} (h : ∀ q ∈ v.2, q.1 ≠ n.u) :
    renameNode (chordInteriorRename n) v = v := by
  obtain ⟨l, ports⟩ := v
  simp only [renameNode, Prod.mk.injEq, true_and]
  conv_rhs => rw [← List.map_id ports]
  exact List.map_congr_left fun q hq => by
    simp only [chordInteriorRename, h q hq, ↓reduceIte, id]

open Classical in
/-- **The node starts after the writer continue those of the state** (Section 14): a start at the renamed interior is
the renamed start of the interior, with its label, the letters of `e₁` those of `u`; the unfolded segment and the
COPY nodes and corners start no strand at an old letter. -/
theorem ChordSegHyps.newNodeStarts (H : T.ChordSegHyps p legsX legsY IO Oold n U W e₀ aW t₁ rest)
    (rec : WiringWellFormed (p.wiring ++ contEvents n.e₃ W.length (segYs (t₁ :: rest))))
    (fY : ∀ y ∈ segYs (t₁ :: rest), replayRecord (startsLabelled p.strands) p.wiring y = [])
    (lenE₃ : (replayRecord (startsLabelled p.strands) p.wiring n.e₃).length = W.length) (hs : StripLabels T p)
    {L : ℕ → LabelledWord} (lr : LabelReplay T p L) :
    NewNodeStarts T listOne tsrc p (p.afterMove (T.tag3WriteChordSeg legsX legsY IO Oold n e₀ aW t₁ rest p.1)
      (contEvents n.e₃ W.length (segYs (t₁ :: rest)))) := by
  have h := H.regionStep rec
  set st' := p.afterMove (T.tag3WriteChordSeg legsX legsY IO Oold n e₀ aW t₁ rest p.1)
    (contEvents n.e₃ W.length (segYs (t₁ :: rest))) with hst'
  obtain ⟨ww', wIO', we₁', we₃', wY', uNot⟩ := H.words
  obtain ⟨wyo, wy⟩ := H.words_x_out
  obtain ⟨ndI, IBd, inI, bdName, ndN, newOut, FBd, uIO, uw⟩ := H.names
  obtain ⟨-, -, wc', wseg, wseg'⟩ := T.macroWord_tag3WriteChordSeg_new p.1 H.wf legsX legsY IO Oold n e₀ aW t₁
    rest H.o₁ H.last H.sub H.Oports H.freshSeg H.rxX H.ryY H.segNd
  have ren := H.renamed fY lenE₃ hs
  have physLetter : ∀ sh : Bool, T.L.strand sh ∉ T.oldLetters := by
    intro sh
    cases sh
    · exact T.physicalLetters.1
    · exact T.physicalLetters.2.1
  have hostOld : T.L.host ∉ T.oldLetters := T.physicalLetters.2.2
  have kept : ∀ e ∈ chordSegBoundary n legsX legsY rest,
      macroWord (T.tag3WriteChordSeg legsX legsY IO Oold n e₀ aW t₁ rest p.1) e = macroWord p.1 e := fun e he =>
    T.macroWord_tag3WriteChordSeg_kept p.1 legsX legsY IO Oold n e₀ aW t₁ rest e (fun hI => IBd e hI he)
      (fun hN => FBd e hN he)
  have hostW : ∀ e, macroWord p.1 e = [(T.L.host, false)] → ∀ a ∈ macroWord p.1 e, a.1 ∉ T.oldLetters :=
    fun e he a ha => by rw [he, List.mem_singleton] at ha; rw [ha]; exact hostOld
  have cOut : n.c ∈ (t₁ :: rest).map SegTerm.out := by
    rw [← H.last]; exact segFinish_mem _ _ (List.cons_ne_nil _ _)
  have wcHost : macroWord p.1 n.c = [(T.L.host, false)] := by
    obtain ⟨t, ht, e⟩ := List.mem_map.mp cOut
    rw [← e]; exact (H.wts t ht).2
  -- the ports of the interior lie on summed ribbons, apart from `e₁`
  have portI : ∀ v ∈ Oold, ∀ q ∈ v.2, q.1 ∈ (t₁ :: rest).map SegTerm.out ++ n.oldInner IO := by
    intro v hv q hq
    have hp : q.1 ∈ portList Oold := List.mem_flatMap.mpr ⟨v, hv, List.mem_map_of_mem hq⟩
    rcases List.mem_append.mp (H.Oports.subset hp) with h' | h'
    · simp [ChordNames.oldInner, h']
    · rcases List.mem_append.mp h' with h' | h'
      · simp [ChordNames.oldInner, h']
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h'
        rcases h' with h' | h' <;> simp [h', ChordNames.oldInner, ChordNames.colourSums]
  have e₁Bd : n.e₁ ∈ chordSegBoundary n legsX legsY rest := by simp [chordSegBoundary]
  -- the starts at the new nodes are those of the renamed interior
  have startsNew : ∀ v ∈ T.chordUnfolded legsX legsY (chordInterior n Oold) n e₀ aW (t₁ :: rest),
      ∀ x ∈ nodeStartsAt T listOne tsrc st' v, OldPlace T st' x →
        ∃ v₀ ∈ Oold, v = renameNode (chordInteriorRename n) v₀ ∧
          ∃ y₀ ∈ nodeStartsAt T listOne tsrc p v₀, x = renamePlace (chordInteriorRename n) y₀ := by
    intro v hv x hx ox
    simp only [chordUnfolded, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with ((rfl | rfl) | hv) | rfl | hv
    · refine absurd ox (not_oldPlace_of_ports T listOne tsrc (fun q hq a ha => ?_) hx)
      simp only [copyNode, List.mem_map] at hq
      obtain ⟨l, hl, rfl⟩ := hq
      have lBd : l ∈ chordSegBoundary n legsX legsY rest := by simp [chordSegBoundary, hl]
      change a ∈ macroWord (T.tag3WriteChordSeg legsX legsY IO Oold n e₀ aW t₁ rest p.1) l at ha
      rw [kept l lBd] at ha
      exact H.physX l (List.mem_of_mem_erase hl) a ha
    · refine absurd ox (not_oldPlace_of_ports T listOne tsrc (fun q hq a ha => ?_) hx)
      simp only [copyNode, List.mem_map] at hq
      obtain ⟨l, hl, rfl⟩ := hq
      have lBd : l ∈ chordSegBoundary n legsX legsY rest := by simp [chordSegBoundary, hl]
      change a ∈ macroWord (T.tag3WriteChordSeg legsX legsY IO Oold n e₀ aW t₁ rest p.1) l at ha
      rw [kept l lBd] at ha
      exact H.physY l (List.mem_of_mem_erase hl) a ha
    · obtain ⟨v₀, hv₀, rfl⟩ := List.mem_map.mp hv
      refine ⟨v₀, hv₀, rfl, ?_⟩
      have e := nodeStartsAt_rename (T := T) (listOne := listOne) (tsrc := tsrc) (p := p) (p' := st')
        (chordInteriorRename n) (fun q hq => (ren v₀ hv₀ q hq).1)
        (fun q hq => portLabels_of_replays (ren v₀ hv₀ q hq).2.1 q.2) rfl
      rw [show renameNode (fun e => if e = n.u then n.e₁ else e) v₀ =
        renameNode (chordInteriorRename n) v₀ from rfl, e] at hx
      obtain ⟨y₀, hy₀, rfl⟩ := List.mem_map.mp hx
      exact ⟨y₀, hy₀, rfl⟩
    · refine absurd ox (not_oldPlace_of_ports T listOne tsrc (fun q hq a ha => ?_) hx)
      simp only [cornerNode, List.mem_cons, List.not_mem_nil, or_false] at hq
      change a ∈ macroWord (T.tag3WriteChordSeg legsX legsY IO Oold n e₀ aW t₁ rest p.1) q.1 at ha
      rcases hq with rfl | rfl | rfl
      · rw [kept _ (by simp [chordSegBoundary])] at ha
        exact H.physY _ H.lyY a ha
      · rw [wc'] at ha
        exact hostW _ wcHost a ha
      · rw [kept _ (by simp [chordSegBoundary])] at ha
        exact hostW _ H.wb a ha
    · refine absurd ox (unfoldNodes_starts listOne tsrc st' e₀ aW (W := W) H.hW n.a n.w n.c n.e₃ _
        (fun a ha => by
          change a ∈ macroWord (T.tag3WriteChordSeg legsX legsY IO Oold n e₀ aW t₁ rest p.1) n.a at ha
          rw [kept _ (by simp [chordSegBoundary])] at ha
          exact hostW _ H.wa a ha)
        (fun a ha => by
          change a ∈ macroWord (T.tag3WriteChordSeg legsX legsY IO Oold n e₀ aW t₁ rest p.1) n.c at ha
          rw [wc'] at ha
          exact hostW _ wcHost a ha)
        we₃' (fun t ht => ⟨wyo t ht, fun a ha => ?_⟩) (fun t ht => ⟨wy t ht, fun a ha => ?_⟩) v hv x hx)
      · obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
        change a ∈ macroWord (T.tag3WriteChordSeg legsX legsY IO Oold n e₀ aW t₁ rest p.1) t'.ℓ at ha
        rw [(wseg t' ht').1, (H.wts t' ht').1, List.mem_singleton] at ha
        rw [ha]
        exact physLetter _
      · rw [← List.map_dropLast] at ht
        obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
        change a ∈ macroWord (T.tag3WriteChordSeg legsX legsY IO Oold n e₀ aW t₁ rest p.1) t'.out at ha
        rw [(wseg' t' ht').1] at ha
        exact hostW _ (H.wts t' (List.dropLast_subset _ ht')).2 a ha
  -- the inverse renaming on the starts of the interior
  let g : ℕ × ℕ → Option (ℕ × ℕ) := fun z => some (if z.1 = n.e₁ then (n.u, z.2) else z)
  have gRen : ∀ v₀ ∈ Oold, ∀ y₀ ∈ nodeStartsAt T listOne tsrc p v₀,
      g (renamePlace (chordInteriorRename n) y₀) = some y₀ := by
    intro v₀ hv₀ y₀ hy₀
    obtain ⟨q, hq, hyq⟩ := mem_nodeStartsAt T listOne tsrc hy₀
    have e₁q : y₀.1 = q.1 := (mem_portPlaces hyq).1
    by_cases hu : y₀.1 = n.u
    · simp only [g, renamePlace, chordInteriorRename, hu, ↓reduceIte, Option.some.injEq]
      exact Prod.ext hu.symm rfl
    · have he₁ : y₀.1 ≠ n.e₁ := fun e => IBd _ (e₁q ▸ portI v₀ hv₀ q hq) (e ▸ e₁Bd)
      simp only [g, renamePlace, chordInteriorRename, hu, he₁, ↓reduceIte]
  refine h.newNodeStarts T listOne tsrc g (fun v hv hvS x hx ox y hy => ?_)
    (fun v hv hvS x hx v' hv' hv'S x' hx' ox ox' y hy hy' => ?_)
    (fun v hv _ x hx ox hnone => absurd hnone (by simp [g]))
  · obtain ⟨v₀, hv₀, rfl, y₀, hy₀, rfl⟩ := startsNew v hv x hx ox
    rw [gRen v₀ hv₀ y₀ hy₀, Option.some.injEq] at hy
    subst hy
    have hv₀S : v₀ ∈ p.1.2.2 := H.sub.subset (by simp [chordOld, hv₀])
    obtain ⟨q, hq, hyq⟩ := mem_nodeStartsAt T listOne tsrc hy₀
    have e₁q : y₀.1 = q.1 := (mem_portPlaces hyq).1
    obtain ⟨wq, rq, -⟩ := ren v₀ hv₀ q hq
    have oy : OldPlace T p y₀ := by
      obtain ⟨c, hc, hold⟩ := ox
      refine ⟨c, ?_, hold⟩
      change (macroWord (T.tag3WriteChordSeg legsX legsY IO Oold n e₀ aW t₁ rest p.1)
        (chordInteriorRename n y₀.1))[y₀.2]? = some c at hc
      rw [e₁q, wq] at hc
      rw [e₁q]
      exact hc
    refine ⟨List.mem_filter.mpr ⟨by
        rw [nodeStartPlaces_eq]
        exact List.mem_flatMap.mpr ⟨v₀, hv₀S, hy₀⟩, decide_eq_true oy⟩, ?_, fun u' hu' hu'S hyu => ?_⟩
    · show ((replayRecord (startsLabelled st'.strands) st'.wiring (chordInteriorRename n y₀.1))[y₀.2]?).map
        Prod.snd = ((replayRecord (startsLabelled p.strands) p.wiring y₀.1)[y₀.2]?).map Prod.snd
      rw [e₁q, rq]
    · -- no node kept by the step starts a strand at a letter of a summed ribbon
      have yI : y₀.1 ∈ (t₁ :: rest).map SegTerm.out ++ n.oldInner IO := e₁q ▸ portI v₀ hv₀ q hq
      obtain ⟨q', hq', hyq'⟩ := mem_nodeStartsAt T listOne tsrc hyu
      have e₂ : y₀.1 = q'.1 := (mem_portPlaces hyq').1
      by_cases hu'R : u' ∈ segCorners T.L n.d rest ++ T.chordOld legsX legsY Oold n
      · by_cases hu'v : u' = v₀
        · -- the interior node read `u`, which is no ribbon after the step
          subst hu'v
          have hasU : ∃ q₀ ∈ u'.2, q₀.1 = n.u := by
            by_contra hno
            push Not at hno
            exact hvS (by rw [renameNode_chordInterior_of hno]; exact hv₀S)
          obtain ⟨q₀, hq₀, e₀'⟩ := hasU
          exact uNot (e₀' ▸ h.wf'.ports u' hu' q₀ hq₀)
        · have sub : [v₀, u'].Subperm p.1.2.2 :=
            (List.nodup_cons.mpr ⟨by simpa using Ne.symm hu'v, List.nodup_singleton _⟩).subperm
              fun w hw => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
                rcases hw with rfl | rfl
                · exact hv₀S
                · exact hu'S
          have old : ∀ a ∈ macroWord p.1 y₀.1, a.1 ∈ T.oldLetters := e₁q ▸ H.oldO v₀ hv₀ q hq
          have yIn : y₀.1 ∈ p.1.ribbonNames := inI _ yI
          exact nodeStartsAt_two T listOne tsrc H.wf H.opp (lr.hlen_owners H.wf) sub old (lr.lens yIn old) hy₀ hyu
      · exact h.outside u' hu'S hu'R q' hq' (e₂ ▸ yI)
  · obtain ⟨v₀, hv₀, rfl, y₀, hy₀, rfl⟩ := startsNew v hv x hx ox
    obtain ⟨v₀', hv₀', rfl, y₀', hy₀', rfl⟩ := startsNew v' hv' x' hx' ox'
    rw [gRen v₀ hv₀ y₀ hy₀] at hy
    rw [gRen v₀' hv₀' y₀' hy₀', ← hy] at hy'
    rw [Option.some.inj hy']

/-- The ports of the grouping junctions of an unfolded segment by membership (from `unfoldJunctions_ports`): outer
ribbons, the written ribbons of every corner but the last, and the output. -/
theorem unfoldJunctions_mem_ports (e₀ aW yOut : ℕ) (ts : List SegTerm) : ∀ v ∈ unfoldJunctions e₀ aW yOut ts,
    ∀ q ∈ v.2, (∃ t ∈ ts, q.1 = t.yo) ∨ (∃ t ∈ ts.dropLast, q.1 = t.y) ∨ q.1 = yOut := by
  intro v hv q hq
  obtain ⟨i, t, hi, h⟩ := SymPlGH.Record.Direct.unfoldJunctions_ports e₀ aW yOut ts v hv
  rcases h q hq with e | ⟨lt, e⟩ | ⟨-, e⟩
  · exact Or.inl ⟨t, List.mem_of_getElem? hi, e⟩
  · refine Or.inr (Or.inl ⟨t, List.mem_of_getElem? (i := i) ?_, e⟩)
    simp only [List.getElem?_dropLast, show i < ts.length - 1 by omega, ↓reduceIte]
    exact hi
  · exact Or.inr (Or.inr e)

/-- **The replay facts after the writer** (Section 14): the new `Y` ribbons replay the labelled letters of `e₃`, which
reproduce its word `W`; the other ribbons of old letters keep their words and labelled letters; the new owners and
strips read old letters. -/
theorem ChordSegHyps.labelReplay (H : T.ChordSegHyps p legsX legsY IO Oold n U W e₀ aW t₁ rest)
    (rec : WiringWellFormed (p.wiring ++ contEvents n.e₃ W.length (segYs (t₁ :: rest))))
    (fY : ∀ y ∈ segYs (t₁ :: rest), replayRecord (startsLabelled p.strands) p.wiring y = [])
    {L : ℕ → LabelledWord} (lr : LabelReplay T p L) :
    LabelReplay T (p.afterMove (T.tag3WriteChordSeg legsX legsY IO Oold n e₀ aW t₁ rest p.1)
      (contEvents n.e₃ W.length (segYs (t₁ :: rest)))) (replayRecord L (contEvents n.e₃ W.length (segYs (t₁ :: rest))))
      := by
  have h := H.regionStep rec
  set Y := segYs (t₁ :: rest) with hY
  set E := contEvents n.e₃ W.length Y with hE
  obtain ⟨ww', wIO', we₁', we₃', wY', uNot⟩ := H.words
  obtain ⟨-, IBd, inI, bdName, -, -, -, uIO, uw⟩ := H.names
  obtain ⟨-, -, wc', wseg, wseg'⟩ := T.macroWord_tag3WriteChordSeg_new p.1 H.wf legsX legsY IO Oold n e₀ aW t₁
    rest H.o₁ H.last H.sub H.Oports H.freshSeg H.rxX H.ryY H.segNd
  have physLetter : ∀ sh : Bool, T.L.strand sh ∉ T.oldLetters := by
    intro sh
    cases sh
    · exact T.physicalLetters.1
    · exact T.physicalLetters.2.1
  have YNew : ∀ y ∈ Y, y ∉ p.1.ribbonNames := fun y hy => by
    obtain ⟨t, ht, rfl | rfl⟩ := segYs_names hy
    · exact (H.freshSeg t ht).2.2.1
    · exact (H.freshSeg t ht).2.2.2
  have e₃In : n.e₃ ∈ p.1.ribbonNames := bdName _ (by simp [chordSegBoundary])
  have e₃Y : n.e₃ ∉ Y := fun hy => YNew _ hy e₃In
  have oldE₃ : ∀ a ∈ macroWord p.1 n.e₃, a.1 ∈ T.oldLetters := by rw [H.we₃]; exact H.oldW
  have LE₃ : (L n.e₃).map Prod.fst = W := (lr.replays n.e₃ e₃In oldE₃).trans H.we₃
  have LY : ∀ y ∈ Y, L y = [] := fun y hy =>
    List.eq_nil_of_length_eq_zero (by rw [← lr.lengths y, fY y hy, List.length_nil])
  obtain ⟨r₁, r₂⟩ := replay_contEvents n.e₃ W.length Y L
    (le_of_eq (by rw [← List.length_map (f := Prod.fst), LE₃])) e₃Y H.ysNd LY
  -- the ribbons of old letters after the step
  have replays : ReplaysOn T.oldLetters
      (T.tag3WriteChordSeg legsX legsY IO Oold n e₀ aW t₁ rest p.1) (replayRecord L E) := by
    intro e he hold
    by_cases heY : e ∈ Y
    · rw [r₁ e heY, LE₃, wY' e heY]
    · rw [r₂ e heY]
      by_cases hf : e ∈ (chordSegFresh p.1 n IO aW (t₁ :: rest)).map Prod.fst
      · rw [chordSegFresh_fst] at hf
        simp only [chordUnfoldedInner, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with (rfl | hf) | rfl | hf
        · rw [ww', ← H.ww]
          exact lr.replays _ (inI _ (by simp [ChordNames.oldInner, ChordNames.colourSums]))
            (by rw [H.ww]; exact H.oldW)
        · rw [wIO' e hf]
          exact lr.replays e (inI _ (by simp [ChordNames.oldInner, hf])) (by rw [← wIO' e hf]; exact hold)
        · have cIn : n.c ∈ p.1.ribbonNames := inI _ (by
            rw [← H.last]; exact List.mem_append_left _ (segFinish_mem _ _ (List.cons_ne_nil _ _)))
          rw [wc']
          exact lr.replays _ cIn (by rw [← wc']; exact hold)
        · rcases unfoldInner_fields _ _ hf with ⟨t, ht, e' | e'⟩ | ⟨t, ht, e' | e'⟩
          · exfalso
            obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
            rw [e'] at hold
            change ∀ a ∈ macroWord (T.tag3WriteChordSeg legsX legsY IO Oold n e₀ aW t₁ rest p.1) t'.ℓ,
              a.1 ∈ T.oldLetters at hold
            rw [(wseg t' ht').1, (H.wts t' ht').1] at hold
            exact physLetter _ (hold _ (List.mem_singleton_self _))
          · obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
            exact absurd (e' ▸ (show t'.yo ∈ Y from
              List.mem_append_left _ (List.mem_map_of_mem (f := SegTerm.yo) ht'))) heY
          · rw [← List.map_dropLast] at ht
            obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
            rw [e']
            change (L t'.out).map Prod.fst =
              macroWord (T.tag3WriteChordSeg legsX legsY IO Oold n e₀ aW t₁ rest p.1) t'.out
            rw [(wseg' t' ht').1]
            have tIn : t'.out ∈ p.1.ribbonNames :=
              inI _ (List.mem_append_left _ (List.mem_map_of_mem (List.dropLast_subset _ ht')))
            rw [e'] at hold
            change ∀ a ∈ macroWord (T.tag3WriteChordSeg legsX legsY IO Oold n e₀ aW t₁ rest p.1) t'.out,
              a.1 ∈ T.oldLetters at hold
            rw [(wseg' t' ht').1] at hold
            exact lr.replays _ tIn hold
          · rw [← List.map_dropLast] at ht
            obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
            exact absurd (e' ▸ (show t'.y ∈ Y from
              List.mem_append_right _ (List.mem_map_of_mem (f := SegTerm.y) ht'))) heY
      · obtain ⟨heS, -, hw, -⟩ := h.kept_ribbon he hf
        have hw' : macroWord (T.tag3WriteChordSeg legsX legsY IO Oold n e₀ aW t₁ rest p.1) e = macroWord p.1 e :=
          hw
        rw [hw']
        exact lr.replays e heS (by rw [← hw']; exact hold)
  refine lr.step h replays (fun v hv recipe hr q hq a ha => ?_) (fun v hv sh legIn yIn yOut legOut hvs => ?_)
  · simp only [chordUnfolded, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with ((rfl | rfl) | hv) | rfl | hv
    · simp [copyNode] at hr
    · simp [copyNode] at hr
    · obtain ⟨v₀, hv₀, rfl⟩ := List.mem_map.mp hv
      obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
      change a ∈ macroWord (T.tag3WriteChordSeg legsX legsY IO Oold n e₀ aW t₁ rest p.1)
        (chordInteriorRename n q₀.1) at ha
      rw [(H.renamed_word v₀ hv₀ q₀ hq₀).1] at ha
      exact H.oldO v₀ hv₀ q₀ hq₀ a ha
    · simp [cornerNode] at hr
    · have hv' := (unfoldNodes_perm T e₀ aW n.a n.w n.c n.e₃ _).subset hv
      rcases List.mem_append.mp hv' with hv' | hv'
      · rcases List.mem_append.mp hv' with hv' | hv'
        · obtain ⟨l, hl⟩ := unfoldStrips_inl T _ _ v hv'
          rw [hl] at hr; cases hr
        · change a ∈ macroWord (T.tag3WriteChordSeg legsX legsY IO Oold n e₀ aW t₁ rest p.1) q.1 at ha
          rcases unfoldJunctions_mem_ports e₀ aW n.e₃ _ v hv' q hq with ⟨t, ht, e⟩ | ⟨t, ht, e⟩ | e
          · obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
            rw [e, show t'.xOut.yo = t'.yo from rfl, wY' _ (List.mem_append_left _
              (List.mem_map_of_mem (f := SegTerm.yo) ht'))] at ha
            exact H.oldW a ha
          · rw [← List.map_dropLast] at ht
            obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
            rw [e, show t'.xOut.y = t'.y from rfl, wY' _ (List.mem_append_right _
              (List.mem_map_of_mem (f := SegTerm.y) ht'))] at ha
            exact H.oldW a ha
          · rw [e, we₃'] at ha
            exact H.oldW a ha
      · obtain ⟨l, hl⟩ := unfoldCorners_inl T.L _ _ _ v hv'
        rw [hl] at hr; cases hr
  · simp only [chordUnfolded, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with ((rfl | rfl) | hv) | rfl | hv
    · exact absurd hvs (ne_stripNode_of_unflagged (by simp [copyNode]) _ _ _ _ _)
    · exact absurd hvs (ne_stripNode_of_unflagged (by simp [copyNode]) _ _ _ _ _)
    · exfalso
      obtain ⟨v₀, hv₀, rfl⟩ := List.mem_map.mp hv
      obtain ⟨a₀, y₀, y₀', c₀, e, -, -⟩ := renameNode_eq_stripNode hvs
      rcases H.kindsO v₀ hv₀ with ⟨recipe, hr⟩ | ⟨l, hl, el⟩
      · rw [e] at hr
        simp [stripNode] at hr
      · rw [e] at el
        simp only [stripNode, Sum.inl.injEq] at el
        exact T.strip_not_old sh (el ▸ hl)
    · exact absurd hvs (ne_stripNode_of_unflagged (by simp [cornerNode]) _ _ _ _ _)
    · obtain ⟨hy, t, ht, hy'⟩ := unfoldNodes_strip e₀ aW n.a n.w n.c n.e₃ _ v hv sh legIn yIn yOut legOut hvs
      have yOutY : yOut ∈ Y := by
        obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
        rw [hy']
        exact (show t'.yo ∈ Y from List.mem_append_left _ (List.mem_map_of_mem (f := SegTerm.yo) ht'))
      refine ⟨fun a ha => ?_, fun a ha => ?_⟩
      · change a ∈ macroWord (T.tag3WriteChordSeg legsX legsY IO Oold n e₀ aW t₁ rest p.1) yIn at ha
        rcases hy with rfl | ⟨t₀, ht₀, rfl⟩
        · rw [ww'] at ha
          exact H.oldW a ha
        · rw [← List.map_dropLast] at ht₀
          obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht₀
          rw [show t'.xOut.y = t'.y from rfl, wY' _ (List.mem_append_right _
            (List.mem_map_of_mem (f := SegTerm.y) ht'))] at ha
          exact H.oldW a ha
      · change a ∈ macroWord (T.tag3WriteChordSeg legsX legsY IO Oold n e₀ aW t₁ rest p.1) yOut at ha
        rw [wY' _ yOutY] at ha
        exact H.oldW a ha

/-- **The writer of a white bigon read as one chord carries the label invariants of a state**
(Theorem 14.10 and Lemma 14.23) on a state with its hypotheses, the new `Y` ribbons without labelled
letters, with the labelled letters
replayed along the continuations of `e₃`. -/
theorem ChordSegHyps.routeStep (H : T.ChordSegHyps p legsX legsY IO Oold n U W e₀ aW t₁ rest)
    (rec : WiringWellFormed (p.wiring ++ contEvents n.e₃ W.length (segYs (t₁ :: rest))))
    (fY : ∀ y ∈ segYs (t₁ :: rest), replayRecord (startsLabelled p.strands) p.wiring y = [])
    {L : ℕ → LabelledWord} (lr : LabelReplay T p L) :
    RouteStep T listOne tsrc p (p.afterMove (T.tag3WriteChordSeg legsX legsY IO Oold n e₀ aW t₁ rest p.1)
      (contEvents n.e₃ W.length (segYs (t₁ :: rest)))) (replayRecord L (contEvents n.e₃ W.length (segYs (t₁ :: rest))))
      := by
  obtain ⟨-, -, -, bdName, -⟩ := H.names
  have e₃In : n.e₃ ∈ p.1.ribbonNames := bdName _ (by simp [chordSegBoundary])
  have oldE₃ : ∀ a ∈ macroWord p.1 n.e₃, a.1 ∈ T.oldLetters := by rw [H.we₃]; exact H.oldW
  have lenE₃ : (replayRecord (startsLabelled p.strands) p.wiring n.e₃).length = W.length := by
    rw [lr.lens e₃In oldE₃, H.we₃]
  refine ⟨fun hs => ⟨H.ownerLabels listOne tsrc rec fY lenE₃ hs.2.2 hs.1, ?_, H.stripLabels rec fY lenE₃ hs.2.2⟩,
    H.labelReplay rec fY lr⟩
  exact (CarriesLabels.of_items ⟨H.regionStep rec, H.localJoins listOne tsrc, H.origins rec fY lenE₃,
    H.newNodeStarts listOne tsrc rec fY lenE₃ hs.2.2 lr, H.stripLabels rec fY lenE₃⟩).1 hs.2.1

end Joins

end ReplayTable

end SymPlGH.Record.Direct
