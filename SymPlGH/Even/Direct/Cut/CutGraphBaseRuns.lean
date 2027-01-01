module

public import SymPlGH.Even.Direct.Cut.CutGraphBase

/-!
# The runs of a starting node read the values of its exposed ends

See Section 12.

At a terminal state the member of every run of an owner is, at every value of the variables and the frames, the value
of the target end of its port position (`member_owner_terminal`): a run carries the decoration of its segment (the
frame of an entering run, the unit at a read start), the decorations of the port segments are the members the recipe
threads (`thread_terminal`), and these are the values of the target ends (`memOut_flow`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

namespace CutGraph

section Terminal

variable {L : ExactFieldPresentation} {R : RecordDatum L}
  {NT : NodeTables R.signature} {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool}
  {p : MacroState}

/-- **The member of a run is the decoration of its segment** (Lemma 14.34): the frame of an entering run, the unit at a
read start. -/
theorem member_eq_memOf {i m j : ℕ} {q : ℕ × Bool} {s : ℕ × Bool × Bool × ℕ}
    (hports : (p.1.2.2.flatMap Prod.snd).Nodup) (hi : i < p.1.2.2.length)
    (hq : (vertexAt p i).2[m]? = some q) (hs : ((termDeco NT listOne tsrc rail p).portSegs p q)[j]? = some s) :
    ((nodePortsDeco (termDeco NT listOne tsrc rail p).addrOf (termDeco NT listOne tsrc rail p).segsAt
        (termDeco NT listOne tsrc rail p).memOf ((termDeco NT listOne tsrc rail p).resetFlags NT) p
        (vertexAt p i)).getD m []).getD j .one =
      (termDeco NT listOne tsrc rail p).memOf p (vertexAt p i) s := by
  set Dd := termDeco NT listOne tsrc rail p with hDd
  have hvm := vertexAt_mem p hi
  rw [show nodePortsDeco Dd.addrOf Dd.segsAt Dd.memOf (Dd.resetFlags NT) p (vertexAt p i) =
      enterFrames (portSegsAt (Dd.segsAt p) (Dd.addrOf p)) (Dd.resetFlags NT p) 0 (vertexAt p i).2
        (runsDeco (Dd.segsAt p) (Dd.addrOf p) (Dd.memOf p (vertexAt p i)) (vertexAt p i).2) from rfl,
    enterFrames_getD _ _ 0 _ _ m q j s (forall₂_runsDeco _ _ _ _) hq hs]
  have hjs : j < (Dd.portSegs p q).length := (List.getElem?_eq_some_iff.mp hs).1
  cases hd : s.2.2.1
  · simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hrd : (Dd.resetFlags NT p q).getD j false = true
    · simp only [hrd, ↓reduceIte]
      have hrun : Dd.resetRun NT p q j := ((Dd.resetFlags_getD NT p q j).mp hrd).2
      exact (derivedDeco_readStart NT _ p (vertexAt p i) hvm m q j s hq hs hd hrun).symm
    · simp only [hrd, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      have hnr : ¬ Dd.resetRun NT p q j := fun h => hrd ((Dd.resetFlags_getD NT p q j).mpr ⟨hjs, h⟩)
      exact (derivedDeco_enter NT _ p (derivedDeco_portsNodup NT _ p hports) (vertexAt p i) hvm m q j s hq hs hd
        hnr).symm
  · simp only [↓reduceIte]
    exact runsDeco_getD _ _ _ hq hs

/-- **The member of every run of an owner is the value of the target end of its port position**
(Section 12), at every value of the variables and the frames. -/
theorem member_owner_terminal (hF : SegFacts listOne tsrc p) (X : CompressedExpansion R.signature)
    (carries : Fin R.signature.coupons → Bool) {transportLabel : ℕ} {coreOf : ℕ → Option CoreKind} {chartL : ℕ → Bool}
    (hC : CouponFacts listOne X NT carries transportLabel coreOf chartL p)
    (hOnce : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → r.TablesOnce p.1.1 listOne tsrc)
    (hports : (p.1.2.2.flatMap Prod.snd).Nodup) {i : ℕ} (hi : i < p.1.2.2.length) {r : Recipe}
    (hr : (vertexAt p i).1 = .inr r) {m j : ℕ} (hm : m < (vertexAt p i).2.length) (hj : j < portLen p (portOf p i m))
    (hK : portOffset p i m + j < (Expr.tgtEnds p.1.1 r).length) :
    ∀ {G : Type} [Group G] (leaf fr : ℕ → G), (((nodePortsDeco (termDeco NT listOne tsrc rail p).addrOf
        (termDeco NT listOne tsrc rail p).segsAt (termDeco NT listOne tsrc rail p).memOf
        ((termDeco NT listOne tsrc rail p).resetFlags NT) p (vertexAt p i)).getD m []).getD j .one).eval leaf fr =
      (ownerVal listOne tsrc rail NT ((termDeco NT listOne tsrc rail p).words p)
        ((termDeco NT listOne tsrc rail p).raOf p) ((termDeco NT listOne tsrc rail p).cutsAt p)
        ((termDeco NT listOne tsrc rail p).segsAt p) p (anchorValue listOne tsrc rail NT p (vertexAt p i) r)
        (vertexAt p i) r (Expr.tgtEnds p.1.1 r)[portOffset p i m + j]).eval leaf fr := by
  set Dd := termDeco NT listOne tsrc rail p with hDd
  have hvm := vertexAt_mem p hi
  have hq : (vertexAt p i).2[m]? = some (portOf p i m) := by rw [List.getElem?_eq_getElem hm, portOf_eq p hm]
  have hlenq : (Dd.portSegs p (portOf p i m)).length = portLen p (portOf p i m) :=
    length_portSegs_terminal' hF (port_mem_ribbons hF hi hm)
  obtain ⟨s, hs⟩ : ∃ s, (Dd.portSegs p (portOf p i m))[j]? = some s :=
    ⟨_, List.getElem?_eq_getElem (by rw [hlenq]; exact hj)⟩
  rw [member_eq_memOf hports hi hq hs]
  -- the index of the segment among the port segments of the node
  have hidx := getElem?_flatMap_runIndex (Dd.portSegs p) (vertexAt p i).2 m j (portOf p i m) hq hs
  rw [sum_portSegs_terminal hF hi m] at hidx
  -- the members threaded to the ports are the decorations of the port segments
  have hth := thread_terminal (rail := rail) hF X carries hC hOnce hports (vertexAt p i) hvm r hr
  simp only [cwDecoOf, cvDecoOf, hr] at hth
  -- the members threaded to the target are the values of the target ends
  have hnd := owner_nodup hF hvm hr
  have hTy : r.Typed p.1.1 := (hF.words _ hvm r hr).1
  obtain ⟨hLT, hSrc, -⟩ := ownerLab_spec hF hvm hr
  have hsrc0 : r.srcPos p.1.1 = [] := by
    have h := congrArg List.length hSrc
    rw [Expr.lblSrc_eq p.1.1 listOne tsrc _ r hLT] at h
    simp only [List.length_map, List.length_nil] at h
    exact List.eq_nil_of_length_eq_zero h
  obtain ⟨hl, hfl⟩ := memOut_flow NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) (Dd.memOf p (vertexAt p i))
    _ _ p.1.1 (ownerVal listOne tsrc rail NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) p
      (anchorValue listOne tsrc rail NT p (vertexAt p i) r) (vertexAt p i) r) r 0 0 [] hTy
    (fun a ha => by rw [segsAt_terminal (rail := rail) hF hvm hr ha, List.length_map, Expr.length_posWord])
    (creatorsAt_self NT _ _ _ _ _ r) (flowLaws_terminal hF X carries hC hvm hr (hOnce _ hvm r hr))
    (by simp [hsrc0]) (by simp [hsrc0])
  have hKt : portOffset p i m + j < (r.tgtPos p.1.1).length := by simpa [Expr.tgtEnds] using hK
  intro G _ leaf fr
  have h1 := congrArg (fun l => l[portOffset p i m + j]?) (hth leaf fr)
  simp only [List.getElem?_map] at h1
  have hidx' : ((vertexAt p i).2.flatMap ((derivedDeco NT fun _ => terminalDatum listOne tsrc rail NT p).portSegs
      p))[portOffset p i m + j]? = some s := hidx
  have hlt : portOffset p i m + j < (memOut NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p)
      (cwAt NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) (Dd.memOf p (vertexAt p i)) r 0)
      (cvAt NT (Dd.words p) (Dd.raOf p) (Dd.cutsAt p) (Dd.segsAt p) (Dd.memOf p (vertexAt p i)) r 0)
      r 0 0 []).length := by rw [hl]; exact hKt
  rw [hidx', List.getElem?_eq_getElem hlt] at h1
  simp only [Option.map_some, Option.some.injEq] at h1
  rw [← h1, ← List.getD_eq_getElem _ AccTerm.one hlt, hfl _ hKt _ leaf fr,
    List.getD_eq_getElem _ _ hK]

variable {K : Type} [Field K] [StarRing K] (X : CompressedExpansion R.signature) (T : ReplayTable K)
  (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) {G : Type} [Group G]
  (leaf : ℕ → G) (Zf : List (ℕ × Bool) × NodeC R → ℕ → ℕ → G)

/-- **The runs of a starting node read the values at its exposed ends** (Section 12): at a coupon node by the
definition of the values, at an owner because the member of a run is the value of the target end there. -/
theorem ports_nodeAt (hF : SegFacts listOne tsrc p) (hopp : p.1.OppositeEnds) (carries : Fin R.signature.coupons → Bool)
    {chartL : ℕ → Bool} (hC : CouponFacts listOne X NT carries transportLabel coreOf chartL p)
    (hOnce : ∀ v ∈ p.1.2.2, ∀ r, v.1 = .inr r → r.TablesOnce p.1.1 listOne tsrc)
    (hports : (p.1.2.2.flatMap Prod.snd).Nodup) {i : ℕ} (hi : i < p.1.2.2.length) :
    ∀ m < (vertexAt p i).2.length, ∀ j < portLen p (portOf p i m),
      (((nodePortsDeco (termDeco NT listOne tsrc rail p).addrOf (termDeco NT listOne tsrc rail p).segsAt
          (termDeco NT listOne tsrc rail p).memOf ((termDeco NT listOne tsrc rail p).resetFlags NT) p
          (vertexAt p i)).getD m []).getD j .one).eval
        (lo leaf (varOffset X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p i))
        (fun f => Zf (nodeAt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p i)
          (varOffset X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p i)
          (f + frameBase NT (termDeco NT listOne tsrc rail p) p i)) =
        (wOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p leaf Zf
          (exposedEnd p i m j)).2.2 := by
  intro m hm j hj
  have hPF := portFacts_terminal hF hopp hports hOnce
  rcases hv : (vertexAt p i).1 with l | r
  · rw [exposedEnd_inl hv]
    rfl
  · obtain ⟨hK, hexp⟩ := exposedEnd_owner hPF hi hv hm hj
    rw [hexp]
    have hmem : (Expr.tgtEnds p.1.1 r)[portOffset p i m + j] ∈ Expr.tgtEnds p.1.1 r := List.getElem_mem hK
    have hown : ownerOf p (Expr.tgtEnds p.1.1 r)[portOffset p i m + j].1.1 = some (i, r) :=
      ownerOf_vertex hPF.addrs hi hv (Expr.addr_of_mem_positions p.1.1 (Expr.mem_positions_of_tgtEnds p.1.1 hmem))
    simp only [wOf, memberAt, hown, Prod.mk.eta]
    exact member_owner_terminal hF X carries hC hOnce hports hi hv hm hj hK _ _

end Terminal

end CutGraph

end SymPlGH.Record.Direct
