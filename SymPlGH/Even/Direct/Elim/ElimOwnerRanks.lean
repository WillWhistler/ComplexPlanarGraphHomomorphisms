module

public import SymPlGH.Even.Direct.Elim.ElimOwnerAnchorRuns
public import SymPlGH.Even.Direct.Cut.CutGraphTerminal
public import SymPlGH.Even.Direct.OwnerLive

/-!
# The entering run anchoring a leaving run has the smaller rank

Lemmas 14.34 and 14.35 (an entering end reads the frame of its run and a leaving end reads the group term computed by
that node; the rank counts the passages of a strand through owners).

At a terminal state, a run of an owner leaving it whose cut strand is anchored at the target end of an entering run that
is no reset read reads the frame of that run in its member (`frames_leaving_sup`): the anchor value there is the frame
of the run. When the frames of the leaving members are entering runs of smaller rank (`SegsPassage_frames`), the
entering run has the smaller rank (`rank_lt_of_anchor_terminal`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

namespace CutGraph

variable {L : ExactFieldPresentation} {R : RecordDatum L}
  {NT : NodeTables R.signature} {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool}
  {p : MacroState}

/-- **The target ends of an owner are as many as the segments of its ports** at a terminal state. -/
theorem length_tgtEnds_terminal (hF : SegFacts listOne tsrc p) (X : CompressedExpansion R.signature)
    (carries : Fin R.signature.coupons → Bool) {transportLabel : ℕ} {coreOf : ℕ → Option CoreKind}
    {chartL : ℕ → Bool} (hC : CouponFacts listOne X NT carries transportLabel coreOf chartL p) {v : MacroVertex}
    (hv : v ∈ p.1.2.2) {r : Recipe} (hr : v.1 = .inr r) :
    (Expr.tgtEnds p.1.1 r).length = (v.2.flatMap ((termDeco NT listOne tsrc rail p).portSegs p)).length := by
  have hkeys : (r.segTgt ((termDeco NT listOne tsrc rail p).segsAt p) ((termDeco NT listOne tsrc rail p).raOf p)).map
      segKey = (v.2.flatMap ((termDeco NT listOne tsrc rail p).portSegs p)).map segKey :=
    (ownerSegs_terminal hF (rkTerminal listOne tsrc p) (terminalMem listOne tsrc rail NT p)
    (circleCuts listOne tsrc rail p) X NT carries hC (fun _ hc => lt_of_mem_circleCuts _ _ _ hc) v hv r hr).2.2
  rw [segTgt_eq_map p.1.1 ((termDeco NT listOne tsrc rail p).segsAt p) ((termDeco NT listOne tsrc rail p).raOf p) _ r
    fun a ha => segsAt_terminal (rail := rail) (NT := NT) hF hv hr ha] at hkeys
  have hlen := congrArg List.length hkeys
  simp only [List.length_map] at hlen
  simpa [Expr.tgtEnds] using hlen

variable {X' : CompressedExpansion R.signature} {carries : Fin R.signature.coupons → Bool} {transportLabel : ℕ}
  {coreOf : ℕ → Option CoreKind} {chartL : ℕ → Bool}

/-- **The entering run anchoring a leaving run of an owner has the smaller rank** (Section 12): at a terminal
state whose leaving members have frames of entering runs of smaller rank, a leaving run whose cut strand is anchored
at the target end of an entering run that is no reset read. -/
theorem rank_lt_of_anchor_terminal (hF : SegFacts listOne tsrc p)
    (hC : CouponFacts listOne X' NT carries transportLabel coreOf chartL p)
    (hports : (p.1.2.2.flatMap Prod.snd).Nodup)
    (hpass : (termDeco NT listOne tsrc rail p).SegsPassage_frames p) {v : MacroVertex} (hv : v ∈ p.1.2.2)
    {r : Recipe} (hr : v.1 = .inr r) {k i k' i' : ℕ} (hk : k < v.2.length)
    (hi : i < ((termDeco NT listOne tsrc rail p).portSegs p v.2[k]).length) (hk' : k' < v.2.length)
    (hi' : i' < ((termDeco NT listOne tsrc rail p).portSegs p v.2[k']).length)
    (hlv : ((termDeco NT listOne tsrc rail p).portSegs p v.2[k])[i].2.2.1 = true)
    (hen : ((termDeco NT listOne tsrc rail p).portSegs p v.2[k'])[i'].2.2.1 = false)
    (hrs : ((termDeco NT listOne tsrc rail p).resetFlags NT p v.2[k']).getD i' false = false)
    (ha : ownerAnchor p.1.1 listOne tsrc rail (ownerLab listOne tsrc p v) r
        (runEnd ((termDeco NT listOne tsrc rail p).addrOf p) ((termDeco NT listOne tsrc rail p).segsAt p) p.1.1 r
          v.2 k i) =
      runEnd ((termDeco NT listOne tsrc rail p).addrOf p) ((termDeco NT listOne tsrc rail p).segsAt p) p.1.1 r
        v.2 k' i') :
    (termDeco NT listOne tsrc rail p).rrOf p v.2[k'] i' < (termDeco NT listOne tsrc rail p).rrOf p v.2[k] i := by
  set Dd := termDeco NT listOne tsrc rail p with hDd
  have hq : v.2[k]? = some v.2[k] := List.getElem?_eq_getElem hk
  have hq' : v.2[k']? = some v.2[k'] := List.getElem?_eq_getElem hk'
  have hs : (Dd.portSegs p v.2[k])[i]? = some (Dd.portSegs p v.2[k])[i] := List.getElem?_eq_getElem hi
  have hsumL : ∀ m, ((v.2.take m).flatMap (portSegsAt (Dd.segsAt p) (Dd.addrOf p))).length =
      ((v.2.take m).map fun a => (Dd.portSegs p a).length).sum := fun m => by simp [List.length_flatMap]
  -- the anchor is the target end of the entering run
  set a := runEnd (Dd.addrOf p) (Dd.segsAt p) p.1.1 r v.2 k' i' with hadef
  set K := ((v.2.take k').map fun a => (Dd.portSegs p a).length).sum + i' with hK
  have hlenT := length_tgtEnds_terminal (rail := rail) hF X' carries hC hv hr
  have hKlt : K < (Expr.tgtEnds p.1.1 r).length := by
    have hsplit : v.2.flatMap (Dd.portSegs p) = (v.2.take k').flatMap (Dd.portSegs p) ++
        (Dd.portSegs p v.2[k'] ++ (v.2.drop (k' + 1)).flatMap (Dd.portSegs p)) := by
      conv_lhs => rw [← List.take_append_drop k' v.2, List.drop_eq_getElem_cons hk', List.flatMap_append,
        List.flatMap_cons]
    rw [hlenT, hK, hsplit]
    simp only [List.length_append, List.length_flatMap]
    omega
  have haK : a = (Expr.tgtEnds p.1.1 r)[K] := by
    rw [hadef]
    unfold runEnd
    rw [hsumL k', List.getD_eq_getElem _ _ hKlt]
  have hamem : a ∈ Expr.tgtEnds p.1.1 r := by rw [haK]; exact List.getElem_mem hKlt
  have hidx : (Expr.tgtEnds p.1.1 r).idxOf a = K := by
    rw [haK]
    exact (Expr.tgtEnds_nodup p.1.1 r (owner_nodup hF hv hr)).idxOf_getElem _ hKlt
  -- the strand enters at the anchor
  obtain ⟨n, hn, hvn⟩ := List.getElem_of_mem hv
  have hvert : vertexAt p n = v := (vertexAt_eq p hn).trans hvn
  have hk'n : k' < (vertexAt p n).2.length := by rw [hvert]; exact hk'
  have hportk : portOf p n k' = v.2[k'] := by
    rw [portOf_eq p hk'n]
    simp only [hvert]
  have hrib := port_mem_ribbons hF hn hk'n
  have hlenP : (Dd.portSegs p (portOf p n k')).length = portLen p (portOf p n k') :=
    length_portSegs_terminal' hF hrib
  have hoff : portOffset p n k' = ((v.2.take k').map fun a => (Dd.portSegs p a).length).sum := by
    rw [← sum_portSegs_terminal (rail := rail) (NT := NT) hF hn k', hvert]
  have hout := outOwner_terminal (rail := rail) hF hC hn (r := r) (by rw [hvert]; exact hr) hk'n
    (i := i') (by rw [← hlenP, hportk]; exact hi') (by rw [hoff]; exact hKlt)
  rw [leavesAt_of_unit Dd p (len_portSegs_terminal _) (by rw [hportk]; exact hi'), hportk,
    List.getD_eq_getElem _ _ hi', hen] at hout
  simp only [hvert, hoff] at hout
  have hout' : Expr.endOut (ownerLab listOne tsrc p v) a = false := by rw [haK]; exact hout
  -- the anchor value is the frame of the entering run
  have hrp : resetPlace listOne tsrc rail NT p v K = false := by
    rw [hK, resetPlace_run NT hq' hi']
    exact hrs
  have hav : anchorValue listOne tsrc rail NT p v r a = .frame K := by
    unfold anchorValue
    simp only [hamem, hout', and_self, ↓reduceIte, hidx, hrp, Bool.false_eq_true]
  have hfr := frames_leaving_sup (rail := rail) hF hC hports hv hr hq hs hlv K (by
    have he : (Expr.tgtEnds p.1.1 r).getD (((v.2.take k).map fun a => (Dd.portSegs p a).length).sum + i)
        ((0, 0), false) = runEnd (Dd.addrOf p) (Dd.segsAt p) p.1.1 r v.2 k i := by
      unfold runEnd
      rw [hsumL k]
    rw [he]
    show K ∈ (anchorValue listOne tsrc rail NT p v r
      (ownerAnchor p.1.1 listOne tsrc rail (ownerLab listOne tsrc p v) r
        (runEnd (Dd.addrOf p) (Dd.segsAt p) p.1.1 r v.2 k i))).frames
    rw [ha, hav]
    exact List.mem_singleton_self _)
  -- the frames of the leaving member are entering runs of smaller rank
  obtain ⟨k'', q'', i'', hq'', hi'', hj, -, hrr⟩ := hpass v hv k v.2[k] hq i _ hs hlv K hfr
  have hseg : ∀ a, (Dd.segsOf p a).length = (Dd.segsAt p (Dd.addrOf p a)).length := fun a => by
    simp [ReplayDeco.segsOf, segPairs]
  have hK' : K = SymPlGH.Record.Direct.runIndex (Dd.segsOf p) v.2 k' i' := by
    rw [hK]
    unfold SymPlGH.Record.Direct.runIndex
    congr 1
    refine congrArg List.sum (List.map_congr_left fun a _ => ?_)
    rw [hseg]
    exact length_portSegsAt _ _ a
  have hi'q : i' < (Dd.segsOf p v.2[k'].1).length := by
    rw [hseg, ← length_portSegsAt]
    exact hi'
  obtain ⟨rfl, rfl⟩ := SymPlGH.Record.Direct.runIndex_injective (Dd.segsOf p) v.2 hq'' hi'' hq' hi'q
    (hj.symm.trans hK')
  rw [hq''] at hq'
  obtain rfl := Option.some.inj hq'
  exact hrr

end CutGraph

end SymPlGH.Record.Direct
