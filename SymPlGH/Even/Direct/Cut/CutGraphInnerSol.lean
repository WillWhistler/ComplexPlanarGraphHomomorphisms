module

public import SymPlGH.Even.Direct.Cut.CutGraphCapKeys

/-!
# The values read off the starting nodes solve the equations inside the owners

See Section 12.

At every assignment of frames, the values read off the starting nodes of a terminal state (`wOf`) solve the equations of
the cut graph inside the owners and at the starting ends (`innerSol_wOf`): the value of a cut strand is one on the two
ends of a letter that is not cut (`ownerVal_letter`); across a join of a recipe it is multiplied by the factor of the
join (`ownerVal_join`), whose letter is equal or dual as the end bits differ or agree, the keys of joined letters
being equal up to the orientation (`letterKey_of_joins`); and at a starting end it is the unit: the anchor value off
the unread entering target ends at an owner, the decoration of a leaving run or the unit of a read run at a coupon node.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

namespace CutGraph

/-- A number below the sum of a list is a place inside one of its entries. -/
theorem exists_place_of_lt_sum : ∀ (Ls : List ℕ) {n : ℕ}, n < Ls.sum →
    ∃ k, ∃ hk : k < Ls.length, ∃ j < Ls[k], n = (Ls.take k).sum + j
  | [], _, h => absurd h (by simp)
  | a :: Ls, n, h => by
      by_cases hn : n < a
      · exact ⟨0, by simp, n, by simpa using hn, by simp⟩
      · obtain ⟨k, hk, j, hj, e⟩ := exists_place_of_lt_sum Ls (n := n - a) (by simp at h; omega)
        refine ⟨k + 1, by simp; omega, j, by simpa using hj, ?_⟩
        simp only [List.take_succ_cons, List.sum_cons]
        omega

section Inner

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K)
  (carries : Fin R.signature.coupons → Bool) (tableSrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (stripL : ℕ → Bool)
  (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (chartL listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool) (p : MacroState) {G : Type} [Group G] (leaf : ℕ → G)

/-- **The equations of the cut graph inside the owners and at the starting ends** (Lemma 14.34), for a value function:
equal values on the two ends of an uncut letter, the factor of the join across a join of a recipe, the starting value
at a starting end. -/
structure InnerSol (w : CEnd → CutValG G) : Prop where
  letter : ∀ e ∈ endsOf (fun _ => false) p, ∀ e', aPartner listOne tsrc rail p e = some e' → w e' = w e
  join : ∀ (x : ℕ × ℕ) (b : Bool) (i : ℕ) (r : Recipe), ownerOf p x.1 = some (i, r) → ∀ e'',
    Expr.joinPartner p.1.1 listOne tsrc r (x, b) = some e'' →
      w (.own e''.1 e''.2) = (if endBit (.own x b) == endBit (.own e''.1 e''.2) then dualLetter (w (.own x b)).1
        else (w (.own x b)).1, (w (.own x b)).2.1,
        (joinWeight X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p
          (.own x b)).eval leaf (fun _ => 1) * (w (.own x b)).2.2)
  start : ∀ e ∈ endsOf (fun _ => false) p, CutStart NT (termDeco NT listOne tsrc rail p) rail listOne tsrc p e →
    w e = startValue (termDeco NT listOne tsrc rail p) p e

variable (Zf : List (ℕ × Bool) × NodeC R → ℕ → ℕ → G)

/-- The member at an owned word is read from its owner recipe. -/
theorem memberAt_own {x : ℕ × ℕ} {b : Bool} {i : ℕ} {r : Recipe} (hown : ownerOf p x.1 = some (i, r)) :
    memberAt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p leaf Zf
        (.own x b) =
      (ownerVal listOne tsrc rail NT ((termDeco NT listOne tsrc rail p).words p)
        ((termDeco NT listOne tsrc rail p).raOf p) ((termDeco NT listOne tsrc rail p).cutsAt p)
        ((termDeco NT listOne tsrc rail p).segsAt p) p (anchorValue listOne tsrc rail NT p (vertexAt p i) r)
        (vertexAt p i) r (x, b)).eval
        (lo leaf (varOffset X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p i))
        (zLoc X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p Zf i) := by
  simp only [memberAt, hown]

/-- **The letters of two joined ends of an owner are equal or dual as their end bits differ or agree**, with one
start. -/
theorem endLetter_join
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p)
    {v : MacroVertex} (hv : v ∈ p.1.2.2) {r : Recipe} (hr : v.1 = .inr r) {x : ℕ × ℕ} {b : Bool}
    {e'' : (ℕ × ℕ) × Bool} (hj : Expr.joinPartner p.1.1 listOne tsrc r (x, b) = some e'') :
    (endLetter (termDeco NT listOne tsrc rail p) p (.own e''.1 e''.2)).1 =
        (if b == e''.2 then dualLetter (endLetter (termDeco NT listOne tsrc rail p) p (.own x b)).1
          else (endLetter (termDeco NT listOne tsrc rail p) p (.own x b)).1) ∧
      (endLetter (termDeco NT listOne tsrc rail p) p (.own e''.1 e''.2)).2.1 =
        (endLetter (termDeco NT listOne tsrc rail p) p (.own x b)).2.1 := by
  obtain ⟨hxpos, hypos⟩ := Expr.joinPartner_mem p.1.1 listOne tsrc r hj
  obtain ⟨φ, hJ, hbit⟩ := Expr.joinPartner_joins p.1.1 listOne tsrc r hj
  obtain ⟨hσx, hx⟩ := endLetter_own_terminal X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc
    rail p hB hv hr hxpos b
  obtain ⟨hσy, hy⟩ := endLetter_own_terminal X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc
    rail p hB hv hr hypos e''.2
  obtain ⟨ly, hly⟩ := hB.laws.oneLetter v hv r hr e''.1.1 (Expr.addr_of_mem_positions p.1.1 hypos) _ hσy
  obtain ⟨lx, hlx⟩ := hB.laws.oneLetter v hv r hr x.1 (Expr.addr_of_mem_positions p.1.1 hxpos) _ hσx
  have hφ : φ = (b == e''.2) := by
    rw [hbit]
    cases b <;> cases φ <;> rfl
  rw [hx, hy, ← hφ]
  -- the keys of the two letters, equal up to the orientation
  have hkey : letterKey listOne tsrc p v r x = if φ then ((letterKey listOne tsrc p v r e''.1).1,
      !(letterKey listOne tsrc p v r e''.1).2.1, !(letterKey listOne tsrc p v r e''.1).2.2)
      else letterKey listOne tsrc p v r e''.1 := by
    rcases hJ with hJ | hJ
    · exact letterKey_of_joins hB.segs hv hr hJ
    · have h := letterKey_of_joins hB.segs hv hr hJ
      cases φ
      · simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
        exact h.symm
      · simp only [↓reduceIte] at h ⊢
        rw [h]
        simp
  cases φ
  · simp only [Bool.false_eq_true, ↓reduceIte] at hkey ⊢
    have hd : orientedLetter ((termDeco NT listOne tsrc rail p).prog p)
        ((letterKey listOne tsrc p v r x).1, (letterKey listOne tsrc p v r x).2.1,
          (letterKey listOne tsrc p v r x).2.2, rkTerminal listOne tsrc p x.1 x.2) =
        orientedLetter ((termDeco NT listOne tsrc rail p).prog p)
          ((letterKey listOne tsrc p v r e''.1).1, (letterKey listOne tsrc p v r e''.1).2.1,
            (letterKey listOne tsrc p v r e''.1).2.2, rkTerminal listOne tsrc p e''.1.1 e''.1.2) :=
      orientedLetter_congr _ (by simp only [segKey, hkey])
    rw [hd]
    exact ⟨rfl, rfl⟩
  · simp only [↓reduceIte] at hkey ⊢
    have hd : orientedLetter ((termDeco NT listOne tsrc rail p).prog p)
        ((letterKey listOne tsrc p v r x).1, (letterKey listOne tsrc p v r x).2.1,
          (letterKey listOne tsrc p v r x).2.2, rkTerminal listOne tsrc p x.1 x.2) =
        orientedLetter ((termDeco NT listOne tsrc rail p).prog p)
          (dualSeg ((letterKey listOne tsrc p v r e''.1).1, (letterKey listOne tsrc p v r e''.1).2.1,
            (letterKey listOne tsrc p v r e''.1).2.2, rkTerminal listOne tsrc p e''.1.1 e''.1.2)) :=
      orientedLetter_congr _ (by simp [segKey, dualSeg, hkey])
    rw [hd, orientedLetter_dualSeg _ hly]
    simp [dualLetter]

/-- **At every assignment of frames the values read off the starting nodes solve the equations of the cut graph
inside the owners and at the starting ends** (Section 12). -/
theorem innerSol_wOf (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p) :
    InnerSol X NT T hpos transportLabel coreOf listOne tsrc rail p leaf
      (wOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p leaf Zf) := by
  have hF := hB.segs
  refine ⟨?_, ?_, ?_⟩
  · -- the two ends of an uncut letter
    intro e _ e' h
    cases e with
    | term _ _ _ => simp [aPartner] at h
    | own x b =>
        rcases hown : ownerOf p x.1 with _ | ⟨i, r⟩
        · simp [aPartner, hown] at h
        · simp only [aPartner, hown] at h
          split_ifs at h with hc
          obtain rfl := Option.some.inj h
          obtain ⟨hi, hr, -⟩ := ownerOf_spec hown
          have hvm := vertexAt_mem p hi
          have hl := ownerVal_letter (NT := NT) (ws := (termDeco NT listOne tsrc rail p).words p)
            (ra := (termDeco NT listOne tsrc rail p).raOf p) (cutsAt := (termDeco NT listOne tsrc rail p).cutsAt p)
            (segs := (termDeco NT listOne tsrc rail p).segsAt p) (rail := rail) hF hvm hr (hB.once _ hvm r hr)
            (anchorValue listOne tsrc rail NT p (vertexAt p i) r) hc (!b) b
          simp only [wOf]
          refine Prod.ext rfl (Prod.ext rfl ?_)
          show memberAt X NT T _ hpos transportLabel coreOf rail listOne tsrc p leaf Zf (.own x (!b)) =
            memberAt X NT T _ hpos transportLabel coreOf rail listOne tsrc p leaf Zf (.own x b)
          rw [memberAt_own X NT T hpos transportLabel coreOf listOne tsrc rail p leaf Zf hown,
            memberAt_own X NT T hpos transportLabel coreOf listOne tsrc rail p leaf Zf hown]
          exact hl _ _ _
  · -- a join of a recipe
    intro x b i r hown e'' hj
    obtain ⟨hi, hr, -⟩ := ownerOf_spec hown
    have hvm := vertexAt_mem p hi
    obtain ⟨-, hypos⟩ := Expr.joinPartner_mem p.1.1 listOne tsrc r hj
    have hown' : ownerOf p e''.1.1 = some (i, r) :=
      ownerOf_vertex hF.nodup hi hr (Expr.addr_of_mem_positions p.1.1 hypos)
    obtain ⟨hlet, hlab⟩ := endLetter_join X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc
      rail p hB hvm hr hj
    have hJ := ownerVal_join (NT := NT) (ws := (termDeco NT listOne tsrc rail p).words p)
      (ra := (termDeco NT listOne tsrc rail p).raOf p) (cutsAt := (termDeco NT listOne tsrc rail p).cutsAt p)
      (segs := (termDeco NT listOne tsrc rail p).segsAt p) (rail := rail) hF hvm hr (hB.once _ hvm r hr)
      (anchorValue listOne tsrc rail NT p (vertexAt p i) r) hj
    have hfr := frames_joinFactor NT ((termDeco NT listOne tsrc rail p).words p)
      ((termDeco NT listOne tsrc rail p).raOf p) ((termDeco NT listOne tsrc rail p).cutsAt p)
      ((termDeco NT listOne tsrc rail p).segsAt p) p.1.1 listOne tsrc r 0 (x, b)
    have hw : joinWeight X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p
        (.own x b) = AccTerm.shift (varOffset X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf
          rail p i)
          (joinFactor NT ((termDeco NT listOne tsrc rail p).words p) ((termDeco NT listOne tsrc rail p).raOf p)
            ((termDeco NT listOne tsrc rail p).cutsAt p) ((termDeco NT listOne tsrc rail p).segsAt p) p.1.1 listOne
            tsrc r 0 (x, b)) := by
      simp only [joinWeight, hown, hj, Option.isSome_some, ↓reduceIte, ownerFac, Bool.false_eq_true]
    simp only [wOf]
    refine Prod.ext ?_ (Prod.ext hlab ?_)
    · exact hlet
    · show memberAt X NT T _ hpos transportLabel coreOf rail listOne tsrc p leaf Zf (.own e''.1 e''.2) =
        (joinWeight X NT T _ hpos transportLabel coreOf rail listOne tsrc p (.own x b)).eval leaf (fun _ => 1) *
          memberAt X NT T _ hpos transportLabel coreOf rail listOne tsrc p leaf Zf (.own x b)
      rw [memberAt_own X NT T hpos transportLabel coreOf listOne tsrc rail p leaf Zf hown',
        memberAt_own X NT T hpos transportLabel coreOf listOne tsrc rail p leaf Zf hown, hw, AccTerm.eval_shift]
      have e1 := hJ _ (lo leaf (varOffset X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p i))
        (zLoc X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p Zf i)
      simp only [AccTerm.eval] at e1
      rw [e1, AccTerm.eval_congr_frames _ _ fun j hj => by simp [hfr] at hj]
  · -- the starting ends
    intro e he hs
    simp only [wOf, startValue]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    show memberAt X NT T _ hpos transportLabel coreOf rail listOne tsrc p leaf Zf e = 1
    cases e with
    | term v k i =>
        obtain ⟨hv, ⟨l, hl⟩, hk, hi, -⟩ := mem_endsOf_term.mp he
        have hvm := vertexAt_mem p hv
        have hq : (vertexAt p v).2[k]? = some (portOf p v k) := by
          rw [List.getElem?_eq_getElem hk, portOf_eq p hk]
        have hlenq := length_portSegs_terminal' (NT := NT) (rail := rail) hF (port_mem_ribbons hF hv hk)
        have hjs : i < ((termDeco NT listOne tsrc rail p).portSegs p (portOf p v k)).length := by
          rw [hlenq]
          exact hi
        obtain ⟨s, hs'⟩ : ∃ s, ((termDeco NT listOne tsrc rail p).portSegs p (portOf p v k))[i]? = some s :=
          ⟨_, List.getElem?_eq_getElem hjs⟩
        have hunit := len_portSegs_terminal (NT := NT) (listOne := listOne) (tsrc := tsrc) (rail := rail) (p := p)
          (portOf p v k)
        simp only [memberAt]
        rw [show nodePortsDeco (termDeco NT listOne tsrc rail p).addrOf (termDeco NT listOne tsrc rail p).segsAt
            (termDeco NT listOne tsrc rail p).memOf ((termDeco NT listOne tsrc rail p).resetFlags NT) p (vertexAt p v) =
            enterFrames (portSegsAt ((termDeco NT listOne tsrc rail p).segsAt p)
              ((termDeco NT listOne tsrc rail p).addrOf p)) (((termDeco NT listOne tsrc rail p).resetFlags NT) p) 0
              (vertexAt p v).2 (runsDeco ((termDeco NT listOne tsrc rail p).segsAt p)
                ((termDeco NT listOne tsrc rail p).addrOf p) ((termDeco NT listOne tsrc rail p).memOf p (vertexAt p v))
                (vertexAt p v).2) from rfl,
          enterFrames_getD _ _ 0 _ _ k _ i s (forall₂_runsDeco _ _ _ _) hq hs']
        have hsi : ((termDeco NT listOne tsrc rail p).portSegs p (portOf p v k)).getD i (0, false, false, 0) = s := by
          rw [List.getD_eq_getElem?_getD, hs']
          rfl
        cases hd : s.2.2.1
        · -- an entering run: the start is a read
          have hrd : readAt NT (termDeco NT listOne tsrc rail p) p (portOf p v k) i = true := by
            rcases hs with h | h
            · rw [leavesAt_of_unit _ p hunit hjs, hsi, hd] at h
              exact absurd h (by decide)
            · exact h
          rw [readAt_of_unit NT _ p hunit hjs] at hrd
          simp only [Bool.false_eq_true, ↓reduceIte, hrd, AccTerm.eval]
        · -- a leaving run of a coupon node
          simp only [↓reduceIte]
          rw [runsDeco_getD _ _ _ hq hs']
          exact derivedDeco_couponFresh NT _ p (vertexAt p v) hvm l hl k _ i s hq hs' hd _ _
    | own x b =>
        rcases hown : ownerOf p x.1 with _ | ⟨i, r⟩
        · simp [CutStart, hown] at hs
        · simp only [CutStart, hown] at hs
          obtain ⟨hanc, hnot⟩ := hs
          obtain ⟨hi, hr, -⟩ := ownerOf_spec hown
          have hvm := vertexAt_mem p hi
          rw [memberAt_own X NT T hpos transportLabel coreOf listOne tsrc rail p leaf Zf hown]
          unfold ownerVal
          rw [Expr.endVal_of_anchor _ _ hanc]
          unfold anchorValue
          split_ifs with htgt hrp
          · rfl
          · exfalso
            -- an unread entering target end is not a starting end
            obtain ⟨hmem, hout⟩ := htgt
            have hPF := portFacts_terminal hF hB.opp hB.ports hB.once
            have hnd := owner_nodup hF hvm hr
            have hlt := List.idxOf_lt_length_of_mem hmem
            have hsum := hPF.tgt _ hvm r hr
            rw [hsum] at hlt
            obtain ⟨k, hk, j, hj, hkj⟩ := exists_place_of_lt_sum _ hlt
            simp only [List.length_map] at hk
            simp only [List.getElem_map] at hj
            have hkj' : (Expr.tgtEnds p.1.1 r).idxOf (x, b) = portOffset p i k + j := by
              rw [hkj, portOffset, List.map_take]
            have hj' : j < portLen p (portOf p i k) := by
              rw [portOf_eq p hk]
              exact hj
            have hget : (Expr.tgtEnds p.1.1 r)[portOffset p i k + j]'(by
                rw [← hkj']; exact List.idxOf_lt_length_of_mem hmem) = (x, b) := by
              simp only [← hkj']
              exact List.getElem_idxOf (List.idxOf_lt_length_of_mem hmem)
            have hrec := recPort_tgt hPF hi hr hk hj' (by rw [← hkj']; exact List.idxOf_lt_length_of_mem hmem)
            rw [hget] at hrec
            apply hnot
            refine ⟨(i, k, j), hrec, hout, ?_⟩
            have hq : (vertexAt p i).2[k]? = some (portOf p i k) := by
              rw [List.getElem?_eq_getElem hk, portOf_eq p hk]
            have hlenq := length_portSegs_terminal' (NT := NT) (rail := rail) hF (port_mem_ribbons hF hi hk)
            have hjs : j < ((termDeco NT listOne tsrc rail p).portSegs p (portOf p i k)).length := by
              rw [hlenq]
              exact hj'
            have hrp' := hrp
            rw [hkj', ← sum_portSegs_terminal (rail := rail) (NT := NT) hF hi k, resetPlace_run NT hq hjs,
              ← readAt_of_unit NT _ p (len_portSegs_terminal _) hjs] at hrp'
            simpa using hrp'
          · rfl

end Inner

end CutGraph

end SymPlGH.Record.Direct
