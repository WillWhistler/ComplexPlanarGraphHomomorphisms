module

public import SymPlGH.Even.Direct.Cut.CutOwnerEndJoins
public import SymPlGH.Even.Direct.Route.RouteElimNodes

/-!
# The starting ends of the cut graph typed at their start readers

Lemma 14.34 (every strand of the expansion has a chosen start,
at an end or at a cut of a circle, with a variable `x_τ`), Lemma 14.23 (one start of a strand is chosen and its
slot transported), at the typed datum (Lemma 14.37: at the bounded entrance sections every start and
circle has the sort prescribed by its local index and lift).

A starting end of the cut graph of a terminal state carries the start of its letter under the unit. It is typed at its
start reader (`hstart_terminal`, the hypothesis `hstart` of `endPuts_terminal_ends`) when:

* at an end of a coupon node, the run of its port position is typed from the lift of its port under the unit: the
  segments of the ports are one letter each, spelling the port words, so the run is read at the lift of the position
  (`couponLift`), and its one-letter piece is the letter of the end (`startPuts_coupon`);
* at an end of an owner off the rails, the end is typed in its recipe by the unit (`EndTyped`), its piece being the
  letter node of the end without decorations (`ownerPiece_start`, `startPuts_owner`);
* at an end on the rails, the start reader of its label reads the sort of its letter at every lift.

With these, every end of the terminal state is typed by every solution of the cut graph (`endPuts_terminal_starts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

namespace CutGraph

section Unit

variable {L : ExactFieldPresentation} {R : RecordDatum L} (lo : Letter → Fin R.letters) (P : DecoProgram)

/-- **The letters of the first runs of segments of one letter each are the first letters.** -/
theorem segsLetters_take_unit : ∀ (ss : List (ℕ × Bool)), (∀ s ∈ ss, P.len s.1 = 1) → ∀ i,
    segsLetters lo P (ss.take i) = (segsLetters lo P ss).take i
  | [], _, i => by simp [segsLetters]
  | s :: ss, _, 0 => by simp [segsLetters]
  | s :: ss, h, i + 1 => by
      have h1 : (Direct.segLetters lo P s).length = 1 := by
        simp only [Direct.segLetters, List.length_map, length_decoWordAt]
        exact h s List.mem_cons_self
      obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp h1
      have ih := segsLetters_take_unit ss (fun s' hs' => h s' (List.mem_cons_of_mem _ hs')) i
      show (Direct.segLetters lo P s ++ (ss.take i).flatMap (Direct.segLetters lo P)) =
        (Direct.segLetters lo P s ++ ss.flatMap (Direct.segLetters lo P)).take (i + 1)
      rw [ha]
      show a :: (ss.take i).flatMap (Direct.segLetters lo P) = (a :: ss.flatMap (Direct.segLetters lo P)).take (i + 1)
      rw [List.take_succ_cons]
      exact congrArg (List.cons a) ih

/-- **The letter `i` of the decorated word of segments of one letter each is the letter of the segment `i`.** -/
theorem segDecoWord_getD_unit (d : DecoLetter) : ∀ (l : List (ℕ × Bool × Bool × ℕ)), (∀ s ∈ l, P.len s.1 = 1) →
    ∀ i (hi : i < l.length), (segDecoWord P l).getD i d = (decoWordAt P l[i].1 l[i].2.1).getD 0 d
  | [], _, i, hi => absurd hi (by simp)
  | s :: l, h, i, hi => by
      have h1 : (decoWordAt P s.1 s.2.1).length = 1 := by
        rw [length_decoWordAt]
        exact h s List.mem_cons_self
      obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp h1
      have hc : segDecoWord P (s :: l) = a :: segDecoWord P l := by
        show decoWordAt P s.1 s.2.1 ++ segDecoWord P l = _
        rw [ha]
        rfl
      rw [hc]
      cases i with
      | zero =>
          show a = (decoWordAt P s.1 s.2.1).getD 0 d
          rw [ha]
          rfl
      | succ i =>
          rw [List.getD_cons_succ, List.getElem_cons_succ]
          exact segDecoWord_getD_unit d l (fun s' hs' => h s' (List.mem_cons_of_mem _ hs')) i
            (by simp only [List.length_cons] at hi; omega)

/-- **The decorated word of a port is the decorated word of its segments** when its ribbon carries its segments: the
word of the ribbon read in the orientation of the port. -/
theorem decoWordAt_portSegs (Dd : ReplayDeco) (p : MacroState) (q : ℕ × Bool)
    (hrib : segDecoWord (Dd.prog p) (Dd.segsAt p (Dd.addrOf p q.1)) = (Dd.prog p).word (Dd.addrOf p q.1)) :
    segDecoWord (Dd.prog p) (Dd.portSegs p q) = decoWordAt (Dd.prog p) (Dd.addrOf p q.1) (!q.2) := by
  obtain ⟨e, b⟩ := q
  cases b
  · simp only [ReplayDeco.portSegs, portSegsAt, Bool.false_eq_true, ↓reduceIte, Bool.not_false, decoWordAt]
    exact hrib
  · simp only [ReplayDeco.portSegs, portSegsAt, ↓reduceIte, Bool.not_true, decoWordAt, Bool.false_eq_true]
    rw [segDecoWord_dualSegs, hrib]

end Unit

section Starts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  {X : CompressedExpansion R.signature} {NT : NodeTables R.signature} {T : ReplayTable K}
  {carries : Fin R.signature.coupons → Bool} {tableSrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {stripL : ℕ → Bool}
  {hpos : ∀ a, 0 < R.readerCount a} {transportLabel : ℕ} {coreOf : ℕ → Option CoreKind} {chartL listOne : ℕ → Bool}
  {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {rail : Letter → Bool} {p : MacroState}
  {RT : RecordDatum L} {H : Type} [Group H] {TL : LiftedLetters RT R.letters H}
  {tl : Letter → H → Letter} {loT : Letter → Fin RT.letters}

set_option quotPrecheck false in
local notation "DT" => termDeco NT listOne tsrc rail p

set_option quotPrecheck false in
local notation "LAM" => cutLift X NT (termDeco NT listOne tsrc rail p) p TL
  (vertexLift X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p TL)
  (couponLift X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p TL)

/-- **The letter at an end of a letter of an owner of a terminal state** is its letter node read in the orientation of
its segment, without decorations, a letter of the decorated word at its address; the one-letter piece of the port of
the end reads the letter node in the orientation of the port. -/
theorem ownerPiece_start
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p)
    {x : ℕ × ℕ} {v : ℕ} {r : Recipe} (hown : ownerOf p x.1 = some (v, r)) (hx : x ∈ Expr.positions p.1.1 r)
    (b : Bool) :
    ∃ l : Letter × (ℕ × ℕ), ∃ o : Bool,
      endLetter DT p (.own x b) = (if o then l.1 else dualLetter l.1, l.2, []) ∧
      endLetter DT p (.own x b) ∈ decoWordAt ((DT).prog p) ((DT).raOf p x.1) true ∧
      ((DT).prog p).node (endPort ((DT).raOf p) ((DT).segsAt p) r (x, b)).1 = .letter l ∧
      (endPort ((DT).raOf p) ((DT).segsAt p) r (x, b)).2 = (if endDual r (x, b) then !o else o) ∧
      ∃ hxw : x.2 < (((DT).words p).word ((DT).raOf p x.1)).length,
        (((DT).words p).word ((DT).raOf p x.1))[x.2] = if o then l.1 else dualLetter l.1 := by
  obtain ⟨hi, hr, ha⟩ := ownerOf_spec hown
  have hvm : vertexAt p v ∈ p.1.2.2 := vertexAt_mem p hi
  have hxl : x.2 < (p.1.1.word x.1).length := by
    obtain ⟨a, -, hxa⟩ := List.mem_flatMap.mp hx
    obtain ⟨rfl, h⟩ := (Expr.mem_posWord p.1.1).mp hxa
    exact h
  have hlen : x.2 < ((DT).segsAt p ((DT).raOf p x.1)).length := by
    rw [segsLen_terminal (NT := NT) (rail := rail) hB.segs hvm hr ha]
    exact hxl
  obtain ⟨s, hs⟩ : ∃ s, ((DT).segsAt p ((DT).raOf p x.1)).getD x.2 (0, false, false, 0) = s := ⟨_, rfl⟩
  have hs' : ((DT).segsAt p ((DT).raOf p x.1))[x.2] = s := by
    rw [← hs, List.getD_eq_getElem _ _ hlen]
  have hsm : s ∈ (DT).segsAt p ((DT).raOf p x.1) := by
    rw [← hs']
    exact List.getElem_mem hlen
  obtain ⟨l, hl⟩ := hB.laws.oneLetter _ hvm r hr x.1 ha s hsm
  have hO : orientedLetter ((DT).prog p) s = (if s.2.1 then l.1 else dualLetter l.1, l.2, []) := by
    have h := decoWordAt_of_letter (P := (DT).prog p) (s := s) hl
    rw [decoWordAt_letterNode_eq hl] at h
    exact (List.cons.inj h).1.symm
  have hw : ((DT).prog p).word ((DT).raOf p x.1) =
      ((DT).segsAt p ((DT).raOf p x.1)).map (orientedLetter ((DT).prog p)) := by
    rw [← wordsOK_atom r (hB.laws.owners _ hvm r hr).1 x.1 ha,
      segDecoWord_of_letters (hB.laws.oneLetter _ hvm r hr x.1 ha)]
  have hd : decoWordAt ((DT).prog p) ((DT).raOf p x.1) true = ((DT).prog p).word ((DT).raOf p x.1) := by
    simp [decoWordAt]
  have hE : endLetter DT p (.own x b) = orientedLetter ((DT).prog p) s := by
    show (decoWordAt ((DT).prog p) ((DT).raOf p x.1) true).getD x.2 ((0, false), (0, 0), []) = _
    rw [hd, hw, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlen, hs']
    rfl
  have hW : ((DT).words p).word ((DT).raOf p x.1) = (((DT).prog p).word ((DT).raOf p x.1)).map Prod.fst :=
    (word_eraseDecorated ((DT).prog p) _).symm
  have hxw : x.2 < (((DT).words p).word ((DT).raOf p x.1)).length := by
    rw [hW, List.length_map, hw, List.length_map]
    exact hlen
  refine ⟨l, s.2.1, hE.trans hO, ?_, ?_, ?_, hxw, ?_⟩
  · rw [hE, hd, hw]
    exact List.mem_map_of_mem hsm
  · simp only [endPort, hs]
    exact hl
  · simp only [endPort, hs]
  · have hk : (((DT).words p).word ((DT).raOf p x.1))[x.2]? = some (if s.2.1 then l.1 else dualLetter l.1) := by
      rw [hW, List.getElem?_map, hw, List.getElem?_map, List.getElem?_eq_getElem hlen, hs']
      simp only [Option.map_some, hO]
    rw [List.getElem?_eq_getElem hxw] at hk
    exact Option.some.inj hk

/-- **An end of a coupon node whose run is typed from the lift of its port under the unit is typed at its start
reader** (Lemmas 14.34 and 14.37): the segments of the port are one letter each and spell the port word, so the
run is read at the lift of the position of the end, and its piece is the letter of the end, a letter node without
decorations. -/
theorem startPuts_coupon [Fintype H] (hF : SegFacts listOne tsrc p)
    (hsortR : ∀ (l₁ l₂ : H) (a b : Fin R.letters) (u : H), RT.letterSort (TL.lo l₁ a) = RT.letterSort (TL.lo l₂ b) →
      RT.letterSort (TL.lo (l₁ * u) a) = RT.letterSort (TL.lo (l₂ * u) b))
    (hlo : ∀ x l, loT (tl x l) = TL.lo l (X.letterOf x))
    (hdual : ∀ x l, tl (dualLetter x) (TL.σ (X.letterOf x) * l) = dualLetter (tl x l))
    (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y))
    (hmate : ∀ x, TL.σ (X.letterOf (dualLetter x)) = (TL.σ (X.letterOf x))⁻¹)
    {st : ℕ × ℕ → H × Fin R.letters} {tw : ℕ → H}
    {v k i : ℕ} (hv : v < p.1.2.2.length) (hk : k < (vertexAt p v).2.length) (hi : i < portLen p (portOf p v k))
    (h : SegTyped TL X.letterOf st tw ((DT).prog p) (portSegsW ((DT).segsOf p) (portOf p v k))
      (vertexPortLift X NT T DT hpos transportLabel coreOf rail p TL (portOf p v k)) i 1) :
    RT.letterSort (TL.lo (st (endLetter DT p (.term v k i)).2.1).1 (st (endLetter DT p (.term v k i)).2.1).2) =
      RT.letterSort (TL.lo (couponLift X NT T DT hpos transportLabel coreOf rail p TL v k i)
        (X.letterOf (endLetter DT p (.term v k i)).1)) := by
  have hl1 : ((DT).portSegs p (portOf p v k)).length = portLen p (portOf p v k) :=
    length_portSegs_terminal' hF (port_mem_ribbons hF hv hk)
  have hone : ∀ s ∈ (DT).portSegs p (portOf p v k), ((DT).prog p).len s.1 = 1 := len_portSegs_terminal (portOf p v k)
  have hil : i < ((DT).portSegs p (portOf p v k)).length := by rw [hl1]; exact hi
  have hpw : portSegsW ((DT).segsOf p) (portOf p v k) = segPairs ((DT).portSegs p (portOf p v k)) :=
    portSegsW_segPairs ((DT).segsAt p) ((DT).addrOf p) (portOf p v k)
  have hone' : ∀ s ∈ portSegsW ((DT).segsOf p) (portOf p v k), ((DT).prog p).len s.1 = 1 := by
    rw [hpw]
    intro s hs
    obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hs
    exact hone s' hs'
  have hrib := derivedDeco_ribbonSegsAll NT (fun _ => terminalDatum listOne tsrc rail NT p) p (portOf p v k).1
  have hseg := segsLetters_portSegsW DT p X (portOf p v k) hrib
  -- the run is read at the lift of the position of the end
  unfold SegTyped at h
  rw [segsLetters_take_unit X.letterOf ((DT).prog p) _ hone' i, hseg] at h
  have hlift : wordPerm TL.σ ((portWordLetters X ((DT).words p) ((DT).addrOf p) (portOf p v k)).take i) *
      vertexPortLift X NT T DT hpos transportLabel coreOf rail p TL (portOf p v k) =
        couponLift X NT T DT hpos transportLabel coreOf rail p TL v k i := rfl
  rw [hlift] at h
  -- the segment of the run is a letter node
  obtain ⟨s, hsI⟩ : ∃ s, ((DT).portSegs p (portOf p v k))[i] = s := ⟨_, rfl⟩
  have hsm : s ∈ (DT).portSegs p (portOf p v k) := by
    rw [← hsI]
    exact List.getElem_mem hil
  have hgs : (portSegsW ((DT).segsOf p) (portOf p v k)).getD i (0, false) = (s.1, s.2.1) := by
    rw [hpw, List.getD_eq_getElem?_getD, segPairs, List.getElem?_map, List.getElem?_eq_getElem hil, hsI]
    rfl
  rw [hgs] at h
  obtain ⟨x0, hx0, hsx⟩ := mem_portSegs_terminal hsm
  obtain ⟨-, lt, hlt⟩ := DecoProgram.occs_letter _ _ x0 hx0
  have hnode : ((DT).prog p).node s.1 = .letter lt := by
    rw [hsx]
    exact hlt
  have h0 : 0 < (decoWordAt ((DT).prog p) s.1 s.2.1).length := by
    rw [length_decoWordAt, hone s hsm]
    omega
  have hput := (typesPort_iff_putsAtLift (tl := tl) (loT := loT) st tw hsortR hlo hdual hsd hmate ((DT).prog p) s.1
    s.2.1 (couponLift X NT T DT hpos transportLabel coreOf rail p TL v k i) 1).mp h 0 h0
  revert hput h0
  generalize hw : decoWordAt ((DT).prog p) s.1 s.2.1 = w
  intro h0 hput
  have hw1 : w = [(if s.2.1 then lt.1 else dualLetter lt.1, lt.2, [])] :=
    hw.symm.trans (decoWordAt_letterNode_eq hnode s.2.1)
  subst hw1
  unfold PutsAtLift at hput
  simp only [List.getElem_cons_zero, List.take_zero, List.map_nil, List.prod_nil, wordPerm_nil, one_mul, mul_one,
    inv_one] at hput
  -- the letter of the end is the letter of the segment
  have hE : endLetter DT p (.term v k i) = (if s.2.1 then lt.1 else dualLetter lt.1, lt.2, []) := by
    show (decoWordAt ((DT).prog p) ((DT).addrOf p (portOf p v k).1) (!(portOf p v k).2)).getD i
      ((0, false), (0, 0), []) = _
    rw [← decoWordAt_portSegs DT p (portOf p v k) hrib, segDecoWord_getD_unit ((DT).prog p) _ _ hone i hil, hsI,
      decoWordAt_letterNode_eq hnode]
    rfl
  rw [hE]
  exact hput

/-- **An end of an owner typed in its recipe by the unit is typed at its start reader** (Lemmas 14.34 and 14.37):
its piece is the letter node of the end without decorations, so the value carrying the letter and the start
of the end under the unit puts the letter at the lift of the end (`endPuts_of_endTyped`). -/
theorem startPuts_owner [Fintype H]
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p)
    (hsortR : ∀ (l₁ l₂ : H) (a b : Fin R.letters) (u : H), RT.letterSort (TL.lo l₁ a) = RT.letterSort (TL.lo l₂ b) →
      RT.letterSort (TL.lo (l₁ * u) a) = RT.letterSort (TL.lo (l₂ * u) b))
    (hlo : ∀ x l, loT (tl x l) = TL.lo l (X.letterOf x))
    (hdual : ∀ x l, tl (dualLetter x) (TL.σ (X.letterOf x) * l) = dualLetter (tl x l))
    (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y))
    (hmate : ∀ x, TL.σ (X.letterOf (dualLetter x)) = (TL.σ (X.letterOf x))⁻¹)
    {st : ℕ × ℕ → H × Fin R.letters} {tw : ℕ → H}
    {x : ℕ × ℕ} {b : Bool} {v : ℕ} {r : Recipe} (hown : ownerOf p x.1 = some (v, r))
    (hx : x ∈ Expr.positions p.1.1 r)
    (hT : EndTyped TL X ((DT).words p) NT ((DT).raOf p) ((DT).cutsAt p) st tw ((DT).prog p) ((DT).segsAt p) r
      (vertexLift X NT T DT hpos transportLabel coreOf rail p TL v) 1 (x, b)) :
    RT.letterSort (TL.lo (st (endLetter DT p (.own x b)).2.1).1 (st (endLetter DT p (.own x b)).2.1).2) =
      RT.letterSort (TL.lo (LAM (.own x b)) (X.letterOf (endLetter DT p (.own x b)).1)) := by
  obtain ⟨l, o, hE, -, hnode, hor, hxw, hwx⟩ := ownerPiece_start hB hown hx b
  have hm : x.1 ∈ r.addresses := Expr.addr_of_mem_positions p.1.1 hx
  have hpiece := decoWordAt_letterNode_eq hnode (endPort ((DT).raOf p) ((DT).segsAt p) r (x, b)).2
  set val : CEnd → CutValG H := fun e => ((endLetter DT p e).1, (endLetter DT p e).2.1, 1) with hval
  have hP := endPuts_of_endTyped (tl := tl) (loT := loT) hsortR hlo hdual hsd hmate st tw ((DT).prog p) ((DT).segsAt p)
    (vertexLift X NT T DT hpos transportLabel coreOf rail p TL)
    (couponLift X NT T DT hpos transportLabel coreOf rail p TL) hown hm hxw 1 val hT
    (by rw [hpiece]; simp)
    (by
      rw [hpiece]
      show (endLetter DT p (.own x b)).2.1 = _
      exact (congrArg (fun t : DecoLetter => t.2.1) hE).trans rfl)
    (by
      rw [hpiece]
      show (1 : H) = _
      simp [List.getD_cons_zero])
    (by
      rw [hpiece, hor, hE]
      cases endDual r (x, b) <;> cases o <;> simp [dualLetter])
    (by
      rw [hwx]
      exact congrArg (fun t : DecoLetter => TL.σ (X.letterOf t.1)) hE.symm)
  unfold EndPuts at hP
  simp only [hval, inv_one, mul_one] at hP
  exact hP

/-- **Every starting end of a terminal state is typed at its start reader** (Lemmas 14.23, 14.34 and 14.37;
the hypothesis `hstart` of `endPuts_terminal_ends`): when the runs of the coupon nodes at their starting ends are
typed from the lifts of their ports under the unit, the starting ends of the owners off the rails are typed in their
recipes by the unit, and the start readers of the labels of the letters on the rails read the sorts of the letters at
every lift. -/
theorem hstart_terminal [Fintype H]
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p)
    (hsortR : ∀ (l₁ l₂ : H) (a b : Fin R.letters) (u : H), RT.letterSort (TL.lo l₁ a) = RT.letterSort (TL.lo l₂ b) →
      RT.letterSort (TL.lo (l₁ * u) a) = RT.letterSort (TL.lo (l₂ * u) b))
    (hlo : ∀ x l, loT (tl x l) = TL.lo l (X.letterOf x))
    (hdual : ∀ x l, tl (dualLetter x) (TL.σ (X.letterOf x) * l) = dualLetter (tl x l))
    (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y))
    (hmate : ∀ x, TL.σ (X.letterOf (dualLetter x)) = (TL.σ (X.letterOf x))⁻¹)
    {st : ℕ × ℕ → H × Fin R.letters} {tw : ℕ → H}
    (hrailSt : ∀ (j : ℕ) (b : Bool), ∀ u ∈ decoWordAt ((DT).prog p) j b, rail u.1 = true → ∀ m w : H,
      RT.letterSort (TL.lo w (st u.2.1).2) = RT.letterSort (TL.lo m (X.letterOf u.1)))
    (hcoup : ∀ v < p.1.2.2.length, (∃ l, (vertexAt p v).1 = .inl l) → ∀ k < (vertexAt p v).2.length,
      ∀ i < portLen p (portOf p v k), CutStart NT DT rail listOne tsrc p (.term v k i) →
        SegTyped TL X.letterOf st tw ((DT).prog p) (portSegsW ((DT).segsOf p) (portOf p v k))
          (vertexPortLift X NT T DT hpos transportLabel coreOf rail p TL (portOf p v k)) i 1)
    (hown : ∀ x b v r, ownerOf p x.1 = some (v, r) → x ∈ Expr.positions p.1.1 r →
      rail (endLetter DT p (.own x b)).1 = false → CutStart NT DT rail listOne tsrc p (.own x b) →
        EndTyped TL X ((DT).words p) NT ((DT).raOf p) ((DT).cutsAt p) st tw ((DT).prog p) ((DT).segsAt p) r
          (vertexLift X NT T DT hpos transportLabel coreOf rail p TL v) 1 (x, b)) :
    ∀ e ∈ endsOf (fun _ => false) p, CutStart NT DT rail listOne tsrc p e →
      RT.letterSort (TL.lo (st (endLetter DT p e).2.1).1 (st (endLetter DT p e).2.1).2) =
        RT.letterSort (TL.lo (LAM e) (X.letterOf (endLetter DT p e).1)) := by
  intro e he hs
  cases e with
  | term v k i =>
      obtain ⟨hv, hl, hk, hi, -⟩ := mem_endsOf_term.mp he
      exact startPuts_coupon hB.segs hsortR hlo hdual hsd hmate hv hk hi (hcoup v hv hl k hk i hi hs)
  | own x b =>
      rcases hxo : ownerOf p x.1 with _ | ⟨v, r⟩
      · simp only [CutStart, hxo] at hs
      · obtain ⟨v', r', hv', hr', hx', -⟩ := mem_endsOf_own.mp he
        have hPF := portFacts_terminal hB.segs hB.opp hB.ports hB.once
        have hown' : ownerOf p x.1 = some (v', r') :=
          ownerOf_vertex hPF.addrs hv' hr' (Expr.addr_of_mem_positions p.1.1 hx')
        have hrr : r' = r := (Prod.mk.inj (Option.some.inj (hown'.symm.trans hxo))).2
        rw [hrr] at hx'
        cases hrl : rail (endLetter DT p (.own x b)).1
        · exact startPuts_owner hB hsortR hlo hdual hsd hmate hxo hx' (hown x b v r hxo hx' hrl hs)
        · obtain ⟨_, _, _, hmem, _⟩ := ownerPiece_start hB hxo hx' b
          exact hrailSt _ true _ hmem hrl _ _

set_option quotPrecheck false in
local notation "WS" => compressWords (termDeco NT listOne tsrc rail p).progOf (termDeco NT listOne tsrc rail p).addrOf p

/-- **Every end of a terminal state is typed by every solution of the cut graph at the lifts of the ends**
(Lemmas 14.23 and 14.34); Lemmas 13.25, 14.24 and 14.37, the starting ends typed at their start readers by
`hstart_terminal`: when the runs of the coupon nodes at their starting ends are typed from the lifts of their ports
under the unit, the starting ends of the owners off the rails are typed in their recipes by the unit, and the start
readers of the labels of the letters on the rails read the sorts of the letters at every lift. -/
theorem endPuts_terminal_starts [Fintype H]
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p)
    (hC : CutGraphCorrect X NT T DT hpos transportLabel coreOf rail listOne tsrc p)
    (hT : TerminalState T p) (hP : (p.1.2.2.flatMap Prod.snd).Nodup)
    (empty : (WS).word ((DT).progOf p).length = [])
    (hsortR : ∀ (l₁ l₂ : H) (a b : Fin R.letters) (u : H), RT.letterSort (TL.lo l₁ a) = RT.letterSort (TL.lo l₂ b) →
      RT.letterSort (TL.lo (l₁ * u) a) = RT.letterSort (TL.lo (l₂ * u) b))
    (hlo : ∀ x l, loT (tl x l) = TL.lo l (X.letterOf x))
    (hdual : ∀ x l, tl (dualLetter x) (TL.σ (X.letterOf x) * l) = dualLetter (tl x l))
    (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y))
    (hmate : ∀ x, TL.σ (X.letterOf (dualLetter x)) = (TL.σ (X.letterOf x))⁻¹)
    (hrailSort : ∀ (m u : H) (y : Letter), rail y = true →
      RT.letterSort (TL.lo u (X.letterOf y)) = RT.letterSort (TL.lo m (X.letterOf y)) ∧
        RT.letterSort (TL.lo u (X.letterOf (dualLetter y))) = RT.letterSort (TL.lo m (X.letterOf y)))
    (hS : ∀ v < p.1.2.2.length, ∀ r, (vertexAt p v).1 = .inr r →
      OwnerWalkShape TL X ((DT).words p) NT ((DT).raOf p) ((DT).cutsAt p) ((DT).prog p) ((DT).segsAt p) ((DT).addrOf p)
        ((DT).segsAt p) p.1.1 listOne tsrc rail r (vertexAt p v).2)
    (hok : ∀ v < p.1.2.2.length, KtExprOK R TL X WS ((DT).addrOf p) (vertexAt p v).2 (vertexExpr X NT T DT p v))
    (hlenW : ∀ v < p.1.2.2.length, ∀ k < (vertexAt p v).2.length,
      (portWordAt WS (portAt ((DT).addrOf p) (portOf p v k))).length = portLen p (portOf p v k))
    (st : ℕ × ℕ → H × Fin R.letters) (tw : ℕ → H)
    (hrailSt : ∀ (j : ℕ) (b : Bool), ∀ u ∈ decoWordAt ((DT).prog p) j b, rail u.1 = true → ∀ m w : H,
      RT.letterSort (TL.lo w (st u.2.1).2) = RT.letterSort (TL.lo m (X.letterOf u.1)))
    (hcoup : ∀ v < p.1.2.2.length, (∃ l, (vertexAt p v).1 = .inl l) → ∀ k < (vertexAt p v).2.length,
      ∀ i < portLen p (portOf p v k), CutStart NT DT rail listOne tsrc p (.term v k i) →
        SegTyped TL X.letterOf st tw ((DT).prog p) (portSegsW ((DT).segsOf p) (portOf p v k))
          (vertexPortLift X NT T DT hpos transportLabel coreOf rail p TL (portOf p v k)) i 1)
    (hown : ∀ x b v r, ownerOf p x.1 = some (v, r) → x ∈ Expr.positions p.1.1 r →
      rail (endLetter DT p (.own x b)).1 = false → CutStart NT DT rail listOne tsrc p (.own x b) →
        EndTyped TL X ((DT).words p) NT ((DT).raOf p) ((DT).cutsAt p) st tw ((DT).prog p) ((DT).segsAt p) r
          (vertexLift X NT T DT hpos transportLabel coreOf rail p TL v) 1 (x, b)) :
    ∀ v : CEnd → CutValG H, PathSol X NT T DT hpos transportLabel coreOf rail listOne tsrc p
      (leafTwAt TL X WS (finalKt X NT T DT hpos transportLabel coreOf rail p).1 1) v →
      ∀ e ∈ endsOf (fun _ => false) p, EndPuts X DT p TL st LAM v e :=
  endPuts_terminal_ends X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne tsrc rail p TL hB hC
    hT hP empty hsortR hlo hdual hsd hmate hrailSort hS hok hlenW st
    (hstart_terminal hB hsortR hlo hdual hsd hmate hrailSt hcoup hown)

end Starts

end CutGraph

end SymPlGH.Record.Direct
