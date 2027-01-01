module

public import SymPlGH.Even.Direct.Cut.CutGraphBaseVertex

/-!
# The letters at the ports of a terminal state

See Lemma 14.34.

The values read off the starting nodes carry, at every end, the letter and the start of the program at the end
(`endLetter`). At a terminal state the decorated letter of every port segment is the letter at its exposed end, read
dualized at the first end of a letter of an owner (`portLetters_wOf`): the port segments of a coupon node read the word
of its ribbon in the orientation of the port (`segDecoWord_portSegs`), and those of an owner are the target segments
of its recipe, by address and orientation.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

namespace CutGraph

/-! ## Letters of segments -/

/-- The letter of a segment depends on its address and its orientation only. -/
theorem orientedLetter_congr (P : DecoProgram) {s s' : ℕ × Bool × Bool × ℕ} (h : segKey s = segKey s') :
    orientedLetter P s = orientedLetter P s' := by
  simp only [segKey, Prod.mk.injEq] at h
  unfold orientedLetter
  rw [h.1, h.2.1]

/-- **The dual segment of a letter node reads the dual letter.** -/
theorem orientedLetter_dualSeg (P : DecoProgram) {s : ℕ × Bool × Bool × ℕ} {l : Letter × (ℕ × ℕ)}
    (hl : P.node s.1 = .letter l) :
    orientedLetter P (dualSeg s) = (dualLetter (orientedLetter P s).1, (orientedLetter P s).2.1, []) := by
  have h1 : (dualSeg s).1 = s.1 := rfl
  have h2 : (dualSeg s).2.1 = !s.2.1 := rfl
  unfold orientedLetter
  rw [h1, h2, hl]
  cases s.2.1 <;> simp [dualLetter]

/-- **The port segments of a ribbon read its decorated word** in the orientation of the port. -/
theorem segDecoWord_portSegs (Dd : ReplayDeco) (p : MacroState) (q : ℕ × Bool)
    (h : segDecoWord (Dd.prog p) (Dd.segsAt p (Dd.addrOf p q.1)) = (Dd.prog p).word (Dd.addrOf p q.1)) :
    segDecoWord (Dd.prog p) (Dd.portSegs p q) = decoWordAt (Dd.prog p) (Dd.addrOf p q.1) (!q.2) := by
  simp only [ReplayDeco.portSegs, portSegsAt]
  cases q.2
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, decoWordAt]
    exact h
  · simp only [↓reduceIte, Bool.not_true, decoWordAt, Bool.false_eq_true]
    rw [segDecoWord_dualSegs, h]

/-! ## The letters at the ports -/

section Ports

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K)
  (carries : Fin R.signature.coupons → Bool) (tableSrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (stripL : ℕ → Bool)
  (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (chartL listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool) (p : MacroState) {G : Type} [Group G]
  (leaf : ℕ → G) (Zf : List (ℕ × Bool) × NodeC R → ℕ → ℕ → G)

/-- **The letter of a letter of an owner is that of its segment**, read forward. -/
theorem endLetter_own_terminal
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p)
    {v : MacroVertex} (hv : v ∈ p.1.2.2) {r : Recipe} (hr : v.1 = .inr r) {x : ℕ × ℕ}
    (hx : x ∈ Expr.positions p.1.1 r) (b : Bool) :
    ((letterKey listOne tsrc p v r x).1, (letterKey listOne tsrc p v r x).2.1, (letterKey listOne tsrc p v r x).2.2,
        rkTerminal listOne tsrc p x.1 x.2) ∈
      (termDeco NT listOne tsrc rail p).segsAt p ((termDeco NT listOne tsrc rail p).raOf p x.1) ∧
      endLetter (termDeco NT listOne tsrc rail p) p (.own x b) =
        orientedLetter ((termDeco NT listOne tsrc rail p).prog p)
          ((letterKey listOne tsrc p v r x).1, (letterKey listOne tsrc p v r x).2.1,
            (letterKey listOne tsrc p v r x).2.2, rkTerminal listOne tsrc p x.1 x.2) := by
  obtain ⟨a, ha, hxa⟩ := List.mem_flatMap.mp hx
  obtain ⟨rfl, hxl⟩ := (Expr.mem_posWord p.1.1).mp hxa
  have hseg : (termDeco NT listOne tsrc rail p).segsAt p ((termDeco NT listOne tsrc rail p).raOf p x.1) =
      (Expr.posWord p.1.1 x.1).map (fun y => ((letterKey listOne tsrc p v r y).1,
        (letterKey listOne tsrc p v r y).2.1, (letterKey listOne tsrc p v r y).2.2,
          rkTerminal listOne tsrc p y.1 y.2)) :=
    segsAt_terminal (rail := rail) (NT := NT) hB.segs hv hr ha
  have hlen : x.2 < ((termDeco NT listOne tsrc rail p).segsAt p
      ((termDeco NT listOne tsrc rail p).raOf p x.1)).length := by
    rw [hseg, List.length_map, Expr.length_posWord]
    exact hxl
  have hget : ((termDeco NT listOne tsrc rail p).segsAt p ((termDeco NT listOne tsrc rail p).raOf p x.1))[x.2] =
      ((letterKey listOne tsrc p v r x).1, (letterKey listOne tsrc p v r x).2.1, (letterKey listOne tsrc p v r x).2.2,
        rkTerminal listOne tsrc p x.1 x.2) := by
    simp only [hseg, List.getElem_map]
    simp [Expr.posWord]
  refine ⟨hget ▸ List.getElem_mem hlen, ?_⟩
  have hone := hB.laws.oneLetter _ hv r hr x.1 ha
  have hw : decoWordAt ((termDeco NT listOne tsrc rail p).prog p) ((termDeco NT listOne tsrc rail p).raOf p x.1) true =
      ((termDeco NT listOne tsrc rail p).segsAt p ((termDeco NT listOne tsrc rail p).raOf p x.1)).map
        (orientedLetter ((termDeco NT listOne tsrc rail p).prog p)) := by
    simp only [decoWordAt, ↓reduceIte]
    rw [← wordsOK_atom r (hB.laws.owners _ hv r hr).1 x.1 ha, segDecoWord_of_letters hone]
  show (decoWordAt ((termDeco NT listOne tsrc rail p).prog p) ((termDeco NT listOne tsrc rail p).raOf p x.1)
    true).getD x.2 _ = _
  rw [hw, List.getD_eq_getElem _ _ (by simp [hlen]), List.getElem_map, hget]

/-- **The decorated letter of every port segment is the letter at its exposed end** (Lemma 14.34), read dualized at the
first end of a letter of an owner, at every assignment of frames. -/
theorem portLetters_wOf
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p) :
    PortLetters (termDeco NT listOne tsrc rail p) p
      (wOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p leaf Zf) := by
  intro q vk hq
  obtain ⟨u, k⟩ := vk
  obtain ⟨hu, hk, rfl⟩ := portVertex_spec hq
  have hF := hB.segs
  have hvm := vertexAt_mem p hu
  have hlenq := length_portSegs_terminal' (NT := NT) (rail := rail) hF (port_mem_ribbons hF hu hk)
  refine ⟨hlenq, fun j hj => ?_⟩
  have hjs : j < ((termDeco NT listOne tsrc rail p).portSegs p (portOf p u k)).length := by rw [hlenq]; exact hj
  have hletq : ∀ s ∈ (termDeco NT listOne tsrc rail p).portSegs p (portOf p u k),
      ∃ l, ((termDeco NT listOne tsrc rail p).prog p).node s.1 = .letter l := by
    intro s hs
    obtain ⟨x, hx, hsx⟩ := mem_portSegs_terminal hs
    obtain ⟨-, l, hl⟩ := DecoProgram.occs_letter _ _ x hx
    exact ⟨l, by rw [hsx]; exact hl⟩
  obtain ⟨l, hl⟩ := hletq _ (List.getElem_mem hjs)
  rw [List.getD_eq_getElem _ _ hjs, decoWordAt_of_letter hl]
  have hpe : portEnd p (portOf p u k) j = exposedEnd p u k j := by simp [portEnd, hq]
  rw [hpe]
  rcases hv : (vertexAt p u).1 with c | r
  · -- a coupon node: the port reads the word of its ribbon
    rw [exposedEnd_inl hv]
    show [orientedLetter ((termDeco NT listOne tsrc rail p).prog p)
        ((termDeco NT listOne tsrc rail p).portSegs p (portOf p u k))[j]] =
      [(if true then (endLetter (termDeco NT listOne tsrc rail p) p (.term u k j)).1
        else dualLetter (endLetter (termDeco NT listOne tsrc rail p) p (.term u k j)).1,
        (endLetter (termDeco NT listOne tsrc rail p) p (.term u k j)).2.1, [])]
    have hrib := derivedDeco_ribbons NT (fun _ => terminalDatum listOne tsrc rail NT p) p (vertexAt p u) hvm
      (portOf p u k) (portOf_mem p hk)
    have hw := segDecoWord_portSegs (termDeco NT listOne tsrc rail p) p (portOf p u k) hrib
    simp only [↓reduceIte, endLetter]
    rw [← hw, segDecoWord_of_letters hletq, List.getD_eq_getElem _ _ (by simp [hjs]), List.getElem_map]
    exact singleton_of_decos (orientedLetter_decos _ _)
  · -- an owner: the port segment is the target segment of its recipe at the end
    have hPF := portFacts_terminal hF hB.opp hB.ports hB.once
    obtain ⟨hlt, he⟩ := exposedEnd_owner hPF hu hv hk hj
    rw [he]
    -- the target position of the end
    obtain ⟨xb, hxb⟩ : ∃ xb, (r.tgtPos p.1.1)[portOffset p u k + j]? = some xb :=
      ⟨_, List.getElem?_eq_getElem (by simpa [Expr.tgtEnds] using hlt)⟩
    have hend : (Expr.tgtEnds p.1.1 r)[portOffset p u k + j] = (xb.1, !xb.2) := by
      have := Expr.tgtEnds_of_tgtPos p.1.1 (x := xb.1) (a := xb.2) (by rw [hxb])
      rw [List.getElem?_eq_getElem hlt] at this
      exact Option.some.inj this
    rw [hend]
    have hxpos : xb.1 ∈ Expr.positions p.1.1 r := Expr.mem_positions_of_tgtPos p.1.1 (List.mem_of_getElem? hxb)
    obtain ⟨hσx, hlet⟩ := endLetter_own_terminal X NT carries tableSrc stripL transportLabel coreOf
      chartL listOne tsrc rail p hB hvm hv hxpos (!xb.2)
    -- the segment of the port is the target segment at the position, by address and orientation
    have hqk : (vertexAt p u).2[k]? = some (portOf p u k) := by
      rw [List.getElem?_eq_getElem hk, portOf_eq p hk]
    have hidx := getElem?_flatMap_runIndex ((termDeco NT listOne tsrc rail p).portSegs p) (vertexAt p u).2 k j
      (portOf p u k) hqk (List.getElem?_eq_getElem hjs)
    rw [sum_portSegs_terminal hF hu k] at hidx
    have htgt := segTgt_eq_map p.1.1 ((termDeco NT listOne tsrc rail p).segsAt p)
      ((termDeco NT listOne tsrc rail p).raOf p)
      (fun y => ((letterKey listOne tsrc p (vertexAt p u) r y).1, (letterKey listOne tsrc p (vertexAt p u) r y).2.1,
        (letterKey listOne tsrc p (vertexAt p u) r y).2.2, rkTerminal listOne tsrc p y.1 y.2)) r
      (fun a ha => segsAt_terminal (rail := rail) (NT := NT) hF hvm hv ha)
    have hk1 := congrArg (fun L => L[portOffset p u k + j]?) (hB.laws.owners _ hvm r hv).2.2
    simp only [List.getElem?_map] at hk1
    rw [hidx, htgt, List.getElem?_map, hxb] at hk1
    simp only [Option.map_some, Option.some.injEq] at hk1
    rw [orientedLetter_congr _ hk1.symm]
    show _ = [(if (!xb.2) then (endLetter (termDeco NT listOne tsrc rail p) p (.own xb.1 (!xb.2))).1
        else dualLetter (endLetter (termDeco NT listOne tsrc rail p) p (.own xb.1 (!xb.2))).1,
      (endLetter (termDeco NT listOne tsrc rail p) p (.own xb.1 (!xb.2))).2.1, [])]
    rw [hlet]
    obtain ⟨l', hl'⟩ := hB.laws.oneLetter _ hvm r hv xb.1.1 (by
        obtain ⟨a, ha, hxa⟩ := List.mem_flatMap.mp hxpos
        obtain ⟨e1, -⟩ := (Expr.mem_posWord p.1.1).mp hxa
        rw [e1]
        exact ha) _ hσx
    cases hb : xb.2
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      exact singleton_of_decos (orientedLetter_decos _ _)
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      rw [orientedLetter_dualSeg _ hl']

end Ports

end CutGraph

end SymPlGH.Record.Direct
