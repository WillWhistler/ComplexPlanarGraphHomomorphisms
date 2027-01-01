module

public import SymPlGH.Even.Direct.Cut.CutRunLetters
public import SymPlGH.Even.Direct.Cut.CutWordNodes
public import SymPlGH.Even.Direct.MidSegKeys

/-!
# The read caps and read cups of the compiled expression at their keys

Lemmas 14.23 and 14.37 (each segment references a ribbon interval forward or in
reversed dual order; at a turn the word is reversed and dualized; the handle of a decorated word is memoised by node
and orientation), Lemmas 14.22 and 14.36 (the rails are never selected at a block).

* A run is one reference to a node of its slice (`CutReads.runKey`, `CutReads.segSel_of_isRun`); the cup and the cap
  of a rotation read the runs of the port backwards and dualized in the reverse order, then in order (`capReads`,
  `rotReads_eq_capReads`).
* The words of the ribbons at the ports are off the rails (`rail_decoWordAt_port`), so the pieces of the cups and caps
  of the rotations and of the caps of the ribbons carry no rail (`pieceHasRail_portOrigin`).
* The port word of the node of a run reads the letters of its values (`CutReads.pw_runKey`, `CutReads.segWord_runKeys`):
  the run of a word of an owner off the rails at either end reads the word (`valLetters_wordRun`), and the runs of a
  port read the letters at its exposed ends in the order of the port (`valLetters_portSegs`).
* The letter midpoint of a value of two halves with one number of letters lies between them, up to references without
  letters (`refsWithin_halves`, `segWord_capMidKeys`, `segWord_cupMidKeys`).
* At the letter midpoint, the keys of the read cap and of the read cup of a word of an owner off the rails, of a
  rotation and of a ribbon spell the port word (`capMid_owner`, `cupMid_owner`, `capMid_rot`, `cupMid_rot`,
  `capMid_rib`), the values of the keys being any join of the terms of their segments with their references.
* A solution of the cut graph has one value at both ends of every letter of the word of a cup (`pathSol_cup_ends`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Algorithm.Bands
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

namespace CutGraph

/-! ## The read cap and the read cup of one side -/

section OneSide

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **A segment read with the other dual flag.** -/
def flipDual : ReadSeg R → ReadSeg R
  | .lit s => .lit s
  | .run st len rev d g => .run st len rev (!d) g

/-- **A run segment.** -/
def ReadSeg.IsRun : ReadSeg R → Prop
  | .lit _ => False
  | .run _ _ _ _ _ => True

/-- **The segments of a read cap of one side** (Lemma 14.23: at a turn the word is reversed and dualized):
the segments of the side read backwards and dualized, in the reverse order, then the segments in order. -/
def capReads (segs : List (ReadSeg R)) : List (ReadSeg R) := revSegs (segs.map flipDual) ++ segs

namespace CutReads

variable (c : CutReads R)

/-- **The key of a run** in the positions with sharing: the node of its slice in its orientation, its order flag and
the address of the group word of its term. -/
def runKey : ReadSeg R → ℕ × Bool × ℕ
  | .lit _ => (0, false, 0)
  | .run st len rev d g => (runNode (c.runEntry (st, len)).1 (c.runEntry (st, len)).2.1 rev d, rev, c.termAddr g)

/-- The selection of a run segment is the reference of its run key, flipped. -/
theorem segSel_of_isRun {x : ReadSeg R} (hx : x.IsRun) :
    c.segSel x = .ref (c.runKey x).1 (c.runKey x).2.2 (!(c.runKey x).2.1) := by
  cases x with
  | lit s => exact hx.elim
  | run st len rev d g => rfl

/-- The selection of a flipped dual run segment is the reference of its run key. -/
theorem segSel_flipSeg_flipDual {x : ReadSeg R} (hx : x.IsRun) :
    c.segSel (flipSeg (flipDual x)) = .ref (c.runKey x).1 (c.runKey x).2.2 (c.runKey x).2.1 := by
  cases x with
  | lit s => exact hx.elim
  | run st len rev d g =>
      simp only [flipDual, flipSeg, segSel, runKey, Bool.not_not]
      congr 1
      unfold runNode
      cases rev <;> cases d <;> rfl

end CutReads

end OneSide

/-! ## The runs of a port read from either end -/

section PortRuns

variable {L : ExactFieldPresentation} {R : RecordDatum L} (rail : Letter → Bool) (p : MacroState)

/-- **The runs of a port read at the other end flags are the runs with the other dual flags.** -/
theorem portSegs_true (q : ℕ × Bool) (P : AccTerm) :
    portSegs (R := R) rail p q true P = (portSegs rail p q false P).map flipDual := by
  unfold portSegs
  cases portVertex p q with
  | none => rfl
  | some vk =>
      dsimp only
      rw [List.map_map]
      refine List.map_congr_left fun a _ => ?_
      simp only [Function.comp_apply, flipDual]
      congr 1
      cases endBit (endOfPos rail p (Algorithm.Bands.runAt a 0)) <;> rfl

/-- Every port segment is a run. -/
theorem isRun_portSegs (q : ℕ × Bool) (d : Bool) (P : AccTerm) : ∀ x ∈ portSegs (R := R) rail p q d P, x.IsRun := by
  intro x hx
  unfold portSegs at hx
  cases hq : portVertex p q with
  | none =>
      rw [hq] at hx
      exact absurd hx List.not_mem_nil
  | some vk =>
      rw [hq] at hx
      obtain ⟨a, -, rfl⟩ := List.mem_map.mp hx
      trivial

/-- **The cup and the cap of a rotation read the runs of the port backwards and dualized in the reverse order, then in
order: a read cap of one side.** -/
theorem rotReads_eq_capReads (q : ℕ × Bool) (P : AccTerm) :
    revSegs (portSegs (R := R) rail p q true P) ++ portSegs rail p q false P =
      capReads (portSegs rail p q false P) := by
  rw [capReads, portSegs_true]

/-- A word run is a run. -/
theorem isRun_wordRun (vi : ℕ) (r : Recipe) (w n : ℕ) (b rev d : Bool) :
    (wordRun (R := R) rail p vi r w n b rev d).IsRun := trivial

end PortRuns

/-! ## The ports carry no rail -/

section Rails

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K)
  (carries : Fin R.signature.coupons → Bool) (tableSrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (stripL : ℕ → Bool)
  (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (chartL listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool) (p : MacroState)

/-- **The word of the ribbon of a port is off the rails** (Lemma 14.22): every letter of the word of the program at the
address of the ribbon of a port of a vertex, in either orientation, is off the rails, the ports being off the rails. -/
theorem rail_decoWordAt_port
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p)
    (hRl : RailFacts listOne tsrc rail p) (hpr : PortsOff rail p) {q : ℕ × Bool} {vk : ℕ × ℕ}
    (hq : portVertex p q = some vk) (b : Bool) :
    ∀ x ∈ decoWordAt ((termDeco NT listOne tsrc rail p).prog p) ((termDeco NT listOne tsrc rail p).addrOf p q.1) b,
      rail x.1 = false := by
  obtain ⟨v, k⟩ := vk
  obtain ⟨hv, hk, rfl⟩ := portVertex_spec hq
  have he : (portOf p v k).1 ∈ p.1.ribbonNames := port_mem_ribbons hB.segs hv hk
  have hw : (((termDeco NT listOne tsrc rail p).prog p).word
      ((termDeco NT listOne tsrc rail p).addrOf p (portOf p v k).1)).map Prod.fst = macroWord p.1 (portOf p v k).1 := by
    rw [word_eraseDecorated]
    exact words_wrapperAddr (fun _ => terminalDatum listOne tsrc rail NT p) hB.segs.history he
  have hoff : ∀ a ∈ macroWord p.1 (portOf p v k).1, rail a = false := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    have hil : i < portLen p (portOf p v k) := hi
    have hj : ribbonPos p (portOf p v k) i < portLen p (portOf p v k) := by
      unfold ribbonPos
      split_ifs <;> omega
    have hrr : ribbonPos p (portOf p v k) (ribbonPos p (portOf p v k) i) = i := by
      unfold ribbonPos
      split_ifs <;> omega
    have h := hpr v hv k hk _ hj
    unfold portLetter at h
    rw [hrr, List.getD_eq_getElem _ _ hi] at h
    exact h
  intro x hx
  cases b
  · simp only [decoWordAt, Bool.false_eq_true, ↓reduceIte, List.mem_map, List.mem_reverse] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    have hm : t.1 ∈ macroWord p.1 (portOf p v k).1 := by
      rw [← hw]
      exact List.mem_map.mpr ⟨t, ht, rfl⟩
    show rail (dualLetter t.1) = false
    rw [hRl.dual]
    exact hoff _ hm
  · simp only [decoWordAt, ↓reduceIte] at hx
    exact hoff _ (by rw [← hw]; exact List.mem_map.mpr ⟨x, hx, rfl⟩)

/-- **No stretch of the word of the ribbon of a port carries a rail.** -/
theorem railIn_port
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p)
    (hRl : RailFacts listOne tsrc rail p) (hpr : PortsOff rail p) {q : ℕ × Bool} {vk : ℕ × ℕ}
    (hq : portVertex p q = some vk) (b : Bool) (s e : ℕ) :
    railIn ((termDeco NT listOne tsrc rail p).prog p) rail ((termDeco NT listOne tsrc rail p).addrOf p q.1) b s e =
      false := by
  unfold railIn
  rw [List.any_eq_false]
  intro t ht
  rw [rail_decoWordAt_port X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p hB hRl hpr
    hq b t (List.mem_of_mem_drop (List.mem_of_mem_take ht))]
  exact Bool.false_ne_true

/-- **The pieces of the cups and caps of the rotations and of the caps of the ribbons carry no
rail** (Lemma 14.22): they
are stretches of the words of the ribbons of the ports. -/
theorem pieceHasRail_portOrigin
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p)
    (hRl : RailFacts listOne tsrc rail p) (hpr : PortsOff rail p) {o : KeyOrigin} (ho : ∀ v k, o ≠ .word v k) :
    ∀ x ∈ originPieces X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p o,
      pieceHasRail ((termDeco NT listOne tsrc rail p).prog p) rail x = false := by
  have hport : ∀ q, ∀ y ∈ portPieces (R := R) (termDeco NT listOne tsrc rail p) rail p q,
      rawHasRail (termDeco NT listOne tsrc rail p) rail p y = false ∧
        rawHasRail (termDeco NT listOne tsrc rail p) rail p (mirrorPiece (portLen p q) y) = false := by
    intro q y hy
    unfold portPieces at hy
    split at hy
    · rename_i vk hq
      obtain ⟨z, -, rfl⟩ := List.mem_map.mp hy
      simp only [rawHasRail, mirrorPiece]
      exact ⟨railIn_port X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p hB hRl hpr hq
        _ _ _, railIn_port X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p hB hRl hpr hq
        _ _ _⟩
    · exact absurd hy List.not_mem_nil
  have hnum : ∀ ps : List (RawPiece R), (∀ y ∈ ps, rawHasRail (termDeco NT listOne tsrc rail p) rail p y = false) →
      ∀ x ∈ numberPieces 0 ps, pieceHasRail ((termDeco NT listOne tsrc rail p).prog p) rail x = false := by
    intro ps hps x hx
    have hm : pieceHasRail ((termDeco NT listOne tsrc rail p).prog p) rail x ∈
        (numberPieces 0 ps).map (pieceHasRail ((termDeco NT listOne tsrc rail p).prog p) rail) :=
      List.mem_map.mpr ⟨x, hx, rfl⟩
    rw [pieceHasRail_numberPieces (termDeco NT listOne tsrc rail p) rail p 0 ps] at hm
    obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hm
    rw [← hyx]
    exact hps y hy
  cases o with
  | word v k => exact absurd rfl (ho v k)
  | rotCup q P =>
      refine hnum _ fun y hy => ?_
      rcases List.mem_append.mp hy with hy | hy
      · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hy)
        exact (hport q z hz).2
      · exact (hport q y hy).1
  | rotCap q P =>
      refine hnum _ fun y hy => ?_
      rcases List.mem_append.mp hy with hy | hy
      · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hy)
        exact (hport q z hz).2
      · exact (hport q y hy).1
  | ribCap q₀ P₀ q₁ P₁ =>
      refine hnum _ fun y hy => ?_
      rcases List.mem_append.mp hy with hy | hy
      · exact (hport q₀ y hy).1
      · exact (hport q₁ y hy).1

/-- **The length of a word of an owner over the program with the standalone nodes after it** is its number of
segments. -/
theorem len_compactProg_raOf
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p) {i : ℕ}
    (hi : i < p.1.2.2.length) {r : Recipe} (hr : (vertexAt p i).1 = .inr r) {a : ℕ} (ha : a ∈ r.addresses)
    (S : SharedPositions R) :
    (compactProg S ((termDeco NT listOne tsrc rail p).prog p)).len ((termDeco NT listOne tsrc rail p).raOf p a) =
      ((termDeco NT listOne tsrc rail p).segsAt p ((termDeco NT listOne tsrc rail p).raOf p a)).length := by
  have hlt : (termDeco NT listOne tsrc rail p).raOf p a < ((termDeco NT listOne tsrc rail p).prog p).length := by
    obtain ⟨extra, he⟩ := compressDeco_derived_ext (fun _ => terminalDatum listOne tsrc rail NT p) p
    have h := derivedRa_lt_derivedProg (fun _ => terminalDatum listOne tsrc rail NT p) p a
    show derivedRa (fun _ => terminalDatum listOne tsrc rail NT p) p a <
      (compressDeco (derivedProg fun _ => terminalDatum listOne tsrc rail NT p) wrapperAddr p).length
    rw [he]
    simp only [List.length_append, List.length_singleton]
    omega
  rw [← length_decoWordAt_owner X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p hB hi hr
    ha, length_decoWordAt]
  unfold DecoProgram.len
  rw [compactProg, DecoProgram.word_append _ _ hlt]

end Rails

/-! ## The read caps at their keys -/

section Keys

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K) (Dd : ReplayDeco)
  (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (rail : Letter → Bool)
  (p : MacroState)

/-- **The segments of the cap of a word off the rails**: the run of the word at the ends `true` read backwards and
dualized, then the run at the ends `false`. -/
theorem capWordRuns_eq {w : ℕ} (vi : ℕ) (r : Recipe)
    (hrw : railWord rail (portWordAt (Dd.words p) (Dd.raOf p w, false)) = false) :
    ((passReadSegs X NT Dd hpos transportLabel coreOf rail p vi r (.cap w) 0).lookup
        (4 * (Dd.cutsAt p w).length)).getD [] =
      [wordRun rail p vi r w (Dd.segsAt p (Dd.raOf p w)).length true true true,
        wordRun rail p vi r w (Dd.segsAt p (Dd.raOf p w)).length false false false] := by
  simp [passReadSegs, hrw]

end Keys

/-! ## The letters read by the segments -/

section Letters

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **The letters read by a segment off the values**, in the order of the segment: the letters of the values of a run,
dualized when the run is, reversed when it is; no letter at a literal. -/
def valLetters (vals : List (CutVal R)) : ReadSeg R → Word
  | .lit _ => []
  | .run st len rev d _ =>
      if rev then (((vals.drop st).take len).map fun v => if d then dualLetter v.1 else v.1).reverse
      else ((vals.drop st).take len).map fun v => if d then dualLetter v.1 else v.1

/-- **The port word of a node in an orientation is its decorated word in the other orientation, erased.** -/
theorem pw_eraseDecorated (P : DecoProgram) (i : ℕ) (b : Bool) :
    pw (eraseDecorated P) i b = (decoWordAt P i (!b)).map Prod.fst := by
  cases b
  · simp only [pw, portWordAt, Bool.false_eq_true, ↓reduceIte, decoWordAt, Bool.not_false]
    exact (word_eraseDecorated P i).symm
  · simp only [pw, portWordAt, ↓reduceIte, decoWordAt, Bool.not_true, Bool.false_eq_true, WordNode.dualWord,
      ← word_eraseDecorated, List.map_reverse, List.map_map]
    rfl

/-- A slice of a word of decorated letters with the letters of a list of values reads the letters of the values. -/
theorem map_slice_eq {W : List DecoLetter} {V : List (CutVal R)} (h : W.map Prod.fst = V.map Prod.fst)
    (st len : ℕ) (f : Letter → Letter) :
    ((W.drop st).take len).map (fun t => f t.1) = ((V.drop st).take len).map (fun v => f v.1) := by
  have e1 : ((W.drop st).take len).map (fun t => f t.1) = (((W.map Prod.fst).drop st).take len).map f := by
    simp only [List.map_take, List.map_drop, List.map_map]
    rfl
  have e2 : ((V.drop st).take len).map (fun v => f v.1) = (((V.map Prod.fst).drop st).take len).map f := by
    simp only [List.map_take, List.map_drop, List.map_map]
    rfl
  rw [e1, e2, h]

namespace CutReads

variable (c : CutReads R)

/-- **The node of the values carries the letters of the values.** -/
theorem fst_word_rootNode (hroot : c.root < c.wp.length) (leaf : ℕ → R.Perms) :
    (c.trans.1.word c.rootNode).map Prod.fst = (c.vals leaf).map Prod.fst := by
  rw [← c.word_rootNode hroot leaf, List.map_map]
  rfl

/-- **The port word of the node of a run in the orientation of its key reads the letters of its values**, reversed
when the run is, dualized when it is (Lemma 14.34). -/
theorem pw_runKey (hroot : c.root < c.wp.length) {x : ReadSeg R} (hx : x ∈ c.segs) (hxr : x.IsRun)
    (leaf : ℕ → R.Perms) :
    pw (eraseDecorated c.trans.1) (c.runKey x).1 (c.runKey x).2.1 = valLetters (c.vals leaf) x := by
  cases x with
  | lit s => exact hxr.elim
  | run st len rev d g =>
      show pw (eraseDecorated c.trans.1) (runNode (c.runEntry (st, len)).1 (c.runEntry (st, len)).2.1 rev d) rev = _
      rw [pw_eraseDecorated, c.decoWordAt_runNode hroot (c.mem_runKeys_of_run hx) rev d]
      have hl := c.fst_word_rootNode hroot leaf
      unfold runDecoWord valLetters
      cases rev
      · simp only [Bool.false_eq_true, ↓reduceIte, List.map_map]
        exact map_slice_eq hl st len fun a => if d then dualLetter a else a
      · simp only [↓reduceIte, List.map_map, List.map_reverse]
        congr 1
        exact map_slice_eq hl st len fun a => if d then dualLetter a else a

/-- **The word of the keys of runs of the positions with sharing is the word of the letters of their values.** -/
theorem segWord_runKeys (hroot : c.root < c.wp.length) {segs : List (ReadSeg R)} (hs : ∀ x ∈ segs, x ∈ c.segs)
    (hr : ∀ x ∈ segs, x.IsRun) (leaf : ℕ → R.Perms) :
    segWord c.trans.1 (segs.map c.runKey) = segs.flatMap (valLetters (c.vals leaf)) := by
  unfold segWord
  rw [List.map_map, List.flatMap_def]
  congr 1
  exact List.map_congr_left fun x hx => c.pw_runKey hroot (hs x hx) (hr x hx) leaf

end CutReads

end Letters

/-! ## The runs of a word of an owner -/

section WordRuns

variable {L : ExactFieldPresentation} {R : RecordDatum L} {rail : Letter → Bool} {p : MacroState} {Dd : ReplayDeco}

/-- **A run of the first letters of a word of an owner, all off the rails, reads the letters of the
word** (Lemma 14.34):
the values at the coordinates of their ends carry the letters of the program. -/
theorem slice_wordRun {v : CEnd → CutVal R} {vals : List (CutVal R)}
    (hvals : ∀ e ∈ endsOf rail p, vals[cutCoord rail p e false]? = some (v e))
    (hlet : ∀ e ∈ endsOf (fun _ => false) p, (v e).1 = (endLetter Dd p e).1)
    (hnd : (recipeAddrsOf p.1.2.2).Nodup) {vi : ℕ} (hvi : vi < p.1.2.2.length) {r : Recipe}
    (hr : (vertexAt p vi).1 = .inr r) {w : ℕ} (hw : w ∈ r.addresses)
    (hword : ((Dd.prog p).word (Dd.raOf p w)).map Prod.fst = p.1.1.word w) (b : Bool) :
    ∀ n ≤ (p.1.1.word w).length, (∀ j < n, rail (Expr.letterOf p.1.1 (w, j)) = false) →
      ((vals.drop (wordStart rail p vi r w b)).take
          (Expr.retBefore p.1.1 rail r w n - Expr.retBefore p.1.1 rail r w 0)).map Prod.fst =
        (p.1.1.word w).take n := by
  intro n
  induction n with
  | zero => intro _ _; simp
  | succ n ih =>
      intro hn hoff
      have hj : n < (p.1.1.word w).length := by omega
      have hrl : rail (Expr.letterOf p.1.1 (w, n)) = false := hoff n (Nat.lt_succ_self n)
      have hmono := Expr.retBefore_mono (ws := p.1.1) (rail := rail) r w (Nat.zero_le n)
      have hsucc := Expr.retBefore_succ (ws := p.1.1) (rail := rail) r hj hrl
      have hin : CEnd.own (w, n) b ∈ endsOf rail p := (own_mem_endsOf_iff hvi hr hw hj b).mpr hrl
      have hall : CEnd.own (w, n) b ∈ endsOf (fun _ => false) p := own_mem_endsOf_all hvi hr hw hj b
      have hcoord := cutCoord_own_word hnd hvi hr hw hj hrl b
      rw [hsucc, show Expr.retBefore p.1.1 rail r w n + 1 - Expr.retBefore p.1.1 rail r w 0 =
        (Expr.retBefore p.1.1 rail r w n - Expr.retBefore p.1.1 rail r w 0) + 1 by omega, List.take_add_one,
        List.map_append, ih (by omega) fun j hj' => hoff j (by omega), List.take_add_one, List.getElem?_drop,
        ← hcoord, hvals _ hin, List.getElem?_eq_getElem hj]
      congr 1
      simp only [Option.toList_some, List.map_cons, List.map_nil, List.cons.injEq, and_true]
      rw [hlet _ hall]
      simp only [endLetter, decoWordAt, ↓reduceIte]
      have hlen : n < ((Dd.prog p).word (Dd.raOf p w)).length := by
        rw [← List.length_map Prod.fst, hword]
        exact hj
      rw [List.getD_eq_getElem _ _ hlen]
      have h := congrArg (fun l => l[n]?) hword
      simp only [List.getElem?_map, List.getElem?_eq_getElem hlen, List.getElem?_eq_getElem hj, Option.map_some,
        Option.some.injEq] at h
      exact h

/-- **The segment of a word of an owner off the rails, read at the ends `b`, reads the word** (Lemma 14.34). -/
theorem valLetters_wordRun {v : CEnd → CutVal R} {vals : List (CutVal R)}
    (hvals : ∀ e ∈ endsOf rail p, vals[cutCoord rail p e false]? = some (v e))
    (hlet : ∀ e ∈ endsOf (fun _ => false) p, (v e).1 = (endLetter Dd p e).1)
    (hnd : (recipeAddrsOf p.1.2.2).Nodup) {vi : ℕ} (hvi : vi < p.1.2.2.length) {r : Recipe}
    (hr : (vertexAt p vi).1 = .inr r) {w : ℕ} (hw : w ∈ r.addresses)
    (hword : ((Dd.prog p).word (Dd.raOf p w)).map Prod.fst = p.1.1.word w)
    (hoff : ∀ j < (p.1.1.word w).length, rail (Expr.letterOf p.1.1 (w, j)) = false) (b : Bool) :
    valLetters vals (wordRun (R := R) rail p vi r w (p.1.1.word w).length b false false) = p.1.1.word w := by
  have h := slice_wordRun hvals hlet hnd hvi hr hw hword b _ le_rfl hoff
  rw [List.take_of_length_le le_rfl] at h
  simp only [valLetters, wordRun, Bool.false_eq_true, ↓reduceIte]
  exact h

end WordRuns

/-! ## The runs of a port -/

section PortLetters

variable {L : ExactFieldPresentation} {R : RecordDatum L} {rail : Letter → Bool} {p : MacroState}
  {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ}

/-- A slice of a list whose entries are known is the list of those entries. -/
theorem take_drop_eq_map_range {α : Type} {vals : List α} {st : ℕ} {u : ℕ → α} :
    ∀ {l : ℕ}, (∀ t < l, vals[st + t]? = some (u t)) → (vals.drop st).take l = (List.range l).map u
  | 0, _ => by simp
  | l + 1, h => by
      rw [List.take_add_one, take_drop_eq_map_range fun t ht => h t (by omega), List.getElem?_drop,
        h l (by omega), List.range_succ, List.map_append]
      rfl

/-- **A run reads the letters of the values at its coordinates in the order of the run**, dualized when flagged. -/
theorem valLetters_run_eq {vals : List (CutVal R)} (u : ℕ → CutVal R) (N : ℕ) (a : Run)
    (hw : ∀ t < a.2.1, vals[N + runAt a t]? = some (u (runAt a t))) (d : Bool) (g : AccTerm) :
    valLetters vals (.run (N + a.1) a.2.1 a.2.2 d g) =
      (List.range a.2.1).map fun t => if d then dualLetter (u (runAt a t)).1 else (u (runAt a t)).1 := by
  obtain ⟨s, l, b⟩ := a
  dsimp only at hw ⊢
  cases b with
  | false =>
      have hra : ∀ t, runAt (s, l, false) t = s + t := fun t => by simp only [runAt, Bool.false_eq_true, ↓reduceIte]
      simp only [hra] at hw ⊢
      have hs := take_drop_eq_map_range (vals := vals) (st := N + s) (l := l) (u := fun t => u (s + t))
        fun t ht => by rw [Nat.add_assoc]; exact hw t ht
      simp only [valLetters, Bool.false_eq_true, ↓reduceIte, hs, List.map_map]
      rfl
  | true =>
      have hra : ∀ t, runAt (s, l, true) t = s + l - 1 - t := fun t => by simp only [runAt, ↓reduceIte]
      simp only [hra] at hw ⊢
      have hs := take_drop_eq_map_range (vals := vals) (st := N + s) (l := l) (u := fun t => u (s + t))
        fun t ht => by
          have := hw (l - 1 - t) (by omega)
          rwa [show s + l - 1 - (l - 1 - t) = s + t by omega, ← Nat.add_assoc] at this
      simp only [valLetters, ↓reduceIte, hs, List.map_map]
      refine List.ext_getElem (by simp) fun t h1 h2 => ?_
      simp only [List.length_reverse, List.length_map, List.length_range] at h1
      simp only [List.getElem_reverse, List.getElem_map, List.getElem_range, List.length_map, List.length_range,
        Function.comp_apply]
      rw [show s + (l - 1 - t) = s + l - 1 - t by omega]

/-- **The runs of a port, read at their exposed ends, read the letters at the ends in the order of the port** (the
letters of `portSegs_spec`), dualized at an end of end bit `false`. -/
theorem valLetters_portSegs (hF : PortFacts listOne tsrc p) (hRl : RailFacts listOne tsrc rail p)
    (hpr : PortsOff rail p) {w : CEnd → CutVal R} {vals : List (CutVal R)}
    (hvals : ∀ e ∈ endsOf rail p, vals[cutCoord rail p e false]? = some (w e)) {q : ℕ × Bool} {vk : ℕ × ℕ}
    (hq : portVertex p q = some vk) (P : AccTerm) :
    (portSegs (R := R) rail p q false P).flatMap (valLetters vals) =
      (List.range (portLen p q)).map fun i => if endBit (exposedEnd p vk.1 vk.2 i) then
        (w (exposedEnd p vk.1 vk.2 i)).1 else dualLetter (w (exposedEnd p vk.1 vk.2 i)).1 := by
  unfold portSegs
  rw [hq]
  obtain ⟨v, k⟩ := vk
  obtain ⟨hv, hk, rfl⟩ := portVertex_spec hq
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
  rw [List.flatMap_map]
  rw [List.flatMap_congr (fun a ha => valLetters_run_eq (fun y => w (endOfPos rail p y)) (endTotal rail p) a
    (hw a ha) _ P)]
  rw [flatMap_runs_const (fun fl y => if fl then dualLetter (w (endOfPos rail p y)).1 else (w (endOfPos rail p y)).1)
    (fun y => false == endBit (endOfPos rail p y)) (fun a => false == endBit (endOfPos rail p (runAt a 0)))
    _ fun a ha t ht => by rw [hbit a ha t ht], hrl, List.map_map]
  refine List.map_congr_left fun i hi => ?_
  simp only [Function.comp_apply, endOfPos_endPos hF.addrs (hmem i (List.mem_range.mp hi))]
  cases endBit (exposedEnd p v k i) <;> rfl

end PortLetters

/-! ## The halves of the values of the read caps and cups -/

section Halves

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- The references of joined selections are the concatenated references. -/
theorem refs_joinSels {G : Type} : ∀ l : List (DecoSel R G), (joinSels l).refs = l.flatMap DecoSel.refs
  | [] => rfl
  | [x] => by simp [joinSels]
  | x :: y :: rest => by
      rw [joinSels, DecoSel.refs, refs_joinSels (y :: rest), List.flatMap_cons, List.flatMap_cons,
        List.flatMap_cons]

/-- **The word of the reversed keys in the other orientations is the genuine dual of the word of the keys.** -/
theorem segWord_flip_reverse {G : Type} (P : DecoProgram) :
    ∀ ks : List (ℕ × Bool × G),
      segWord P ((ks.map fun k => (k.1, !k.2.1, k.2.2)).reverse) = WordNode.dualWord (segWord P ks)
  | [] => rfl
  | k :: ks => by
      have ih := segWord_flip_reverse P ks
      unfold segWord at ih ⊢
      simp only [List.map_cons, List.reverse_cons, List.map_append, List.flatten_append, List.flatten_cons,
        List.map_nil, List.flatten_nil, List.append_nil, WordNode.dualWord_append] at ih ⊢
      rw [ih]
      congr 1
      cases k.2.1 <;> simp [pw, portWordAt, WordNode.dualWord, Function.comp_def]

namespace CutReads

variable (c : CutReads R)

/-- The references of the selection of a run segment are its run key, flipped. -/
theorem refs_segSel_of_isRun {x : ReadSeg R} (hx : x.IsRun) :
    (c.segSel x).refs = [((c.runKey x).1, (c.runKey x).2.2, !(c.runKey x).2.1)] := by
  rw [c.segSel_of_isRun hx]
  rfl

/-- The references of runs are their keys with the other orientation flags. -/
theorem refs_runs {segs : List (ReadSeg R)} (h : ∀ x ∈ segs, x.IsRun) :
    (segs.map c.segSel).flatMap DecoSel.refs =
      segs.map fun x => ((c.runKey x).1, (c.runKey x).2.2, !(c.runKey x).2.1) := by
  induction segs with
  | nil => rfl
  | cons x segs ih =>
      rw [List.map_cons, List.flatMap_cons, c.refs_segSel_of_isRun (h x List.mem_cons_self),
        ih fun y hy => h y (List.mem_cons_of_mem _ hy)]
      rfl

/-- The references of runs read backwards and dualized in the reverse order are their keys, in the reverse order. -/
theorem refs_revSegs_flipDual {segs : List (ReadSeg R)} (h : ∀ x ∈ segs, x.IsRun) :
    ((revSegs (segs.map flipDual)).map c.segSel).flatMap DecoSel.refs =
      (segs.map fun x => ((c.runKey x).1, (c.runKey x).2.2, (c.runKey x).2.1)).reverse := by
  induction segs with
  | nil => rfl
  | cons x segs ih =>
      have hr : revSegs ((x :: segs).map flipDual) = revSegs (segs.map flipDual) ++ [flipSeg (flipDual x)] := by
        simp only [revSegs, List.map_cons, List.reverse_cons]
      rw [hr, List.map_append, List.flatMap_append, ih fun y hy => h y (List.mem_cons_of_mem _ hy)]
      simp only [List.map_cons, List.map_nil, List.reverse_cons, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      congr 1
      rw [c.segSel_flipSeg_flipDual (h x List.mem_cons_self)]
      rfl

/-- **The value of a read cap of one side has the keys of its runs as its second half**, and their duals in the
reverse order as its first half. -/
theorem refs_capReads {segs : List (ReadSeg R)} (h : ∀ x ∈ segs, x.IsRun) :
    ((capReads segs).map c.segSel).flatMap DecoSel.refs =
      (segs.map fun x => ((c.runKey x).1, (c.runKey x).2.2, (c.runKey x).2.1)).reverse ++
        segs.map fun x => ((c.runKey x).1, (c.runKey x).2.2, !(c.runKey x).2.1) := by
  rw [capReads, List.map_append, List.flatMap_append, c.refs_revSegs_flipDual h, c.refs_runs h]

end CutReads

end Halves

/-! ## The words of the keys of the runs at a terminal state -/

section Spelling

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K)
  (carries : Fin R.signature.coupons → Bool) (tableSrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (stripL : ℕ → Bool)
  (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (chartL listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool) (p : MacroState)

include T hpos in
/-- **The values of the reads of the cut graph carry the letters of the program** (Lemma 14.34): at every leaf
assignment there is a solution whose values are the values of the reads at the coordinates of the ends off the rails,
and whose letters at all ends are the letters of the program there. -/
theorem exists_vals_letters
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p)
    (hC : CutGraphCorrect X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p)
    (hE : PartnersClosed NT (termDeco NT listOne tsrc rail p) rail listOne tsrc p)
    (hF : PortFacts listOne tsrc p) (hRl : RailFacts listOne tsrc rail p) (hpr : PortsOff rail p)
    (hseg : ∀ v < p.1.2.2.length, ∀ r, (vertexAt p v).1 = .inr r → ∀ a ∈ r.addresses,
      ((termDeco NT listOne tsrc rail p).segsAt p ((termDeco NT listOne tsrc rail p).raOf p a)).length =
        (p.1.1.word a).length)
    (TP : TablePieces listOne tsrc) {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hss : StartsList NT (termDeco NT listOne tsrc rail p) rail listOne tsrc p ss)
    (hrd : ReadsList NT (termDeco NT listOne tsrc rail p) p rd) (leaf : ℕ → R.Perms) :
    ∃ v : CEnd → CutVal R,
      (∀ e ∈ endsOf rail p, ((cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail
        listOne tsrc p TP ss rd).vals leaf)[cutCoord rail p e false]? = some (v e)) ∧
      ∀ e ∈ endsOf (fun _ => false) p, (v e).1 = (endLetter (termDeco NT listOne tsrc rail p) p e).1 := by
  obtain ⟨v, hv, hvals⟩ := vals_cutReadsOf X NT T _ hpos transportLabel coreOf rail listOne tsrc p TP hseg hss hrd hC
    hE hF hRl hpr leaf
  have hstarts : ∀ e ∈ endsOf (fun _ => false) p, ∃ s ∈ endsOf (fun _ => false) p,
      CutStart NT (termDeco NT listOne tsrc rail p) rail listOne tsrc p s ∧
        Linked NT (termDeco NT listOne tsrc rail p) rail listOne tsrc p e s := fun e he => by
    obtain ⟨s, hs, hst, hl, -⟩ := hC.starts e he
    exact ⟨s, hs, hst, hl⟩
  exact ⟨v, hvals, letters_pathSol X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne tsrc rail p
    hB hstarts hv⟩

/-- **The word of the program at the address of a word of an owner is the word.** -/
theorem word_raOf_owner {v : ℕ} (hv : v < p.1.2.2.length) {r : Recipe} (hr : (vertexAt p v).1 = .inr r) {w : ℕ}
    (hw : w ∈ r.addresses) :
    (((termDeco NT listOne tsrc rail p).prog p).word ((termDeco NT listOne tsrc rail p).raOf p w)).map Prod.fst =
      p.1.1.word w := by
  rw [word_eraseDecorated]
  exact words_derivedRa (fun _ => terminalDatum listOne tsrc rail NT p) p
    (recipeAddrs_of_owner (vertexAt_mem p hv) hr hw)

include T hpos in
/-- **The key of the run of a word of an owner off the rails spells the word** (Lemma 14.34): the run of the word at
either end, read forward, is one reference whose node reads the letters of the word. -/
theorem segWord_ownerRun
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p)
    (hC : CutGraphCorrect X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p)
    (hE : PartnersClosed NT (termDeco NT listOne tsrc rail p) rail listOne tsrc p)
    (hF : PortFacts listOne tsrc p) (hRl : RailFacts listOne tsrc rail p) (hpr : PortsOff rail p)
    (hseg : ∀ v < p.1.2.2.length, ∀ r, (vertexAt p v).1 = .inr r → ∀ a ∈ r.addresses,
      ((termDeco NT listOne tsrc rail p).segsAt p ((termDeco NT listOne tsrc rail p).raOf p a)).length =
        (p.1.1.word a).length)
    (TP : TablePieces listOne tsrc) {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hss : StartsList NT (termDeco NT listOne tsrc rail p) rail listOne tsrc p ss)
    (hrd : ReadsList NT (termDeco NT listOne tsrc rail p) p rd) {vi : ℕ} (hvi : vi < p.1.2.2.length) {r : Recipe}
    (hr : (vertexAt p vi).1 = .inr r) {w : ℕ} (hw : w ∈ r.addresses)
    (hoff : ∀ j < (p.1.1.word w).length, rail (Expr.letterOf p.1.1 (w, j)) = false) (b : Bool)
    (hmem : wordRun rail p vi r w ((termDeco NT listOne tsrc rail p).segsAt p
      ((termDeco NT listOne tsrc rail p).raOf p w)).length b false false ∈
        (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss
          rd).segs) :
    segWord (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss
        rd).trans.1 [(cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc
          p TP ss rd).runKey (wordRun rail p vi r w ((termDeco NT listOne tsrc rail p).segsAt p
            ((termDeco NT listOne tsrc rail p).raOf p w)).length b false false)] =
      p.1.1.word w := by
  obtain ⟨v, hvals, hlet⟩ := exists_vals_letters X NT T carries tableSrc stripL hpos transportLabel coreOf chartL
    listOne tsrc rail p hB hC hE hF hRl hpr hseg TP hss hrd (fun _ => 1)
  have h := CutReads.segWord_runKeys _ (root_cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel
    coreOf rail listOne tsrc p TP (ss := ss) (rd := rd)) (segs := [wordRun rail p vi r w
      ((termDeco NT listOne tsrc rail p).segsAt p ((termDeco NT listOne tsrc rail p).raOf p w)).length b false false])
    (fun x hx => by rw [List.mem_singleton.mp hx]; exact hmem)
    (fun x hx => by rw [List.mem_singleton.mp hx]; exact isRun_wordRun rail p vi r w _ b false false) (fun _ => 1)
  rw [List.map_singleton, List.flatMap_singleton] at h
  rw [h, hseg vi hvi r hr w hw]
  exact valLetters_wordRun hvals hlet hB.segs.nodup hvi hr hw
    (word_raOf_owner NT listOne tsrc rail p hvi hr hw) hoff b

include T hpos in
/-- **The keys of the runs of a port of a vertex spell the word of the port in its orientation** (Lemma 14.34): the
letters at the exposed ends of the port, read at the values of the runs. -/
theorem segWord_portRuns
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p)
    (hC : CutGraphCorrect X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p)
    (hE : PartnersClosed NT (termDeco NT listOne tsrc rail p) rail listOne tsrc p)
    (hF : PortFacts listOne tsrc p) (hRl : RailFacts listOne tsrc rail p) (hpr : PortsOff rail p)
    (hseg : ∀ v < p.1.2.2.length, ∀ r, (vertexAt p v).1 = .inr r → ∀ a ∈ r.addresses,
      ((termDeco NT listOne tsrc rail p).segsAt p ((termDeco NT listOne tsrc rail p).raOf p a)).length =
        (p.1.1.word a).length)
    (TP : TablePieces listOne tsrc) {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hss : StartsList NT (termDeco NT listOne tsrc rail p) rail listOne tsrc p ss)
    (hrd : ReadsList NT (termDeco NT listOne tsrc rail p) p rd) {q : ℕ × Bool} {vk : ℕ × ℕ}
    (hq : portVertex p q = some vk) (P : AccTerm)
    (hmem : ∀ x ∈ portSegs (R := R) rail p q false P,
      x ∈ (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss
        rd).segs) :
    segWord (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss
        rd).trans.1 ((portSegs rail p q false P).map (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos
          transportLabel coreOf rail listOne tsrc p TP ss rd).runKey) =
      (decoWordAt ((termDeco NT listOne tsrc rail p).prog p) ((termDeco NT listOne tsrc rail p).addrOf p q.1)
        (!q.2)).map Prod.fst := by
  obtain ⟨v, hvals, hlet⟩ := exists_vals_letters X NT T carries tableSrc stripL hpos transportLabel coreOf chartL
    listOne tsrc rail p hB hC hE hF hRl hpr hseg TP hss hrd (fun _ => 1)
  rw [CutReads.segWord_runKeys _ (root_cutReadsOf X NT T _ hpos transportLabel coreOf rail listOne tsrc p TP) hmem
    (isRun_portSegs rail p q false P) (fun _ => 1), valLetters_portSegs hF hRl hpr hvals hq P,
    portWord_endLetters X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne tsrc rail p hB hq]
  obtain ⟨u, k⟩ := vk
  obtain ⟨hu, hk, hqe⟩ := portVertex_spec hq
  refine List.map_congr_left fun i hi => ?_
  have hi' : i < portLen p (portOf p u k) := by rw [hqe]; exact List.mem_range.mp hi
  have he := mem_endsOf_all (exposedEnd_mem hF hRl hu hk hi' (hpr u hu k hk i hi'))
  rw [hlet _ he]

end Spelling

/-! ## The segment halves of the values at the read caps and cups -/

section KeyHalves

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K)
  (carries : Fin R.signature.coupons → Bool) (tableSrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (stripL : ℕ → Bool)
  (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (chartL listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool) (p : MacroState)

/-- The dual of the letters of a node read in an orientation are its letters read in the other orientation. -/
theorem dualWord_letters_decoWordAt (P : DecoProgram) (i : ℕ) (b : Bool) :
    WordNode.dualWord ((decoWordAt P i (!b)).map Prod.fst) = (decoWordAt P i b).map Prod.fst := by
  rw [letters_decoWordAt_not]
  simp only [WordNode.dualWord, List.reverse_reverse, List.map_map]
  refine List.map_congr_left fun x _ => ?_
  simp

/-- **The segments of the read cup of a word of an owner**: the run of the word at the ends `true`, then the run at the
ends `false` read backwards and dualized. -/
theorem cupWordRuns_eq (Dd : ReplayDeco) {w : ℕ} (vi : ℕ) (r : Recipe) :
    ((passReadSegs X NT Dd hpos transportLabel coreOf rail p vi r (.cup w) 0).lookup 0).getD [] =
      [wordRun rail p vi r w (Dd.segsAt p (Dd.raOf p w)).length true false false,
        wordRun rail p vi r w (Dd.segsAt p (Dd.raOf p w)).length false true true] := by
  simp [passReadSegs]

/-- **The values of the keys of the positions with sharing are the segments of the keys joined by `J`.** -/
def CutReads.BuildJoins (c : CutReads R) (J : List (DecoSel R ℕ) → DecoSel R ℕ) : Prop :=
  ∀ off, c.build.turns.lookup off = (c.keys.lookup off).map fun segs => J (segs.map c.segSel)

/-- **The positions with sharing join the values of the keys by `joinSels`.** -/
theorem CutReads.buildJoins_joinSels (c : CutReads R) : c.BuildJoins joinSels := fun off => lookup_build_turns c off

/-- **The segments of a key of the tracking elimination are segments of the reads.** -/
theorem originSegs_mem_segs (TP : TablePieces listOne tsrc) (ss : List CEnd) (rd : ℕ → ℕ → List (ℕ × ℕ))
    {off : ℕ} {o : KeyOrigin}
    (hk : (finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.1.lookup off =
      some o) :
    ∀ x ∈ originSegs X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p o,
      x ∈ (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss
        rd).segs := by
  intro x hx
  refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨(off, originSegs X NT (termDeco NT listOne tsrc rail p) hpos
    transportLabel coreOf rail p o), ?_, hx⟩)
  exact List.mem_map.mpr ⟨(off, o), mem_of_lookup _ off o hk, rfl⟩

/-- **The value of the positions with sharing at a key reads the references of the segments of its origin**, the key
values joined by `J`, whose references are those of the joined values. -/
theorem refs_buildKey (TP : TablePieces listOne tsrc) (ss : List CEnd) (rd : ℕ → ℕ → List (ℕ × ℕ))
    (J : List (DecoSel R ℕ) → DecoSel R ℕ) (hJ : ∀ l, (J l).refs = l.flatMap DecoSel.refs)
    (hbuild : (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss
      rd).BuildJoins J)
    {off : ℕ} {o : KeyOrigin}
    (hk : (finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.1.lookup off =
      some o) :
    (((cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss
        rd).build.turns.lookup off).getD (.lit [])).refs =
      ((originSegs X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p o).map (cutReadsOf X NT T
        (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss rd).segSel).flatMap
          DecoSel.refs := by
  have hkeys : (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss
      rd).keys.lookup off = some (originSegs X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p
        o) := by
    show ((finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.1.map fun t =>
      (t.1, originSegs X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p t.2)).lookup off = _
    rw [lookup_map_snd, hk, Option.map_some]
  rw [hbuild off, hkeys, Option.map_some, Option.getD_some, hJ]

end KeyHalves

/-! ## The letter midpoint of a value of two halves -/

section MidSplit

variable {L : ExactFieldPresentation} {R : RecordDatum L} {G : Type}

/-- **The references within the letters of a first half**: the count stops inside the first half, and only references
without letters remain of it after the count. -/
theorem refsWithin_halves (len : ℕ → ℕ) : ∀ (xs ys : List (ℕ × G × Bool)), ∃ i ≤ xs.length,
    refsWithin len (xs.map fun r => len r.1).sum (xs ++ ys) = i ∧ ∀ r ∈ xs.drop i, len r.1 = 0
  | [], ys => ⟨0, le_rfl, by cases ys <;> simp [refsWithin], by simp⟩
  | r :: xs, ys => by
      by_cases h0 : ((r :: xs).map fun r => len r.1).sum = 0
      · refine ⟨0, Nat.zero_le _, ?_, fun r' hr' => ?_⟩
        · rw [List.cons_append]
          simp only [refsWithin, h0, ↓reduceIte]
        · rw [List.drop_zero] at hr'
          exact List.sum_eq_zero_iff.mp h0 _ (List.mem_map.mpr ⟨r', hr', rfl⟩)
      · obtain ⟨i, hi, he, hz⟩ := refsWithin_halves len xs ys
        simp only [List.map_cons, List.sum_cons] at h0
        refine ⟨i + 1, by simp only [List.length_cons]; omega, ?_, ?_⟩
        · rw [List.cons_append]
          simp only [refsWithin, List.map_cons, List.sum_cons, h0, ↓reduceIte, Nat.add_sub_cancel_left, he]
        · simpa only [List.drop_succ_cons] using hz

/-- The segment word of a concatenation of keys is the concatenation of segment words. -/
theorem segWord_append' (P : DecoProgram) (ks ks' : List (ℕ × Bool × G)) :
    segWord P (ks ++ ks') = segWord P ks ++ segWord P ks' := by
  simp [segWord]

/-- **Keys on nodes without letters spell nothing.** -/
theorem segWord_eq_nil_of_len {P : DecoProgram} {ks : List (ℕ × Bool × G)} (h : ∀ k ∈ ks, P.len k.1 = 0) :
    segWord P ks = [] := by
  rw [← List.length_eq_zero_iff, length_segWord]
  exact List.sum_eq_zero_iff.mpr fun x hx => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
    exact h k hk

/-- The number of letters of references is the length of the word of their keys. -/
theorem sum_len_eq_length_segWord (P : DecoProgram) (xs : List (ℕ × G × Bool)) :
    (xs.map fun r => P.len r.1).sum = (segWord P (xs.map fun r => (r.1, !r.2.2, r.2.1))).length := by
  rw [length_segWord, List.map_map]
  rfl

/-- The middle references of a selection split into two parts of equal length are the references
within the split. -/
theorem midRefs_eq_refsWithin {P : DecoProgram} {σ : DecoSel R G} {xs ys : List (ℕ × G × Bool)}
    (h : σ.refs = xs ++ ys) (hsum : (xs.map fun r => P.len r.1).sum = (ys.map fun r => P.len r.1).sum) :
    midRefs P.len σ = refsWithin P.len (xs.map fun r => P.len r.1).sum (xs ++ ys) := by
  have e : (σ.refs.map fun r => P.len r.1).sum / 2 = (xs.map fun r => P.len r.1).sum := by
    rw [h, List.map_append, List.sum_append, ← hsum]
    omega
  rw [midRefs, e, h]

/-- **At the letter midpoint of a value of two halves with one number of letters, the keys of the read cap spell the
keys of the second half** (Lemma 14.37), the references without letters spelling nothing. -/
theorem segWord_capMidKeys {P : DecoProgram} {σ : DecoSel R G} {xs ys : List (ℕ × G × Bool)}
    (h : σ.refs = xs ++ ys) (hsum : (xs.map fun r => P.len r.1).sum = (ys.map fun r => P.len r.1).sum) :
    segWord P (capMidKeys P.len σ) = segWord P (ys.map fun r => (r.1, !r.2.2, r.2.1)) := by
  obtain ⟨i, hi, he, hz⟩ := refsWithin_halves P.len xs ys
  rw [capMidKeys, midRefs_eq_refsWithin h hsum, he, h, List.drop_append_of_le_length hi, List.map_append,
    segWord_append', segWord_eq_nil_of_len (fun k hk => by obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hk; exact hz r hr),
    List.nil_append]

/-- **At the letter midpoint of a value of two halves with one number of letters, the keys of the read cup spell the
keys of the first half** (Lemma 14.37). -/
theorem segWord_cupMidKeys {P : DecoProgram} {σ : DecoSel R G} {xs ys : List (ℕ × G × Bool)}
    (h : σ.refs = xs ++ ys) (hsum : (xs.map fun r => P.len r.1).sum = (ys.map fun r => P.len r.1).sum) :
    segWord P (cupMidKeys P.len σ) = segWord P (xs.map fun r => (r.1, !r.2.2, r.2.1)) := by
  obtain ⟨i, hi, he, hz⟩ := refsWithin_halves P.len xs ys
  rw [cupMidKeys, midRefs_eq_refsWithin h hsum, he, h, List.take_append_of_le_length hi]
  conv_rhs => rw [← List.take_append_drop i xs]
  rw [List.map_append, segWord_append', segWord_eq_nil_of_len (ks := (xs.drop i).map fun r => (r.1, !r.2.2, r.2.1))
    (fun k hk => by obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hk; exact hz r hr), List.append_nil]

end MidSplit

/-! ## The segment halves of the values at the read caps and cups -/

section MidFacts

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- Unflipping the references of runs gives their run keys. -/
theorem CutReads.unflip_refs_runs (c : CutReads R) (segs : List (ReadSeg R)) :
    ((segs.map fun x => ((c.runKey x).1, (c.runKey x).2.2, !(c.runKey x).2.1)).map
      fun r => (r.1, !r.2.2, r.2.1)) = segs.map c.runKey := by
  simp only [List.map_map]
  refine List.map_congr_left fun x _ => ?_
  simp

/-- **The word of the key of one run of the positions with sharing reads the letters of the run.** -/
theorem CutReads.segWord_runKey_single (c : CutReads R) (hroot : c.root < c.wp.length) {x : ReadSeg R}
    (hx : x ∈ c.segs) (hxr : x.IsRun) (leaf : ℕ → R.Perms) :
    segWord c.trans.1 [c.runKey x] = valLetters (c.vals leaf) x := by
  have h := c.segWord_runKeys hroot (segs := [x]) (fun y hy => by rw [List.mem_singleton.mp hy]; exact hx)
    (fun y hy => by rw [List.mem_singleton.mp hy]; exact hxr) leaf
  rwa [List.map_singleton, List.flatMap_singleton] at h

variable {rail : Letter → Bool} {p : MacroState} {Dd : ReplayDeco} in
/-- **A run of a word of an owner off the rails, in any orientation, has the letters of the word in number.** -/
theorem length_valLetters_wordRun {v : CEnd → CutVal R} {vals : List (CutVal R)}
    (hvals : ∀ e ∈ endsOf rail p, vals[cutCoord rail p e false]? = some (v e))
    (hlet : ∀ e ∈ endsOf (fun _ => false) p, (v e).1 = (endLetter Dd p e).1)
    (hnd : (recipeAddrsOf p.1.2.2).Nodup) {vi : ℕ} (hvi : vi < p.1.2.2.length) {r : Recipe}
    (hr : (vertexAt p vi).1 = .inr r) {w : ℕ} (hw : w ∈ r.addresses)
    (hword : ((Dd.prog p).word (Dd.raOf p w)).map Prod.fst = p.1.1.word w)
    (hoff : ∀ j < (p.1.1.word w).length, rail (Expr.letterOf p.1.1 (w, j)) = false) (b rev d : Bool) :
    (valLetters vals (wordRun (R := R) rail p vi r w (p.1.1.word w).length b rev d)).length =
      (p.1.1.word w).length := by
  have h := slice_wordRun hvals hlet hnd hvi hr hw hword b _ le_rfl hoff
  rw [List.take_of_length_le le_rfl] at h
  have hl := congrArg List.length h
  rw [List.length_map] at hl
  cases rev
  · simp only [valLetters, wordRun, Bool.false_eq_true, ↓reduceIte, List.length_map]
    exact hl
  · simp only [valLetters, wordRun, ↓reduceIte, List.length_reverse, List.length_map]
    exact hl

end MidFacts

section MidKinds

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K)
  (carries : Fin R.signature.coupons → Bool) (tableSrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (stripL : ℕ → Bool)
  (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (chartL listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool) (p : MacroState)

include T hpos in
/-- **At the read cap of a word of an owner off the rails, the keys of the read cap at the letter midpoint spell the
word** (Lemmas 14.34 and 14.37): the value reads the run of the word at the ends `true` reversed and
dualized, then the run at
the ends `false`, both with the letters of the word in number. -/
theorem capMid_owner
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p)
    (hC : CutGraphCorrect X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p)
    (hE : PartnersClosed NT (termDeco NT listOne tsrc rail p) rail listOne tsrc p)
    (hF : PortFacts listOne tsrc p) (hRl : RailFacts listOne tsrc rail p) (hpr : PortsOff rail p)
    (hseg : ∀ v < p.1.2.2.length, ∀ r, (vertexAt p v).1 = .inr r → ∀ a ∈ r.addresses,
      ((termDeco NT listOne tsrc rail p).segsAt p ((termDeco NT listOne tsrc rail p).raOf p a)).length =
        (p.1.1.word a).length)
    (TP : TablePieces listOne tsrc) {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hss : StartsList NT (termDeco NT listOne tsrc rail p) rail listOne tsrc p ss)
    (hrd : ReadsList NT (termDeco NT listOne tsrc rail p) p rd) (J : List (DecoSel R ℕ) → DecoSel R ℕ)
    (hJ : ∀ l, (J l).refs = l.flatMap DecoSel.refs)
    (hbuild : (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss
      rd).BuildJoins J)
    {off v k : ℕ} {r : Recipe} {w : ℕ}
    (hk : (finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.1.lookup off =
      some (.word v k))
    (hr : (vertexAt p v).1 = .inr r) (hw : Expr.cap w ∈ leavesOf r)
    (hsegs : originSegs X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p (.word v k) =
      ((passReadSegs X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p v r (.cap w) 0).lookup
        (4 * ((termDeco NT listOne tsrc rail p).cutsAt p w).length)).getD [])
    (hrw : railWord rail (portWordAt ((termDeco NT listOne tsrc rail p).words p)
      ((termDeco NT listOne tsrc rail p).raOf p w, false)) = false)
    (hoff : ∀ j < (p.1.1.word w).length, rail (Expr.letterOf p.1.1 (w, j)) = false) :
    segWord (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss
        rd).trans.1 (capMidKeys (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail
          listOne tsrc p TP ss rd).trans.1.len (((cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos
            transportLabel coreOf rail listOne tsrc p TP ss rd).build.turns.lookup off).getD (.lit []))) =
      p.1.1.word w := by
  set c := cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss rd
    with hc
  have hroot := root_cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p
    TP (ss := ss) (rd := rd)
  have hvi := lt_of_vertexAt_inr hr
  have hwa : w ∈ r.addresses := addresses_of_mem_leavesOf hw w (by simp [Expr.addresses])
  have hσ := refs_buildKey X NT T hpos transportLabel coreOf listOne tsrc rail p TP ss rd J hJ hbuild hk
  have hruns := capWordRuns_eq X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p v r hrw
  have hmem := originSegs_mem_segs X NT T hpos transportLabel coreOf listOne tsrc rail p TP ss rd hk
  rw [hsegs, hruns] at hσ hmem
  set n := ((termDeco NT listOne tsrc rail p).segsAt p ((termDeco NT listOne tsrc rail p).raOf p w)).length with hn
  have hx : wordRun rail p v r w n true true true ∈ c.segs := hmem _ (by simp)
  have hy : wordRun rail p v r w n false false false ∈ c.segs := hmem _ (by simp)
  rw [c.refs_runs (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro z (rfl | rfl) <;> trivial),
    show [wordRun rail p v r w n true true true, wordRun rail p v r w n false false false] =
      [wordRun rail p v r w n true true true] ++ [wordRun rail p v r w n false false false] from rfl,
    List.map_append] at hσ
  obtain ⟨u, hvals, hlet⟩ := exists_vals_letters X NT T carries tableSrc stripL hpos transportLabel coreOf chartL
    listOne tsrc rail p hB hC hE hF hRl hpr hseg TP hss hrd (fun _ => 1)
  have hword := word_raOf_owner NT listOne tsrc rail p hvi hr hwa
  have hnw : n = (p.1.1.word w).length := hseg v hvi r hr w hwa
  have hlen : ∀ b rev d, wordRun rail p v r w n b rev d ∈ c.segs →
      (segWord c.trans.1 [c.runKey (wordRun rail p v r w n b rev d)]).length = (p.1.1.word w).length := by
    intro b rev d hm
    rw [c.segWord_runKey_single hroot hm trivial (fun _ => 1), hnw]
    exact length_valLetters_wordRun hvals hlet hB.segs.nodup hvi hr hwa hword hoff b rev d
  have e1 : (([wordRun rail p v r w n true true true].map fun x =>
      ((c.runKey x).1, (c.runKey x).2.2, !(c.runKey x).2.1)).map fun r => c.trans.1.len r.1).sum =
        (p.1.1.word w).length := by
    rw [sum_len_eq_length_segWord, c.unflip_refs_runs]
    exact hlen _ _ _ hx
  have e2 : (([wordRun rail p v r w n false false false].map fun x =>
      ((c.runKey x).1, (c.runKey x).2.2, !(c.runKey x).2.1)).map fun r => c.trans.1.len r.1).sum =
        (p.1.1.word w).length := by
    rw [sum_len_eq_length_segWord, c.unflip_refs_runs]
    exact hlen _ _ _ hy
  rw [segWord_capMidKeys hσ (e1.trans e2.symm), c.unflip_refs_runs]
  exact segWord_ownerRun X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne tsrc rail p hB hC hE
    hF hRl hpr hseg TP hss hrd hvi hr hwa hoff false hy

include T hpos in
/-- **At the read cup of a word of an owner off the rails, the keys of the read cup at the letter midpoint spell the
word** (Lemmas 14.34 and 14.37): the value reads the run of the word at the ends `true`, then the
run at the ends `false`
reversed and dualized, both with the letters of the word in number. -/
theorem cupMid_owner
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p)
    (hC : CutGraphCorrect X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p)
    (hE : PartnersClosed NT (termDeco NT listOne tsrc rail p) rail listOne tsrc p)
    (hF : PortFacts listOne tsrc p) (hRl : RailFacts listOne tsrc rail p) (hpr : PortsOff rail p)
    (hseg : ∀ v < p.1.2.2.length, ∀ r, (vertexAt p v).1 = .inr r → ∀ a ∈ r.addresses,
      ((termDeco NT listOne tsrc rail p).segsAt p ((termDeco NT listOne tsrc rail p).raOf p a)).length =
        (p.1.1.word a).length)
    (TP : TablePieces listOne tsrc) {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hss : StartsList NT (termDeco NT listOne tsrc rail p) rail listOne tsrc p ss)
    (hrd : ReadsList NT (termDeco NT listOne tsrc rail p) p rd) (J : List (DecoSel R ℕ) → DecoSel R ℕ)
    (hJ : ∀ l, (J l).refs = l.flatMap DecoSel.refs)
    (hbuild : (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss
      rd).BuildJoins J)
    {off v k : ℕ} {r : Recipe} {w : ℕ}
    (hk : (finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.1.lookup off =
      some (.word v k))
    (hr : (vertexAt p v).1 = .inr r) (hw : Expr.cup w ∈ leavesOf r)
    (hsegs : originSegs X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p (.word v k) =
      ((passReadSegs X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p v r (.cup w) 0).lookup
        0).getD [])
    (hoff : ∀ j < (p.1.1.word w).length, rail (Expr.letterOf p.1.1 (w, j)) = false) :
    segWord (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss
        rd).trans.1 (cupMidKeys (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail
          listOne tsrc p TP ss rd).trans.1.len (((cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos
            transportLabel coreOf rail listOne tsrc p TP ss rd).build.turns.lookup off).getD (.lit []))) =
      p.1.1.word w := by
  set c := cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss rd
    with hc
  have hroot := root_cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p
    TP (ss := ss) (rd := rd)
  have hvi := lt_of_vertexAt_inr hr
  have hwa : w ∈ r.addresses := addresses_of_mem_leavesOf hw w (by simp [Expr.addresses])
  have hσ := refs_buildKey X NT T hpos transportLabel coreOf listOne tsrc rail p TP ss rd J hJ hbuild hk
  have hruns := cupWordRuns_eq X NT hpos transportLabel coreOf rail p (termDeco NT listOne tsrc rail p) (w := w) v r
  have hmem := originSegs_mem_segs X NT T hpos transportLabel coreOf listOne tsrc rail p TP ss rd hk
  rw [hsegs, hruns] at hσ hmem
  set n := ((termDeco NT listOne tsrc rail p).segsAt p ((termDeco NT listOne tsrc rail p).raOf p w)).length with hn
  have hx : wordRun rail p v r w n true false false ∈ c.segs := hmem _ (by simp)
  have hy : wordRun rail p v r w n false true true ∈ c.segs := hmem _ (by simp)
  rw [c.refs_runs (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro z (rfl | rfl) <;> trivial),
    show [wordRun rail p v r w n true false false, wordRun rail p v r w n false true true] =
      [wordRun rail p v r w n true false false] ++ [wordRun rail p v r w n false true true] from rfl,
    List.map_append] at hσ
  obtain ⟨u, hvals, hlet⟩ := exists_vals_letters X NT T carries tableSrc stripL hpos transportLabel coreOf chartL
    listOne tsrc rail p hB hC hE hF hRl hpr hseg TP hss hrd (fun _ => 1)
  have hword := word_raOf_owner NT listOne tsrc rail p hvi hr hwa
  have hnw : n = (p.1.1.word w).length := hseg v hvi r hr w hwa
  have hlen : ∀ b rev d, wordRun rail p v r w n b rev d ∈ c.segs →
      (segWord c.trans.1 [c.runKey (wordRun rail p v r w n b rev d)]).length = (p.1.1.word w).length := by
    intro b rev d hm
    rw [c.segWord_runKey_single hroot hm trivial (fun _ => 1), hnw]
    exact length_valLetters_wordRun hvals hlet hB.segs.nodup hvi hr hwa hword hoff b rev d
  have e1 : (([wordRun rail p v r w n true false false].map fun x =>
      ((c.runKey x).1, (c.runKey x).2.2, !(c.runKey x).2.1)).map fun r => c.trans.1.len r.1).sum =
        (p.1.1.word w).length := by
    rw [sum_len_eq_length_segWord, c.unflip_refs_runs]
    exact hlen _ _ _ hx
  have e2 : (([wordRun rail p v r w n false true true].map fun x =>
      ((c.runKey x).1, (c.runKey x).2.2, !(c.runKey x).2.1)).map fun r => c.trans.1.len r.1).sum =
        (p.1.1.word w).length := by
    rw [sum_len_eq_length_segWord, c.unflip_refs_runs]
    exact hlen _ _ _ hy
  rw [segWord_cupMidKeys hσ (e1.trans e2.symm), c.unflip_refs_runs]
  exact segWord_ownerRun X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne tsrc rail p hB hC hE
    hF hRl hpr hseg TP hss hrd hvi hr hwa hoff true hx

include T hpos in
/-- **At the read cap of a rotation, the keys of the read cap at the letter midpoint spell the word of the port**
(Lemmas 14.34 and 14.37): the value reads the runs of the port backwards and dualized in the reverse
order, then in order. -/
theorem capMid_rot
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p)
    (hC : CutGraphCorrect X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p)
    (hE : PartnersClosed NT (termDeco NT listOne tsrc rail p) rail listOne tsrc p)
    (hF : PortFacts listOne tsrc p) (hRl : RailFacts listOne tsrc rail p) (hpr : PortsOff rail p)
    (hseg : ∀ v < p.1.2.2.length, ∀ r, (vertexAt p v).1 = .inr r → ∀ a ∈ r.addresses,
      ((termDeco NT listOne tsrc rail p).segsAt p ((termDeco NT listOne tsrc rail p).raOf p a)).length =
        (p.1.1.word a).length)
    (TP : TablePieces listOne tsrc) {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hss : StartsList NT (termDeco NT listOne tsrc rail p) rail listOne tsrc p ss)
    (hrd : ReadsList NT (termDeco NT listOne tsrc rail p) p rd) (J : List (DecoSel R ℕ) → DecoSel R ℕ)
    (hJ : ∀ l, (J l).refs = l.flatMap DecoSel.refs)
    (hbuild : (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss
      rd).BuildJoins J)
    {off : ℕ} {q : ℕ × Bool} {P : AccTerm} {vk : ℕ × ℕ} (hq : portVertex p q = some vk)
    (hk : (finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.1.lookup off =
      some (.rotCap q P)) :
    segWord (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss
        rd).trans.1 (capMidKeys (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail
          listOne tsrc p TP ss rd).trans.1.len (((cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos
            transportLabel coreOf rail listOne tsrc p TP ss rd).build.turns.lookup off).getD (.lit []))) =
      (decoWordAt ((termDeco NT listOne tsrc rail p).prog p) ((termDeco NT listOne tsrc rail p).addrOf p q.1)
        (!q.2)).map Prod.fst := by
  set c := cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss rd
    with hc
  have hσ := refs_buildKey X NT T hpos transportLabel coreOf listOne tsrc rail p TP ss rd J hJ hbuild hk
  have hsegs : originSegs X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p (.rotCap q P) =
      capReads (portSegs rail p q false P) := rotReads_eq_capReads rail p q P
  have hmem := originSegs_mem_segs X NT T hpos transportLabel coreOf listOne tsrc rail p TP ss rd hk
  rw [hsegs] at hσ hmem
  rw [c.refs_capReads (isRun_portSegs rail p q false P)] at hσ
  have hsum : (((portSegs rail p q false P).map fun x => ((c.runKey x).1, (c.runKey x).2.2,
      (c.runKey x).2.1)).reverse.map fun r => c.trans.1.len r.1).sum =
      (((portSegs rail p q false P).map fun x => ((c.runKey x).1, (c.runKey x).2.2,
        !(c.runKey x).2.1)).map fun r => c.trans.1.len r.1).sum := by
    simp only [List.map_reverse, List.sum_reverse, List.map_map, Function.comp_def]
  rw [segWord_capMidKeys hσ hsum, c.unflip_refs_runs]
  exact segWord_portRuns X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne tsrc rail p hB hC hE
    hF hRl hpr hseg TP hss hrd hq P fun x hx => hmem x (List.mem_append_right _ hx)

include T hpos in
/-- **At the read cup of a rotation, the keys of the read cup at the letter midpoint spell the word of the cup**
(Lemmas 14.34 and 14.37): the first half of the value is the keys of the runs of the port reversed,
in the other orientations,
which spell the genuine dual of the word of the port. -/
theorem cupMid_rot
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p)
    (hC : CutGraphCorrect X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p)
    (hE : PartnersClosed NT (termDeco NT listOne tsrc rail p) rail listOne tsrc p)
    (hF : PortFacts listOne tsrc p) (hRl : RailFacts listOne tsrc rail p) (hpr : PortsOff rail p)
    (hseg : ∀ v < p.1.2.2.length, ∀ r, (vertexAt p v).1 = .inr r → ∀ a ∈ r.addresses,
      ((termDeco NT listOne tsrc rail p).segsAt p ((termDeco NT listOne tsrc rail p).raOf p a)).length =
        (p.1.1.word a).length)
    (TP : TablePieces listOne tsrc) {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hss : StartsList NT (termDeco NT listOne tsrc rail p) rail listOne tsrc p ss)
    (hrd : ReadsList NT (termDeco NT listOne tsrc rail p) p rd) (J : List (DecoSel R ℕ) → DecoSel R ℕ)
    (hJ : ∀ l, (J l).refs = l.flatMap DecoSel.refs)
    (hbuild : (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss
      rd).BuildJoins J)
    {off : ℕ} {q : ℕ × Bool} {P : AccTerm} {vk : ℕ × ℕ} (hq : portVertex p q = some vk)
    (hk : (finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.1.lookup off =
      some (.rotCup q P)) :
    segWord (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss
        rd).trans.1 (cupMidKeys (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail
          listOne tsrc p TP ss rd).trans.1.len (((cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos
            transportLabel coreOf rail listOne tsrc p TP ss rd).build.turns.lookup off).getD (.lit []))) =
      (decoWordAt ((termDeco NT listOne tsrc rail p).prog p) ((termDeco NT listOne tsrc rail p).addrOf p q.1)
        q.2).map Prod.fst := by
  set c := cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss rd
    with hc
  have hσ := refs_buildKey X NT T hpos transportLabel coreOf listOne tsrc rail p TP ss rd J hJ hbuild hk
  have hsegs : originSegs X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p (.rotCup q P) =
      capReads (portSegs rail p q false P) := rotReads_eq_capReads rail p q P
  have hmem := originSegs_mem_segs X NT T hpos transportLabel coreOf listOne tsrc rail p TP ss rd hk
  rw [hsegs] at hσ hmem
  rw [c.refs_capReads (isRun_portSegs rail p q false P)] at hσ
  have hsum : (((portSegs rail p q false P).map fun x => ((c.runKey x).1, (c.runKey x).2.2,
      (c.runKey x).2.1)).reverse.map fun r => c.trans.1.len r.1).sum =
      (((portSegs rail p q false P).map fun x => ((c.runKey x).1, (c.runKey x).2.2,
        !(c.runKey x).2.1)).map fun r => c.trans.1.len r.1).sum := by
    simp only [List.map_reverse, List.sum_reverse, List.map_map, Function.comp_def]
  rw [segWord_cupMidKeys hσ hsum]
  have hkeys : (((portSegs rail p q false P).map fun x => ((c.runKey x).1, (c.runKey x).2.2,
      (c.runKey x).2.1)).reverse.map fun r => (r.1, !r.2.2, r.2.1)) =
      (((portSegs rail p q false P).map c.runKey).map fun k => (k.1, !k.2.1, k.2.2)).reverse := by
    simp only [List.map_reverse, List.map_map, Function.comp_def]
  rw [hkeys, segWord_flip_reverse, segWord_portRuns X NT T carries tableSrc stripL hpos transportLabel coreOf chartL
    listOne tsrc rail p hB hC hE hF hRl hpr hseg TP hss hrd hq P fun x hx => hmem x (List.mem_append_right _ hx)]
  exact dualWord_letters_decoWordAt _ _ _

include T hpos in
/-- **At the read cap of a ribbon, the keys of the read cap at the letter midpoint spell the word of its second
port** (Lemmas 14.34 and 14.37): the value reads the runs of the first port, then the runs of the
second, and the two ports
of a ribbon have one length, so the letter midpoint lies between them whatever their numbers of runs. -/
theorem capMid_rib
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p)
    (hC : CutGraphCorrect X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p)
    (hE : PartnersClosed NT (termDeco NT listOne tsrc rail p) rail listOne tsrc p)
    (hF : PortFacts listOne tsrc p) (hRl : RailFacts listOne tsrc rail p) (hpr : PortsOff rail p)
    (hseg : ∀ v < p.1.2.2.length, ∀ r, (vertexAt p v).1 = .inr r → ∀ a ∈ r.addresses,
      ((termDeco NT listOne tsrc rail p).segsAt p ((termDeco NT listOne tsrc rail p).raOf p a)).length =
        (p.1.1.word a).length)
    (TP : TablePieces listOne tsrc) {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hss : StartsList NT (termDeco NT listOne tsrc rail p) rail listOne tsrc p ss)
    (hrd : ReadsList NT (termDeco NT listOne tsrc rail p) p rd) (J : List (DecoSel R ℕ) → DecoSel R ℕ)
    (hJ : ∀ l, (J l).refs = l.flatMap DecoSel.refs)
    (hbuild : (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss
      rd).BuildJoins J)
    {off : ℕ} {q : ℕ × Bool} {P₀ P₁ : AccTerm} {vk₀ vk : ℕ × ℕ} (hq₀ : portVertex p (q.1, !q.2) = some vk₀)
    (hq : portVertex p q = some vk)
    (hk : (finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.1.lookup off =
      some (.ribCap (q.1, !q.2) P₀ q P₁)) :
    segWord (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss
        rd).trans.1 (capMidKeys (cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail
          listOne tsrc p TP ss rd).trans.1.len (((cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos
            transportLabel coreOf rail listOne tsrc p TP ss rd).build.turns.lookup off).getD (.lit []))) =
      (decoWordAt ((termDeco NT listOne tsrc rail p).prog p) ((termDeco NT listOne tsrc rail p).addrOf p q.1)
        (!q.2)).map Prod.fst := by
  set c := cutReadsOf X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p TP ss rd
    with hc
  have hσ := refs_buildKey X NT T hpos transportLabel coreOf listOne tsrc rail p TP ss rd J hJ hbuild hk
  have hsegs : originSegs X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p
      (.ribCap (q.1, !q.2) P₀ q P₁) = portSegs rail p (q.1, !q.2) false P₀ ++ portSegs rail p q false P₁ := rfl
  have hmem := originSegs_mem_segs X NT T hpos transportLabel coreOf listOne tsrc rail p TP ss rd hk
  rw [hsegs] at hσ hmem
  have hruns : ∀ x : ReadSeg R, x ∈ portSegs rail p (q.1, !q.2) false P₀ ++ portSegs rail p q false P₁ → x.IsRun :=
    fun x hx => (List.mem_append.mp hx).elim (isRun_portSegs rail p _ false P₀ x) (isRun_portSegs rail p _ false P₁ x)
  rw [c.refs_runs hruns, List.map_append] at hσ
  have hw₀ := segWord_portRuns X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne tsrc rail p hB
    hC hE hF hRl hpr hseg TP hss hrd hq₀ P₀ fun x hx => hmem x (List.mem_append_left _ hx)
  have hw₁ := segWord_portRuns X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne tsrc rail p hB
    hC hE hF hRl hpr hseg TP hss hrd hq P₁ fun x hx => hmem x (List.mem_append_right _ hx)
  have hsum : (((portSegs rail p (q.1, !q.2) false P₀).map fun x => ((c.runKey x).1, (c.runKey x).2.2,
      !(c.runKey x).2.1)).map fun r => c.trans.1.len r.1).sum =
      (((portSegs rail p q false P₁).map fun x => ((c.runKey x).1, (c.runKey x).2.2,
        !(c.runKey x).2.1)).map fun r => c.trans.1.len r.1).sum := by
    rw [sum_len_eq_length_segWord, sum_len_eq_length_segWord, c.unflip_refs_runs, c.unflip_refs_runs, hw₀, hw₁,
      List.length_map, List.length_map,
      length_portWord_terminal X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne tsrc rail p hB
        hq₀,
      length_portWord_terminal X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne tsrc rail p hB
        hq]
    rfl
  rw [segWord_capMidKeys hσ hsum, c.unflip_refs_runs]
  exact hw₁

end MidKinds

/-! ## The two ends of a letter of a cup word -/

section CupEnds

/-- **No cap of a recipe closes the word of one of its cups**, the addresses of the recipe being distinct. -/
theorem not_mem_capAddrs_of_cup : ∀ (r : Recipe), r.addresses.Nodup → ∀ {w : ℕ}, Expr.cup w ∈ leavesOf r →
    w ∉ Expr.capAddrs r
  | .coupon _ _ _, _, _, h => by simp [leavesOf] at h
  | .identity _, _, _, h => by simp [leavesOf] at h
  | .cup _, _, _, _ => by simp [Expr.capAddrs]
  | .cap _, _, _, h => by simp [leavesOf] at h
  | .comp f g, hnd, w, h => by
      have hnd' : (f.addresses ++ g.addresses).Nodup := hnd
      have hdisj := List.disjoint_of_nodup_append hnd'
      simp only [Expr.capAddrs, List.mem_append, not_or]
      rcases List.mem_append.mp h with h | h
      · have hwf := addresses_of_mem_leavesOf h w (by simp [Expr.addresses])
        exact ⟨not_mem_capAddrs_of_cup f (List.Nodup.of_append_left hnd') h,
          fun hg => hdisj hwf (Expr.capAddrs_sub g w hg)⟩
      · have hwg := addresses_of_mem_leavesOf h w (by simp [Expr.addresses])
        exact ⟨fun hf => hdisj (Expr.capAddrs_sub f w hf) hwg,
          not_mem_capAddrs_of_cup g (List.Nodup.of_append_right hnd') h⟩
  | .tensor f g, hnd, w, h => by
      have hnd' : (f.addresses ++ g.addresses).Nodup := hnd
      have hdisj := List.disjoint_of_nodup_append hnd'
      simp only [Expr.capAddrs, List.mem_append, not_or]
      rcases List.mem_append.mp h with h | h
      · have hwf := addresses_of_mem_leavesOf h w (by simp [Expr.addresses])
        exact ⟨not_mem_capAddrs_of_cup f (List.Nodup.of_append_left hnd') h,
          fun hg => hdisj hwf (Expr.capAddrs_sub g w hg)⟩
      · have hwg := addresses_of_mem_leavesOf h w (by simp [Expr.addresses])
        exact ⟨fun hf => hdisj (Expr.capAddrs_sub f w hf) hwg,
          not_mem_capAddrs_of_cup g (List.Nodup.of_append_right hnd') h⟩

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  {X : CompressedExpansion R.signature} {NT : NodeTables R.signature} {T : ReplayTable K} {Dd : ReplayDeco}
  {hpos : ∀ a, 0 < R.readerCount a} {transportLabel : ℕ} {coreOf : ℕ → Option CoreKind} {rail : Letter → Bool}
  {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ} {p : MacroState}

/-- **A solution of the cut graph has one value at both ends of every letter of the word of a cup of an owner**
(Lemma 14.34), in any group: no cut lies on the word of a cup, so the two ends of each of its letters are partners. -/
theorem pathSol_cup_ends (hnd : (recipeAddrsOf p.1.2.2).Nodup) {G : Type} [Group G] {leaf : ℕ → G}
    {v : CEnd → CutValG G}
    (hv : PathSol X NT T Dd hpos transportLabel coreOf rail listOne tsrc p leaf v) {vi : ℕ}
    (hvi : vi < p.1.2.2.length) {r : Recipe} (hr : (vertexAt p vi).1 = .inr r) {w : ℕ} (hw : Expr.cup w ∈ leavesOf r)
    {j : ℕ} (hj : j < (p.1.1.word w).length) (b : Bool) :
    v (.own (w, j) (!b)) = v (.own (w, j) b) := by
  have hrn : r.addresses.Nodup := by
    have := (List.nodup_flatMap.mp hnd).1 (vertexAt p vi) (vertexAt_mem p hvi)
    simpa [ownerAddrs, hr] using this
  have hwa : w ∈ r.addresses := addresses_of_mem_leavesOf hw w (by simp [Expr.addresses])
  have hcap := not_mem_capAddrs_of_cup r hrn hw
  have hpart : aPartner listOne tsrc rail p (.own (w, j) b) = some (.own (w, j) (!b)) := by
    simp only [aPartner, ownerOf_vertex hnd hvi hr hwa]
    rw [ite_eq_right fun h => hcap h.1]
  exact hv.letter _ (own_mem_endsOf_all hvi hr hwa hj b) _ hpart

end CupEnds

end CutGraph

end SymPlGH.Record.Direct
