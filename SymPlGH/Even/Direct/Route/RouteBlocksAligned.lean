module

public import SymPlGH.Even.Direct.Cut.CutRunLetters
public import SymPlGH.Even.Direct.Route.RouteMergedRailLifts
public import SymPlGH.Even.Direct.StretchPure
public import SymPlGH.Even.Direct.RouteWalk.RouteWalkTableLetters
public import SymPlGH.Even.Direct.Route.RoutePiecesPure

/-!
# The parts of the compact values read the stretches of their pieces

For Lemmas 14.34 and 14.37: each segment references a ribbon interval forward or in reversed dual order, and the
rails are never selected at a block.

The pieces read at a key carrying a part are numbered in order (`numberPieces`); the numbered stretches are those of the
flagged raw pieces (`flaggedOf`, `flaggedOf_get_numberPieces`). At every key of the word nodes of an owner the segments
of the key and the flagged stretches correspond one to one, and a segment reads the letters of its stretch whenever the
stretch carries no rail (`SegReads`, `passReadSegs_blocks`): a letter of a transport or of a leaf by the run of one
value at its end, the two halves of a strip, a cup and a cap by the runs of the letters off the rails of their words, a
dual reading being the mirror of the forward one (`railIn_mirror`).

At an origin whose pieces carry a rail the segment numbered by a stretch off the rails reads it (`originSegs_blocks`):
the ribbons are off the rails, so an origin at a port carries no rail. Every stretch read at a key is pure, so a
stretch off the rails is one block (`railBlocks_of_pure`), whose part is the reference of the numbered segment to the
node of its run, which carries the letters it reads (`decoSelLetters_segSel`). Hence the blocks off the rails of every
key with a rail read the letters of their stretches (`blocksAligned_moved`), at the route (`routeBlocksAligned`), and
the expression of an entry of the route has the letter fit over its merged table (`routeWalk_letterFit_route`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.TwoSorted SymPlGH.Algorithm.Bands
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

namespace CutGraph

/-! ## The flagged stretches and their numbers -/

section Flagged

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **The flagged stretches of raw pieces**, in order: the stretches carrying a part. -/
def flaggedOf : List (RawPiece R) → List (ℕ × Bool × ℕ × ℕ)
  | [] => []
  | .inl _ :: ps => flaggedOf ps
  | .inr (w, b, s, e, true) :: ps => (w, b, s, e) :: flaggedOf ps
  | .inr (_, _, _, _, false) :: ps => flaggedOf ps

/-- The flagged pieces of a concatenation are the concatenated flagged pieces. -/
theorem flaggedOf_append : ∀ ps qs : List (RawPiece R), flaggedOf (ps ++ qs) = flaggedOf ps ++ flaggedOf qs
  | [], _ => rfl
  | .inl _ :: ps, qs => flaggedOf_append ps qs
  | .inr (w, b, s, e, true) :: ps, qs => by
      simp only [List.cons_append, flaggedOf, flaggedOf_append ps qs]
  | .inr (_, _, _, _, false) :: ps, qs => flaggedOf_append ps qs

/-- The flagged pieces of a flat map are the flat map of the flagged pieces. -/
theorem flaggedOf_flatMap {α : Type} (f : α → List (RawPiece R)) :
    ∀ l : List α, flaggedOf (l.flatMap f) = l.flatMap fun a => flaggedOf (f a)
  | [] => rfl
  | a :: l => by rw [List.flatMap_cons, flaggedOf_append, flaggedOf_flatMap f l, List.flatMap_cons]

/-- **The stretch numbered `i + k` from `i` is the `k`-th flagged stretch.** -/
theorem flaggedOf_get_numberPieces {w s e j : ℕ} {b : Bool} :
    ∀ (i : ℕ) (ps : List (RawPiece R)), (.inr (w, b, s, e, some j) : KeyPiece R) ∈ numberPieces i ps →
      i ≤ j ∧ (flaggedOf ps)[j - i]? = some (w, b, s, e)
  | _, [], h => absurd h List.not_mem_nil
  | i, .inl _ :: ps, h => by
      simp only [numberPieces, List.mem_cons, reduceCtorEq, false_or] at h
      exact flaggedOf_get_numberPieces i ps h
  | i, .inr (w', b', s', e', true) :: ps, h => by
      simp only [numberPieces, List.mem_cons, Sum.inr.injEq, Prod.mk.injEq, Option.some.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩ | h
      · simp [flaggedOf]
      · obtain ⟨hij, hget⟩ := flaggedOf_get_numberPieces (i + 1) ps h
        refine ⟨by omega, ?_⟩
        rw [show j - i = (j - (i + 1)) + 1 by omega]
        simpa [flaggedOf] using hget
  | i, .inr (w', b', s', e', false) :: ps, h => by
      simp only [numberPieces, List.mem_cons, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq, and_false, false_or] at h
      exact flaggedOf_get_numberPieces i ps h

/-- **A stretch read in the dual orientation at the mirrored places carries a rail exactly when the stretch does**,
the rails being closed under the dual. -/
theorem railIn_mirror (P : DecoProgram) {rail : Letter → Bool} (hrd : ∀ a, rail (dualLetter a) = rail a) (w : ℕ)
    {n s e : ℕ} (hn : (decoWordAt P w true).length = n) (hse : s ≤ e) (he : e ≤ n) :
    railIn P rail w false (n - e) (n - s) = railIn P rail w true s e := by
  unfold railIn
  have hdw : decoWordAt P w false = ((decoWordAt P w true).map DecoLetter.dual).reverse := by
    simp [decoWordAt, List.map_reverse]
  have hM : ((decoWordAt P w true).map DecoLetter.dual).length = n := by rw [List.length_map, hn]
  rw [hdw, mirror_stretch _ hM hse he, List.any_reverse, ← List.map_drop, ← List.map_take, List.any_map]
  refine List.any_congr rfl fun t => ?_
  show rail (dualLetter t.1) = rail t.1
  exact hrd _

/-- `any` over a mapped list agrees with `any` of an equal predicate. -/
theorem any_map_congr_mem {α β : Type} (f : α → β) (g : β → Bool) (h : α → Bool) :
    ∀ l : List α, (∀ a ∈ l, g (f a) = h a) → (l.map f).any g = l.any h
  | [], _ => rfl
  | a :: l, H => by
      simp only [List.map_cons, List.any_cons, H a List.mem_cons_self,
        any_map_congr_mem f g h l fun x hx => H x (List.mem_cons_of_mem _ hx)]

end Flagged

/-! ## The segments of the word nodes of an owner read their stretches -/

section PassBlocks

variable {L : ExactFieldPresentation} {R : RecordDatum L} {X : CompressedExpansion R.signature}
  {NT : NodeTables R.signature} {Dd : ReplayDeco} {hpos : ∀ a, 0 < R.readerCount a} {transportLabel : ℕ}
  {coreOf : ℕ → Option CoreKind} {rail : Letter → Bool} {p : MacroState}

/-- **A segment reads the letters of a stretch** when the stretch carries no rail. -/
def SegReads (D : DecoReading R) (leaf : ℕ → R.Perms) (vals : List (CutVal R)) (P : DecoProgram)
    (rail : Letter → Bool) (sg : ReadSeg R) (x : ℕ × Bool × ℕ × ℕ) : Prop :=
  railIn P rail x.1 x.2.1 x.2.2.1 x.2.2.2 = false →
    (segLetters D leaf vals sg).map Sigma.fst =
      ((((decoWordAt P x.1 x.2.1).map Prod.fst).map D.lo).drop x.2.2.1).take (x.2.2.2 - x.2.2.1)

/-- **A key of the segments and a key of the pieces agree**: one key, and the segments read the flagged stretches one
by one, unless no stretch is flagged. -/
def KeyBlocks (D : DecoReading R) (leaf : ℕ → R.Perms) (vals : List (CutVal R)) (P : DecoProgram)
    (rail : Letter → Bool) (a : ℕ × List (ReadSeg R)) (b : ℕ × List (RawPiece R)) : Prop :=
  a.1 = b.1 ∧ (flaggedOf b.2 = [] ∨ List.Forall₂ (SegReads D leaf vals P rail) a.2 (flaggedOf b.2))

/-- **The segment of a letter of a word of an owner reads the stretch of its piece.** -/
theorem letterSegs_blocks (D : DecoReading R) (leaf : ℕ → R.Perms) {v : CEnd → CutVal R}
    {vals : List (CutVal R)} (hvals : ∀ e ∈ endsOf rail p, vals[cutCoord rail p e false]? = some (v e))
    (hlet : ∀ e ∈ endsOf (fun _ => false) p, (v e).1 = (endLetter Dd p e).1)
    (hstart : ∀ e ∈ endsOf (fun _ => false) p, e ∉ endsOf rail p → rail (endLetter Dd p e).1 = true)
    (hrd : ∀ a, rail (dualLetter a) = rail a) {vi : ℕ} (hvi : vi < p.1.2.2.length) {r : Recipe}
    (hr : (vertexAt p vi).1 = .inr r) {t : ℕ} (ht : t ∈ r.addresses)
    (hlen : (decoWordAt (Dd.prog p) (Dd.raOf p t) true).length = (Dd.segsAt p (Dd.raOf p t)).length)
    (hlw : (decoWordAt (Dd.prog p) (Dd.raOf p t) true).length = (p.1.1.word t).length) {j : ℕ}
    (hj : j < (p.1.1.word t).length) (d : Bool) :
    List.Forall₂ (SegReads D leaf vals (Dd.prog p) rail) (letterSegs rail p (t, j) true d)
      (flaggedOf (R := R) [letterPiece (R := R) Dd rail p t j d]) := by
  have hj' : j < (decoWordAt (Dd.prog p) (Dd.raOf p t) true).length := by rw [hlw]; exact hj
  cases hrl : rail (Expr.letterOf p.1.1 (t, j)) with
  | true =>
      have h1 : letterSegs (R := R) rail p (t, j) true d = [] := by simp [letterSegs, hrl]
      have h2 : flaggedOf (R := R) [letterPiece (R := R) Dd rail p t j d] = [] := by
        cases d <;> simp [letterPiece, hrl, flaggedOf]
      rw [h1, h2]
      exact List.Forall₂.nil
  | false =>
      have h1 : letterSegs (R := R) rail p (t, j) true d =
          [.run (cutCoord rail p (.own (t, j) true) false) 1 false d .one] := by
        simp [letterSegs, hrl]
      have hP := letterPiece_letters (R := R) (Dd := Dd) (rail := rail) (p := p) D.lo d hlen hj'
      have hget : (decoWordAt (Dd.prog p) (Dd.raOf p t) true).getD j ((0, false), (0, 0), []) =
          (decoWordAt (Dd.prog p) (Dd.raOf p t) true)[j] := List.getD_eq_getElem _ _ hj'
      cases d with
      | false =>
          have h2 : flaggedOf (R := R) [letterPiece (R := R) Dd rail p t j false] =
              [(Dd.raOf p t, true, j, j + 1)] := by simp [letterPiece, hrl, flaggedOf]
          rw [h1, h2]
          refine List.Forall₂.cons (fun hrf => ?_) List.Forall₂.nil
          have hoff := rail_of_railIn_false hrf (le_refl j) (Nat.lt_succ_self j) hj'
          have hL := letterSegs_letters D leaf hvals hlet hstart hvi hr ht hj true false hoff
          rw [h1, List.flatMap_singleton] at hL
          rw [hL, hget]
          simp only [letterPiece, Bool.false_eq_true, ↓reduceIte, rawPieceLetters] at hP
          exact hP.symm
      | true =>
          have h2 : flaggedOf (R := R) [letterPiece (R := R) Dd rail p t j true] =
              [(Dd.raOf p t, false, (Dd.segsAt p (Dd.raOf p t)).length - 1 - j,
                (Dd.segsAt p (Dd.raOf p t)).length - j)] := by simp [letterPiece, hrl, flaggedOf]
          rw [h1, h2]
          refine List.Forall₂.cons (fun hrf => ?_) List.Forall₂.nil
          have hrf' : railIn (Dd.prog p) rail (Dd.raOf p t) true j (j + 1) = false := by
            have hm := railIn_mirror (Dd.prog p) hrd (Dd.raOf p t) hlen (Nat.le_succ j)
              (by rw [← hlen]; exact hj')
            rw [show (Dd.segsAt p (Dd.raOf p t)).length - (j + 1) = (Dd.segsAt p (Dd.raOf p t)).length - 1 - j by
              omega] at hm
            rw [← hm]
            exact hrf
          have hoff := rail_of_railIn_false hrf' (le_refl j) (Nat.lt_succ_self j) hj'
          have hL := letterSegs_letters D leaf hvals hlet hstart hvi hr ht hj true true hoff
          rw [h1, List.flatMap_singleton] at hL
          rw [hL, hget]
          simp only [letterPiece, ↓reduceIte, rawPieceLetters] at hP
          exact hP.symm


/-- **The forward run of the first letters of a word of an owner reads their stretch** when it carries no rail. -/
theorem wordRun_fwd_reads (D : DecoReading R) (leaf : ℕ → R.Perms) {v : CEnd → CutVal R}
    {vals : List (CutVal R)} (hvals : ∀ e ∈ endsOf rail p, vals[cutCoord rail p e false]? = some (v e))
    (hlet : ∀ e ∈ endsOf (fun _ => false) p, (v e).1 = (endLetter Dd p e).1)
    (hstart : ∀ e ∈ endsOf (fun _ => false) p, e ∉ endsOf rail p → rail (endLetter Dd p e).1 = true)
    (hnd : (recipeAddrsOf p.1.2.2).Nodup) {vi : ℕ} (hvi : vi < p.1.2.2.length) {r : Recipe}
    (hr : (vertexAt p vi).1 = .inr r) {w : ℕ} (hw : w ∈ r.addresses)
    (hlw : (decoWordAt (Dd.prog p) (Dd.raOf p w) true).length = (p.1.1.word w).length) (b : Bool) {n : ℕ}
    (hn : n ≤ (p.1.1.word w).length) :
    SegReads D leaf vals (Dd.prog p) rail (wordRun rail p vi r w n b false false) (Dd.raOf p w, true, 0, n) := by
  intro hrf
  have hoff : ∀ j < n, rail ((decoWordAt (Dd.prog p) (Dd.raOf p w) true).getD j ((0, false), (0, 0), [])).1 =
      false := fun j hj => forall_lt_of_railIn_false hrf j hj (by rw [hlw]; omega)
  rw [wordRun_letters_take D leaf hvals hlet hstart hnd hvi hr hw hlw b false false hn hoff]
  simp [List.map_map, Function.comp_def]

/-- **The reversed dual run of the first letters of a word of an owner reads their mirrored stretch in the dual
orientation** when it carries no rail, the rails being closed under the dual. -/
theorem wordRun_dual_reads (D : DecoReading R) (leaf : ℕ → R.Perms) {v : CEnd → CutVal R}
    {vals : List (CutVal R)} (hvals : ∀ e ∈ endsOf rail p, vals[cutCoord rail p e false]? = some (v e))
    (hlet : ∀ e ∈ endsOf (fun _ => false) p, (v e).1 = (endLetter Dd p e).1)
    (hstart : ∀ e ∈ endsOf (fun _ => false) p, e ∉ endsOf rail p → rail (endLetter Dd p e).1 = true)
    (hrd : ∀ a, rail (dualLetter a) = rail a)
    (hnd : (recipeAddrsOf p.1.2.2).Nodup) {vi : ℕ} (hvi : vi < p.1.2.2.length) {r : Recipe}
    (hr : (vertexAt p vi).1 = .inr r) {w : ℕ} (hw : w ∈ r.addresses)
    (hlw : (decoWordAt (Dd.prog p) (Dd.raOf p w) true).length = (p.1.1.word w).length) (b : Bool) {n N s' : ℕ}
    (hn : n ≤ (p.1.1.word w).length) (hN : (decoWordAt (Dd.prog p) (Dd.raOf p w) true).length = N)
    (hs' : s' = N - n) :
    SegReads D leaf vals (Dd.prog p) rail (wordRun rail p vi r w n b true true) (Dd.raOf p w, false, s', N) := by
  subst hs'
  intro hrf
  have hnN : n ≤ N := by omega
  have hm := railIn_mirror (Dd.prog p) hrd (Dd.raOf p w) hN (Nat.zero_le n) hnN
  rw [Nat.sub_zero] at hm
  have hrf' : railIn (Dd.prog p) rail (Dd.raOf p w) true 0 n = false := by rw [← hm]; exact hrf
  have hoff : ∀ j < n, rail ((decoWordAt (Dd.prog p) (Dd.raOf p w) true).getD j ((0, false), (0, 0), [])).1 =
      false := fun j hj => forall_lt_of_railIn_false hrf' j hj (by omega)
  rw [wordRun_letters_take D leaf hvals hlet hstart hnd hvi hr hw hlw b true true hn hoff]
  have hM : ((decoWordAt (Dd.prog p) (Dd.raOf p w) true).map (D.lo ∘ fun x => dualLetter x.1)).length = N := by
    rw [List.length_map, hN]
  simp only [ite_true]
  show _ = ((((decoWordAt (Dd.prog p) (Dd.raOf p w) false).map Prod.fst).map D.lo).drop (N - n)).take (N - (N - n))
  rw [letters_decoWordAt_false, List.map_reverse, List.map_map,
    show N - (N - n) = (N - 0) - (N - n) by omega, mirror_stretch _ hM (Nat.zero_le n) hnN]
  simp [Function.comp_def]

variable (X NT Dd hpos transportLabel coreOf rail p) in
/-- **The segments at the word nodes of a subrecipe read the flagged stretches of its pieces one by
one** (Lemmas 14.34 and 14.37), key by key: every segment reads the letters of its stretch when the
stretch carries no rail. -/
theorem passReadSegs_blocks (D : DecoReading R) (leaf : ℕ → R.Perms) {v : CEnd → CutVal R}
    {vals : List (CutVal R)} (hvals : ∀ e ∈ endsOf rail p, vals[cutCoord rail p e false]? = some (v e))
    (hlet : ∀ e ∈ endsOf (fun _ => false) p, (v e).1 = (endLetter Dd p e).1)
    (hstart : ∀ e ∈ endsOf (fun _ => false) p, e ∉ endsOf rail p → rail (endLetter Dd p e).1 = true)
    (hrd : ∀ a, rail (dualLetter a) = rail a) (hnd : (recipeAddrsOf p.1.2.2).Nodup) {vi : ℕ}
    (hvi : vi < p.1.2.2.length) {r : Recipe} (hr : (vertexAt p vi).1 = .inr r)
    (hlen : ∀ a ∈ r.addresses,
      (decoWordAt (Dd.prog p) (Dd.raOf p a) true).length = (Dd.segsAt p (Dd.raOf p a)).length)
    (hseg : ∀ a ∈ r.addresses, (Dd.segsAt p (Dd.raOf p a)).length = (p.1.1.word a).length)
    (htr : ∀ l s t, Expr.coupon l s t ∈ leavesOf r → NT.listOne l = true → l = transportLabel →
      Dd.segsAt p (Dd.raOf p t) ≠ []) :
    ∀ (r' : Recipe) (offW : ℕ), (∀ a ∈ r'.addresses, a ∈ r.addresses) → (∀ c ∈ leavesOf r', c ∈ leavesOf r) →
      List.Forall₂ (KeyBlocks D leaf vals (Dd.prog p) rail)
        (passReadSegs X NT Dd hpos transportLabel coreOf rail p vi r r' offW)
        (passPieces X NT Dd hpos transportLabel coreOf rail p r' offW)
  | .coupon l s t, offW, haddr, hleaves => by
      have htm : t ∈ r.addresses := haddr t (by simp [Expr.addresses])
      have ht := hlen t htm
      have hts := hseg t htm
      have hlw : (decoWordAt (Dd.prog p) (Dd.raOf p t) true).length = (p.1.1.word t).length := by rw [ht, hts]
      simp only [passReadSegs, passPieces]
      by_cases hl1 : NT.listOne l = true
      · rw [ite_eq_left hl1, ite_eq_left hl1]
        by_cases htl : l = transportLabel
        · rw [ite_eq_left htl, ite_eq_left htl]
          have hne := htr l s t (hleaves _ (by simp [leavesOf])) hl1 htl
          have h0w : 0 < (p.1.1.word t).length := by
            rw [← hts]
            exact List.length_pos_of_ne_nil hne
          exact List.Forall₂.cons ⟨rfl, Or.inr (letterSegs_blocks D leaf hvals hlet hstart hrd hvi hr htm ht hlw
            h0w false)⟩ List.Forall₂.nil
        · rw [ite_eq_right htl, ite_eq_right htl]
          cases hco : coreOf l with
          | none =>
              cases X.table l (portWordAt (Dd.words p) (Dd.raOf p s, false))
                (portWordAt (Dd.words p) (Dd.raOf p t, false)) with
              | none => exact List.Forall₂.nil
              | some e => exact List.Forall₂.cons ⟨rfl, Or.inl rfl⟩ List.Forall₂.nil
          | some k =>
              cases k with
              | sl sg =>
                  have hk : ((Dd.segsAt p (Dd.raOf p t)).length - (Dd.segsAt p (Dd.raOf p s)).length) / 2 ≤
                      (p.1.1.word t).length := by rw [← hts]; omega
                  refine List.Forall₂.cons ⟨rfl, Or.inr ?_⟩ List.Forall₂.nil
                  simp only [flaggedOf]
                  exact List.Forall₂.cons
                    (wordRun_fwd_reads D leaf hvals hlet hstart hnd hvi hr htm hlw true hk)
                    (List.Forall₂.cons
                      (wordRun_dual_reads D leaf hvals hlet hstart hrd hnd hvi hr htm hlw true hk ht rfl)
                      List.Forall₂.nil)
              | dl sg =>
                  refine List.Forall₂.cons ⟨rfl, Or.inr ?_⟩ List.Forall₂.nil
                  rw [flaggedOf_flatMap]
                  refine KeyRuns.forall₂_flatMap fun j hj => ?_
                  have hjl : j < (Dd.segsAt p (Dd.raOf p t)).length := List.mem_range.mp hj
                  have hjw : j < (p.1.1.word t).length := by rw [← hts]; exact hjl
                  have e4 : ∀ a b c d : RawPiece R, flaggedOf [a, b, c, d] =
                      flaggedOf [a] ++ flaggedOf [b] ++ flaggedOf [c] ++ flaggedOf [d] := by
                    intro a b c d
                    rw [show [a, b, c, d] = [a] ++ [b] ++ [c] ++ [d] from rfl, flaggedOf_append, flaggedOf_append,
                      flaggedOf_append]
                  rw [e4]
                  have hb := letterSegs_blocks D leaf hvals hlet hstart hrd hvi hr htm ht hlw hjw
                  exact List.rel_append (List.rel_append (List.rel_append (hb false) (hb true)) (hb true)) (hb false)
              | _ =>
                  cases X.table l (portWordAt (Dd.words p) (Dd.raOf p s, false))
                    (portWordAt (Dd.words p) (Dd.raOf p t, false)) with
                  | none => exact List.Forall₂.nil
                  | some e => exact List.Forall₂.cons ⟨rfl, Or.inl rfl⟩ List.Forall₂.nil
      · rw [ite_eq_right hl1, ite_eq_right hl1]
        exact List.Forall₂.nil
  | .identity _, _, _, _ => List.Forall₂.nil
  | .cup w, offW, haddr, _ => by
      have hwm : w ∈ r.addresses := haddr w (by simp [Expr.addresses])
      have hw := hlen w hwm
      have hws := hseg w hwm
      have hlw : (decoWordAt (Dd.prog p) (Dd.raOf p w) true).length = (p.1.1.word w).length := by rw [hw, hws]
      have hle : (Dd.segsAt p (Dd.raOf p w)).length ≤ (p.1.1.word w).length := by rw [hws]
      refine List.Forall₂.cons ⟨rfl, Or.inr ?_⟩ List.Forall₂.nil
      simp only [flaggedOf]
      exact List.Forall₂.cons (wordRun_fwd_reads D leaf hvals hlet hstart hnd hvi hr hwm hlw true hle)
        (List.Forall₂.cons (wordRun_dual_reads D leaf hvals hlet hstart hrd hnd hvi hr hwm hlw false hle hw
          (by simp)) List.Forall₂.nil)
  | .cap w, offW, haddr, _ => by
      have hwm : w ∈ r.addresses := haddr w (by simp [Expr.addresses])
      have hw := hlen w hwm
      have hws := hseg w hwm
      have hlw : (decoWordAt (Dd.prog p) (Dd.raOf p w) true).length = (p.1.1.word w).length := by rw [hw, hws]
      have hle : (Dd.segsAt p (Dd.raOf p w)).length ≤ (p.1.1.word w).length := by rw [hws]
      simp only [passReadSegs, passPieces]
      split_ifs
      · exact List.Forall₂.nil
      · refine List.Forall₂.cons ⟨rfl, Or.inr ?_⟩ List.Forall₂.nil
        simp only [flaggedOf]
        exact List.Forall₂.cons (wordRun_dual_reads D leaf hvals hlet hstart hrd hnd hvi hr hwm hlw true hle hw
          (by simp)) (List.Forall₂.cons (wordRun_fwd_reads D leaf hvals hlet hstart hnd hvi hr hwm hlw false hle)
            List.Forall₂.nil)
  | .comp f g, offW, haddr, hleaves => by
      simp only [passReadSegs, passPieces]
      exact List.rel_append
        (passReadSegs_blocks D leaf hvals hlet hstart hrd hnd hvi hr hlen hseg htr f offW
          (fun a ha => haddr a (by simp [Expr.addresses, ha])) (fun c hc => hleaves c (by simp [leavesOf, hc])))
        (passReadSegs_blocks D leaf hvals hlet hstart hrd hnd hvi hr hlen hseg htr g _
          (fun a ha => haddr a (by simp [Expr.addresses, ha])) (fun c hc => hleaves c (by simp [leavesOf, hc])))
  | .tensor f g, offW, haddr, hleaves => by
      simp only [passReadSegs, passPieces]
      exact List.rel_append
        (passReadSegs_blocks D leaf hvals hlet hstart hrd hnd hvi hr hlen hseg htr f offW
          (fun a ha => haddr a (by simp [Expr.addresses, ha])) (fun c hc => hleaves c (by simp [leavesOf, hc])))
        (passReadSegs_blocks D leaf hvals hlet hstart hrd hnd hvi hr hlen hseg htr g _
          (fun a ha => haddr a (by simp [Expr.addresses, ha])) (fun c hc => hleaves c (by simp [leavesOf, hc])))

end PassBlocks

/-! ## The segments at an origin read its numbered stretches -/

section Origins

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- A numbered stretch comes from a raw stretch of the same node and places. -/
theorem mem_raw_of_mem_numberPieces {w s e : ℕ} {b : Bool} {x : Option ℕ} :
    ∀ (i : ℕ) (ps : List (RawPiece R)), (.inr (w, b, s, e, x) : KeyPiece R) ∈ numberPieces i ps →
      ∃ f, (.inr (w, b, s, e, f) : RawPiece R) ∈ ps
  | _, [], h => absurd h List.not_mem_nil
  | i, .inl _ :: ps, h => by
      simp only [numberPieces, List.mem_cons, reduceCtorEq, false_or] at h
      obtain ⟨f, hf⟩ := mem_raw_of_mem_numberPieces i ps h
      exact ⟨f, List.mem_cons_of_mem _ hf⟩
  | i, .inr (w', b', s', e', true) :: ps, h => by
      simp only [numberPieces, List.mem_cons, Sum.inr.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl, -⟩ | h
      · exact ⟨true, List.mem_cons_self⟩
      · obtain ⟨f, hf⟩ := mem_raw_of_mem_numberPieces (i + 1) ps h
        exact ⟨f, List.mem_cons_of_mem _ hf⟩
  | i, .inr (w', b', s', e', false) :: ps, h => by
      simp only [numberPieces, List.mem_cons, Sum.inr.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl, -⟩ | h
      · exact ⟨false, List.mem_cons_self⟩
      · obtain ⟨f, hf⟩ := mem_raw_of_mem_numberPieces i ps h
        exact ⟨f, List.mem_cons_of_mem _ hf⟩

/-- A numbered left piece comes from a left raw piece. -/
theorem mem_raw_of_inl_mem_numberPieces {s : SelWord R} :
    ∀ (i : ℕ) (ps : List (RawPiece R)), (.inl s : KeyPiece R) ∈ numberPieces i ps → (.inl s : RawPiece R) ∈ ps
  | _, [], h => absurd h List.not_mem_nil
  | i, .inl s' :: ps, h => by
      simp only [numberPieces, List.mem_cons, Sum.inl.injEq] at h
      rcases h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_raw_of_inl_mem_numberPieces i ps h)
  | i, .inr (w', b', s', e', true) :: ps, h => by
      simp only [numberPieces, List.mem_cons, reduceCtorEq, false_or] at h
      exact List.mem_cons_of_mem _ (mem_raw_of_inl_mem_numberPieces (i + 1) ps h)
  | i, .inr (w', b', s', e', false) :: ps, h => by
      simp only [numberPieces, List.mem_cons, reduceCtorEq, false_or] at h
      exact List.mem_cons_of_mem _ (mem_raw_of_inl_mem_numberPieces i ps h)

/-- A stretch of a node all of whose letters are off the rails carries no rail. -/
theorem railIn_eq_false_of_forall {P : DecoProgram} {rail : Letter → Bool} {w : ℕ} {b : Bool}
    (h : ∀ t ∈ decoWordAt P w b, rail t.1 = false) (s e : ℕ) : railIn P rail w b s e = false := by
  unfold railIn
  rw [List.any_eq_false]
  intro t ht
  rw [h t (List.mem_of_mem_drop (List.mem_of_mem_take ht))]
  exact Bool.false_ne_true

variable (X : CompressedExpansion R.signature) (NT : NodeTables R.signature)
  (carries : Fin R.signature.coupons → Bool) (tableSrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (stripL : ℕ → Bool)
  (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (chartL listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool) (p : MacroState)

/-- **At an origin whose pieces carry a rail, the segment numbered by a stretch reads the letters of the stretch**
when the stretch carries no rail (Lemmas 14.34 and 14.37), the ribbons being off the rails: an origin at a port
carries no
rail, and at the word node of an owner the segments read the flagged stretches one by one. -/
theorem originSegs_blocks
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p)
    (hF : PortFacts listOne tsrc p) (hRl : RailFacts listOne tsrc rail p)
    (hseg : ∀ v < p.1.2.2.length, ∀ r, (vertexAt p v).1 = .inr r → ∀ a ∈ r.addresses,
      ((termDeco NT listOne tsrc rail p).segsAt p ((termDeco NT listOne tsrc rail p).raOf p a)).length =
        (p.1.1.word a).length)
    (hports : ∀ q vk, portVertex p q = some vk → ∀ b, ∀ t ∈ decoWordAt ((termDeco NT listOne tsrc rail p).prog p)
      ((termDeco NT listOne tsrc rail p).addrOf p q.1) b, rail t.1 = false)
    (D : DecoReading R) (leaf : ℕ → R.Perms) {v : CEnd → CutVal R} {vals : List (CutVal R)}
    (hvals : ∀ e ∈ endsOf rail p, vals[cutCoord rail p e false]? = some (v e))
    (hlet : ∀ e ∈ endsOf (fun _ => false) p, (v e).1 = (endLetter (termDeco NT listOne tsrc rail p) p e).1)
    (hstart : ∀ e ∈ endsOf (fun _ => false) p, e ∉ endsOf rail p →
      rail (endLetter (termDeco NT listOne tsrc rail p) p e).1 = true)
    (o : KeyOrigin)
    (hany : (originPieces X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p o).any
      (pieceHasRail ((termDeco NT listOne tsrc rail p).prog p) rail) = true)
    {w s e i : ℕ} {b : Bool}
    (hq : (.inr (w, b, s, e, some i) : KeyPiece R) ∈
      originPieces X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p o) :
    ∃ sg, (originSegs X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p o)[i]? = some sg ∧
      SegReads D leaf vals ((termDeco NT listOne tsrc rail p).prog p) rail sg (w, b, s, e) := by
  -- the pieces of a port carry no rail
  have hportsAny : ∀ (raw : List (RawPiece R)), (∀ x ∈ raw, ∃ q vk, portVertex p q = some vk ∧ ∃ b' s' e' f,
      x = .inr ((termDeco NT listOne tsrc rail p).addrOf p q.1, b', s', e', f)) →
      (numberPieces 0 raw).any (pieceHasRail ((termDeco NT listOne tsrc rail p).prog p) rail) = false := by
    intro raw hraw
    rw [List.any_eq_false]
    intro y hy
    rcases y with s₀ | ⟨w', b', s', e', x'⟩
    · obtain ⟨q, vk, -, b'', s'', e'', f, hx⟩ := hraw _ (mem_raw_of_inl_mem_numberPieces 0 raw hy)
      exact absurd hx (by simp)
    · obtain ⟨f, hf⟩ := mem_raw_of_mem_numberPieces 0 raw hy
      obtain ⟨q, vk, hvk, b'', s'', e'', f', hx⟩ := hraw _ hf
      simp only [Sum.inr.injEq, Prod.mk.injEq] at hx
      obtain ⟨rfl, rfl, rfl, rfl, -⟩ := hx
      simp only [pieceHasRail]
      rw [railIn_eq_false_of_forall (hports q vk hvk _)]
      exact Bool.false_ne_true
  have hpp : ∀ q, ∀ x ∈ portPieces (R := R) (termDeco NT listOne tsrc rail p) rail p q, ∃ q' vk,
      portVertex p q' = some vk ∧ ∃ b' s' e' f,
        x = .inr ((termDeco NT listOne tsrc rail p).addrOf p q'.1, b', s', e', f) := by
    intro q x hx
    unfold portPieces at hx
    cases hv : portVertex p q with
    | none => rw [hv] at hx; exact absurd hx List.not_mem_nil
    | some vk =>
        rw [hv] at hx
        obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
        exact ⟨q, vk, hv, _, _, _, _, rfl⟩
  have hmir : ∀ q n, ∀ x ∈ ((portPieces (R := R) (termDeco NT listOne tsrc rail p) rail p q).map
      (mirrorPiece n)).reverse, ∃ q' vk, portVertex p q' = some vk ∧ ∃ b' s' e' f,
        x = .inr ((termDeco NT listOne tsrc rail p).addrOf p q'.1, b', s', e', f) := by
    intro q n x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hx)
    obtain ⟨q', vk, hvk, b', s', e', f, rfl⟩ := hpp q y hy
    exact ⟨q', vk, hvk, _, _, _, _, rfl⟩
  cases o with
  | word vi k =>
      cases hvt : (vertexAt p vi).1 with
      | inl c => simp [originPieces, hvt] at hq
      | inr r =>
          have hvi := lt_of_vertexAt_inr hvt
          have h2 := passReadSegs_blocks X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p D
            leaf hvals hlet hstart hRl.dual hF.addrs hvi hvt
            (fun a ha => length_decoWordAt_owner X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc
              rail p hB hvi hvt ha) (hseg vi hvi r hvt)
            (fun l s t hc hl1 htl => transport_segs_ne_nil X NT carries tableSrc stripL transportLabel coreOf chartL
              listOne tsrc rail p hB hvi hvt hc hl1 htl) r 0 (fun a ha => ha) (fun c hc => hc)
          simp only [originSegs, originPieces, hvt] at hq ⊢
          obtain ⟨-, hget⟩ := flaggedOf_get_numberPieces 0 _ hq
          rw [Nat.sub_zero] at hget
          rcases lookup_forall₂ (fun a b h => h.1) h2 k with ⟨h1, h1'⟩ | ⟨x, y, h1, h1', hxy⟩
          · rw [h1'] at hget
            simp [flaggedOf] at hget
          · rw [h1'] at hget
            rw [h1]
            simp only [Option.getD_some] at hget ⊢
            rcases hxy.2 with hnil | hall
            · rw [hnil] at hget
              simp at hget
            · exact forall₂_getElem? hall hget
  | rotCup q P =>
      refine absurd hany ?_
      simp only [originPieces]
      rw [hportsAny]
      · exact Bool.false_ne_true
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hmir q _ x hx
        · exact hpp q x hx
  | rotCap q P =>
      refine absurd hany ?_
      simp only [originPieces]
      rw [hportsAny]
      · exact Bool.false_ne_true
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hmir q _ x hx
        · exact hpp q x hx
  | ribCap q₀ P₀ q₁ P₁ =>
      refine absurd hany ?_
      simp only [originPieces]
      rw [hportsAny]
      · exact Bool.false_ne_true
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hpp q₀ x hx
        · exact hpp q₁ x hx

end Origins

/-! ## The parts of a compact value -/

section Parts

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **The parts of a join of terms none of which is a concatenation are the terms.** -/
theorem partsOf_joinSels {G : Type} :
    ∀ l : List (DecoSel R G), l ≠ [] → (∀ x ∈ l, partsOf x = [x]) → partsOf (joinSels l) = l
  | [], h, _ => absurd rfl h
  | [x], _, h => h x List.mem_cons_self
  | x :: y :: rest, _, h => by
      rw [joinSels, partsOf, h x List.mem_cons_self,
        partsOf_joinSels (y :: rest) (List.cons_ne_nil _ _) fun z hz => h z (List.mem_cons_of_mem _ hz)]
      rfl

/-- A segment selection is its own part. -/
theorem partsOf_segSel (c : CutReads R) (sg : ReadSeg R) : partsOf (c.segSel sg) = [c.segSel sg] := by
  cases sg <;> rfl

end Parts

/-! ## The blocks off the rails of a key read the letters of its stretches -/

section KeyBlocks

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K)
  (carries : Fin R.signature.coupons → Bool) (tableSrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (stripL : ℕ → Bool)
  (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (chartL listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool) (p : MacroState)

include T in
/-- **The blocks off the rails of a key with a rail read the letters of their stretches** (Lemmas 14.34 and 14.37,
every stretch read at a key being pure), over a program `Pc` to which the address map of a table moves the
pieces of the origins with their words, followed by the standalone nodes of the reads of the cut graph: a pure stretch
off the rails is one block, the part numbered by it is the segment numbered by it (`originSegs_blocks`), and that
segment reads the stretch through the node of its run (`decoSelLetters_segSel`). The hypothesis `hblk` of
`tableLetters_mergeTurnsW_of`. -/
theorem blocksAligned_moved
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p)
    (hC : CutGraphCorrect X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p)
    (hF : PortFacts listOne tsrc p) (hRl : RailFacts listOne tsrc rail p)
    (hseg : ∀ v < p.1.2.2.length, ∀ r, (vertexAt p v).1 = .inr r → ∀ a ∈ r.addresses,
      ((termDeco NT listOne tsrc rail p).segsAt p ((termDeco NT listOne tsrc rail p).raOf p a)).length =
        (p.1.1.word a).length)
    (hports : ∀ q vk, portVertex p q = some vk → ∀ b, ∀ t ∈ decoWordAt ((termDeco NT listOne tsrc rail p).prog p)
      ((termDeco NT listOne tsrc rail p).addrOf p q.1) b, rail t.1 = false)
    (hstart : ∀ e ∈ endsOf (fun _ => false) p, e ∉ endsOf rail p →
      rail (endLetter (termDeco NT listOne tsrc rail p) p e).1 = true)
    (hpure : ∀ o, ∀ q ∈ originPieces X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p o,
      PiecePure ((termDeco NT listOne tsrc rail p).prog p) rail q)
    (c : CutReads R)
    (hck : c.keys = (finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.1.map
      fun t => (t.1, originSegs X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p t.2))
    (hroot : c.root < c.wp.length)
    (hsol : ∃ v, PathSol X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail listOne tsrc p
      (fun _ => (1 : R.Perms)) v ∧
      ∀ e ∈ endsOf rail p, (c.vals (fun _ => (1 : R.Perms)))[cutCoord rail p e false]? = some (v e))
    (Pc : DecoProgram) (tab : List (ℕ × ℕ)) (lo : Letter → Fin R.letters)
    (hmv : ∀ off w b s e y, (.inr (w, b, s, e, y) : KeyPiece R) ∈
      ((((finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.1.map fun t =>
        (t.1, originPieces X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p t.2)).lookup
          off).getD []) →
      KeyRuns.phiOf tab w < Pc.length ∧
        Pc.word (KeyRuns.phiOf tab w) = ((termDeco NT listOne tsrc rail p).prog p).word w)
    (off : ℕ)
    (hrk : (((moveOrigins tab ((finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail
        p).2.2.1.map fun t => (t.1, originPieces X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf
          rail p t.2))).lookup off).getD []).any (pieceHasRail (compactProg c.build Pc) rail) = true) :
    BlocksAligned (compactProg c.build Pc) lo rail (((compactTurns c.build Pc.length).lookup off).getD (.lit []))
      (((moveOrigins tab ((finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail
        p).2.2.1.map fun t => (t.1, originPieces X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf
          rail p t.2))).lookup off).getD []) := by
  set P0 := (termDeco NT listOne tsrc rail p).prog p with hP0
  obtain ⟨v, hv, hvals⟩ := hsol
  have hlet : ∀ e ∈ endsOf (fun _ => false) p, (v e).1 = (endLetter (termDeco NT listOne tsrc rail p) p e).1 :=
    letters_pathSol X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne tsrc rail p hB
      (fun e he => by
        obtain ⟨s, hs, hst, hl, -⟩ := hC.starts e he
        exact ⟨s, hs, hst, hl⟩) hv
  set ψ := KeyRuns.phiOf tab with hψ
  -- the pieces at the key
  cases ho : (finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.1.lookup off with
  | none =>
      intro w' b s e x hmem
      rw [moveOrigins, lookup_map_snd, lookup_map_snd, ho] at hmem
      exact absurd hmem List.not_mem_nil
  | some o =>
  have hlk : ((moveOrigins tab ((finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail
      p).2.2.1.map fun t => (t.1, originPieces X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf
        rail p t.2))).lookup off).getD [] =
      (originPieces X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p o).map (movePiece ψ) := by
    rw [moveOrigins, lookup_map_snd, lookup_map_snd, ho]
    rfl
  have hlk0 : ((((finalKt X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p).2.2.1.map
      fun t => (t.1, originPieces X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p t.2)).lookup
        off).getD []) = originPieces X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p o := by
    rw [lookup_map_snd, ho]
    rfl
  rw [hlk] at hrk ⊢
  have hword : ∀ q ∈ originPieces X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p o,
      ∀ w b s e y, q = .inr (w, b, s, e, y) → (compactProg c.build Pc).word (ψ w) = P0.word w := by
    intro q hq w b s e y hqe
    subst hqe
    obtain ⟨hlt, hw⟩ := hmv off w b s e y (by rw [hlk0]; exact hq)
    rw [compactProg, DecoProgram.word_append _ _ hlt]
    exact hw
  -- the key carries a rail over the program
  have hany0 : (originPieces X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p o).any
      (pieceHasRail P0 rail) = true := by
    rw [← hrk]
    refine (any_map_congr_mem _ _ _ _ fun q hq => ?_).symm
    rcases q with s₀ | ⟨w, b, s, e, y⟩
    · rfl
    · exact pieceHasRail_movePiece rail ψ _ (fun w' b' s' e' y' h => by
        simp only [Sum.inr.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -, -, -, -⟩ := h
        exact hword _ hq w b s e y rfl)
  -- the compact value at the key
  have hmemk : (off, originSegs X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p o) ∈
      c.keys := by
    rw [hck]
    exact List.mem_map.mpr ⟨(off, o), mem_of_lookup _ off o ho, rfl⟩
  have hturn : (c.build.turns).lookup off =
      some (joinSels ((originSegs X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p o).map
        c.segSel)) := by
    show (c.keys.map fun k => (k.1, joinSels (k.2.map c.segSel))).lookup off = _
    have e1 : (c.keys.map fun k => (k.1, joinSels (k.2.map c.segSel))).lookup off =
        (c.keys.lookup off).map (fun s => joinSels (s.map c.segSel)) :=
      lookup_map_snd (fun s => joinSels (s.map c.segSel)) off c.keys
    have e2 : c.keys.lookup off =
        some (originSegs X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p o) := by
      rw [hck]
      exact (lookup_map_snd (originSegs X NT (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p) off
        _).trans (by rw [ho]; rfl)
    rw [e1, e2]
    rfl
  intro w' b' s' e' x' hmem xx n k hblk j m bj hlr
  obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hmem
  rcases q with s₀ | ⟨w, b, s, e, x⟩
  · simp [movePiece] at hqe
  simp only [movePiece, Sum.inr.injEq, Prod.mk.injEq] at hqe
  obtain ⟨hw', hb', hs', he', hx'⟩ := hqe
  subst hw' hb' hs' he' hx'
  have hw := hword _ hq w b s e x rfl
  have hdw : decoWordAt (compactProg c.build Pc) (ψ w) b = decoWordAt P0 w b := by simp only [decoWordAt, hw]
  obtain ⟨f, hf⟩ := hpure o _ hq
  rw [hdw, railBlocks_of_pure rail _ s e hf] at hblk
  split_ifs at hblk with hne
  · exact absurd hblk List.not_mem_nil
  simp only [List.mem_singleton, Prod.mk.injEq] at hblk
  obtain ⟨hf0, hxx, hnn, hkk⟩ := hblk
  subst f xx n k
  have hrf : railIn P0 rail w b s e = false := by
    unfold railIn
    rw [List.any_eq_false]
    intro t ht
    rw [hf t ht]
    exact Bool.false_ne_true
  cases x with
  | none => simp at hlr
  | some i =>
  obtain ⟨sg, hsgi, hSR⟩ := originSegs_blocks X NT carries tableSrc stripL hpos transportLabel coreOf chartL listOne
    tsrc rail p hB hF hRl hseg hports (readingWith hpos lo (groupWordValue c.members.1 (fun _ => (1 : R.Perms))))
    (fun _ => (1 : R.Perms))
    hvals hlet hstart o hany0 hq
  have hletters := hSR hrf
  have hsg : sg ∈ c.segs :=
    List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, hmemk, List.mem_of_getElem? hsgi⟩)
  have hparts : (partsOf (((compactTurns c.build Pc.length).lookup off).getD (.lit [])))[i]? =
      some ((c.segSel sg).shiftRefs Pc.length) := by
    rw [lookup_compactTurns, hturn, Option.map_some, Option.getD_some, partsOf_shiftRefs,
      partsOf_joinSels _ (by
        intro h
        rw [List.map_eq_nil_iff] at h
        rw [h] at hsgi
        simp at hsgi) (fun x hx => by
          obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
          exact partsOf_segSel c y)]
    simp [hsgi]
  unfold leafRef at hlr
  simp only [Option.bind_some] at hlr
  rw [hparts] at hlr
  cases sg with
  | lit s₂ => simp [CutReads.segSel, DecoSel.shiftRefs] at hlr
  | run st len rev dual g =>
  simp only [CutReads.segSel, DecoSel.shiftRefs, Option.some.injEq, Prod.mk.injEq] at hlr
  obtain ⟨rfl, rfl, rfl⟩ := hlr
  have h1 := decoSelLetters_append_shiftRefs lo Pc c.build.extra (c.segSel (.run st len rev dual g))
  have h2 := decoSelLetters_segSel hpos c hroot hsg lo (fun _ => (1 : R.Perms))
  have hnode : (((decoWordAt (compactProg c.build Pc)
      (runNode (c.runEntry (st, len)).1 (c.runEntry (st, len)).2.1 rev dual + Pc.length) (!rev)).map Prod.fst).map lo) =
      ((((decoWordAt P0 w b).map Prod.fst).map lo).drop s).take (e - s) :=
    h1.trans (h2.trans hletters)
  rw [hnode, hdw, List.drop_zero, List.take_of_length_le (by simp)]
  symm
  apply List.ext_getElem
  · simp
  · intro i₁ _ _
    simp

end KeyBlocks

end CutGraph

/-! ## The route -/

section Route

open SymPlGH.CopyPartition SymPlGH.Even.Record SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.Record.Direct.KeyRuns SymPlGH.Record.Direct.CutGraph

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option quotPrecheck false in
local notation "TT" => routeTable X (routeTyping X)

set_option quotPrecheck false in
local notation "LO" => (routeTableSide X).NT.listOne

set_option quotPrecheck false in
local notation "TS" => letterSrcAt (routeTable X (routeTyping X)).transportLabel
  (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)

set_option quotPrecheck false in
local notation "TLab" => (routeTable X (routeTyping X)).transportLabel

set_option quotPrecheck false in
local notation "CO" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel

set_option quotPrecheck false in
local notation "CRB[" p ", " hpos ", " TP ", " ss ", " rd "]" =>
  (cutReadsOf (routeEx X) (routeTableSide X).NT (routeTable X (routeTyping X)) (routeDeco X p) hpos
    (routeTable X (routeTyping X)).transportLabel
    (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) (routeRail X)
    (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel))
    (respellState p) TP ss rd).build

set_option quotPrecheck false in
local notation "PCW[" p ", " S "]" =>
  compactDecoW (respellState p) (slpChains (respellState p) S) (routeRecipeDatum X p).cuts

set_option quotPrecheck false in
local notation "PHI[" p ", " S "]" =>
  phiTableW (fun _ => routeRecipeDatum X p) (respellState p) (slpChains (respellState p) S) (routeRecipeDatum X p).cuts

/-- **At the route the blocks off the rails of every key with a rail read the letters of their stretches**
(Lemmas 14.34 and 14.37): at the respelled terminal state, under the hypotheses of `routeDeco_laws` with pure caps and
cups off the rails, at a straight-line program `S` of the keys of the recipe words, a starts list `ss` and read lists
`rd` of the cut graph, over the compressed program with the pieces of the origins moved by the address map. The
hypothesis `hblk` of `routeMerged_letters`. -/
theorem routeBlocksAligned {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hcaps : PureCapsAt (routeRail X) p)
    (hcups : CupsOffAt (routeRail X) p) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    {S : KeySLP} (hS : KeySLPOK (respellState p) (termKey LO TS (respellState p)) S) (TP : TablePieces LO TS)
    {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hss : StartsList (routeTableSide X).NT (routeDeco X p) (routeRail X) LO TS (respellState p) ss)
    (hrd : ReadsList (routeTableSide X).NT (routeDeco X p) (respellState p) rd) :
    ∀ off ∈ (decoFinalW (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TLab CO (routeRail X)
        (respellState p)).2.2.1.map Prod.fst,
      (((moveOrigins PHI[p, S] (routeOriginTable X p hpos)).lookup off).getD []).any
        (pieceHasRail (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]) (routeRail X)) = true →
      BlocksAligned (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]) (routeEx X).letterOf (routeRail X)
        (((compactTurns CRB[p, hpos, TP, ss, rd] (PCW[p, S]).length).lookup off).getD (.lit []))
        (((moveOrigins PHI[p, S] (routeOriginTable X p hpos)).lookup off).getD []) := by
  intro off _ hrk
  have hT' := respellState_terminal TT p hT hprobes
  have hB := baseFacts_route X hT hprobes typed hlabels hLC
  have hC := cutGraphCorrect_route X hT hprobes typed hlabels hLC hpos
  have hSF := startsFacts_route X hT hprobes typed hlabels hLC
  have hpr := portsOff_route X hT'
  have hseg : ∀ v < (respellState p).1.2.2.length, ∀ r, (vertexAt (respellState p) v).1 = .inr r →
      ∀ a ∈ r.addresses, ((routeDeco X p).segsAt (respellState p) ((routeDeco X p).raOf (respellState p) a)).length =
        ((respellState p).1.1.word a).length :=
    fun v hv r hr a ha => routeDeco_segs_length X hT hprobes typed hlabels (vertexAt_mem _ hv) hr ha
  have hmv := routePhiOfW_origins X hT hprobes typed hlabels hLC hS (routeOriginTable X p hpos)
    fun off w b s e y h => by
    rcases keyPieces_live (routeEx X) (routeTableSide X).NT (routeDeco X p) hpos TLab CO (routeRail X)
      (respellState p) _ off h with ⟨_, _, e', _, rfl⟩ | ⟨_, _, _, t, _, rfl⟩
    · exact Or.inl ⟨e'.1, rfl⟩
    · exact Or.inr ⟨t, rfl⟩
  exact blocksAligned_moved (routeEx X) (routeTableSide X).NT TT _ _ (routeStripL X) hpos TLab CO (routeChartL TT) LO
    TS (routeRail X) (respellState p) hB hC hSF.ports hSF.rails hseg (routePortsOff X hT hprobes typed hlabels)
    (routeCut_endLetter_rail X hT hprobes) (routePieces_pure X hT hprobes typed hlabels hcaps hcups hpos).1
    (cutReadsOf (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TLab CO (routeRail X) LO TS
      (respellState p) TP ss rd) rfl
    (root_cutReadsOf (routeEx X) (routeTableSide X).NT TT _ hpos TLab CO (routeRail X) LO TS (respellState p) TP)
    (vals_cutReadsOf (routeEx X) (routeTableSide X).NT TT _ hpos TLab CO (routeRail X) LO TS (respellState p) TP hseg
      hss hrd hC (partnersClosed_route X hT hprobes typed hlabels hLC) hSF.ports hSF.rails hpr (fun _ => 1))
    PCW[p, S] PHI[p, S] (routeEx X).letterOf hmv off hrk

/-- **The letter fit at the expression of an entry of the route over its merged table** (Lemmas 14.34 and 14.37): at the
respelled terminal state, under the hypotheses of `routeDeco_laws` with pure caps and cups
off the rails, every word node of the expression of the entry has at its turn coordinates the readers of the letters of
its value in the merged table (`routeWalk_letterFit_merged`, its blocks read by `routeBlocksAligned`): the premise
`hfit` of the lifts of the strip values at the walk of the entry. -/
theorem routeWalk_letterFit_route {p : MacroState} (hT : TerminalState TT p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length) (typed : p.RouteTyped TT (routeTyping X))
    (hlabels : OwnerLabels LO TS p) (hLC : LabelComponents TT LO TS p) (hcaps : PureCapsAt (routeRail X) p)
    (hcups : CupsOffAt (routeRail X) p) (hpos : ∀ a, 0 < (routeRd X).readerCount a)
    {S : KeySLP} (hS : KeySLPOK (respellState p) (termKey LO TS (respellState p)) S) (TP : TablePieces LO TS)
    {ss : List CEnd} {rd : ℕ → ℕ → List (ℕ × ℕ)}
    (hss : StartsList (routeTableSide X).NT (routeDeco X p) (routeRail X) LO TS (respellState p) ss)
    (hrd : ReadsList (routeTableSide X).NT (routeDeco X p) (respellState p) rd)
    {RT : RecordDatum (routeLetters X).K} {H : Type} [Group H] (Tl : LiftedLetters RT (routeRd X).letters H)
    (ρ : H) :
    WordNodesFit Tl (routeEx X) (eraseDecorated (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]))
      (fun _ J off => NodeLetterFit (routeEx X) (eraseDecorated (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]))
        (turnCoords (routeEx X) (routeLetterCup X) (eraseDecorated (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S])))
        (routeMerged CRB[p, hpos, TP, ss, rd] PCW[p, S] PHI[p, S] (routeRail X) (CRB[p, hpos, TP, ss, rd]).turns
          (routeOriginTable X p hpos)).1
        (compactProg CRB[p, hpos, TP, ss, rd] PCW[p, S]) J off) ρ
      (routeExpr (decoFinalW (routeEx X) (routeTableSide X).NT TT (routeDeco X p) hpos TLab CO
          (routeRail X) (respellState p)).1 PHI[p, S]) 0 :=
  routeWalk_letterFit_merged X hT hprobes typed hlabels hLC hpos hS TP hss hrd
    (routeBlocksAligned X hT hprobes typed hlabels hLC hcaps hcups hpos hS TP hss hrd) Tl ρ

end Route

end SymPlGH.Record.Direct
