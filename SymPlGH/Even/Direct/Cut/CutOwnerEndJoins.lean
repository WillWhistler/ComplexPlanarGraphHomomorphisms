module

public import SymPlGH.Even.Direct.Cut.CutStrandLifts
public import SymPlGH.Even.Direct.Cut.CutOwnerRoute
public import SymPlGH.Even.Direct.Cut.CutKeyLifts
public import SymPlGH.Even.Direct.Elim.ElimOwnerState
public import SymPlGH.Even.Direct.Cut.CutRibbonOwners

/-!
# The lifts of the ends of the owners across the joins of their recipes

Lemma 14.23 (the position of a strand at a piece is its start variable carried along the strand,
moved by `h_c` across a branch of the reference with the list `h`), at the typed datum (Lemmas 14.24 and 14.37).

At an end of a letter of an owner of a terminal state, the lift of the end read forward and its letter give the sort
that the lift of the end and the letter of the one-letter piece of its port give (`sortAt_cutLift`): at an end reading
the letter dualized, the port is flipped and the lift is moved across the letter. Across a join of the recipe
(`hjoin_ownerJoin`, the hypothesis `hjoin` of `endPuts_ends` at the joins of the recipes): across a composite the two
ends have one port and the lift of the end is that of its partner times the factor of the join, the weight of the join
in the cut graph (`endLift_join`); inside a table the joined ends are read together (`TabJoined`), at one port and one
lift or at the port flipped and the lift moved across its letter, the weight being one; at a rail the sorts do not
depend on the lifts.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

namespace CutGraph

/-- The decorated word of a letter node in an orientation. -/
theorem decoWordAt_letterNode_eq {P : DecoProgram} {n : ℕ} {l : Letter × (ℕ × ℕ)} (h : P.node n = .letter l)
    (o : Bool) : decoWordAt P n o = [(if o then l.1 else dualLetter l.1, l.2, [])] := by
  cases o <;> simp [decoWordAt, word_of_node_letter h, DecoLetter.dual]

section Reads

variable {n : ℕ} {S : CouponSignature n} (letter : ℕ × Bool → Fin n) (endOf : ℕ → Bool) (e0 : ℕ) (addr : ℕ → ℕ)
  (row : List (ℕ × Bool))

/-- The read layers of a node add variables after those of the node. -/
theorem length_varKinds_withReads : ∀ (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) (c : CExpr S),
    (CExpr.varKinds c).length ≤ (CExpr.varKinds (withReads letter endOf e0 addr row pieces c)).length
  | [], _ => le_rfl
  | st :: rest, c => by
      have e : withReads letter endOf e0 addr row (st :: rest) c = withReads letter endOf e0 addr row rest
          (if readPort endOf st ∈ row then
            .comp c (readLayer e0 addr (readPort endOf st) (readPieceOf letter endOf st) row) else c) := rfl
      rw [e]
      refine le_trans ?_ (length_varKinds_withReads rest _)
      split_ifs
      · simp only [CExpr.varKinds, List.length_append]
        omega
      · exact le_rfl

end Reads

section Owners

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K)
  (carries : Fin R.signature.coupons → Bool) (tableSrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (stripL : ℕ → Bool)
  (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (chartL listOne : ℕ → Bool)
  (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool) (p : MacroState)
  {RT : RecordDatum L} {H : Type} [Group H] (TL : LiftedLetters RT R.letters H)
  {tl : Letter → H → Letter} {loT : Letter → Fin RT.letters}

set_option quotPrecheck false in
local notation "DT" => termDeco NT listOne tsrc rail p

/-- **The segment of a letter of an owner of a terminal state is a letter node**: the letter of the program at an end
is the letter of the node read in the orientation of the segment, the one-letter piece of the port of the end reads the
letter of the node in the orientation of the port, and the word of the state at the end carries the letter of the
program. -/
theorem ownerPiece_terminal
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p)
    {x : ℕ × ℕ} {v : ℕ} {r : Recipe} (hown : ownerOf p x.1 = some (v, r)) (hx : x ∈ Expr.positions p.1.1 r) :
    ∃ l : Letter × (ℕ × ℕ), ∃ o : Bool,
      (∀ b, (endLetter DT p (.own x b)).1 = if o then l.1 else dualLetter l.1) ∧
      (∀ b, ((DT).prog p).node (endPort ((DT).raOf p) ((DT).segsAt p) r (x, b)).1 = .letter l) ∧
      (∀ b, (endPort ((DT).raOf p) ((DT).segsAt p) r (x, b)).2 = if endDual r (x, b) then !o else o) ∧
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
  have hE : ∀ b, (endLetter DT p (.own x b)).1 = if s.2.1 then l.1 else dualLetter l.1 := by
    intro b
    show ((decoWordAt ((DT).prog p) ((DT).raOf p x.1) true).getD x.2 ((0, false), (0, 0), [])).1 = _
    have hd : decoWordAt ((DT).prog p) ((DT).raOf p x.1) true = ((DT).prog p).word ((DT).raOf p x.1) := by
      simp [decoWordAt]
    rw [hd, hw, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlen, hs']
    show (orientedLetter ((DT).prog p) s).1 = _
    rw [hO]
  have hW : ((DT).words p).word ((DT).raOf p x.1) = (((DT).prog p).word ((DT).raOf p x.1)).map Prod.fst :=
    (word_eraseDecorated ((DT).prog p) _).symm
  have hxw : x.2 < (((DT).words p).word ((DT).raOf p x.1)).length := by
    rw [hW, List.length_map, hw, List.length_map]
    exact hlen
  refine ⟨l, s.2.1, hE, fun b => ?_, fun b => ?_, hxw, ?_⟩
  · simp only [endPort, hs]
    exact hl
  · simp only [endPort, hs]
  · have hk : (((DT).words p).word ((DT).raOf p x.1))[x.2]? = some (if s.2.1 then l.1 else dualLetter l.1) := by
      rw [hW, List.getElem?_map, hw, List.getElem?_map, List.getElem?_eq_getElem hlen, hs']
      simp only [Option.map_some, hO]
    rw [List.getElem?_eq_getElem hxw] at hk
    exact Option.some.inj hk

/-- **The lift of an end read forward and its letter give the sort that the lift of the end and the letter of its
piece give** (Lemma 14.24), moved on the right by any lift: at an end reading the letter dualized, the lift of the end
is the lift read forward moved across the letter, and the piece reads the dual letter. -/
theorem sortAt_cutLift
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p)
    (hsortR : ∀ (l₁ l₂ : H) (a b : Fin R.letters) (u : H), RT.letterSort (TL.lo l₁ a) = RT.letterSort (TL.lo l₂ b) →
      RT.letterSort (TL.lo (l₁ * u) a) = RT.letterSort (TL.lo (l₂ * u) b))
    (hlo : ∀ x l, loT (tl x l) = TL.lo l (X.letterOf x))
    (hdual : ∀ x l, tl (dualLetter x) (TL.σ (X.letterOf x) * l) = dualLetter (tl x l))
    (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y))
    (hmate : ∀ x, TL.σ (X.letterOf (dualLetter x)) = (TL.σ (X.letterOf x))⁻¹)
    (ρ : ℕ → H) (lt : ℕ → ℕ → ℕ → H) {x : ℕ × ℕ} {b : Bool} {v : ℕ} {r : Recipe}
    (hown : ownerOf p x.1 = some (v, r)) (hx : x ∈ Expr.positions p.1.1 r) (u : H) :
    RT.letterSort (TL.lo (cutLift X NT DT p TL ρ lt (.own x b) * u) (X.letterOf (endLetter DT p (.own x b)).1)) =
      RT.letterSort (TL.lo (endLift TL X ((DT).words p) NT ((DT).raOf p) ((DT).cutsAt p) r (ρ v) (x, b) * u)
        (X.letterOf ((decoWordAt ((DT).prog p) (endPort ((DT).raOf p) ((DT).segsAt p) r (x, b)).1
          (endPort ((DT).raOf p) ((DT).segsAt p) r (x, b)).2).getD 0 ((0, false), (0, 0), [])).1)) := by
  refine hsortR _ _ _ _ u ?_
  obtain ⟨-, -, ha⟩ := ownerOf_spec hown
  obtain ⟨l, o, hE, hnode, hor, hxw, hwx⟩ :=
    ownerPiece_terminal X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p hB hown hx
  rw [decoWordAt_letterNode_eq (hnode b), hor b, hE b]
  simp only [List.getD_cons_zero]
  cases hd : endDual r (x, b)
  · simp only [cutLift, hown, hd, Bool.false_eq_true, ↓reduceIte]
  · have hnd : endDual r (x, !b) = false := by
      rcases endDual_not_both r x with h1 | h1
      · cases b
        · exact h1
        · rw [hd] at h1; cases h1
      · cases b
        · rw [hd] at h1; cases h1
        · exact h1
    simp only [cutLift, hown, hd, ↓reduceIte]
    rw [endLift_letter_dual TL hmate r (ρ v) x b ha hxw hd hnd, hwx]
    have h := sort_dual_shift (X := X) hlo hdual hsd (if o then l.1 else dualLetter l.1)
      (endLift TL X ((DT).words p) NT ((DT).raOf p) ((DT).cutsAt p) r (ρ v) (x, !b))
    have e : dualLetter (if o then l.1 else dualLetter l.1) = if !o then l.1 else dualLetter l.1 := by
      cases o <;> simp [dualLetter]
    rw [e] at h
    exact h.symm

/-- **The lifts at the ends of the owners pass across the joins of their recipes** (Lemmas 14.23, 14.24 and 14.37;
the hypothesis `hjoin` of `endPuts_ends` at a join of a recipe): the lift of an end moved by the
inverse of the weight of the join gives the letter of the end the sort that the lift of its partner gives the letter
of the partner, the owners read at right lifts `ρ` whose leaves are the twists of the occurrences of their recipes. -/
theorem hjoin_ownerJoin
    (hB : BaseFacts X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p)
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
    (ρ : ℕ → H) (lt : ℕ → ℕ → ℕ → H) (leaf : ℕ → H)
    (hleaf : ∀ v < p.1.2.2.length,
      ∀ j < (CExpr.varKinds (nodeExprReadsC X NT T (DT).progOf (DT).addrOf (DT).raOf (decoCapOf NT DT) p
        (vertexAt p v))).length,
        leaf (varOffset X NT T DT hpos transportLabel coreOf rail p v + j) =
          leafTwAt TL X ((DT).words p) (nodeExprReadsC X NT T (DT).progOf (DT).addrOf (DT).raOf (decoCapOf NT DT) p
            (vertexAt p v)) (ρ v) j)
    {x : ℕ × ℕ} {b : Bool} {v : ℕ} {r : Recipe} (hown : ownerOf p x.1 = some (v, r)) {e'' : (ℕ × ℕ) × Bool}
    (hj : Expr.joinPartner p.1.1 listOne tsrc r (x, b) = some e'') :
    RT.letterSort (TL.lo (cutLift X NT DT p TL ρ lt (.own x b) *
        ((joinWeight X NT T DT hpos transportLabel coreOf rail listOne tsrc p (.own x b)).eval leaf (fun _ => 1))⁻¹)
        (X.letterOf (endLetter DT p (.own x b)).1)) =
      RT.letterSort (TL.lo (cutLift X NT DT p TL ρ lt (.own e''.1 e''.2))
        (X.letterOf (endLetter DT p (.own e''.1 e''.2)).1)) := by
  obtain ⟨hv, hvr, ha⟩ := ownerOf_spec hown
  have hSv := hS v hv r hvr
  have hPF := portFacts_terminal hB.segs hB.opp hB.ports hB.once
  obtain ⟨hxpos, hypos⟩ := Expr.joinPartner_mem p.1.1 listOne tsrc r hj
  have hown' : ownerOf p e''.1.1 = some (v, r) :=
    ownerOf_vertex hPF.addrs hv hvr (Expr.addr_of_mem_positions p.1.1 hypos)
  have hw : (joinWeight X NT T DT hpos transportLabel coreOf rail listOne tsrc p (.own x b)).eval leaf (fun _ => 1) =
      (joinFactor NT ((DT).words p) ((DT).raOf p) ((DT).cutsAt p) ((DT).segsAt p) p.1.1 listOne tsrc r 0 (x, b)).eval
        (fun i => leaf (i + varOffset X NT T DT hpos transportLabel coreOf rail p v)) (fun _ => 1) := by
    simp only [joinWeight, hown, hj, Option.isSome_some, ↓reduceIte, AccTerm.eval_shift, ownerFac,
      Bool.false_eq_true]
  by_cases hin : ∃ c ∈ recipeTriples r, Expr.joinPartner p.1.1 listOne tsrc (.coupon c.1 c.2.1 c.2.2) (x, b) = some e''
  · -- inside a table
    obtain ⟨c, hc, hcj⟩ := hin
    cases hrl : rail ((((DT).words p).word ((DT).raOf p x.1)).getD x.2 (0, false))
    swap
    · -- at a rail the sorts do not depend on the lifts
      obtain ⟨l, o, hE, -, -, hxw, hwx⟩ :=
        ownerPiece_terminal X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p hB hown hxpos
      have hr : rail (endLetter DT p (.own x b)).1 = true := by
        rw [hE b, ← hwx, ← List.getD_eq_getElem _ (0, false) hxw]
        exact hrl
      obtain ⟨hJ, -⟩ := endLetter_join X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p hB
        (vertexAt_mem p hv) hvr hj
      rw [hJ]
      split_ifs
      · exact ((hrailSort 1 _ _ hr).1).trans ((hrailSort 1 _ _ hr).2).symm
      · exact ((hrailSort 1 _ _ hr).1).trans ((hrailSort 1 _ _ hr).1).symm
    rw [hw, sortAt_cutLift X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p TL hB hsortR
      hlo hdual hsd hmate ρ lt hown hxpos, ← mul_one (cutLift X NT DT p TL ρ lt (.own e''.1 e''.2)),
      sortAt_cutLift X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p TL hB hsortR hlo
        hdual hsd hmate ρ lt hown' hypos, mul_one]
    obtain ⟨hxc, hyc⟩ := coupon_join_addr p.1.1 listOne tsrc hcj
    rw [joinFactor_coupon_join NT ((DT).words p) ((DT).raOf p) ((DT).cutsAt p) ((DT).segsAt p) p.1.1 listOne tsrc r
      hSv.nodup c hc 0 hcj]
    simp only [AccTerm.eval, inv_one, mul_one]
    have hport' : ∀ e : (ℕ × ℕ) × Bool, (e.1.1 = c.2.1 ∨ e.1.1 = c.2.2) →
        endPort ((DT).raOf p) ((DT).segsAt p) r e =
          endPort ((DT).raOf p) ((DT).segsAt p) (.coupon c.1 c.2.1 c.2.2) e := by
      intro e he
      unfold endPort
      rw [endDual_coupon_atom r hSv.nodup c hc e he]
      rfl
    have hatom : ∀ e : (ℕ × ℕ) × Bool, (e.1.1 = c.2.1 ∨ e.1.1 = c.2.2) →
        atomLift TL X ((DT).words p) NT ((DT).raOf p) ((DT).cutsAt p) r (ρ v) e.1.1 =
          atomLift TL X ((DT).words p) NT ((DT).raOf p) ((DT).cutsAt p) r (ρ v) c.2.2 := by
      intro e he
      rcases he with he | he <;> rw [he]
      exact atomLift_src_eq r hSv.nodup c hc (ρ v)
    rw [hport' (x, b) hxc, hport' e'' hyc, endLift_coupon_atom r hSv.nodup c hc (ρ v) (x, b) hxc,
      endLift_coupon_atom r hSv.nodup c hc (ρ v) e'' hyc, hatom (x, b) hxc, hatom e'' hyc]
    · rcases hSv.tab c hc (x, b) e'' hcj hrl with ⟨hp, hl⟩ | ⟨h1, h2, hl⟩
      · rw [hp, hl]
      · rw [hl, h1, h2]
        obtain ⟨l, o, -, hnode, -, -, -⟩ := ownerPiece_terminal X NT carries tableSrc stripL transportLabel coreOf
          chartL listOne tsrc rail p hB hown hxpos
        have hn := hnode b
        rw [← hport' (x, b) hxc] at h1 h2 ⊢
        generalize hq : endPort ((DT).raOf p) ((DT).segsAt p) r (x, b) = q at hn h1 h2 ⊢
        obtain ⟨n, ob⟩ := q
        simp only at hn ⊢
        rw [decoWordAt_letterNode_eq hn, decoWordAt_letterNode_eq hn, word_of_node_letter hn]
        simp only [List.getD_cons_zero, List.map_cons, List.map_nil, wordPerm_cons, wordPerm_nil, one_mul]
        generalize endLift TL X ((DT).words p) NT ((DT).raOf p) ((DT).cutsAt p) (.coupon c.1 c.2.1 c.2.2)
          (atomLift TL X ((DT).words p) NT ((DT).raOf p) ((DT).cutsAt p) r (ρ v) c.2.2) (x, b) = E
        cases ob
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
          have h := sort_dual_shift (X := X) hlo hdual hsd (dualLetter l.1) E
          rw [hmate, show dualLetter (dualLetter l.1) = l.1 by simp [dualLetter]] at h
          exact h.symm
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
          exact (sort_dual_shift (X := X) hlo hdual hsd l.1 E).symm
  · -- across a composite: one port, the lift moved by the factor of the join
    rw [hw, sortAt_cutLift X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p TL hB hsortR
      hlo hdual hsd hmate ρ lt hown hxpos, ← mul_one (cutLift X NT DT p TL ρ lt (.own e''.1 e''.2)),
      sortAt_cutLift X NT carries tableSrc stripL transportLabel coreOf chartL listOne tsrc rail p TL hB hsortR hlo
        hdual hsd hmate ρ lt hown' hypos, mul_one]
    have hin' : ∀ c ∈ recipeTriples r,
        Expr.joinPartner p.1.1 listOne tsrc (.coupon c.1 c.2.1 c.2.2) (x, b) ≠ some e'' :=
      fun c hc h => hin ⟨c, hc, h⟩
    have hleaf' : ∀ j < (CExpr.varKinds (recipeC NT ((DT).words p) ((DT).raOf p) ((DT).cutsAt p) r)).length,
        (fun i => leaf (i + varOffset X NT T DT hpos transportLabel coreOf rail p v)) (0 + j) =
          varTwist TL ((CExpr.occLifts (outPC TL X ((DT).words p)) (ρ v)
            (recipeC NT ((DT).words p) ((DT).raOf p) ((DT).cutsAt p) r)).getD j none) := by
      intro j hj'
      have hle : (CExpr.varKinds (recipeC NT ((DT).words p) ((DT).raOf p) ((DT).cutsAt p) r)).length ≤
          (CExpr.varKinds (nodeExprReadsC X NT T (DT).progOf (DT).addrOf (DT).raOf (decoCapOf NT DT) p
            (vertexAt p v))).length := by
        unfold nodeExprReadsC
        rw [← nodeExprC_owner (NT := NT) (T := T) (progOf := (DT).progOf) (addrOf := (DT).addrOf) (raOf := (DT).raOf)
          (cutsAtOf := (DT).cutsAt) p (vertexAt p v) r hvr]
        exact length_varKinds_withReads _ _ _ _ _ _ _
      have h := hleaf v hv j (by omega)
      rw [leafTwAt_nodeExprReadsC_owner X NT T DT p TL hvr (ρ v) hj'] at h
      show leaf (0 + j + _) = _
      rw [show 0 + j + varOffset X NT T DT hpos transportLabel coreOf rail p v =
        varOffset X NT T DT hpos transportLabel coreOf rail p v + j by omega, h]
      rfl
    have hjl := endLift_join TL p.1.1 listOne tsrc ((DT).segsAt p) r hSv.nodup hSv.len hSv.segLen hSv.words (ρ v) 0
      (fun i => leaf (i + varOffset X NT T DT hpos transportLabel coreOf rail p v)) (fun _ => 1) hleaf'
      hSv.letTyped hSv.untwisted (x, b) e'' hj hin'
    rw [← hjl, mul_inv_cancel_right, hSv.port (x, b) e'' hj hin']

set_option quotPrecheck false in
local notation "WS" => compressWords (termDeco NT listOne tsrc rail p).progOf (termDeco NT listOne tsrc rail p).addrOf p

set_option quotPrecheck false in
local notation "LAM" => cutLift X NT (termDeco NT listOne tsrc rail p) p TL
  (vertexLift X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p TL)
  (couponLift X NT T (termDeco NT listOne tsrc rail p) hpos transportLabel coreOf rail p TL)

include carries tableSrc stripL chartL in
/-- **Every end of a terminal state is typed by every solution of the cut graph at the lifts of the
ends** (Lemma 14.23);
Lemmas 13.25, 14.24 and 14.37: the lifts at the ends of the owners read forward at the right lifts of their
vertices, those at the ends of the coupon nodes at their port positions, the leaves the twists of the occurrences of
the compiled expression at the lift one; when the starting ends are typed at their start readers. The typing passes
along the uncut letters (`hletter_cutLift`), across the joins of the recipes (`hjoin_ownerJoin`) and across the
ribbons (`hjoin_own_cross`, `hjoin_term`). -/
theorem endPuts_terminal_ends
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
    (st : ℕ × ℕ → H × Fin R.letters)
    (hstart : ∀ e ∈ endsOf (fun _ => false) p, CutStart NT DT rail listOne tsrc p e →
      RT.letterSort (TL.lo (st (endLetter DT p e).2.1).1 (st (endLetter DT p e).2.1).2) =
        RT.letterSort (TL.lo (LAM e) (X.letterOf (endLetter DT p e).1))) :
    ∀ v : CEnd → CutValG H, PathSol X NT T DT hpos transportLabel coreOf rail listOne tsrc p
      (leafTwAt TL X WS (finalKt X NT T DT hpos transportLabel coreOf rail p).1 1) v →
      ∀ e ∈ endsOf (fun _ => false) p, EndPuts X DT p TL st LAM v e := by
  intro v hv
  have hPF := portFacts_terminal hB.segs hB.opp hB.ports hB.once
  have hdualR : ∀ x : Letter, RT.letterSort (TL.lo (TL.σ (X.letterOf x)) (X.letterOf (dualLetter x))) =
      RT.letterSort (TL.lo 1 (X.letterOf x)) := fun x => by
    have h := sort_dual_shift (X := X) hlo hdual hsd x 1
    rwa [mul_one] at h
  have hname : ∀ u < p.1.2.2.length, ∀ k < (vertexAt p u).2.length, (portOf p u k).1 ∈ p.1.ribbonNames :=
    fun u hu k hk => port_mem_ribbons hB.segs hu hk
  have hcap := (finalKt_lifts (hpos := hpos) (transportLabel := transportLabel) (coreOf := coreOf) (rail := rail) hT hP
    empty hmate hok).1.caps
  have hend : EndAtPort X DT p TL (vertexPortLift X NT T DT hpos transportLabel coreOf rail p TL) LAM := by
    refine endAtPort_of_owners (fun _ _ _ => rfl) fun u k i hu r hr hk hi => ?_
    have hSu := hS u hu r hr
    exact ownerEnd_atPort hPF hmate hdualR hsortR hlenW hu hr hSu.out hSu.len hSu.words
      (fun x b hx => by simp only [cutLift, hx]) hk hi
  have hleaf := fun u (hu : u < p.1.2.2.length) => leaf_varOffset (TL := TL) (hpos := hpos)
    (transportLabel := transportLabel) (coreOf := coreOf) (rail := rail) hT hP empty hmate hok hu
  refine endPuts_ends hC hsortR hv LAM hstart
    (hletter_cutLift X NT DT listOne tsrc rail p TL _ _) fun e he e' hb => ?_
  cases e with
  | own x b =>
      rcases hown : ownerOf p x.1 with _ | ⟨u, r⟩
      · simp [bPartner, hown] at hb
      · rcases hj : Expr.joinPartner p.1.1 listOne tsrc r (x, b) with _ | e''
        · exact hjoin_own_cross hT hmate hdualR hsortR hend hcap hlenW hname hown hj hb
        · simp only [bPartner, hown, hj] at hb
          obtain rfl := Option.some.inj hb
          exact hjoin_ownerJoin X NT T carries tableSrc stripL hpos transportLabel coreOf chartL listOne tsrc rail p TL
            hB hsortR hlo hdual hsd hmate hrailSort hS _ _ _ hleaf hown hj
  | term u k i => exact hjoin_term hT hmate hdualR hsortR hend hcap hlenW hname he hb

end Owners

end CutGraph

end SymPlGH.Record.Direct
