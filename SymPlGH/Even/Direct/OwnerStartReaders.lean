module

public import SymPlGH.Even.Direct.OwnerStartWalk

/-!
# The readers of the ends of the route recipes

See Section 14.

At a transport of the route the reader of its new current `N` is the first variable after the readers of its read
inputs, the origin of its first output letter (`outOrigins_couponExpr_transport`), and the reader of its current `M` is
linked to its last input letter (`steps_couponExpr_transport`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-! ## The readers of the flagged segments -/

section Flagged

/-- The flagged places below a number, then the flagged places from it. -/
theorem filter_range_cons_split (f : ℕ → Bool) {n j : ℕ} (hj : j < n) (hf : f j = true) :
    (List.range n).filter f = (List.range j).filter f ++ j :: (List.range' (j + 1) (n - (j + 1))).filter f := by
  have e : List.range n = List.range j ++ j :: List.range' (j + 1) (n - (j + 1)) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = j + 1 + m := ⟨n - (j + 1), by omega⟩
    rw [show j + 1 + m - (j + 1) = m by omega, List.range_eq_range', List.range_eq_range',
      show j + 1 + m = j + (m + 1) by omega, ← List.range'_append_1, List.range'_succ]
    simp
  rw [e, List.filter_append, List.filter_cons_of_pos hf]

/-- **A flagged segment is read at the variable after the readers of the flagged segments before it.** -/
theorem mem_freshCarried_of_flag (P : DecoProgram) {base : ℕ} {segsT : List (ℕ × Bool × Bool × ℕ)}
    {msT : List AccTerm} {fresh : ℕ → Bool} {j : ℕ} (hj : j < segsT.length) (hjm : j < msT.length)
    (hf : fresh j = true) :
    (msT[j], (segsT[j].1, 0, segsT[j].2.1), base + ((List.range j).filter fresh).length) ∈
      freshCarried P base segsT msT fresh := by
  set F := ((segsT.zip msT).zipIdx).filter fun p => fresh p.2 with hF
  set A := (List.range j).filter fresh with hA
  have hmap : F.map Prod.snd = (List.range (min segsT.length msT.length)).filter fresh := by
    rw [hF]
    show ((((segsT.zip msT).zipIdx).filter (fresh ∘ Prod.snd)).map Prod.snd) = _
    rw [← List.filter_map, List.zipIdx_map_snd, List.length_zip, ← List.range_eq_range']
  rw [filter_range_cons_split fresh (show j < min segsT.length msT.length by omega) hf] at hmap
  have hidx : (F.map Prod.snd)[A.length]? = some j := by
    rw [hmap, List.getElem?_append_right (le_refl _), Nat.sub_self]
    rfl
  rw [List.getElem?_map] at hidx
  obtain ⟨p, hp, hpj⟩ := Option.map_eq_some_iff.mp hidx
  have hpm : p ∈ (segsT.zip msT).zipIdx := List.mem_of_mem_filter (List.mem_of_getElem? hp)
  have hpz : (segsT.zip msT)[j]? = some p.1 := by
    have := List.mem_zipIdx_iff_getElem?.mp (show (p.1, p.2) ∈ (segsT.zip msT).zipIdx from hpm)
    rw [hpj] at this
    exact this
  rw [List.getElem?_zip_eq_some] at hpz
  have h1 : p.1.1 = segsT[j] := (Option.some.inj ((List.getElem?_eq_getElem hj).symm.trans hpz.1)).symm
  have h2 : p.1.2 = msT[j] := (Option.some.inj ((List.getElem?_eq_getElem hjm).symm.trans hpz.2)).symm
  rw [freshCarried, List.mem_mapIdx]
  have hlt : A.length < F.length := (List.getElem?_eq_some_iff.mp hp).1
  refine ⟨A.length, hlt, ?_⟩
  rw [List.getElem?_eq_getElem hlt] at hp
  have hp' := Option.some.inj hp
  rw [hp', h1, h2]

/-- **The carried position of a reader layer at a segment of one letter.** -/
theorem mem_carriedAt_index (P : DecoProgram) {base : ℕ} {l : List (ℕ × Bool × Bool × ℕ)} {ms : List AccTerm}
    (h : ∀ σ ∈ l, P.len σ.1 = 1) {j : ℕ} (hj : j < l.length) (hjm : j < ms.length) :
    (ms[j], (l[j].1, 0, l[j].2.1), base + j) ∈ carriedAt P base l ms := by
  rw [carriedAt, letterRefs_one P l ms h, List.mem_mapIdx]
  exact ⟨j, by simp [hj, hjm], by simp [List.getElem_zip]⟩

end Flagged

/-! ## The readers at a transport -/

section Transport

variable (ws : WordProgram) (X : CompressedExpansion R.signature)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (carries : Fin R.signature.coupons → Bool)
  (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc)
  (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc)) (free : List ℕ)

/-- Expressions side by side, at least one, are an expression. -/
theorem tensorList_isSome {n : ℕ} {S : CouponSignature n} : ∀ (c : CExpr S) (cs : List (CExpr S)),
    ∃ r, tensorList (c :: cs) = some r
  | c, [] => ⟨c, rfl⟩
  | c, d :: ds => by
      obtain ⟨r, hr⟩ := tensorList_isSome d ds
      exact ⟨.tensor c r, by simp [tensorList, hr]⟩

/-- Expressions side by side none of which is an occurrence are no occurrence. -/
theorem tensorList_ne_occ {n : ℕ} {S : CouponSignature n} : ∀ (l : List (CExpr S)), (∀ x ∈ l, ∀ k, x ≠ .occ k) →
    ∀ r, tensorList l = some r → ∀ k, r ≠ .occ k
  | [], _, r, h, _ => by simp [tensorList] at h
  | [c], hl, r, h, k => by
      simp only [tensorList, Option.some.injEq] at h
      rw [← h]
      exact hl c (by simp) k
  | c :: d :: cs, _, r, h, k => by
      simp only [tensorList, Option.map_eq_some_iff] at h
      obtain ⟨r', -, rfl⟩ := h
      exact fun h => by cases h

/-- **The readers of the fresh outputs of a transport of the route read its first piece first**: their first output
has the first reader variable as origin. -/
theorem freshReadOf_transport {NT : NodeTables R.signature} {transportLabel : ℕ} {coreOf : ℕ → Option CoreKind}
    {chartL : ℕ → Bool} (hNT : NT.freshFlags = routeFreshFlags transportLabel coreOf chartL) {s t : ℕ}
    (hhead : ∃ c cs, spinePieces ws t = c :: cs) :
    ∃ r, freshReadOf NT ws transportLabel s t = some r ∧
      ∀ vb tb, (outOrigins X ws letterCup tabOrig r vb tb).getD 0 .occOut = .var vb := by
  obtain ⟨c, cs, hsp⟩ := hhead
  have hhf : headFresh transportLabel coreOf chartL transportLabel = true := by
    simp [headFresh, tableSrcAt, lineOut]
  have hflags : pieceFlags NT ws transportLabel s t = true :: List.replicate cs.length false := by
    unfold pieceFlags
    rw [hNT, routeFreshFlags_eq, hsp]
    simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, hhf]
    simp [Function.comp_def, List.map_const']
  have hread : ∀ vb tb, (outOrigins X ws letterCup tabOrig
      (freshPiece (S := R.signature) NT.readLetter ws true c) vb tb).getD 0 .occOut = .var vb := by
    intro vb tb
    simp [freshPiece, outOrigins, PosSrc.through, nVars, CExpr.varKinds]
  unfold freshReadOf
  rw [hflags, hsp]
  simp only [List.any_cons, id_eq, Bool.true_or, ↓reduceIte, List.zipWith_cons_cons]
  rw [zipWith_freshPiece_false NT.readLetter cs]
  cases cs with
  | nil => exact ⟨_, rfl, hread⟩
  | cons d ds =>
      obtain ⟨r', hr'⟩ := tensorList_isSome (S := R.signature) (CExpr.identity (d, false))
        (ds.map fun c => (CExpr.identity (c, false) : CExpr R.signature))
      refine ⟨.tensor (freshPiece NT.readLetter ws true c) r', by simp [tensorList, hr'], fun vb tb => ?_⟩
      have h0 := hread vb tb
      have hne : 0 < (outOrigins X ws letterCup tabOrig (freshPiece (S := R.signature) NT.readLetter ws true c)
          vb tb).length := by
        by_contra hz
        rw [List.getD_eq_default _ _ (by omega)] at h0
        cases h0
      simp only [outOrigins]
      rw [List.getD_append _ _ _ _ hne]
      exact h0

/-- **The new current of a transport of the route has its reader as origin** (Lemma 14.34): the first output
letter of the compiled transport has as origin the variable after the readers of its read inputs. -/
theorem outOrigins_couponExpr_transport {NT : NodeTables R.signature} {transportLabel : ℕ}
    {coreOf : ℕ → Option CoreKind} {chartL : ℕ → Bool}
    (hNT : NT.freshFlags = routeFreshFlags transportLabel coreOf chartL) (hL : NT.listOne transportLabel = true)
    {s t : ℕ} (hhead : ∃ c cs, spinePieces ws t = c :: cs) (vb tb : ℕ) :
    (outOrigins X ws letterCup tabOrig (couponExpr NT ws transportLabel s t) vb tb).getD 0 .occOut =
      .var (vb + inVars NT ws transportLabel s t) := by
  obtain ⟨r, hr, hr0⟩ := freshReadOf_transport ws X letterCup tabOrig hNT hhead
  have hT : ∀ vb' tb', (outOrigins X ws letterCup tabOrig (tableExpr NT ws transportLabel s t) vb' tb').getD 0
      .occOut = .var vb' := by
    intro vb' tb'
    rw [tableExpr_of_some hr]
    simp only [outOrigins]
    rw [getD_map_occOut _ rfl, hr0]
    simp [PosSrc.through, nVars, CExpr.varKinds]
  cases hi : inReadOf NT ws transportLabel s t with
  | none =>
      rw [couponExpr_of_noIn hL hi, hT, inVars_of_none hi, Nat.add_zero]
  | some ri =>
      rw [couponExpr_of_in hL hi]
      simp only [outOrigins]
      rw [getD_map_occOut _ rfl, hT]
      simp [PosSrc.through, inVars, hi]

/-- **Identities side by side and a read piece last link the variable of the read to its input letter.** -/
theorem steps_tensorList_idsLast (rl : Letter → Fin R.letters) (c : ℕ) (hc : 0 < (ws.word c).length) :
    ∀ (cs : List ℕ) (r : CExpr R.signature),
    tensorList ((cs.map fun d => (CExpr.identity (d, false) : CExpr R.signature)) ++
      [freshPiece rl ws true c]) = some r → ∀ vb tb,
      (PosSrc.var vb, PosSrc.inp (cs.flatMap ws.word).length) ∈
        strandStepsF X ws letterCup carries tabOrig tabSteps free r vb tb
  | [], r, h, vb, tb => by
      simp only [List.map_nil, List.nil_append, tensorList, Option.some.injEq] at h
      subst h
      simp [freshPiece, strandStepsF, occReadNode, outOrigins, PosSrc.through, nVars, CExpr.varKinds, portWordAt,
        List.getElem?_range hc]
  | d :: cs, r, h, vb, tb => by
      have hne : (cs.map fun d => (CExpr.identity (d, false) : CExpr R.signature)) ++
          [freshPiece rl ws true c] ≠ [] := by simp
      obtain ⟨y, rest, hyr⟩ := List.exists_cons_of_ne_nil hne
      rw [List.map_cons, List.cons_append, hyr] at h
      simp only [tensorList, Option.map_eq_some_iff] at h
      obtain ⟨r', hr', rfl⟩ := h
      rw [← hyr] at hr'
      have ih := steps_tensorList_idsLast rl c hc cs r' hr'
        (vb + nVars (CExpr.identity (d, false) : CExpr R.signature))
        (tb + nTurns X ws letterCup (CExpr.identity (d, false)))
      have hv : vb + nVars (CExpr.identity (d, false) : CExpr R.signature) = vb := by
        simp [nVars, CExpr.varKinds]
      rw [hv] at ih
      simp only [strandStepsF, List.mem_append, List.mem_map]
      refine Or.inr ⟨_, ih, ?_⟩
      simp only [PosSrc.shiftInp, inLen, portWordAt, List.flatMap_cons, List.length_append, Prod.mk.injEq,
        Bool.false_eq_true, ↓reduceIte, PosSrc.inp.injEq, true_and]
      omega

/-- **The reader of the current of a transport of the route is linked to its last input letter** (Lemma 14.34): its
variable, the first of the compiled transport, and the last letter of its source. -/
theorem steps_couponExpr_transport {NT : NodeTables R.signature} {transportLabel : ℕ}
    (hIn : NT.inFlags = routeInFlags transportLabel) (hL : NT.listOne transportLabel = true) {s t : ℕ}
    (hlast : ∃ init c, spinePieces ws s = init ++ [c] ∧ (ws.word c).length = 1) {ri : CExpr R.signature}
    (hi : inReadOf NT ws transportLabel s t = some ri) (vb tb : ℕ) :
    (PosSrc.var vb, PosSrc.inp ((ws.word s).length - 1)) ∈
      strandStepsF X ws letterCup carries tabOrig tabSteps free (couponExpr NT ws transportLabel s t) vb tb := by
  obtain ⟨init, c, hsp, hc1⟩ := hlast
  have hri := (inReadOf_some hi).2.2
  have hflags : pieceInFlags NT ws transportLabel s t = List.replicate init.length false ++ [true] := by
    have hlen : (pieceInFlags NT ws transportLabel s t).length = init.length + 1 := by simp [pieceInFlags, hsp]
    apply List.ext_getElem (by simp [hlen])
    intro j h1 _
    have hj : j < (spinePieces ws s).length := by
      rw [hsp, List.length_append, List.length_singleton]
      omega
    have e1 : (pieceInFlags NT ws transportLabel s t)[j] = decide (j + 1 = init.length + 1) := by
      simp only [pieceInFlags, List.getElem_map, List.getElem_range, hIn]
      rw [getD_routeInFlags _ _ _ _ _ rfl hj, hsp, List.length_append, List.length_singleton]
    rw [e1]
    by_cases hji : j < init.length
    · rw [List.getElem_append_left (by simpa using hji), List.getElem_replicate]
      simp only [decide_eq_false_iff_not]
      omega
    · have hje : j = init.length := by omega
      subst hje
      rw [List.getElem_append_right (by simp)]
      simp
  rw [hflags, hsp, List.zipWith_append (by simp), zipWith_freshPiece_false NT.readLetter init] at hri
  have hw : (ws.word s).length = (init.flatMap ws.word).length + 1 := by
    rw [← flatMap_spinePieces, hsp, List.flatMap_append, List.length_append, List.flatMap_singleton, hc1]
  have hst := steps_tensorList_idsLast ws X letterCup carries tabOrig tabSteps free NT.readLetter c (by omega) init ri
    (by simpa using hri) vb tb
  rw [couponExpr_of_in hL hi]
  have hor : occReadNode carries ri (tableExpr NT ws transportLabel s t) = false := by
    cases h : occReadNode carries ri (tableExpr NT ws transportLabel s t)
    · rfl
    · exfalso
      obtain ⟨k, ls, hk, -, -⟩ := eq_of_occReadNode h
      refine tensorList_ne_occ _ ?_ ri hri k hk
      intro x hx k'
      simp only [List.mem_append, List.mem_map] at hx
      rcases hx with ⟨d, -, rfl⟩ | hx
      · simp
      · simp only [List.zipWith_cons_cons, List.zipWith_nil_left, List.mem_singleton] at hx
        subst hx
        simp [freshPiece]
  simp only [strandStepsF, hor, Bool.false_eq_true, ↓reduceIte, List.mem_append]
  rw [hw, Nat.add_sub_cancel]
  exact Or.inl hst

include X letterCup tabOrig in
/-- **A transport of the route reads its current** (Lemma 14.34): its node tables read its last input piece and its new
current, so it has readers of its read inputs. -/
theorem inReadOf_transport {NT : NodeTables R.signature} {transportLabel : ℕ} {coreOf : ℕ → Option CoreKind}
    {chartL : ℕ → Bool} (hNT : NT.freshFlags = routeFreshFlags transportLabel coreOf chartL)
    (hIn : NT.inFlags = routeInFlags transportLabel) {s t : ℕ} (hhead : ∃ c cs, spinePieces ws t = c :: cs)
    (hlast : ∃ init c, spinePieces ws s = init ++ [c]) : ∃ ri, inReadOf NT ws transportLabel s t = some ri := by
  obtain ⟨r, hr, -⟩ := freshReadOf_transport ws X letterCup tabOrig hNT hhead
  obtain ⟨init, c, hsp⟩ := hlast
  have hlen : (pieceInFlags NT ws transportLabel s t).length = init.length + 1 := by simp [pieceInFlags, hsp]
  have hlastF : (pieceInFlags NT ws transportLabel s t)[init.length]'(by omega) = true := by
    have hj : init.length < (spinePieces ws s).length := by simp [hsp]
    simp only [pieceInFlags, List.getElem_map, List.getElem_range, hIn]
    rw [getD_routeInFlags _ _ _ _ _ rfl hj, hsp]
    simp
  have hany : (pieceInFlags NT ws transportLabel s t).any id = true :=
    List.any_eq_true.mpr ⟨true, by rw [← hlastF]; exact List.getElem_mem _, rfl⟩
  unfold inReadOf
  rw [hr]
  simp only [hany, ↓reduceIte]
  have hne : List.zipWith (freshPiece (S := R.signature) NT.readLetter ws) (pieceInFlags NT ws transportLabel s t)
      (spinePieces ws s) ≠ [] := by
    intro h
    have := congrArg List.length h
    rw [List.length_zipWith, hlen, hsp] at this
    simp at this
  obtain ⟨y, rest, hyr⟩ := List.exists_cons_of_ne_nil hne
  rw [hyr]
  exact tensorList_isSome y rest

end Transport

/-! ## The ends of a route recipe read by its carried variables -/

section Readers

variable (NT : NodeTables R.signature) (ws : WordProgram) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (cw cv : ℕ → List AccTerm) (P : DecoProgram)
  (X : CompressedExpansion R.signature)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (carries : Fin R.signature.coupons → Bool)
  (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc)
  (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc)) (free : List ℕ)
  (tabV : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R AccTerm)) (rail : Letter → Bool)
  (TableOK : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R AccTerm) → Prop)
  (ws0 : WordProgram) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (chartL : ℕ → Bool)

/-- **An end of a coupon of a route recipe read by a variable** (for Lemma 14.24): the end inside an occurrence
of an output letter off the rails, the new current and the current argument inside a transport. -/
def ReaderEnd (c : ℕ × ℕ × ℕ) (y : ℕ × ℕ) (b : Bool) : Prop :=
  (NT.listOne c.1 = false ∧ y.1 = c.2.2 ∧ y.2 < (ws0.word c.2.2).length ∧ b = false ∧
      rail (Expr.letterOf ws0 y) = false) ∨
    (c.1 = transportLabel ∧ y.1 = c.2.2 ∧ y.2 = 0 ∧ 0 < (ws0.word c.2.2).length ∧ b = false) ∨
    (c.1 = transportLabel ∧ y.1 = c.2.1 ∧ y.2 + 1 = (ws0.word c.2.1).length ∧ b = true)

/-- **The variable of the reader of an end of a coupon** at the variable offset `vb` of the coupon: at an occurrence
reading the empty word the reader of its output letter, at a table the reader of its current argument first, then the
reader of its new current. -/
def readerVar (c : ℕ × ℕ × ℕ) (vb : ℕ) (y : ℕ × ℕ) (b : Bool) : ℕ :=
  if NT.listOne c.1 then (if b then vb else vb + inVars NT ws c.1 (ra c.2.1) (ra c.2.2)) else vb + 1 + y.2

variable (hws : ∀ a, (P.word a).map Prod.fst = ws.word a)

omit hws in
/-- A segment of width one has length one. -/
theorem len_of_segWidth {σ : ℕ × Bool × Bool × ℕ} (hws : ∀ a, (P.word a).map Prod.fst = ws.word a)
    (h : segWidth ws σ = 1) : P.len σ.1 = 1 := by
  show (P.word σ.1).length = 1
  rw [← List.length_map (f := Prod.fst), hws]
  exact h

include hws in
/-- **An end of a coupon of the route read by a variable has its reader among the carried positions of the coupon**
(Lemma 14.34): a start exactly when its segment leaves the coupon, its variable the origin of the end, or, at
the current argument of a transport, linked to it. -/
theorem readerEnd_entry_coupon {l s t offW vb tb : ℕ} {ms : List AccTerm} {Φ : PosSrc → PosSrc}
    {Lk : List (PosSrc × PosSrc)} (hst : s ≠ t)
    (hR : OccInputsEmpty NT ws ra (.coupon l s t)) (hW : WordsOK NT ws ra cutsAt segs P X carries (.coupon l s t))
    (hA : AtomsOK NT ws ra cutsAt segs cw cv tabV rail TableOK (.coupon l s t) offW vb ms)
    (hl : ms.length = (segs (ra s)).length)
    (hoS : ∀ σ ∈ segs (ra s), segWidth ws σ = 1) (hoT : ∀ σ ∈ segs (ra t), segWidth ws σ = 1)
    (hlenS : (segs (ra s)).length = (ws0.word s).length) (hlenT : (segs (ra t)).length = (ws0.word t).length)
    (hLtl : l = transportLabel → NT.listOne l = true)
    (hNT : NT.freshFlags = routeFreshFlags transportLabel coreOf chartL)
    (hIn : NT.inFlags = routeInFlags transportLabel)
    (hsh : NT.listOne l = true → RouteTableShape ws ra segs ws0 rail transportLabel coreOf chartL (l, s, t))
    (hdec : NT.listOne l = false → NT.decoder l = true →
      rail (Expr.letterOf ws0 (t, (ws0.word t).length - 1)) = true)
    (hΦ : PosCtx Φ)
    (hLk : LinksLift X ws letterCup carries tabOrig tabSteps free Φ (couponExpr NT ws l (ra s) (ra t)) vb tb Lk)
    {y : ℕ × ℕ} {b : Bool} (hy : ReaderEnd NT rail ws0 transportLabel (l, s, t) y b) :
    ∃ e ∈ passCarried NT ws ra cutsAt segs cw cv P (.coupon l s t) offW vb ms,
      e.2.2 = readerVar NT ws ra (l, s, t) vb y b ∧
      recipeStartF NT ws ra cutsAt segs (.coupon l s t) vb e.2.2 =
        (((segs (ra y.1)).getD y.2 (0, false, false, 0)).2.2.1 != b) ∧
      (Φ (endOrig NT ws ra cutsAt segs X letterCup tabOrig (.coupon l s t) vb tb (y, b) 0) ≠ .occOut →
        Relation.EqvGen (fun p q => (p, q) ∈ Lk) (.var e.2.2)
          (Φ (endOrig NT ws ra cutsAt segs X letterCup tabOrig (.coupon l s t) vb tb (y, b) 0))) := by
  have hPT : ∀ σ ∈ segs (ra t), P.len σ.1 = 1 := fun σ h => len_of_segWidth ws P hws (hoT σ h)
  have hwsT : ∀ σ ∈ segs (ra t), (ws.word σ.1).length = 1 := fun σ h => hoT σ h
  rcases hy with ⟨hL, hy1, hy2, rfl, hyr⟩ | ⟨htl, hy1, hy2, ht0, rfl⟩ | ⟨htl, hy1, hy2, rfl⟩
  · -- an output letter of an occurrence, off the rails
    obtain ⟨y1, j⟩ := y
    simp only at hy1 hy2
    subst hy1
    have hW0 := hW
    obtain ⟨hs, ht, hocc, -⟩ := hW0
    obtain ⟨k, hk, hin, hout, -, -⟩ := hocc hL
    have he0 : ws.word (ra s) = [] := hR (l, s, y1) (by simp [recipeTriples]) hL
    have hin0 : R.signature.input k = [] := by rw [hin, he0]; rfl
    have hcvl : (cv vb).length = (segs (ra y1)).length := by
      have := hA
      simp only [AtomsOK, hL, Bool.false_eq_true, ↓reduceIte] at this
      exact this
    have hjT : j < (segs (ra y1)).length := by omega
    -- the reader of the letter
    have hjL : j < (match decoderLeg NT ws l (ra y1) k with
        | some _ => (segs (ra y1)).dropLast
        | none => segs (ra y1)).length := by
      cases hd : decoderLeg NT ws l (ra y1) k with
      | none => simpa [hd] using hjT
      | some r =>
          simp only [List.length_dropLast]
          obtain ⟨hdec', -⟩ := decoderLeg_spec hd
          by_contra hc
          have hj' : j = (ws0.word y1).length - 1 := by omega
          rw [hj', hdec hL hdec'] at hyr
          exact absurd hyr (by decide)
    have hmem : ((cv vb)[j]'(by omega), ((segs (ra y1))[j].1, 0, (segs (ra y1))[j].2.1), vb + 1 + j) ∈
        passCarried NT ws ra cutsAt segs cw cv P (.coupon l s y1) offW vb ms := by
      have he' : passCarried NT ws ra cutsAt segs cw cv P (.coupon l s y1) offW vb ms =
          passCarried NT ws ra (fun _ => []) segs cw cv P (.coupon l s y1) offW vb ms := rfl
      rw [he', passCarried_coupon_emptyIn NT ws ra segs P X cw cv hws hL hk hs he0 hin hl]
      have hcj : j < (cv vb).length := by omega
      cases hd : decoderLeg NT ws l (ra y1) k with
      | none => exact mem_carriedAt_index P hPT hjT hcj
      | some r =>
          have hjd : j < (segs (ra y1)).dropLast.length := by
            rw [List.length_dropLast]
            simp only [hd, List.length_dropLast] at hjL
            exact hjL
          have h := mem_carriedAt_index P (base := vb + 1) (l := (segs (ra y1)).dropLast)
            (fun σ hσ => hPT σ (List.dropLast_subset _ hσ)) hjd hcj
          simp only [List.getElem_dropLast] at h
          exact h
    refine ⟨_, hmem, by simp [readerVar, hL], ?_, fun _ => ?_⟩
    · simp only [recipeStartF, hL, Bool.false_eq_true, ↓reduceIte, hk, hin0, List.length_nil, Nat.add_zero]
      have hlt : vb + 1 + j < vb + nVars (couponExpr NT ws l (ra s) (ra y1)) :=
        (passCarried_vars NT ws ra cutsAt segs cw cv tabV rail P X carries TableOK hws (.coupon l s y1) offW vb ms
          hW hA
          (by simpa [Expr.segSrc] using hl) _ hmem).2
      rw [show vb + 1 + j - (vb + 1) = j by omega,
        segDirAt_one ws hwsT (List.getElem?_eq_getElem hjT)]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjT, Option.getD_some, Bool.bne_false]
      simp [show vb + 1 ≤ vb + 1 + j by omega, hlt]
    · -- the variable is the origin of the end
      have hpos : letPos ws ra segs (y1, j) = j := letPos_eq_index ws ra segs hoT (by omega)
      have ho : endOrig NT ws ra cutsAt segs X letterCup tabOrig (.coupon l s y1) vb tb ((y1, j), false) 0 =
          .var (vb + 1 + j) := by
        simp only [endOrig, Ne.symm hst, ↓reduceIte, hpos, Nat.add_zero]
        have hN : (R.signature.output k).length = (segs (ra y1)).length := by
          rw [hout, List.length_map, ← sum_segWidth_of_word ws P hws ht, sum_segWidth_eq_length hoT]
        cases hd : decoderLeg NT ws l (ra y1) k with
        | none =>
            have hce : couponExpr NT ws l (ra s) (ra y1) = occExpr k := by simp [couponExpr, hL, hk, hd]
            rw [hce, outOrigins_occExpr ws X letterCup tabOrig k vb tb j (by omega), hin0]
            simp
        | some r =>
            have hce : couponExpr NT ws l (ra s) (ra y1) = decoderExpr k r := by simp [couponExpr, hL, hk, hd]
            have hjL' : j < (segs (ra y1)).length - 1 := by simpa [hd] using hjL
            rw [hce, outOrigins_decoderExpr ws X letterCup tabOrig k r vb tb j
              (by rw [List.length_dropLast]; omega), hin0]
            simp
      rw [ho, hΦ.var]
      exact .refl _
  · -- the new current of a transport
    obtain ⟨y1, j⟩ := y
    simp only at hy1 hy2 htl ht0
    subst hy1 hy2
    subst l
    have hL : NT.listOne transportLabel = true := hLtl rfl
    have H := hsh hL
    have hcwl : (cw (offW + inWords NT ws transportLabel (ra s) (ra y1))).length = (segs (ra y1)).length := by
      have := hA
      simp only [AtomsOK, hL, ↓reduceIte] at this
      exact this.1
    have ht0' : 0 < (segs (ra y1)).length := by omega
    have hhf : headFresh transportLabel coreOf chartL transportLabel = true := by
      simp [headFresh, tableSrcAt, lineOut]
    have hf0 : segFresh NT segs transportLabel (ra s) (ra y1) 0 = true := by
      simp only [segFresh, segFlags, hNT, routeFreshFlags_eq, hhf]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ht0']
      rfl
    have hmem0 := mem_freshCarried_of_flag P (base := vb + inVars NT ws transportLabel (ra s) (ra y1))
      (msT := cw (offW + inWords NT ws transportLabel (ra s) (ra y1))) ht0'
      (by omega) hf0
    simp only [List.range_zero, List.filter_nil, List.length_nil, Nat.add_zero] at hmem0
    have hmem : ((cw (offW + inWords NT ws transportLabel (ra s) (ra y1)))[0]'(by omega),
        ((segs (ra y1))[0].1, 0, (segs (ra y1))[0].2.1), vb + inVars NT ws transportLabel (ra s) (ra y1)) ∈
        passCarried NT ws ra cutsAt segs cw cv P (.coupon transportLabel s y1) offW vb ms := by
      simp only [passCarried, hL, ↓reduceIte, List.mem_append]
      exact Or.inr hmem0
    refine ⟨_, hmem, by simp [readerVar, hL], ?_, fun _ => ?_⟩
    · have hlt := (passCarried_vars NT ws ra cutsAt segs cw cv tabV rail P X carries TableOK hws
        (.coupon transportLabel s y1) offW vb ms hW hA (by simpa [Expr.segSrc] using hl) _ hmem).2
      have hfirst : ((List.range (segs (ra y1)).length).filter (segFresh NT segs transportLabel (ra s) (ra y1)))[0]? =
          some 0 := by
        rw [filter_range_cons_split _ ht0' hf0]
        rfl
      have hlt' : inVars NT ws transportLabel (ra s) (ra y1) <
          nVars (couponExpr NT ws transportLabel (ra s) (ra y1)) := by
        simp only [recipeC, translateRecipeCut] at hlt
        omega
      simp only [recipeStartF, hL, ↓reduceIte, Nat.sub_self, freshStartAt, hfirst]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht0', Option.getD_some, Bool.bne_false]
      simp [hlt']
    · have hpos : letPos ws ra segs (y1, 0) = 0 := letPos_eq_index ws ra segs hoT (by omega)
      have hhead : ∃ c cs, spinePieces ws (ra y1) = c :: cs := by
        obtain ⟨c, cs, hsp, -⟩ := H.head hhf
        exact ⟨c, cs, hsp⟩
      have ho : endOrig NT ws ra cutsAt segs X letterCup tabOrig (.coupon transportLabel s y1) vb tb ((y1, 0), false)
          0 = .var (vb + inVars NT ws transportLabel (ra s) (ra y1)) := by
        simp only [endOrig, Ne.symm hst, ↓reduceIte, hpos, Nat.add_zero]
        exact outOrigins_couponExpr_transport ws X letterCup tabOrig hNT hL hhead vb tb
      rw [ho, hΦ.var]
      exact .refl _
  · -- the current argument of a transport
    obtain ⟨y1, j⟩ := y
    simp only at hy1 hy2 htl
    subst hy1
    subst l
    have hL : NT.listOne transportLabel = true := hLtl rfl
    have H := hsh hL
    have hhf : headFresh transportLabel coreOf chartL transportLabel = true := by
      simp [headFresh, tableSrcAt, lineOut]
    have hhead : ∃ c cs, spinePieces ws (ra t) = c :: cs := by
      obtain ⟨c, cs, hsp, -⟩ := H.head hhf
      exact ⟨c, cs, hsp⟩
    obtain ⟨init, d, hsp, hd1⟩ := H.last rfl
    obtain ⟨ri, hri⟩ := inReadOf_transport ws X letterCup tabOrig hNT hIn hhead ⟨init, d, hsp⟩
    have hj : j < (segs (ra y1)).length := by omega
    have hflagj : ∀ i < (segs (ra y1)).length,
        segInFresh NT segs transportLabel (ra y1) (ra t) i = decide (i + 1 = (segs (ra y1)).length) := by
      intro i hi
      simp only [segInFresh, segInFlags]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi, Option.map_some,
        Option.getD_some, hIn, getD_routeInFlags _ _ _ _ _ rfl hi]
    have hflag : segInFresh NT segs transportLabel (ra y1) (ra t) j = true := by
      rw [hflagj j hj]
      simp only [decide_eq_true_eq]
      omega
    have hnone : (List.range j).filter (segInFresh NT segs transportLabel (ra y1) (ra t)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro i hi
      have hi' := List.mem_range.mp hi
      rw [hflagj i (by omega)]
      simp only [decide_eq_true_eq]
      omega
    have hmem0 := mem_freshCarried_of_flag P (base := vb) (msT := ms) hj (by omega) hflag
    rw [hnone, List.length_nil, Nat.add_zero] at hmem0
    have hin : ((ms[j]'(by omega)), ((segs (ra y1))[j].1, 0, (segs (ra y1))[j].2.1), vb) ∈
        inCarried NT ws P segs transportLabel (ra y1) (ra t) vb ms := by
      simp only [inCarried, hri]
      exact hmem0
    have hmem : ((ms[j]'(by omega)), ((segs (ra y1))[j].1, 0, (segs (ra y1))[j].2.1), vb) ∈
        passCarried NT ws ra cutsAt segs cw cv P (.coupon transportLabel y1 t) offW vb ms := by
      simp only [passCarried, hL, ↓reduceIte, List.mem_append]
      exact Or.inl hin
    have hfa := hW.2.2.2 hL
    have hiv : 0 < inVars NT ws transportLabel (ra y1) (ra t) := by
      rw [inVars_eq_length hfa vb ms hl]
      exact List.length_pos_of_mem hin
    refine ⟨_, hmem, by simp [readerVar, hL], ?_, fun hne => ?_⟩
    · have hfirst : ((List.range (segs (ra y1)).length).filter
          (segInFresh NT segs transportLabel (ra y1) (ra t)))[0]? = some j := by
        rw [filter_range_cons_split _ hj hflag, hnone]
        rfl
      simp only [recipeStartF, hL, ↓reduceIte, Nat.sub_self, inStartAt, hfirst]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
      simp [hiv, hiv.ne']
    · have hpos : letPos ws ra segs (y1, j) = j := letPos_eq_index ws ra segs hoS (by omega)
      have ho : endOrig NT ws ra cutsAt segs X letterCup tabOrig (.coupon transportLabel y1 t) vb tb ((y1, j), true)
          0 = .inp j := by
        simp only [endOrig, ↓reduceIte, hpos, Nat.add_zero]
      have hwl : (ws.word (ra y1)).length = (segs (ra y1)).length := by
        rw [← sum_segWidth_of_word ws P hws hW.1, sum_segWidth_eq_length hoS]
      have hstep := steps_couponExpr_transport ws X letterCup carries tabOrig tabSteps free hIn hL
        ⟨init, d, hsp, hd1⟩ hri vb tb
      rw [hwl, show (segs (ra y1)).length - 1 = j by omega] at hstep
      rw [ho] at hne ⊢
      have h := hLk _ hstep (by simp only [hΦ.var]; exact fun h => by cases h) hne
      rw [hΦ.var] at h
      exact .rel _ _ h

include hws in
/-- **Every carried position of a coupon of the route reads an end of the coupon read by a variable** (Lemma 14.34): at
an occurrence reading the empty word an output letter off the rails, at a transport its new current or its current
argument, at its variable. -/
theorem entry_readerEnd_coupon {l s t offW vb : ℕ} {ms : List AccTerm}
    (hR : OccInputsEmpty NT ws ra (.coupon l s t)) (hW : WordsOK NT ws ra cutsAt segs P X carries (.coupon l s t))
    (hA : AtomsOK NT ws ra cutsAt segs cw cv tabV rail TableOK (.coupon l s t) offW vb ms)
    (hl : ms.length = (segs (ra s)).length) (hoT : ∀ σ ∈ segs (ra t), segWidth ws σ = 1)
    (hlenS : (segs (ra s)).length = (ws0.word s).length) (hlenT : (segs (ra t)).length = (ws0.word t).length)
    (hNT : NT.freshFlags = routeFreshFlags transportLabel coreOf chartL)
    (hIn : NT.inFlags = routeInFlags transportLabel) (hchart : l ≠ transportLabel → chartL l = false)
    (hoffO : NT.listOne l = false → ∀ k, NT.occOf l (ws.word (ra s)) (ws.word (ra t)) = some k →
      ∀ j < (match decoderLeg NT ws l (ra t) k with
        | some _ => (segs (ra t)).dropLast
        | none => segs (ra t)).length, rail (Expr.letterOf ws0 (t, j)) = false) :
    ∀ e ∈ passCarried NT ws ra cutsAt segs cw cv P (.coupon l s t) offW vb ms,
      ∃ y b, ReaderEnd NT rail ws0 transportLabel (l, s, t) y b ∧ e.2.2 = readerVar NT ws ra (l, s, t) vb y b := by
  intro e he
  have hPT : ∀ σ ∈ segs (ra t), P.len σ.1 = 1 := fun σ h => len_of_segWidth ws P hws (hoT σ h)
  cases hL : NT.listOne l
  · -- an occurrence of empty input
    have hW0 := hW
    obtain ⟨hs, -, hocc, -⟩ := hW0
    obtain ⟨k, hk, hin, -⟩ := hocc hL
    have he0 : ws.word (ra s) = [] := hR (l, s, t) (by simp [recipeTriples]) hL
    have he' : e ∈ passCarried NT ws ra (fun _ => []) segs cw cv P (.coupon l s t) offW vb ms := he
    rw [passCarried_coupon_emptyIn NT ws ra segs P X cw cv hws hL hk hs he0 hin hl] at he'
    have hPL : ∀ σ ∈ (match decoderLeg NT ws l (ra t) k with
        | some _ => (segs (ra t)).dropLast
        | none => segs (ra t)), P.len σ.1 = 1 := fun σ hσ => hPT σ (by
      cases hd : decoderLeg NT ws l (ra t) k with
      | none => simpa [hd] using hσ
      | some _ => simp only [hd] at hσ; exact (List.dropLast_prefix _).subset hσ)
    obtain ⟨j, σ, m, hσ, -, rfl⟩ := mem_carriedAt_one P hPL he'
    have hjL := lt_length_of_getElem? hσ
    have hjT : j < (segs (ra t)).length := by
      cases hd : decoderLeg NT ws l (ra t) k with
      | none => simp only [hd] at hjL; exact hjL
      | some _ => simp only [hd, List.length_dropLast] at hjL; omega
    refine ⟨(t, j), false, Or.inl ⟨hL, rfl, by show j < (ws0.word t).length; omega, rfl, hoffO hL k hk j hjL⟩, ?_⟩
    simp [readerVar, hL]
  · simp only [passCarried, hL, ↓reduceIte, List.mem_append] at he
    rcases he with he | he
    · -- a reader of a read input: the current argument of a transport
      unfold inCarried at he
      cases hi : inReadOf NT ws l (ra s) (ra t) with
      | none => simp [hi] at he
      | some ri =>
          simp only [hi] at he
          obtain ⟨i, j, σ, m, hij, hσ, -, rfl⟩ := mem_freshCarried P hl he
          obtain ⟨hflag, hj⟩ := flag_of_getElem?_filter hij
          have hj' : j < (segs (ra s)).length := hj
          simp only [segInFresh, segInFlags] at hflag
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj', Option.map_some,
            Option.getD_some, hIn] at hflag
          by_cases htl : l = transportLabel
          · rw [getD_routeInFlags _ _ _ _ _ htl hj', decide_eq_true_eq] at hflag
            -- the only read segment is the last one, so the reader is the first one
            have hi0 : i = 0 := by
              by_contra hne
              have hlt := lt_length_of_getElem? hij
              have hsplit := filter_range_cons_split (segInFresh NT segs l (ra s) (ra t)) hj' (by
                simp only [segInFresh, segInFlags]
                rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj', Option.map_some,
                  Option.getD_some, hIn, getD_routeInFlags _ _ _ _ _ htl hj', decide_eq_true_eq]
                exact hflag)
              have hA0 : (List.range j).filter (segInFresh NT segs l (ra s) (ra t)) = [] := by
                rw [List.filter_eq_nil_iff]
                intro i' hi'
                have hi'' := List.mem_range.mp hi'
                simp only [segInFresh, segInFlags]
                rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega), Option.map_some,
                  Option.getD_some, hIn, getD_routeInFlags _ _ _ _ _ htl (by omega)]
                simp only [decide_eq_true_eq]
                omega
              have hB0 : (List.range' (j + 1) ((segs (ra s)).length - (j + 1))).filter
                  (segInFresh NT segs l (ra s) (ra t)) = [] := by
                rw [show (segs (ra s)).length - (j + 1) = 0 by omega]
                rfl
              rw [hsplit, hA0, hB0] at hlt
              simp only [List.nil_append, List.length_singleton] at hlt
              omega
            subst hi0
            refine ⟨(s, j), true, Or.inr (Or.inr ⟨htl, rfl, by simp only; omega, rfl⟩), ?_⟩
            simp [readerVar, hL]
          · simp [routeInFlags, htl] at hflag
    · -- a reader of a fresh output: the new current of a transport
      have hcwl : (cw (offW + inWords NT ws l (ra s) (ra t))).length = (segs (ra t)).length := by
        have := hA
        simp only [AtomsOK, hL, ↓reduceIte] at this
        exact this.1
      obtain ⟨i, j, σ, m, hij, hσ, -, rfl⟩ := mem_freshCarried P hcwl he
      obtain ⟨hflag, hj⟩ := flag_of_getElem?_filter hij
      simp only [segFresh, segFlags, hNT, routeFreshFlags_eq] at hflag
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj, Option.map_some,
        Option.getD_some, Bool.and_eq_true, decide_eq_true_eq] at hflag
      obtain ⟨rfl, hhf⟩ := hflag
      have htl : l = transportLabel := by
        by_contra htl
        simp [headFresh, lineOut, htl, hchart htl] at hhf
      have hi0 : i = 0 := by
        have hlt := lt_length_of_getElem? hij
        have hsplit := filter_range_cons_split (segFresh NT segs l (ra s) (ra t)) hj (by
          simp only [segFresh, segFlags, hNT, routeFreshFlags_eq]
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
          simp [hhf])
        have hB0 : ∀ i' ∈ List.range' 1 ((segs (ra t)).length - 1),
            segFresh NT segs l (ra s) (ra t) i' = false := by
          intro i' hi'
          rw [List.mem_range'_1] at hi'
          simp only [segFresh, segFlags, hNT, routeFreshFlags_eq]
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
          simp only [Option.map_some, Option.getD_some, Bool.and_eq_false_iff, decide_eq_false_iff_not]
          exact Or.inl (by omega)
        rw [hsplit, List.range_zero, List.filter_nil, List.nil_append, List.filter_eq_nil_iff.mpr
          (fun i' hi' => by rw [hB0 i' hi']; simp)] at hlt
        simp only [List.length_singleton] at hlt
        omega
      subst hi0
      refine ⟨(t, 0), false, Or.inr (Or.inl ⟨htl, rfl, rfl, by show 0 < (ws0.word t).length; omega, rfl⟩), ?_⟩
      simp [readerVar, hL]

/-- **The facts of a route recipe its readers use** (for Lemma 14.24): segments of one letter, one per
letter of the words of the recipe; its transports of list `1`, its tables of list `1` of the shapes of the route; no
chart; the legs of its decoders on the rails and the letters its occurrences carry off the rails; the new current and
the current argument of every transport off the rails. -/
structure ReaderFacts (r : Recipe) : Prop where
  one : ∀ a ∈ r.addresses, ∀ σ ∈ segs (ra a), segWidth ws σ = 1
  len : ∀ a ∈ r.addresses, (segs (ra a)).length = (ws0.word a).length
  tl : ∀ c ∈ recipeTriples r, c.1 = transportLabel → NT.listOne c.1 = true
  shape : ∀ c ∈ recipeTriples r, NT.listOne c.1 = true →
    RouteTableShape ws ra segs ws0 rail transportLabel coreOf chartL c
  dec : ∀ c ∈ recipeTriples r, NT.listOne c.1 = false → NT.decoder c.1 = true →
    rail (Expr.letterOf ws0 (c.2.2, (ws0.word c.2.2).length - 1)) = true
  chart : ∀ c ∈ recipeTriples r, c.1 ≠ transportLabel → chartL c.1 = false
  offOcc : ∀ c ∈ recipeTriples r, NT.listOne c.1 = false → ∀ k,
    NT.occOf c.1 (ws.word (ra c.2.1)) (ws.word (ra c.2.2)) = some k →
    ∀ j < (match decoderLeg NT ws c.1 (ra c.2.2) k with
      | some _ => (segs (ra c.2.2)).dropLast
      | none => segs (ra c.2.2)).length, rail (Expr.letterOf ws0 (c.2.2, j)) = false
  offTr : ∀ c ∈ recipeTriples r, c.1 = transportLabel →
    rail (Expr.letterOf ws0 (c.2.2, 0)) = false ∧ rail (Expr.letterOf ws0 (c.2.1, (ws0.word c.2.1).length - 1)) = false

omit hws in
/-- The facts hold at the parts of a recipe. -/
theorem ReaderFacts.mono {r r' : Recipe} (H : ReaderFacts NT ws ra segs rail ws0 transportLabel coreOf chartL r)
    (ha : ∀ a ∈ r'.addresses, a ∈ r.addresses) (hc : ∀ c ∈ recipeTriples r', c ∈ recipeTriples r) :
    ReaderFacts NT ws ra segs rail ws0 transportLabel coreOf chartL r' :=
  ⟨fun a h => H.one a (ha a h), fun a h => H.len a (ha a h), fun c h => H.tl c (hc c h),
    fun c h => H.shape c (hc c h), fun c h => H.dec c (hc c h), fun c h => H.chart c (hc c h),
    fun c h => H.offOcc c (hc c h), fun c h => H.offTr c (hc c h)⟩

omit hws in
/-- The reader facts of a composite hold for its two factors. -/
theorem readerFacts_comp {f g : Recipe}
    (H : ReaderFacts NT ws ra segs rail ws0 transportLabel coreOf chartL (.comp f g)) :
    ReaderFacts NT ws ra segs rail ws0 transportLabel coreOf chartL f ∧
      ReaderFacts NT ws ra segs rail ws0 transportLabel coreOf chartL g :=
  ⟨ReaderFacts.mono NT ws ra segs rail ws0 transportLabel coreOf chartL H (fun _ h => List.mem_append_left _ h)
      (fun _ h => List.mem_append_left _ h),
    ReaderFacts.mono NT ws ra segs rail ws0 transportLabel coreOf chartL H (fun _ h => List.mem_append_right _ h)
      (fun _ h => List.mem_append_right _ h)⟩

omit hws in
/-- The reader facts of a tensor hold for its two factors. -/
theorem readerFacts_tensor {f g : Recipe}
    (H : ReaderFacts NT ws ra segs rail ws0 transportLabel coreOf chartL (.tensor f g)) :
    ReaderFacts NT ws ra segs rail ws0 transportLabel coreOf chartL f ∧
      ReaderFacts NT ws ra segs rail ws0 transportLabel coreOf chartL g :=
  ⟨ReaderFacts.mono NT ws ra segs rail ws0 transportLabel coreOf chartL H (fun _ h => List.mem_append_left _ h)
      (fun _ h => List.mem_append_left _ h),
    ReaderFacts.mono NT ws ra segs rail ws0 transportLabel coreOf chartL H (fun _ h => List.mem_append_right _ h)
      (fun _ h => List.mem_append_right _ h)⟩

/-- The start variables of the first arm of a composite are those of the composite, below its variables. -/
theorem recipeStartF_left {f g : Recipe} {vb v : ℕ} (hv : v < vb + nVars (recipeC NT ws ra cutsAt f)) :
    (recipeStartF NT ws ra cutsAt segs f vb v || recipeStartF NT ws ra cutsAt segs g
      (vb + nVars (recipeC NT ws ra cutsAt f)) v) = recipeStartF NT ws ra cutsAt segs f vb v := by
  cases hg : recipeStartF NT ws ra cutsAt segs g (vb + nVars (recipeC NT ws ra cutsAt f)) v
  · simp
  · have := (recipeStartF_range NT ws ra cutsAt segs g _ v hg).1
    omega

/-- The start variables of the second arm of a composite are those of the composite, above the variables of the first
arm. -/
theorem recipeStartF_right {f g : Recipe} {vb v : ℕ} (hv : vb + nVars (recipeC NT ws ra cutsAt f) ≤ v) :
    (recipeStartF NT ws ra cutsAt segs f vb v || recipeStartF NT ws ra cutsAt segs g
      (vb + nVars (recipeC NT ws ra cutsAt f)) v) =
      recipeStartF NT ws ra cutsAt segs g (vb + nVars (recipeC NT ws ra cutsAt f)) v := by
  cases hf : recipeStartF NT ws ra cutsAt segs f vb v
  · simp
  · have := (recipeStartF_range NT ws ra cutsAt segs f _ v hf).2
    omega

include hws in
/-- **Every end of a route recipe read by a variable has its reader among the carried positions of the recipe**
(for Lemma 14.24), lifted along a context: a start exactly when its segment leaves its coupon, and linked to the
origin of the end. -/
theorem readerEnd_entry (hNT : NT.freshFlags = routeFreshFlags transportLabel coreOf chartL)
    (hIn : NT.inFlags = routeInFlags transportLabel) :
    ∀ (r : Recipe) (offW vb tb : ℕ) (ms : List AccTerm) (Φ : PosSrc → PosSrc) (Lk : List (PosSrc × PosSrc)),
      r.addresses.Nodup → OccInputsEmpty NT ws ra r → WordsOK NT ws ra cutsAt segs P X carries r →
      AtomsOK NT ws ra cutsAt segs cw cv tabV rail TableOK r offW vb ms → ms.length = (r.segSrc segs ra).length →
      ReaderFacts NT ws ra segs rail ws0 transportLabel coreOf chartL r → PosCtx Φ →
      LinksLift X ws letterCup carries tabOrig tabSteps free Φ (recipeC NT ws ra cutsAt r) vb tb Lk →
      ∀ c ∈ recipeTriples r, ∀ y b, ReaderEnd NT rail ws0 transportLabel c y b →
        ∃ e ∈ passCarriedR NT ws ra cutsAt segs cw cv P r offW vb ms,
          recipeStartF NT ws ra cutsAt segs r vb e.2.2 =
            (((segs (ra y.1)).getD y.2 (0, false, false, 0)).2.2.1 != b) ∧
          (Φ (endOrig NT ws ra cutsAt segs X letterCup tabOrig r vb tb (y, b) 0) ≠ .occOut →
            Relation.EqvGen (fun p q => (p, q) ∈ Lk) (.var e.2.2)
              (Φ (endOrig NT ws ra cutsAt segs X letterCup tabOrig r vb tb (y, b) 0)))
  | .coupon l s t, offW, vb, tb, ms, Φ, Lk, hnd, hR, hW, hA, hl, H, hΦ, hLk, c, hc, y, b, hy => by
      simp only [recipeTriples, List.mem_singleton] at hc
      subst hc
      have hst : s ≠ t := by simp [Expr.addresses] at hnd; exact hnd
      have hmS : s ∈ (Expr.coupon l s t).addresses := by simp [Expr.addresses]
      have hmT : t ∈ (Expr.coupon l s t).addresses := by simp [Expr.addresses]
      have hc0 : (l, s, t) ∈ recipeTriples (.coupon l s t) := by simp [recipeTriples]
      obtain ⟨e, he, -, h1, h2⟩ := readerEnd_entry_coupon NT ws ra cutsAt segs cw cv P X letterCup carries tabOrig
        tabSteps free tabV rail TableOK ws0 transportLabel coreOf chartL hws hst hR hW hA
        (by simpa [Expr.segSrc] using hl) (H.one s hmS) (H.one t hmT) (H.len s hmS) (H.len t hmT)
        (H.tl _ hc0) hNT hIn (H.shape _ hc0) (H.dec _ hc0) hΦ hLk hy
      exact ⟨e, he, h1, h2⟩
  | .identity _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, c, hc, _, _, _ => by simp [recipeTriples] at hc
  | .cup _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, c, hc, _, _, _ => by simp [recipeTriples] at hc
  | .cap _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, c, hc, _, _, _ => by simp [recipeTriples] at hc
  | .comp f g, offW, vb, tb, ms, Φ, Lk, hnd, hR, hW, hA, hl, H, hΦ, hLk, c, hc, y, b, hy => by
      have hor := (Bool.or_eq_false_iff.mp (occRead_recipeC NT ws ra cutsAt carries f g)).1
      obtain ⟨Hf, Hg⟩ := readerFacts_comp NT ws ra segs rail ws0 transportLabel coreOf chartL H
      have hlg : (memOut NT ws ra cutsAt segs cw cv f offW vb ms).length = (g.segSrc segs ra).length := by
        rw [length_memOut NT ws ra cutsAt segs cw cv tabV rail P X carries TableOK f offW vb ms hW.1 hA.1 hl,
          length_eq_of_key hW.2.2]
      have hy1 : y.1 = c.2.2 ∨ y.1 = c.2.1 := by
        rcases hy with ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩
        · exact Or.inl h
        · exact Or.inl h
        · exact Or.inr h
      rcases List.mem_append.mp hc with hc | hc
      · obtain ⟨e, he, h1, h2⟩ := readerEnd_entry hNT hIn f offW vb tb ms Φ Lk (List.nodup_append.mp hnd).1
          (occInputsEmpty_comp_left hR) hW.1 hA.1 hl Hf hΦ (hLk.comp_left hor) c hc y b hy
        have hb := passCarried_vars NT ws ra cutsAt segs cw cv tabV rail P X carries TableOK hws f offW vb ms hW.1
          hA.1 hl e (passCarriedR_sub NT ws ra cutsAt segs cw cv P f offW vb ms e he)
        have hyf : y.1 ∈ f.addresses := by
          obtain ⟨h1, h2⟩ := recipeTriples_addresses f c hc
          rcases hy1 with h | h <;> rw [h] <;> assumption
        refine ⟨e, by simp only [passCarriedR, List.mem_append]; exact Or.inl he, ?_, ?_⟩
        · simp only [recipeStartF]
          rw [recipeStartF_left NT ws ra cutsAt segs hb.2]
          exact h1
        · simp only [endOrig, hyf, ↓reduceIte]
          exact h2
      · obtain ⟨e, he, h1, h2⟩ := readerEnd_entry hNT hIn g (offW + wordCount (recipeC NT ws ra cutsAt f))
          (vb + nVars (recipeC NT ws ra cutsAt f)) (tb + nTurns X ws letterCup (recipeC NT ws ra cutsAt f))
          (memOut NT ws ra cutsAt segs cw cv f offW vb ms)
          (Φ ∘ PosSrc.through (outOrigins X ws letterCup tabOrig (recipeC NT ws ra cutsAt f) vb tb)) Lk
          (List.nodup_append.mp hnd).2.1 (occInputsEmpty_comp_right hR) hW.2.1 hA.2 hlg Hg (hΦ.through _)
          (hLk.comp_right hΦ hor) c hc y b hy
        have hb := passCarried_vars NT ws ra cutsAt segs cw cv tabV rail P X carries TableOK hws g _ _ _ hW.2.1 hA.2
          hlg e (passCarriedR_sub NT ws ra cutsAt segs cw cv P g _ _ _ e he)
        have hyg : y.1 ∉ f.addresses := by
          obtain ⟨h1, h2⟩ := recipeTriples_addresses g c hc
          intro hf
          rcases hy1 with h | h
          · exact List.disjoint_of_nodup_append hnd hf (h ▸ h2)
          · exact List.disjoint_of_nodup_append hnd hf (h ▸ h1)
        refine ⟨e, by simp only [passCarriedR, List.mem_append]; exact Or.inr he, ?_, ?_⟩
        · simp only [recipeStartF]
          rw [recipeStartF_right NT ws ra cutsAt segs hb.1]
          exact h1
        · simp only [endOrig, hyg, ↓reduceIte]
          exact h2
  | .tensor f g, offW, vb, tb, ms, Φ, Lk, hnd, hR, hW, hA, hl, H, hΦ, hLk, c, hc, y, b, hy => by
      obtain ⟨Hf, Hg⟩ := readerFacts_tensor NT ws ra segs rail ws0 transportLabel coreOf chartL H
      have hl' : ms.length = (f.segSrc segs ra).length + (g.segSrc segs ra).length := by
        simpa [Expr.segSrc] using hl
      have hlf : (armIn NT ws ra cutsAt segs f g vb ms).length = (f.segSrc segs ra).length := by
        simp [armIn]; omega
      have hlg : (ms.drop (f.segSrc segs ra).length).length = (g.segSrc segs ra).length := by
        simp; omega
      have hy1 : y.1 = c.2.2 ∨ y.1 = c.2.1 := by
        rcases hy with ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩
        · exact Or.inl h
        · exact Or.inl h
        · exact Or.inr h
      rcases List.mem_append.mp hc with hc | hc
      · obtain ⟨e, he, h1, h2⟩ := readerEnd_entry hNT hIn f offW vb tb _ Φ Lk (List.nodup_append.mp hnd).1
          (occInputsEmpty_tensor_left hR) hW.1 hA.1 hlf Hf hΦ hLk.tensor_left c hc y b hy
        have hb := passCarried_vars NT ws ra cutsAt segs cw cv tabV rail P X carries TableOK hws f offW vb _ hW.1
          hA.1 hlf e (passCarriedR_sub NT ws ra cutsAt segs cw cv P f offW vb _ e he)
        have hyf : y.1 ∈ f.addresses := by
          obtain ⟨h1, h2⟩ := recipeTriples_addresses f c hc
          rcases hy1 with h | h <;> rw [h] <;> assumption
        refine ⟨e, by simp only [passCarriedR, List.mem_append]; exact Or.inl he, ?_, ?_⟩
        · simp only [recipeStartF]
          rw [recipeStartF_left NT ws ra cutsAt segs hb.2]
          exact h1
        · simp only [endOrig, hyf, ↓reduceIte]
          exact h2
      · obtain ⟨e, he, h1, h2⟩ := readerEnd_entry hNT hIn g (offW + wordCount (recipeC NT ws ra cutsAt f))
          (vb + nVars (recipeC NT ws ra cutsAt f)) (tb + nTurns X ws letterCup (recipeC NT ws ra cutsAt f))
          (ms.drop (f.segSrc segs ra).length)
          (Φ ∘ PosSrc.shiftInp (inLen ws (recipeC NT ws ra cutsAt f))) Lk
          (List.nodup_append.mp hnd).2.1 (occInputsEmpty_tensor_right hR) hW.2 hA.2 hlg Hg (hΦ.shiftInp _)
          hLk.tensor_right c hc y b hy
        have hb := passCarried_vars NT ws ra cutsAt segs cw cv tabV rail P X carries TableOK hws g _ _ _ hW.2 hA.2
          hlg e (passCarriedR_sub NT ws ra cutsAt segs cw cv P g _ _ _ e he)
        have hyg : y.1 ∉ f.addresses := by
          obtain ⟨h1, h2⟩ := recipeTriples_addresses g c hc
          intro hf
          rcases hy1 with h | h
          · exact List.disjoint_of_nodup_append hnd hf (h ▸ h2)
          · exact List.disjoint_of_nodup_append hnd hf (h ▸ h1)
        refine ⟨e, by simp only [passCarriedR, List.mem_append]; exact Or.inr he, ?_, ?_⟩
        · simp only [recipeStartF]
          rw [recipeStartF_right NT ws ra cutsAt segs hb.1]
          exact h1
        · simp only [endOrig, hyg, ↓reduceIte]
          exact h2

include hws in
/-- **Every carried position of a route recipe but a reader of a cut reads an end of the recipe read by a variable**
(Lemma 14.34), lifted along a context: a start exactly when its segment leaves its coupon, its variable linked
to the origin of the end. The readers of the cuts are start variables. -/
theorem entry_readerEnd (hNT : NT.freshFlags = routeFreshFlags transportLabel coreOf chartL)
    (hIn : NT.inFlags = routeInFlags transportLabel) :
    ∀ (r : Recipe) (offW vb tb : ℕ) (ms : List AccTerm) (Φ : PosSrc → PosSrc) (Lk : List (PosSrc × PosSrc)),
      r.addresses.Nodup → OccInputsEmpty NT ws ra r → WordsOK NT ws ra cutsAt segs P X carries r →
      AtomsOK NT ws ra cutsAt segs cw cv tabV rail TableOK r offW vb ms → ms.length = (r.segSrc segs ra).length →
      ReaderFacts NT ws ra segs rail ws0 transportLabel coreOf chartL r → PosCtx Φ →
      LinksLift X ws letterCup carries tabOrig tabSteps free Φ (recipeC NT ws ra cutsAt r) vb tb Lk →
      ∀ e ∈ passCarriedR NT ws ra cutsAt segs cw cv P r offW vb ms,
        recipeStartF NT ws ra cutsAt segs r vb e.2.2 = true ∨
        ∃ c ∈ recipeTriples r, ∃ y b, ReaderEnd NT rail ws0 transportLabel c y b ∧
          recipeStartF NT ws ra cutsAt segs r vb e.2.2 =
            (((segs (ra y.1)).getD y.2 (0, false, false, 0)).2.2.1 != b) ∧
          (Φ (endOrig NT ws ra cutsAt segs X letterCup tabOrig r vb tb (y, b) 0) ≠ .occOut →
            Relation.EqvGen (fun p q => (p, q) ∈ Lk) (.var e.2.2)
              (Φ (endOrig NT ws ra cutsAt segs X letterCup tabOrig r vb tb (y, b) 0)))
  | .coupon l s t, offW, vb, tb, ms, Φ, Lk, hnd, hR, hW, hA, hl, H, hΦ, hLk, e, he => by
      have hst : s ≠ t := by simp [Expr.addresses] at hnd; exact hnd
      have hmS : s ∈ (Expr.coupon l s t).addresses := by simp [Expr.addresses]
      have hmT : t ∈ (Expr.coupon l s t).addresses := by simp [Expr.addresses]
      have hc0 : (l, s, t) ∈ recipeTriples (.coupon l s t) := by simp [recipeTriples]
      have hl' : ms.length = (segs (ra s)).length := by simpa [Expr.segSrc] using hl
      have he' : e ∈ passCarried NT ws ra cutsAt segs cw cv P (.coupon l s t) offW vb ms := he
      obtain ⟨y, b, hy, hv⟩ := entry_readerEnd_coupon NT ws ra cutsAt segs cw cv P X carries tabV rail TableOK ws0
        transportLabel coreOf chartL hws hR hW hA hl' (H.one t hmT) (H.len s hmS) (H.len t hmT) hNT hIn
        (H.chart _ hc0) (H.offOcc _ hc0) e he'
      obtain ⟨e', -, hv', h1, h2⟩ := readerEnd_entry_coupon NT ws ra cutsAt segs cw cv P X letterCup carries tabOrig
        tabSteps free tabV rail TableOK ws0 transportLabel coreOf chartL hws hst hR hW hA hl' (H.one s hmS)
        (H.one t hmT) (H.len s hmS) (H.len t hmT) (H.tl _ hc0) hNT hIn (H.shape _ hc0) (H.dec _ hc0) hΦ hLk hy
      have hee : e.2.2 = e'.2.2 := hv.trans hv'.symm
      refine Or.inr ⟨(l, s, t), hc0, y, b, hy, ?_, ?_⟩
      · rw [hee]
        exact h1
      · rw [hee]
        exact h2
  | .identity _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, e, he => by simp [passCarriedR] at he
  | .cup _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, e, he => by simp [passCarriedR] at he
  | .cap w, _, vb, _, ms, _, _, _, _, _, _, _, _, _, _, e, he => by
      left
      simp only [passCarriedR, List.mem_map] at he
      obtain ⟨ci, hci, rfl⟩ := he
      have hk : ci.2 < (cutsAt w).length :=
        (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hci)).1
      simp only [recipeStartF, decide_eq_true_eq]
      omega
  | .comp f g, offW, vb, tb, ms, Φ, Lk, hnd, hR, hW, hA, hl, H, hΦ, hLk, e, he => by
      have hor := (Bool.or_eq_false_iff.mp (occRead_recipeC NT ws ra cutsAt carries f g)).1
      obtain ⟨Hf, Hg⟩ := readerFacts_comp NT ws ra segs rail ws0 transportLabel coreOf chartL H
      have hlg : (memOut NT ws ra cutsAt segs cw cv f offW vb ms).length = (g.segSrc segs ra).length := by
        rw [length_memOut NT ws ra cutsAt segs cw cv tabV rail P X carries TableOK f offW vb ms hW.1 hA.1 hl,
          length_eq_of_key hW.2.2]
      simp only [passCarriedR, List.mem_append] at he
      rcases he with he | he
      · have hb := passCarried_vars NT ws ra cutsAt segs cw cv tabV rail P X carries TableOK hws f offW vb ms hW.1
          hA.1 hl e (passCarriedR_sub NT ws ra cutsAt segs cw cv P f offW vb ms e he)
        have hst : recipeStartF NT ws ra cutsAt segs (.comp f g) vb e.2.2 =
            recipeStartF NT ws ra cutsAt segs f vb e.2.2 := by
          simp only [recipeStartF]
          exact recipeStartF_left NT ws ra cutsAt segs hb.2
        rcases entry_readerEnd hNT hIn f offW vb tb ms Φ Lk (List.nodup_append.mp hnd).1 (occInputsEmpty_comp_left hR)
          hW.1 hA.1 hl Hf hΦ (hLk.comp_left hor) e he with h | ⟨c, hc, y, b, hy, h1, h2⟩
        · exact Or.inl (hst.trans h)
        · have hyf : y.1 ∈ f.addresses := by
            obtain ⟨ha1, ha2⟩ := recipeTriples_addresses f c hc
            rcases hy with ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> rw [h] <;> assumption
          refine Or.inr ⟨c, List.mem_append_left _ hc, y, b, hy, hst.trans h1, ?_⟩
          simp only [endOrig, hyf, ↓reduceIte]
          exact h2
      · have hb := passCarried_vars NT ws ra cutsAt segs cw cv tabV rail P X carries TableOK hws g _ _ _ hW.2.1 hA.2
          hlg e (passCarriedR_sub NT ws ra cutsAt segs cw cv P g _ _ _ e he)
        have hst : recipeStartF NT ws ra cutsAt segs (.comp f g) vb e.2.2 =
            recipeStartF NT ws ra cutsAt segs g (vb + nVars (recipeC NT ws ra cutsAt f)) e.2.2 := by
          simp only [recipeStartF]
          exact recipeStartF_right NT ws ra cutsAt segs hb.1
        rcases entry_readerEnd hNT hIn g (offW + wordCount (recipeC NT ws ra cutsAt f))
          (vb + nVars (recipeC NT ws ra cutsAt f)) (tb + nTurns X ws letterCup (recipeC NT ws ra cutsAt f))
          (memOut NT ws ra cutsAt segs cw cv f offW vb ms)
          (Φ ∘ PosSrc.through (outOrigins X ws letterCup tabOrig (recipeC NT ws ra cutsAt f) vb tb)) Lk
          (List.nodup_append.mp hnd).2.1 (occInputsEmpty_comp_right hR) hW.2.1 hA.2 hlg Hg (hΦ.through _)
          (hLk.comp_right hΦ hor) e he with h | ⟨c, hc, y, b, hy, h1, h2⟩
        · exact Or.inl (hst.trans h)
        · have hyg : y.1 ∉ f.addresses := by
            obtain ⟨ha1, ha2⟩ := recipeTriples_addresses g c hc
            intro hf
            rcases hy with ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩
            · exact List.disjoint_of_nodup_append hnd hf (h ▸ ha2)
            · exact List.disjoint_of_nodup_append hnd hf (h ▸ ha2)
            · exact List.disjoint_of_nodup_append hnd hf (h ▸ ha1)
          refine Or.inr ⟨c, List.mem_append_right _ hc, y, b, hy, hst.trans h1, ?_⟩
          simp only [endOrig, hyg, ↓reduceIte]
          exact h2
  | .tensor f g, offW, vb, tb, ms, Φ, Lk, hnd, hR, hW, hA, hl, H, hΦ, hLk, e, he => by
      obtain ⟨Hf, Hg⟩ := readerFacts_tensor NT ws ra segs rail ws0 transportLabel coreOf chartL H
      have hl' : ms.length = (f.segSrc segs ra).length + (g.segSrc segs ra).length := by
        simpa [Expr.segSrc] using hl
      have hlf : (armIn NT ws ra cutsAt segs f g vb ms).length = (f.segSrc segs ra).length := by
        simp [armIn]; omega
      have hlg : (ms.drop (f.segSrc segs ra).length).length = (g.segSrc segs ra).length := by
        simp; omega
      simp only [passCarriedR, List.mem_append] at he
      rcases he with he | he
      · have hb := passCarried_vars NT ws ra cutsAt segs cw cv tabV rail P X carries TableOK hws f offW vb _ hW.1
          hA.1 hlf e (passCarriedR_sub NT ws ra cutsAt segs cw cv P f offW vb _ e he)
        have hst : recipeStartF NT ws ra cutsAt segs (.tensor f g) vb e.2.2 =
            recipeStartF NT ws ra cutsAt segs f vb e.2.2 := by
          simp only [recipeStartF]
          exact recipeStartF_left NT ws ra cutsAt segs hb.2
        rcases entry_readerEnd hNT hIn f offW vb tb _ Φ Lk (List.nodup_append.mp hnd).1
          (occInputsEmpty_tensor_left hR) hW.1 hA.1 hlf Hf hΦ hLk.tensor_left e he with h | ⟨c, hc, y, b, hy, h1, h2⟩
        · exact Or.inl (hst.trans h)
        · have hyf : y.1 ∈ f.addresses := by
            obtain ⟨ha1, ha2⟩ := recipeTriples_addresses f c hc
            rcases hy with ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> rw [h] <;> assumption
          refine Or.inr ⟨c, List.mem_append_left _ hc, y, b, hy, hst.trans h1, ?_⟩
          simp only [endOrig, hyf, ↓reduceIte]
          exact h2
      · have hb := passCarried_vars NT ws ra cutsAt segs cw cv tabV rail P X carries TableOK hws g _ _ _ hW.2 hA.2
          hlg e (passCarriedR_sub NT ws ra cutsAt segs cw cv P g _ _ _ e he)
        have hst : recipeStartF NT ws ra cutsAt segs (.tensor f g) vb e.2.2 =
            recipeStartF NT ws ra cutsAt segs g (vb + nVars (recipeC NT ws ra cutsAt f)) e.2.2 := by
          simp only [recipeStartF]
          exact recipeStartF_right NT ws ra cutsAt segs hb.1
        rcases entry_readerEnd hNT hIn g (offW + wordCount (recipeC NT ws ra cutsAt f))
          (vb + nVars (recipeC NT ws ra cutsAt f)) (tb + nTurns X ws letterCup (recipeC NT ws ra cutsAt f))
          (ms.drop (f.segSrc segs ra).length)
          (Φ ∘ PosSrc.shiftInp (inLen ws (recipeC NT ws ra cutsAt f))) Lk
          (List.nodup_append.mp hnd).2.1 (occInputsEmpty_tensor_right hR) hW.2 hA.2 hlg Hg (hΦ.shiftInp _)
          hLk.tensor_right e he with h | ⟨c, hc, y, b, hy, h1, h2⟩
        · exact Or.inl (hst.trans h)
        · have hyg : y.1 ∉ f.addresses := by
            obtain ⟨ha1, ha2⟩ := recipeTriples_addresses g c hc
            intro hf
            rcases hy with ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩
            · exact List.disjoint_of_nodup_append hnd hf (h ▸ ha2)
            · exact List.disjoint_of_nodup_append hnd hf (h ▸ ha2)
            · exact List.disjoint_of_nodup_append hnd hf (h ▸ ha1)
          refine Or.inr ⟨c, List.mem_append_right _ hc, y, b, hy, hst.trans h1, ?_⟩
          simp only [endOrig, hyg, ↓reduceIte]
          exact h2

end Readers

end SymPlGH.Record.Direct
