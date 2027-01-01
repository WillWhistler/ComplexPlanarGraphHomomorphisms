module

public import SymPlGH.Even.Direct.Elim.ElimOwnerInnerOcc

/-!
# The inner starts of an owner are typed

Lemma 14.34 (every strand has a chosen start, at an end or at a cut of a circle, with a variable x_tau; a transport
`β_(X,M) : XM → NX` has a
separate position at each of `M, N`. The two strands end there), Lemmas 14.36 and 14.37, at the
typed datum (Lemma 14.37: the start reader of a label reads its start letter at its lift).

At a transport of an owner of the route the reader of its new current reads the first letter of its output at the lift
of its place (`readerLift_trOut`), and the reader of its current argument the last letter of its input
(`readerLift_trArg`). The first end of the cut letter of a cap is typed by the unit (`endTyped_cutFirst`). So every
inner start of an owner of the route, an end at which a strand off the rails starts its letter inside an occurrence or
a transport, or the first end of a cut of a circle, is typed by the unit (`endTyped_inner`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

/-- The two words of a coupon of a recipe reading each address once are distinct. -/
alias recipeTriples_src_ne_tgt := SymPlGH.Record.Direct.ne_of_mem_recipeTriples

/-- A table of list `1` reading its inputs reads them at the tensor product of the readers of its read pieces. -/
theorem inReadOf_eq_tensorList {n : ℕ} {S : CouponSignature n} {NT : NodeTables S} {ws : WordProgram} {l s t : ℕ}
    {ri : CExpr S} (h : inReadOf NT ws l s t = some ri) :
    inReadOf NT ws l s t =
      tensorList (List.zipWith (freshPiece NT.readLetter ws) (pieceInFlags NT ws l s t) (spinePieces ws s)) := by
  unfold inReadOf at h ⊢
  cases hf : freshReadOf NT ws l s t with
  | none => simp [hf] at h
  | some f =>
      simp only [hf] at h ⊢
      by_cases hany : (pieceInFlags NT ws l s t).any id = true
      · simp only [hany, ↓reduceIte]
      · simp [hany] at h

section Ends

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {NT : NodeTables R₀.signature} {ra : ℕ → ℕ} {cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ)}
  {st : ℕ × ℕ → H × Fin R₀.letters} {tw : ℕ → H} {P : DecoProgram} {segs : ℕ → List (ℕ × Bool × Bool × ℕ)}
  {cw cv : ℕ → List AccTerm}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {carries : Fin R₀.signature.coupons → Bool} {tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc}
  {tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc)}
  {tabV : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R₀ AccTerm)} {rail : Letter → Bool}
  {TableOK : ℕ → ℕ → ℕ → List AccTerm → List AccTerm → Option (DecoSel R₀ AccTerm) → Prop}
  {ws0 : WordProgram} {listOne : ℕ → Bool} {transportLabel : ℕ} {coreOf : ℕ → Option CoreKind}
  {chartL : ℕ → Bool} {lab : ℕ → List LabelSeg}

/-- **The new current of a transport of an owner of the route is read at its place** (Lemma 14.34): the
first variable after the readers of the read inputs reads the first letter of the output at the lift of its place. -/
theorem readerLift_trOut (hrl : ∀ a, NT.readLetter a = X.letterOf a) {r : Recipe}
    (F : OwnerStartFacts NT ws ra cutsAt segs cw cv P X letterCup carries tabOrig tabSteps tabV rail TableOK ws0
      listOne transportLabel coreOf chartL lab r)
    {c : ℕ × ℕ × ℕ} (hc : c ∈ recipeTriples r) (htl : c.1 = transportLabel) (ρ : H) :
    (varLifts T X ws (couponExpr NT ws c.1 (ra c.2.1) (ra c.2.2)) ρ)[readerVar NT ws ra c 0 (c.2.2, 0) false]? =
      some (some (X.letterOf ((ws.word (ra c.2.2)).getD 0 (0, false))),
        endLift T X ws NT ra cutsAt (.coupon c.1 c.2.1 c.2.2) ρ ((c.2.2, 0), false)) := by
  have hL : NT.listOne c.1 = true := F.readers.tl c hc htl
  have hhf : headFresh transportLabel coreOf chartL c.1 = true := by
    rw [htl]
    simp [headFresh, tableSrcAt, lineOut]
  obtain ⟨d, ds, hsp, hd1⟩ := (F.readers.shape c hc hL).head hhf
  have hflags : pieceFlags NT ws c.1 (ra c.2.1) (ra c.2.2) = true :: List.replicate ds.length false := by
    unfold pieceFlags
    rw [F.fresh, routeFreshFlags_eq, hsp]
    simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, hhf]
    simp [Function.comp_def, List.map_const']
  have hrv : readerVar NT ws ra c 0 (c.2.2, 0) false = inVars NT ws c.1 (ra c.2.1) (ra c.2.2) := by
    simp [readerVar, hL]
  rw [hrv]
  refine readerLift_freshHead hL hrl (by rw [hsp]; simp) (by rw [hflags, hsp]; simp) (by rw [hflags]; rfl) ?_ ρ
  intro q hq hq1
  rw [hflags, hsp, List.zip_cons_cons] at hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact hd1
  · have h := (List.of_mem_zip hq).1
    rw [List.mem_replicate] at h
    rw [h.2] at hq1
    exact absurd hq1 (by decide)

/-- **The current argument of a transport of an owner of the route is read at its place** (Lemma 14.34): the first
variable reads the last letter of the input at the lift of its place. -/
theorem readerLift_trArg (hws : ∀ a, (P.word a).map Prod.fst = ws.word a) (hrl : ∀ a, NT.readLetter a = X.letterOf a)
    {r : Recipe}
    (F : OwnerStartFacts NT ws ra cutsAt segs cw cv P X letterCup carries tabOrig tabSteps tabV rail TableOK ws0
      listOne transportLabel coreOf chartL lab r)
    {c : ℕ × ℕ × ℕ} (hc : c ∈ recipeTriples r) (htl : c.1 = transportLabel) {i : ℕ}
    (hi : i + 1 = (ws0.word c.2.1).length) (ρ : H) :
    (varLifts T X ws (couponExpr NT ws c.1 (ra c.2.1) (ra c.2.2)) ρ)[readerVar NT ws ra c 0 (c.2.1, i) true]? =
      some (some (X.letterOf ((ws.word (ra c.2.1)).getD i (0, false))),
        endLift T X ws NT ra cutsAt (.coupon c.1 c.2.1 c.2.2) ρ ((c.2.1, i), true)) := by
  have hL : NT.listOne c.1 = true := F.readers.tl c hc htl
  have H := F.readers.shape c hc hL
  have hhf : headFresh transportLabel coreOf chartL c.1 = true := by
    rw [htl]
    simp [headFresh, tableSrcAt, lineOut]
  obtain ⟨d', ds', hspT, -⟩ := H.head hhf
  obtain ⟨init, d, hsp, hd1⟩ := H.last htl
  have hcs := recipeTriples_addresses r c hc
  have hst : c.2.1 ≠ c.2.2 := recipeTriples_src_ne_tgt r F.nodup c hc
  obtain ⟨ri, hri⟩ := inReadOf_transport ws X letterCup tabOrig F.fresh F.inFlags ⟨d', ds', hspT⟩ ⟨init, d, hsp⟩
  rw [← htl] at hri
  have hns : (spinePieces ws (ra c.2.1)).length = init.length + 1 := by
    rw [hsp]
    simp
  -- the route reads the last input piece only
  have hfl : pieceInFlags NT ws c.1 (ra c.2.1) (ra c.2.2) = List.replicate init.length false ++ [true] := by
    apply List.ext_getElem
    · simp [pieceInFlags, hns]
    · intro j h1 h2
      have hj : j < init.length + 1 := by simpa [pieceInFlags, hns] using h1
      have e1 : (pieceInFlags NT ws c.1 (ra c.2.1) (ra c.2.2))[j] = decide (j + 1 = init.length + 1) := by
        simp only [pieceInFlags, List.getElem_map, List.getElem_range]
        rw [F.inFlags, getD_routeInFlags _ _ _ _ _ htl (by omega), hns]
      rw [e1]
      by_cases hjl : j < init.length
      · rw [List.getElem_append_left (by simpa using hjl)]
        simp only [List.getElem_replicate, decide_eq_false_iff_not]
        omega
      · have hj' : j = init.length := by omega
        subst hj'
        simp
  have hkf : (pieceInFlags NT ws c.1 (ra c.2.1) (ra c.2.2)).getD init.length false = true := by
    rw [hfl, List.getD_eq_getElem _ _ (by simp)]
    simp
  have hbefore : ((pieceInFlags NT ws c.1 (ra c.2.1) (ra c.2.2)).take init.length).count true = 0 := by
    rw [hfl]
    simp [List.count_replicate]
  have hone : ∀ q ∈ (pieceInFlags NT ws c.1 (ra c.2.1) (ra c.2.2)).zip (spinePieces ws (ra c.2.1)), q.1 = true →
      (ws.word q.2).length = 1 := by
    intro q hq hq1
    rw [hfl, hsp, List.zip_append (by simp)] at hq
    rcases List.mem_append.mp hq with hq | hq
    · have h := (List.of_mem_zip hq).1
      rw [List.mem_replicate] at h
      rw [h.2] at hq1
      exact absurd hq1 (by decide)
    · simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_singleton] at hq
      subst hq
      exact hd1
  have hW := wordsOK_of_mem_triples r F.words c hc
  have hlenW : (ws.word (ra c.2.1)).length = (ws0.word c.2.1).length := by
    rw [length_word_of_segs hws (F.readers.one c.2.1 hcs.1) hW.1, F.readers.len c.2.1 hcs.1]
  have hiE : i = (ws.word (ra c.2.1)).length - 1 := by omega
  have hrv : readerVar NT ws ra c 0 (c.2.1, i) true = 0 := by simp [readerVar, hL]
  rw [hrv, hiE]
  exact readerLift_readLast hL hst hrl (inReadOf_eq_tensorList hri) hri hns.symm hkf hbefore (by simp [hsp, hd1]) hone
    ρ

/-- **The first end of the cut letter of a cap of an owner of the route is typed by the unit**
Lemmas 14.34, 14.36 and 14.37: the read layer of the cut reads the cut letter at the lift of its
first end, its carried position is a start of
the owner, a mark of the node, and the segment of the cut is a letter node. -/
theorem endTyped_cutFirst
    (hdual : ∀ x : Letter,
      RT.letterSort (T.lo (T.σ (X.letterOf x)) (X.letterOf (dualLetter x))) = RT.letterSort (T.lo 1 (X.letterOf x)))
    (hws : ∀ a, (P.word a).map Prod.fst = ws.word a) (hrl : ∀ a, NT.readLetter a = X.letterOf a) {r : Recipe}
    (F : OwnerStartFacts NT ws ra cutsAt segs cw cv P X letterCup carries tabOrig tabSteps tabV rail TableOK ws0
      listOne transportLabel coreOf chartL lab r)
    (hnode : ∀ a ∈ r.addresses, ∀ σ ∈ segs (ra a), ∃ p, P.node σ.1 = .letter p) (ρ : H) {mk : StartMarks}
    {cn : CExpr R₀.signature}
    (hcn : ∀ j < (varLifts T X ws (recipeC NT ws ra cutsAt r) ρ).length,
      (varLifts T X ws cn ρ)[j]? = (varLifts T X ws (recipeC NT ws ra cutsAt r) ρ)[j]?)
    (hreads : ReadsAt T X ws st mk cn ρ)
    (hmk : ∀ e ∈ passCarriedR NT ws ra cutsAt segs cw cv P r 0 0 [],
      recipeStartF NT ws ra cutsAt segs r 0 e.2.2 = true → (carriedLabel P e, e.2.2) ∈ mk.1)
    {w i : ℕ} (hw : w ∈ Expr.capAddrs r) (hi : i < (cutsAt w).length) :
    EndTyped T X ws NT ra cutsAt st tw P segs r ρ 1 ((w, ((cutsAt w)[i]).1), false) := by
  obtain ⟨e, he, hv, h1, h2⟩ := cutEntry_atomVar NT ws ra cutsAt segs cw cv P X carries tabV rail TableOK hws r 0 0 []
    F.nodup F.words F.atoms (by simp [F.src]) w hw i hi
  have hwa : w ∈ r.addresses := Expr.capAddrs_sub r w hw
  have hW := wordsOK_cap NT ws ra cutsAt segs X carries P r F.words w hw
  obtain ⟨hj, -, hlet1, hdrop1, hlen1⟩ := hW.2 _ (List.getElem_mem hi)
  have hone : ∀ σ ∈ segs (ra w), P.len σ.1 = 1 := fun σ h => len_of_segWidth ws P hws (F.readers.one w hwa σ h)
  have hone' : ∀ s ∈ segs (ra w), (decoWordAt P s.1 s.2.1).length = 1 := fun s hs =>
    (length_decoWordAt P s.1 s.2.1).trans (hone s hs)
  have hdeco := decoWordAt_seg_one P (segs (ra w)) hone _ hj
  rw [hW.1] at hdeco
  have hseg : (segs (ra w)).getD ((cutsAt w)[i]).1 (0, false, false, 0) ∈ segs (ra w) := by
    rw [List.getD_eq_getElem _ _ hj]
    exact List.getElem_mem hj
  obtain ⟨p, hp⟩ := hnode w hwa _ hseg
  -- the cap word from its cut on: the cut letter, then the suffix
  rw [List.getD_eq_getElem _ _ hj] at hlet1
  have hdropP : (P.word (ra w)).drop ((cutsAt w)[i]).1 =
      P.word ((cutsAt w)[i]).2.2.1 ++ P.word ((cutsAt w)[i]).2.2.2 := by
    rw [← hW.1, ← (segDecoWord_take_drop hone' _).2, List.drop_eq_getElem_cons hj, ← List.singleton_append,
      segDecoWord_append, hlet1, hdrop1]
  have hdrop : (ws.word (ra w)).drop ((cutsAt w)[i]).1 =
      ws.word ((cutsAt w)[i]).2.2.1 ++ ws.word ((cutsAt w)[i]).2.2.2 := by
    rw [← hws (ra w), ← hws ((cutsAt w)[i]).2.2.1, ← hws ((cutsAt w)[i]).2.2.2, ← List.map_drop, hdropP,
      List.map_append]
  have hlet : (ws.word ((cutsAt w)[i]).2.2.1).length = 1 := by
    rw [← hws, List.length_map]
    exact hlen1
  have hlift := readerLift_cut (T := T) hrl hi hlet hdrop (atomLift T X ws NT ra cutsAt r ρ w)
  have hd1 : ((P.word (ra w)).getD ((cutsAt w)[i]).1 ((0, false), (0, 0), [])).1 =
      (ws.word (ra w)).getD ((cutsAt w)[i]).1 (0, false) := by
    rw [getD_decoLetter_fst, hws]
  have hlt : i < nVars (recipeC NT ws ra cutsAt (.cap w)) := by
    have h := (List.getElem?_eq_some_iff.mp hlift).1
    rwa [length_varLifts_eq_nVars] at h
  refine endTyped_cutReader hdual F.nodup hw ρ hcn hreads (hmk e he h1) h2 (by rw [hv, Nat.zero_add]) hlt hp hdeco ?_
  rw [hd1]
  exact hlift

/-- **Every inner start of an owner of the route is typed by the unit** (Lemmas 14.34, 14.36 and 14.37): an end
off the rails at which a strand starts its letter, inside an occurrence of an output letter or at a current end of a
transport, and the first end of a cut of a circle, every circle cut a cut of its cap. -/
theorem endTyped_inner
    (hdual : ∀ x : Letter,
      RT.letterSort (T.lo (T.σ (X.letterOf x)) (X.letterOf (dualLetter x))) = RT.letterSort (T.lo 1 (X.letterOf x)))
    (hws : ∀ a, (P.word a).map Prod.fst = ws.word a) (hrl : ∀ a, NT.readLetter a = X.letterOf a) {r : Recipe}
    (F : OwnerStartFacts NT ws ra cutsAt segs cw cv P X letterCup carries tabOrig tabSteps tabV rail TableOK ws0
      listOne transportLabel coreOf chartL lab r)
    (hnode : ∀ a ∈ r.addresses, ∀ σ ∈ segs (ra a), ∃ p, P.node σ.1 = .letter p)
    (hcutC : ∀ x ∈ Expr.circleCutsOf ws0 listOne (letterSrcAt transportLabel coreOf) rail r,
      x.2 ∈ (cutsAt x.1).map Prod.fst)
    (ρ : H) {mk : StartMarks} {cn : CExpr R₀.signature}
    (hcn : ∀ j < (varLifts T X ws (recipeC NT ws ra cutsAt r) ρ).length,
      (varLifts T X ws cn ρ)[j]? = (varLifts T X ws (recipeC NT ws ra cutsAt r) ρ)[j]?)
    (hreads : ReadsAt T X ws st mk cn ρ)
    (hmk : ∀ e ∈ passCarriedR NT ws ra cutsAt segs cw cv P r 0 0 [],
      recipeStartF NT ws ra cutsAt segs r 0 e.2.2 = true → (carriedLabel P e, e.2.2) ∈ mk.1)
    {a : (ℕ × ℕ) × Bool}
    (ha : (Expr.AnchorEnd ws0 listOne transportLabel r a ∧ Expr.endOut lab a = false ∧
        rail (Expr.letterOf ws0 a.1) = false) ∨
      ∃ x ∈ Expr.circleCutsOf ws0 listOne (letterSrcAt transportLabel coreOf) rail r, a = (x, false)) :
    EndTyped T X ws NT ra cutsAt st tw P segs r ρ 1 a := by
  rcases ha with ⟨hA, hout, hoff⟩ | ⟨⟨x1, x2⟩, hx, rfl⟩
  · obtain ⟨⟨a1, a2⟩, b⟩ := a
    unfold Expr.AnchorEnd Expr.TransportEnd Expr.OccOut Expr.TransportOut Expr.TransportArg at hA
    rcases hA with ⟨c, hc, hL, h1, h2, hb⟩ | ⟨c, hc, htl, h1, h2, h3, hb⟩ | ⟨c, hc, htl, h1, h2, hb⟩
    · -- an output letter of an occurrence
      simp only at h1 h2 hb hoff
      subst h1 hb
      have hL' : NT.listOne c.1 = false := (F.listOneEq c hc).symm.trans hL
      exact endTyped_readerStart hdual hws F hnode ρ hcn hreads hmk hc (Or.inl ⟨hL', rfl, h2, rfl, hoff⟩) hout
        (readerLift_occOut hws F hc hL' h2 hoff _)
    · -- the new current of a transport
      simp only at h1 h2 hb
      subst h1 h2 hb
      exact endTyped_readerStart hdual hws F hnode ρ hcn hreads hmk hc (Or.inr (Or.inl ⟨htl, rfl, rfl, h3, rfl⟩))
        hout (readerLift_trOut hrl F hc htl _)
    · -- the current argument of a transport
      simp only at h1 h2 hb
      subst h1 hb
      refine endTyped_readerStart hdual hws F hnode ρ hcn hreads hmk hc (Or.inr (Or.inr ⟨htl, rfl, h2, rfl⟩)) hout
        ?_
      dsimp only
      rw [atomLift_src_eq r F.nodup c hc ρ]
      exact readerLift_trArg hws hrl F hc htl h2 _
  · -- the first end of a cut of a circle
    obtain ⟨hcap, -, -⟩ := (Expr.mem_circleCutsOf _ _ _ _).mp hx
    obtain ⟨hw, -, -⟩ := (Expr.mem_capLetters _ _).mp hcap
    obtain ⟨cu, hcu, hcu1⟩ := List.mem_map.mp (hcutC _ hx)
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hcu
    have hi' : i < (cutsAt x1).length := hi
    have hcu1' : ((cutsAt x1)[i]'hi').1 = x2 := hcu1
    subst hcu1'
    exact endTyped_cutFirst hdual hws hrl F hnode ρ hcn hreads hmk hw hi'

end Ends

end SymPlGH.Record.Direct
