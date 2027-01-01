module

public import SymPlGH.Even.Direct.Lifted.LiftedLiveInv
public import SymPlGH.Even.Direct.OwnerLive
public import SymPlGH.Evaluation.Odd.Record.LiftedStrandLinks
public import SymPlGH.Even.Direct.Lifted.LiftedStrandAgreeCuts

/-!
# The live nodes at the lifts

Lemma 14.34, read in the labelled frame. The decorated word of a row read at a right lift reads every letter of the row
at a lift that does not depend on the members (`rowDenL_eq_lifts`): letter by letter, the reading of the member of its
run at a fixed lift. So moving the frame of an entering run by a label moves its letter, and an entering letter linked
to a leaving one has smaller rank, or one slot (`rank_lt_of_linkL`).

At a node, a compatible reading at a right lift reading its starts is compared with an oracle reading of the same
occurrence values (its carried variables set so that its carried positions hold): both agree along the strands of the
node (`LiftedLetters.agree_flowL`), so the leaving letters reached from anchors carry the positions of their runs
(`agreeOn_leave_of_anchoredL`), and when every entering letter does, so does every carried variable linked to an
output letter or a start (`agree_var_of_connL`). A node whose strands connect its leaving letters and its carried
variables in this way is live at the lifts (`liveOK_of_connL`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation}

/-! ## The lifts of the letters of a row -/

section RowLifts

variable {R₀ RT : RecordDatum L} {H : Type} [Group H] (mr : MemberReading R₀ RT) (P : DecoProgram)
  (outP : CExpr R₀.signature → H) (addr : ℕ → ℕ) (pl : H → ℕ × Bool → mr.Lift) (segs : ℕ → List (ℕ × Bool))

/-- **The running lifts of a word of decorated letters read from a lift.** -/
def runLiftsL : mr.Lift → List DecoLetter → List mr.Lift
  | _, [] => []
  | l, t :: w => l :: runLiftsL (mr.step l (mr.lo t.1)) w

/-- There is one running lift per letter. -/
theorem length_runLiftsL : ∀ (l : mr.Lift) (w : List DecoLetter), (runLiftsL mr l w).length = w.length
  | _, [] => rfl
  | l, _ :: w => by simp [runLiftsL, length_runLiftsL _ w]

/-- A word of decorated letters with members read from a lift reads every letter at its running lift. -/
theorem readTagged_eq_lifts : ∀ (l : mr.Lift) (w : List (DecoLetter × mr.M)),
    mr.readTagged l w = List.zipWith (fun l' a => mr.sel l' a.2 a.1) (runLiftsL mr l (w.map Prod.fst)) w
  | _, [] => rfl
  | l, a :: w => by
      simp only [MemberReading.readTagged, List.map_cons, runLiftsL, List.zipWith_cons_cons,
        readTagged_eq_lifts _ w]

/-- The decorated letters of a list of segments with the members of their runs are the letters of the runs. -/
theorem segTags_eq_runLetters {G : Type} (ev : AccTerm → G) : ∀ (i0 : ℕ) (S : List (ℕ × Bool)) (ms : List AccTerm),
    ms.length = S.length → segTags P S (ms.map ev) = (runLetters P i0 S ms).map fun x => (x.2.2, ev x.2.1)
  | _, [], [], _ => rfl
  | i0, s :: S, m :: ms, h => by
      have ih := segTags_eq_runLetters ev (i0 + 1) S ms (by simpa using h)
      simp only [segTags] at ih
      simp only [segTags, List.map_cons, List.zipWith_cons_cons, List.flatten_cons, runLetters, List.map_append,
        List.map_map, ih]
      rfl
  | _, [], _ :: _, h => absurd h (by simp)
  | _, _ :: _, [], h => absurd h (by simp)

/-- **The lifts of the letters of a row read at a right lift**: the running lifts of every port from the left lift of
the port. -/
def rowLiftsL (ρ : H) : List (ℕ × Bool) → List (List AccTerm) → List mr.Lift
  | q :: row, ms :: mss =>
      runLiftsL mr (pl (permLift (rowPermL outP addr row) ρ) q)
          ((runLetters P 0 (portSegsW segs q) ms).map fun x => x.2.2) ++ rowLiftsL ρ row mss
  | _, _ => []

/-- There is one row lift per row letter. -/
theorem length_rowLiftsL (ρ : H) (kp : ℕ) : ∀ (row : List (ℕ × Bool)) (mss : List (List AccTerm)),
    (rowLiftsL mr P outP addr pl segs ρ row mss).length = (rowLetters P segs kp row mss).length
  | [], _ => rfl
  | _ :: _, [] => rfl
  | q :: row, ms :: mss => by
      simp only [rowLiftsL, rowLetters, List.length_append, length_runLiftsL, List.length_map,
        length_rowLiftsL ρ (kp + 1) row mss]

/-- **The decorated word of a row read at a right lift reads every letter at a lift free of the members** (Lemma 14.34):
letter by letter, the member of its run read at its lift. -/
theorem rowDenL_eq_lifts (ρ : H) (ev : AccTerm → mr.M) (kp : ℕ) :
    ∀ (row : List (ℕ × Bool)) (mss : List (List AccTerm)),
      List.Forall₂ (fun q ms => ms.length = (segs q.1).length) row mss →
      rowDenL mr P outP addr pl segs ρ row mss ev =
        List.zipWith (fun l x => mr.sel l (ev x.2.1) x.2.2) (rowLiftsL mr P outP addr pl segs ρ row mss)
          (rowLetters P segs kp row mss)
  | [], [], .nil => rfl
  | q :: row, ms :: mss, .cons h t => by
      have hS : ms.length = (portSegsW segs q).length := by rw [h, length_portSegsW]
      have hden : mr.den P (pl (permLift (rowPermL outP addr row) ρ) q) ((runSel segs q ms).map ev) =
          mr.readTagged (pl (permLift (rowPermL outP addr row) ρ) q)
            ((runLetters P 0 (portSegsW segs q) ms).map fun x => (x.2.2, ev x.2.1)) := by
        rw [runSel_map_any, MemberReading.den_runSel_reading, runTags, segTags_eq_runLetters P ev 0 _ ms hS]
      simp only [rowDenL, rowLiftsL, rowLetters]
      rw [hden, rowDenL_eq_lifts ρ ev (kp + 1) row mss t, readTagged_eq_lifts, List.map_map]
      rw [List.zipWith_append (by simp [length_runLiftsL])]
      congr 1
      rw [List.zipWith_map_right, List.zipWith_map_right]
      rfl

end RowLifts

/-! ## The frames of a leaving run at the lifts -/

section FramesL

variable {R₀ RT : RecordDatum L} {H : Type} [Group H] (outP : CExpr R₀.signature → H)
  (P : DecoProgram) (mr : MemberReading R₀ RT) (addr : ℕ → ℕ) (pl : H → ℕ × Bool → mr.Lift)
  (segs : ℕ → List (ℕ × Bool)) (ent rd : ℕ × Bool → List Bool) (rr : ℕ × Bool → ℕ → ℕ)

/-- **An entering letter off the read runs linked to a leaving letter has smaller rank at the lifts** (as
`rank_lt_of_link`; Lemma 14.34), or its letter has one slot: when, between the frame values `fr` and every
value obtained by moving one frame by a label, the decorated words of the row read at the lift change at the leaving
letter exactly when they change at the entering one (the two letters being linked along the strands). Moving the
frame of the entering run by a label moves the entering letter, hence the leaving one, so that frame occurs in the
member of the leaving run, whose frames are entering runs of smaller rank. -/
theorem rank_lt_of_linkL (ρ : H) (row : List (ℕ × Bool)) (mss : List (List AccTerm))
    (hlen : List.Forall₂ (fun q ms => ms.length = (segs q.1).length) row mss)
    (hrank : NodeRankAbsR ent rr segs rd row mss) (leaf fr : ℕ → mr.M)
    {k m : ℕ} (hk : k < (rowTags P segs ent rr row).length) (hm : m < (rowTags P segs ent rr row).length)
    (hkl : ((rowTags P segs ent rr row)[k]'hk).1 = false) (hme : ((rowTags P segs ent rr row)[m]'hm).1 = true)
    (hmr : ¬ ((rowTags P segs (entRd ent rd) (fun _ _ => 0) row)[m]?).map Prod.fst = some true)
    (hpair : ∀ (J : ℕ) (g : RT.Perms),
      RT.posOf (rowDenL mr P outP addr pl segs ρ row mss (AccTerm.eval leaf fr)) k =
          RT.posOf (rowDenL mr P outP addr pl segs ρ row mss
            (AccTerm.eval leaf (Function.update fr J (mr.ι g * fr J)))) k ↔
        RT.posOf (rowDenL mr P outP addr pl segs ρ row mss (AccTerm.eval leaf fr)) m =
          RT.posOf (rowDenL mr P outP addr pl segs ρ row mss
            (AccTerm.eval leaf (Function.update fr J (mr.ι g * fr J)))) m) :
    ((rowTags P segs ent rr row)[m]'hm).2 < ((rowTags P segs ent rr row)[k]'hk).2 ∨
      ∀ a, (SelWord.letters (rowDenL mr P outP addr pl segs ρ row mss (AccTerm.eval leaf fr)))[m]? = some a →
        RT.readerCount a ≤ 1 := by
  classical
  have hT := rowTags_eq_letters P segs ent rr 0 row mss hlen
  have hTr := rowTags_eq_letters P segs (entRd ent rd) (fun _ _ => 0) 0 row mss hlen
  set Ls := rowLetters P segs 0 row mss with hLs
  set Λs := rowLiftsL mr P outP addr pl segs ρ row mss with hΛs
  have hΛl : Λs.length = Ls.length := length_rowLiftsL mr P outP addr pl segs ρ 0 row mss
  have hLk : k < Ls.length := by have := hk; rw [hT] at this; simpa using this
  have hLm : m < Ls.length := by have := hm; rw [hT] at this; simpa using this
  have hG : ∀ ev : AccTerm → mr.M, rowDenL mr P outP addr pl segs ρ row mss ev =
      List.zipWith (fun l x => mr.sel l (ev x.2.1) x.2.2) Λs Ls := fun ev =>
    rowDenL_eq_lifts mr P outP addr pl segs ρ ev 0 row mss hlen
  have pos : ∀ (ev : AccTerm → mr.M) (j : ℕ) (hj : j < Ls.length),
      RT.posOf (List.zipWith (fun l x => mr.sel l (ev x.2.1) x.2.2) Λs Ls) j =
        ((mr.sel (Λs[j]'(by omega)) (ev Ls[j].2.1) Ls[j].2.2).2 : ℕ) := by
    intro ev j hj
    simp [RecordDatum.posOf, List.getElem?_zipWith, List.getElem?_eq_getElem hj,
      List.getElem?_eq_getElem (show j < Λs.length by omega)]
  have htk : (rowTags P segs ent rr row)[k]'hk =
      ((ent Ls[k].1.2.1).getD Ls[k].1.2.2 false, rr Ls[k].1.2.1 Ls[k].1.2.2) := by
    simp only [hT, List.getElem_map]
  have htm : (rowTags P segs ent rr row)[m]'hm =
      ((ent Ls[m].1.2.1).getD Ls[m].1.2.2 false, rr Ls[m].1.2.1 Ls[m].1.2.2) := by
    simp only [hT, List.getElem_map]
  obtain ⟨-, hqk, hik, hmk⟩ := mem_rowLetters P segs 0 row mss hlen _ (List.getElem_mem hLk)
  obtain ⟨-, hqm, him, hmm⟩ := mem_rowLetters P segs 0 row mss hlen _ (List.getElem_mem hLm)
  simp only [Nat.sub_zero] at hqk hqm hmk hmm
  rw [htk] at hkl
  rw [htm] at hme
  have hrd0 : (rd Ls[m].1.2.1).getD Ls[m].1.2.2 false = false := by
    have hme' : (ent Ls[m].1.2.1).getD Ls[m].1.2.2 false = true := hme
    rw [hTr, List.getElem?_map, List.getElem?_eq_getElem hLm] at hmr
    simp only [Option.map_some, Option.some.injEq, entRd_getD, hme', Bool.true_and] at hmr
    simpa using hmr
  have hJ := (hrank Ls[m].1.1 Ls[m].1.2.1 hqm Ls[m].1.2.2 him).1 hme hrd0
  rw [← hmm] at hJ
  set J := runIndex segs row Ls[m].1.1 Ls[m].1.2.2 with hJdef
  set lm := Λs[m]'(by omega) with hlm
  set sm := mr.sel lm (fr J) Ls[m].2.2 with hsm
  by_cases hrc : RT.readerCount sm.1 ≤ 1
  · right
    intro a ha
    rw [hG] at ha
    simp only [SelWord.letters, List.getElem?_map, List.getElem?_zipWith,
      List.getElem?_eq_getElem hLm, List.getElem?_eq_getElem (show m < Λs.length by omega), Option.map_some,
      Option.some.injEq] at ha
    rw [← ha]
    have e : AccTerm.eval leaf fr Ls[m].2.1 = fr J := by rw [hJ]; rfl
    simp only [e]
    exact hrc
  · left
    rw [htm, htk]
    have hn : 2 ≤ RT.readerCount sm.1 := by
      have e : RT.readerCount sm.1 = RT.readerCount sm.1 := rfl
      omega
    obtain ⟨g', hg'⟩ := exists_readerAct_ne (1 : RT.Perms) 1 sm.1 sm.2 hn
    have e := hpair J g'
    rw [hG, hG, pos _ m hLm, pos _ m hLm, pos _ k hLk, pos _ k hLk, hJ] at e
    have hJJ : AccTerm.eval leaf (Function.update fr J (mr.ι g' * fr J)) (.frame J) = mr.ι g' * fr J := by
      simp [AccTerm.eval]
    have hne : ((mr.sel lm (AccTerm.eval leaf fr (.frame J)) Ls[m].2.2).2 : ℕ) ≠
        ((mr.sel lm (AccTerm.eval leaf (Function.update fr J (mr.ι g' * fr J)) (.frame J)) Ls[m].2.2).2 : ℕ) := by
      intro h'
      apply hg'
      rw [hJJ, mr.sel_ι_mul] at h'
      apply Fin.ext
      simpa [AccTerm.eval, ← hsm] using h'.symm
    have hkne : ((mr.sel (Λs[k]'(by omega)) (AccTerm.eval leaf fr Ls[k].2.1) Ls[k].2.2).2 : ℕ) ≠
        ((mr.sel (Λs[k]'(by omega)) (AccTerm.eval leaf (Function.update fr J (mr.ι g' * fr J)) Ls[k].2.1)
          Ls[k].2.2).2 : ℕ) := fun h' => hne (e.mp h')
    have hJmem : J ∈ AccTerm.frames Ls[k].2.1 := by
      by_contra hJn
      apply hkne
      rw [AccTerm.eval_congr_frames leaf (fr := fr) (fr' := Function.update fr J (mr.ι g' * fr J)) Ls[k].2.1
        fun j hj => by
          have hjJ : j ≠ J := fun ej => hJn (ej ▸ hj)
          simp [Function.update_of_ne hjJ]]
    rw [hmk] at hJmem
    obtain ⟨k'', q'', i'', hq'', hi'', hJe, -, hlt⟩ :=
      (hrank Ls[k].1.1 Ls[k].1.2.1 hqk Ls[k].1.2.2 hik).2.2 hkl J hJmem
    obtain ⟨e1, e2⟩ := runIndex_injective segs row hq'' hi'' hqm him hJe.symm
    subst e1 e2
    rw [hqm] at hq''
    cases hq''
    exact hlt

end FramesL

/-! ## Agreement from anchors at the lifts -/

section AnchorsL

variable {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms) (inProgram outP : CExpr R₀.signature → H)
  (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (carries : Fin R₀.signature.coupons → Bool)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)
  (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc)
  (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc)) (free : List ℕ)

/-- **A leaving letter reached from an anchor agrees at the lifts** off the pairs `free` (as
`agreeOn_leave_of_anchored`; Lemma 14.34). -/
theorem agreeOn_leave_of_anchoredL (ρ : H) (c : CExpr R₀.signature) {y t y' t' : List (Fin d)}
    (HA : T.FlowAgreeFL hreaders code act inProgram outP X ws letterCup couponOutL carries tabF tabOrig tabSteps free ρ c 0 0
      y t [] y' t' [])
    (tags rtags : List (Bool × ℕ)) (hlenT : tags.length = (outLettersC X ws c).length) (starts : List ℕ)
    (hA : LeavingAnchored X ws letterCup carries tabOrig tabSteps free c tags rtags starts)
    (hstart : ∀ v ∈ starts, slotVal y v = slotVal y' v)
    (hread : AgreeOn (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c
        ((y.drop 0).take (nVars c)) ((t.drop 0).take (nTurns X ws letterCup c)) [])
      (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c ((y'.drop 0).take (nVars c))
        ((t'.drop 0).take (nTurns X ws letterCup c)) []) rtags Entering) (n : ℕ)
    (hent : AgreeOn (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c
        ((y.drop 0).take (nVars c)) ((t.drop 0).take (nTurns X ws letterCup c)) [])
      (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c ((y'.drop 0).take (nVars c))
        ((t'.drop 0).take (nTurns X ws letterCup c)) []) tags (EnterLt n)) :
    AgreeOn (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c
        ((y.drop 0).take (nVars c)) ((t.drop 0).take (nTurns X ws letterCup c)) [])
      (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c ((y'.drop 0).take (nVars c))
        ((t'.drop 0).take (nTurns X ws letterCup c)) []) tags (LeaveLe n) := by
  intro k hk hp
  obtain h1 | ⟨a, ha, hpath⟩ := hA k hk hp.1
  · exact posOf_eq_of_one_slot HA.1 HA.2.1 (by rw [← hlenT]; exact hk) h1
  have e := LiftedLetters.agreeNodeL_eqvGenF ρ c HA hpath
  refine e.mpr ?_
  rcases a with o | m
  · obtain ⟨v, hv, rfl⟩ := ha
    exact ⟨by simp, hstart v hv⟩
  · obtain ⟨hm, h1, h2⟩ := ha
    rcases h2 with h2 | h2 | h2
    · exact hent m hm ⟨h1, by have := hp.2; omega⟩
    · exact posOf_eq_of_one_slot HA.1 HA.2.1 (by rw [← hlenT]; exact hm) h2
    · obtain ⟨τ, hτ, hτ1⟩ := Option.map_eq_some_iff.mp h2
      obtain ⟨hm', hτ'⟩ := List.getElem?_eq_some_iff.mp hτ
      exact hread m hm' (by rw [hτ']; exact hτ1)

/-- **A node of the strand graph linked off the pairs to an output letter or a start variable agrees at the lifts**
when every output letter and every start variable does (as `agree_var_of_conn`). -/
theorem agree_node_of_connL (ρ : H) (c : CExpr R₀.signature) {y t y' t' : List (Fin d)}
    (HA : T.FlowAgreeFL hreaders code act inProgram outP X ws letterCup couponOutL carries tabF tabOrig tabSteps free ρ c 0 0
      y t [] y' t' [])
    (tags : List (Bool × ℕ)) (starts : List ℕ) (hstart : ∀ v ∈ starts, slotVal y v = slotVal y' v)
    (hall : ∀ m < tags.length, R₀.posOf (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c
        ((y.drop 0).take (nVars c)) ((t.drop 0).take (nTurns X ws letterCup c)) []) m =
      R₀.posOf (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c ((y'.drop 0).take (nVars c))
        ((t'.drop 0).take (nTurns X ws letterCup c)) []) m)
    (b : PosSrc ⊕ ℕ) (hv : ∃ a, ((∃ m, m < tags.length ∧ a = .inr m) ∨ ∃ w ∈ starts, a = .inl (.var w)) ∧
      Relation.EqvGen (StrandLinkF X ws letterCup carries tabOrig tabSteps free c) b a) :
    AgreeNode y t [] (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c
      ((y.drop 0).take (nVars c)) ((t.drop 0).take (nTurns X ws letterCup c)) []) y' t' []
      (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c ((y'.drop 0).take (nVars c))
        ((t'.drop 0).take (nTurns X ws letterCup c)) []) b := by
  obtain ⟨a, ha, hpath⟩ := hv
  refine (LiftedLetters.agreeNodeL_eqvGenF ρ c HA hpath).mpr ?_
  rcases ha with ⟨m, hm, rfl⟩ | ⟨w, hw, rfl⟩
  · exact hall m hm
  · exact ⟨by simp, hstart w hw⟩

end AnchorsL

/-! ## A node connected along its strands is live at the lifts -/

section LiveL

/-- Agreement on the decorated tags is agreement on the underlying positions. -/
theorem agreeOnD_iff_agreeOn {R R' : RecordDatum L} {F F₀ : SelWord R} {G : SelWord R'}
    (h : R.posOf F₀ = R'.posOf G) (tags : List (Bool × ℕ)) (p : Bool × ℕ → Prop) :
    AgreeOnD F G tags p ↔ AgreeOn F F₀ tags p := by
  unfold AgreeOnD AgreeOn
  rw [h]

variable {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (hr : ∀ a, RT.readerCount a ≤ d) (act : H → RT.Perms → RT.Perms)
  (inProgram outP : CExpr R₀.signature → H)
  (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (carries : Fin R₀.signature.coupons → Bool)
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)
  (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc)
  (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc))
  (P : DecoProgram) (D₀ : DecoReading R₀) (mr : MemberReading R₀ RT)
  (Adm : H → CExpr R₀.signature → (ℕ → mr.M) → (ℕ → mr.M) → Prop)
  (wv : H → CExpr R₀.signature → DecoSel R₀ mr.M → SelWord RT)
  (pl : H → ℕ × Bool → mr.Lift) (segs : ℕ → List (ℕ × Bool)) (addr : ℕ → ℕ)
  (ent rd : ℕ × Bool → List Bool) (rr : ℕ × Bool → ℕ → ℕ)
  (Rd : H → (ℕ → mr.M) → CExpr R₀.signature → List (Fin d) → Prop)
  (Cr : H → CExpr R₀.signature → List (Fin d) → (ℕ × ℕ × Bool) → ℕ → mr.M → Prop)
  {ρ : H}

/-- **A node whose strands are connected off the cut pairs is live at the lifts** (as `liveOK_of_connF`; Lemma 14.34): a
node in order at the lifts off the pairs `free` at the carried positions `ER`, reading no input, typed by letters, whose
tables satisfy their links at every lift, ranked, its readings in range and fixing its occurrence values, with an oracle
reading of `ER` at every right lift and admissible value (its other variables kept), its carried positions depending on
the slot of their variable, its admissible values kept by moving one frame by a label, the letters of its decorated
words of the reader counts of its output letters, every leaving letter linked off the pairs to an entering letter or a
start variable, every start variable read alike by a reading reading the starts and by its oracle reading, every carried
variable linked off the pairs to an output letter or a start variable, and every letter entering at a read run linked
off the pairs to a start variable. Its other carried positions are the
returns `rets` of its cut circles, each with the turn slot of its return: at a compatible reading that slot holds the
value of its variable (`hretA`), a reading whose variable holds the oracle value at that slot carries the return
(`hretO`), and its variable is linked off the pairs to that slot (`hlinkR`). -/
theorem liveOK_of_connFL (couponLettersL : ∀ (ρ : H) k (g : RT.Perms) (tu : TSel R₀.readerCount),
      tu.letters = R₀.signature.input k → (couponOutL ρ k g tu).letters = R₀.signature.output k)
    (free : List ℕ) (ER : List (AccTerm × (ℕ × ℕ × Bool) × ℕ)) (rets : List ((AccTerm × (ℕ × ℕ × Bool) × ℕ) × ℕ))
    (row : List (ℕ × Bool)) (x : NodeWG R₀.signature R₀) (mk : StartMarks)
    (hE : ElimStateOKFL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF P mr Adm wv pl segs
      addr Rd Cr ρ free ER row x)
    (hcov : ∀ e ∈ x.2.2.2, e ∈ ER ∨ ∃ p ∈ rets, p.1 = e)
    (hin : inLen ws x.1 = 0) (hmk : MarksOK X ws letterCup x.1 mk) (htyp : LetTyped X ws x.1)
    (htabs : LiftedLetters.TablesOKL X ws letterCup tabC tabF tabOrig tabSteps x.1)
    (hrank : NodeRankAbsR ent rr segs rd row x.2.1)
    (hRdR : ∀ ρ leaf (y : List (Fin d)), Rd ρ leaf x.1 y → ReadsRange x.1 y)
    (hRdOcc : ∀ ρ leaf (y y' : List (Fin d)), Rd ρ leaf x.1 y → Rd ρ leaf x.1 y' →
      ∀ i : ℕ, (CExpr.varKinds x.1)[i]? = some none → y[i]? = y'[i]?)
    (hOr : ∀ ρ leaf fr (y : List (Fin d)), Adm ρ x.1 leaf fr → Rd ρ leaf x.1 y →
      ∃ y₀ : List (Fin d), Rd ρ leaf x.1 y₀ ∧ (∀ e ∈ ER, Cr ρ x.1 y₀ e.2.1 e.2.2 (e.1.eval leaf fr)) ∧
        ∀ i, (∀ e ∈ ER, e.2.2 ≠ i) → y₀[i]? = y[i]?)
    (hCrC : ∀ ρ (y y' : List (Fin d)) j i g, slotVal y i = slotVal y' i → Cr ρ x.1 y j i g → Cr ρ x.1 y' j i g)
    (hwig : ∀ ρ leaf fr J (g : RT.Perms), Adm ρ x.1 leaf fr →
      Adm ρ x.1 leaf (Function.update fr J (mr.ι g * fr J)))
    (hGl : ∀ ρ leaf fr, Adm ρ x.1 leaf fr →
      (rowDenL mr P outP addr pl segs ρ row x.2.1 (AccTerm.eval leaf fr)).map (fun s => RT.readerCount s.1) =
        (outLettersC X ws x.1).map R₀.readerCount)
    (starts : List ℕ)
    (hstarts : ∀ (ρ : H) (leaf fr : ℕ → mr.M) (y t y₀ : List (Fin d)), Adm ρ x.1 leaf fr → Rd ρ leaf x.1 y →
      StartPrem X ws letterCup D₀ mk x.1 y t → Rd ρ leaf x.1 y₀ →
      (∀ e ∈ ER, Cr ρ x.1 y₀ e.2.1 e.2.2 (e.1.eval leaf fr)) →
      (∀ i, (∀ e ∈ ER, e.2.2 ≠ i) → y₀[i]? = y[i]?) → ∀ v ∈ starts, slotVal y v = slotVal y₀ v)
    (hconn : ConnAnchoredF X ws letterCup carries tabOrig tabSteps free x.1 (rowTags P segs ent rr row) starts)
    (hvars : VarsConnF X ws letterCup carries tabOrig tabSteps free x.1 (rowTags P segs ent rr row) starts
      (x.2.2.2.map fun e => e.2.2))
    (hreadConn : ∀ m (hm : m < (rowTags P segs (entRd ent rd) (fun _ _ => 0) row).length),
      ((rowTags P segs (entRd ent rd) (fun _ _ => 0) row)[m]'hm).1 = true →
      ∃ v ∈ starts, Relation.EqvGen (StrandLinkF X ws letterCup carries tabOrig tabSteps free x.1) (.inr m)
        (.inl (.var v)))
    (hretA : ∀ p ∈ rets, ∀ (ρ : H) (leaf : ℕ → mr.M) (y t : List (Fin d)), Rd ρ leaf x.1 y →
      t.length = nTurns X ws letterCup x.1 →
      T.StrandCompatibleCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ x.1 y t [] →
        slotVal t p.2 = slotVal y p.1.2.2)
    (hretO : ∀ p ∈ rets, ∀ (ρ : H) (leaf fr : ℕ → mr.M) (y : List (Fin d)), Adm ρ x.1 leaf fr →
      slotVal y p.1.2.2 = slotVal (oracleTurns hr (SelAlg.explicit RT) (nodeOL mr outP wv ρ leaf fr x) x.1 0) p.2 →
        Cr ρ x.1 y p.1.2.1 p.1.2.2 (p.1.1.eval leaf fr))
    (hlinkR : ∀ p ∈ rets, Relation.EqvGen (StrandLinkF X ws letterCup carries tabOrig tabSteps free x.1)
      (.inl (.var p.1.2.2)) (.inl (.turn p.2))) :
    LiveStateOKL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF P D₀ mr Adm pl segs addr ent
      rd rr Rd Cr ρ row x mk := by
  refine ⟨hE.1, hE.2.2.1, hmk, hE.2.2.2.1, fun leaf fr y t hA hR hS ht hc => ?_⟩
  set occ : ℕ → Fin d := fun i => (y[i]?).getD (code 1) with hocc
  have dt : ∀ z u : List (Fin d), z.length = nVars x.1 → u.length = nTurns X ws letterCup x.1 →
      T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ x.1 ((z.drop 0).take (nVars x.1))
        ((u.drop 0).take (nTurns X ws letterCup x.1)) [] =
      T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ x.1 z u [] := by
    intro z u hz hu
    rw [List.drop_zero, List.take_of_length_le (le_of_eq hz), List.drop_zero, List.take_of_length_le (le_of_eq hu)]
  -- a reading compatible off the pairs with the occurrence values of `y` satisfies the hypotheses of `agree_flowFL`
  have mkF : ∀ y' t' : List (Fin d), Rd ρ leaf x.1 y' → t'.length = nTurns X ws letterCup x.1 →
      T.StrandCompatibleCFL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF free ρ x.1 0 y' t'
        [] →
      T.FlowHypsFL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occ free ρ x.1 0 0 y' t'
        [] := by
    intro y' t' hR' ht' hc'
    have hRR := hRdR ρ leaf y' hR'
    have ey : (y'.drop 0).take (nVars x.1) = y' := by
      rw [List.drop_zero, List.take_of_length_le (le_of_eq hRR.1)]
    have et : (t'.drop 0).take (nTurns X ws letterCup x.1) = t' := by
      rw [List.drop_zero, List.take_of_length_le (le_of_eq ht')]
    refine ⟨?_, by rw [hRR.1]; omega, fun i a h => by rw [Nat.zero_add]; exact hRR.2 i a h, fun i hi => ?_,
      by omega, by rw [ey, et]; exact hc'⟩
    · have h0 := length_inLettersC X ws x.1
      rw [hin] at h0
      rw [List.eq_nil_of_length_eq_zero h0]
      rfl
    · have e := hRdOcc ρ leaf y' y hR' hR i hi
      have hiy : i < y'.length := by rw [hRR.1]; exact (List.getElem?_eq_some_iff.mp hi).1
      rw [Nat.zero_add, e]
      have hiy' : i < y.length := by rw [(hRdR ρ leaf y hR).1, ← hRR.1]; exact hiy
      simp only [hocc, List.getElem?_eq_getElem hiy', Option.getD_some]
  -- the oracle reading at the frame values `fr'`
  have mkO : ∀ fr' : ℕ → mr.M, Adm ρ x.1 leaf fr' → ∃ (y₀ : List (Fin d)),
      T.FlowHypsFL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF occ free ρ x.1 0 0 y₀
        (oracleTurns hr (SelAlg.explicit RT) (nodeOL mr outP wv ρ leaf fr' x) x.1 0) [] ∧
      y₀.length = nVars x.1 ∧
      (oracleTurns hr (SelAlg.explicit RT) (nodeOL mr outP wv ρ leaf fr' x) x.1 0).length =
        nTurns X ws letterCup x.1 ∧
      (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ x.1 y₀
          (oracleTurns hr (SelAlg.explicit RT) (nodeOL mr outP wv ρ leaf fr' x) x.1 0) []).length =
        (rowDenL mr P outP addr pl segs ρ row x.2.1 (AccTerm.eval leaf fr')).length ∧
      R₀.posOf (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ x.1 y₀
          (oracleTurns hr (SelAlg.explicit RT) (nodeOL mr outP wv ρ leaf fr' x) x.1 0) []) =
        RT.posOf (rowDenL mr P outP addr pl segs ρ row x.2.1 (AccTerm.eval leaf fr')) ∧
      Rd ρ leaf x.1 y₀ ∧ (∀ e ∈ ER, Cr ρ x.1 y₀ e.2.1 e.2.2 (e.1.eval leaf fr')) ∧
      ∀ i, (∀ e ∈ ER, e.2.2 ≠ i) → y₀[i]? = y[i]? := by
    intro fr' hA'
    obtain ⟨y₀, hR₀, hC₀, hy₀⟩ := hOr ρ leaf fr' y hA' hR
    obtain ⟨hc₀, hlen₀, hpos₀⟩ := hE.2.2.2.2.2 leaf fr' y₀ hA' hR₀ hC₀
    have fit := hE.2.2.2.2.1 leaf fr' hA'
    have hO : (oracleTurns hr (SelAlg.explicit RT) (nodeOL mr outP wv ρ leaf fr' x) x.1 0).length =
        nTurns X ws letterCup x.1 :=
      (length_oracleTurns_of_fitsL (hr := hr) outP ρ x.1 0 fit).trans (length_wordCoords ws (X := X) x.1).symm
    exact ⟨y₀, mkF y₀ _ hR₀ hO hc₀, (hRdR ρ leaf y₀ hR₀).1, hO, hlen₀, hpos₀, hR₀, hC₀, hy₀⟩
  obtain ⟨y₀, hF₀, hy₀l, ht₀l, hlen₀, hpos₀, hR₀, hC₀, hy₀⟩ := mkO fr hA
  set t₀ := oracleTurns hr (SelAlg.explicit RT) (nodeOL mr outP wv ρ leaf fr x) x.1 0 with ht₀def
  have hF := mkF y t hR ht (LiftedLetters.strandCompatibleCFL_of T hreaders code act inProgram outP X ws letterCup couponOutL
    carries tabC tabF free ρ x.1 0 y t [] hc)
  have hyl := (hRdR ρ leaf y hR).1
  have HA := LiftedLetters.agree_flowFL couponLettersL y t y₀ t₀ x.1 ρ 0 0 [] [] htyp htabs hF hF₀
  have hstart := hstarts ρ leaf fr y t y₀ hA hR hS hR₀ hC₀ hy₀
  have eF := dt y t hyl ht
  have eF₀ := dt y₀ t₀ hy₀l ht₀l
  set F := T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ x.1 y t [] with hFdef
  set F₀ := T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ x.1 y₀ t₀ [] with hF₀def
  set G := rowDenL mr P outP addr pl segs ρ row x.2.1 (AccTerm.eval leaf fr) with hGdef
  have conv : ∀ (tags : List (Bool × ℕ)) (p : Bool × ℕ → Prop), AgreeOnD F G tags p ↔ AgreeOn F F₀ tags p :=
    fun tags p => agreeOnD_iff_agreeOn hpos₀ tags p
  have hL1 : SelWord.letters F = outLettersC X ws x.1 := by rw [← eF]; exact HA.1
  have hL2 : SelWord.letters F₀ = outLettersC X ws x.1 := by rw [← eF₀]; exact HA.2.1
  have hlenG := length_rowDenL_tags mr P outP addr pl segs ent rr ρ (AccTerm.eval leaf fr) hE.1
  have hlenT : (rowTags P segs ent rr row).length = (outLettersC X ws x.1).length := by
    rw [← hlenG, ← hlen₀, ← length_letters, hL2]
  -- the leaving letters reach anchors
  have hAnc : LeavingAnchored X ws letterCup carries tabOrig tabSteps free x.1 (rowTags P segs ent rr row)
      (rowTags P segs (entRd ent rd) (fun _ _ => 0) row) starts := by
    intro k hk hkl
    rcases hconn k hk hkl with h1 | ⟨a, ha, hpath⟩
    · exact Or.inl h1
    right
    refine ⟨a, ?_, hpath⟩
    rcases ha with ⟨m, hm, rfl, hme⟩ | ⟨v, hv, rfl⟩
    · refine ⟨hm, hme, ?_⟩
      by_cases hmr : ((rowTags P segs (entRd ent rd) (fun _ _ => 0) row)[m]?).map Prod.fst = some true
      · exact Or.inr (Or.inr hmr)
      have hpair : ∀ (J : ℕ) (g : RT.Perms),
          RT.posOf (rowDenL mr P outP addr pl segs ρ row x.2.1 (AccTerm.eval leaf fr)) k =
              RT.posOf (rowDenL mr P outP addr pl segs ρ row x.2.1
                (AccTerm.eval leaf (Function.update fr J (mr.ι g * fr J)))) k ↔
            RT.posOf (rowDenL mr P outP addr pl segs ρ row x.2.1 (AccTerm.eval leaf fr)) m =
              RT.posOf (rowDenL mr P outP addr pl segs ρ row x.2.1
                (AccTerm.eval leaf (Function.update fr J (mr.ι g * fr J)))) m := by
        intro J g
        obtain ⟨y₂, hF₂, hy₂l, ht₂l, -, hpos₂, -⟩ := mkO _ (hwig ρ leaf fr J g hA)
        have e := LiftedLetters.agreeNodeL_eqvGenF ρ x.1 (LiftedLetters.agree_flowFL couponLettersL _ _ _ _ x.1 ρ 0 0
          [] [] htyp htabs hF₀ hF₂) hpath
        simp only [AgreeNode] at e
        rw [eF₀, dt y₂ _ hy₂l ht₂l, hpos₀, hpos₂] at e
        exact e
      rcases rank_lt_of_linkL outP P mr addr pl segs ent rd rr ρ row x.2.1 hE.1 hrank leaf fr hk hm hkl hme hmr hpair
        with h | h
      · exact Or.inl h
      · refine Or.inr (Or.inl fun a ha => ?_)
        have e1 := congrArg (fun l => l[m]?) (hGl ρ leaf fr hA)
        simp only [List.getElem?_map, ha, Option.map_some] at e1
        obtain ⟨s, hs, hsa⟩ := Option.map_eq_some_iff.mp e1
        rw [← hsa]
        exact h s.1 (by simp [SelWord.letters, List.getElem?_map, hs])
    · exact ⟨v, hv, rfl⟩
  have hreadA : AgreeOn F F₀ (rowTags P segs (entRd ent rd) (fun _ _ => 0) row) Entering := by
    intro m hm hp
    obtain ⟨v, hv, hpath⟩ := hreadConn m hm hp
    have e := (LiftedLetters.agreeNodeL_eqvGenF ρ x.1 HA hpath).mpr ⟨by simp, hstart v hv⟩
    simp only [AgreeNode] at e
    rw [eF, eF₀] at e
    exact e
  -- (b) the leaving letters
  have hb : ∀ n, AgreeOnD F G (rowTags P segs ent rr row) (EnterLt n) →
      AgreeOnD F G (rowTags P segs ent rr row) (LeaveLe n) := by
    intro n hEnt
    rw [conv] at hEnt ⊢
    have key := agreeOn_leave_of_anchoredL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabF tabOrig
      tabSteps free ρ x.1 HA _ _ hlenT starts hAnc hstart (by rw [eF, eF₀]; exact hreadA) n
      (by rw [eF, eF₀]; exact hEnt)
    rw [eF, eF₀] at key
    exact key
  refine ⟨?_, hb, fun hEnt e he => ?_, (conv _ _).mpr hreadA⟩
  -- (a) the lengths
  · rw [← hlen₀, ← length_letters, hL1, ← length_letters, hL2]
  -- (c) the carried positions
  · have hall : ∀ m < (rowTags P segs ent rr row).length,
        R₀.posOf (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ x.1
          ((y.drop 0).take (nVars x.1)) ((t.drop 0).take (nTurns X ws letterCup x.1)) []) m =
        R₀.posOf (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ x.1
          ((y₀.drop 0).take (nVars x.1)) ((t₀.drop 0).take (nTurns X ws letterCup x.1)) []) m := by
      intro m hm
      rw [eF, eF₀]
      by_cases hmt : (rowTags P segs ent rr row)[m].1 = true
      · exact (conv _ _).mp hEnt m hm hmt
      · exact (conv _ _).mp (hb (rowTags P segs ent rr row)[m].2 (fun j hj hjp => hEnt j hj hjp.1)) m hm
          ⟨by simpa using hmt, le_rfl⟩
    have hv := (agree_node_of_connL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabF tabOrig
      tabSteps free ρ x.1 HA (rowTags P segs ent rr row) starts hstart hall _
      (hvars e.2.2 (List.mem_map.mpr ⟨e, he, rfl⟩))).2
    rcases hcov e he with heR | ⟨p, hp, rfl⟩
    · exact hCrC ρ y₀ y e.2.1 e.2.2 _ hv.symm (hC₀ e heR)
    -- the return of a cut circle: its variable and the slot of its return agree off the pairs
    · have e1 := ((LiftedLetters.agreeNodeL_eqvGenF ρ x.1 HA (hlinkR p hp)).mp ⟨by simp, hv⟩).2
      refine hretO p hp ρ leaf fr y hA ?_
      rw [← hretA p hp ρ leaf y t hR ht hc]
      exact e1

end LiveL

end SymPlGH.Record.Direct
