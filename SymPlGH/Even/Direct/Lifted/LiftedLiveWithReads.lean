module

public import SymPlGH.Even.Direct.Lifted.LiftedLiveConn
public import SymPlGH.Even.Direct.ReadStartLinks
public import SymPlGH.Even.Direct.NodeTurnsState
public import SymPlGH.Even.Direct.Route.RouteNodesL

/-!
# The live nodes with their reads at the lifts

Lemma 14.34, read at the lifts. A node with
its reads, of distinct ports with the letters of their words, is live at the lifts (`liveOK_withReadsL`) when the node
under its reads links its leaving letters to entering letters or starts and its carried variables to output letters or
starts, and every read run is one letter read by a strand start whose read variable is a start: the reads keep the
links and link each read variable to the letter it reads (`withReads_links`, `readRuns_conn`), so `liveOK_of_connL`
applies.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation}

section Length

variable (P : DecoProgram) (segs : ℕ → List (ℕ × Bool))

/-- The row letters have one entry per letter of the row word. -/
theorem length_rowLetters : ∀ (kp : ℕ) (row : List (ℕ × Bool)) (mss : List (List AccTerm)),
    List.Forall₂ (fun q ms => ms.length = (segs q.1).length) row mss →
    (rowLetters P segs kp row mss).length = (row.map (portLenW P segs)).sum
  | _, [], [], .nil => rfl
  | kp, q :: row, ms :: mss, .cons h t => by
      simp only [rowLetters, List.length_append, List.length_map, List.map_cons, List.sum_cons,
        length_runLetters P 0 _ ms (by rw [h, length_portSegsW]), length_rowLetters (kp + 1) row mss t]
      rfl

/-- **The tags of a row have the letters of the words of its ports**, when every port has the letters of its word. -/
theorem length_rowTags_word (ent : ℕ × Bool → List Bool) (rr : ℕ × Bool → ℕ → ℕ) (ws : WordProgram) (addr : ℕ → ℕ)
    (hW : ∀ q, portLenW P segs q = (portWordAt ws (portAt addr q)).length) (row : List (ℕ × Bool))
    (mss : List (List AccTerm)) (hlen : List.Forall₂ (fun q ms => ms.length = (segs q.1).length) row mss) :
    (rowTags P segs ent rr row).length = (rowWord ws addr row).length := by
  rw [rowTags_eq_letters P segs ent rr 0 row mss hlen, List.length_map, length_rowLetters P segs 0 row mss hlen,
    rowWord, List.length_flatMap]
  exact congrArg List.sum (List.map_congr_left fun q _ => hW q)

end Length

section LiveL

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

/-- **A node with its reads is live at the lifts off the cut pairs** (Lemma 14.34): a node in order at the lifts off the
pairs `free` at the carried positions `ER`, whose expression is `c` with the reads of the strand starts `pieces` on a
row of distinct ports with the letters of their words, `c` reading no input, typed by letters, its tables satisfying
their links at every lift, its output the word of its row, with the hypotheses of `liveOK_of_connFL` on its readings,
carried positions, admissible values and returns, every leaving letter linked in `c` off the pairs to an entering letter
or a start variable, every carried variable of `c` linked in `c` off the pairs to an output letter or a start variable,
and every read run one letter read by a strand start at its port whose read variable is a start variable. -/
theorem liveOK_withReadsFL (couponLettersL : ∀ (ρ : H) k (g : RT.Perms) (tu : TSel R₀.readerCount),
      tu.letters = R₀.signature.input k → (couponOutL ρ k g tu).letters = R₀.signature.output k)
    (free : List ℕ) (ER : List (AccTerm × (ℕ × ℕ × Bool) × ℕ)) (rets : List ((AccTerm × (ℕ × ℕ × Bool) × ℕ) × ℕ))
    (letter : ℕ × Bool → Fin R₀.letters) (endOf : ℕ → Bool) (e0 : ℕ) (row : List (ℕ × Bool)) (hnd : row.Nodup)
    (he0 : portWordAt ws (e0, false) = []) (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) (c : CExpr R₀.signature)
    (hpieces : ∀ st ∈ pieces, readPort endOf st ∈ row → ReadCut X ws addr letter endOf st)
    (hout : outLettersC X ws c = (rowWord ws addr row).map X.letterOf)
    (x : NodeWG R₀.signature R₀) (mk : StartMarks) (hx : x.1 = withReads letter endOf e0 addr row pieces c)
    (hE : ElimStateOKFL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF P mr Adm wv pl segs
      addr Rd Cr ρ free ER row x)
    (hcov : ∀ e ∈ x.2.2.2, e ∈ ER ∨ ∃ p ∈ rets, p.1 = e)
    (hin : inLen ws c = 0) (hmk : MarksOK X ws letterCup x.1 mk) (htyp : LetTyped X ws c)
    (htabs : LiftedLetters.TablesOKL X ws letterCup tabC tabF tabOrig tabSteps c)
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
    (hconn : ConnAnchoredF X ws letterCup carries tabOrig tabSteps free c (rowTags P segs ent rr row) starts)
    (hvars : ∀ e ∈ x.2.2.2, e.2.2 < nVars c →
      ∃ a, ((∃ m, m < (rowTags P segs ent rr row).length ∧ a = .inr m) ∨ ∃ w ∈ starts, a = .inl (.var w)) ∧
      Relation.EqvGen (StrandLinkF X ws letterCup carries tabOrig tabSteps free c) (.inl (.var e.2.2)) a)
    (hW : ∀ q, portLenW P segs q = (portWordAt ws (portAt addr q)).length)
    (hrd : ∀ q ∈ row, ∀ i < (segs q.1).length, (ent q).getD i false = true → (rd q).getD i false = true →
      ∃ st ∈ pieces, readPort endOf st = q ∧
        (portWordAt ws (readPorts st.2 (endOf st.2.2.1)).1).length =
          (((portSegsW segs q).take i).map fun s => P.len s.1).sum ∧
        P.len ((portSegsW segs q).getD i (0, false)).1 = 1 ∧
        ∀ v, (((P.word st.2.2.1).headD ((0, false), (0, 0), [])).2.1, v) ∈
          readsMarks P endOf row (nVars c) pieces → v ∈ starts)
    (hretA : ∀ p ∈ rets, ∀ (ρ : H) (leaf : ℕ → mr.M) (y t : List (Fin d)), Rd ρ leaf x.1 y →
      t.length = nTurns X ws letterCup x.1 →
      T.StrandCompatibleCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ x.1 y t [] →
        slotVal t p.2 = slotVal y p.1.2.2)
    (hretO : ∀ p ∈ rets, ∀ (ρ : H) (leaf fr : ℕ → mr.M) (y : List (Fin d)), Adm ρ x.1 leaf fr →
      slotVal y p.1.2.2 = slotVal (oracleTurns hr (SelAlg.explicit RT) (nodeOL mr outP wv ρ leaf fr x) x.1 0) p.2 →
        Cr ρ x.1 y p.1.2.1 p.1.2.2 (p.1.1.eval leaf fr))
    (hlinkR : ∀ p ∈ rets, Relation.EqvGen (StrandLinkF X ws letterCup carries tabOrig tabSteps free c)
      (.inl (.var p.1.2.2)) (.inl (.turn p.2))) :
    LiveStateOKL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF P D₀ mr Adm pl segs addr ent
      rd rr Rd Cr ρ row x mk := by
  obtain ⟨hL1, hL2, -⟩ := withReads_linksF X ws letterCup carries tabOrig tabSteps free letter endOf e0 addr row he0
    pieces c hpieces hout
  have htags : (rowTags P segs ent rr row).length = (outLettersC X ws c).length := by
    rw [length_rowTags_word P segs ent rr ws addr hW row x.2.1 hE.1, hout, List.length_map]
  refine liveOK_of_connFL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF tabOrig tabSteps
    P D₀ mr Adm wv pl segs addr ent rd rr Rd Cr couponLettersL free ER rets row x mk hE hcov
    (by rw [hx, inLen_withReads]; exact hin) hmk
    (by rw [hx]; exact letTyped_withReads X ws letter endOf e0 addr row he0 pieces c hpieces hout htyp)
    (by rw [hx]; exact tablesOKL_withReads X ws letterCup tabC tabF tabOrig tabSteps letter endOf e0 addr row _ c htabs)
    hrank hRdR hRdOcc hOr hCrC hwig hGl starts hstarts
    (by rw [hx]; exact connAnchoredF_lift X ws letterCup carries tabOrig tabSteps free c _ _ starts hL1 hL2 hconn)
    (by
      rw [hx]
      refine varsConnF_withReads X ws letterCup carries tabOrig tabSteps free letter endOf e0 addr row he0 pieces c
        hpieces hout _ htags starts _ (fun v hv => ?_) (fun v hv hvc => ?_)
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hv
        have := hE.2.2.1 e he
        rw [hx] at this
        exact this
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hv
        exact hvars e he hvc)
    (by
      rw [hx]
      exact readRuns_conn X ws letterCup carries tabOrig tabSteps P segs ent rd free letter endOf e0 addr row hnd he0
        pieces c hpieces hout x.2.1 hE.1 hW starts hrd)
    hretA hretO (fun p hp => by rw [hx]; exact hL2 _ _ (hlinkR p hp))

/-- **A node with its reads is live at the lifts** (Lemma 14.34):
`liveOK_withReadsFL` off no pair at all its carried positions, with no return. -/
theorem liveOK_withReadsL (couponLettersL : ∀ (ρ : H) k (g : RT.Perms) (tu : TSel R₀.readerCount),
      tu.letters = R₀.signature.input k → (couponOutL ρ k g tu).letters = R₀.signature.output k)
    (letter : ℕ × Bool → Fin R₀.letters) (endOf : ℕ → Bool) (e0 : ℕ) (row : List (ℕ × Bool)) (hnd : row.Nodup)
    (he0 : portWordAt ws (e0, false) = []) (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) (c : CExpr R₀.signature)
    (hpieces : ∀ st ∈ pieces, readPort endOf st ∈ row → ReadCut X ws addr letter endOf st)
    (hout : outLettersC X ws c = (rowWord ws addr row).map X.letterOf)
    (x : NodeWG R₀.signature R₀) (mk : StartMarks) (hx : x.1 = withReads letter endOf e0 addr row pieces c)
    (hE : ElimStateOKL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF P mr Adm wv pl segs
      addr Rd Cr ρ row x)
    (hin : inLen ws c = 0) (hmk : MarksOK X ws letterCup x.1 mk) (htyp : LetTyped X ws c)
    (htabs : LiftedLetters.TablesOKL X ws letterCup tabC tabF tabOrig tabSteps c)
    (hrank : NodeRankAbsR ent rr segs rd row x.2.1)
    (hRdR : ∀ ρ leaf (y : List (Fin d)), Rd ρ leaf x.1 y → ReadsRange x.1 y)
    (hRdOcc : ∀ ρ leaf (y y' : List (Fin d)), Rd ρ leaf x.1 y → Rd ρ leaf x.1 y' →
      ∀ i : ℕ, (CExpr.varKinds x.1)[i]? = some none → y[i]? = y'[i]?)
    (hOr : ∀ ρ leaf fr (y : List (Fin d)), Adm ρ x.1 leaf fr → Rd ρ leaf x.1 y →
      ∃ y₀ : List (Fin d), Rd ρ leaf x.1 y₀ ∧
      (∀ e ∈ x.2.2.2, Cr ρ x.1 y₀ e.2.1 e.2.2 (e.1.eval leaf fr)) ∧
      ∀ i, (∀ e ∈ x.2.2.2, e.2.2 ≠ i) → y₀[i]? = y[i]?)
    (hCrC : ∀ ρ (y y' : List (Fin d)) j i g, slotVal y i = slotVal y' i → Cr ρ x.1 y j i g → Cr ρ x.1 y' j i g)
    (hwig : ∀ ρ leaf fr J (g : RT.Perms), Adm ρ x.1 leaf fr →
      Adm ρ x.1 leaf (Function.update fr J (mr.ι g * fr J)))
    (hGl : ∀ ρ leaf fr, Adm ρ x.1 leaf fr →
      (rowDenL mr P outP addr pl segs ρ row x.2.1 (AccTerm.eval leaf fr)).map (fun s => RT.readerCount s.1) =
        (outLettersC X ws x.1).map R₀.readerCount)
    (starts : List ℕ)
    (hstarts : ∀ (ρ : H) (leaf fr : ℕ → mr.M) (y t y₀ : List (Fin d)), Adm ρ x.1 leaf fr → Rd ρ leaf x.1 y →
      StartPrem X ws letterCup D₀ mk x.1 y t → Rd ρ leaf x.1 y₀ →
      (∀ e ∈ x.2.2.2, Cr ρ x.1 y₀ e.2.1 e.2.2 (e.1.eval leaf fr)) →
      (∀ i, (∀ e ∈ x.2.2.2, e.2.2 ≠ i) → y₀[i]? = y[i]?) → ∀ v ∈ starts, slotVal y v = slotVal y₀ v)
    (hconn : ConnAnchored X ws letterCup carries tabOrig tabSteps c (rowTags P segs ent rr row) starts)
    (hvars : ∀ e ∈ x.2.2.2, e.2.2 < nVars c →
      ∃ a, ((∃ m, m < (rowTags P segs ent rr row).length ∧ a = .inr m) ∨ ∃ w ∈ starts, a = .inl (.var w)) ∧
      Relation.EqvGen (StrandLink X ws letterCup carries tabOrig tabSteps c) (.inl (.var e.2.2)) a)
    (hW : ∀ q, portLenW P segs q = (portWordAt ws (portAt addr q)).length)
    (hrd : ∀ q ∈ row, ∀ i < (segs q.1).length, (ent q).getD i false = true → (rd q).getD i false = true →
      ∃ st ∈ pieces, readPort endOf st = q ∧
        (portWordAt ws (readPorts st.2 (endOf st.2.2.1)).1).length =
          (((portSegsW segs q).take i).map fun s => P.len s.1).sum ∧
        P.len ((portSegsW segs q).getD i (0, false)).1 = 1 ∧
        ∀ v, (((P.word st.2.2.1).headD ((0, false), (0, 0), [])).2.1, v) ∈
          readsMarks P endOf row (nVars c) pieces → v ∈ starts) :
    LiveStateOKL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF P D₀ mr Adm pl segs addr ent
      rd rr Rd Cr ρ row x mk :=
  liveOK_withReadsFL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF tabOrig tabSteps P D₀
    mr Adm wv pl segs addr ent rd rr Rd Cr couponLettersL [] x.2.2.2 [] letter endOf e0 row hnd he0 pieces c hpieces
    hout x mk hx
    (elimStateOKFL_of T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF P mr Adm wv pl segs
      addr Rd Cr [] hE) (fun e he => Or.inl he) hin hmk htyp htabs hrank hRdR hRdOcc hOr hCrC hwig hGl starts hstarts
    (connAnchoredF_nil X ws letterCup carries tabOrig tabSteps hconn)
    (by simpa only [strandLinkF_nil] using hvars) hW hrd (by simp) (by simp) (by simp)

end LiveL

end SymPlGH.Record.Direct
