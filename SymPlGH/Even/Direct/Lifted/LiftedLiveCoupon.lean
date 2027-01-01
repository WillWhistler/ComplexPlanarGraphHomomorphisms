module

public import SymPlGH.Even.Direct.Lifted.LiftedLiveWithReads
public import SymPlGH.Even.Direct.OwnerStarts
public import SymPlGH.Even.Direct.Typed.TypedNodeShapes
public import SymPlGH.Even.Direct.TypingMarksRoute

/-!
# The live coupon nodes at the lifts

Lemma 14.34, read at the lifts. A coupon node is an
occurrence of empty input on the word of its row, read at its output by its reader layer, with the reads of its strand
starts. Every output letter has the reader variable of its place as its origin (`outOrigins_occExpr`), so a leaving
letter is linked to its reader variable, a start of the node (`couponMarks_mem`), and every carried variable of the
reader layer to its letter. So the coupon node is live at the lifts (`liveOK_couponL`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation}

section Places

variable (P : DecoProgram)

/-- **Every letter of a leaving segment has a start at its reader variable** among the starts of a coupon node. -/
theorem couponMarks_mem : ∀ (base : ℕ) (l : List (ℕ × Bool × Bool × ℕ)) (i : ℕ) (hi : i < l.length),
    (l[i]'hi).2.2.1 = true → ∀ j < P.len (l[i]'hi).1,
      ∃ lab, (lab, base + ((l.take i).map fun s => P.len s.1).sum + j) ∈ couponMarks P base l
  | _, [], _, hi, _, _, _ => absurd hi (by simp)
  | base, s :: l, 0, _, hs, j, hj => by
      simp only [List.getElem_cons_zero] at hs hj
      refine ⟨((decoWordAt P s.1 s.2.1)[j]'(by simpa using hj)).2.1, ?_⟩
      simp only [couponMarks, hs, ↓reduceIte, List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero,
        List.mem_append]
      exact Or.inl (List.mem_mapIdx.mpr ⟨j, by simpa using hj, rfl⟩)
  | base, s :: l, i + 1, hi, hs, j, hj => by
      simp only [List.getElem_cons_succ] at hs hj
      obtain ⟨lab, h⟩ := couponMarks_mem (base + P.len s.1) l i (by simpa using hi) hs j hj
      refine ⟨lab, ?_⟩
      simp only [couponMarks, List.mem_append]
      refine Or.inr ?_
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
      rw [show base + (P.len s.1 + ((l.take i).map fun s => P.len s.1).sum) + j =
        base + P.len s.1 + ((l.take i).map fun s => P.len s.1).sum + j by omega]
      exact h

/-- **The place of a segment of a port of a row in the concatenation of the segments of the ports.** -/
theorem flatMap_take_sum {α β : Type} (F : α → List β) (g : β → ℕ) :
    ∀ (row : List α) (k : ℕ) (q : α) (i : ℕ), row[k]? = some q → (hi : i < (F q).length) →
      ∃ (n : ℕ) (hn : n < (row.flatMap F).length), (row.flatMap F)[n] = (F q)[i] ∧
        (((row.flatMap F).take n).map g).sum =
          ((row.take k).map fun q => ((F q).map g).sum).sum + (((F q).take i).map g).sum
  | [], _, _, _, h, _ => by simp at h
  | q' :: row, 0, q, i, h, hi => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      refine ⟨i, by simp only [List.flatMap_cons, List.length_append]; omega, ?_, ?_⟩
      · simp only [List.flatMap_cons]
        rw [List.getElem_append_left hi]
      · simp only [List.flatMap_cons, List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add]
        rw [List.take_append_of_le_length (by omega)]
  | q' :: row, k + 1, q, i, h, hi => by
      simp only [List.getElem?_cons_succ] at h
      obtain ⟨n, hn, h1, h2⟩ := flatMap_take_sum F g row k q i h hi
      refine ⟨(F q').length + n, by simp only [List.flatMap_cons, List.length_append]; omega, ?_, ?_⟩
      · simp only [List.flatMap_cons]
        rw [List.getElem_append_right (by omega)]
        simpa using h1
      · simp only [List.flatMap_cons, List.take_succ_cons, List.map_cons, List.sum_cons]
        rw [List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left, List.map_append,
          List.sum_append, h2]
        omega

end Places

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
  (P : DecoProgram) (D₀ : DecoReading R₀) (mr : MemberReading R₀ RT)
  (Adm : H → CExpr R₀.signature → (ℕ → mr.M) → (ℕ → mr.M) → Prop)
  (wv : H → CExpr R₀.signature → DecoSel R₀ mr.M → SelWord RT)
  (pl : H → ℕ × Bool → mr.Lift) (segsAt : ℕ → List (ℕ × Bool × Bool × ℕ)) (addr : ℕ → ℕ)
  (ent rd : ℕ × Bool → List Bool) (rr : ℕ × Bool → ℕ → ℕ)
  (Rd : H → (ℕ → mr.M) → CExpr R₀.signature → List (Fin d) → Prop)
  (Cr : H → CExpr R₀.signature → List (Fin d) → (ℕ × ℕ × Bool) → ℕ → mr.M → Prop)
  {ρ : H}

/-- **A coupon node is live at the lifts** (Lemma 14.34): a node in order at the lifts
whose expression is an occurrence of empty input on the word of its row of distinct ports, with the reads of the
strand starts `pieces`, its runs the segments of its ports (`segsAt`), entering exactly off the leaving segments, with
the hypotheses of `liveOK_of_connL` on its readings, carried positions and admissible values, its carried variables
past the occurrence variable, the reader variables of its leaving letters starts, and every read run one letter read
by a strand start whose read variable is a start. -/
theorem liveOK_couponL (couponLettersL : ∀ (ρ : H) k (g : RT.Perms) (tu : TSel R₀.readerCount),
      tu.letters = R₀.signature.input k → (couponOutL ρ k g tu).letters = R₀.signature.output k)
    (letter : ℕ × Bool → Fin R₀.letters) (endOf : ℕ → Bool) (e0 : ℕ) (row : List (ℕ × Bool)) (hnd : row.Nodup)
    (he0 : portWordAt ws (e0, false) = []) (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) (k : Fin R₀.signature.coupons)
    (hin : R₀.signature.input k = []) (hout : R₀.signature.output k = (rowWord ws addr row).map X.letterOf)
    (hpieces : ∀ st ∈ pieces, readPort endOf st ∈ row → ReadCut X ws addr letter endOf st)
    (hent : ∀ q, ent q = (portSegsAt segsAt addr q).map fun s => !s.2.2.1)
    (x : NodeWG R₀.signature R₀) (mk : StartMarks) (hx : x.1 = withReads letter endOf e0 addr row pieces (occExpr k))
    (hE : ElimStateOKL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF P mr Adm wv pl
      (fun e => segPairs (segsAt (addr e))) addr Rd Cr ρ row x)
    (hmk : MarksOK X ws letterCup x.1 mk)
    (hrank : NodeRankAbsR ent rr (fun e => segPairs (segsAt (addr e))) rd row x.2.1)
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
      (rowDenL mr P outP addr pl (fun e => segPairs (segsAt (addr e))) ρ row x.2.1 (AccTerm.eval leaf fr)).map
        (fun s => RT.readerCount s.1) = (outLettersC X ws x.1).map R₀.readerCount)
    (starts : List ℕ)
    (hstarts : ∀ (ρ : H) (leaf fr : ℕ → mr.M) (y t y₀ : List (Fin d)), Adm ρ x.1 leaf fr → Rd ρ leaf x.1 y →
      StartPrem X ws letterCup D₀ mk x.1 y t → Rd ρ leaf x.1 y₀ →
      (∀ e ∈ x.2.2.2, Cr ρ x.1 y₀ e.2.1 e.2.2 (e.1.eval leaf fr)) →
      (∀ i, (∀ e ∈ x.2.2.2, e.2.2 ≠ i) → y₀[i]? = y[i]?) → ∀ v ∈ starts, slotVal y v = slotVal y₀ v)
    (hcar : ∀ e ∈ x.2.2.2, 1 ≤ e.2.2)
    (hcm : ∀ m ∈ couponMarks P 1 (row.flatMap (portSegsAt segsAt addr)), m.2 ∈ starts)
    (hW : ∀ q, portLenW P (fun e => segPairs (segsAt (addr e))) q = (portWordAt ws (portAt addr q)).length)
    (hrd : ∀ q ∈ row, ∀ i < (segPairs (segsAt (addr q.1))).length, (ent q).getD i false = true →
      (rd q).getD i false = true →
      ∃ st ∈ pieces, readPort endOf st = q ∧
        (portWordAt ws (readPorts st.2 (endOf st.2.2.1)).1).length =
          (((portSegsW (fun e => segPairs (segsAt (addr e))) q).take i).map fun s => P.len s.1).sum ∧
        P.len ((portSegsW (fun e => segPairs (segsAt (addr e))) q).getD i (0, false)).1 = 1 ∧
        ∀ v, (((P.word st.2.2.1).headD ((0, false), (0, 0), [])).2.1, v) ∈
          readsMarks P endOf row (nVars (occExpr (S := R₀.signature) k)) pieces → v ∈ starts) :
    LiveStateOKL T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF P D₀ mr Adm pl
      (fun e => segPairs (segsAt (addr e))) addr ent rd rr Rd Cr ρ row x mk := by
  have hout' : outLettersC X ws (occExpr (S := R₀.signature) k) = (rowWord ws addr row).map X.letterOf := hout
  have hnv : nVars (occExpr (S := R₀.signature) k) = 1 + (R₀.signature.output k).length := by
    rw [nVars_occExpr, hin]; simp
  have hlenO : (R₀.signature.output k).length = (rowWord ws addr row).length := by rw [hout, List.length_map]
  have hlenT := length_rowTags_word P (fun e => segPairs (segsAt (addr e))) ent rr ws addr hW row x.2.1 hE.1
  -- every output letter is linked to its reader variable
  have hlink : ∀ m, m < (rowWord ws addr row).length →
      StrandLink X ws letterCup carries (fun _ _ _ => []) (fun _ _ _ => []) (occExpr k) (.inr m)
        (.inl (.var (1 + m))) := by
    intro m hm
    refine ⟨by rw [hout', List.length_map]; exact hm, by simp, ?_⟩
    rw [outOrigins_occExpr (X := X) (ws := ws) (letterCup := letterCup) (tabOrig := fun _ _ _ => []) k 0 0 m
      (by omega), hin]
    simp only [List.length_nil, Nat.zero_add]
  have hP : ∀ q, portSegsW (fun e => segPairs (segsAt (addr e))) q = segPairs (portSegsAt segsAt addr q) :=
    portSegsW_segPairs segsAt addr
  refine liveOK_withReadsL T hreaders code hr act inProgram outP X ws letterCup couponOutL carries tabC tabF
    (fun _ _ _ => []) (fun _ _ _ => []) P D₀ mr Adm wv pl (fun e => segPairs (segsAt (addr e))) addr ent rd rr Rd Cr
    couponLettersL letter endOf e0 row
    hnd he0 pieces (occExpr k) hpieces hout' x mk hx hE (inLen_occExpr ws k hin) hmk (letTyped_occExpr X ws k)
    ⟨trivial, ⟨trivial, trivial⟩⟩ hrank hRdR hRdOcc hOr hCrC hwig hGl starts hstarts ?_ ?_ hW hrd
  · -- the leaving letters reach their reader variables
    intro m hm hml
    refine Or.inr ⟨.inl (.var (1 + m)), Or.inr ⟨1 + m, ?_, rfl⟩, .rel _ _ (hlink m (by omega))⟩
    have hT := rowTags_eq_letters P (fun e => segPairs (segsAt (addr e))) ent rr 0 row x.2.1 hE.1
    have hLm : m < (rowLetters P (fun e => segPairs (segsAt (addr e))) 0 row x.2.1).length := by
      have := hm; rw [hT] at this; simpa using this
    obtain ⟨-, hq, hi, -⟩ := mem_rowLetters P _ 0 row x.2.1 hE.1 _ (List.getElem_mem hLm)
    simp only [Nat.sub_zero] at hq
    obtain ⟨j, hj, hmj⟩ := rowLetters_index P _ 0 row x.2.1 hE.1 m hLm
    set z := (rowLetters P (fun e => segPairs (segsAt (addr e))) 0 row x.2.1)[m] with hz
    have hiS : z.1.2.2 < (portSegsAt segsAt addr z.1.2.1).length := by
      rw [length_portSegsAt]; simpa [segPairs] using hi
    have htag : ((rowTags P (fun e => segPairs (segsAt (addr e))) ent rr row)[m]'hm).1 =
        (ent z.1.2.1).getD z.1.2.2 false := by
      simp only [hT, List.getElem_map, hz]
    rw [htag, hent, List.getD_eq_getElem _ _ (by simpa using hiS), List.getElem_map] at hml
    have hleave : ((portSegsAt segsAt addr z.1.2.1)[z.1.2.2]'hiS).2.2.1 = true := by simpa using hml
    obtain ⟨n, hn, hseg, hsum⟩ := flatMap_take_sum (portSegsAt segsAt addr) (fun s => P.len s.1) row z.1.1 z.1.2.1
      z.1.2.2 hq hiS
    have hjn : j < P.len ((row.flatMap (portSegsAt segsAt addr))[n]'hn).1 := by
      rw [hseg]
      rw [hP, List.getD_eq_getElem _ _ (by simpa [segPairs] using hiS)] at hj
      simpa [segPairs] using hj
    obtain ⟨lab, hlab⟩ := couponMarks_mem P 1 _ n hn (by rw [hseg]; exact hleave) j hjn
    have e1 : ∀ q, portLenW P (fun e => segPairs (segsAt (addr e))) q =
        ((portSegsAt segsAt addr q).map fun s => P.len s.1).sum := fun q => by
      unfold portLenW
      rw [hP]
      simp only [segPairs, List.map_map]
      rfl
    have e2 : (((portSegsW (fun e => segPairs (segsAt (addr e))) z.1.2.1).take z.1.2.2).map fun s => P.len s.1).sum =
        (((portSegsAt segsAt addr z.1.2.1).take z.1.2.2).map fun s => P.len s.1).sum := by
      rw [hP]
      simp only [segPairs, ← List.map_take, List.map_map]
      rfl
    have hmv : 1 + (((row.flatMap (portSegsAt segsAt addr)).take n).map fun s => P.len s.1).sum + j = 1 + m := by
      have e1' : portLenW P (fun e => segPairs (segsAt (addr e))) =
          fun q => ((portSegsAt segsAt addr q).map fun s => P.len s.1).sum := funext e1
      rw [hsum, hmj, e2, e1', Nat.sub_zero]
      omega
    rw [hmv] at hlab
    exact hcm _ hlab
  · -- every carried variable of the reader layer is linked to its letter
    intro e he hlt
    have h1 := hcar e he
    rw [hnv] at hlt
    refine ⟨.inr (e.2.2 - 1), Or.inl ⟨e.2.2 - 1, by omega, rfl⟩, .symm _ _ (.rel _ _ ?_)⟩
    have := hlink (e.2.2 - 1) (by omega)
    rwa [show 1 + (e.2.2 - 1) = e.2.2 by omega] at this

end LiveL

end SymPlGH.Record.Direct
