module

public import SymPlGH.Even.Direct.Elim.ElimRowLifts
public import SymPlGH.Even.Direct.NodeLiveCoupon
public import SymPlGH.Even.Direct.OwnerReads

/-!
# The coupon nodes of the elimination in order for the typing

Lemma 14.34 (a coupon node starts the strands of its leaving segments) with
Lemmas 13.25 and 14.37.

A coupon node of empty input reads its output, the word of its row, by its reader layer: the reader of the letter `g`
of the output reads it at the left lift of the rest of the output (`varLifts_occExpr_output`). The starts of its
leaving letters are these readers (`couponMarks`), so every leaving segment is typed at its lift
(`typesPort_couponOut`); its read runs are typed by the readers of their starts (`typesPort_readRun`), and its other
runs are frames. So the coupon node is typed (`typedSt_coupon`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The readers of the output of a coupon -/

section Output

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)

/-- **The readers of a reader layer read their letters at the left lifts of the rest of the layer.** -/
theorem getElem?_varLifts_select : ∀ (ls : List (Fin R₀.letters)) (ρ : H) (g : ℕ) (hg : g < ls.length),
    (varLifts T X ws (.select ls) ρ)[g]? = some (some ls[g], leftLift T.σ (ls.drop g) ρ)
  | [], _, _, hg => absurd hg (by simp)
  | a :: w, ρ, 0, _ => by simp [varLifts, CExpr.liftOffsets, selectOffsets, leftLift]
  | a :: w, ρ, g + 1, hg => by
      have ih := getElem?_varLifts_select w ρ g (by simpa using hg)
      simp only [varLifts, CExpr.liftOffsets, selectOffsets, List.map_cons, List.getElem?_cons_succ] at ih ⊢
      simpa using ih

/-- **The reader of the letter `g` of the output of a coupon of empty input** reads it at the left lift of the rest of
the output: the variable `1 + g`, after the variable of the occurrence. -/
theorem varLifts_occExpr_output (k : Fin R₀.signature.coupons) (hin : R₀.signature.input k = []) (ρ : H) (g : ℕ)
    (hg : g < (R₀.signature.output k).length) :
    (varLifts T X ws (occExpr k) ρ)[1 + g]? =
      some (some (R₀.signature.output k)[g], leftLift T.σ ((R₀.signature.output k).drop g) ρ) := by
  have h0 : varLifts T X ws (.select (R₀.signature.input k)) ρ = [] := by
    rw [hin]
    simp [varLifts, CExpr.liftOffsets, selectOffsets]
  unfold occExpr
  rw [varLifts_comp, varLifts_comp, h0, List.nil_append]
  have h1 : varLifts T X ws (.occ k) ρ = [(none, 1 * ρ)] := rfl
  rw [h1, List.singleton_append, Nat.add_comm, List.getElem?_cons_succ]
  exact getElem?_varLifts_select T X ws _ ρ g hg

/-- **The reads of a node keep the variables of its expression in front.** -/
theorem getElem?_varLifts_withReads (e0 : ℕ) (addr : ℕ → ℕ) (letter : ℕ × Bool → Fin R₀.letters)
    (endOf : ℕ → Bool) (row : List (ℕ × Bool)) (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) (c : CExpr R₀.signature)
    (ρ : H) {j : ℕ} (hj : j < (varLifts T X ws c ρ).length) :
    (varLifts T X ws (withReads letter endOf e0 addr row pieces c) ρ)[j]? = (varLifts T X ws c ρ)[j]? := by
  rw [varLifts_withReads, List.getElem?_append_left hj]

end Output

/-! ## The starts of the leaving letters -/

section Marks

variable (P : DecoProgram)

/-- The coupon marks of a concatenation are those of the parts, with the second shifted. -/
theorem couponMarks_append : ∀ (base : ℕ) (A B : List (ℕ × Bool × Bool × ℕ)),
    couponMarks P base (A ++ B) = couponMarks P base A ++ couponMarks P (base + (A.map fun s => P.len s.1).sum) B
  | _, [], _ => by simp [couponMarks]
  | base, s :: A, B => by
      rw [List.cons_append, couponMarks, couponMarks, couponMarks_append (base + P.len s.1) A B, List.append_assoc]
      simp [Nat.add_assoc]

/-- **The start of every letter of a leaving segment is the reader of its place.** -/
theorem mem_couponMarks_seg (base : ℕ) (s : ℕ × Bool × Bool × ℕ) (l : List (ℕ × Bool × Bool × ℕ))
    (hs : s.2.2.1 = true) {t : ℕ} (ht : t < (decoWordAt P s.1 s.2.1).length) :
    (((decoWordAt P s.1 s.2.1)[t]).2.1, base + t) ∈ couponMarks P base (s :: l) := by
  rw [couponMarks, ite_eq_left hs]
  refine List.mem_append_left _ (List.mem_mapIdx.mpr ⟨t, ht, rfl⟩)

end Marks

/-! ## The leaving runs of a coupon node -/

section Leaving

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (st : ℕ × ℕ → H × Fin R₀.letters) (tw : ℕ → H) (P : DecoProgram) (e0 : ℕ) (addr : ℕ → ℕ)
  (segsAt : ℕ → List (ℕ × Bool × Bool × ℕ))

omit [Group H] in
/-- The letters of a row word split at a port. -/
theorem rowWordLetters_split (row : List (ℕ × Bool)) {k : ℕ} (hk : k < row.length) :
    rowWordLetters X ws addr row = rowWordLetters X ws addr (row.take k) ++
      (portWordLetters X ws addr row[k] ++ rowWordLetters X ws addr (row.drop (k + 1))) := by
  conv_lhs => rw [← List.take_append_drop k row, List.drop_eq_getElem_cons hk]
  rw [rowWordLetters_append, rowWordLetters_cons]

omit [Group H] in
/-- **The letters of the segments of a port, around one segment.** -/
theorem segsLetters_split (ss : List (ℕ × Bool)) {i : ℕ} (hi : i < ss.length) :
    segsLetters X.letterOf P ss = segsLetters X.letterOf P (ss.take i) ++
      (segLetters X.letterOf P ss[i] ++ segsLetters X.letterOf P (ss.drop (i + 1))) := by
  conv_lhs => rw [← List.take_append_drop i ss, List.drop_eq_getElem_cons hi]
  rw [segsLetters_append, segsLetters_cons]

omit [Group H] in
/-- The segments of a port spelling its word have as many letters as the word. -/
theorem sum_len_portSegsAt {q : ℕ × Bool}
    (hseg : segsLetters X.letterOf P (portSegsW (fun e => segPairs (segsAt (addr e))) q) =
      portWordLetters X ws addr q) :
    ((portSegsAt segsAt addr q).map fun s => P.len s.1).sum = (portWordLetters X ws addr q).length := by
  have h := length_segsLetters_take X P addr segsAt q (portSegsAt segsAt addr q).length
  rw [List.take_of_length_le le_rfl] at h
  rw [← h, ← hseg, portSegsW_segPairs, segPairs, List.take_of_length_le (by simp)]

omit [Group H] in
/-- The segments of a list of ports spelling their words have as many letters as the row. -/
theorem sum_len_flatMap (r : List (ℕ × Bool))
    (hseg : ∀ q ∈ r, segsLetters X.letterOf P (portSegsW (fun e => segPairs (segsAt (addr e))) q) =
      portWordLetters X ws addr q) :
    ((r.flatMap (portSegsAt segsAt addr)).map fun s => P.len s.1).sum = (rowWordLetters X ws addr r).length := by
  induction r with
  | nil => rfl
  | cons q r ih =>
      rw [List.flatMap_cons, List.map_append, List.sum_append, rowWordLetters_cons, List.length_append,
        sum_len_portSegsAt X ws P addr segsAt (hseg q List.mem_cons_self),
        ih fun q' hq' => hseg q' (List.mem_cons_of_mem _ hq')]

/-- **A leaving segment of a coupon node of empty input is typed at its lift** Lemmas 14.34 and 14.37: its
letters are outputs of the coupon, each the start of its strand at the reader of its place in the output, the word of
the row, read at the left lift of the rest of the row from it. -/
theorem typesPort_couponOut (hmate : ∀ x : Letter, T.σ (X.letterOf (dualLetter x)) = (T.σ (X.letterOf x))⁻¹)
    (hdual : ∀ x : Letter,
      RT.letterSort (T.lo (T.σ (X.letterOf x)) (X.letterOf (dualLetter x))) = RT.letterSort (T.lo 1 (X.letterOf x)))
    (hP : P.Plain) (k : Fin R₀.signature.coupons) (hin : R₀.signature.input k = []) (row : List (ℕ × Bool))
    (hout : R₀.signature.output k = rowWordLetters X ws addr row)
    (hseg : ∀ q ∈ row, segsLetters X.letterOf P (portSegsW (fun e => segPairs (segsAt (addr e))) q) =
      portWordLetters X ws addr q)
    (letter : ℕ × Bool → Fin R₀.letters) (endOf : ℕ → Bool) (pieces : List (StrandStart × (ℕ × ℕ × ℕ)))
    (mk : StartMarks) (hmk : ∀ m ∈ couponMarks P 1 (row.flatMap (portSegsAt segsAt addr)), m ∈ mk.1) (ρ : H)
    (hrd : ReadsAt T X ws st mk (withReads letter endOf e0 addr row pieces (occExpr k)) ρ)
    {k' i : ℕ} (hk : k' < row.length) (hi : i < (portSegsAt segsAt addr row[k']).length)
    (hleave : ((portSegsAt segsAt addr row[k'])[i]).2.2.1 = true) :
    TypesPort T X.letterOf st tw P ((portSegsW (fun e => segPairs (segsAt (addr e))) row[k']).getD i (0, false))
      (runLift T X ws P (fun e => segPairs (segsAt (addr e))) addr row ρ k' i) := by
  have hPW := portSegsW_segPairs segsAt addr row[k']
  set s := (portSegsAt segsAt addr row[k'])[i] with hs
  have hiW : i < (portSegsW (fun e => segPairs (segsAt (addr e))) row[k']).length := by
    rw [hPW, segPairs, List.length_map]; exact hi
  have hsW : (portSegsW (fun e => segPairs (segsAt (addr e))) row[k'])[i] = (s.1, s.2.1) := by
    rw [List.getElem_of_eq hPW]
    simp [segPairs, hs]
  have hsegW : (portSegsW (fun e => segPairs (segsAt (addr e))) row[k']).getD i (0, false) = (s.1, s.2.1) := by
    rw [List.getD_eq_getElem _ _ hiW, hsW]
  -- the offset of the segment in the row word
  set A := rowWordLetters X ws addr (row.take k') with hA
  set B := segsLetters X.letterOf P ((portSegsW (fun e => segPairs (segsAt (addr e))) row[k']).take i) with hB
  set C := segsLetters X.letterOf P ((portSegsW (fun e => segPairs (segsAt (addr e))) row[k']).drop (i + 1)) with hC
  set D := rowWordLetters X ws addr (row.drop (k' + 1)) with hD
  have hSL : segLetters X.letterOf P (s.1, s.2.1) = (decoWordAt P s.1 s.2.1).map fun d => X.letterOf d.1 := by
    simp [segLetters, List.map_map, Function.comp_def]
  have hportK : portWordLetters X ws addr row[k'] = B ++ (segLetters X.letterOf P (s.1, s.2.1) ++ C) := by
    rw [← hseg _ (List.getElem_mem hk), segsLetters_split X P _ hiW, hsW]
  have hrowW : rowWordLetters X ws addr row = A ++ (B ++ (segLetters X.letterOf P (s.1, s.2.1) ++ (C ++ D))) := by
    rw [rowWordLetters_split X ws addr row hk, hportK]
    simp only [List.append_assoc]
    rfl
  -- the run lift
  have hrun : runLift T X ws P (fun e => segPairs (segsAt (addr e))) addr row ρ k' i =
      leftLift T.σ (segLetters X.letterOf P (s.1, s.2.1) ++ (C ++ D)) ρ := by
    rw [runLift_eq_drop T X ws P _ addr row hk (hseg _ (List.getElem_mem hk)), hportK, List.drop_left]
    simp only [List.append_assoc]
    rfl
  -- the marks of the leaving letters
  have hLs : row.flatMap (portSegsAt segsAt addr) = (row.take k').flatMap (portSegsAt segsAt addr) ++
      ((portSegsAt segsAt addr row[k']).take i ++ s :: (portSegsAt segsAt addr row[k']).drop (i + 1) ++
        (row.drop (k' + 1)).flatMap (portSegsAt segsAt addr)) := by
    conv_lhs => rw [← List.take_append_drop k' row, List.drop_eq_getElem_cons hk]
    rw [List.flatMap_append, List.flatMap_cons, hs, ← List.drop_eq_getElem_cons hi, List.take_append_drop]
  have hsumA : (((row.take k').flatMap (portSegsAt segsAt addr)).map fun s => P.len s.1).sum = A.length :=
    sum_len_flatMap X ws P addr segsAt (row.take k') fun q hq => hseg q (List.mem_of_mem_take hq)
  have hsumB : (((portSegsAt segsAt addr row[k']).take i).map fun s => P.len s.1).sum = B.length := by
    rw [hB, length_segsLetters_take]
  rw [hsegW]
  refine typesPort_of_startsAt T X.letterOf st tw hmate hdual P hP s.1 s.2.1 _ ?_
  intro t ht
  -- the mark of the letter `t`
  have hmark : (((decoWordAt P s.1 s.2.1)[t]).2.1, 1 + (A.length + B.length) + t) ∈
      couponMarks P 1 (row.flatMap (portSegsAt segsAt addr)) := by
    rw [hLs, couponMarks_append, List.append_assoc, couponMarks_append, hsumA, hsumB]
    refine List.mem_append_right _ (List.mem_append_right _ ?_)
    rw [show 1 + A.length + B.length = 1 + (A.length + B.length) by omega]
    exact mem_couponMarks_seg P _ s _ hleave ht
  -- the variable of the letter `t` reads it at its place
  have hg : A.length + B.length + t < (R₀.signature.output k).length := by
    rw [hout, hrowW]
    simp only [List.length_append]
    have : t < (segLetters X.letterOf P (s.1, s.2.1)).length := by rw [hSL, List.length_map]; exact ht
    omega
  have hvar : (varLifts T X ws (withReads letter endOf e0 addr row pieces (occExpr k)) ρ)[1 + (A.length + B.length)
      + t]? = some (some (R₀.signature.output k)[A.length + B.length + t],
        leftLift T.σ ((R₀.signature.output k).drop (A.length + B.length + t)) ρ) := by
    rw [getElem?_varLifts_withReads T X ws e0 addr letter endOf row pieces (occExpr k) ρ, Nat.add_assoc]
    · exact varLifts_occExpr_output T X ws k hin ρ _ hg
    · rw [length_varLifts, length_liftVarKinds]
      have hnv : (CExpr.varKinds (occExpr (S := R₀.signature) k)).length = 1 + (R₀.signature.output k).length := by
        simp [occExpr, CExpr.varKinds, hin]
        omega
      rw [hnv]
      omega
  have hst := hrd _ (hmk _ hmark) _ _ hvar
  rw [hst]
  -- the place of the letter in the output
  have hlt : t ≤ (segLetters X.letterOf P (s.1, s.2.1)).length := by rw [hSL, List.length_map]; omega
  have hdrop : (R₀.signature.output k).drop (A.length + B.length + t) =
      (segLetters X.letterOf P (s.1, s.2.1)).drop t ++ (C ++ D) := by
    rw [hout, hrowW, ← List.append_assoc A B, show A.length + B.length + t = (A ++ B).length + t by simp,
      List.drop_length_add_append, List.drop_append_of_le_length hlt]
  have hget : (R₀.signature.output k)[A.length + B.length + t] = X.letterOf ((decoWordAt P s.1 s.2.1)[t]).1 := by
    have ht' : t < (segLetters X.letterOf P (s.1, s.2.1)).length := by rw [hSL, List.length_map]; exact ht
    have h1 := congrArg (fun l => l[0]?) hdrop
    simp only [List.getElem?_drop, Nat.add_zero] at h1
    rw [List.getElem?_eq_getElem hg, List.getElem?_append_left (by rw [List.length_drop]; omega), List.getElem?_drop,
      Nat.add_zero, List.getElem?_eq_getElem ht'] at h1
    rw [Option.some.inj h1]
    simp [hSL]
  rw [hget, hdrop, hrun, hSL, letterLift_leftLift]

end Leaving

/-! ## The coupon nodes -/

section Coupon

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (wp : CExpr R₀.signature → List ℕ) (st : ℕ × ℕ → H × Fin R₀.letters) (tw : ℕ → H) (P : DecoProgram) (e0 : ℕ)
  (addr : ℕ → ℕ) (segsAt : ℕ → List (ℕ × Bool × Bool × ℕ))

/-- **A coupon node is typed** Lemmas 14.34 and 14.37: an occurrence of empty input whose output is the word
of its row, read at its output by its reader layer and with the reads of its strand starts, with the unit as member at
its leaving runs and at the read runs `rdF` of the labels `qL` keeps, and a frame at every other run (the read runs of
the other labels continue their strands); its ports are distinct, the segments of every port spell its word, its read
runs are read and the reads cut the words of their ports. Its leaving runs start their strands at the readers of the
output and its kept read runs at the readers of their starts; its marks are the readers of the output and the
reads of the kept labels. -/
theorem typedSt_coupon (hmate : ∀ x : Letter, T.σ (X.letterOf (dualLetter x)) = (T.σ (X.letterOf x))⁻¹)
    (hdual : ∀ x : Letter,
      RT.letterSort (T.lo (T.σ (X.letterOf x)) (X.letterOf (dualLetter x))) = RT.letterSort (T.lo 1 (X.letterOf x)))
    (hP : P.Plain) (empty : ws.word e0 = []) (k : Fin R₀.signature.coupons) (hin : R₀.signature.input k = [])
    (row : List (ℕ × Bool)) (hnd : row.Nodup) (hout : R₀.signature.output k = rowWordLetters X ws addr row)
    (hseg : ∀ q ∈ row, segsLetters X.letterOf P (portSegsW (fun e => segPairs (segsAt (addr e))) q) =
      portWordLetters X ws addr q)
    (ent rd : ℕ × Bool → List Bool) (hent : ∀ q, ent q = (portSegsAt segsAt addr q).map fun s => !s.2.2.1)
    (letter : ℕ × Bool → Fin R₀.letters) (endOf : ℕ → Bool) (pieces : List (StrandStart × (ℕ × ℕ × ℕ)))
    (hrr : ReadRunsRead P segsAt addr ws endOf ent rd pieces row)
    (hpieces : ∀ s ∈ pieces, readPort endOf s ∈ row → ReadCut X ws addr letter endOf s)
    (qL : ℕ × ℕ → Bool) (rdF : ℕ × Bool → List Bool)
    (hrdF : ∀ k' i (hk : k' < row.length) (hi : i < (portSegsAt segsAt addr row[k']).length),
      (rdF row[k']).getD i false = true → (rd row[k']).getD i false = true ∧
        ∀ t, decoWordAt P ((portSegsAt segsAt addr row[k'])[i]).1 ((portSegsAt segsAt addr row[k'])[i]).2.1 = [t] →
          qL t.2.1 = true)
    (mss : List (List AccTerm)) (fr : ℕ → ℕ → ℕ)
    (hlen : List.Forall₂ (fun q m => m.length = (portSegsAt segsAt addr q).length) row mss)
    (hmem : ∀ k' i (hk : k' < row.length) (hi : i < (portSegsAt segsAt addr row[k']).length),
      (mss.getD k' []).getD i .one = if ((portSegsAt segsAt addr row[k'])[i]).2.2.1 then .one
        else if (rdF row[k']).getD i false then .one else .frame (fr k' i))
    (rr : ℕ × Bool → ℕ → ℕ) (carried : List (AccTerm × (ℕ × ℕ × Bool) × ℕ)) :
    TypedSt T X ws wp st tw P (fun e => segPairs (segsAt (addr e))) addr ent rr row
      (withReads letter endOf e0 addr row pieces (occExpr k), mss, [], carried)
      (couponMarks P 1 (row.flatMap (portSegsAt segsAt addr)) ++
        (readsMarks P endOf row (nVars (occExpr (S := R₀.signature) k)) pieces).filter (fun m => qL m.1), []) := by
  -- the run index, its port and its segment
  have hidx : ∀ {k' i : ℕ}, RunIdx row (withReads letter endOf e0 addr row pieces (occExpr k),
      mss, [], carried) k' i →
      ∃ hk : k' < row.length, i < (portSegsAt segsAt addr row[k']).length := by
    intro k' i h
    refine ⟨h.1, ?_⟩
    have h2 := h.2
    have hl := hlen.get h.1 (by rw [← hlen.length_eq]; exact h.1)
    simp only [List.get_eq_getElem] at hl
    rwa [List.getD_eq_getElem _ _ (by rw [← hlen.length_eq]; exact h.1), hl] at h2
  have hent' : ∀ {k' i : ℕ} (hk : k' < row.length) (hi : i < (portSegsAt segsAt addr row[k']).length),
      RunEnt ent row k' i ↔ ((portSegsAt segsAt addr row[k'])[i]).2.2.1 = false := by
    intro k' i hk hi
    unfold RunEnt
    rw [List.getD_eq_getElem _ _ hk, hent, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]
    simp
  refine typedSt_of_reads T X ws wp st tw P _ addr ent rr row _ _ rfl ?_ ?_ ?_
  · -- the leaving runs carry no frame
    intro k' i h hne
    obtain ⟨hk, hi⟩ := hidx h
    have hs : ((portSegsAt segsAt addr row[k'])[i]).2.2.1 = true := by
      by_contra hc
      exact hne ((hent' hk hi).mpr (by simpa using hc))
    unfold RunFrame
    simp only
    rw [hmem k' i hk hi, ite_eq_left hs]
    simp [frameOf]
  · -- the runs off the frames have the unit as member
    intro k' i h hf leaf fr
    obtain ⟨hk, hi⟩ := hidx h
    simp only
    rw [hmem k' i hk hi]
    unfold RunFrame at hf
    simp only at hf
    rw [hmem k' i hk hi] at hf
    split_ifs at hf ⊢ <;> first | rfl | exact absurd rfl hf
  · -- every run off the frames types its segment at its lift
    intro ρ leaf _ hrd k' i h hf
    obtain ⟨hk, hi⟩ := hidx h
    have hget : row.getD k' (0, false) = row[k'] := List.getD_eq_getElem _ _ hk
    rw [hget]
    by_cases hs : ((portSegsAt segsAt addr row[k'])[i]).2.2.1 = true
    · exact typesPort_couponOut T X ws st tw P e0 addr segsAt hmate hdual hP k hin row hout hseg letter endOf
        pieces _ (fun m hm => List.mem_append_left _ hm) ρ hrd hk hi hs
    · -- an entering run off the frames is a read run
      have hrdF' : (rdF row[k']).getD i false = true := by
        by_contra hc
        unfold RunFrame at hf
        simp only at hf
        rw [hmem k' i hk hi, ite_eq_right hs, ite_eq_right hc] at hf
        exact hf rfl
      obtain ⟨hrdf, hq⟩ := hrdF k' i hk hi hrdF'
      have hnv : (varLifts T X ws (occExpr k) ρ).length = nVars (occExpr (S := R₀.signature) k) := by
        rw [length_varLifts, length_liftVarKinds]
      refine typesPort_readRun T X ws st tw P e0 addr segsAt hmate hdual hP empty letter endOf pieces row hnd
        ent rd hrr hpieces hseg (occExpr k) _ ρ qL
        (fun m hm hqm => by
          rw [hnv] at hm
          exact List.mem_append_right _ (List.mem_filter.mpr ⟨hm, hqm⟩)) hrd hk
        hi ?_ hrdf hq
      have := (hent' hk hi).mpr (by simpa using hs)
      unfold RunEnt at this
      rwa [List.getD_eq_getElem _ _ hk] at this

end Coupon

/-! ## The reads keep the letters and the twist -/

section ReadsLetters

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram) (e0 : ℕ)
  (addr : ℕ → ℕ) (letter : ℕ × Bool → Fin R₀.letters) (endOf : ℕ → Bool) (row : List (ℕ × Bool))

omit [Group H] in
/-- **The reads of a node keep its input letters.** -/
theorem inLettersC_withReads : ∀ (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) (c : CExpr R₀.signature),
    inLettersC X ws (withReads letter endOf e0 addr row pieces c) = inLettersC X ws c
  | [], _ => rfl
  | st :: rest, c => by
      have e : withReads letter endOf e0 addr row (st :: rest) c = withReads letter endOf e0 addr row rest
          (if readPort endOf st ∈ row then
            .comp c (readLayer e0 addr (readPort endOf st) (readPieceOf letter endOf st) row) else c) := rfl
      rw [e, inLettersC_withReads rest]
      split_ifs <;> rfl

omit [Group H] in
/-- **The reads of a node keep its output letters**, the word of its row, when the reads cut the words of their
ports. -/
theorem outLettersC_withReads (he0 : portWordAt ws (e0, false) = []) :
    ∀ (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) (c : CExpr R₀.signature),
      (∀ st ∈ pieces, readPort endOf st ∈ row → ReadCut X ws addr letter endOf st) →
      outLettersC X ws c = rowWordLetters X ws addr row →
      outLettersC X ws (withReads letter endOf e0 addr row pieces c) = rowWordLetters X ws addr row
  | [], _, _, h => h
  | st :: rest, c, hpieces, hout => by
      have e : withReads letter endOf e0 addr row (st :: rest) c = withReads letter endOf e0 addr row rest
          (if readPort endOf st ∈ row then
            .comp c (readLayer e0 addr (readPort endOf st) (readPieceOf letter endOf st) row) else c) := rfl
      rw [e]
      refine outLettersC_withReads he0 rest _ (fun st' hst' => hpieces st' (List.mem_cons_of_mem _ hst')) ?_
      split_ifs with hin
      · obtain ⟨x, hx, hlet, hw⟩ := hpieces st List.mem_cons_self hin
        have hxl : (portWordAt ws (readPorts st.2 (endOf st.2.2.1)).2.1).map X.letterOf =
            [letter (st.2.2.1, endOf st.2.2.1)] := by rw [hx, hlet]; rfl
        show outLettersC X ws (readLayer e0 addr (readPort endOf st) (readPieceOf letter endOf st) row) = _
        rw [outLettersC_readLayer X ws e0 addr (readPort endOf st) (readPieceOf letter endOf st)
          (outLettersC_readPiece X ws _ _ hxl) row, inLettersC_readLayer X ws e0 addr _ _ ?_ row, he0, List.map_nil,
          List.append_nil]
        rw [readPieceOf, inLettersC_readPiece, hx, ← hw]
      · exact hout

/-- A read layer has only identities and its piece. -/
theorem leavesUntwisted_readLayer (q0 : ℕ × Bool) (piece : CExpr R₀.signature) (hp : LeavesUntwisted T X ws piece) :
    ∀ row : List (ℕ × Bool), LeavesUntwisted T X ws (readLayer e0 addr q0 piece row)
  | [] => by simp [readLayer, LeavesUntwisted, inLettersC, outLettersC]
  | q :: row => by
      refine ⟨?_, leavesUntwisted_readLayer q0 piece hp row⟩
      split_ifs
      · exact hp
      · simp [LeavesUntwisted, inLettersC, outLettersC]

/-- **The reads of a node keep its leaves untwisted**: a read layer has only identities and readers. -/
theorem leavesUntwisted_withReads : ∀ (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) (c : CExpr R₀.signature),
    LeavesUntwisted T X ws c → LeavesUntwisted T X ws (withReads letter endOf e0 addr row pieces c)
  | [], _, h => h
  | st :: rest, c, h => by
      have e : withReads letter endOf e0 addr row (st :: rest) c = withReads letter endOf e0 addr row rest
          (if readPort endOf st ∈ row then
            .comp c (readLayer e0 addr (readPort endOf st) (readPieceOf letter endOf st) row) else c) := rfl
      rw [e]
      refine leavesUntwisted_withReads rest _ ?_
      split_ifs
      · refine ⟨h, leavesUntwisted_readLayer T X ws e0 addr _ _ ?_ row⟩
        simp [readPieceOf, readPiece, LeavesUntwisted, inLettersC, outLettersC]
      · exact h

/-- The leaves of a coupon node are untwisted: its selections read their words. -/
theorem leavesUntwisted_occExpr (k : Fin R₀.signature.coupons) :
    LeavesUntwisted T X ws (occExpr (S := R₀.signature) k) := by
  simp [occExpr, LeavesUntwisted, inLettersC, outLettersC]

end ReadsLetters

/-! ## The coupon nodes in order for the typing -/

section CouponOK

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (wp : CExpr R₀.signature → List ℕ) (st : ℕ × ℕ → H × Fin R₀.letters) (tw : ℕ → H) (P : DecoProgram) (e0 : ℕ)
  (addr : ℕ → ℕ) (segsAt : ℕ → List (ℕ × Bool × Bool × ℕ))

/-- **A coupon node is in order for the typing** Lemmas 13.25, 14.34 and 14.37: typed (`typedSt_coupon`), its top
label its twist (its leaves untwisted, its letters composing), its output the word of its row, without oracle values,
one member per segment, the read cups and caps at its ports reading at the lifts before their letters. -/
theorem stOK_coupon (hmate : ∀ x : Letter, T.σ (X.letterOf (dualLetter x)) = (T.σ (X.letterOf x))⁻¹)
    (hdual : ∀ x : Letter,
      RT.letterSort (T.lo (T.σ (X.letterOf x)) (X.letterOf (dualLetter x))) = RT.letterSort (T.lo 1 (X.letterOf x)))
    (hP : P.Plain) (empty : ws.word e0 = []) (k : Fin R₀.signature.coupons) (hin : R₀.signature.input k = [])
    (row : List (ℕ × Bool)) (hnd : row.Nodup) (hout : R₀.signature.output k = rowWordLetters X ws addr row)
    (hseg : ∀ q ∈ row, segsLetters X.letterOf P (portSegsW (fun e => segPairs (segsAt (addr e))) q) =
      portWordLetters X ws addr q)
    (ent rd : ℕ × Bool → List Bool) (hent : ∀ q, ent q = (portSegsAt segsAt addr q).map fun s => !s.2.2.1)
    (letter : ℕ × Bool → Fin R₀.letters) (endOf : ℕ → Bool) (pieces : List (StrandStart × (ℕ × ℕ × ℕ)))
    (hrr : ReadRunsRead P segsAt addr ws endOf ent rd pieces row)
    (hpieces : ∀ s ∈ pieces, readPort endOf s ∈ row → ReadCut X ws addr letter endOf s)
    (qL : ℕ × ℕ → Bool) (rdF : ℕ × Bool → List Bool)
    (hrdF : ∀ k' i (hk : k' < row.length) (hi : i < (portSegsAt segsAt addr row[k']).length),
      (rdF row[k']).getD i false = true → (rd row[k']).getD i false = true ∧
        ∀ t, decoWordAt P ((portSegsAt segsAt addr row[k'])[i]).1 ((portSegsAt segsAt addr row[k'])[i]).2.1 = [t] →
          qL t.2.1 = true)
    (mss : List (List AccTerm)) (fr : ℕ → ℕ → ℕ)
    (hlen : List.Forall₂ (fun q m => m.length = (portSegsAt segsAt addr q).length) row mss)
    (hmem : ∀ k' i (hk : k' < row.length) (hi : i < (portSegsAt segsAt addr row[k']).length),
      (mss.getD k' []).getD i .one = if ((portSegsAt segsAt addr row[k'])[i]).2.2.1 then .one
        else if (rdF row[k']).getD i false then .one else .frame (fr k' i))
    (hslots : ∀ q ∈ row, SlotsAt T X ws wp (portAt addr q))
    (rr : ℕ × Bool → ℕ → ℕ) (carried : List (AccTerm × (ℕ × ℕ × Bool) × ℕ)) :
    StOK T X ws wp st tw P (fun e => segPairs (segsAt (addr e))) addr ent rr
      (row, ((withReads letter endOf e0 addr row pieces (occExpr k), mss, [], carried),
        (couponMarks P 1 (row.flatMap (portSegsAt segsAt addr)) ++
          (readsMarks P endOf row (nVars (occExpr (S := R₀.signature) k)) pieces).filter (fun m => qL m.1), []))) := by
  have he0 : portWordAt ws (e0, false) = [] := by simp [portWordAt, empty]
  have hout' : outLettersC X ws (withReads letter endOf e0 addr row pieces (occExpr k)) =
      rowWordLetters X ws addr row :=
    outLettersC_withReads X ws e0 addr letter endOf row he0 pieces _ hpieces (by simp [occExpr, outLettersC, hout])
  refine ⟨typedSt_coupon T X ws wp st tw P e0 addr segsAt hmate hdual hP empty k hin row hnd hout hseg ent rd hent
    letter endOf pieces hrr hpieces qL rdF hrdF mss fr hlen hmem rr carried, ?_, hout', ?_, ?_, hslots, ?_⟩
  · refine twistOK_of_letters T X ws addr hout' ?_ ?_ ?_
    · rw [inLettersC_withReads]
      simp [occExpr, inLettersC, hin]
    · refine letTyped_withReads X ws letter endOf e0 addr row he0 pieces _ hpieces
        (by simp [occExpr, outLettersC, hout, rowWordLetters]) ?_
      simp [occExpr, LetTyped, outLettersC, inLettersC]
    · exact leavesUntwisted_withReads T X ws e0 addr letter endOf row pieces _ (leavesUntwisted_occExpr T X ws k)
  · exact ⟨List.nodup_nil, fun t ht => by simp at ht⟩
  · refine hlen.imp fun {q m} h => ?_
    rw [h]
    simp only [segPairs, List.length_map]
    unfold portSegsAt
    split_ifs <;> simp [dualSegs]
  · intro t ht
    simp at ht

end CouponOK

end SymPlGH.Record.Direct
