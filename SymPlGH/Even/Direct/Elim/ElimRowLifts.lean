module

public import SymPlGH.Even.Direct.Elim.ElimReads
public import SymPlGH.Even.Direct.NodeTurnsData

/-!
# The lifts of the letters of a row

Lemma 13.25 (a word read at the right lift `ρ` has its letters at the left lifts of the rest of the
word from each letter).

When the segments of every port of a row spell the word of the port, the run `i` of the port `k`, read at the right
lift `ρ`, sits at the left lift of the rest of the row from the letters before it (`runLift_eq_drop`), and the letter
`t` of a run at the left lift of the rest of the row from that letter (`letterLift_leftLift`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

section RowLifts

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram) (P : DecoProgram)
  (segs : ℕ → List (ℕ × Bool)) (addr : ℕ → ℕ)

/-- **The run lift is the left lift of the rest of the row from the run** Lemma 13.25, when the segments of the port
spell its word: the run `i` of the port `k` sits at the left lift of the word of the port after the letters of the runs
before it, followed by the words of the later ports. -/
theorem runLift_eq_drop (row : List (ℕ × Bool)) {k : ℕ} (hk : k < row.length)
    (hseg : segsLetters X.letterOf P (portSegsW segs row[k]) = portWordLetters X ws addr row[k]) (i : ℕ) (ρ : H) :
    runLift T X ws P segs addr row ρ k i = leftLift T.σ
      ((portWordLetters X ws addr row[k]).drop (segsLetters X.letterOf P ((portSegsW segs row[k]).take i)).length ++
        rowWordLetters X ws addr (row.drop (k + 1))) ρ := by
  have hrow : row.drop k = row[k] :: row.drop (k + 1) := List.drop_eq_getElem_cons hk
  have hget : row.getD k (0, false) = row[k] := List.getD_eq_getElem _ _ hk
  have hsplit : portWordLetters X ws addr row[k] =
      segsLetters X.letterOf P ((portSegsW segs row[k]).take i) ++
        segsLetters X.letterOf P ((portSegsW segs row[k]).drop i) := by
    rw [← hseg, ← segsLetters_append, List.take_append_drop]
  unfold runLift rowPortLift
  rw [hget, hrow, rowWordLetters_cons, hsplit, List.drop_left, List.append_assoc, wordPerm_mul_leftLift_append]

variable (lo : Letter → Fin R₀.letters) in
/-- **The letter `t` of a word read at the left lift of the word and a rest sits at the left lift of the rest of the
word from it.** -/
theorem letterLift_leftLift (d : DecoWord) (W : List (Fin R₀.letters)) (t : ℕ) (ρ : H) :
    letterLift T lo d t (leftLift T.σ ((d.map fun e => lo e.1) ++ W) ρ) =
      leftLift T.σ ((d.map fun e => lo e.1).drop t ++ W) ρ := by
  unfold letterLift
  conv_lhs => rw [← List.take_append_drop t (d.map fun e => lo e.1), List.append_assoc]
  rw [List.map_take, wordPerm_mul_leftLift_append]

omit [Group H] in
/-- **The letters of the runs before a run are as many as their lengths.** -/
theorem length_segsLetters_take (segsAt : ℕ → List (ℕ × Bool × Bool × ℕ)) (q : ℕ × Bool) (i : ℕ) :
    (segsLetters X.letterOf P ((portSegsW (fun e => segPairs (segsAt (addr e))) q).take i)).length =
      (((portSegsAt segsAt addr q).take i).map fun s => P.len s.1).sum := by
  rw [portSegsW_segPairs, segPairs, ← List.map_take]
  generalize (portSegsAt segsAt addr q).take i = l
  induction l with
  | nil => rfl
  | cons s l ih =>
      simp only [List.map_cons, segsLetters_cons, List.length_append, ih, List.sum_cons]
      simp [segLetters]

end RowLifts

/-! ## The read runs -/

section ReadRuns

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (st : ℕ × ℕ → H × Fin R₀.letters) (tw : ℕ → H) (P : DecoProgram) (e0 : ℕ) (addr : ℕ → ℕ)
  (segsAt : ℕ → List (ℕ × Bool × Bool × ℕ))

/-- **A read run is typed at its lift** Lemma 14.37: an entering run read by a strand start of the
row, at its place in the word of its port, is one letter, the start reader of its label being the reader of the start
at the left lift of the rest of the row from that letter; the marks need only hold the reads of the labels `qL` keeps,
the label of the run among them. -/
theorem typesPort_readRun (hmate : ∀ x : Letter, T.σ (X.letterOf (dualLetter x)) = (T.σ (X.letterOf x))⁻¹)
    (hdual : ∀ x : Letter,
      RT.letterSort (T.lo (T.σ (X.letterOf x)) (X.letterOf (dualLetter x))) = RT.letterSort (T.lo 1 (X.letterOf x)))
    (hP : P.Plain) (empty : ws.word e0 = []) (letter : ℕ × Bool → Fin R₀.letters) (endOf : ℕ → Bool)
    (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) (row : List (ℕ × Bool)) (hnd : row.Nodup)
    (ent rd : ℕ × Bool → List Bool) (hrr : ReadRunsRead P segsAt addr ws endOf ent rd pieces row)
    (hpieces : ∀ s ∈ pieces, readPort endOf s ∈ row → ReadCut X ws addr letter endOf s)
    (hseg : ∀ q ∈ row, segsLetters X.letterOf P (portSegsW (fun e => segPairs (segsAt (addr e))) q) =
      portWordLetters X ws addr q)
    (c : CExpr R₀.signature) (mk : StartMarks) (ρ : H) (qL : ℕ × ℕ → Bool)
    (hmk : ∀ m ∈ readsMarks P endOf row (varLifts T X ws c ρ).length pieces, qL m.1 = true → m ∈ mk.1)
    (hrd : ReadsAt T X ws st mk (withReads letter endOf e0 addr row pieces c) ρ)
    {k i : ℕ} (hk : k < row.length) (hi : i < (portSegsAt segsAt addr row[k]).length)
    (hent : (ent row[k]).getD i false = true) (hrdf : (rd row[k]).getD i false = true)
    (hq : ∀ t, decoWordAt P ((portSegsAt segsAt addr row[k])[i]).1 ((portSegsAt segsAt addr row[k])[i]).2.1 = [t] →
      qL t.2.1 = true) :
    TypesPort T X.letterOf st tw P ((portSegsW (fun e => segPairs (segsAt (addr e))) row[k]).getD i (0, false))
      (runLift T X ws P (fun e => segPairs (segsAt (addr e))) addr row ρ k i) := by
  obtain ⟨stp, hstp, hport, hlen, t, ht, -, hlab⟩ := hrr row[k] (List.getElem_mem hk) i hi hent hrdf
  have hin : readPort endOf stp ∈ row := by rw [hport]; exact List.getElem_mem hk
  obtain ⟨x, -, ha, hW⟩ := hpieces stp hstp hin
  obtain ⟨v, hv, hlook⟩ := readsMarks_varLifts T X ws e0 addr letter endOf row P empty hnd ρ pieces c stp hstp hin
  have hrow : row = row.take k ++ readPort endOf stp :: row.drop (k + 1) := by
    rw [hport, ← List.drop_eq_getElem_cons hk, List.take_append_drop]
  have hst := hrd _ (hmk _ hv (by rw [← hlab]; exact hq t ht)) _ _ (hlook _ _ hrow)
  rw [← hlab] at hst
  -- the segment of the run
  set s := (portSegsAt segsAt addr row[k])[i] with hs
  have hsegW : (portSegsW (fun e => segPairs (segsAt (addr e))) row[k]).getD i (0, false) = (s.1, s.2.1) := by
    rw [portSegsW_segPairs, segPairs, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]
  -- the letters of the port around the run
  set W₁ := (portWordAt ws (readPorts stp.2 (endOf stp.2.2.1)).1).map X.letterOf with hW₁
  set W₂ := (portWordAt ws (readPorts stp.2 (endOf stp.2.2.1)).2.2).map X.letterOf with hW₂
  have hport' : portWordLetters X ws addr row[k] = W₁ ++ letter (stp.2.2.1, endOf stp.2.2.1) :: W₂ := by
    unfold portWordLetters
    rw [← hport, ← hW, ha]
    simp [W₁, W₂]
  have hA : (segsLetters X.letterOf P ((portSegsW (fun e => segPairs (segsAt (addr e))) row[k]).take i)).length =
      W₁.length := by
    rw [length_segsLetters_take, ← hlen, hW₁, List.length_map]
  -- the run lift is the lift of the reader
  have hlift : runLift T X ws P (fun e => segPairs (segsAt (addr e))) addr row ρ k i =
      leftLift T.σ (letter (stp.2.2.1, endOf stp.2.2.1) :: (W₂ ++ rowWordLetters X ws addr (row.drop (k + 1)))) ρ := by
    rw [runLift_eq_drop T X ws P _ addr row hk (hseg _ (List.getElem_mem hk)), hA, hport', List.drop_left]
    rfl
  -- the letter of the run is the letter read
  have hletter : X.letterOf t.1 = letter (stp.2.2.1, endOf stp.2.2.1) := by
    have h1 := hseg _ (List.getElem_mem hk)
    rw [hport'] at h1
    have hsplit : portSegsW (fun e => segPairs (segsAt (addr e))) row[k] =
        (portSegsW (fun e => segPairs (segsAt (addr e))) row[k]).take i ++ (s.1, s.2.1) ::
          (portSegsW (fun e => segPairs (segsAt (addr e))) row[k]).drop (i + 1) := by
      rw [← hsegW, List.getD_eq_getElem _ _ (by rw [portSegsW_segPairs, segPairs, List.length_map]; exact hi),
        ← List.drop_eq_getElem_cons, List.take_append_drop]
    rw [hsplit, segsLetters_append, segsLetters_cons] at h1
    have h2 : segLetters X.letterOf P (s.1, s.2.1) = [X.letterOf t.1] := by
      simp [segLetters, ht]
    rw [h2] at h1
    have h3 := congrArg (fun l => l[W₁.length]?) h1
    simp only [List.getElem?_append_right (le_of_eq hA), hA, Nat.sub_self, List.cons_append,
      List.getElem?_cons_zero, List.getElem?_append_right (le_refl _)] at h3
    exact Option.some.inj h3
  rw [hsegW]
  refine typesPort_of_startsAt T X.letterOf st tw hmate hdual P hP s.1 s.2.1 _ ?_
  intro t' ht'
  have h0 : t' = 0 := by
    have := ht'
    rw [ht] at this
    simpa using this
  subst h0
  have e0 : (decoWordAt P s.1 s.2.1)[0]'ht' = t := by
    rw [List.getElem_of_eq ht ht']
    rfl
  rw [e0]
  simp only [letterLift, List.take_zero, List.map_nil, wordPerm_nil, one_mul]
  rw [hst, hlift, hletter]

end ReadRuns

end SymPlGH.Record.Direct
