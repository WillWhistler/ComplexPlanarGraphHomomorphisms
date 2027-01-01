module

public import SymPlGH.Even.Direct.Elim.ElimOwnerWalk
public import SymPlGH.Even.Direct.Elim.ElimCoupon

/-!
# The runs of an owner from its typed strands

Lemmas 14.34 and 14.37, at the typed datum (Lemma 14.37).

The target of an owner recipe is the word of the row of the owner, its segments the segments of the ports by address,
orientation and direction. A run of a port of the owner, read at the lift before it (`runLift`), is the place of the
target of its letters: the place of a letter of the row word sits at the lift of the run when the segments of the ports
spell their words letter by letter (`placeLift_row_run`). So a run of the owner is typed by a value exactly when the
target end of its letter is typed by it (`segTyped_iff_endTyped`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

section Runs

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram) (P : DecoProgram)
  (addr : ℕ → ℕ) (segsAt : ℕ → List (ℕ × Bool × Bool × ℕ))

/-- **The place of the first letter of a run in the word of the row sits at the lift of the run** Lemma 13.25,
when the segments of its port spell the word of the port. -/
theorem placeLift_row_run (row : List (ℕ × Bool)) {k : ℕ} (hk : k < row.length)
    (hseg : segsLetters X.letterOf P (portSegsW (fun e => segPairs (segsAt (addr e))) row[k]) =
      portWordLetters X ws addr row[k]) (i : ℕ) (ρ : H) :
    placeLift T.σ (rowWordLetters X ws addr row) ρ ((rowWordLetters X ws addr (row.take k)).length +
        (segsLetters X.letterOf P ((portSegsW (fun e => segPairs (segsAt (addr e))) row[k]).take i)).length) =
      runLift T X ws P (fun e => segPairs (segsAt (addr e))) addr row ρ k i := by
  rw [runLift_eq_drop T X ws P _ addr row hk hseg i ρ]
  have hsplit : portWordLetters X ws addr row[k] =
      segsLetters X.letterOf P ((portSegsW (fun e => segPairs (segsAt (addr e))) row[k]).take i) ++
        segsLetters X.letterOf P ((portSegsW (fun e => segPairs (segsAt (addr e))) row[k]).drop i) := by
    rw [← hseg, ← segsLetters_append, List.take_append_drop]
  rw [rowWordLetters_split X ws addr row hk, hsplit, List.drop_left]
  unfold placeLift
  generalize rowWordLetters X ws addr (row.take k) = A
  generalize segsLetters X.letterOf P ((portSegsW (fun e => segPairs (segsAt (addr e))) row[k]).take i) = B
  generalize segsLetters X.letterOf P ((portSegsW (fun e => segPairs (segsAt (addr e))) row[k]).drop i) = C
  generalize rowWordLetters X ws addr (row.drop (k + 1)) = D
  have e : A ++ (B ++ C ++ D) = (A ++ B) ++ (C ++ D) := by simp [List.append_assoc]
  rw [e, show A.length + B.length = (A ++ B).length by simp, List.take_left' rfl, wordPerm_mul_leftLift_append]

omit [Group H] in
/-- Segments of one letter each have as many letters as there are segments. -/
theorem sum_len_one (l : List (ℕ × Bool × Bool × ℕ)) (h : ∀ s ∈ l, P.len s.1 = 1) :
    (l.map fun s => P.len s.1).sum = l.length := by
  induction l with
  | nil => rfl
  | cons s l ih =>
      rw [List.map_cons, List.sum_cons, h s List.mem_cons_self, ih fun s' hs' => h s' (List.mem_cons_of_mem _ hs'),
        List.length_cons]
      omega

omit [Group H] in
/-- The segments of a list of ports of one letter each are as many as the letters of the row. -/
theorem length_flatMap_portSegs (r : List (ℕ × Bool))
    (hspell : ∀ q ∈ r, segsLetters X.letterOf P (portSegsW (fun e => segPairs (segsAt (addr e))) q) =
      portWordLetters X ws addr q)
    (hone : ∀ q ∈ r, ∀ s ∈ portSegsAt segsAt addr q, P.len s.1 = 1) :
    (r.flatMap (portSegsAt segsAt addr)).length = (rowWordLetters X ws addr r).length := by
  rw [← sum_len_flatMap X ws P addr segsAt r hspell, sum_len_one P]
  intro s hs
  obtain ⟨q, hq, hs'⟩ := List.mem_flatMap.mp hs
  exact hone q hq s hs'

omit [Group H] in
/-- The letters of the runs before a run of one letter each are as many as the runs. -/
theorem length_segsLetters_take_one (q : ℕ × Bool) (hone : ∀ s ∈ portSegsAt segsAt addr q, P.len s.1 = 1) {i : ℕ}
    (hi : i ≤ (portSegsAt segsAt addr q).length) :
    (segsLetters X.letterOf P ((portSegsW (fun e => segPairs (segsAt (addr e))) q).take i)).length = i := by
  rw [length_segsLetters_take X P addr segsAt q i,
    sum_len_one P _ fun s hs => hone s (List.mem_of_mem_take hs), List.length_take]
  omega

omit [Group H] in
/-- The run `i` of the port `k` of a row is the run after the runs of the ports before it in the runs of the row. -/
theorem getD_flatMap_run {α : Type} (f : ℕ × Bool → List α) (d : α) (row : List (ℕ × Bool)) {k i : ℕ}
    (hk : k < row.length) (hi : i < (f row[k]).length) :
    (row.flatMap f).getD (((row.take k).flatMap f).length + i) d = (f row[k]).getD i d := by
  have hsplit : row.flatMap f = (row.take k).flatMap f ++ (f row[k] ++ (row.drop (k + 1)).flatMap f) := by
    conv_lhs => rw [← List.take_append_drop k row, List.drop_eq_getElem_cons hk, List.flatMap_append,
      List.flatMap_cons]
  rw [hsplit, getD_append_length_add, List.getD_append _ _ _ _ hi]

variable (NT : NodeTables R₀.signature) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (st : ℕ × ℕ → H × Fin R₀.letters) (tw : ℕ → H) (segs : ℕ → List (ℕ × Bool × Bool × ℕ))

/-- **A run of an owner is typed by a value exactly when the target end of its letter is** Lemma 14.37: the
target of the recipe is the word of the row with the segments of the ports, one letter each, and the target end of a
letter sits at the lift of its run. -/
theorem segTyped_iff_endTyped (ws0 : WordProgram) {r : Recipe} (hnd : r.addresses.Nodup)
    (hlen : ∀ a ∈ r.addresses, (ws.word (ra a)).length = (ws0.word a).length)
    (hsegR : ∀ a ∈ r.addresses, (segs (ra a)).length = (ws0.word a).length) (hw : RecipeWordsC X ws NT ra cutsAt r)
    (row : List (ℕ × Bool)) (hout : outLettersC X ws (recipeC NT ws ra cutsAt r) = rowWordLetters X ws addr row)
    (hkeys : (r.segTgt segs ra).map segKey = (row.flatMap (portSegsAt segsAt addr)).map segKey)
    (hspell : ∀ q ∈ row, segsLetters X.letterOf P (portSegsW (fun e => segPairs (segsAt (addr e))) q) =
      portWordLetters X ws addr q)
    (hone : ∀ q ∈ row, ∀ s ∈ portSegsAt segsAt addr q, P.len s.1 = 1) {k i : ℕ} (hk : k < row.length)
    (hi : i < (portSegsAt segsAt addr row[k]).length) (ρ v : H) :
    EndTyped T X ws NT ra cutsAt st tw P segs r ρ v
        ((Expr.tgtEnds ws0 r).getD (((row.take k).flatMap (portSegsAt segsAt addr)).length + i) ((0, 0), false)) ↔
      SegTyped T X.letterOf st tw P (portSegsW (fun e => segPairs (segsAt (addr e))) row[k])
        (rowPortLift T X ws addr row ρ k) i v := by
  set K := ((row.take k).flatMap (portSegsAt segsAt addr)).length + i with hK
  have hmemk := List.getElem_mem hk
  -- the place of the run in the target
  have hKL : K = (rowWordLetters X ws addr (row.take k)).length +
      (segsLetters X.letterOf P ((portSegsW (fun e => segPairs (segsAt (addr e))) row[k]).take i)).length := by
    rw [hK, length_flatMap_portSegs X ws P addr segsAt (row.take k) (fun q hq => hspell q (List.mem_of_mem_take hq))
      (fun q hq => hone q (List.mem_of_mem_take hq)), length_segsLetters_take_one X P addr segsAt row[k]
      (hone _ hmemk) hi.le]
  have hKlt : K < (Expr.tgtPos ws0 r).length := by
    rw [← length_outLettersC_recipeC ws0 r hlen hw, hout, ← length_flatMap_portSegs X ws P addr segsAt row hspell hone,
      hK]
    have hsplit : row.flatMap (portSegsAt segsAt addr) = (row.take k).flatMap (portSegsAt segsAt addr) ++
        (portSegsAt segsAt addr row[k] ++ (row.drop (k + 1)).flatMap (portSegsAt segsAt addr)) := by
      conv_lhs => rw [← List.take_append_drop k row, List.drop_eq_getElem_cons hk, List.flatMap_append,
        List.flatMap_cons]
    rw [hsplit]
    simp only [List.length_append]
    omega
  -- the lift
  have hlift : endLift T X ws NT ra cutsAt r ρ ((Expr.tgtEnds ws0 r).getD K ((0, 0), false)) =
      runLift T X ws P (fun e => segPairs (segsAt (addr e))) addr row ρ k i := by
    rw [endLift_tgtEnds T ws0 r hnd hlen hw ρ K hKlt, hout, hKL,
      placeLift_row_run T X ws P addr segsAt row hk (hspell _ hmemk) i ρ]
  -- the port
  have hport : endPort ra segs r ((Expr.tgtEnds ws0 r).getD K ((0, 0), false)) =
      (portSegsW (fun e => segPairs (segsAt (addr e))) row[k]).getD i (0, false) := by
    rw [endPort_tgtEnds ra segs ws0 r hnd hsegR K hKlt]
    have hlS : (r.segTgt segs ra).length = (row.flatMap (portSegsAt segsAt addr)).length := by
      simpa using congrArg List.length hkeys
    have hKS : K < (r.segTgt segs ra).length := by
      rw [length_segTgt_eq ra segs ws0 r hsegR]; exact hKlt
    have h := congrArg (fun l => l[K]?) hkeys
    simp only [List.getElem?_map, List.getElem?_eq_getElem hKS, List.getElem?_eq_getElem (hlS ▸ hKS),
      Option.map_some, Option.some.injEq, segKey, Prod.mk.injEq] at h
    have hflat := getD_flatMap_run (portSegsAt segsAt addr) (0, false, false, 0) row hk hi
    rw [← hK, List.getD_eq_getElem _ _ (hlS ▸ hKS)] at hflat
    rw [List.getD_eq_getElem _ _ hKS, h.1, h.2.1, hflat, portSegsW_segPairs, segPairs]
    simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi]
  unfold EndTyped SegTyped
  rw [hport, hlift, runLift, List.getD_eq_getElem _ _ hk, mul_assoc]

end Runs

end SymPlGH.Record.Direct
