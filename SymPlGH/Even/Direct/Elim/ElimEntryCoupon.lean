module

public import SymPlGH.Even.Direct.Elim.ElimEntryRuns
public import SymPlGH.Even.Direct.NodeRunFlow
public import SymPlGH.Even.Direct.Route.RouteDomainProgram

/-!
# The output layer of a coupon node read at its runs

Lemmas 13.25, 14.34 and 14.37.

A coupon node that is an occurrence of empty input carries, at the variable `1 + j`, the letter `j` of the word of its
row, read by the reader of the output layer of its occurrence (`carriedAt` over the segments of its ports). The offset
of that reader is the left lift of the letters of the row from `j` on (`liftOffsets_occExpr`, `selectOffsets_drop`),
which is the running lift of the run of the segment of the letter (`runLift_eq_leftLift_drop`). So every entry of the
output layer is read at a run (`entryAtRun_coupon`): its member is the member of the segment of its letter, the
segment of its letter is the segment of the run, and when that segment is one letter its variable reads that letter at
the running lift.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The decorated letters of segment lists -/

section Refs

variable {L : ExactFieldPresentation} {R : RecordDatum L} (P : DecoProgram)

/-- The default segment. -/
abbrev seg₀ : ℕ × Bool × Bool × ℕ := (0, false, false, 0)

/-- **The decorated letter `j` of a segment list** is a letter `idx` of a segment `g`, `j` the letters before. -/
theorem letterRefs_get : ∀ (l : List (ℕ × Bool × Bool × ℕ)) (ms : List AccTerm), l.length = ms.length →
    ∀ j (hj : j < (letterRefs P l ms).length), ∃ g < l.length, ∃ idx < P.len (l.getD g seg₀).1,
      j = ((l.take g).map fun s => P.len s.1).sum + idx ∧
      (letterRefs P l ms)[j] = (ms.getD g .one, ((l.getD g seg₀).1, idx, (l.getD g seg₀).2.1))
  | [], [], _, j, hj => by simp [letterRefs] at hj
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h
  | s :: l, m :: ms, h, j, hj => by
      have hA : ((List.range (P.len s.1)).map fun i => (m, (s.1, i, s.2.1))).length = P.len s.1 := by simp
      have hsplit : letterRefs P (s :: l) (m :: ms) =
          ((List.range (P.len s.1)).map fun i => (m, (s.1, i, s.2.1))) ++ letterRefs P l ms := by
        simp [letterRefs, List.zipWith_cons_cons, List.flatten_cons]
      by_cases hjs : j < P.len s.1
      · refine ⟨0, by simp, j, by simpa using hjs, by simp, ?_⟩
        simp only [hsplit, List.getD_cons_zero]
        rw [List.getElem_append_left (by rw [hA]; exact hjs)]
        simp
      · have hj' : j - P.len s.1 < (letterRefs P l ms).length := by
          have := hj
          rw [hsplit, List.length_append, hA] at this
          omega
        obtain ⟨g, hg, idx, hidx, hjeq, hget⟩ := letterRefs_get l ms (by simpa using h) (j - P.len s.1) hj'
        refine ⟨g + 1, by simpa using hg, idx, by simpa using hidx, ?_, ?_⟩
        · simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
          omega
        · simp only [hsplit, List.getD_cons_succ]
          rw [List.getElem_append_right (by rw [hA]; omega)]
          simp only [hA]
          exact hget

/-- **An entry of `carriedAt`** is the member of a segment `g` at a letter `idx` of the segment, its variable the
base after the letters before. -/
theorem mem_carriedAt (base : ℕ) (l : List (ℕ × Bool × Bool × ℕ)) (ms : List AccTerm) (hl : l.length = ms.length)
    {e : AccTerm × (ℕ × ℕ × Bool) × ℕ} (he : e ∈ carriedAt P base l ms) :
    ∃ g < l.length, ∃ idx < P.len (l.getD g seg₀).1,
      e = (ms.getD g .one, ((l.getD g seg₀).1, idx, (l.getD g seg₀).2.1),
        base + (((l.take g).map fun s => P.len s.1).sum + idx)) := by
  rw [carriedAt, List.mem_mapIdx] at he
  obtain ⟨j, hj, rfl⟩ := he
  obtain ⟨g, hg, idx, hidx, hjeq, hget⟩ := letterRefs_get P l ms hl j hj
  refine ⟨g, hg, idx, hidx, ?_⟩
  rw [hget, hjeq]

/-- The pair segment at an index of a segment list. -/
theorem segPairs_getD_seg₀ (l : List (ℕ × Bool × Bool × ℕ)) (i : ℕ) :
    (segPairs l).getD i (0, false) = ((l.getD i seg₀).1, (l.getD i seg₀).2.1) := by
  simp only [segPairs, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? <;> rfl

/-- The letters of a segment list number the lengths of the words of its segments. -/
theorem sum_len_eq_segsLetters (lo : Letter → Fin R.letters) :
    ∀ l : List (ℕ × Bool × Bool × ℕ), ((l.map fun s => P.len s.1).sum) = (segsLetters lo P (segPairs l)).length
  | [] => rfl
  | s :: l => by
      simp only [List.map_cons, List.sum_cons, segPairs, segsLetters, List.flatMap_cons, List.length_append]
      have := sum_len_eq_segsLetters lo l
      simp only [segPairs, segsLetters] at this
      rw [this]
      simp

end Refs

/-! ## The segments of a row -/

section Row

variable {β : Type} (pS : ℕ × Bool → List β)

/-- **A segment of the segments of a row** is a segment `i'` of a port `k`. -/
theorem row_seg_get (d : β) : ∀ (row : List (ℕ × Bool)) (mss : List (List AccTerm)),
    List.Forall₂ (fun q ms => ms.length = (pS q).length) row mss →
    ∀ g < (row.flatMap pS).length, ∃ k < row.length, ∃ i' < (pS (row.getD k (0, false))).length,
      (row.flatMap pS).take g = (row.take k).flatMap pS ++ (pS (row.getD k (0, false))).take i' ∧
      (row.flatMap pS).getD g d = (pS (row.getD k (0, false))).getD i' d ∧
      mss.flatten.getD g .one = (mss.getD k []).getD i' .one
  | [], [], .nil, g, hg => by simp at hg
  | q :: row, ms :: mss, .cons hq hrest, g, hg => by
      by_cases hgq : g < (pS q).length
      · refine ⟨0, by simp, g, by simpa using hgq, ?_, ?_, ?_⟩
        · simp only [List.flatMap_cons, List.take_zero, List.flatMap_nil, List.nil_append, List.getD_cons_zero]
          rw [List.take_append_of_le_length hgq.le]
        · simp only [List.flatMap_cons, List.getD_cons_zero]
          rw [List.getD_append _ _ _ _ hgq]
        · simp only [List.flatten_cons, List.getD_cons_zero]
          rw [List.getD_append _ _ _ _ (by rw [hq]; exact hgq)]
      · have hg' : g - (pS q).length < (row.flatMap pS).length := by
          simp only [List.flatMap_cons, List.length_append] at hg
          omega
        obtain ⟨k, hk, i', hi', h1, h2, h3⟩ := row_seg_get d row mss hrest (g - (pS q).length) hg'
        refine ⟨k + 1, by simpa using hk, i', by simpa using hi', ?_, ?_, ?_⟩
        · simp only [List.flatMap_cons, List.take_succ_cons, List.getD_cons_succ]
          rw [List.take_append, List.take_of_length_le (by omega), h1, List.append_assoc]
        · simp only [List.flatMap_cons, List.getD_cons_succ]
          rw [List.getD_append_right _ _ _ _ (by omega)]
          exact h2
        · simp only [List.flatten_cons, List.getD_cons_succ]
          rw [List.getD_append_right _ _ _ _ (by rw [hq]; omega), hq]
          exact h3

end Row

/-! ## The offsets of a coupon node -/

section Offsets

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)

/-- **The offset of the reader of a letter of a selected word** is the left lift of the word from the letter on. -/
theorem selectOffsets_drop : ∀ (w : List (Fin R₀.letters)) (j : ℕ) (a : Fin R₀.letters) (w' : List (Fin R₀.letters)),
    w.drop j = a :: w' → (selectOffsets T w)[j]? = some (some a, (wordPerm T.σ (a :: w'))⁻¹)
  | [], _, _, _, h => by simp at h
  | b :: w, 0, a, w', h => by
      simp only [List.drop_zero, List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
  | b :: w, j + 1, a, w', h => by
      simp only [List.drop_succ_cons] at h
      exact selectOffsets_drop w j a w' h

/-- There is one selected offset per letter. -/
theorem length_selectOffsets : ∀ w : List (Fin R₀.letters), (selectOffsets T w).length = w.length
  | [] => rfl
  | _ :: w => by simp [selectOffsets, length_selectOffsets w]

/-- **The variables of a node keep their offsets under its reads.** -/
theorem liftOffsets_withReads_lt (letter : ℕ × Bool → Fin R₀.letters) (endOf : ℕ → Bool) (e0 : ℕ) (addr : ℕ → ℕ)
    (row : List (ℕ × Bool)) :
    ∀ (pieces : List (StrandStart × (ℕ × ℕ × ℕ))) (c : CExpr R₀.signature) (i : ℕ), i < nVars c →
      (CExpr.liftOffsets T X ws (withReads letter endOf e0 addr row pieces c))[i]? =
        (CExpr.liftOffsets T X ws c)[i]?
  | [], _, _, _ => rfl
  | st :: rest, c, i, hi => by
      by_cases hin : readPort endOf st ∈ row
      · have hW : withReads letter endOf e0 addr row (st :: rest) c = withReads letter endOf e0 addr row rest
            (.comp c (readLayer e0 addr (readPort endOf st) (readPieceOf letter endOf st) row)) := by
          simp only [withReads, List.foldl_cons, hin, ite_true]
        rw [hW, liftOffsets_withReads_lt letter endOf e0 addr row rest _ i
          (by simp only [nVars, CExpr.varKinds, List.length_append] at hi ⊢; omega)]
        simp only [CExpr.liftOffsets]
        rw [List.getElem?_append_left (by rw [length_liftOffsets]; exact hi)]
      · have hW : withReads letter endOf e0 addr row (st :: rest) c = withReads letter endOf e0 addr row rest c := by
          simp only [withReads, List.foldl_cons, hin, ite_false]
        rw [hW]
        exact liftOffsets_withReads_lt letter endOf e0 addr row rest c i hi

/-- **The offsets of an occurrence of empty input**: the occurrence, then the readers of its output. -/
theorem liftOffsets_occExpr (k : Fin R₀.signature.coupons) (hin : R₀.signature.input k = []) :
    CExpr.liftOffsets T X ws (occExpr k) = (none, 1) :: selectOffsets T (R₀.signature.output k) := by
  simp [occExpr, CExpr.liftOffsets, hin, selectOffsets]

end Offsets

/-! ## The entries of the output layer at their runs -/

section Coupon

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {P : DecoProgram} {segs : ℕ → List (ℕ × Bool)} {addr : ℕ → ℕ}

/-- The letters of a row are those of its ports. -/
theorem rowWordLetters_eq_flatMap (row : List (ℕ × Bool)) :
    rowWordLetters X ws addr row = row.flatMap (portWordLetters X ws addr) := by
  show (rowWord ws addr row).map X.letterOf = _
  rw [rowWord, List.map_flatMap]

/-- **The letters of a row split at a run**: those of the ports before, of the segments of the port before the run,
of the segments from the run on, and of the ports after. -/
theorem rowWordLetters_split_run (hseg : ∀ q, segsLetters X.letterOf P (portSegsW segs q) = portWordLetters X ws addr q)
    (row : List (ℕ × Bool)) {k : ℕ} (hk : k < row.length) (i' : ℕ) :
    rowWordLetters X ws addr row = rowWordLetters X ws addr (row.take k) ++
      (segsLetters X.letterOf P ((portSegsW segs (row.getD k (0, false))).take i') ++
        (segsLetters X.letterOf P ((portSegsW segs (row.getD k (0, false))).drop i') ++
          rowWordLetters X ws addr (row.drop (k + 1)))) := by
  have hdrop : row.drop k = row.getD k (0, false) :: row.drop (k + 1) := by
    rw [List.getD_eq_getElem _ _ hk, List.drop_eq_getElem_cons hk]
  have hS : ∀ S : List (ℕ × Bool), segsLetters X.letterOf P S =
      segsLetters X.letterOf P (S.take i') ++ segsLetters X.letterOf P (S.drop i') := fun S => by
    simp only [segsLetters, ← List.flatMap_append, List.take_append_drop]
  have e1 : rowWordLetters X ws addr row = rowWordLetters X ws addr (row.take k) ++
      rowWordLetters X ws addr (row.drop k) := by
    simp only [rowWordLetters_eq_flatMap, ← List.flatMap_append, List.take_append_drop]
  rw [e1, hdrop, rowWordLetters_eq_flatMap (row.getD k (0, false) :: _), List.flatMap_cons,
    ← rowWordLetters_eq_flatMap, ← hseg, hS, List.append_assoc]

/-- **The running lift of a run is the left lift of the letters of the row from the run on.** -/
theorem runLift_eq_leftLift_drop (hseg : ∀ q, segsLetters X.letterOf P (portSegsW segs q) = portWordLetters X ws addr q)
    (row : List (ℕ × Bool)) {k : ℕ} (hk : k < row.length) (i' : ℕ) (ρ : H) :
    wordPerm T.σ (segsLetters X.letterOf P ((portSegsW segs (row.getD k (0, false))).take i')) *
        rowPortLift T X ws addr row ρ k =
      leftLift T.σ ((rowWordLetters X ws addr row).drop ((rowWordLetters X ws addr (row.take k)).length +
        (segsLetters X.letterOf P ((portSegsW segs (row.getD k (0, false))).take i')).length)) ρ := by
  have hrk := rowWordLetters_split_run hseg (row.drop k) (k := 0) (by simp; omega) i'
  have hd0 : (row.drop k).getD 0 (0, false) = row.getD k (0, false) := by
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ hk]
    simp
  rw [hd0, List.drop_drop, List.take_zero, show k + (0 + 1) = k + 1 by omega] at hrk
  simp only [rowWordLetters_eq_flatMap (List.nil), List.flatMap_nil, List.nil_append] at hrk
  rw [rowWordLetters_split_run hseg row hk i', ← List.append_assoc, List.drop_left' (by simp), rowPortLift, hrk]
  exact wordPerm_mul_leftLift_append T.σ _ _ ρ

variable (segsAt : ℕ → List (ℕ × Bool × Bool × ℕ))

/-- **Every entry of the output layer of a coupon node is read at a run** Lemmas 14.34 and 14.37:
at an occurrence of empty input whose output is the word of its row, with its reads after it, every entry of the
output layer, its members and the members of the runs read through one map, has the member of the segment of its
letter, the segment of its run, and its reader at the running lift of the run. -/
theorem entryAtRun_coupon (hseg : ∀ q, segsLetters X.letterOf P (portSegsW segs q) = portWordLetters X ws addr q)
    (hsegs : ∀ q, portSegsW segs q = segPairs (portSegsAt segsAt addr q))
    (letter : ℕ × Bool → Fin R₀.letters) (endOf : ℕ → Bool) (e0 : ℕ) (pieces : List (StrandStart × (ℕ × ℕ × ℕ)))
    (k₀ : Fin R₀.signature.coupons) (hin : R₀.signature.input k₀ = [])
    {row : List (ℕ × Bool)} (hout : R₀.signature.output k₀ = rowWordLetters X ws addr row)
    {mss : List (List AccTerm)}
    (hlens : List.Forall₂ (fun q ms => ms.length = (portSegsAt segsAt addr q).length) row mss)
    (f : AccTerm → AccTerm) {x : NodeW R₀} (hc : x.1 = withReads letter endOf e0 addr row pieces (occExpr k₀))
    (hx : x.2.1 = mss.map (List.map f)) (ν : ℕ → H) (ρ : H) :
    ∀ e ∈ carriedAt P 1 (row.flatMap (portSegsAt segsAt addr)) mss.flatten,
      EntryAtRun T X ws P segs addr ν ρ (row, x) (f e.1, e.2) := by
  intro e he
  have hl : (row.flatMap (portSegsAt segsAt addr)).length = mss.flatten.length := by
    rw [List.length_flatMap, List.length_flatten]
    congr 1
    refine List.ext_getElem (by simp [hlens.length_eq]) fun i h1 h2 => ?_
    simp only [List.getElem_map]
    exact (hlens.get (by simpa using h1) (by simpa [hlens.length_eq] using h1)).symm
  obtain ⟨g, hg, idx, hidx, rfl⟩ := mem_carriedAt P 1 _ _ hl he
  obtain ⟨k, hk, i', hi', htake, hget, hms⟩ := row_seg_get (portSegsAt segsAt addr) seg₀ row mss hlens g hg
  have hlenk : (mss.getD k []).length = (portSegsAt segsAt addr (row.getD k (0, false))).length := by
    rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ (by rw [← hlens.length_eq]; exact hk)]
    exact hlens.get hk (by rw [← hlens.length_eq]; exact hk)
  have hxk : x.2.1.getD k [] = (mss.getD k []).map f := by
    rw [hx, List.getD_eq_getElem _ _ (by simp [← hlens.length_eq, hk]),
      List.getD_eq_getElem _ _ (by rw [← hlens.length_eq]; exact hk)]
    simp
  have hPS : portSegsW segs (row.getD k (0, false)) = segPairs (portSegsAt segsAt addr (row.getD k (0, false))) :=
    hsegs _
  refine ⟨k, i', ⟨hk, by rw [hxk, List.length_map, hlenk]; exact hi'⟩, ?_, ?_, ?_⟩
  · dsimp only
    rw [hms, hxk, List.getD_eq_getElem ((mss.getD k []).map f) _ (by rw [List.length_map, hlenk]; exact hi'),
      List.getElem_map, List.getD_eq_getElem (mss.getD k []) _ (by rw [hlenk]; exact hi')]
  · dsimp only
    rw [hget, hPS, segPairs_getD_seg₀]
  · intro t' ht' a l hlk
    dsimp only at ht' hlk
    -- the letter is one, at index zero
    have hlen1 : P.len ((portSegsAt segsAt addr (row.getD k (0, false))).getD i' seg₀).1 = 1 := by
      have := congrArg List.length ht'
      simp only [length_decoWordAt, List.length_singleton] at this
      rw [hget] at this
      exact this
    have hidx0 : idx = 0 := by rw [hget] at hidx; omega
    subst hidx0
    -- the letters before
    obtain ⟨S, hSdef⟩ : ∃ S, portSegsW segs (row.getD k (0, false)) = S := ⟨_, rfl⟩
    have hSP : S = segPairs (portSegsAt segsAt addr (row.getD k (0, false))) := by rw [← hSdef]; exact hPS
    have hsum : (((row.flatMap (portSegsAt segsAt addr)).take g).map fun s => P.len s.1).sum =
        (rowWordLetters X ws addr (row.take k)).length + (segsLetters X.letterOf P (S.take i')).length := by
      rw [sum_len_eq_segsLetters (R := R₀) P X.letterOf, htake]
      simp only [segPairs, List.map_append, List.map_flatMap]
      have h1 : ((row.take k).flatMap fun q => (portSegsAt segsAt addr q).map fun s => (s.1, s.2.1)) =
          (row.take k).flatMap (portSegsW segs) := by
        refine List.flatMap_congr fun q _ => ?_
        rw [hsegs, segPairs]
      have h2 : ((portSegsAt segsAt addr (row.getD k (0, false))).take i').map (fun s => (s.1, s.2.1)) =
          S.take i' := by
        rw [hSP, segPairs, List.map_take]
      rw [h1, h2]
      simp only [segsLetters, List.flatMap_append, List.length_append, List.flatMap_assoc]
      congr 1
      rw [rowWordLetters_eq_flatMap]
      congr 1
      refine List.flatMap_congr fun q _ => ?_
      exact hseg q
    -- the letter of the run
    have hseg1 : S.getD i' (0, false) = (((portSegsAt segsAt addr (row.getD k (0, false))).getD i' seg₀).1,
        ((portSegsAt segsAt addr (row.getD k (0, false))).getD i' seg₀).2.1) := by
      rw [hSP, segPairs_getD_seg₀]
    have hiS : i' < S.length := by rw [hSP, segPairs, List.length_map]; exact hi'
    have hletS : segLetters X.letterOf P (S.getD i' (0, false)) = [X.letterOf t'.1] := by
      simp only [hseg1, segLetters]
      rw [← hget, ht']
      rfl
    have hdropS : segsLetters X.letterOf P (S.drop i') =
        X.letterOf t'.1 :: segsLetters X.letterOf P (S.drop (i' + 1)) := by
      rw [List.getD_eq_getElem _ _ hiS] at hletS
      rw [List.drop_eq_getElem_cons hiS]
      simp only [segsLetters, List.flatMap_cons]
      rw [show segLetters X.letterOf P S[i'] = [X.letterOf t'.1] from hletS]
      rfl
    have hrun := runLift_eq_leftLift_drop (T := T) hseg row hk i' ρ
    rw [hSdef] at hrun
    -- the offset of the reader
    have hsplit := rowWordLetters_split_run hseg row hk i'
    rw [hSdef, hdropS] at hsplit
    have hdrop : (rowWordLetters X ws addr row).drop ((rowWordLetters X ws addr (row.take k)).length +
        (segsLetters X.letterOf P (S.take i')).length) =
        X.letterOf t'.1 :: (segsLetters X.letterOf P (S.drop (i' + 1)) ++
          rowWordLetters X ws addr (row.drop (k + 1))) := by
      rw [hsplit, ← List.append_assoc, List.drop_left' (by simp)]
      rfl
    have hoff := selectOffsets_drop T (R₀.signature.output k₀) _ (X.letterOf t'.1)
      (segsLetters X.letterOf P (S.drop (i' + 1)) ++ rowWordLetters X ws addr (row.drop (k + 1)))
      (by rw [hout]; exact hdrop)
    have hjlt : (rowWordLetters X ws addr (row.take k)).length + (segsLetters X.letterOf P (S.take i')).length <
        (rowWordLetters X ws addr row).length := by
      by_contra hcon
      rw [List.drop_eq_nil_of_le (by omega)] at hdrop
      exact List.cons_ne_nil _ _ hdrop.symm
    have hvar : (varLifts T X ws x.1 ρ)[1 + ((((row.flatMap (portSegsAt segsAt addr)).take g).map
        fun s => P.len s.1).sum + 0)]? =
        some (some (X.letterOf t'.1), (wordPerm T.σ (X.letterOf t'.1 :: (segsLetters X.letterOf P (S.drop (i' + 1)) ++
          rowWordLetters X ws addr (row.drop (k + 1)))))⁻¹ * ρ) := by
      have hlt : 1 + ((((row.flatMap (portSegsAt segsAt addr)).take g).map fun s => P.len s.1).sum + 0) <
          nVars (occExpr (S := R₀.signature) k₀) := by
        show _ < (CExpr.varKinds _).length
        rw [← length_liftOffsets T X ws, liftOffsets_occExpr T X ws k₀ hin, List.length_cons, length_selectOffsets,
          hout, Nat.add_zero, hsum]
        omega
      simp only [varLifts, List.getElem?_map]
      rw [hc, liftOffsets_withReads_lt T X ws letter endOf e0 addr row pieces _ _ hlt,
        liftOffsets_occExpr T X ws k₀ hin, Nat.add_zero, Nat.add_comm 1, List.getElem?_cons_succ, hsum, hoff]
      rfl
    rw [hvar] at hlk
    simp only [Option.some.injEq, Prod.mk.injEq] at hlk
    obtain ⟨rfl, rfl⟩ := hlk
    dsimp only
    rw [hSdef, hrun, hdrop]
    rfl

end Coupon

end SymPlGH.Record.Direct
