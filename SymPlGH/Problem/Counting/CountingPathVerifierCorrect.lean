module

public import SymPlGH.Problem.Counting.CountingPathVerifierProgram

/-!
# Correctness of the structured witness test

See Theorem 39.5. The structured program `acceptPhysCore` computes `acceptPhys` (`acceptPhysCore_run`), so the
complete test on raw words is a structured program computing `acceptWord` (`acceptWordProgram`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement.CountingEvaluation

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured

section Lists

theorem map_fst_mapIdx {α : Type} (xs : List α) :
    (xs.mapIdx fun i e => (i, e)).map Prod.fst = List.range xs.length := by
  apply List.ext_getElem <;> simp

theorem mapIdx_range_map {α β : Type} (k : ℕ) (f : ℕ → α) (g : ℕ → β) (d : β) :
    ((List.range k).map f).mapIdx (fun i a => (a, (((List.range k).map g)[i]?).getD d)) =
      (List.range k).map fun t => (f t, g t) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp at h1
    simp [List.getElem_mapIdx, h1]

theorem mapIdx_range {β : Type} (k : ℕ) (g : ℕ → β) (d : β) :
    (List.range k).mapIdx (fun i a => (a, (((List.range k).map g)[i]?).getD d)) =
      (List.range k).map fun t => (t, g t) := by
  have := mapIdx_range_map k id g d
  simpa using this

theorem mapIdx_zip_map {α β : Type} (xs : List α) (g : ℕ → β) (d : β) :
    xs.mapIdx (fun i a => (a, (((List.range xs.length).map g)[i]?).getD d)) =
      xs.mapIdx fun i a => (a, g i) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp at h1
    simp [List.getElem_mapIdx, h1]

theorem foldl_and_eq_all (xs : List Bool) (acc : Bool) :
    xs.foldl (fun a v => a && v) acc = (acc && xs.all id) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih => simp [ih, Bool.and_assoc]

theorem zipWith_eq_mapIdx {α β γ : Type} (f : α → β → γ) (xs : List α) (ys : List β) (h : xs.length = ys.length)
    (d : β) : List.zipWith f xs ys = (xs.mapIdx fun i a => (a, ys[i]?.getD d)).map fun p => f p.1 p.2 := by
  apply List.ext_getElem
  · simp [h]
  · intro i h1 h2
    simp at h1 h2
    simp [List.getElem_mapIdx, h1.2]

theorem sum_map_toNat (xs : List Bool) : (xs.map Bool.toNat).sum = xs.countP id := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      cases x
      · simp [ih]
      · simp [ih]; omega

theorem toNat_decide_mod_two (m : ℕ) : (decide (m % 2 = 1)).toNat = m % 2 := by
  rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [h]

theorem nat_beq_eq_decide (a b : ℕ) : (a == b) = decide (a = b) := by
  by_cases h : a = b <;> simp [h]

theorem zipWith_range_map {α β γ : Type} (f : α → β → γ) (xs : List α) (g : ℕ → β) :
    List.zipWith f xs ((List.range xs.length).map g) = xs.mapIdx fun i a => f a (g i) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp at h1
    simp [List.getElem_mapIdx]

end Lists

variable {q : ℕ} (P : Presentation q)

theorem tsP_run (x : List ℕ × List ℕ) : tsP.run x = List.range (resP.run x).length := by
  rw [tsP, Program.comp_run, Program.comp_run, mapFramedList_run, enumerateFramedList_run]
  exact map_fst_mapIdx _

theorem aP_run (x : List ℕ × List ℕ) :
    aP.run x = (List.range (resP.run x).length).map fun t => (colP.run x).getD ((srcsP.run x).getD t 0) 0 := by
  rw [aP, gatherP_run, gatherP_run, tsP_run, List.map_map]
  rfl

theorem bP_run (x : List ℕ × List ℕ) :
    bP.run x = (List.range (resP.run x).length).map fun t => (colP.run x).getD ((dstsP.run x).getD t 0) 0 := by
  rw [bP, gatherP_run, gatherP_run, tsP_run, List.map_map]
  rfl

theorem ptP_run (x : List ℕ × List ℕ) :
    ptP.run x = (List.range (resP.run x).length).map fun t => (pjP.run x).getD t 0 := by
  rw [ptP, gatherP_run, tsP_run]

theorem pnP_run (x : List ℕ × List ℕ) :
    pnP.run x = (List.range (resP.run x).length).map fun t => (pjP.run x).getD (t + 1) 0 := by
  rw [pnP, gatherP_run, Program.comp_run, mapFramedList_run, tsP_run, List.map_map]
  rfl

theorem rowsP_run (x : List ℕ × List ℕ) :
    rowsP.run x = (List.range (resP.run x).length).map fun t =>
      ((((t, (colP.run x).getD ((srcsP.run x).getD t 0) 0),
        ((colP.run x).getD ((dstsP.run x).getD t 0) 0, (pjP.run x).getD t 0)), (pjP.run x).getD (t + 1) 0),
        (fieldP 3).run x) := by
  rw [rowsP, Program.comp_run, Program.fanout_run, attachRetainedToFramedList_run, zipP_run, zipP_run, zipP_run,
    zipP_run, tsP_run, aP_run, bP_run, ptP_run, pnP_run, mapIdx_range, mapIdx_range_map, mapIdx_range_map,
    mapIdx_range_map, List.map_map]
  rfl

theorem magsP_run (x : List ℕ × List ℕ) :
    (magsP P).run x = (List.range (resP.run x).length).map fun t =>
      (factorPhys P (colP.run x) (srcsP.run x) (dstsP.run x) (pjP.run x) ((fieldP 3).run x) t).natAbs := by
  rw [magsP, Program.comp_run, mapFramedList_run, rowsP_run, List.map_map]
  refine List.map_congr_left fun t _ => ?_
  simp only [Function.comp_apply, magClient_run, factorPhys, absTable_getD, absUnit_getD]
  split_ifs <;> rfl

theorem negsP_run (x : List ℕ × List ℕ) :
    (negsP P).run x = (List.range (resP.run x).length).map fun t =>
      decide (factorPhys P (colP.run x) (srcsP.run x) (dstsP.run x) (pjP.run x) ((fieldP 3).run x) t < 0) := by
  rw [negsP, Program.comp_run, mapFramedList_run, rowsP_run, List.map_map]
  refine List.map_congr_left fun t _ => ?_
  simp only [Function.comp_apply, negClient_run, factorPhys, negTable_getD, negUnit_getD]
  split_ifs <;> rfl

end SymPlGH.GHStatement.CountingEvaluation

namespace SymPlGH.GHStatement.CountingEvaluation

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured

variable {q : ℕ} (P : Presentation q)

@[simp] theorem fieldP_run (k : ℕ) (vs ws : List ℕ) : (fieldP k).run (vs, ws) = vs.getD k 0 := by
  simp [fieldP, cP, vsP, constant_run, projectFirst_run]

@[simp] theorem srcsP_run (vs ws : List ℕ) : srcsP.run (vs, ws) = (vs.drop 4).take (vs.getD 3 0) := by
  simp [srcsP, cP, vsP, constant_run, projectFirst_run]

@[simp] theorem dstsP_run (vs ws : List ℕ) :
    dstsP.run (vs, ws) = (vs.drop (4 + vs.getD 3 0)).take (vs.getD 3 0) := by
  simp [dstsP, cP, vsP, constant_run, projectFirst_run]

@[simp] theorem colP_run (vs ws : List ℕ) : colP.run (vs, ws) = ws.take (vs.getD 0 0) := by
  simp [colP, wsP, projectSecond_run]

@[simp] theorem pathP_run (vs ws : List ℕ) :
    pathP.run (vs, ws) = (ws.drop (vs.getD 0 0)).take (vs.getD 3 0) := by
  simp [pathP, wsP, projectSecond_run]

@[simp] theorem resP_run (vs ws : List ℕ) :
    resP.run (vs, ws) = (ws.drop (vs.getD 0 0 + vs.getD 3 0)).take (vs.getD 3 0 + 1) := by
  simp [resP, wsP, projectSecond_run, successor_run]

@[simp] theorem tailP_run (vs ws : List ℕ) :
    tailP.run (vs, ws) = ws.drop (vs.getD 0 0 + vs.getD 3 0 + (vs.getD 3 0 + 1)) := by
  simp [tailP, wsP, projectSecond_run, successor_run]

@[simp] theorem pjP_run (vs ws : List ℕ) :
    pjP.run (vs, ws) = vs.getD 1 0 :: (ws.drop (vs.getD 0 0)).take (vs.getD 3 0) := by
  simp [pjP, Program.comp_run, Program.fanout_run, consFramedList_run]

theorem lessThan_run_eq : lessThan.run = fun p : ℕ × ℕ => decide (p.1 < p.2) := rfl

theorem ltConst_run_eq (m : ℕ) :
    (lessThan.comp ((Program.identity natBitEncoding).fanout (constant natBitEncoding natBitEncoding m))).run =
      fun v => decide (v < m) := rfl

theorem eqZero_run_eq :
    (equal.comp ((Program.identity natBitEncoding).fanout (constant natBitEncoding natBitEncoding 0))).run =
      fun v => decide (v = 0) := rfl

theorem boolToNatP_run_eq : boolToNatP.run = Bool.toNat := funext boolToNatP_run

theorem allLtP_run (m : ℕ) (lst : Program (List ℕ × List ℕ) (List ℕ)
    (prodBitEncoding (listBitEncoding natBitEncoding) (listBitEncoding natBitEncoding))
    (listBitEncoding natBitEncoding))
    (x : List ℕ × List ℕ) : (allLtP m lst).run x = (lst.run x).all fun v => decide (v < m) := by
  simp only [allLtP, Program.comp_run, mapFramedList_run, allBoolFramedListProgram_run, foldl_and_eq_all,
    ltConst_run_eq, List.all_map, Bool.true_and]
  rfl

theorem c5_eq (res : List ℕ) (fP : ℕ → ℤ) :
    (List.map (fun p : ℕ × ℕ => decide (p.1 < p.2))
      (res.mapIdx (fun i a => (a, ((List.range res.length).map (fun t => (fP t).natAbs))[i]?.getD 0)))).all id =
      (List.zipWith (fun r f => decide (r < f.natAbs)) res ((List.range res.length).map fP)).all id := by
  rw [mapIdx_zip_map, zipWith_range_map]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [List.getElem_mapIdx]

theorem c7_eq (k : ℕ) (fP : ℕ → ℤ) :
    List.countP (id ∘ fun t => decide (fP t < 0)) (List.range k) =
      List.countP (fun f => decide (f < 0)) ((List.range k).map fP) := by
  rw [List.countP_map]; rfl

/-- **The structured program computes the witness test with lists of physical length.** -/
theorem acceptPhysCore_run (vs ws : List ℕ) : (acceptPhysCore P).run (vs, ws) = acceptPhys P vs ws := by
  unfold acceptPhysCore acceptPhys
  simp only [andP_run, allLtP_run, Program.comp_run, Program.fanout_run, lessThan_run, fieldP_run, cP,
    constant_run, colP_run, pathP_run, resP_run, tailP_run, equal_run, lengthFramedList_run, successor_run,
    allBoolFramedListProgram_run, foldl_and_eq_all, mapFramedList_run, zipP_run, magsP_run, negsP_run,
    boolToNatP_run_eq, parity_run, naturalListSum_run, Bool.true_and, lessThan_run_eq,
    eqZero_run_eq, srcsP_run, dstsP_run, pjP_run]
  rw [c5_eq, sum_map_toNat, List.countP_map, c7_eq, toNat_decide_mod_two]
  simp only [nat_beq_eq_decide, List.all_map]
  rfl

end SymPlGH.GHStatement.CountingEvaluation
