module

public import SymPlGH.Evaluation.Odd.Record.CheckEntriesAt

/-!
# The checking entries at a member as functions of lists of naturals

Lemma 15.24 end.

At a member `C` of the phase calculation over an abstract action and a realization of it, the tables of the checking
entries (`PhaseComp.checkTablesOf`): the generator words and class codes, the odd pairs (piece, index), the realized
generator entries at all pairs of basis tuples, and the class codes. On a word of read pieces the checking entry of a
member of the canonical family at `(s, s')` is `CheckTables.checkNat` of these tables
(`Realization.checkEntry_eq_checkNat`): the class counts, the source positions of the canonical placement, the
pulled-back tuples, the Koszul counts of the routing and of the operator coordinates and the block product are read
off the tables.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (sgn)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace PhaseComp

open VerificationData (repColours classCount)
open VerShared (repWord)

variable {V : VerShared R laws} {A : PhaseAction V} {C : PhaseComp A}

/-- The expanded colours of generators are the colours of the repeated generators, concatenated. -/
theorem expColours_eq {Cl : Type} {letterOf : Cl → Fin V.pieces} :
    ∀ (gs : List (C.ColouredGen Cl letterOf)) (ks : List ℕ),
      expColours gs ks = (repSeq gs ks).flatMap fun g => List.ofFn g.colour
  | [], _ => by simp [expColours, repSeq]
  | _ :: _, [] => by simp [expColours, repSeq]
  | g :: gs, k :: ks => by
    simp only [expColours, repSeq, List.flatMap_append, expColours_eq gs ks]
    congr 1
    induction k with
    | zero => rfl
    | succ k ih => simp [repColours, ih, List.replicate_succ]

/-- The expanded word of generators is the concatenation of the words of the repeated generators. -/
theorem expWord_eq {Cl : Type} {letterOf : Cl → Fin V.pieces} :
    ∀ (gs : List (C.ColouredGen Cl letterOf)) (ks : List ℕ),
      expWord gs ks = (repSeq gs ks).flatMap fun g => g.word
  | [], _ => by simp [expWord, repSeq]
  | _ :: _, [] => by simp [expWord, repSeq]
  | g :: gs, k :: ks => by
    simp only [expWord, repSeq, List.flatMap_append, expWord_eq gs ks]
    congr 1
    induction k with
    | zero => rfl
    | succ k ih => simp [repWord, ih, List.replicate_succ]

/-- A table over the generator indices, read along the generator sequence of an exponent list. -/
theorem flatMap_repSeq_range {α : Type} {Cl : Type} {letterOf : Cl → Fin V.pieces}
    (gens : List (C.ColouredGen Cl letterOf)) (f : C.ColouredGen Cl letterOf → List α) (ks : List ℕ) :
    (repSeq (List.range gens.length) ks).flatMap (fun i => (gens.map f).getD i []) =
      (repSeq gens ks).flatMap f := by
  rw [← List.map_coe_finRange_eq_range, repSeq_map, List.flatMap_map]
  have hg : gens = (List.finRange gens.length).map gens.get := by
    rw [← List.ofFn_eq_map, List.ofFn_get]
  conv_rhs => rw [hg, repSeq_map, List.flatMap_map]
  refine List.flatMap_congr fun j _ => ?_
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map]
  rfl

variable {P : PhaseRecipe R laws}

/-- **The tables of a realization at the member**: generator words and class codes, the odd pairs, the realized
generator entries at all pairs of basis tuples, and the class codes. -/
def checkTablesOf (Rz : C.Realization P) {Cl : Type} [Fintype Cl] {letterOf : Cl → Fin V.pieces}
    (gens : List (C.ColouredGen Cl letterOf)) (code : Cl → ℕ) : CheckTables P.L'.K where
  gWord := gens.map fun g => g.word.map Fin.val
  gCol := gens.map fun g => (List.ofFn g.colour).map code
  oddKeys := (List.finRange V.pieces).flatMap fun a =>
    ((List.range (V.spin a)).filter fun k => decide (V.parity a k = 1)).map fun k => (a.val, k)
  entryKeys := (List.finRange gens.length).flatMap fun i =>
    (Finset.univ : Finset (WordIdx V.spin (gens.get i).word × WordIdx V.spin (gens.get i).word)).toList.map
      fun y => (i.val, (wordIdxNats y.1, wordIdxNats y.2))
  entryVal key := if h : key.1 < gens.length then
    natRead (Rz.omega' [] (gens[key.1]'h).word (gens[key.1]'h).state.1) key.2.1 key.2.2 else 0
  codes := (Finset.univ : Finset Cl).toList.map code

section Tables

variable (Rz : C.Realization P) {Cl : Type} [Fintype Cl] {letterOf : Cl → Fin V.pieces}
  (gens : List (C.ColouredGen Cl letterOf)) (code : Cl → ℕ)

/-- The entry of the check tables at `(j, a, a')` is the coordinate of the state of the `j`-th
    generator at `a`, `a'`. -/
theorem checkTablesOf_entry (j : Fin gens.length) (a a' : List ℕ) :
    (checkTablesOf Rz gens code).entry (j.val, (a, a')) =
      natRead (Rz.omega' [] (gens.get j).word (gens.get j).state.1) a a' := by
  unfold CheckTables.entry
  split_ifs with hk
  · simp only [checkTablesOf, j.isLt, ↓reduceDIte]
    rfl
  · unfold natRead
    split
    · rename_i y y' hy hy'
      exfalso
      apply hk
      rw [idxOfNats_eq_some hy, idxOfNats_eq_some hy']
      simp only [checkTablesOf, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
        Finset.mem_toList, Finset.mem_univ]
      exact ⟨j, (y, y'), rfl⟩
    · rfl

/-- The parity table of the check tables records whether the parity of `a` at `k` is `1`. -/
theorem checkTablesOf_par (a : Fin V.pieces) (k : ℕ) (hk : k < V.spin a) :
    (checkTablesOf Rz gens code).par a.val k = decide (V.parity a k = 1) := by
  unfold CheckTables.par
  rw [decide_eq_decide]
  simp only [checkTablesOf, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map, List.mem_filter,
    List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨a', ⟨k', ⟨-, hp⟩, ha, rfl⟩⟩
    rw [Fin.ext ha] at hp
    simpa using hp
  · intro hp
    exact ⟨a, k, ⟨hk, by simpa using hp⟩, rfl, rfl⟩

/-- The sequence of the check tables is the repeated sequence of the generator indices. -/
theorem checkTablesOf_seq (ks : List ℕ) :
    (checkTablesOf Rz gens code).seq ks = (repSeq (List.finRange gens.length) ks).map Fin.val := by
  simp only [CheckTables.seq, checkTablesOf, List.length_map]
  rw [← List.map_coe_finRange_eq_range, repSeq_map]

/-- The colour word of the check tables is the code of the expanded colours. -/
theorem checkTablesOf_colW (ks : List ℕ) :
    (checkTablesOf Rz gens code).colW ks = (expColours gens ks).map code := by
  simp only [CheckTables.colW, CheckTables.seq]
  have : (checkTablesOf Rz gens code).gWord.length = gens.length := by simp [checkTablesOf]
  rw [this]
  change (repSeq (List.range gens.length) ks).flatMap
    (fun i => (gens.map fun g => (List.ofFn g.colour).map code).getD i []) = _
  rw [flatMap_repSeq_range, expColours_eq, List.map_flatMap]

/-- The piece word of the check tables is the expanded word of the generators. -/
theorem checkTablesOf_wordW (ks : List ℕ) :
    (checkTablesOf Rz gens code).wordW ks = (expWord gens ks).map Fin.val := by
  simp only [CheckTables.wordW, CheckTables.seq]
  have : (checkTablesOf Rz gens code).gWord.length = gens.length := by simp [checkTablesOf]
  rw [this]
  change (repSeq (List.range gens.length) ks).flatMap
    (fun i => (gens.map fun g => g.word.map Fin.val).getD i []) = _
  rw [flatMap_repSeq_range, expWord_eq, List.map_flatMap]

/-- The count check of the check tables. -/
theorem checkTablesOf_countsOk [DecidableEq Cl] (hcode : Function.Injective code) {n : ℕ} (cls : Fin n → Cl)
    (ks : List ℕ) :
    (checkTablesOf Rz gens code).countsOk ((List.ofFn cls).map code) ks = true ↔
      ∀ c, (expColours gens ks).count c = classCount cls c := by
  simp only [CheckTables.countsOk, checkTablesOf_colW, List.all_eq_true, beq_iff_eq]
  simp only [checkTablesOf, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and,
    forall_exists_index, forall_apply_eq_imp_iff, List.count_map_of_injective _ _ hcode, classCount_eq_count]

end Tables

section Bridge

variable (Rz : C.Realization P) {Cl : Type} [Fintype Cl] [DecidableEq Cl] {letterOf : Cl → Fin V.pieces}
  (gens : List (C.ColouredGen Cl letterOf)) (code : Cl → ℕ) (hcode : Function.Injective code)

include hcode in
/-- The order of the check tables. -/
theorem checkTablesOf_ordNat {n : ℕ} (cls : Fin n → Cl) (nb : (Fin gens.length → ℕ) × (Cl → Bool))
    (hc : ∀ c, (expColours gens (List.ofFn nb.1)).count c = classCount cls c) :
    (checkTablesOf Rz gens code).ordNat (swCodes code nb.2) ((List.ofFn cls).map code) (List.ofFn nb.1) =
      canonicalOrd gens cls nb := by
  unfold CheckTables.ordNat canonicalOrd
  rw [checkTablesOf_colW, List.length_map, List.length_ofFn, ← List.map_coe_finRange_eq_range, List.map_map]
  conv_rhs => rw [List.ofFn_eq_map]
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply, getD_map_ofFn, srankNat_eq code hcode]
  apply getD_positions_map code hcode
  rw [hc]
  exact VerificationData.swappedRank_lt cls nb.2 i

omit [DecidableEq Cl] in
/-- The degree at a position is the parity. -/
theorem degAt_eq_par {U : List (Fin V.pieces)} (y : WordIdx V.spin U) (p : ℕ) (hp : p < U.length) :
    VerShared.degAt y p =
      if (checkTablesOf Rz gens code).par ((U.map Fin.val).getD p 0) ((wordIdxNats y).getD p 0) then 1 else 0 := by
  rw [VerShared.degAt_eq y p hp, List.getD_eq_getElem _ _ (by simpa using hp), List.getElem_map,
    ← idxAt_eq_getD, checkTablesOf_par Rz gens code _ _ (VerShared.idxAt_lt y p hp), zmod_two_ite]

omit [DecidableEq Cl] in
/-- The route exponent is the route count. -/
theorem routeExp_eq_routeCount {U : List (Fin V.pieces)} (ord : List ℕ) (hl : ord.length = U.length)
    (y : WordIdx V.spin U) :
    VerShared.routeExp U (fun p => ord.getD p 0) y =
      ((checkTablesOf Rz gens code).routeCount (U.map Fin.val) ord (wordIdxNats y) : ZMod 2) := by
  unfold VerShared.routeExp CheckTables.routeCount
  rw [cast_length_filter_pairsBelow, hl]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hi hj
  rw [degAt_eq_par Rz gens code y i hi, degAt_eq_par Rz gens code y j hj]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  split_ifs <;> simp_all
  omega

end Bridge

section Final

variable (Rz : C.Realization P) {Cl : Type} [Fintype Cl] {letterOf : Cl → Fin V.pieces}
  (gens : List (C.ColouredGen Cl letterOf)) (code : Cl → ℕ)

/-- The letter parities at a position. -/
theorem getD_letterParities {W : List (Fin V.pieces)} (x : WordIdx V.spin W) (i : ℕ) (hi : i < W.length) :
    (Overlap.letterParities (pieceSites V.spin V.parity) W (wordIdxNats x)).getD i 0 =
      if (checkTablesOf Rz gens code).par ((W.map Fin.val).getD i 0) ((wordIdxNats x).getD i 0) then 1 else 0 := by
  unfold Overlap.letterParities
  rw [List.getD_eq_getElem _ _ (by simp [length_wordIdxNats, hi]), List.getElem_zipWith,
    List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]
  have hx : (wordIdxNats x)[i]'(by simp [length_wordIdxNats, hi]) = VerShared.idxAt x i := by
    rw [idxAt_eq_getD, List.getD_eq_getElem]
  rw [hx, ← idxAt_eq_getD, checkTablesOf_par Rz gens code _ _ (VerShared.idxAt_lt x i hi), zmod_two_ite]

/-- The sign exponent of the spinor density is the density count. -/
theorem signExp_eq_densityCount {W : List (Fin V.pieces)} (x x' : WordIdx V.spin W) :
    spinorDensity.signExp (siteIdx (parity := V.parity) x x') =
      ((checkTablesOf Rz gens code).densityCount (W.map Fin.val) (wordIdxNats x) (wordIdxNats x') : ZMod 2) := by
  rw [← densityExponent_eq_signExp, densityVector_left_eq, densityVector_right_eq, rowOf_siteIdx, colOf_siteIdx,
    densityExponent_eq_sum _ _ (by simp [Overlap.letterParities, length_wordIdxNats])]
  unfold CheckTables.densityCount
  rw [Nat.cast_add, cast_length_filter_pairsBelow, cast_length_filter_pairsBelow, ← Finset.sum_add_distrib]
  have hl : (Overlap.letterParities (pieceSites V.spin V.parity) W (wordIdxNats x)).length = W.length := by
    simp [Overlap.letterParities, length_wordIdxNats]
  rw [hl, List.length_map]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hi hj
  rw [getD_letterParities Rz gens code x j hj, getD_letterParities Rz gens code x' i hi,
    getD_letterParities Rz gens code x' j hj]
  simp only [Bool.and_eq_true]
  split_ifs <;> simp_all

/-- The numeric block product of the check tables is the block product of the repeated generators. -/
theorem blockProdNat_eq (ks x x' : List ℕ) :
    (checkTablesOf Rz gens code).blockProdNat ks x x' = Rz.blockProd (repSeq gens ks) x x' := by
  have hg : gens = (List.finRange gens.length).map gens.get := by
    rw [← List.ofFn_eq_map, List.ofFn_get]
  have hlen : (checkTablesOf Rz gens code).lens ks = (repSeq gens ks).map fun g => g.word.length := by
    unfold CheckTables.lens
    rw [checkTablesOf_seq, List.map_map]
    conv_rhs => rw [hg, repSeq_map, List.map_map]
    refine List.map_congr_left fun j _ => ?_
    simp only [Function.comp_apply, checkTablesOf]
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.length_map]
    rfl
  unfold CheckTables.blockProdNat Realization.blockProd
  rw [hlen, checkTablesOf_seq]
  generalize (List.map (fun g => g.word.length) (repSeq gens ks)).splitLengths x = A
  generalize (List.map (fun g => g.word.length) (repSeq gens ks)).splitLengths x' = A'
  conv_rhs => rw [hg, repSeq_map]
  rw [List.zip_map_left, List.zip_map_left, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  exact checkTablesOf_entry Rz gens code t.1 t.2.1 t.2.2

end Final

/-- **The checking entry at the member is computed from lists of naturals** (Lemma 15.24 end), on
a word of read pieces and at any realization of the member: for the tables of the realization, the checking entry of a
member at `(s, s')` is `checkNat` of the swapped class codes, the word of pieces, the class codes, the two index lists
and the exponent list. -/
theorem Realization.checkEntry_eq_checkNat (Rz : C.Realization P) {Cl : Type} [Fintype Cl] [DecidableEq Cl]
    {letterOf : Cl → Fin V.pieces} (gens : List (C.ColouredGen Cl letterOf))
    (hgens : ∀ g ∈ gens, g.state.1 ∈ Rz.dom [] g.word) (code : Cl → ℕ) (hcode : Function.Injective code)
    (U : List (Fin V.pieces)) (hU : C.LiveWord U) (cls : Fin U.length → Cl) (hcls : ∀ i, letterOf (cls i) = U.get i)
    (nb : (Fin gens.length → ℕ) × (Cl → Bool)) (s s' : WordIdx V.spin U) :
    checkEntry Rz gens U cls nb s s' =
      (checkTablesOf Rz gens code).checkNat (swCodes code nb.2) (U.map Fin.val)
        ((List.ofFn cls).map code) (wordIdxNats s) (wordIdxNats s') (List.ofFn nb.1) := by
  unfold CheckTables.checkNat
  by_cases hc : ∀ c, (expColours gens (List.ofFn nb.1)).count c = classCount cls c
  · have hok := (checkTablesOf_countsOk Rz gens code hcode cls _).mpr hc
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp (canonicalPlacement_isSome gens U cls hcls nb hc)
    have h := ordRoute_of_placement gens U cls nb hm
    rw [Rz.checkEntry_eq gens hgens U hU cls nb m hm h s s']
    simp only [hok, ↓reduceIte]
    rw [checkTablesOf_ordNat Rz gens code hcode cls nb hc, pullNat_eq h s, pullNat_eq h s',
      blockProdNat_eq, routeExp_eq_routeCount Rz gens code _ h.len s,
      routeExp_eq_routeCount Rz gens code _ h.len s',
      signExp_eq_densityCount Rz gens code, checkTablesOf_wordW, ← Nat.cast_add,
      ← Nat.cast_add, sgn_natCast]
  · have hnone : canonicalPlacement C U cls gens nb = none := by
      obtain ⟨n, b⟩ := nb
      unfold canonicalPlacement
      simp only [hc, ↓reduceIte]
    have hok : (checkTablesOf Rz gens code).countsOk ((List.ofFn cls).map code)
        (List.ofFn nb.1) = false := by
      cases h : (checkTablesOf Rz gens code).countsOk ((List.ofFn cls).map code)
        (List.ofFn nb.1)
      · rfl
      · exact absurd ((checkTablesOf_countsOk Rz gens code hcode cls _).mp h) hc
    unfold checkEntry
    rw [hnone, hok]
    rfl

/-- **The checking entry at the member is computed from lists of naturals** (Lemma 15.24 end), on
a word of read pieces, at the realization of realization data (`Realization.checkEntry_eq_checkNat`). -/
theorem RealizationData.checkEntry_eq_checkNat (D : C.RealizationData P) {Cl : Type} [Fintype Cl] [DecidableEq Cl]
    {letterOf : Cl → Fin V.pieces} (gens : List (C.ColouredGen Cl letterOf))
    (hgens : ∀ g ∈ gens, g.state.1 ∈ D.dom [] g.word) (code : Cl → ℕ) (hcode : Function.Injective code)
    (U : List (Fin V.pieces)) (hU : C.LiveWord U) (cls : Fin U.length → Cl) (hcls : ∀ i, letterOf (cls i) = U.get i)
    (nb : (Fin gens.length → ℕ) × (Cl → Bool)) (s s' : WordIdx V.spin U) :
    checkEntry D.toRealization gens U cls nb s s' =
      (checkTablesOf D.toRealization gens code).checkNat (swCodes code nb.2) (U.map Fin.val)
        ((List.ofFn cls).map code) (wordIdxNats s) (wordIdxNats s') (List.ofFn nb.1) :=
  D.toRealization.checkEntry_eq_checkNat gens hgens code hcode U hU cls hcls nb s s'

end PhaseComp

end SymPlGH.Evaluation.Odd.Record
