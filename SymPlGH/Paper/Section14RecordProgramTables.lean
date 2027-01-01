module

public import SymPlGH.Paper.Section14RecordProgramPieces
public import SymPlGH.Paper.Section14RecordEntrance
public import SymPlGH.Even.Direct.Seed.SeedDesign
public import SymPlGH.Even.Direct.Seed.SeedBoardPlanar

/-!
# The record of the entrance read from the tables of the input (Lemma 14.21)

The machine of the entrance reads the input through its tables (`seedInputProgram`): the rows of the darts of the
sites, the marks, the rotation and the pairing of the plane map, and the chessboard colours. This file writes the
record of the entrance as a function of these tables (`tEntrance`), with numbers for darts, and shows that on the
tables of an instance it is the record `entrance` of Lemma 14.21 (`tEntrance_seed`), when the weight of a site is a
function of its shore and its marks.

The site of a dart is the first row that contains it; the sector of an unshaded dart is the position of the shaded
dart before it among the shaded darts of its site; the face walk of a dart is the walk of `rot ∘ pair` from it, cut
at its first return.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.Source SymPlGH.Algorithm.Pfaffian

/-- The tables of the input: the rows of the sites, the marks of the two shores, the rotation and pairing tables and
the chessboard colours. -/
abbrev BoardIn := (List (List ℕ) × (List (List ℕ) × List (List ℕ))) × ((List ℕ × List ℕ) × List Bool)

/-! ## Lists -/

theorem idxOf_eq_of_getElem {α : Type} [BEq α] [LawfulBEq α] : ∀ (l : List α) (a : α) (i : ℕ) (hi : i < l.length),
    l[i] = a → (∀ j (hj : j < i), l[j]'(by omega) ≠ a) → l.idxOf a = i
  | [], _, _, hi, _, _ => by simp at hi
  | b :: l, a, 0, _, h, _ => by simp at h; simp [h]
  | b :: l, a, i + 1, hi, h, hne => by
      have hb : b ≠ a := hne 0 (by omega)
      rw [List.idxOf_cons_ne _ hb]
      simp only [List.length_cons] at hi
      rw [idxOf_eq_of_getElem l a i (by omega) h fun j hj => hne (j + 1) (by omega)]

theorem tail_map_range (f : ℕ → ℕ) : ∀ m, ((List.range m).map f).tail = (List.range (m - 1)).map fun k => f (k + 1)
  | 0 => rfl
  | m + 1 => by
      rw [List.range_succ_eq_map, List.map_cons, List.tail_cons, List.map_map]
      rfl

section Tables

variable (C : EntranceCodes) (w : Bool → List ℕ → ℕ → ℕ) (b : BoardIn)

/-- The rows of the sites. -/
def tRows : List (List ℕ) := b.1.1
/-- The rotation table. -/
def tRot : List ℕ := b.2.1.1
/-- The pairing table. -/
def tPair : List ℕ := b.2.1.2
/-- The chessboard colours. -/
def tBits : List Bool := b.2.2
/-- The sites: shore, marks and shaded darts in rotation order. -/
def tSites : List (Bool × List ℕ × List ℕ) := sitesOf b.1.1 b.1.2.1 b.1.2.2 b.2.2
/-- The number of darts. -/
def tCount : ℕ := (tRot b).length

/-- The weight code of a site. -/
def tWeight (s : Bool × List ℕ × List ℕ) : ℕ := w s.1 s.2.1 s.2.2.length
/-- The rotation on numbers (the number itself off the table). -/
def tRotNum (d : ℕ) : ℕ := if d < (tRot b).length then (tRot b).getD d 0 else d
/-- The inverse rotation on numbers (the number itself off the table). -/
def tRotBack (d : ℕ) : ℕ := if d < (tRot b).length then (tRot b).idxOf d else d
/-- The shaded darts of a site in the order of the inverse rotation. -/
def tSiteDarts (s : Bool × List ℕ × List ℕ) : List ℕ :=
  ((List.range (tRot b).length).map fun k => (fun e => tRotBack b (tRotBack b e))^[k] (s.2.2.headD 0)).take
    s.2.2.length

/-- The site of a dart: the first row that contains it. -/
def tSiteIdx (d : ℕ) : ℕ := (tRows b).findIdx fun row => decide (d ∈ row)
/-- The data of the site of a dart. -/
def tSite (d : ℕ) : Bool × List ℕ × List ℕ := (tSites b).getD (tSiteIdx b d) (false, [], [])
/-- The first program node of the site `i`. -/
def tOffset (i : ℕ) : ℕ := (((tSites b).take i).map fun s => nodesPerSite s.2.2.length).sum
/-- The sector of a dart: the position of the dart before it in the rotation among the shaded darts of its site. -/
def tSector (d : ℕ) : ℕ := (tSiteDarts b (tSite b d)).idxOf ((tRot b).idxOf d)
/-- The items of the sector of a dart. -/
def tItems (d : ℕ) : List RItem :=
  sectorItems (tOffset b (tSiteIdx b d)) (tSite b d).2.2.length (tSector b d)
/-- The face successor `rot ∘ pair` of a dart. -/
def tStep (d : ℕ) : ℕ := (tRot b).getD ((tPair b).getD d 0) 0
/-- The first `n` darts of the face walk of a dart, for the number `n` of darts. -/
def tIterates (d : ℕ) : List ℕ := (List.range (tCount b)).map fun k => (tStep b)^[k] d
/-- **The face walk of a dart**, cut at its first return. -/
def tWalk (d : ℕ) : List ℕ := (tIterates b d).take (1 + (tIterates b d).tail.idxOf d)
/-- A dart starts the reading of its face: unshaded, at the left shore, and the least such dart of the left shore
on its face. -/
def tIsStart (d : ℕ) : Bool :=
  !((tBits b).getD d false) && d % 2 == 1 && (tWalk b d).all fun e => e % 2 == 0 || decide (d ≤ e)
/-- The first darts of the unshaded faces, in increasing order. -/
def tStarts : List ℕ := (List.range (tCount b)).filter (tIsStart b)

/-- The leaf of the wire `W_{s,1}` of the sector of a dart. -/
def tDartKeep (d : ℕ) : ℕ := keepNode (tSite b d).2.2.length (tOffset b (tSiteIdx b d)) (tSector b d)

/-- The sector of an unshaded dart. -/
def tDartTree (d : ℕ) : ETree :=
  sectorTreeN C (tSite b d).1 (tWeight w (tSite b d)) (tSite b d).2.2.length (tOffset b (tSiteIdx b d)) (tSector b d)

/-- The content of two consecutive sectors at the ends of an edge. -/
def tPairTree (dR dL : ℕ) : ETree :=
  pairTreeN C (tDartKeep b dR) (tDartKeep b dL) (tDartTree C w b dR) (tDartTree C w b dL) (tItems b dR).length

/-- The content of the darts of a face taken two at a time. -/
def tPairTrees : List ℕ → List ETree
  | dR :: dL :: l => tPairTree C w b dR dL :: tPairTrees l
  | _ => []

/-- The content of a face. -/
def tFaceTree (d : ℕ) : ETree := juxtAll C (tPairTrees C w b (tWalk b d).reverse)

/-- The fixed scalars taken out at the entrance. -/
def tScalars : List ℕ := (tSites b).map (fun s => C.vscalar (tWeight w s)) ++ List.replicate (tCount b / 4) C.escalar

/-- The content of the outer face. -/
def tOuter : List ETree := ((tStarts b).take 1).map fun d => withScalars (tFaceTree C w b d) (tScalars C w b)

/-- The faces and the expressions, face after face from the address `base`. -/
def tFacesFrom : ℕ → List ℕ → List ETree → List (List ℕ × List (List RItem) × ℕ) × List ENode
  | _, [], _ => ([], [])
  | base, d :: ds, ts =>
    let t := ts.headD (tFaceTree C w b d)
    let wk := tWalk b d
    let rest := tFacesFrom (base + (t.emit base).1.length) ds []
    ((wk, wk.map (tItems b), (t.emit base).2) :: rest.1, (t.emit base).1 ++ rest.2)

/-- The tree of the site `i`. -/
def tTree (i : ℕ) : ℕ × RTree :=
  let s := (tSites b).getD i (false, [], [])
  (tRotNum b (s.2.2.headD 0), siteTree (tOffset b i) (C.readout (tWeight w s)) (tSiteDarts b s))

/-- The program of the strings. -/
def tProgram : WordProgram :=
  (List.range (tSites b).length).flatMap fun i =>
      let s := (tSites b).getD i (false, [], [])
      siteProgram C s.1 (C.readoutWire (tWeight w s)) s.2.2.length (tOffset b i)

/-- **The record of the entrance from the tables.** -/
def tEntrance : Record where
  graph := ⟨tCount b, tRot b, tPair b, (List.range (tCount b)).map (fun d => d % 2 == 0), tBits b,
    (List.range (tCount b)).map fun d => (tRot b).idxOf d + 2⟩
  vertexTrees := (List.range (tSites b).length).map (tTree C w b)
  stretches := []
  faces := (tFacesFrom C w b 0 (tStarts b) (tOuter C w b)).1
  program := tProgram C w b
  exprs := (tFacesFrom C w b 0 (tStarts b) (tOuter C w b)).2
  forms := (tFacesFrom C w b 0 (tStarts b) (tOuter C w b)).1.map fun f => ⟨f.2.2, none, none, f.2.2⟩
  q := tCount b / 4

end Tables

/-! ## On the tables of an instance -/

section Instance

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
variable (C : EntranceCodes) (w : Bool → List ℕ → ℕ) (x : Input D)

attribute [local irreducible] siteBlacks siteOffset seedSites

/-- The tables of an instance. -/
def seedTables : BoardIn :=
  ((List.ofFn fun v : Fin (seedGraph x).toOrdinaryInput.val.vertices =>
      (publicSiteDartRow (seedGraph x).toOrdinaryInput v).map Fin.val,
    (List.ofFn fun i => (x.val.val.val.val.leftMarks i).map Fin.val,
      List.ofFn fun i => (x.val.val.val.val.rightMarks i).map Fin.val)),
    ((numericSuccessorTable (board D x).rotation, numericSuccessorTable (board D x).pairing),
      List.ofFn (computedCheckerboardBit (board D x))))

theorem seedInputProgram_run_tables : (seedInputProgram (D := D)).run x = seedTables x := seedInputProgram_run x

theorem tRows_seed : tRows (seedTables x) =
    (seedSites x).map fun v => (checkerboardOriginalSiteRow (seedGraph x) v).map Fin.val := rows_eq x

theorem tRot_seed : tRot (seedTables x) = numericSuccessorTable (board D x).rotation := rfl

theorem tPair_seed : tPair (seedTables x) = numericSuccessorTable (board D x).pairing := rfl

theorem tBits_seed : tBits (seedTables x) = List.ofFn (computedCheckerboardBit (board D x)) := rfl

theorem siteMarkList_eq (v : PublicExteriorSite (seedGraph x)) :
    SymPlGH.Record.Direct.siteMarkList x v = siteMarkList x v := by
  cases v <;> simp [SymPlGH.Record.Direct.siteMarkList, siteMarkList, List.map_eq_flatMap]

theorem tSites_seed : tSites (seedTables x) = (seedSites x).map fun v => (shoreSide v, siteMarkList x v, siteBlacks x v) := by
  refine (sitesOf_eq x).trans ?_
  exact List.map_congr_left fun v _ => by rw [siteMarkList_eq]

theorem tCount_seed : tCount (seedTables x) = (board D x).dartCount := by
  rw [tCount, tRot_seed, numericSuccessorTable, List.length_ofFn]

theorem idxOf_lt_seedSites (v : PublicExteriorSite (seedGraph x)) : (seedSites x).idxOf v < (seedSites x).length :=
  List.idxOf_lt_length_iff.2 (mem_seedSites x v)

theorem tSiteIdx_seed (d : Fin (board D x).dartCount) :
    tSiteIdx (seedTables x) d.val = (seedSites x).idxOf (dartSite x d) := by
  rw [tSiteIdx, tRows_seed]
  have key : ∀ l : List (PublicExteriorSite (seedGraph x)),
      (l.map fun v => (checkerboardOriginalSiteRow (seedGraph x) v).map Fin.val).findIdx
          (fun row => decide (d.val ∈ row)) = l.idxOf (dartSite x d) := by
    intro l
    induction l with
    | nil => rfl
    | cons v l ih =>
        have hmem : (d.val ∈ (checkerboardOriginalSiteRow (seedGraph x) v).map Fin.val) ↔ dartSite x d = v := by
          rw [List.mem_map]
          constructor
          · rintro ⟨e, he, hed⟩
            have : e = d := Fin.ext hed
            subst this
            exact (mem_checkerboardOriginalSiteRow (seedGraph x) v e).1 he
          · intro h
            exact ⟨d, (mem_checkerboardOriginalSiteRow (seedGraph x) v d).2 h, rfl⟩
        rw [List.map_cons, List.findIdx_cons, ih]
        by_cases h : dartSite x d = v
        · subst h; simp [hmem]
        · rw [List.idxOf_cons_ne _ (Ne.symm h)]
          simp [hmem, h]
  exact key _

theorem tSite_seed (d : Fin (board D x).dartCount) :
    tSite (seedTables x) d.val =
      (shoreSide (dartSite x d), siteMarkList x (dartSite x d), siteBlacks x (dartSite x d)) := by
  rw [tSite, tSiteIdx_seed, tSites_seed, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem (idxOf_lt_seedSites x _)]
  simp [List.getElem_idxOf]

theorem tOffset_seed (v : PublicExteriorSite (seedGraph x)) :
    tOffset (seedTables x) ((seedSites x).idxOf v) = siteOffset x v := by
  rw [tOffset, tSites_seed, ← List.map_take, List.map_map, siteOffset]
  simp only [Function.comp_def]
  exact congrArg List.sum (List.map_congr_left fun v _ => rfl)

theorem tRot_idxOf_seed (d : Fin (board D x).dartCount) :
    (tRot (seedTables x)).idxOf d.val =
      (((board D x).rotationPermutation (board_wellFormed x)).symm d).val := by
  rw [tRot_seed]
  have := rotPredOf_eq (board D x) (board_wellFormed x) d.val d.isLt
  rw [rotPredOf] at this
  rw [this, SeedMap.rotPred, dif_pos d.isLt]

theorem tRotBack_seed (d : ℕ) : tRotBack (seedTables x) d = rotBack x d := by
  rw [tRotBack, rotBack]
  have hl : (tRot (seedTables x)).length = (board D x).dartCount := tCount_seed x
  by_cases h : d < (board D x).dartCount
  · rw [if_pos (hl ▸ h), dif_pos h]; exact tRot_idxOf_seed x ⟨d, h⟩
  · rw [if_neg (hl ▸ h), dif_neg h]

theorem tRotNum_seed (d : ℕ) : tRotNum (seedTables x) d = rotNum x d := by
  rw [tRotNum, rotNum]
  have hl : (tRot (seedTables x)).length = (board D x).dartCount := tCount_seed x
  by_cases h : d < (board D x).dartCount
  · rw [if_pos (hl ▸ h), dif_pos h, tRot_seed, numericSuccessorTable, getD_ofFn _ _ h]
  · rw [if_neg (hl ▸ h), dif_neg h]

theorem length_siteBlacks_le (v : PublicExteriorSite (seedGraph x)) :
    (siteBlacks x v).length ≤ (board D x).dartCount := by
  rw [siteBlacks_eq, List.length_map]
  refine le_trans (List.length_filter_le _ _) ?_
  have := (boardRow_nodup x (board_wellFormed x) v).length_le_card
  simpa using this

theorem tSiteDarts_seed (v : PublicExteriorSite (seedGraph x)) :
    tSiteDarts (seedTables x) (shoreSide v, siteMarkList x v, siteBlacks x v) = siteDarts x v := by
  have hl : (tRot (seedTables x)).length = (board D x).dartCount := tCount_seed x
  rw [tSiteDarts, siteDarts, hl, ← List.map_take, List.take_range, Nat.min_eq_left (length_siteBlacks_le x v),
    halfDegree]
  refine List.map_congr_left fun k _ => ?_
  have : (fun e => tRotBack (seedTables x) (tRotBack (seedTables x) e)) = (rotBack x)^[2] := by
    funext e; simp [tRotBack_seed]
  rw [this, ← Function.iterate_mul, Nat.mul_comm]

theorem tSector_seed (d : Fin (board D x).dartCount) : tSector (seedTables x) d.val = sectorIndex x d := by
  simp only [tSector, tSite_seed, tRot_idxOf_seed, sectorIndex, tSiteDarts_seed]

theorem tItems_seed (d : Fin (board D x).dartCount) : tItems (seedTables x) d.val = dartItems x d := by
  simp only [tItems, tSiteIdx_seed, tOffset_seed, tSite_seed, tSector_seed, dartItems, halfDegree]

theorem tDartKeep_seed (d : Fin (board D x).dartCount) : tDartKeep (seedTables x) d.val = dartKeep x d := by
  simp only [tDartKeep, tSite_seed, tSiteIdx_seed, tOffset_seed, tSector_seed, dartKeep, halfDegree]

theorem tWeight_seed (w : Bool → List ℕ → ℕ → ℕ) (v : PublicExteriorSite (seedGraph x)) :
    tWeight w (shoreSide v, siteMarkList x v, siteBlacks x v) = siteWeight x w v := rfl

theorem tDartTree_seed (w : Bool → List ℕ → ℕ → ℕ) (d : Fin (board D x).dartCount) :
    tDartTree C w (seedTables x) d.val = dartTree C x (siteWeight x w) d := by
  simp only [tDartTree, tSite_seed, tSiteIdx_seed, tOffset_seed, tSector_seed, dartTree, sectorTree,
    tWeight_seed, halfDegree]

/-! ### The face walks -/

theorem tStep_seed (d : Fin (board D x).dartCount) : tStep (seedTables x) d.val = (facePerm x d).val := by
  have hp : (board D x).pairing d < (board D x).dartCount := ((board D x).pairing d).isLt
  simp [tStep, tRot_seed, tPair_seed, numericSuccessorTable, List.getD_eq_getElem?_getD,
    facePerm, MapCode.faceRotation]

theorem tStep_iterate_seed (d : Fin (board D x).dartCount) (k : ℕ) :
    (tStep (seedTables x))^[k] d.val = (((facePerm x) ^ k) d).val := by
  induction k generalizing d with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply, tStep_seed, ih, pow_succ, Equiv.Perm.mul_apply]

theorem tWalk_seed (d : Fin (board D x).dartCount) : tWalk (seedTables x) d.val = (faceWalk x d).map Fin.val := by
  set σ := facePerm x
  set p := Function.minimalPeriod σ d
  have hper : d ∈ Function.periodicPts σ := Function.Injective.mem_periodicPts σ.injective d
  have hp0 : 0 < p := Function.minimalPeriod_pos_of_mem_periodicPts hper
  have hpn : p ≤ (board D x).dartCount := by
    have := Function.minimalPeriod_le_card (f := σ) (x := d); simpa using this
  have hit : ∀ k, (tStep (seedTables x))^[k] d.val = ((σ^[k]) d).val := by
    intro k; rw [tStep_iterate_seed, Equiv.Perm.coe_pow]
  have hidx : (tIterates (seedTables x) d.val).tail.idxOf d.val = p - 1 := by
    have htail : (tIterates (seedTables x) d.val).tail =
        (List.range ((board D x).dartCount - 1)).map fun k => ((σ^[k + 1]) d).val := by
      rw [tIterates, tCount_seed, tail_map_range]
      refine List.map_congr_left fun k _ => ?_
      exact hit (k + 1)
    rw [htail]
    have hne : ∀ k, k + 1 < p → ((σ^[k + 1]) d).val ≠ d.val := by
      intro k hk h
      exact Function.not_isPeriodicPt_of_pos_of_lt_minimalPeriod (Nat.succ_ne_zero k) hk (Fin.ext h)
    rcases Nat.lt_or_ge p (board D x).dartCount with hlt | hge
    · have hret : ((σ^[p - 1 + 1]) d).val = d.val := by
        rw [Nat.sub_add_cancel hp0, Function.iterate_minimalPeriod]
      apply idxOf_eq_of_getElem _ _ _ (by simp; omega)
      · simp only [List.getElem_map, List.getElem_range]; exact hret
      · intro j hj
        simp only [List.getElem_map, List.getElem_range]
        exact hne j (by omega)
    · have hpe : p = (board D x).dartCount := le_antisymm hpn hge
      rw [List.idxOf_eq_length]
      · simp; omega
      · simp only [List.mem_map, List.mem_range, not_exists, not_and]
        intro k hk h
        exact hne k (by omega) h
  rw [tWalk, hidx, show 1 + (p - 1) = p by omega, faceWalk]
  rw [tIterates, tCount_seed, ← List.map_take, List.take_range, Nat.min_eq_left hpn, List.map_map]
  refine List.map_congr_left fun k _ => ?_
  simp only [Function.comp_apply, hit, Equiv.Perm.coe_pow]
  rfl

theorem mem_faceWalk (d e : Fin (board D x).dartCount) : e ∈ faceWalk x d ↔ (facePerm x).SameCycle d e := by
  set σ := facePerm x
  have hper : d ∈ Function.periodicPts σ := Function.Injective.mem_periodicPts σ.injective d
  have hp0 : 0 < Function.minimalPeriod σ d := Function.minimalPeriod_pos_of_mem_periodicPts hper
  rw [faceWalk, List.mem_map]
  constructor
  · rintro ⟨k, -, rfl⟩
    exact ⟨(k : ℤ), by rw [zpow_natCast]⟩
  · intro h
    obtain ⟨i, hi⟩ := h.exists_nat_pow_eq
    refine ⟨i % Function.minimalPeriod σ d, List.mem_range.2 (Nat.mod_lt _ hp0), ?_⟩
    rw [Equiv.Perm.coe_pow, Function.iterate_mod_minimalPeriod_eq, ← Equiv.Perm.coe_pow, hi]

theorem atLeft_iff_odd (d : Fin (board D x).dartCount) : AtLeft x d ↔ d.val % 2 = 1 := by
  rw [AtLeft, publicBlockFaceHost_eq_ite]
  split_ifs with h <;> simp [h]

theorem tIsStart_seed (d : Fin (board D x).dartCount) :
    tIsStart (seedTables x) d.val = true ↔ IsFaceStart x d := by
  have hb : (tBits (seedTables x)).getD d.val false = computedCheckerboardBit (board D x) d := by
    rw [tBits_seed, getD_ofFn _ _ d.isLt]
  have hall : ((tWalk (seedTables x) d.val).all fun e => e % 2 == 0 || decide (d.val ≤ e)) = true ↔
      (∀ e, (facePerm x).SameCycle d e → AtLeft x e → d ≤ e) := by
    rw [tWalk_seed, List.all_eq_true]
    simp only [List.mem_map, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
    constructor
    · intro h e he hl
      have := h e.val ⟨e, (mem_faceWalk x d e).2 he, rfl⟩
      rw [atLeft_iff_odd] at hl
      rcases this with h0 | h0
      · omega
      · exact h0
    · rintro h _ ⟨e, he, rfl⟩
      by_cases hl : e.val % 2 = 1
      · exact Or.inr (h e ((mem_faceWalk x d e).1 he) ((atLeft_iff_odd x e).2 hl))
      · exact Or.inl (by omega)
  rw [tIsStart, hb, Bool.and_eq_true, Bool.and_eq_true, hall, IsFaceStart, atLeft_iff_odd]
  simp only [Bool.not_eq_true', beq_iff_eq]
  exact and_assoc

open Classical in
theorem tStarts_seed : tStarts (seedTables x) = (faceStarts x).map Fin.val := by
  rw [tStarts, tCount_seed, ← List.map_coe_finRange_eq_range, List.filter_map, faceStarts]
  congr 1
  refine List.filter_congr fun d _ => ?_
  rw [Function.comp_apply, Bool.eq_iff_iff, tIsStart_seed, decide_eq_true_iff]

/-! ### The expressions -/

variable (w : Bool → List ℕ → ℕ → ℕ)

theorem tPairTrees_seed : ∀ l : List (Fin (board D x).dartCount),
    tPairTrees C w (seedTables x) (l.map Fin.val) = pairTrees C x (siteWeight x w) l
  | dR :: dL :: l => by
      simp only [List.map_cons, tPairTrees, pairTrees, tPairTrees_seed l, tPairTree, pairTree, tDartTree_seed,
        tDartKeep_seed, tItems_seed]
  | [] => rfl
  | [_] => rfl

theorem tFaceTree_seed (d : Fin (board D x).dartCount) :
    tFaceTree C w (seedTables x) d.val = faceTree C x (siteWeight x w) d := by
  rw [tFaceTree, faceTree, tWalk_seed, ← List.map_reverse, tPairTrees_seed]

theorem tScalars_seed : tScalars C w (seedTables x) = entranceScalars C x (siteWeight x w) := by
  have hq : tCount (seedTables x) / 4 = edges D x / 2 := by
    rw [tCount_seed, show (board D x).dartCount = 2 * edges D x from dartCount_publicBlockFaceMap (seedGraph x)]
    omega
  rw [tScalars, entranceScalars, tSites_seed, List.map_map, hq]
  rfl

theorem tOuter_seed : tOuter C w (seedTables x) = outerTree C x (siteWeight x w) := by
  rw [tOuter, outerTree, tStarts_seed, ← List.map_take, List.map_map]
  refine List.map_congr_left fun d _ => ?_
  simp only [Function.comp_apply, tFaceTree_seed, tScalars_seed]

theorem tFacesFrom_seed : ∀ (base : ℕ) (ds : List (Fin (board D x).dartCount)) (ts : List ETree),
    tFacesFrom C w (seedTables x) base (ds.map Fin.val) ts = facesFrom C x (siteWeight x w) base ds ts
  | _, [], _ => rfl
  | base, d :: ds, ts => by
      rw [List.map_cons, tFacesFrom, facesFrom, tFaceTree_seed, tWalk_seed]
      simp only [tFacesFrom_seed _ ds, List.map_map]
      have : (tItems (seedTables x) ∘ Fin.val) = dartItems x := funext fun e => tItems_seed x e
      rw [this]

theorem tTree_seed :
    (List.range (tSites (seedTables x)).length).map (tTree C w (seedTables x)) =
      (seedSites x).map fun v =>
        (siteRoot x v, siteTree (siteOffset x v) (C.readout (siteWeight x w v)) (siteDarts x v)) := by
  apply List.ext_getElem (by simp [tSites_seed])
  intro i h1 h2
  simp only [List.length_map, List.length_range] at h1 h2
  simp only [List.getElem_map, List.getElem_range, tTree]
  have hnd := seedSites_nodup x
  have hi : (seedSites x).idxOf (seedSites x)[i] = i := hnd.idxOf_getElem i h2
  have hs : (tSites (seedTables x)).getD i (false, [], []) =
      (shoreSide (seedSites x)[i], siteMarkList x (seedSites x)[i], siteBlacks x (seedSites x)[i]) := by
    rw [tSites_seed, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h2]
    rfl
  have ho : tOffset (seedTables x) i = siteOffset x (seedSites x)[i] := by rw [← tOffset_seed, hi]
  rw [hs, ho, tSiteDarts_seed, tWeight_seed, tRotNum_seed]
  rfl

theorem tProgram_seed : tProgram C w (seedTables x) = ((seedSites x).flatMap fun v =>
      siteProgram C (shoreSide v) (C.readoutWire (siteWeight x w v)) (halfDegree x v) (siteOffset x v)) := by
  rw [tProgram, List.flatMap_def, List.flatMap_def]
  congr 1
  apply List.ext_getElem (by simp [tSites_seed])
  intro i h1 h2
  simp only [List.length_map, List.length_range] at h1 h2
  simp only [List.getElem_map, List.getElem_range]
  have hi : (seedSites x).idxOf (seedSites x)[i] = i := (seedSites_nodup x).idxOf_getElem i h2
  have hs : (tSites (seedTables x)).getD i (false, [], []) =
      (shoreSide (seedSites x)[i], siteMarkList x (seedSites x)[i], siteBlacks x (seedSites x)[i]) := by
    rw [tSites_seed, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h2]
    rfl
  have ho : tOffset (seedTables x) i = siteOffset x (seedSites x)[i] := by rw [← tOffset_seed, hi]
  simp only [hs, ho, tWeight_seed]
  rfl

theorem tShore_seed : (List.range (tCount (seedTables x))).map (fun d => d % 2 == 0) =
    List.ofFn fun d => (publicBlockFaceHost (seedGraph x) d).isRight := by
  rw [tCount_seed, ← List.map_coe_finRange_eq_range, List.map_map, List.ofFn_eq_map]
  refine List.map_congr_left fun d _ => ?_
  simp only [Function.comp_apply, publicBlockFaceHost_eq_ite]
  split_ifs with h <;> simp [h] <;> omega

theorem tCornerNames_seed : (List.range (tCount (seedTables x))).map (fun d => (tRot (seedTables x)).idxOf d + 2) =
    List.ofFn fun d => (((board D x).rotationPermutation (board_wellFormed x)).symm d).val + 2 := by
  rw [tCount_seed, ← List.map_coe_finRange_eq_range, List.map_map, List.ofFn_eq_map]
  refine List.map_congr_left fun d _ => ?_
  simp only [Function.comp_apply, tRot_idxOf_seed]

/-- **The record of the tables of an instance is the record of the entrance** (Lemma 14.21). -/
theorem tEntrance_seed : tEntrance C w (seedTables x) = entrance C x w := by
  have hq : tCount (seedTables x) / 4 = edges D x / 2 := by
    rw [tCount_seed, show (board D x).dartCount = 2 * edges D x from dartCount_publicBlockFaceMap (seedGraph x)]
    omega
  have hg : (⟨tCount (seedTables x), tRot (seedTables x), tPair (seedTables x),
      (List.range (tCount (seedTables x))).map (fun d => d % 2 == 0), tBits (seedTables x),
      (List.range (tCount (seedTables x))).map fun d => (tRot (seedTables x)).idxOf d + 2⟩ : DartCode) =
      dartCode x := by
    rw [tShore_seed, tCornerNames_seed, tCount_seed]; rfl
  have hf := tFacesFrom_seed C x w 0 (faceStarts x) (outerTree C x (siteWeight x w))
  rw [← tStarts_seed] at hf
  simp only [tEntrance, entrance, entranceAt, hg, hf, tTree_seed, tProgram_seed, hq, tOuter_seed]

end Instance

end SymPlGH.Paper.Section14Record
