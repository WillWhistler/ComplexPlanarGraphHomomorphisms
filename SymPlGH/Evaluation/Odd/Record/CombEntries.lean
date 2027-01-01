module

public import SymPlGH.Evaluation.Odd.Record.CombStatic
public import SymPlGH.Evaluation.Odd.Record.EntriesProgram
public import SymPlGH.Evaluation.Odd.Record.LeafValues

@[expose] public section

attribute [local simp] Function.swap

/-!
# The postorder entries of the comb of a word

The proof of Lemma 15.24 (at a leaf the matrix for each pair of boundary
indices is stored; the comb of a word and its vector track).

The comb of a word over its first `k + 1` letters has the postorder entries: the leaf of the first letter, then for
every further letter the leaf of the letter as a right child and the static data of its join (`entries_combTreeK`).
For the static data `combStatic` these entries depend on the labels only through rows of coefficients: the coefficient
of a label at the position of a letter is a fixed row of a table read at the entry of the label (`rowOf`,
`getD_rowOf`). The vector scheme of a join carrying at most one label is a fixed template of the letter with the
coefficients read from these rows (`vschTmpl`, `applyRows`, `combVsch_eq`); the vector table of the first letter is the
combination of fixed coefficient tables of its family with these rows (`coefTab`, `blkProgram_coefTab`,
`vTab_combVops_one`, `vTab_combVops_of_one_lt`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Statement
open RecordDatum JoinAlg JoinCore JoinProg
open CombExt (pfx clsPfx length_pfx)
open scoped BigOperators

namespace CombExt

/-- The list of `F` read at `i < n` is `F i`. -/
theorem ofFn_getD_lt {α : Type} {n : ℕ} (F : Fin n → α) (dflt : α) (i : ℕ) (h : i < n) :
    (List.ofFn F).getD i dflt = F ⟨i, h⟩ := by
  rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_ofFn]

/-- Reading the list of a function past its length gives the default. -/
theorem ofFn_getD_ge {α : Type} {n : ℕ} (F : Fin n → α) (dflt : α) (i : ℕ) (h : n ≤ i) :
    (List.ofFn F).getD i dflt = dflt :=
  List.getD_eq_default _ _ (by simpa using h)

/-- The list of `h` over `range k` read at `q < k` is `h q`. -/
theorem map_range_getD_lt {α : Type} {k : ℕ} (h : ℕ → α) (dflt : α) {q : ℕ} (hq : q < k) :
    ((List.range k).map h).getD q dflt = h q := by
  rw [List.getD_eq_getElem _ _ (by simpa using hq), List.getElem_map, List.getElem_range]

/-- The prefix of length `k` is the list over `range k`. -/
theorem pfx_eq_map_range {α : Type} (a : ℕ → α) : ∀ k, pfx a k = (List.range k).map a
  | 0 => rfl
  | k + 1 => by rw [List.range_succ, List.map_append, ← pfx_eq_map_range a k]; rfl

/-- The first `n ≤ k` entries of the list of `h` over `range k` are the list of `h` over `range n`. -/
theorem take_map_range {α : Type} (h : ℕ → α) {k n : ℕ} (hn : n ≤ k) :
    ((List.range k).map h).take n = (List.range n).map h := by
  rw [← List.map_take, List.take_range, min_eq_left hn]

/-- The class codes of the class prefix of length `k` are the codes of `cl 0, …, cl (k - 1)`. -/
theorem classCodes_clsPfx {α C : Type} (cl : ℕ → C) (a : ℕ → α) (code : C → ℕ) (k : ℕ) :
    VerificationData.classCodes (clsPfx cl a k) code = (List.range k).map fun i => code (cl i) := by
  apply List.ext_getElem (by simp [VerificationData.classCodes, length_pfx])
  intro i h1 h2
  simp [VerificationData.classCodes, clsPfx]

end CombExt

/-- The values of the nodes of the combs: the values of a node with the record of the comb extension. -/
abbrev CVal (L : ExactFieldPresentation) : Type := NodeVal L.K × CombExt.CombE L.K

/-- The postorder entries of the combs. -/
abbrev CEntry (L : ExactFieldPresentation) : Type := (Bool × CVal L) × JoinData L.K

/-- The default value of a node of a comb. -/
abbrev cdflt {L : ExactFieldPresentation} : CVal L := (([], [], []), ((0, 0, 0), ([], [])))

/-- The postorder entry of a leaf with its value. -/
abbrev cleaf {L : ExactFieldPresentation} (x : CVal L) : CEntry L := ((true, x), ([], ([], ([], 0))))

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

/-! ## The entries of a comb -/

section Entries

variable {Fam : VerFamily V.toLetters} {i₀ : Fam.ι} {C : Type} [Fintype C] [DecidableEq C] {d : ℕ}

/-- **The postorder entries of the comb of a word** over its first `k + 1` letters: the leaf of the first letter, then
for every further letter its leaf as a right child and the static data of its join. -/
theorem entries_combTreeK (St : V.ElemStatic Fam i₀ C d) (a : ℕ → Fin V.pieces) (cl : ℕ → C)
    (x₀ : CVal L) : ∀ k,
    (combTreeK St a cl (k + 1)).entries x₀ = cleaf (St.fval (a 0) (cl 0)) ::
      (List.range k).flatMap fun j => [cleaf (St.rval (St.jOf (pfx a (j + 1))) (a (j + 1)) (cl (j + 1))),
        ((false, x₀), (St.sch (pfx a (j + 1)) (a (j + 1)) (clsPfx cl a (j + 2)),
          (St.vsch (pfx a (j + 1)) (a (j + 1)) (clsPfx cl a (j + 2)),
            (St.tests (pfx a (j + 1)) (a (j + 1)) (clsPfx cl a (j + 2)),
              St.gram (pfx a (j + 1)) (a (j + 1)) (clsPfx cl a (j + 2))))))]
  | 0 => rfl
  | k + 1 => by
    rw [List.range_succ, List.flatMap_append, ← List.cons_append, ← entries_combTreeK St a cl x₀ k]
    simp only [combTreeK, JVTreeX.entries, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc,
      List.cons_append, List.nil_append]

end Entries

/-! ## The rows of the coefficients of the labels -/

section Rows

variable (V)

end Rows
end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}
section Rows
variable (V)

/-- **The coefficient rows of the letter basis vectors**: for the letter `b`, the register `r` and the index `i`, the
coefficients of the basis vector `(r, i)` over the vectors of the position of `b`. -/
def rowTab : List (List (List (List L.K))) :=
  List.ofFn fun b : Fin V.pieces => List.ofFn fun r : Fin (Fintype.card R.Reg) =>
    List.ofFn fun i : Fin (R.letterDim (V.base b)) => (List.range (V.posDimU [b])).map fun q =>
      if q = R.letterCode ((Fintype.equivFin R.Reg).symm r, i) then 1 else 0

/-- **The row of the coefficients of a label** at the letter of code `b`, read from the entry `n` of the label. -/
def rowOf (b : ℕ) (ℓ : List (ℕ × ℕ)) (n : ℕ) : List L.K :=
  ((V.rowTab.getD b []).getD (ℓ.getD n (Fintype.card R.Reg, 0)).1 []).getD (ℓ.getD n (Fintype.card R.Reg, 0)).2 []

/-- **The row of a label gives the coefficients of its ambient vector** at a letter, read from the entry `n`. -/
theorem getD_rowOf (b : Fin V.pieces) (ℓ : List (ℕ × ℕ)) (n q : ℕ) :
    (V.rowOf b.val ℓ n).getD q 0 = V.ambLeafCoeff [b] (ℓ.drop n) q := by
  have hb : V.rowTab.getD b.val [] = List.ofFn fun r : Fin (Fintype.card R.Reg) =>
      List.ofFn fun i : Fin (R.letterDim (V.base b)) => (List.range (V.posDimU [b])).map fun q =>
        if q = R.letterCode ((Fintype.equivFin R.Reg).symm r, i) then (1 : L.K) else 0 := by
    rw [rowTab, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  unfold rowOf
  rw [hb]
  rcases Nat.lt_or_ge n ℓ.length with hn | hn
  · have hd : ℓ.drop n = ℓ[n] :: ℓ.drop (n + 1) := List.drop_eq_getElem_cons hn
    rw [hd, List.getD_eq_getElem _ _ hn]
    obtain ⟨r, i⟩ := ℓ[n]
    by_cases h : r < Fintype.card R.Reg ∧ i < R.letterDim (V.base b)
    · simp only [ambLeafCoeff, dite_eq_left h]
      rw [CombExt.ofFn_getD_lt _ _ r h.1, CombExt.ofFn_getD_lt _ _ i h.2]
      by_cases hq : q < V.posDimU [b]
      · rw [List.getD_eq_getElem _ _ (by simpa using hq), List.getElem_map, List.getElem_range]
      · have hc : q ≠ R.letterCode ((Fintype.equivFin R.Reg).symm ⟨r, h.1⟩,
            (⟨i, h.2⟩ : Fin (R.letterDim (V.base b)))) := fun hq' => hq (hq' ▸ R.letterCode_lt _)
        rw [List.getD_eq_default _ _ (by simpa using hq), ite_eq_right hc]
    · simp only [ambLeafCoeff, dite_eq_right h]
      by_cases hr : r < Fintype.card R.Reg
      · have hi : ¬ i < R.letterDim (V.base b) := fun hi => h ⟨hr, hi⟩
        rw [CombExt.ofFn_getD_lt _ _ r hr, CombExt.ofFn_getD_ge _ _ i (Nat.le_of_not_lt hi)]
        rfl
      · rw [CombExt.ofFn_getD_ge _ _ r (Nat.le_of_not_lt hr)]
        rfl
  · rw [List.drop_eq_nil_of_le hn, List.getD_eq_default _ _ hn,
      CombExt.ofFn_getD_ge _ _ (Fintype.card R.Reg) le_rfl]
    rfl

end Rows
end VerShared

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}
section Rows
variable (V)

end Rows

/-! ## The vector schemes of the joins -/

section Schemes

variable (V)

end Schemes
end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}
section Schemes
variable (V)

/-- **The template of the vector scheme of a join with the letter `b`** carrying one vector: for every `R`-line matrix
`g`, the terms of `trackScheme` with, in place of the coefficient, the position `b₂` of the letter it reads. -/
def vschTmpl (b : Fin V.pieces) : List (List (Term × ℕ)) :=
  (List.finRange ([1] ++ lineUnits R).length).map fun g =>
    (List.finRange (V.posDimU [b])).flatMap fun b₂ => (List.finRange (Fintype.card R.Reg)).flatMap fun s =>
      List.ofFn fun s' : Fin (Fintype.card R.Reg) =>
        ((g.val, s.val, s'.val, (1 + s.val * Fintype.card R.Reg + s'.val) * V.posDimU [b] + b₂.val), b₂.val)

end Schemes
end VerShared

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}
section Schemes
variable (V)

variable {V}

/-- **The vector schemes from rows of coefficients and a template**: for every block of the template and every row,
the terms of the block with the coefficients read from the row. -/
def applyRows {K : Type} [Zero K] (rows : List (List K)) (T : List (List (Term × ℕ))) : List (List (VTerm K)) :=
  T.flatMap fun Tg => rows.map fun row => Tg.map fun e => (e.1, row.getD e.2 0)

/-- Applying the empty rows gives the empty list. -/
theorem applyRows_nil {K : Type} [Zero K] (T : List (List (Term × ℕ))) : applyRows ([] : List (List K)) T = [] := by
  simp [applyRows]

/-- The template applied to one row. -/
theorem applyRows_single {K : Type} [Zero K] (row : List K) (T : List (List (Term × ℕ))) :
    applyRows [row] T = T.map fun Tg => Tg.map fun e => (e.1, row.getD e.2 0) := by
  simp only [applyRows, List.map_cons, List.map_nil]
  induction T with
  | nil => rfl
  | cons Tg T ih => rw [List.flatMap_cons, List.map_cons, ih]; rfl

end Schemes
end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}
open VerificationData (applyRows applyRows_nil applyRows_single)
section Schemes

/-- **The vector scheme of a join carrying at most one label** is the template of its letter with the coefficients of
the label read at the length of the left word, the first block at the last join. -/
theorem combVsch_eq (labs : List (List (ℕ × ℕ))) (hl : labs.length ≤ 1) (N : ℕ) (A : List (Fin V.pieces))
    (b : Fin V.pieces) (hN : A.length + 1 ≤ N) :
    V.combVsch labs N A b = applyRows (labs.map fun ℓ => V.rowOf b.val ℓ A.length)
      (if A.length + 1 = N then (V.vschTmpl b).take 1 else V.vschTmpl b) := by
  match labs, hl with
  | [], _ =>
    rw [List.map_nil, applyRows_nil]
    unfold combVsch
    split_ifs <;> simp [trackScheme]
  | [ℓ], _ =>
    rw [List.map_cons, List.map_nil, applyRows_single]
    have hκ : ∀ b₂ : ℕ, V.combCoeff [ℓ] b A.length 0 0 b₂ = (V.rowOf b.val ℓ A.length).getD b₂ 0 := by
      intro b₂
      rw [getD_rowOf]
      simp [combCoeff]
    have hT : trackScheme ([1] ++ lineUnits R).length 1 (Fintype.card R.Reg) [ℓ].length [ℓ].length (V.posDimU [b])
        (V.combCoeff [ℓ] b A.length) =
          (V.vschTmpl b).map fun Tg => Tg.map fun e => (e.1, (V.rowOf b.val ℓ A.length).getD e.2 0) := by
      rw [trackScheme, vschTmpl, List.map_map, List.map_eq_flatMap]
      refine List.flatMap_congr fun g _ => ?_
      rw [List.ofFn_succ, List.ofFn_zero]
      simp only [Function.comp_apply, List.map_flatMap, List.map_ofFn, Function.comp_def, Fin.val_zero, Nat.mul_one,
        List.length_cons, List.length_nil, zero_add]
      congr 1
      simp only [List.finRange_succ, List.finRange_zero, List.map_nil, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
      refine List.flatMap_congr fun b₂ _ => List.flatMap_congr fun s _ => congrArg List.ofFn (funext fun s' => ?_)
      exact Prod.ext rfl (hκ _)
    unfold combVsch
    split_ifs with h1 h2
    · rw [hT, List.length_singleton, ← List.map_take]
    · rw [hT]
    · omega

end Schemes
end VerShared

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}
section Schemes

end Schemes

/-! ## The vector tables of the first letter -/

section Tables

variable (R) in
/-- **The coefficient table of a family at the vectors `vs q`, `q < k₂`**: the entries `(f_j^* vs q)(t, s)`, by `j`,
`t`, `s`, then `q`. -/
def coefTab {m : Type} [Fintype m] {n : ℕ} (f : Fin n → Matrix m (R.Reg × Unit) L.K)
    (vs : ℕ → Matrix m (R.Reg × Unit) L.K) (k₂ : ℕ) : List (List (List (List L.K))) :=
  List.ofFn fun j => List.ofFn fun t : Fin (Fintype.card R.Reg) => List.ofFn fun s : Fin (Fintype.card R.Reg) =>
    (List.range k₂).map fun q =>
      (R.adj (f j) * vs q) ((Fintype.equivFin R.Reg).symm t, ()) ((Fintype.equivFin R.Reg).symm s, ())

/-- **The block of a row over a coefficient table is the vector block of the combination** of the vectors with the
coefficients of the row. -/
theorem blkProgram_coefTab {m : Type} [Fintype m] {n : ℕ} (f : Fin n → Matrix m (R.Reg × Unit) L.K)
    (vs : ℕ → Matrix m (R.Reg × Unit) L.K) (k₂ : ℕ) (a : List L.K) :
    (LeafProg.blkProgram L).run (a, coefTab R f vs k₂) = vBlk R f (∑ q ∈ Finset.range k₂, a.getD q 0 • vs q) := by
  rw [LeafProg.blkProgram_run]
  unfold coefTab vBlk
  simp only [List.map_ofFn, Function.comp_def]
  refine congrArg List.ofFn (funext fun j => congrArg List.ofFn (funext fun t => congrArg List.ofFn
    (funext fun s => ?_)))
  rw [LeafProg.dotProgram_run, List.length_map, List.length_range, ← List.sum_toFinset _ List.nodup_range,
    List.toFinset_range, Matrix.mul_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [CombExt.map_range_getD_lt _ _ (Finset.mem_range.1 hq), Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]

end Tables
end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}
open VerificationData (blkProgram_coefTab coefTab)
section Tables

/-- **The vector table of the first letter of a word of length one**: the rows of the labels at their first entry
over the coefficient table of the family at the vectors of the position. -/
theorem vTab_combVops_one (a : Fin V.pieces) {n : ℕ}
    (f : Fin n → Matrix (R.Reg × WordIdx R.letterDim ([a].map V.base)) (R.Reg × Unit) L.K)
    (labs : List (List (ℕ × ℕ))) :
    vTab R f (V.combVops labs 1 [a]) = (LeafProg.vtabProgram L).run (labs.map fun ℓ => V.rowOf a.val ℓ 0,
      [coefTab R f (V.posVec [a]) (V.posDimU [a])]) := by
  unfold combVops
  rw [ite_eq_left (by simp), LeafProg.vtabProgram_run, List.flatMap_singleton, vTab, List.map_map, List.map_map]
  refine List.map_congr_left fun ℓ _ => ?_
  rw [Function.comp_apply, Function.comp_apply, blkProgram_coefTab, ← V.leafVecs_ambLeafCoeff [a] ℓ (by simp)]
  refine congrArg (vBlk R f) (Finset.sum_congr rfl fun q _ => ?_)
  rw [V.getD_rowOf a ℓ 0 q, List.drop_zero]

/-- **The vector table of the first letter of a longer word**: for every `R`-line matrix `G` of the track, the rows of
the labels at their first entry over the coefficient table of the family at the vectors `G ⊗ 1 · p_q` of the
position. -/
theorem vTab_combVops_of_one_lt (a : Fin V.pieces) {n : ℕ}
    (f : Fin n → Matrix (R.Reg × WordIdx R.letterDim ([a].map V.base)) (R.Reg × Unit) L.K)
    (labs : List (List (ℕ × ℕ))) {N : ℕ} (hN : 1 < N) :
    vTab R f (V.combVops labs N [a]) = (LeafProg.vtabProgram L).run (labs.map fun ℓ => V.rowOf a.val ℓ 0,
      ([1] ++ lineUnits R).map fun G => coefTab R f
        (fun q => R.lineInsert (W := WordIdx R.letterDim ([a].map V.base)) G * V.posVec [a] q) (V.posDimU [a])) := by
  obtain ⟨hdim, hvec⟩ := V.combVecs_combTT labs [a]
  unfold combVops
  rw [ite_eq_right (by simp; omega), ite_eq_left (by simp; omega), LeafProg.vtabProgram_run, List.flatMap_map]
  change ((V.combTT labs [a]).2.vops ([1] ++ lineUnits R)).map (vBlk R f) = _
  unfold VTrack.vops
  refine (List.map_flatMap).trans (List.flatMap_congr fun G _ => ?_)
  refine (List.map_ofFn).trans ?_
  rw [List.map_map]
  apply List.ext_getElem (by simp [hdim])
  intro i h1 h2
  have hi : i < labs.length := by simpa using h2
  rw [List.getElem_ofFn, List.getElem_map]
  have e1 := congrArg (fun v => vBlk R f (R.lineInsert G * v)) (hvec i hi)
  refine e1.trans ?_
  rw [List.getD_eq_getElem _ _ hi]
  show vBlk R f (R.lineInsert (W := WordIdx R.letterDim ([a].map V.base)) G * ambVec laws ([a].map V.base) labs[i]) =
    (LeafProg.blkProgram L).run
    (V.rowOf a.val labs[i] 0, coefTab R f (fun q => R.lineInsert G * V.posVec [a] q) (V.posDimU [a]))
  rw [blkProgram_coefTab, ← V.leafVecs_ambLeafCoeff [a] labs[i] (by simp), leafVecs, Matrix.mul_sum]
  refine congrArg (vBlk R f) (Finset.sum_congr rfl fun q _ => ?_)
  rw [V.getD_rowOf a labs[i] 0 q, List.drop_zero, Matrix.mul_smul]

end Tables
end VerShared

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}
section Tables

end Tables

/-! ## The entries of the combs of the static data `combStatic` -/

section Static

variable (V) {d : ℕ} (xs : (b : Fin V.pieces) → ℕ → V.St laws [b]) (Fam : VerFamily V.toLetters) {M : ℕ}
  (eι : Fam.ι ≃ Fin M) (i₀ : Fam.ι)

/-- The family of the first letter `a` at the member `i₀`: all its labels at the corner of the piece. -/
abbrev firstFam (a : Fin V.pieces) :
    Fin (V.leafAllLabels [a]).length → Matrix (R.Reg × WordIdx R.letterDim ([a].map V.base)) (R.Reg × Unit) L.K :=
  (V.memberOf Fam i₀).labelFamily [a] (V.pieceClassCorner Fam i₀ [a]) (V.leafAllLabels [a])

/-- **The values of the first letters** at the member `i₀`, without labels. -/
def fvalTab : List (CVal L) :=
  List.ofFn fun a : Fin V.pieces => V.combFval xs Fam eι (d := d) [] 1 i₀ a

/-- The coefficient tables of the first letters of a word of length one. -/
def vt1Tab : List (List (List (List (List (List L.K))))) :=
  List.ofFn fun a : Fin V.pieces => [coefTab R (V.firstFam Fam i₀ a) (V.posVec [a]) (V.posDimU [a])]

/-- The coefficient tables of the first letters of a longer word, one for each `R`-line matrix of the track. -/
def vtnTab : List (List (List (List (List (List L.K))))) :=
  List.ofFn fun a : Fin V.pieces => ([1] ++ lineUnits R).map fun G => coefTab R (V.firstFam Fam i₀ a)
    (fun q => R.lineInsert (W := WordIdx R.letterDim ([a].map V.base)) G * V.posVec [a] q) (V.posDimU [a])

/-- **The values of the letters as right children** at every member code. -/
def rvalTab : List (List (CVal L)) :=
  List.ofFn fun m : Fin M => List.ofFn fun b : Fin V.pieces => V.combRval xs Fam eι (d := d) (eι.symm m) b

end Static
end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}
section Static
variable (V) {d : ℕ} {M : ℕ}

/-- The templates of the vector schemes of the letters. -/
def vschTab : List (List (List (Term × ℕ))) := List.ofFn fun b : Fin V.pieces => V.vschTmpl b

end Static
end VerShared

namespace VerificationData
open VerShared (vTab_combVops_of_one_lt vTab_combVops_one vschTab)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}
section Static
variable (V) {d : ℕ} (xs : (b : Fin V.pieces) → ℕ → V.St laws [b]) (Fam : VerFamily V.toLetters) {M : ℕ}
  (eι : Fam.ι ≃ Fin M) (i₀ : Fam.ι)

end Static

end VerificationData

end SymPlGH.Evaluation.Odd.Record
