module

public import SymPlGH.Evaluation.Summation.FrameFold
public import SymPlGH.Even.Direct.Compile.CompileProgramBasic

/-!
# The fibres of the readings of the leaves of the support fold

Lemma 12.9 (the leaves of the support fold) with Lemma 12.4 (the fibres of a label congruence of a preserved
relation have witness sets, the label read at a complete assignment). The support of a leaf is a
union of fibres of a reading of the tuple, a function
with finitely many values. The first definitions of the fold (`fibreDefs`) are the domain, an empty union, and, for
every reading in order and every one of its values, the fibre of the domain at the code of the value:

* `foldRel_fibreDefs_dom`, `foldRel_fibreDefs_empty`, `foldRel_fibreDefs`: their relations;
* `fibreDefs_hyps`: the hypotheses of a fold on them, from a frame of the domain, the preservation of the domain, the
  label congruences of the readings and a query program reading the codes;
* `readingPiece`, `readingPiece_iff`: the piece of a leaf at a value of its reading, whose relation is the fibre of the
  reading at the value (the empty union off its list of values);
* `readingQueryProgram`, `readingQueryProgram_run`: the query program, the code of a reading program.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Core
open SymPlGH.Evaluation.Summation (FramePiece FoldDefs FoldDef FibreRef FramePieceRel DefRel FoldDefRel foldRels FoldRel
  FoldHyps foldRel_eq foldRel_fibre foldDefRel_none foldDefRel_some foldRels_append
  getD_foldRels_of_lt length_foldRels)
open SymPlGH.Record (RecordFrameCode RecordFrameFor)
open SymPlGH.Complexity.Structured

section Fibres

variable {n q r : ℕ} {A : Type} (code : A → Fin r)

/-- **The definitions of the fibres of the readings**: the domain, the empty union, and, for every reading (a label and
the list of its values) and every value of its list, the fibre of the domain at the code of the value. -/
def fibreDefs (rds : List (ℕ × List A)) : FoldDefs r :=
  ([([], [])], none) :: ([], none) ::
    rds.flatMap fun lv => lv.2.map fun a => (([] : List FramePiece), some (0, lv.1, code a))

/-- The index of the fibre of the value at `j` of the reading at `i`. -/
def fibreIdx (rds : List (ℕ × List A)) (i j : ℕ) : ℕ := 2 + ((rds.take i).map fun lv => lv.2.length).sum + j

/-- The fibre definitions consist of two headers and one definition per read value. -/
theorem length_fibreDefs (rds : List (ℕ × List A)) :
    (fibreDefs code rds).length = 2 + (rds.map fun lv => lv.2.length).sum := by
  simp only [fibreDefs, List.length_cons, List.length_flatMap, List.length_map]
  omega

/-- The fibre definition at the index of `(i, j)` is the read of the `j`-th value of the `i`-th
level. -/
theorem getElem?_fibreDefs (rds : List (ℕ × List A)) {i j : ℕ} (hi : i < rds.length) (hj : j < rds[i].2.length) :
    (fibreDefs code rds)[fibreIdx rds i j]? = some ([], some (0, rds[i].1, code rds[i].2[j])) := by
  have split : rds = rds.take i ++ rds[i] :: rds.drop (i + 1) := by
    conv_lhs => rw [← List.take_append_drop i rds]
    rw [List.drop_eq_getElem_cons hi]
  have hfm : (rds.flatMap fun lv => lv.2.map fun a => (([] : List FramePiece), some (0, lv.1, code a))) =
      (rds.take i).flatMap (fun lv => lv.2.map fun a => (([] : List FramePiece), some (0, lv.1, code a))) ++
        (rds[i].2.map (fun a => (([] : List FramePiece), some (0, rds[i].1, code a))) ++
          (rds.drop (i + 1)).flatMap fun lv => lv.2.map fun a => (([] : List FramePiece), some (0, lv.1, code a))) := by
    conv_lhs => rw [split]
    rw [List.flatMap_append, List.flatMap_cons]
  have hlen : ((rds.take i).flatMap fun lv =>
      lv.2.map fun a => (([] : List FramePiece), some (0, lv.1, code a))).length =
        ((rds.take i).map fun lv => lv.2.length).sum := by
    rw [List.length_flatMap]
    simp
  unfold fibreDefs fibreIdx
  rw [show 2 + ((rds.take i).map fun lv => lv.2.length).sum + j =
    ((rds.take i).map fun lv => lv.2.length).sum + j + 1 + 1 by omega, List.getElem?_cons_succ, List.getElem?_cons_succ,
    hfm, List.getElem?_append_right (by rw [hlen]; omega), hlen, Nat.add_sub_cancel_left,
    List.getElem?_append_left (by rw [List.length_map]; exact hj)]
  simp [hj]

/-- Every fibre definition after the headers is the read of a value of some level. -/
theorem mem_fibreDefs_tail {rds : List (ℕ × List A)} {df : FoldDef r}
    (h : df ∈ rds.flatMap fun lv => lv.2.map fun a => (([] : List FramePiece), some (0, lv.1, code a))) :
    ∃ lv ∈ rds, ∃ a ∈ lv.2, df = ([], some (0, lv.1, code a)) := by
  obtain ⟨lv, hlv, hdf⟩ := List.mem_flatMap.mp h
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hdf
  exact ⟨lv, hlv, a, ha, rfl⟩

variable (dom : (Fin n → Fin q) → Prop) (base : ℕ → (Fin n → Fin q) → Prop) (lab : ℕ → (Fin n → Fin q) → Fin r)

/-- **The relations of a fold at the definitions of a prefix are those of the prefix.** -/
theorem foldRel_append_of_lt (pre rest : FoldDefs r) {j : ℕ} (hj : j < pre.length) :
    FoldRel dom base lab (pre ++ rest) j = FoldRel dom base lab pre j := by
  unfold FoldRel
  rw [foldRels_append, getD_foldRels_of_lt dom base lab _ _
    (by rw [length_foldRels, List.length_nil, Nat.zero_add]; exact hj)]

/-- **The first definition is the domain.** -/
theorem foldRel_fibreDefs_dom (rds : List (ℕ × List A)) (z : Fin n → Fin q) :
    FoldRel dom base lab (fibreDefs code rds) 0 z ↔ dom z := by
  rw [foldRel_eq dom base lab _ (by simp [fibreDefs])]
  simp [fibreDefs, foldDefRel_none, DefRel, FramePieceRel]

/-- **The second definition is empty.** -/
theorem foldRel_fibreDefs_empty (rds : List (ℕ × List A)) (z : Fin n → Fin q) :
    ¬ FoldRel dom base lab (fibreDefs code rds) 1 z := by
  rw [foldRel_eq dom base lab _ (by simp [fibreDefs])]
  simp [fibreDefs, foldDefRel_none, DefRel]

/-- **The relation of the fibre of a value of a reading**: the domain where the label of the reading is the code of the
value. -/
theorem foldRel_fibreDefs (rds : List (ℕ × List A)) {i j : ℕ} (hi : i < rds.length) (hj : j < rds[i].2.length)
    (z : Fin n → Fin q) :
    FoldRel dom base lab (fibreDefs code rds) (fibreIdx rds i j) z ↔
      dom z ∧ lab rds[i].1 z = code rds[i].2[j] := by
  have hget := getElem?_fibreDefs code rds hi hj
  have hlt : fibreIdx rds i j < (fibreDefs code rds).length := by
    by_contra h
    rw [List.getElem?_eq_none (by omega)] at hget
    simp at hget
  have href : ((fibreDefs code rds)[fibreIdx rds i j]).2 = some (0, rds[i].1, code rds[i].2[j]) := by
    rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hget
    rw [hget]
  rw [foldRel_fibre dom base lab _ hlt href (by unfold fibreIdx; omega)]
  simp only
  rw [foldRel_fibreDefs_dom]

variable {C : Type} {bits : BitEncoding C} {op : Fin q → Fin q → Fin q → Fin q}
  (query : Program ((C × ℕ) × List (Fin q)) (Fin r)
    (prodBitEncoding (prodBitEncoding bits natBitEncoding) (listBitEncoding (finBitEncoding q))) (finBitEncoding r))
  (c : C) (domCode : RecordFrameCode q)

variable [DecidableEq A]

/-- **The piece of a leaf at a value of the reading at `i`**: the fibre of the value, or the empty union off the list of
values of the reading. -/
def readingPiece (rds : List (ℕ × List A)) (i : ℕ) (a : A) : FramePiece :=
  if a ∈ (rds.getD i (0, [])).2 then ([], [fibreIdx rds i ((rds.getD i (0, [])).2.idxOf a)]) else ([], [1])

/-- **The piece of a leaf names a definition of the fibres** and no base relation. -/
theorem readingPiece_lt (rds : List (ℕ × List A)) {i : ℕ} (hi : i < rds.length) (a : A) :
    (readingPiece rds i a).1 = [] ∧ ∀ j ∈ (readingPiece rds i a).2, j < (fibreDefs code rds).length := by
  have hgetD : rds.getD i (0, []) = rds[i] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  unfold readingPiece
  rw [hgetD]
  split_ifs with ha
  · refine ⟨rfl, fun j hj => ?_⟩
    rw [List.mem_singleton] at hj
    subst hj
    have hj' : rds[i].2.idxOf a < rds[i].2.length := List.idxOf_lt_length_iff.mpr ha
    have hget := getElem?_fibreDefs code rds hi hj'
    by_contra h
    rw [List.getElem?_eq_none (by omega)] at hget
    simp at hget
  · refine ⟨rfl, fun j hj => ?_⟩
    rw [List.mem_singleton] at hj
    subst hj
    simp [fibreDefs]

/-- **The relation of the piece of a leaf at a value of its reading**: in the definitions starting with the fibres, the
domain where the reading takes the value, when the reading lies in its list of values on the domain, its label is the
code of the reading on the domain, and the code is injective on the list. -/
theorem readingPiece_iff (rds : List (ℕ × List A)) (rest : FoldDefs r) {i : ℕ} (hi : i < rds.length)
    (read : (Fin n → Fin q) → A) (hmem : ∀ z, dom z → read z ∈ rds[i].2)
    (hlab : ∀ z, dom z → lab rds[i].1 z = code (read z))
    (hinj : ∀ a ∈ rds[i].2, ∀ b ∈ rds[i].2, code a = code b → a = b) (a : A) (z : Fin n → Fin q) :
    (dom z ∧ (∀ b ∈ (readingPiece rds i a).1, base b z) ∧
        ∀ j ∈ (readingPiece rds i a).2, FoldRel dom base lab (fibreDefs code rds ++ rest) j z) ↔
      dom z ∧ read z = a := by
  have hgetD : rds.getD i (0, []) = rds[i] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  unfold readingPiece
  rw [hgetD]
  split_ifs with ha
  · have hj : rds[i].2.idxOf a < rds[i].2.length := List.idxOf_lt_length_iff.mpr ha
    have hlt : fibreIdx rds i (rds[i].2.idxOf a) < (fibreDefs code rds).length := by
      have hget := getElem?_fibreDefs code rds hi hj
      by_contra h
      rw [List.getElem?_eq_none (by omega)] at hget
      simp at hget
    simp only [List.not_mem_nil, false_implies, implies_true, List.mem_singleton, forall_eq, true_and]
    rw [foldRel_append_of_lt dom base lab _ rest hlt, foldRel_fibreDefs code dom base lab rds hi hj,
      List.getElem_idxOf]
    constructor
    · rintro ⟨hz, -, hl⟩
      exact ⟨hz, hinj _ (hmem z hz) _ ha (by rw [← hlab z hz, hl])⟩
    · rintro ⟨hz, rfl⟩
      exact ⟨hz, hz, hlab z hz⟩
  · simp only [List.not_mem_nil, false_implies, implies_true, List.mem_singleton, forall_eq, true_and]
    have hlt : 1 < (fibreDefs code rds).length := by simp [fibreDefs]
    rw [foldRel_append_of_lt dom base lab _ rest hlt]
    constructor
    · rintro ⟨-, h⟩
      exact absurd h (foldRel_fibreDefs_empty code dom base lab rds z)
    · rintro ⟨hz, rfl⟩
      exact absurd (hmem z hz) ha

end Fibres

/-! ## The query program -/

namespace EvenProg

open SymPlGH.Record.Direct.CompileProg (NB)

variable {q r : ℕ} {A : Type} {C : Type} (bits : BitEncoding C) (eA : BitEncoding A)
  (readP : Program ((C × ℕ) × List (Fin q)) A
    (prodBitEncoding (prodBitEncoding bits natBitEncoding) (listBitEncoding (finBitEncoding q))) eA)
  (codeP : Program A (Fin r) eA (finBitEncoding r))

/-- **The query program of the readings**: the code of the reading read at the label and the tuple. -/
def readingQueryProgram : Program ((C × ℕ) × List (Fin q)) (Fin r)
    (prodBitEncoding (prodBitEncoding bits natBitEncoding) (listBitEncoding (finBitEncoding q))) (finBitEncoding r) :=
  codeP.comp readP

/-- Running `readingQueryProgram` codes the read value. -/
@[simp] theorem readingQueryProgram_run (x : (C × ℕ) × List (Fin q)) :
    (readingQueryProgram bits eA readP codeP).run x = codeP.run (readP.run x) := by
  rw [readingQueryProgram, Program.comp_run]

end EvenProg

end SymPlGH.Evaluation.Odd.Record
