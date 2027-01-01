module

public import SymPlGH.Evaluation.Odd.Record.LeafFamilies
public import SymPlGH.Evaluation.Odd.Record.KeyPrograms

@[expose] public section

attribute [local simp] Function.swap

/-!
# The values of the leaves of a tree of intervals, and their program

Lemma 15.24 (at a leaf of fixed dimension, the matrix is stored for each pair of boundary indices), Theorem 15.20 (the
constants of the record).

The values of a leaf of at most one piece at a member (`leafVal`) are the tables of the family of its flagged labels
(`leafFam`) at the keys of all members, its vector tables at the vectors `G ⊗ 1 · v e` of the leaf of a vector track,
and its labels; with them the leaf is valid at the member (`foldValid_leaf`). The vector table of a leaf is linear in
the coefficients of the track: its entries are `∑_q A(e, q) · (f_j^* (G ⊗ 1) p_q)(t, t')`, `p_q` the vectors of the
position (`vBlk_leafVecs`). The program `leafProgram` reads, from the codes of the pieces of the leaf, the code of the
member and the rows of the coefficients, the tables, the labels and the numbers `(f_j^* (G ⊗ 1) p_q)(t, t')` from a
fixed table of constants of the record (`leafTable`), and forms the combinations (`leafProgram_run`).

* `leafFam`, `leafVal`, `foldValid_leaf`, `vBlk_leafVecs`.
* `LeafProg.dotProgram`, `LeafProg.blkProgram`, `LeafProg.vtabProgram`: the dot product, the blocks and the vector tables of a leaf;
  `rowsCoeff`, `vtabProgram_leafCoeffs`: the vector tables of a leaf from the rows of its coefficients.
* `keyOfWord`, `wordOfKey`, `leafCoeffs`, `leafConst`, `leafTable`, `leafProgram`, `leafProgram_run`.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Statement SymPlGH.Complexity SymPlGH.Complexity.Structured
open RecordDatum JoinCore JoinProg KeyProg
open scoped BigOperators

local notation "NB" => natBitEncoding
local notation "NL" => listBitEncoding natBitEncoding

/-! ## Programs on the coefficients of a leaf -/

namespace LeafProg

variable (L : ExactFieldPresentation)

/-- The encoding of the field. -/
abbrev KB : BitEncoding (recPres L).K := (recPres L).bitEncoding
/-- Lists of field values. -/
abbrev KL : BitEncoding (List (recPres L).K) := listBitEncoding (KB L)
/-- Lists of lists. -/
abbrev KLL : BitEncoding (List (List (recPres L).K)) := listBitEncoding (KL L)
/-- Three levels. -/
abbrev K3 : BitEncoding (List (List (List (recPres L).K))) := listBitEncoding (KLL L)
/-- Four levels. -/
abbrev K4 : BitEncoding (List (List (List (List (recPres L).K)))) := listBitEncoding (K3 L)
/-- Five levels. -/
abbrev K5 : BitEncoding (List (List (List (List (List (recPres L).K))))) := listBitEncoding (K4 L)

/-- **The dot product** `∑_{q < |b|} a_q b_q`, the entries of `a` beyond its length being `0`. -/
def dotProgram : Program (List (recPres L).K × List (recPres L).K) (recPres L).K (prodBitEncoding (KL L) (KL L)) (KB L) :=
  let X := prodBitEncoding (KL L) (KL L)
  let q : Program (ℕ × _) ℕ (prodBitEncoding NB X) NB := projectFirst NB X
  let a := (projectFirst (KL L) (KL L)).comp (projectSecond NB X)
  let b := (projectSecond (KL L) (KL L)).comp (projectSecond NB X)
  (recPres L).fieldListSum.comp (mapOver ((rangeLen (KB L)).comp (projectSecond (KL L) (KL L)))
    ((recPres L).multiplicationProgram.comp (((getAt (KB L) 0).comp (q.fanout a)).fanout
      ((getAt (KB L) 0).comp (q.fanout b)))))

/-- The dot product program computes `Σ_q a_q b_q` over the length of `b`. -/
theorem dotProgram_run (a b : List (recPres L).K) :
    (dotProgram L).run (a, b) = ((List.range b.length).map fun q => a.getD q 0 * b.getD q 0).sum := by
  simp only [dotProgram, Program.comp_run, mapOver_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    rangeLen_run, selectFramedListGetD_run, Presentation.fieldListSum_run, List.getD_eq_getElem?_getD]
  rfl

/-- **The block of a row of coefficients** over a table of coefficient lists: `T_{j t t'} ↦ ∑_q a_q T_{j t t' q}`. -/
def blkProgram : Program (List (recPres L).K × List (List (List (List (recPres L).K))))
    (List (List (List (recPres L).K))) (prodBitEncoding (KL L) (K4 L)) (K3 L) :=
  let X := prodBitEncoding (KL L) (K4 L)
  let X₁ := prodBitEncoding (K3 L) X
  let X₂ := prodBitEncoding (KLL L) X₁
  let row : Program (List (recPres L).K × _) (List (recPres L).K) (prodBitEncoding (KL L) X₂) (KL L) :=
    (projectFirst (KL L) (K4 L)).comp ((projectSecond (K3 L) X).comp ((projectSecond (KLL L) X₁).comp
      (projectSecond (KL L) X₂)))
  mapOver (projectSecond (KL L) (K4 L)) (mapOver (projectFirst (K3 L) X) (mapOver (projectFirst (KLL L) X₁)
    ((dotProgram L).comp (row.fanout (projectFirst (KL L) X₂)))))

/-- The block program takes the dot product of `a` with every vector of the table. -/
theorem blkProgram_run (a : List (recPres L).K) (T : List (List (List (List (recPres L).K)))) :
    (blkProgram L).run (a, T) = T.map fun Tj => Tj.map fun Tjt => Tjt.map fun v => (dotProgram L).run (a, v) := by
  simp only [blkProgram, mapOver_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run]

/-- **The vector table of a leaf** from the rows of coefficients and one coefficient table for each line matrix:
the blocks of all rows at the first table, then at the second, and so on. -/
def vtabProgram : Program (List (List (recPres L).K) × List (List (List (List (List (recPres L).K)))))
    (List (List (List (List (recPres L).K)))) (prodBitEncoding (KLL L) (K5 L)) (K4 L) :=
  let X := prodBitEncoding (KLL L) (K5 L)
  let X₁ := prodBitEncoding (K4 L) X
  (flattenFramedList (K3 L)).comp (mapOver (projectSecond (KLL L) (K5 L))
    (mapOver ((projectFirst (KLL L) (K5 L)).comp (projectSecond (K4 L) X))
      ((blkProgram L).comp ((projectFirst (KL L) X₁).fanout ((projectFirst (K4 L) X).comp (projectSecond (KL L) X₁))))))

/-- The vector table program applies the block program to every row and every block of the table. -/
theorem vtabProgram_run (rows : List (List (recPres L).K)) (T : List (List (List (List (List (recPres L).K))))) :
    (vtabProgram L).run (rows, T) = T.flatMap fun Tg => rows.map fun a => (blkProgram L).run (a, Tg) := by
  simp only [vtabProgram, Program.comp_run, mapOver_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    flattenFramedList_run, List.flatMap_def]

end LeafProg

namespace VerificationData
open VerShared (VTrack)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

/-! ## The values of a leaf -/

section Leaves

variable (Fam : VerFamily V.toLetters) {M : ℕ} (eι : Fam.ι ≃ Fin M)
  (Γ : List (Matrix (R.Reg × Unit) (R.Reg × Unit) L.K))

variable (V) in
/-- **The family of a leaf** at a member: the projected ambient vectors of its flagged labels. -/
abbrev leafFam (i : Fam.ι) (U : List (Fin V.pieces)) :
    Fin (V.leafLabels Fam i U).length → Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) (R.Reg × Unit) L.K :=
  (V.memberOf Fam i).labelFamily U (V.pieceClassCorner Fam i U) (V.leafLabels Fam i U)

variable (V) in
/-- **The values of a leaf** at a member, for the leaf of a vector track with `k` vectors and coefficients `A`: the
tables of its family at the keys of all members, its vector tables at the vectors `G ⊗ 1 · v e`, its labels. -/
def leafVal (i : Fam.ι) (U : List (Fin V.pieces)) (k : ℕ) (A : ℕ → ℕ → L.K) : NodeVal L.K :=
  (semTab R (V.leafFam Fam i U) (V.allKeysOf Fam eι (.leaf U)),
    vTab R (V.leafFam Fam i U) ((VTrack.leaf (V := V) U k A).vops Γ), V.leafLabels Fam i U)

/-- **A leaf of at most one piece with its values is valid at every member** (Section 15): its family is the
family of its node at the corner of every class map. -/
theorem foldValid_leaf (hM : ∀ i, (V.memberOf Fam i).ActMul) (hM0 : 0 < M) (i : Fam.ι) {U : List (Fin V.pieces)}
    (hU : U.length ≤ 1) {C : Type} [Fintype C] [DecidableEq C] (cls : Fin U.length → C) (k : ℕ)
    (A : ℕ → ℕ → L.K) :
    FoldValid Fam i U cls (.leaf U (V.leafVal Fam eι Γ i U k A) (V.allKeysOf Fam eι (.leaf U))
      ((VTrack.leaf (V := V) U k A).vops Γ)) := by
  refine .leaf i U cls _ _ _ ?_ (fun ℓ hℓ => V.length_of_mem_leafLabels Fam i hℓ) fun D hD => ?_
  · refine List.ne_nil_of_length_pos ?_
    rw [length_allKeysOf]
    exact Nat.mul_pos hM0 (codeCount_pos _)
  · obtain rfl := V.eq_pieceClassCorner Fam i hU cls D hD
    exact ⟨V.isNodeFamily_leafLabels Fam i (hM i) hU, rfl, rfl, V.linearIndependent_leafLabels Fam i U⟩

end Leaves
end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}
section Leaves
variable {M : ℕ} (Γ : List (Matrix (R.Reg × Unit) (R.Reg × Unit) L.K))

/-- **The vector block of a vector of a leaf** is linear in the coefficients of the track. -/
theorem vBlk_leafVecs (U : List (Fin V.pieces)) {n : ℕ}
    (f : Fin n → Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) (R.Reg × Unit) L.K)
    (G : Matrix (R.Reg × Unit) (R.Reg × Unit) L.K) (A : ℕ → ℕ → L.K) (e : ℕ) :
    vBlk R f (R.lineInsert (W := WordIdx R.letterDim (U.map V.base)) G * V.leafVecs U A e) =
      List.ofFn fun j => List.ofFn fun t => List.ofFn fun s => ∑ q ∈ Finset.range (V.posDimU U),
        A e q * (R.adj (f j) * (R.lineInsert (W := WordIdx R.letterDim (U.map V.base)) G * V.posVec U q))
          ((Fintype.equivFin R.Reg).symm t, ()) ((Fintype.equivFin R.Reg).symm s, ()) := by
  unfold vBlk leafVecs
  refine congrArg List.ofFn (funext fun j => congrArg List.ofFn (funext fun t => congrArg List.ofFn
    (funext fun s => ?_)))
  rw [Matrix.mul_sum, Matrix.mul_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]

end Leaves
end VerShared

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}
section Leaves
variable (Fam : VerFamily V.toLetters) {M : ℕ} (eι : Fam.ι ≃ Fin M)
  (Γ : List (Matrix (R.Reg × Unit) (R.Reg × Unit) L.K))

/-! ## The constants of the leaves and the program -/

/-- The constants of a leaf: its tables and labels, and its coefficient tables. -/
abbrev LeafConst (K : Type) := (Tab K × List (List (ℕ × ℕ))) × List (List (List (List (List K))))

/-- The encoding of the constants of a leaf. -/
abbrev leafConstBits : BitEncoding (LeafConst (recPres L).K) :=
  prodBitEncoding (prodBitEncoding (LeafProg.K5 L) labelsBits) (LeafProg.K5 L)

end Leaves
end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}
section Leaves
variable {M : ℕ} (Γ : List (Matrix (R.Reg × Unit) (R.Reg × Unit) L.K))

variable (V) in
/-- **The word of a key**: the empty word at `0`, the piece `w - 1` at `w ≥ 1` (the empty word off range). -/
def wordOfKey (w : ℕ) : List (Fin V.pieces) :=
  if h : 0 < w ∧ w - 1 < V.pieces then [⟨w - 1, h.2⟩] else []

end Leaves
end VerShared

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}
section Leaves
variable (Fam : VerFamily V.toLetters) {M : ℕ} (eι : Fam.ι ≃ Fin M)
  (Γ : List (Matrix (R.Reg × Unit) (R.Reg × Unit) L.K))

/-- The key of a word of at most one piece: `0` for the empty word, `P + 1` for the piece `P`. -/
def keyOfWord : List ℕ → ℕ
  | [] => 0
  | p :: _ => p + 1

end Leaves
end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}
open VerificationData (keyOfWord)
section Leaves
variable {M : ℕ} (Γ : List (Matrix (R.Reg × Unit) (R.Reg × Unit) L.K))

/-- The word of the key of a word of length at most one is the word. -/
theorem wordOfKey_keyOfWord : ∀ {U : List (Fin V.pieces)}, U.length ≤ 1 → V.wordOfKey (keyOfWord (U.map Fin.val)) = U
  | [], _ => by simp [wordOfKey, keyOfWord]
  | [P], _ => by simp [wordOfKey, keyOfWord, P.isLt]
  | _ :: _ :: _, h => absurd h (by simp)

/-- The key of a word is at most the number of pieces. -/
theorem keyOfWord_lt : ∀ {U : List (Fin V.pieces)}, keyOfWord (U.map Fin.val) < V.pieces + 1
  | [] => Nat.succ_pos _
  | P :: _ => Nat.succ_lt_succ P.isLt

end Leaves
end VerShared

namespace VerificationData
open VerShared (VTrack vBlk_leafVecs)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}
section Leaves
variable (Fam : VerFamily V.toLetters) {M : ℕ} (eι : Fam.ι ≃ Fin M)
  (Γ : List (Matrix (R.Reg × Unit) (R.Reg × Unit) L.K))

variable (V) in
/-- **The coefficient tables of a leaf**: for every line matrix `G` of `Γ`, the numbers
`(f_j^* (G ⊗ 1) p_q)(t, t')` over the codes `q` of the position, at `[G][j][t][t'][q]`. -/
def leafCoeffs (i : Fam.ι) (U : List (Fin V.pieces)) : List (List (List (List (List L.K)))) :=
  Γ.map fun G => List.ofFn fun j => List.ofFn fun t => List.ofFn fun s =>
    (List.range (V.posDimU U)).map fun q =>
      (R.adj (V.leafFam Fam i U j) * (R.lineInsert (W := WordIdx R.letterDim (U.map V.base)) G * V.posVec U q))
        ((Fintype.equivFin R.Reg).symm t, ()) ((Fintype.equivFin R.Reg).symm s, ())

variable (V) in
/-- **The constants of a leaf** at a key of a word and a code of a member. -/
def leafConst (w m : ℕ) : LeafConst L.K :=
  if hm : m < M then
    ((semTab R (V.leafFam Fam (eι.symm ⟨m, hm⟩) (V.wordOfKey w))
        (V.allKeysOf Fam eι (.leaf (V.wordOfKey w))), V.leafLabels Fam (eι.symm ⟨m, hm⟩) (V.wordOfKey w)),
      V.leafCoeffs Fam Γ (eι.symm ⟨m, hm⟩) (V.wordOfKey w))
  else (([], []), [])

variable (V) in
/-- **The table of the constants of the leaves**, by the key of the word and the code of the member. -/
def leafTable : List (List (LeafConst L.K)) :=
  (List.range (V.pieces + 1)).map fun w => (List.range M).map fun m => V.leafConst Fam eι Γ w m

variable (V) in
/-- **The program of the values of a leaf** from the codes of its pieces, the code of its member and the rows of the
coefficients of the track. -/
def leafProgram : Program ((List ℕ × ℕ) × List (List (recPres L).K)) (NodeVal (recPres L).K)
    (prodBitEncoding (prodBitEncoding NL NB) (LeafProg.KLL L)) (nodeValBits (recPres L)) :=
  let I := prodBitEncoding (prodBitEncoding NL NB) (LeafProg.KLL L)
  let ws : Program _ (List ℕ) I NL := (projectFirst NL NB).comp (projectFirst _ (LeafProg.KLL L))
  let m : Program _ ℕ I NB := (projectSecond NL NB).comp (projectFirst _ (LeafProg.KLL L))
  let rows : Program _ (List (List (recPres L).K)) I (LeafProg.KLL L) := projectSecond _ (LeafProg.KLL L)
  let key : Program _ ℕ I NB := kAdd (kAt ws (kConst 0)) (kLength ws)
  let row : Program _ (List (LeafConst (recPres L).K)) I (listBitEncoding (leafConstBits (L := L))) :=
    (getAt (listBitEncoding (leafConstBits (L := L))) []).comp
      (key.fanout (constant I (listBitEncoding (listBitEncoding (leafConstBits (L := L)))) (V.leafTable Fam eι Γ)))
  let cst : Program _ (LeafConst (recPres L).K) I (leafConstBits (L := L)) :=
    (getAt (leafConstBits (L := L)) (([], []), [])).comp (m.fanout row)
  let tl := (projectFirst (prodBitEncoding (LeafProg.K5 L) labelsBits) (LeafProg.K5 L)).comp cst
  let tabs := (projectFirst (LeafProg.K5 L) labelsBits).comp tl
  let labs := (projectSecond (LeafProg.K5 L) labelsBits).comp tl
  let T := (projectSecond (prodBitEncoding (LeafProg.K5 L) labelsBits) (LeafProg.K5 L)).comp cst
  tabs.fanout (((LeafProg.vtabProgram L).comp (rows.fanout T)).fanout labs)

/-- **The coefficient rows of a leaf as a table**: `A(e, q)` is the entry `q` of the row `e`, `0` off range. -/
def rowsCoeff (rows : List (List L.K)) : ℕ → ℕ → L.K := fun e q => (rows.getD e []).getD q 0

/-- **The vector table of a leaf from its coefficient rows** (`vtabProgram`): the vector tables of the family of the leaf at
the vectors `G ⊗ 1 · v e` of the leaf of the track whose coefficients are the rows. -/
theorem vtabProgram_leafCoeffs (i : Fam.ι) (U : List (Fin V.pieces)) (rows : List (List L.K)) :
    (LeafProg.vtabProgram L).run (rows, V.leafCoeffs Fam Γ i U) =
      vTab R (V.leafFam Fam i U) ((VTrack.leaf (V := V) U rows.length (rowsCoeff rows)).vops Γ) := by
  have hR : vTab R (V.leafFam Fam i U) ((VTrack.leaf (V := V) U rows.length (rowsCoeff rows)).vops Γ) =
      Γ.flatMap fun G => List.ofFn fun b : Fin rows.length =>
        vBlk R (V.leafFam Fam i U)
          (R.lineInsert (W := WordIdx R.letterDim (U.map V.base)) G * V.leafVecs U (rowsCoeff rows) b) := by
    show List.map (vBlk R (V.leafFam Fam i U)) (Γ.flatMap fun G => List.ofFn fun b : Fin rows.length =>
      R.lineInsert (W := WordIdx R.letterDim (U.map V.base)) G * V.leafVecs U (rowsCoeff rows) b) = _
    rw [List.map_flatMap]
    refine List.flatMap_congr fun G _ => ?_
    rw [List.map_ofFn]
    rfl
  rw [hR, LeafProg.vtabProgram_run]
  simp only [leafCoeffs, List.flatMap_map]
  refine List.flatMap_congr fun G _ => ?_
  conv_lhs => rw [← List.ofFn_get rows, List.map_ofFn]
  refine congrArg List.ofFn (funext fun b => ?_)
  rw [Function.comp_apply, LeafProg.blkProgram_run, vBlk_leafVecs]
  simp only [List.map_ofFn, Function.comp_def]
  refine congrArg List.ofFn (funext fun j => congrArg List.ofFn (funext fun t => congrArg List.ofFn
    (funext fun s => ?_)))
  rw [LeafProg.dotProgram_run, List.length_map, List.length_range, list_sum_map_range]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hq' : q < V.posDimU U := Finset.mem_range.mp hq
  simp only [rowsCoeff, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hq', Option.map_some,
    Option.getD_some, List.getElem?_eq_getElem b.isLt, List.get_eq_getElem]

end Leaves
end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}
open VerificationData (keyOfWord)
section Leaves
variable {M : ℕ} (Γ : List (Matrix (R.Reg × Unit) (R.Reg × Unit) L.K))

/-- For a word of length at most one, its first value plus its length is its key. -/
theorem keyOfWord_eq {U : List (Fin V.pieces)} (hU : U.length ≤ 1) :
    (U.map Fin.val).getD 0 0 + (U.map Fin.val).length = keyOfWord (U.map Fin.val) := by
  match U, hU with
  | [], _ => rfl
  | [P], _ => rfl
  | _ :: _ :: _, h => exact absurd h (by simp)

end Leaves
end VerShared

namespace VerificationData
open VerShared (keyOfWord_eq keyOfWord_lt wordOfKey_keyOfWord)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}
section Leaves
variable (Fam : VerFamily V.toLetters) {M : ℕ} (eι : Fam.ι ≃ Fin M)
  (Γ : List (Matrix (R.Reg × Unit) (R.Reg × Unit) L.K))

/-- **The constants at the key of a word of at most one piece and the code of a member.** -/
theorem leafConst_word (i : Fam.ι) {U : List (Fin V.pieces)} (hU : U.length ≤ 1) :
    V.leafConst Fam eι Γ (keyOfWord (U.map Fin.val)) (eι i).val =
      ((semTab R (V.leafFam Fam i U) (V.allKeysOf Fam eι (.leaf U)), V.leafLabels Fam i U),
        V.leafCoeffs Fam Γ i U) := by
  unfold leafConst
  rw [dite_eq_left (eι i).isLt]
  simp only [Fin.eta]
  rw [Equiv.symm_apply_apply, wordOfKey_keyOfWord hU]

/-- **The program of the values of a leaf computes them** (Section 15): at the codes of a word of at most one
piece and of a member, and rows of coefficients, the values of the leaf of the track with these rows. -/
theorem leafProgram_run (i : Fam.ι) {U : List (Fin V.pieces)} (hU : U.length ≤ 1) (rows : List (List L.K)) :
    (V.leafProgram Fam eι Γ).run ((U.map Fin.val, (eι i).val), rows) =
      V.leafVal Fam eι Γ i U rows.length (rowsCoeff rows) := by
  simp only [leafProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, kAdd_run,
    kAt_run, kLength_run, constant_run, selectFramedListGetD_run]
  rw [keyOfWord_eq hU]
  have hk := keyOfWord_lt (V := V.toShared) (U := U)
  simp only [leafTable, List.getElem?_map, List.getElem?_range hk, List.getElem?_range (eι i).isLt, Option.map_some,
    Option.getD_some]
  rw [leafConst_word Fam eι Γ i hU]
  exact Prod.ext rfl (Prod.ext (vtabProgram_leafCoeffs Fam Γ i U rows) rfl)

end Leaves

end VerificationData

end SymPlGH.Evaluation.Odd.Record
