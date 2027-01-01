module

public import SymPlGH.Evaluation.Odd.Record.LeafFamiliesAt
public import SymPlGH.Evaluation.Odd.Record.KeyListsAt
public import SymPlGH.Evaluation.Odd.Record.LeafValues

@[expose] public section

attribute [local simp] Function.swap

/-!
# The values of the leaves of a tree of intervals at the members of a family, and their program

Lemma 15.24 (at a leaf of fixed dimension, the matrix is stored for each pair of boundary indices), Theorem 15.20 (the
constants of the record), Lemma 15.17.

The values of a leaf of at most one piece at the member `i` of a family (`PhaseWire.leafValAt`) are the tables of the
family of its flagged labels at `i` (`PhaseWire.leafFamAt`) at the keys of the leaf at `i`, its vector tables at the
vectors `G ⊗ 1 · v e` of the leaf of a vector track, and its labels; with them the leaf is valid at `i`
(`PhaseWire.foldValid_leafAt`). With the members numbered by `ι ≃ Fin M`, the program `PhaseWire.leafProgramAt`
reads, from the codes of the pieces of the leaf, the code of its member and the rows of the coefficients of the track,
the tables, the labels and the numbers `(f_j^* (G ⊗ 1) p_q)(t, t')` from a fixed table of constants indexed by the
word and the member (`PhaseWire.leafTableAt`), and forms the combinations (`PhaseWire.leafProgramAt_run`).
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

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace PhaseWire

open VerificationData (LeafConst leafConstBits keyOfWord rowsCoeff)
open VerShared (VTrack wordOfKey wordOfKey_keyOfWord keyOfWord_lt keyOfWord_eq vBlk_leafVecs)

variable {V : VerShared R laws} {A : PhaseAction V} (Wa : PhaseWire A) (F : PhaseFamily A)
  {M : ℕ} (eι : F.ι ≃ Fin M) (Γ : List (Matrix (R.Reg × Unit) (R.Reg × Unit) L.K))

/-- **The family of a leaf** at a member: the projected ambient vectors of its flagged labels. -/
abbrev leafFamAt (i : F.ι) (U : List (Fin V.pieces)) :
    Fin ((F.F i).leafLabels U).length → Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) (R.Reg × Unit) L.K :=
  PhaseComp.labelFamily U ((F.F i).pieceClassCorner U) ((F.F i).leafLabels U)

/-- **The values of a leaf** at the member `i`, for the leaf of a vector track with `k` vectors and coefficients `cf`:
the tables of its family at the keys of the leaf at `i`, its vector tables at the vectors `G ⊗ 1 · v e`, its
labels. -/
def leafValAt (i : F.ι) (U : List (Fin V.pieces)) (k : ℕ) (cf : ℕ → ℕ → L.K) : NodeVal L.K :=
  (semTab R (leafFamAt F i U) (Wa.keysAt F i (.leaf U)),
    vTab R (leafFamAt F i U) ((VTrack.leaf (V := V) U k cf).vops Γ), (F.F i).leafLabels U)

variable {Wa F}

/-- **A leaf of at most one piece with its values is valid at every member** (Section 15): on a word read at the
member, its family is the family of its node at the corner of every class map. -/
theorem foldValid_leafAt (hA : A.Laws) (hAL : ∀ i, (F.F i).ActionLaws) (i : F.ι) {U : List (Fin V.pieces)}
    (hU : U.length ≤ 1) {Cl : Type} [Fintype Cl] [DecidableEq Cl] (cls : Fin U.length → Cl) (k : ℕ)
    (cf : ℕ → ℕ → L.K) :
    PhaseFamily.FoldValid F i U cls (.leaf U (Wa.leafValAt F Γ i U k cf) (Wa.keysAt F i (.leaf U))
      ((VTrack.leaf (V := V) U k cf).vops Γ)) := by
  refine .leaf i U cls _ _ _ ?_ (fun ℓ hℓ => (F.F i).length_of_mem_leafLabels hℓ) fun hl D hD => ?_
  · exact List.ne_nil_of_length_pos (by rw [length_keysAt]; omega)
  · obtain rfl := (F.F i).eq_pieceClassCorner hU hl cls D hD
    exact ⟨(F.F i).isNodeFamily_leafLabels hA (hAL i) hU, rfl, rfl, (F.F i).linearIndependent_leafLabels U⟩

variable (Wa F)

/-- **The coefficient tables of a leaf** at a member: for every line matrix `G` of `Γ`, the numbers
`(f_j^* (G ⊗ 1) p_q)(t, t')` over the codes `q` of the position, at `[G][j][t][t'][q]`. -/
def leafCoeffsAt (i : F.ι) (U : List (Fin V.pieces)) : List (List (List (List (List L.K)))) :=
  Γ.map fun G => List.ofFn fun j => List.ofFn fun t => List.ofFn fun s =>
    (List.range (V.posDimU U)).map fun q =>
      (R.adj (leafFamAt F i U j) * (R.lineInsert (W := WordIdx R.letterDim (U.map V.base)) G * V.posVec U q))
        ((Fintype.equivFin R.Reg).symm t, ()) ((Fintype.equivFin R.Reg).symm s, ())

/-- **The constants of a leaf** at a key of a word and a code of a member. -/
def leafConstAt (w m : ℕ) : LeafConst L.K :=
  if hm : m < M then
    ((semTab R (leafFamAt F (eι.symm ⟨m, hm⟩) (V.wordOfKey w))
        (Wa.keysAt F (eι.symm ⟨m, hm⟩) (.leaf (V.wordOfKey w))),
        (F.F (eι.symm ⟨m, hm⟩)).leafLabels (V.wordOfKey w)),
      leafCoeffsAt F Γ (eι.symm ⟨m, hm⟩) (V.wordOfKey w))
  else (([], []), [])

/-- **The table of the constants of the leaves**, by the key of the word and the code of the member. -/
def leafTableAt : List (List (LeafConst L.K)) :=
  (List.range (V.pieces + 1)).map fun w => (List.range M).map fun m => leafConstAt Wa F eι Γ w m

/-- **The program of the values of a leaf** from the codes of its pieces, the code of its member and the rows of the
coefficients of the track. -/
def leafProgramAt : Program ((List ℕ × ℕ) × List (List (recPres L).K)) (NodeVal (recPres L).K)
    (prodBitEncoding (prodBitEncoding NL NB) (LeafProg.KLL L)) (nodeValBits (recPres L)) :=
  let I := prodBitEncoding (prodBitEncoding NL NB) (LeafProg.KLL L)
  let ws : Program _ (List ℕ) I NL := (projectFirst NL NB).comp (projectFirst _ (LeafProg.KLL L))
  let m : Program _ ℕ I NB := (projectSecond NL NB).comp (projectFirst _ (LeafProg.KLL L))
  let rows : Program _ (List (List (recPres L).K)) I (LeafProg.KLL L) := projectSecond _ (LeafProg.KLL L)
  let key : Program _ ℕ I NB := kAdd (kAt ws (kConst 0)) (kLength ws)
  let row : Program _ (List (LeafConst (recPres L).K)) I (listBitEncoding (leafConstBits (L := L))) :=
    (getAt (listBitEncoding (leafConstBits (L := L))) []).comp
      (key.fanout (constant I (listBitEncoding (listBitEncoding (leafConstBits (L := L)))) (leafTableAt Wa F eι Γ)))
  let cst : Program _ (LeafConst (recPres L).K) I (leafConstBits (L := L)) :=
    (getAt (leafConstBits (L := L)) (([], []), [])).comp (m.fanout row)
  let tl := (projectFirst (prodBitEncoding (LeafProg.K5 L) labelsBits) (LeafProg.K5 L)).comp cst
  let tabs := (projectFirst (LeafProg.K5 L) labelsBits).comp tl
  let labs := (projectSecond (LeafProg.K5 L) labelsBits).comp tl
  let T := (projectSecond (prodBitEncoding (LeafProg.K5 L) labelsBits) (LeafProg.K5 L)).comp cst
  tabs.fanout (((LeafProg.vtabProgram L).comp (rows.fanout T)).fanout labs)

variable {Wa F}

/-- **The vector table of a leaf from its coefficient rows** (`vtabProgram`): the vector tables of the family of the leaf at
the member at the vectors `G ⊗ 1 · v e` of the leaf of the track whose coefficients are the rows. -/
theorem vtabProgram_leafCoeffsAt (i : F.ι) (U : List (Fin V.pieces)) (rows : List (List L.K)) :
    (LeafProg.vtabProgram L).run (rows, leafCoeffsAt F Γ i U) =
      vTab R (leafFamAt F i U) ((VTrack.leaf (V := V) U rows.length (rowsCoeff rows)).vops Γ) := by
  have hR : vTab R (leafFamAt F i U) ((VTrack.leaf (V := V) U rows.length (rowsCoeff rows)).vops Γ) =
      Γ.flatMap fun G => List.ofFn fun b : Fin rows.length =>
        vBlk R (leafFamAt F i U)
          (R.lineInsert (W := WordIdx R.letterDim (U.map V.base)) G * V.leafVecs U (rowsCoeff rows) b) := by
    show List.map (vBlk R (leafFamAt F i U)) (Γ.flatMap fun G => List.ofFn fun b : Fin rows.length =>
      R.lineInsert (W := WordIdx R.letterDim (U.map V.base)) G * V.leafVecs U (rowsCoeff rows) b) = _
    rw [List.map_flatMap]
    refine List.flatMap_congr fun G _ => ?_
    rw [List.map_ofFn]
    rfl
  rw [hR, LeafProg.vtabProgram_run]
  simp only [leafCoeffsAt, List.flatMap_map]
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

/-- **The constants at the key of a word of at most one piece and the code of a member.** -/
theorem leafConstAt_word (i : F.ι) {U : List (Fin V.pieces)} (hU : U.length ≤ 1) :
    leafConstAt Wa F eι Γ (keyOfWord (U.map Fin.val)) (eι i).val =
      ((semTab R (leafFamAt F i U) (Wa.keysAt F i (.leaf U)), (F.F i).leafLabels U), leafCoeffsAt F Γ i U) := by
  unfold leafConstAt
  rw [dite_eq_left (eι i).isLt]
  simp only [Fin.eta]
  rw [Equiv.symm_apply_apply, wordOfKey_keyOfWord hU]

/-- **The program of the values of a leaf computes them** (Section 15): at the codes of a word of at most one
piece and of a member, and rows of coefficients, the values at the member of the leaf of the track with these
rows. -/
theorem leafProgramAt_run (i : F.ι) {U : List (Fin V.pieces)} (hU : U.length ≤ 1) (rows : List (List L.K)) :
    (leafProgramAt Wa F eι Γ).run ((U.map Fin.val, (eι i).val), rows) =
      Wa.leafValAt F Γ i U rows.length (rowsCoeff rows) := by
  simp only [leafProgramAt, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, kAdd_run,
    kAt_run, kLength_run, constant_run, selectFramedListGetD_run]
  rw [keyOfWord_eq hU]
  have hk := keyOfWord_lt (V := V) (U := U)
  simp only [leafTableAt, List.getElem?_map, List.getElem?_range hk, List.getElem?_range (eι i).isLt,
    Option.map_some, Option.getD_some]
  rw [leafConstAt_word eι Γ i hU]
  exact Prod.ext rfl (Prod.ext (vtabProgram_leafCoeffsAt Γ i U rows) rfl)

end PhaseWire

end SymPlGH.Evaluation.Odd.Record
