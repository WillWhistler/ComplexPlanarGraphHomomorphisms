module

public import SymPlGH.Evaluation.Odd.Record.Corner.CornerCombSplits

/-!
# The compressed corner algebras along a comb: the flags and the derived tables of a node

Lemma 15.24 (on a neutral list $C_I=D_I H_I D_I$ is used with the full restricted tracial metric,
and independent columns of this product are kept; an operator stored by matrix elements $F=B^*TB$ has the
action matrix $G^{-1}F$, so the inverse Gram is multiplied in at each joined index when matrix elements are
used).

`combPost_semTab`: **on the tables of a family `f` at the extra keys of a node** (the identity, the candidate keys
`Cops` and the passage keys `piList Pi`), when the candidate and the passage keys map the span of `f` to itself, the
post-join step `combPost` flags the identity and the candidates by the Gram matrix of their stacked operators
(`OpJoin.opJoinProgram`, `opJoinProgram_correct`) and prints the tables of `f` at the products of the flagged keys with
the passage keys in the layout `derList` (`OpProd.mulTabProgram`, `mulTabProgram_correct`); the record of the node is
its number of static keys, its number of candidates and its letter, its flags, and the flags and coordinates appended
to those of the left child.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Statement
open RecordDatum JoinAlg JoinCore JoinProg
open scoped BigOperators

namespace CombExt

/-- Flattening a list over its positions. -/
theorem flatMap_range_getD {α : Type} {m : ℕ} (l : List (Fin m)) (F : ℕ → List α) :
    ((List.range l.length).flatMap fun e => F ((l.map Fin.val)[e]?.getD 0)) = l.flatMap fun o => F o.val := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, List.flatMap_cons]
    simp only [List.map_cons, List.getElem?_cons_zero, Option.getD_some, List.getElem?_cons_succ]
    rw [ih]

/-- Mapping `G` over the projection list of `Pi` gives the projection list of `G ∘ Pi`. -/
theorem piList_map {M M' : Type} {p d : ℕ} (Pi : Fin p → Fin d → Fin d → M) (G : M → M') :
    (piList Pi).map G = piList fun a k' k => G (Pi a k' k) := by
  unfold piList
  simp only [List.map_flatMap, List.map_map, Function.comp_def]

/-- Reading a list at all its positions and mapping by `G` is mapping the list by `G`. -/
theorem map_finRange_getD {M M' : Type} (l : List M) (x : M) (G : M → M') :
    (List.finRange l.length).map (fun π => G (l.getD π.val x)) = l.map G := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk]
  rw [List.getD_eq_getElem _ _ (by simpa using h1)]

/-- Flattening `H` over the positions of a list is flattening `H` over the list. -/
theorem flatMap_finRange_get {α β : Type} (l : List α) (H : α → List β) :
    ((List.finRange l.length).flatMap fun c => H (l.get c)) = l.flatMap H := by
  conv_rhs => rw [← List.ofFn_get l, List.ofFn_eq_map]
  rw [List.flatMap_map]

section Post

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws) {w : List (Fin R.letters)}

local notation "c₀" => Fintype.card R.Reg

/-- The flagged keys among `ops` on a family `f`: the flagged columns of the Gram matrix of the stacked operators
(`opJoinProgram_correct`). -/
abbrev opSel {k : ℕ} (f : Fin k → Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K)
    (ops : List (Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K)) : List (Fin ops.length) :=
  sel₁ (blocksOf R (fun o => opStack R (VerificationData.selFam f) (ops.get o)) 1)

/-- The coordinates of every key of `ops` over the flagged ones on a family `f` (`opJoinProgram_correct`). -/
abbrev opCoordL {k : ℕ} (f : Fin k → Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K)
    (ops : List (Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K)) : List (List L.K) :=
  List.ofFn fun o => List.ofFn
    ((gramMat R (VerificationData.selFam fun o => opStack R (VerificationData.selFam f) (ops.get o)))⁻¹ *ᵥ
      fun k => trForm R (VerificationData.selFam (fun o => opStack R (VerificationData.selFam f) (ops.get o)) k)
        (opStack R (VerificationData.selFam f) (ops.get o)))

end Post

end CombExt

end SymPlGH.Evaluation.Odd.Record
