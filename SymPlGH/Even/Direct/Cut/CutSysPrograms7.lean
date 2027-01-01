module

public import SymPlGH.Even.Direct.Cut.CutSysPrograms6
public import SymPlGH.Even.Direct.CodedSystemPrograms

/-!
# The pieces across the ribbons and the coordinates of the ends as programs

Lemma 14.23 (the interval calculation from numbers, in polynomial time). The pieces across all ribbons
come port by port (`ribbonsP`); the coordinate of an end is read off the sizes of the blocks, the owner of its word
found by a search over the vertices (`ownerOf_eq_search`, `endOwnProgram`, `endTermProgram`, `endPosCP`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CutGraph

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Algorithm.Bands SymPlGH.Evaluation.Odd.Record
open SymPlGH.NativeOwner
open SymPlGH.Record.Direct.CompileProg (NB BB PB RB WPB MSB tableB ifProgram ifProgram_run optCase optCase_run kindProgram CPB
  cPsB cutAllIvProgram cutAllIvProgram_run withGapsOnProgram withGapsOnProgram_run overrideAllProgram overrideAllProgram_run ofCodedProgram ofCodedProgram_run
  sysBE shiftBy appCP appCP_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run sumNP sumNP_run
  enumProgram enumProgram_run flatMapWithProgram flatMapWithProgram_run filterWithProgram filterWithProgram_run takeP takeP_run memP memP_run zipP
  zipP_run natMulProgram natMulProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run addP addP_run subP subP_run isNatProgram isNatProgram_run
  singleProgram singleProgram_run consP consP_run)
open SymPlGH.Record.Direct.JoinProg (jCtxB cNret cNret_run cRbProgram cRbProgram_run jctxProgram jctxProgram_run PieceB)

/-! ## The pieces across all ribbons -/

/-- **The pieces across the ribbons of all ports**, from the data with the table of the vertices. -/
def ribbonsP : Program SC (List (CPiece CutCode)) SCB (cPsB cutCodeBits) :=
  let z : Program SC SC SCB SCB := Program.identity _
  flatMapWithProgram (enumProgram (xVerts (sndK (sndK z)))) (flatMapWithProgram (enumProgram (sndK (sndK (entProgram _)))) ribbonP)

/-- Running the ribbons program returns the pieces across all ribbons. -/
theorem ribbonsP_run {rail : Letter → Bool} {listOne : ℕ → Bool} {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ}
    (TP : TablePieces listOne tsrc) (x : CSIn) (cl : List ℕ × List ℕ) :
    ribbonsP.run ((List.range x.1.1.2.2.length).map (vrecC rail x.1 TP x.2.1 x.2.2.1), ((sizesC rail x.1, cl), x)) =
      (List.range x.1.1.2.2.length).flatMap fun v => (List.range (vertexAt x.1 v).2.length).flatMap
        (ribbonC rail x.1 x.2.2.2.1 (rdOf x.2.2.2.2.2.2.2) v) := by
  simp only [ribbonsP, flatMapWithProgram_run, enumProgram_run, sndK_run, Program.identity_run, xVerts_run, entProgram_run]
  rw [mapIdx_pair_eq_range _ (.inl 0, []), List.flatMap_map]
  refine List.flatMap_congr fun v hv => ?_
  have hva : x.1.1.2.2.getD v (.inl 0, []) = vertexAt x.1 v := rfl
  simp only [hva]
  rw [mapIdx_pair_eq_range _ (0, false), List.flatMap_map]
  refine List.flatMap_congr fun k hk => ?_
  exact ribbonProgram_run TP x (List.mem_range.mp hv) (List.mem_range.mp hk) cl

/-! ## The owner of a word and the coordinates of the ends -/

/-- Whether a vertex is an owner reading a word. -/
def ownsAddr (w : ℕ) (vert : MacroVertex) : Bool :=
  match vert.1 with
  | .inr r => decide (w ∈ r.addresses)
  | .inl _ => false

/-- The recipe of an owner. -/
def recipeOf (vert : MacroVertex) : Expr :=
  match vert.1 with
  | .inr r => r
  | .inl _ => .identity 0

/-- The head of a conditional filter map is the mapped head of the filter. -/
theorem head?_filterMap_ite {α β : Type} (P : α → Bool) (g : α → β) : ∀ l : List α,
    (l.filterMap fun a => if P a then some (g a) else none).head? = (l.filter P).head?.map g
  | [] => rfl
  | a :: l => by
      by_cases h : P a = true
      · simp [h]
      · simp only [List.filterMap_cons, h, Bool.false_eq_true, ↓reduceIte, List.filter_cons]
        exact head?_filterMap_ite P g l

/-- **The owner of a word by a search over the vertices.** -/
theorem ownerOf_eq_search (p : MacroState) (w : ℕ) : ownerOf p w =
    (((p.1.2.2.mapIdx fun v a => (v, a)).filter fun vv => ownsAddr w vv.2).head?).map
      fun vv => (vv.1, recipeOf vv.2) := by
  unfold ownerOf
  rw [List.filterMap_congr (g := fun v => if ownsAddr w (vertexAt p v) then some (v, recipeOf (vertexAt p v))
      else none) rfl ?h, head?_filterMap_ite, mapIdx_pair_eq_range _ (.inl 0, []), List.filter_map, List.head?_map,
    Option.map_map]
  · rfl
  case h =>
    intro v _
    unfold ownsAddr recipeOf
    cases (vertexAt p v).1 <;> simp

section Ends

variable {I : Type} {eI : BitEncoding I} (railP : Program (ℕ × Bool) Bool (prodBitEncoding NB BB) BB)

/-- **The recipe of an owner as a program.** -/
def recipeOfProgram (vert : Program I MacroVertex eI macroVertexBits) : Program I Expr eI exprBits :=
  optCase ((projectSecond _ _).comp (kindProgram.comp (fstK vert))) (.identity 0) (entProgram exprBits)
    (constant _ exprBits (.identity 0))

/-- Running the program `recipeOfProgram vert` on `i` returns `recipeOf (vert.run i)`. -/
@[simp] theorem recipeOfProgram_run (vert : Program I MacroVertex eI macroVertexBits) (i : I) :
    (recipeOfProgram vert).run i = recipeOf (vert.run i) := by
  unfold recipeOfProgram recipeOf
  rw [optCase_run]
  cases h : (vert.run i).1 with
  | inl c => simp [kindProgram, h]
  | inr r => simp [kindProgram, h]

/-- **Whether a vertex is an owner reading a word as a program.** -/
def ownsAddrProgram (w : Program I ℕ eI NB) (vert : Program I MacroVertex eI macroVertexBits) : Program I Bool eI BB :=
  optCase ((projectSecond _ _).comp (kindProgram.comp (fstK vert))) (.identity 0)
    (memP (inProgram w) (addrsP (entProgram exprBits))) (constant _ BB false)

/-- Running the program `ownsAddrProgram w vert` on `i` returns `ownsAddr (w.run i) (vert.run i)`. -/
@[simp] theorem ownsAddrProgram_run (w : Program I ℕ eI NB) (vert : Program I MacroVertex eI macroVertexBits) (i : I) :
    (ownsAddrProgram w vert).run i = ownsAddr (w.run i) (vert.run i) := by
  unfold ownsAddrProgram ownsAddr
  rw [optCase_run]
  cases h : (vert.run i).1 with
  | inl c => simp [kindProgram, h]
  | inr r => simp [kindProgram, h]

/-- **The coordinate of an end of a letter of an owner as a program** (`endPosC` at `.own y b`), from the data with
the sizes of the blocks. -/
def endOwnProgram (sb : Program I SB eI sBB) (y : Program I (ℕ × ℕ) eI (prodBitEncoding NB NB)) (b : Program I Bool eI BB) :
    Program I ℕ eI NB :=
  let x := sndK sb
  let found : Program I (Option (ℕ × MacroVertex)) eI (optionBitEncoding (prodBitEncoding NB macroVertexBits)) :=
    (selectOptionalFramedList _).comp ((natProgram 0).fanout (filterWithProgram (enumProgram (xVerts x))
      (ownsAddrProgram (inProgram (fstK y)) (sndK (entProgram (prodBitEncoding NB macroVertexBits))))))
  let vv : Program (_ × I) (ℕ × MacroVertex) (prodBitEncoding (prodBitEncoding NB macroVertexBits) eI) _ := entProgram _
  let jc := (jctxProgram railP).comp ((xWs (inProgram x)).fanout (recipeOfProgram (sndK vv)))
  optCase found (0, (.inl 0, []))
    (addP (addP (sumTakeProgram (fstK vv) (fstK (fstK (inProgram sb)))) (ifProgram (inProgram b) (cNret jc) (natProgram 0)))
      (cRbProgram jc (fstK (inProgram y)) (sndK (inProgram y))))
    (natProgram 0)

/-- **The coordinate of a port position as a program** (`endPosC` at `.term v k i`). -/
def endTermProgram (sb : Program I SB eI sBB) (v k j : Program I ℕ eI NB) : Program I ℕ eI NB :=
  let x := sndK sb
  let ports : Program I (List (ℕ × Bool)) eI RB := sndK (getDP v (xVerts x) (.inl 0, []))
  addP (addP (sumTakeProgram v (fstK (fstK sb)))
    (sumNP (mapWithProgram (takeP k ports) (ribLenProgram (inProgram (sndK (sndK (fstK sb)))) (inProgram (xTab x)) (fstK (entProgram PB)))))) j

/-- The code of an end computed from the input (the same bits). -/
def endCodeProgram (e : Program I CEnd eI cEndBits) : Program I (ℕ × ℕ × ℕ × ℕ) eI cEndCodeBits :=
  Program.ofEncodedWord cEndCodeBits ((encodeAsBits cEndBits).comp e) (fun i => (e.run i).code) fun _ => rfl

/-- Running the program `endCodeProgram e` on `i` returns `(e.run i).code`. -/
@[simp] theorem endCodeProgram_run (e : Program I CEnd eI cEndBits) (i : I) : (endCodeProgram e).run i = (e.run i).code := rfl

/-- **The coordinate of an end as a program** (`endPosC`). -/
def endPosCP (sb : Program I SB eI sBB) (e : Program I CEnd eI cEndBits) : Program I ℕ eI NB :=
  let c := endCodeProgram e
  ifProgram (isNatProgram (fstK c) 0)
    (endOwnProgram railP sb ((fstK (sndK c)).fanout (fstK (sndK (sndK c)))) (isNatProgram (sndK (sndK (sndK c))) 1))
    (endTermProgram sb (fstK (sndK c)) (fstK (sndK (sndK c))) (sndK (sndK (sndK c))))

/-- Running the owned end program returns the coordinate of the owned end. -/
theorem endOwnProgram_run (sb : Program I SB eI sBB) (y : Program I (ℕ × ℕ) eI (prodBitEncoding NB NB))
    (b : Program I Bool eI BB) (i : I) (cl : List ℕ × List ℕ) (x : CSIn)
    (hsb : sb.run i = ((sizesC railP.run x.1, cl), x)) :
    (endOwnProgram railP sb y b).run i = endPosC railP.run x.1 (.own (y.run i) (b.run i)) := by
  simp only [endOwnProgram, endPosC]
  rw [ownerOf_eq_search, optCase_run]
  simp only [Program.comp_run, Program.fanout_run, natProgram_run, selectOptionalFramedList_run, filterWithProgram_run,
    ownsAddrProgram_run, inProgram_run, fstK_run, sndK_run, entProgram_run, enumProgram_run, xVerts_run, hsb, ← List.head?_eq_getElem?]
  cases (List.filter (fun vv : ℕ × MacroVertex => ownsAddr (y.run i).1 vv.2) (x.1.1.2.2.mapIdx fun v a => (v, a))).head?
    with
  | none => rfl
  | some vv =>
      simp only [Option.map_some, addP_run, sumTakeProgram_run, fstK_run, inProgram_run, entProgram_run, hsb, ifProgram_run, cNret_run,
        Program.comp_run, Program.fanout_run, jctxProgram_run, xWs_run, recipeOfProgram_run, sndK_run, natProgram_run, cRbProgram_run]
      rfl

/-- Running the terminal end program returns the coordinate of the terminal end. -/
theorem endTermProgram_run (sb : Program I SB eI sBB) (v k j : Program I ℕ eI NB) (i : I) (x : CSIn)
    (hsb : sb.run i = ((sizesC railP.run x.1, (cntsS railP.run x.1, lensS x.1)), x)) :
    (endTermProgram sb v k j).run i = endPosC railP.run x.1 (.term (v.run i) (k.run i) (j.run i)) := by
  have hlen : ∀ q : ℕ × Bool, (lensS x.1).getD (((x.1.1.2.1).lookup q.1).getD 0) 0 = portLen x.1 q :=
    fun q => (portLen_eq q).symm
  simp only [endTermProgram, addP_run, sumTakeProgram_run, sumNP_run, mapWithProgram_run, takeP_run, ribLenProgram_run, inProgram_run, fstK_run,
    sndK_run, entProgram_run, getDP_run, xVerts_run, xTab_run, hsb, endPosC, hlen]
  rfl

/-- Running the end coordinate program returns the coordinate of the end. -/
theorem endPosCP_run (sb : Program I SB eI sBB) (e : Program I CEnd eI cEndBits) (i : I) (x : CSIn)
    (hsb : sb.run i = ((sizesC railP.run x.1, (cntsS railP.run x.1, lensS x.1)), x)) :
    (endPosCP railP sb e).run i = endPosC railP.run x.1 (e.run i) := by
  unfold endPosCP
  rw [ifProgram_run]
  cases he : e.run i with
  | own y b =>
      simp only [isNatProgram_run, fstK_run, endCodeProgram_run, he, CEnd.code, decide_true, ↓reduceIte]
      rw [endOwnProgram_run railP sb _ _ i _ x hsb]
      simp only [Program.fanout_run, fstK_run, sndK_run, endCodeProgram_run, he, CEnd.code, isNatProgram_run]
      cases b <;> rfl
  | term v k j =>
      simp only [isNatProgram_run, fstK_run, endCodeProgram_run, he, CEnd.code, show (1 : ℕ) ≠ 0 by omega, decide_false,
        Bool.false_eq_true, ↓reduceIte]
      rw [endTermProgram_run railP sb _ _ _ i x hsb]
      simp only [fstK_run, sndK_run, endCodeProgram_run, he, CEnd.code]

end Ends

end SymPlGH.Record.Direct.CutGraph
