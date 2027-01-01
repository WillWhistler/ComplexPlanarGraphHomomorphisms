module

public import SymPlGH.Paper.Section14PlusFoldQueryProgramsOffsets

/-!
# Lemma 14.36, a finite table on a word program

A single pass over nodes evaluates any finite table with leaf, concatenation,
repeated endpoint and dual operations. The parameter at a node is finite. It
can include the two name offsets and the lift of a child. The program keeps
one table entry per node, even for a word with exponentially many letters.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record.WrapNodes

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Decorations
  SymPlGH.Evaluation.Odd.Record SymPlGH.Record.Direct
open SymPlGH.Record.Direct.CompileProg (NB ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (inProgram inProgram_run entProgram entProgram_run
  lengthProgram lengthProgram_run mapWithProgram mapWithProgram_run idxsProgram idxsProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run isNatProgram isNatProgram_run ltP ltP_run
  andBP andBP_run appP appP_run singleProgram singleProgram_run)

variable {E V : Type} (z : V) (leaf : E → V) (join : E → V → V → V) (reuse rev : E → V → V)

def eval (tab : List V) (e : NodeC × E) : V :=
  if e.1.1 = 1 then leaf e.2
  else if e.1.1 = 2 then
    (if e.1.2.1 < tab.length ∧ e.1.2.2 < tab.length then join e.2 (tab.getD e.1.2.1 z) (tab.getD e.1.2.2 z)
      else if e.1.2.1 < tab.length ∧ e.1.2.2 = tab.length then reuse e.2 (tab.getD e.1.2.1 z) else z)
  else if e.1.1 = 3 then (if e.1.2.1 < tab.length then rev e.2 (tab.getD e.1.2.1 z) else z)
  else z

def push (tab : List V) (e : NodeC × E) : List V := tab ++ [eval z leaf join reuse rev tab e]

variable (D : RibbonDiagram) (p : ℕ → E) (val : ℕ → V)

def Spec : Prop := ∀ i, val i =
  match D.progNode i with
  | .empty => z
  | .leaf => leaf (p i)
  | .cat a b =>
      if a < i ∧ b < i then join (p i) (val a) (val b)
      else if a < i ∧ b = i then reuse (p i) (val a) else z
  | .dual a => if a < i then rev (p i) (val a) else z

theorem push_fold (h : Spec z leaf join reuse rev D p val) (N : ℕ) :
    ((List.range N).map (fun i => ((D.nodes.map PNode.code).getD i (0,0,0), p i))).foldl
        (push z leaf join reuse rev) [] = (List.range N).map val := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.foldl_append, ih, List.map_append]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, push]
    congr 2
    rw [h N, npNodes_code_getD]
    simp only [eval, List.length_map, List.length_range]
    cases D.progNode N with
    | empty => simp [PNode.code]
    | leaf => simp [PNode.code]
    | cat a b =>
      simp only [PNode.code]
      by_cases h₁ : a < N
      · by_cases h₂ : b < N
        · simp [h₁, h₂]
        · simp [h₁, h₂]
      · simp [h₁]
    | dual a => by_cases h₁ : a < N <;> simp [PNode.code, h₁]

variable [Fintype E] [Fintype V] {I : Type} {eI : BitEncoding I}
  (nodesP : Program I (List NodeC) eI (listBitEncoding NodeB))
  (pP : Program (I × ℕ) E (prodBitEncoding eI NB) (finTypeBits E))

abbrev entB (E : Type) [Fintype E] := prodBitEncoding NodeB (finTypeBits E)

/-- The table update appends exactly one value. -/
def pushP : Program (List V × (NodeC × E)) (List V)
    (prodBitEncoding (listBitEncoding (finTypeBits V)) (entB E)) (listBitEncoding (finTypeBits V)) :=
  let tab : Program _ (List V) _ (listBitEncoding (finTypeBits V)) := projectFirst _ _
  let c : Program _ NodeC _ NodeB := (projectFirst _ _).comp (projectSecond _ _)
  let t : Program _ ℕ _ NB := (projectFirst _ _).comp c
  let a : Program _ ℕ _ NB := (projectFirst _ _).comp ((projectSecond _ _).comp c)
  let b : Program _ ℕ _ NB := (projectSecond _ _).comp ((projectSecond _ _).comp c)
  let l : Program _ E _ (finTypeBits E) := (projectSecond _ _).comp (projectSecond _ _)
  let n := lengthProgram tab
  let L := getDP a tab z
  let R := getDP b tab z
  let v : Program _ V _ (finTypeBits V) :=
    ifProgram (isNatProgram t 1) ((ofFiniteDomain _ _ leaf).comp l)
      (ifProgram (isNatProgram t 2)
        (ifProgram (andBP (ltP a n) (ltP b n))
          ((ofFiniteDomain _ _ (fun x => join x.1 x.2.1 x.2.2)).comp (l.fanout (L.fanout R)))
          (ifProgram (andBP (ltP a n) (equal.comp (b.fanout n)))
            ((ofFiniteDomain _ _ (fun x => reuse x.1 x.2)).comp (l.fanout L)) (constant _ _ z)))
        (ifProgram (isNatProgram t 3) (ifProgram (ltP a n)
          ((ofFiniteDomain _ _ (fun x => rev x.1 x.2)).comp (l.fanout L)) (constant _ _ z))
          (constant _ _ z)))
  appP tab (singleProgram v)

theorem pushP_run (tab : List V) (e : NodeC × E) :
    (pushP z leaf join reuse rev).run (tab,e) = push z leaf join reuse rev tab e := by
  simp only [pushP, appP_run, singleProgram_run, ifProgram_run, isNatProgram_run, andBP_run, ltP_run,
    lengthProgram_run, getDP_run, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    ofFiniteDomain_run, constant_run, push, eval, equal_run]
  congr 2
  split_ifs <;> simp_all

theorem pushP_size (tab : List V) (e : NodeC × E) :
    (listBitEncoding (finTypeBits V)).size ((pushP z leaf join reuse rev).run (tab, e)) ≤
      (listBitEncoding (finTypeBits V)).size tab + 0 * (entB E).size e +
        (2 * (finBitEncodingUniformBound (Fintype.card V) + 1)) := by
  rw [pushP_run, push, lsize_snoc]
  have := finTypeBits_size_le V (eval z leaf join reuse rev tab e)
  omega

def tableP : Program I (List V) eI (listBitEncoding (finTypeBits V)) :=
  (linFold (listBitEncoding (finTypeBits V)) (entB E) (pushP z leaf join reuse rev) 0 _
      (pushP_size z leaf join reuse rev)).comp
    ((constant _ _ []).fanout (mapWithProgram ((idxsProgram NodeB).comp nodesP)
      ((getDP (entProgram NB) (inProgram nodesP) (0,0,0)).fanout
        (pP.comp ((projectSecond _ _).fanout (entProgram NB))))))

theorem tableP_getD (h : Spec z leaf join reuse rev D p val) (x : I)
    (hn : nodesP.run x = D.nodes.map PNode.code) (hp : ∀ i, pP.run (x, i) = p i) (Y : ℕ) :
    ((tableP z leaf join reuse rev nodesP pP).run x).getD Y z = val Y := by
  simp only [tableP, Program.comp_run, Program.fanout_run, constant_run, linFold_run, mapWithProgram_run,
    idxsProgram_run, getDP_run, entProgram_run, inProgram_run, projectSecond_run, hn, hp, List.foldl_map,
    List.length_map, pushP_run]
  have H := push_fold z leaf join reuse rev D p val h D.nodes.length
  rw [List.foldl_map] at H
  rw [H]
  by_cases hy : Y < D.nodes.length
  · rw [List.getD_eq_getElem _ _ (by simpa using hy)]
    simp
  · rw [List.getD_eq_default _ _ (by simpa using hy), h Y]
    have hy' : D.progNode Y = .empty := by
      unfold RibbonDiagram.progNode
      rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hy)]
    rw [hy']


end SymPlGH.Paper.Section14Record.WrapNodes
