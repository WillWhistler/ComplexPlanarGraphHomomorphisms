module

public import SymPlGH.Even.Direct.Typed.TypedDecoProgram
public import SymPlGH.Even.Direct.LabelledTextLiftsProgram
public import SymPlGH.Even.Direct.Compile.CompileProgramDeco
public import SymPlGH.Even.Direct.Core.CoreListOps
public import SymPlGH.Complexity.Structured.FramedListFlatten

/-!
# The typed decorated word program as a program

Lemmas 14.34 and 14.37, at the lifts of the letters (Lemma 13.25). The typed decorated word
program (`typedDecoProgram`) is the empty node followed by the typed copy of every node at every left lift. The typed
copy of a node reads, besides the node, only the permutations of the words of the earlier nodes, which the table of
the permutations of the words of the program holds (`wordPermTable`, `typedDecoNodeT_eq`). So the typed program is the
empty node followed by the copies of the enumerated nodes at the lifts in their order (`typedDecoProgram_eq`), and it
is computed in polynomial time: the code of the copy of a node from the code of the node, the table and the lift
(`nodeCodeProgram`), mapped over the lifts of every enumerated node and flattened (`typedDecoProgramProgram`,
`typedDecoProgramProgram_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB PB dCB ifProgram ifProgram_run decoCodeProgram decoCodeProgram_run eraseProgram
  eraseProgram_run)
open SymPlGH.Record.Direct.CoreProg (natMulProgram natMulProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run ltP ltP_run addP addP_run isNatProgram isNatProgram_run)

/-! ## The copies of the nodes read off the table of the permutations -/

section Nodes

variable {L : ExactFieldPresentation} {R R' : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters R' R.letters H) (X : CompressedExpansion R.signature) (tl : Letter → H → Letter)

variable (H) in
/-- The lifts in the order of their indices. -/
def liftsList : List H := (List.range (Fintype.card H)).map liftOfIdx

/-- **The typed copy of a decorated node at a lift, read off a table of the permutations of the words**: as
`typedDecoNode`, the permutation of the word of an earlier node read in the table. -/
def typedDecoNodeT (table : List (H × H)) (i : ℕ) (nd : DecoNode) (l : H) : DecoNode :=
  match nd with
  | .empty => .empty
  | .letter p => .letter (tl p.1 l, p.2)
  | .cat j k => .cat (if j < i then typedAddr j l else 0)
      (if k < i then typedAddr k ((if j < i then (table.getD j (1, 1)).1 else 1) * l) else 0)
  | .dual j => .dual (if j < i then typedAddr j ((table.getD j (1, 1)).1⁻¹ * l) else 0)
  | .deco _ j => .deco (typedAddr i l) (if j < i then typedAddr j l else 0)

/-- **At the table of the permutations of the words of the program the copy is the typed copy of the node.** -/
theorem typedDecoNodeT_eq (P : DecoProgram) (i : ℕ) (l : H) :
    typedDecoNodeT tl (wordPermTable T X (eraseDecorated P)) i (P.node i) l =
      typedDecoNode T X.letterOf tl P i l := by
  have ht : ∀ j, ((wordPermTable T X (eraseDecorated P)).getD j (1, 1)).1 =
      wordPerm T.σ (((P.word j).map Prod.fst).map X.letterOf) := fun j => by
    rw [wordPermTable_getD, ← word_eraseDecorated]
    rfl
  unfold typedDecoNode typedDecoNodeT
  rcases P.node i with _ | p | ⟨j, k⟩ | j | ⟨h, j⟩
  · rfl
  · rfl
  · by_cases hj : j < i
    · simp only [decoWordBefore, hj, ↓reduceIte, ht]
    · simp only [decoWordBefore, hj, ↓reduceIte, List.map_nil]
      rfl
  · simp only [ht]
  · rfl

/-- **A list of functions of the quotient and the remainder of a number below a product** is the flattened list of the
lists at the quotients. -/
theorem ofFn_divMod {α : Type} (m : ℕ) (g : ℕ → ℕ → α) : ∀ n : ℕ,
    List.ofFn (fun b : Fin (n * m) => g (b / m) (b % m)) =
      ((List.range n).map fun i => (List.range m).map fun k => g i k).flatten
  | 0 => by simp
  | n + 1 => by
      have hn : (n + 1) * m = n * m + m := by ring
      rw [List.ofFn_congr hn, List.ofFn_add]
      simp only [Fin.val_cast, Fin.val_castLE, Fin.val_natAdd]
      rw [ofFn_divMod m g n, List.range_succ, List.map_append, List.flatten_append]
      congr 1
      · simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
        rw [List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]
        refine List.map_congr_left fun j _ => ?_
        have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le _) j.isLt
        simp only [Function.comp_apply]
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt j.isLt, Nat.zero_add,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]

/-- **The typed decorated program is the empty node followed by the copies of the enumerated nodes at the lifts in
their order**, the copies read off the table of the permutations of the words. -/
theorem typedDecoProgram_eq (P : DecoProgram) :
    typedDecoProgram T X.letterOf tl P = .empty ::
      ((P.mapIdx fun i nd => (i, nd)).map fun x => ((List.range (Fintype.card H)).map liftOfIdx).map fun l =>
        typedDecoNodeT tl (wordPermTable T X (eraseDecorated P)) x.1 x.2 l).flatten := by
  have hmap : (P.mapIdx fun i nd => (i, nd)) = (List.range P.length).map fun i => (i, P.node i) := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_mapIdx, List.getElem_map, List.getElem_range, Prod.mk.injEq, true_and]
      unfold DecoProgram.node
      rw [List.getD_eq_getElem _ _ (by simpa using h1)]
  unfold typedDecoProgram
  rw [List.ofFn_congr (Nat.add_comm 1 (P.length * Fintype.card H)), List.ofFn_succ, hmap, List.map_map]
  simp only [Fin.val_cast, Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.add_one_ne_zero, Nat.add_sub_cancel,
    List.cons.injEq, true_and]
  rw [ofFn_divMod (Fintype.card H) (fun i k => typedDecoNode T X.letterOf tl P i (liftOfIdx k)) P.length]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply, List.map_map]
  refine List.map_congr_left fun k _ => ?_
  exact (typedDecoNodeT_eq T X tl P i (liftOfIdx k)).symm

end Nodes

/-! ## The program -/

section Program

variable {L : ExactFieldPresentation} {R R' : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters R' R.letters H) (X : CompressedExpansion R.signature)
  (letterP : Program (ℕ × Bool) ℕ PB NB) (letter_run : ∀ x, letterP.run x = (X.letterOf x).val)
  (tl : Letter → H → Letter) (tlP : Program (Letter × H) Letter (prodBitEncoding PB (liftBits H)) PB)

/-- The encoding of the input of the copy of a node: the lift, the enumerated node and the table. -/
local notation "NIB" => prodBitEncoding (liftBits H) (prodBitEncoding (prodBitEncoding NB decoNodeBits)
  (liftTableBits H))

/-- **The code of the typed copy of a node** from the lift, the enumerated node and the table of the permutations. -/
def nodeCodeProgram : Program (H × ((ℕ × DecoNode) × List (H × H))) (ℕ × ℕ × ℕ × ℕ × Bool) NIB dCB :=
  let lProgram : Program _ H NIB (liftBits H) := projectFirst _ _
  let iP : Program _ ℕ NIB NB := (projectFirst NB decoNodeBits).comp ((projectFirst _ _).comp (projectSecond _ _))
  let tabP : Program _ (List (H × H)) NIB (liftTableBits H) := (projectSecond _ _).comp (projectSecond _ _)
  let c : Program _ (ℕ × ℕ × ℕ × ℕ × Bool) NIB dCB :=
    decoCodeProgram.comp ((projectSecond NB decoNodeBits).comp ((projectFirst _ _).comp (projectSecond _ _)))
  let tag : Program _ ℕ NIB NB := (projectFirst NB _).comp c
  let a1 : Program _ ℕ NIB NB := (projectFirst NB _).comp ((projectSecond NB _).comp c)
  let a2 : Program _ ℕ NIB NB := (projectFirst NB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp c))
  let a3 : Program _ ℕ NIB NB := (projectFirst NB _).comp ((projectSecond NB _).comp ((projectSecond NB _).comp
    ((projectSecond NB _).comp c)))
  let o : Program _ Bool NIB BB := (projectSecond NB BB).comp ((projectSecond NB _).comp ((projectSecond NB _).comp
    ((projectSecond NB _).comp c)))
  let zero : Program _ ℕ NIB NB := constant _ NB 0
  let fls : Program _ Bool NIB BB := constant _ BB false
  let code (t x y z : Program _ ℕ NIB NB) (b : Program _ Bool NIB BB) :
      Program _ (ℕ × ℕ × ℕ × ℕ × Bool) NIB dCB := t.fanout (x.fanout (y.fanout (z.fanout b)))
  let mulH (x y : Program _ H NIB (liftBits H)) : Program _ H NIB (liftBits H) :=
    (ofFiniteDomain (prodBitEncoding (liftBits H) (liftBits H)) (liftBits H) fun z : H × H => z.1 * z.2).comp
      (x.fanout y)
  let permAt (j : Program _ ℕ NIB NB) : Program _ H NIB (liftBits H) :=
    (projectFirst (liftBits H) (liftBits H)).comp (getDP j tabP (1, 1))
  let addr (j : Program _ ℕ NIB NB) (l : Program _ H NIB (liftBits H)) : Program _ ℕ NIB NB :=
    addP (constant _ NB 1) (addP (natMulProgram j (constant _ NB (Fintype.card H)))
      ((ofFiniteDomain (liftBits H) NB fun z : H => ((Fintype.equivFin H z : Fin _) : ℕ)).comp l))
  let before (j : Program _ ℕ NIB NB) (x : Program _ ℕ NIB NB) : Program _ ℕ NIB NB := ifProgram (ltP j iP) x zero
  let tlv : Program _ Letter NIB PB := tlP.comp ((a1.fanout o).fanout lProgram)
  ifProgram (isNatProgram tag 1) (code (constant _ NB 1) ((projectFirst NB BB).comp tlv) a2 a3 ((projectSecond NB BB).comp tlv))
    (ifProgram (isNatProgram tag 2) (code (constant _ NB 2) (before a1 (addr a1 lProgram))
        (before a2 (addr a2 (mulH (ifProgram (ltP a1 iP) (permAt a1) (constant _ (liftBits H) 1)) lProgram))) zero fls)
      (ifProgram (isNatProgram tag 3) (code (constant _ NB 3)
          (before a1 (addr a1 (mulH ((ofFiniteDomain (liftBits H) (liftBits H) fun z : H => z⁻¹).comp (permAt a1))
            lProgram))) zero zero fls)
        (ifProgram (isNatProgram tag 4) (code (constant _ NB 4) (addr iP lProgram) (before a2 (addr a2 lProgram)) zero fls)
          (code zero zero zero zero fls))))

variable (htl : ∀ x l, tlP.run (x, l) = tl x l)
include htl

/-- **The code program gives the code of the typed copy of the node.** -/
theorem nodeCodeProgram_run (l : H) (i : ℕ) (nd : DecoNode) (table : List (H × H)) :
    (nodeCodeProgram tlP).run (l, ((i, nd), table)) = decoNodeCode (typedDecoNodeT tl table i nd l) := by
  rcases nd with _ | ⟨⟨x, o⟩, ⟨y, z⟩⟩ | ⟨j, k⟩ | j | ⟨h, j⟩
  · simp [nodeCodeProgram, decoNodeCode, typedDecoNodeT]
  · simp [nodeCodeProgram, decoNodeCode, typedDecoNodeT, htl]
  · by_cases hj : j < i <;> by_cases hk : k < i <;>
      simp [nodeCodeProgram, decoNodeCode, typedDecoNodeT, hj, hk, typedAddr]
  · by_cases hj : j < i <;> simp [nodeCodeProgram, decoNodeCode, typedDecoNodeT, hj, typedAddr]
  · by_cases hj : j < i <;> simp [nodeCodeProgram, decoNodeCode, typedDecoNodeT, hj, typedAddr]

/-- **The typed copy of a node** as a program. -/
def typedNodeProgram : Program (H × ((ℕ × DecoNode) × List (H × H))) DecoNode NIB decoNodeBits :=
  Program.ofEncodedWord decoNodeBits ((encodeAsBits dCB).comp (nodeCodeProgram tlP))
    (fun x => typedDecoNodeT tl x.2.2 x.2.1.1 x.2.1.2 x.1) fun x => by
      obtain ⟨l, ⟨i, nd⟩, table⟩ := x
      simp only [Program.comp_run, encodeAsBits_run, nodeCodeProgram_run tl tlP htl]
      rfl

/-- **The typed copies of an enumerated node at every lift**, in the order of the lifts, read off the table. -/
def typedBlockProgram : Program ((ℕ × DecoNode) × List (H × H)) (List DecoNode)
    (prodBitEncoding (prodBitEncoding NB decoNodeBits) (liftTableBits H)) (listBitEncoding decoNodeBits) :=
  (mapFramedList (typedNodeProgram tl tlP htl)).comp
    ((attachRetainedToFramedList (liftBits H)
        (prodBitEncoding (prodBitEncoding NB decoNodeBits) (liftTableBits H))).comp
      ((constant _ (listBitEncoding (liftBits H)) (liftsList H)).fanout (Program.identity _)))

/-- **The typed decorated word program as a program** (`typedDecoProgram`): the empty node, then the typed copies of the
enumerated nodes at the lifts, read off the table of the permutations of the words of the program. -/
def typedDecoProgramProgram : Program DecoProgram DecoProgram decoProgramBits decoProgramBits :=
  (consFramedList decoNodeBits).comp ((constant _ decoNodeBits .empty).fanout
    ((flattenFramedList decoNodeBits).comp ((mapFramedList (typedBlockProgram tl tlP htl)).comp
      ((attachRetainedToFramedList (prodBitEncoding NB decoNodeBits) (liftTableBits H)).comp
        ((enumerateFramedList decoNodeBits).fanout
          ((wordPermTableProgram T X letterP letter_run).comp eraseProgram))))))

/-- **The program computes the typed decorated word program.** -/
theorem typedDecoProgramProgram_run (P : DecoProgram) :
    (typedDecoProgramProgram T X letterP letter_run tl tlP htl).run P = typedDecoProgram T X.letterOf tl P := by
  rw [typedDecoProgram_eq T X tl P]
  simp only [typedDecoProgramProgram, Program.comp_run, Program.fanout_run, constant_run, consFramedList_run,
    flattenFramedList_run, mapFramedList_run, attachRetainedToFramedList_run, enumerateFramedList_run,
    wordPermTableProgram_run, eraseProgram_run, List.map_map, List.cons.injEq, true_and]
  congr 1
  refine List.map_congr_left fun x _ => ?_
  simp only [Function.comp_apply, typedBlockProgram, typedNodeProgram, liftsList, Program.comp_run, Program.fanout_run,
    constant_run, mapFramedList_run, attachRetainedToFramedList_run, Program.identity_run, List.map_map]
  rfl

end Program

end SymPlGH.Record.Direct
