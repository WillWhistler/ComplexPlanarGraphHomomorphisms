module

public import SymPlGH.Paper.Section14PlusHidKeysTRun

/-!
# The variable of the expansion read at a variable of the disc, as a program (Lemma 14.36)

The variable of `T` with the key of a variable of `D` (`keyVarMap`) is the index of the token of that key among the
tokens of the keys of `T` (`tokVarIdx`, `keyVarMap_eq_tok`); as a program on the two lists of tokens (`tokVarIdxP`).
With the tokens of the keys of the expansion printed by `keysTP` and those of the disc by a program `kD`, the program
`kappaP` prints the variable of `T` read at the variable of `D` of a query (`kappaP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (TB RB PB ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (lengthProgram lengthProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run ltP ltP_run)

section Generic

variable {I : Type} {eI : BitEncoding I} (tT tD : Program I (List CToken) eI TB) (n v : Program I ℕ eI NB)

/-- **The variable of `T` with the token of the key of the variable `v` of `D`**, among `n` variables of `T`, as a
program (`tokVarIdx`). -/
def tokVarIdxP : Program I (Option ℕ) eI (optionBitEncoding NB) :=
  let ix := (firstIndexFramedList ctokenBits).comp ((getDP v tD keyEmptyTok).fanout tT)
  ifProgram (ltP v (lengthProgram tD))
    (ifProgram (ltP ix n) ((optionSome NB).comp ix) (constant _ (optionBitEncoding NB) none))
    (constant _ (optionBitEncoding NB) none)

@[simp] theorem tokVarIdxP_run (x : I) :
    (tokVarIdxP tT tD n v).run x = tokVarIdx (tT.run x) (tD.run x) (n.run x) (v.run x) := by
  unfold tokVarIdxP tokVarIdx
  by_cases h : v.run x < (tD.run x).length
  · rw [List.getElem?_eq_getElem h]
    simp [h, lengthProgram_run, firstIndexFramedList_run, List.getD_eq_getElem _ _ h, constant_run]
  · rw [List.getElem?_eq_none (by omega)]
    simp [h, lengthProgram_run, constant_run]

/-- **The program reads the variable of `T` with the key of a variable of `D`**, where the lists print the tokens of
the keys and `n` the number of the variables of `T`. -/
theorem tokVarIdxP_keyVarMap {psT psD : List ℕ} (keysT keysD : List PlusVarKey) (x : I)
    (hT : tT.run x = keysT.map keyTok) (hD : tD.run x = keysD.map keyTok) (hn : n.run x = psT.length)
    (w : Fin psD.length) (hv : v.run x = w) :
    (tokVarIdxP tT tD n v).run x = (keyVarMap (psT := psT) keysT keysD w).map Fin.val := by
  rw [tokVarIdxP_run, hT, hD, hn, hv, keyVarMap_eq_tok]

end Generic

section Record

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (CP : Cat.Programs) (KP : K.PlusPrograms)
  {I : Type} {eI : BitEncoding I} (recP : Program I Record eI recordData) (kD : Program I (List CToken) eI TB)
  (v : Program I ℕ eI NB)

/-- **The variable of the expansion read at a variable of the disc**, as a program: the tokens of the keys of the
expansion of the record printed by `recP` (`keysTP`), the tokens of the keys of the disc printed by `kD`. -/
def kappaP : Program I (Option ℕ) eI (optionBitEncoding NB) :=
  tokVarIdxP ((keysTP Cat K CP KP (K.arity + 1)).comp recP) kD
    (lengthProgram ((keysTP Cat K CP KP (K.arity + 1)).comp recP)) v

/-- **The program prints the variable of the expansion with the key of a variable of the disc** (`keyVarMap` at the
keys of the expansion and of the disc), at a record of the run whose nodes below the content of its plane are
distinct, where the keys of the expansion name its variables. -/
theorem kappaP_run {psT psD : List ℕ} (keysD : List PlusVarKey) (x : I) {r : Record} (hr : recP.run x = r)
    (hinv : RunInv K r) (hbelow : (r.below (r.exprs.length + 1) r.rootNode).Nodup)
    (hlen : (Record.textKeys Cat K (rotTextKeys Cat r.program (r.exprLegs K)) r).length = psT.length)
    (hD : kD.run x = keysD.map keyTok) (w : Fin psD.length) (hv : v.run x = w) :
    (kappaP Cat K CP KP recP kD v).run x =
      (keyVarMap (psT := psT) (Record.textKeys Cat K (rotTextKeys Cat r.program (r.exprLegs K)) r) keysD w).map
        Fin.val := by
  have hT : ((keysTP Cat K CP KP (K.arity + 1)).comp recP).run x =
      (Record.textKeys Cat K (rotTextKeys Cat r.program (r.exprLegs K)) r).map keyTok := by
    rw [Program.comp_run, hr, keysTP_run Cat K CP KP r hinv hbelow]
  exact tokVarIdxP_keyVarMap _ _ _ _ _ _ x hT hD (by rw [lengthProgram_run, hT, List.length_map, hlen]) w hv

end Record

end SymPlGH.Paper.Section14Record
