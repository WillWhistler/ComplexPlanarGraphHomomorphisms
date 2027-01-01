module

public import SymPlGH.Paper.Section14RecordPlusEntryConversion

/-!
# The proposal of the conversion from the values at the legs (Section 14.10; Lemma 14.37)

The proposal of the conversion of the tuples (`propP` of `conversionP`) proposes at every query the values of the
private positions read off a program of the values at the legs (`propOfValsP`): a list over the private positions,
whose values at the kept positions the conversion overwrites by the query (`fillTuple`). Where the program of the
values reads a function `pv` of the tuple, the proposal is `some (pv z)` (`propOfValsP_run_ofFn`), and the conversion
has the form of the comparison on the sites with the proposal `fun z => some (pv z)` (`conversionP_propOfVals`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen

variable {Ctx : Type} {cb : BitEncoding Ctx} {d : ℕ}

/-- **The proposal from the values at the legs**: the values read by `valsProgram`, always proposed. -/
def propOfValsP (valsProgram : Program (RecordEntryQuery Ctx d) (List (Fin d)) (recordEntryQueryBits cb)
    (listBitEncoding (finBitEncoding d))) :
    Program (RecordEntryQuery Ctx d) (Option (List (Fin d))) (recordEntryQueryBits cb)
      (optionBitEncoding (listBitEncoding (finBitEncoding d))) :=
  (optionSome _).comp valsProgram

@[simp] theorem propOfValsP_run (valsProgram : Program (RecordEntryQuery Ctx d) (List (Fin d)) (recordEntryQueryBits cb)
    (listBitEncoding (finBitEncoding d))) (q : RecordEntryQuery Ctx d) :
    (propOfValsP valsProgram).run q = some (valsProgram.run q) := by
  simp [propOfValsP]

/-- **The proposal reads the values `pv`** at every tuple where the program of the values does. -/
theorem propOfValsP_run_ofFn (valsProgram : Program (RecordEntryQuery Ctx d) (List (Fin d)) (recordEntryQueryBits cb)
    (listBitEncoding (finBitEncoding d))) (x : Ctx) {M N : ℕ} (pv : (Fin N → Fin d) → Fin M → Fin d)
    (z : Fin N → Fin d) (hv : valsProgram.run (x, List.ofFn z) = List.ofFn (pv z)) :
    (propOfValsP valsProgram).run (x, List.ofFn z) = some (List.ofFn (pv z)) := by
  rw [propOfValsP_run, hv]

/-- **The conversion with the proposal of the values** has the form of the comparison on the sites with the
proposal `fun z => some (pv z)`, when the program of the values reads `pv` at every tuple carrying the forced
labels. -/
theorem conversionP_propOfVals (dflt : Fin d)
    (srcP : Program Ctx (List (Option ℕ)) cb (listBitEncoding (optionBitEncoding natBitEncoding)))
    (forcedP : Program Ctx (List (Option (Fin d))) cb (listBitEncoding (optionBitEncoding (finBitEncoding d))))
    (valsProgram : Program (RecordEntryQuery Ctx d) (List (Fin d)) (recordEntryQueryBits cb)
      (listBitEncoding (finBitEncoding d))) (x : Ctx) {M N : ℕ} (hs : (srcP.run x).length = M)
    (hf : (forcedP.run x).length = N) (pv : (Fin N → Fin d) → Fin M → Fin d)
    (hv : ∀ z : Fin N → Fin d, (∀ i c, forcedFin (forcedP.run x) i = some c → z i = c) →
      valsProgram.run (x, List.ofFn z) = List.ofFn (pv z))
    (z : Fin N → Fin d) :
    (conversionP dflt srcP forcedP (propOfValsP valsProgram)).run (x, List.ofFn z) =
      if ∀ i c, forcedFin (forcedP.run x) i = some c → z i = c then
        (some (pv z)).map fun w => List.ofFn (siteTuple (srcFin (srcP.run x)) z w)
      else none := by
  rw [conversionP_run_ofFn dflt srcP forcedP _ x hs hf z]
  by_cases hc : ∀ i c, forcedFin (forcedP.run x) i = some c → z i = c
  · rw [if_pos hc, if_pos hc, propOfValsP_run_ofFn valsProgram x pv z (hv z hc)]
    simp only [Option.map_some]
    congr 3
    funext j
    simp [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  · rw [if_neg hc, if_neg hc]

end SymPlGH.Paper.Section14Record
