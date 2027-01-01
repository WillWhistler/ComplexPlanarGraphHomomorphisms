module

public import SymPlGH.Source.Numeric.NumericCheckerboardDegreeTwoCorrect

/-!
# The degree-two splice is independent of the selected central flag

Using the other central flag interchanges the two erased edges.
The survivor numbering and all printed map entries are identical.
-/

@[expose] public section

namespace SymPlGH.Source

abbrev readDart (row : List ℕ) (i : ℕ) := row[i]?.getD 0

/-- The two displayed mates of the deleted edges are distinct.
Swapping their roles gives the same map, root and survivor names. -/
theorem numericDegreeTwoUpdate_flip (map : NumericCheckerboardMap) (d root : ℕ)
    (two : readDart map.1 (readDart map.1 d) = d)
    (apart : readDart map.2 d ≠ readDart map.2 (readDart map.1 d)) :
    numericDegreeTwoUpdate map (readDart map.1 d) root = numericDegreeTwoUpdate map d root := by
  let e := readDart map.1 d
  let a := readDart map.2 d
  let b := readDart map.2 e
  have back : readDart map.1 e = d := two
  have different : a ≠ b := apart
  have eraseSame : dartCrosswalk map.1.length (numericDegreeTwoErased map e) =
      dartCrosswalk map.1.length (numericDegreeTwoErased map d) := by
    unfold dartCrosswalk numericDegreeTwoErased
    change (List.range map.1.length).filter (fun j => decide (j ∉ [e,readDart map.1 e,b,readDart map.2 (readDart map.1 e)])) =
      (List.range map.1.length).filter (fun j => decide (j ∉ [d,e,a,b]))
    rw [back]
    apply List.filter_congr
    intro j _
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,List.mem_cons,List.not_mem_nil,or_false]
    tauto
  have swapTarget : numericDegreeTwoTarget map.1 b a = numericDegreeTwoTarget map.1 a b := by
    funext x
    unfold numericDegreeTwoTarget
    by_cases left : x = a <;> by_cases right : x = b <;>
      simp only [left,right,different,different.symm,ite_true,ite_false]
  let finish (origins : List ℕ) (target : ℕ → ℕ) : NumericDegreeTwoUpdate :=
    (origins,((origins.map (fun x => origins.idxOf (target (readDart map.1 x))),
      origins.map (fun x => origins.idxOf (readDart map.2 x))),origins.idxOf (target root)))
  change finish (dartCrosswalk map.1.length (numericDegreeTwoErased map e))
    (numericDegreeTwoTarget map.1 b (readDart map.2 (readDart map.1 e))) =
    finish (dartCrosswalk map.1.length (numericDegreeTwoErased map d)) (numericDegreeTwoTarget map.1 a b)
  rw [eraseSame,back,swapTarget]

end SymPlGH.Source
