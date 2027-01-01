module

public import SymPlGH.Problem.NativeRight.NativeRightInterleavedPortPositions

/-!
# Fine port numbers of an exact grouped physical word

A flattened row of named consecutive blocks records every port
coordinate once and fixes its original occurrence number.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open scoped BigOperators

variable {m n : ℕ} {X : Type}
  (width : Fin m → ℕ) (port : (Σ j : Fin m, Fin (width j)) → X) (word : Fin n → X)

private theorem flatWord (read : List.ofFn word =
    (List.ofFn fun j => List.ofFn fun i : Fin (width j) => port ⟨j,i⟩).flatten) :
    List.ofFn word = List.ofFn (fun k : Fin (∑ j, width j) => port (finSigmaFinEquiv.symm k)) :=
  read.trans (SymPlGH.Core.Gaussian.ofFn_finSigmaFinEquiv_symm_eq_flatten width port).symm

theorem width_eq (read : List.ofFn word =
    (List.ofFn fun j => List.ofFn fun i : Fin (width j) => port ⟨j,i⟩).flatten) : (∑ j, width j) = n := by
  have lengths := congrArg List.length (flatWord width port word read)
  rw [List.length_ofFn,List.length_ofFn] at lengths
  exact lengths.symm

/-- Assign the actual flat port to each named arm and local port. -/
def groupedFlatPortPosition (read : List.ofFn word =
    (List.ofFn fun j => List.ofFn fun i : Fin (width j) => port ⟨j,i⟩).flatten) :
    (Σ j : Fin m, Fin (width j)) ≃ Fin n :=
  finSigmaFinEquiv.trans (finCongr (width_eq width port word read))

/-- If `word` lists the ports group by group, then `word` at the grouped flat position of `a` is
    `port a`. -/
theorem groupedFlatPortPosition_at (read : List.ofFn word =
    (List.ofFn fun j => List.ofFn fun i : Fin (width j) => port ⟨j,i⟩).flatten)
    (a : Σ j : Fin m, Fin (width j)) : word (groupedFlatPortPosition width port word read a) = port a := by
  let i := groupedFlatPortPosition width port word read a
  let j := finSigmaFinEquiv a
  have address : i.val = j.val := rfl
  have number : i.val < ∑ b, width b := address.symm ▸ j.isLt
  have hit := congrArg (fun row : List X => row[i.val]?) (flatWord width port word read)
  rw [List.getElem?_ofFn,dite_eq_left i.isLt,List.getElem?_ofFn,dite_eq_left number] at hit
  have select : (⟨i.val,number⟩ : Fin (∑ b, width b)) = j := Fin.ext address
  rw [select,show finSigmaFinEquiv.symm j = a from finSigmaFinEquiv.symm_apply_apply a] at hit
  exact Option.some.inj hit

end SymPlGH.TwoSorted
