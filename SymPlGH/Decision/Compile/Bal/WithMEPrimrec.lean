module

public import SymPlGH.Decision.Compile.Bal.SkelTransfer

/-!
# Replacing the matrices and further identities of a shape is primitive recursive

See Theorem 45.2. A shape with replaced matrix list and further identities (`Shape.withME`) is a primitive
recursive function of the shape, the matrix list and the identities (`Shape.withME_primrec`): it is a tuple of
projections. The extensions of the branches build their completed shapes this way, so their size bounds and their
augmented shapes are computable.
-/

@[expose] public section

namespace SymPlGH.Decision.Compile.Bal

open SymPlGH.Decision.Run Primrec

/-- `withME` is primitive recursive as a function of the tuple of its arguments. -/
theorem Shape.withME_primrec : Primrec fun x : Shape × List (ℕ × ℕ × Option (List (List NumC))) × Ids =>
    x.1.withME x.2.1 x.2.2 := by
  have hs : Primrec fun x : Shape × List (ℕ × ℕ × Option (List (List NumC))) × Ids => x.1 := fst
  refine (Primrec.pair (fst.comp hs) (Primrec.pair (fst.comp (snd.comp hs)) (Primrec.pair (fst.comp snd) (Primrec.pair (fst.comp (snd.comp (snd.comp (snd.comp hs)))) (Primrec.pair (fst.comp (snd.comp (snd.comp (snd.comp (snd.comp hs))))) (Primrec.pair (fst.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp hs)))))) (Primrec.pair (fst.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp hs))))))) (Primrec.pair (fst.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp hs)))))))) (Primrec.pair (fst.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp hs))))))))) (Primrec.pair (fst.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp hs)))))))))) (Primrec.pair (snd.comp snd) (Primrec.pair (fst.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp hs)))))))))))) (Primrec.pair (fst.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp hs))))))))))))) (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp hs)))))))))))))))))))))))))).of_eq fun _ => rfl

end SymPlGH.Decision.Compile.Bal
