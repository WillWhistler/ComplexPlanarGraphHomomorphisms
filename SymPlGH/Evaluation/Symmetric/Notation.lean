module

/-!
# Shared notations of `SymPlGH/Evaluation/Symmetric`

Notations that several files of `SymPlGH/Evaluation/Symmetric` declare with the same text. Each one is declared with
`hygiene false`, so the names in it are resolved where it is used, as for the local notation it replaces. Each
notation, or each set of notations that the files always declare together, is scoped in its own namespace under
`SymPlGH.Evaluation.Symmetric.Notation`; a file opens with `open scoped` exactly the ones it uses, at the place where
it declared them.
-/

@[expose] public section

namespace SymPlGH.Evaluation.Symmetric.Notation.DO_M

set_option hygiene false in
/-- `DO` abbreviates `daggerMonoidalOpened Kf passageUnitary`. -/
scoped notation "DO" => daggerMonoidalOpened Kf passageUnitary

set_option hygiene false in
/-- `M` abbreviates `completedProjectionNorm N`. -/
scoped notation "M" => completedProjectionNorm N

end SymPlGH.Evaluation.Symmetric.Notation.DO_M

namespace SymPlGH.Evaluation.Symmetric.Notation.img_DKs

set_option hygiene false in
/-- `DKs` abbreviates a term built from `GradeProjectors.karoubi`. -/
scoped notation "DKs" => GradeProjectors.karoubi (GradeProjectors.opened (D.evenCenter T) Ssym.fib D
  (GradeProjectors.evenCenter_neutral D T))

set_option hygiene false in
/-- `img Y` abbreviates a term built from `completedProjectionFunctor`. -/
scoped notation "img" Y => (completedProjectionFunctor (daggerMonoidalOpened Kf passageUnitary) N).obj
  ((IdempotentCompletion.liftFunctor (mapOpened (centralImage (D.evenCenter T)) (centralImage J') A τ Ssym.fib)).obj
    Y)

end SymPlGH.Evaluation.Symmetric.Notation.img_DKs
