module

public import Mathlib
public import Mathlib.CategoryTheory.Monoidal.Category
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.Meta.UnusedNames
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Tactic.Alias
public import Batteries.Tactic.SeqFocus
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.GRewrite

/-!
# Shared notations of `SymPlGH/Evaluation/Odd/Record/Whole`

Notations that several files of `SymPlGH/Evaluation/Odd/Record/Whole` declare with the same text. Each one is declared
with `hygiene false`, so the names in it are resolved where it is used, as for the local notation it replaces. Each
notation, or each set of notations that the files always declare together, is scoped in its own namespace under
`SymPlGH.Evaluation.Odd.Record.Notation`; a file opens with `open scoped` exactly the ones it uses, at the place where
it declared them.
-/

@[expose] public section

namespace SymPlGH.Evaluation.Odd.Record.Notation.Ho

set_option hygiene false in
/-- `Ho a` abbreviates `X.rH (ty a).1`. -/
scoped notation "Ho" a:max => X.rH (ty a).1

end SymPlGH.Evaluation.Odd.Record.Notation.Ho

namespace SymPlGH.Evaluation.Odd.Record.Notation.Po

set_option hygiene false in
/-- `Po a` abbreviates `(⟨[x a, y a]⟩ : WordCat laws)`. -/
scoped notation "Po" a:max => (⟨[x a, y a]⟩ : WordCat laws)

end SymPlGH.Evaluation.Odd.Record.Notation.Po

namespace SymPlGH.Evaluation.Odd.Record.Notation.bo_Φ_etc

set_option hygiene false in
/-- `bo a` abbreviates `(⟨[base a]⟩ : WordCat laws)`. -/
scoped notation "bo" a:max => (⟨[base a]⟩ : WordCat laws)

set_option hygiene false in
open scoped «Po» in
/-- `Φ a` abbreviates `(wordRd laws (φ a) : bo a ⟶ Po a)`. -/
scoped notation "Φ" a:max => (wordRd laws (φ a) : bo a ⟶ Po a)

set_option hygiene false in
open scoped «Po» in
/-- `Φd a` abbreviates `(wordRd laws (oadj laws (φ a)) : Po a ⟶ bo a)`. -/
scoped notation "Φd" a:max => (wordRd laws (oadj laws (φ a)) : Po a ⟶ bo a)

end SymPlGH.Evaluation.Odd.Record.Notation.bo_Φ_etc

namespace SymPlGH.Evaluation.Odd.Record.Notation.Θ_ML_etc

set_option hygiene false in
open scoped CategoryTheory.MonoidalCategory «Ho» «Po» in
/-- `ML a` abbreviates `(wordRd laws (μL a) : Ho a ⊗ Po a ⟶ Po a)`. -/
scoped notation "ML" a:max => (wordRd laws (μL a) : Ho a ⊗ Po a ⟶ Po a)

set_option hygiene false in
open scoped CategoryTheory.MonoidalCategory «Ho» «Po» in
/-- `MR a` abbreviates `(wordRd laws (μR a) : Po a ⊗ Ho a ⟶ Po a)`. -/
scoped notation "MR" a:max => (wordRd laws (μR a) : Po a ⊗ Ho a ⟶ Po a)

set_option hygiene false in
/-- `Θ a` abbreviates `wordRd laws (rd a)`. -/
scoped notation "Θ" a:max => wordRd laws (rd a)

end SymPlGH.Evaluation.Odd.Record.Notation.Θ_ML_etc

namespace SymPlGH.Evaluation.Odd.Record.Notation.Pc

set_option hygiene false in
open scoped CategoryTheory bo_Φ_etc Θ_ML_etc in
/-- `Pc a` abbreviates `(Φd a ≫ Θ a ≫ Φ a)`. -/
scoped notation "Pc" a:max => (Φd a ≫ Θ a ≫ Φ a)

end SymPlGH.Evaluation.Odd.Record.Notation.Pc

namespace SymPlGH.Evaluation.Odd.Record.Notation.Wc

set_option hygiene false in
/-- `Wc w a` abbreviates `wcable laws (X.rE w) (fun c => X.rP w c) [x a, y a]`. -/
scoped notation "Wc" w:max a:max => wcable laws (X.rE w) (fun c => X.rP w c) [x a, y a]

end SymPlGH.Evaluation.Odd.Record.Notation.Wc

namespace SymPlGH.Evaluation.Odd.Record.Notation.κf_whole

set_option hygiene false in
/-- `κf c` abbreviates a term built from `Y`. -/
scoped notation "κf" c:max => fun Y : WordCat laws => Chains.unitLeft (wordCentral laws (hzl c).1) Y

end SymPlGH.Evaluation.Odd.Record.Notation.κf_whole

namespace SymPlGH.Evaluation.Odd.Record.Notation.Pf_Φf

set_option hygiene false in
/-- `Pf a` abbreviates `(⟨[fusedX R d (s a), fusedY R d (s a)]⟩ : WordCat laws)`. -/
scoped notation "Pf" a:max => (⟨[fusedX R d (s a), fusedY R d (s a)]⟩ : WordCat laws)

set_option hygiene false in
/-- `Φf a` abbreviates `(wordRd laws (φf a) : (⟨[base a]⟩ : WordCat laws) ⟶ Pf a)`. -/
scoped notation "Φf" a:max => (wordRd laws (φf a) : (⟨[base a]⟩ : WordCat laws) ⟶ Pf a)

end SymPlGH.Evaluation.Odd.Record.Notation.Pf_Φf

namespace SymPlGH.Evaluation.Odd.Record.Notation.MLf_MRf

set_option hygiene false in
/-- `MLf a` abbreviates a term built from `wordRd`. -/
scoped notation "MLf" a:max => wordRd laws (X.fusedLact d hdd ξ (ty a).1 (ty a).2.1 (hH _) (s a))

set_option hygiene false in
/-- `MRf a` abbreviates a term built from `wordRd`. -/
scoped notation "MRf" a:max => wordRd laws (X.fusedRact d hdd ξ (ty a).1 (ty a).2.2.1 (hH _) (s a))

end SymPlGH.Evaluation.Odd.Record.Notation.MLf_MRf

namespace SymPlGH.Evaluation.Odd.Record.Notation.kcW_DdW_etc

set_option hygiene false in
/-- `DdW` abbreviates `(fun j : Fin 2 => CellDiagData.ofWhole (sc (.comp j)).Hd)`. -/
scoped notation "DdW" => (fun j : Fin 2 => CellDiagData.ofWhole (sc (.comp j)).Hd)

set_option hygiene false in
/-- `kcW` abbreviates `(fun j : Fin 2 => (sc (.comp j)).K.code.P.rank)`. -/
scoped notation "kcW" => (fun j : Fin 2 => (sc (.comp j)).K.code.P.rank)

set_option hygiene false in
/-- `DtW` abbreviates `cellCodes Y (Y.sortsLeftD hper sc kcW DdW)`. -/
scoped notation "DtW" => cellCodes Y (Y.sortsLeftD hper sc kcW DdW)

end SymPlGH.Evaluation.Odd.Record.Notation.kcW_DdW_etc
