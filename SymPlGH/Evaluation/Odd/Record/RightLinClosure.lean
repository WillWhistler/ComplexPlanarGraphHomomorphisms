module

public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedCalculus
public import SymPlGH.Evaluation.Odd.Record.TermRight

/-!
# Right-linear opened maps are closed under the operations

Lemma 13.19 (opened bimodule maps), Lemma 15.24.

`RecordDatum.OLin f`: the value of the opened map `f` at the unit is right-linear for the word
passages. It is kept by composition (`olin_ocomp`), tensor product (`olin_otensor`) and transport
along equalities of words (`olin_ocast`), and holds for completions (`olin_ocomplete`, so for `oid`,
`ocap`, `ocup`) and for the nested cap of a word (`olin_capWord`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **Right-linearity of an opened map** at the unit, for the word passages. -/
def OLin {u v : List (Fin R.letters)} (f : R.OMap u v) : Prop :=
  RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (wordPassage (R.refPassage laws) v)
    (atUnit (R.regAlgebra laws) f)

variable {laws}

/-- Opened linear maps are closed under composition. -/
theorem olin_ocomp {u v w : List (Fin R.letters)} {g : R.OMap v w} {f : R.OMap u v}
    (hg : R.OLin laws g) (hf : R.OLin laws f) : R.OLin laws (ocomp laws g f) := by
  unfold OLin
  rw [ocomp, atUnit_compNode]
  exact hg.mul hf

/-- Opened linear maps are closed under tensor products. -/
theorem olin_otensor {u v u' v' : List (Fin R.letters)} {f : R.OMap u v} {f' : R.OMap u' v'}
    (hf : R.OLin laws f) (hf' : R.OLin laws f') : R.OLin laws (otensor laws f f') := by
  unfold OLin
  rw [atUnit_otensor]
  exact RightLin.reindex (appendEquiv R.letterDim u u') (appendEquiv R.letterDim v v')
    (R.passRightAct_append laws u u') (R.passRightAct_append laws v v')
    (rightLin_tensorConj _ (R.regAlgebra_assoc laws) _ _ _ _ (R.passLeft_wordPassage laws v')
      _ _ hf hf')

/-- Every completion is opened linear. -/
theorem olin_ocomplete {u v : List (Fin R.letters)}
    (M : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim u) L.K) : R.OLin laws (ocomplete laws M) := by
  unfold OLin
  rw [ocomplete, completion_eq_leftExtend, atUnit_leftExtend]
  exact rightLin_conjugate _ _ _ _

/-- The identity is opened linear. -/
theorem olin_oid (u : List (Fin R.letters)) : R.OLin laws (oid laws u) := olin_ocomplete 1

/-- The cap of a letter is opened linear. -/
theorem olin_ocap (a : Fin R.letters) : R.OLin laws (ocap laws a) := olin_ocomplete _

/-- The cup of a letter is opened linear. -/
theorem olin_ocup (a : Fin R.letters) : R.OLin laws (ocup laws a) := olin_ocomplete _

/-- Opened linear maps are preserved by transport. -/
theorem olin_ocast {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v') {f : R.OMap u v}
    (hf : R.OLin laws f) : R.OLin laws (ocast R hu hv f) := by
  subst hu hv
  exact hf

/-- The cap of every word is opened linear. -/
theorem olin_capWord : ∀ w : List (Fin R.letters), R.OLin laws (capWord laws w)
  | [] => olin_oid []
  | a :: w => olin_ocomp (olin_capWord w)
      (olin_ocast _ rfl (olin_otensor (olin_oid _) (olin_otensor (olin_ocap a) (olin_oid w))))

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
