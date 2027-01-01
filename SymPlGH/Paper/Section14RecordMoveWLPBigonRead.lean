module

public import SymPlGH.Paper.Section14RecordMoveWLPEmission

/-!
# The bigon of the unshaded doubled leaf, read from the near side of `U` (Lemma 14.11, Lemma 14.20(a))

The emission of the term at an unshaded doubled leaf uses the reading of the bigon from the near side of the string
`U` of the hub: the target items of its content cut after the items before the near side of `U`, and the rest
followed by them spell the near side of `U` and then the items of the interval (`BigonRead`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-- **The bigon read from the near side of `U`**: the target items of the content of the bigon are `T₁ ++ T₂`, where
`T₁` spells the string of the items before the near side of `U`, and `T₂` followed by `T₁` is a list `TU` spelling the
near side of `U` and then one list of items for each item of the interval, spelling its word; the items before the
near side of `U` and those of the near side lie below the program. -/
structure BigonRead (K : RecordKit) (r : Record) (d : ℕ) : Prop where
  legs : ∃ (T₁ T₂ TU : List Item) (Ns : List (List Item)),
    r.exprLegs K (r.bigonForm d).node = some ([], T₁ ++ T₂) ∧ T₂ ++ T₁ = TU ++ Ns.flatten ∧
      itemsWord r.program T₁ = itemsString r.program ((r.bigonPre d).map r.wlpItemPair) ∧
      (∀ it ∈ T₁, it.word r.program ≠ []) ∧
      itemsWord r.program TU = itemsString r.program ((leafNear (r.leafU d)).map r.wlpItemPair) ∧
      (∀ it ∈ TU, it.word r.program ≠ []) ∧
      List.Forall₂ (fun (it : RItem) (l : List Item) => itemsWord r.program l = r.itemWord it)
        ((r.leafInterval d).flatMap (fun t => t.2.ritems)) Ns
  nodes : (∀ x ∈ (r.bigonPre d).map r.wlpItemPair, x.1 < r.program.length) ∧
    ∀ x ∈ (leafNear (r.leafU d)).map r.wlpItemPair, x.1 < r.program.length

end SymPlGH.Paper.Section14Record
