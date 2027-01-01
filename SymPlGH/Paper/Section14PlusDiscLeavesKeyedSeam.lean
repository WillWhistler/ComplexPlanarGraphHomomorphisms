module

public import SymPlGH.Paper.Section14PlusDiscLeavesKeyedWith
public import SymPlGH.Paper.Section14CompositeRotationDiscSeam

/-!
# The keyed leaves of the family of discs with a rule at the maps of rotated forms (Lemma 14.36)

The family `partsFromWith` with the rule `rmd` at the maps of rotated forms (`nodePartsWith`) is a family of parts that
agrees with `nodeParts` off the maps of rotated forms (`partsFromWith_eq_partsFromBy`). So the term of the disc of its
node `root` is keyed by its keys where the maps of rotated forms are keyed by the rule (`discLeavesKeyed_partsFromWith`),
and its readers and selections read no colour of `D⁺` at the route (`plusDiscTextWith_reads_partsFromWith`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (G : List ℕ)
  (rmd : Option (Disc Letter (Section14Composite.Piece P)) → ℕ → ℕ → ℕ → ℕ → ℕ →
    Option (Disc Letter (Section14Composite.Piece P)))

/-- **The family with the rule `rmd` is the family given by `nodePartsWith`.** -/
theorem partsFromWith_eq_partsFromBy :
    ∀ (i : ℕ) (acc : List (NodeParts P)) (es : List ENode),
      partsFromWith Cat r.program leg K (r.exprLegs K) G rmd i acc es =
        partsFromBy (fun env i e => nodePartsWith Cat r.program leg K (r.exprLegs K) G rmd env i e) i acc es
  | _, _, [] => rfl
  | i, acc, e :: rest => by
      rw [partsFromWith, partsFromBy]
      exact partsFromWith_eq_partsFromBy (i + 1) _ rest

/-- **The term of the disc of the node `root` of the family with the rule `rmd` is keyed by its keys**, where the maps
of rotated forms are keyed by the rule (`RotDiscLeavesOKWith`) and the rule gives no disc without the disc of the map
of the form. -/
theorem discLeavesKeyed_partsFromWith (rotD : ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey)
    (hnone : ∀ i tR tL j k, rmd none i tR tL j k = none) (root : ℕ) :
    DiscLeavesKeyedWith Cat K r leg rmd rotD
      (fun j => (partsFromWith Cat r.program leg K (r.exprLegs K) G rmd 0 [] r.exprs).getD j ⟨none, none, none⟩)
      (fun root => ((partsFromWith Cat r.program leg K (r.exprLegs K) G rmd 0 [] r.exprs).getD root
        ⟨none, none, none⟩).disc) root :=
  discLeavesKeyedWith G (fun env i e => nodePartsWith Cat r.program leg K (r.exprLegs K) G rmd env i e) rmd rotD
    (fun env i e he => nodePartsWith_of_ne Cat r.program leg K (r.exprLegs K) G rmd env i e he)
    (fun env i tR tL j k => by
      rw [nodePartsWith_rotMap]
      cases rmd (env j).disc i tR tL j k <;> rfl)
    hnone _ _ (fun j => by rw [partsFromWith_eq_partsFromBy]) (fun root => by rw [partsFromWith_eq_partsFromBy]) root

end SymPlGH.Paper.Section14Record
