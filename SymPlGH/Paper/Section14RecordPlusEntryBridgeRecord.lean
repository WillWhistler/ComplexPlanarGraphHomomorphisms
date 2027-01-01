module

public import SymPlGH.Paper.Section14RecordPlusEntryBridgeNodes
public import SymPlGH.Paper.Section14RecordPlusEntryBridgeRoot

/-!
# The alternatives of the conversion at the evaluation expression of a record (Lemma 14.37)

At a record whose public expression is `Record.plusWith` and whose private expression is `Record.evalWith`, the
alternatives of the conversion of the tuples follow from the island cores (every detached tree and its island core a
good pair), the conversion on the sites of the comparison (`siteFrom`), and the vanishing of the private expression off
the propagated values of the added positions (`privateAlternatives_evalWith`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open Matrix SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen
open SymPlGH.Evaluation.Summation SymPlGH.UnitEquation SymPlGH.TwoSorted
open scoped BigOperators

attribute [local instance] SymPlGH.Evaluation.Odd.Record.Expr.labelsFintype

variable {Q : PlusData} (Cat : PlusCatalogue Q) (Ev : EvalData (P := Q)) (K : RecordKit) (r : Record)
  (L : ℕ → Prop) (isl : CExpr Q.R.signature → CExpr Q.R.signature → List (Option ℕ) × List (Option (Fin Q.labels)))
  {Ctx : Type} {cb : BitEncoding Ctx} {wsOf : Ctx → WordProgram} {cOf : Ctx → CExpr Q.R.signature}

/-- **The alternatives of the conversion at the evaluation expression of a record**: the public expression
`Record.plusWith`, the private expression `Record.evalWith` (expanded with the table `tbl` outside `L`), every detached
tree and its island core a good pair, the conversion `φL` on the sites `siteFrom` (`hφ`), and the private expression
vanishing where the propagation of the added positions fails (`hUnone`) and off its values (`hUsome`). -/
theorem privateAlternatives_evalWith (starts : ℕ → ℕ → ℕ → Bool) (x : Ctx)
    (hws : wsOf x = (Record.evalWith Cat Ev K starts r).1) (hc : cOf x = (Record.evalWith Cat Ev K starts r).2)
    (φL : Program (RecordEntryQuery Ctx Q.labels) (Option (List (Fin Q.labels))) (recordEntryQueryBits cb)
      (optionBitEncoding (listBitEncoding (finBitEncoding Q.labels))))
    (tbl : ℕ → (u v : Word) → Option (OExpr Q.R.signature (u.map Q.X.letterOf) (v.map Q.X.letterOf)))
    (more : WordProgram) (hmore : Record.evalProgram Cat Ev K r = Cat.plusProgram r.program ++ more)
    {E : OExpr Q.R.signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars Q.X (Record.plusWith Cat starts K r).1 (Record.plusWith Cat starts K r).2 =
      some (⟨[], [], E⟩, ps))
    {E' : OExpr Q.R.signature [] []} {ps' : List ℕ}
    (hE' : CExpr.expandVars { Q.X with table := tbl } (wsOf x) (cOf x) = some (⟨[], [], E'⟩, ps'))
    {Λ : Type} [Fintype Λ] [DecidableEq Λ] {H : Type} [Group H]
    (A : RegAlgebra Λ Q.L.K) (dim : Fin Q.R.letters → ℕ) (σ : Fin Q.R.letters → H)
    (P : H → ∀ a, RefPassage Λ (Fin (dim a)) Q.L.K)
    (mat : ∀ k, Matrix (WordIdx dim (Q.R.signature.output k)) (WordIdx dim (Q.R.signature.input k)) Q.L.K)
    (Pi : H → Q.lists → Matrix (Λ × Λ) (Λ × Λ) Q.L.K)
    (Θ : H → ∀ a, Fin (Q.readers a) → Matrix (Λ × WordIdx dim [a]) (Λ × WordIdx dim [a]) Q.L.K)
    (comul : Matrix (Λ × Λ) Λ Q.L.K) (h ζ : Λ → Q.L.K) (ρ₀ : H)
    (complete : ∀ t, ∑ g, Pi t g = 1) (readers_complete : ∀ l a, ∑ i, Θ l a i = 1)
    (hrec : ∀ (e : Expr Q.R.signature [] []) (ℓ : Expr.Labels Q.lists Q.readers e),
      Q.recOf e ℓ = Expr.readRoot (dim := dim) comul h ζ (Expr.liftTerm A dim σ P mat Pi Q.readers Θ ρ₀ e ℓ))
    (ht : ∀ l, L l → tbl l = Q.X.table l) (hL : L Cat.transLabel)
    (hwt : r.WellTyped K) (hcov : r.Covered Cat K)
    (hletters : ∀ (i t : ℕ) (s g : List ℕ) (k : Fin Q.R.signature.coupons),
      Cat.fixed t (legWord r.program s) (legWord r.program g) = some k →
      ∀ a ∈ Cat.flatW (legWord r.program g), a ∈ Cat.letters)
    (hdet : ∀ (env : ℕ → Option (CExpr Q.R.signature)) (i : ℕ) (t : RTree) (w : ℕ),
      r.exprs.getD i (.cup 0) = .detached t w → Cat.NodeCovered r.program K (.detached t w) →
      (∀ c, Cat.nodePlus r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) K (r.exprLegs K) env i
        (.detached t w) = some c → Cat.PB r.program c) →
      OptRel (EntryGood Cat r L isl A dim σ P mat Pi Θ tbl more)
        (Cat.nodePlus r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) K (r.exprLegs K) env i
          (.detached t w))
        (evalIsland Cat Ev K (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) r i t w))
    (prop : (Fin ps.length → Fin Q.labels) → Option (Fin ps'.length → Fin Q.labels))
    (hφ : ∀ z : Fin ps.length → Fin Q.labels, φL.run (x, List.ofFn z) =
      if ∀ i c, forcedFin (siteFrom Q.X (Record.plusWith Cat starts K r).1 L isl (Record.plusWith Cat starts K r).2
          (Record.evalWith Cat Ev K starts r).2).2 i = some c → z i = c then
        (prop z).map fun w => List.ofFn (siteTuple (srcFin (siteFrom Q.X (Record.plusWith Cat starts K r).1 L isl
          (Record.plusWith Cat starts K r).2 (Record.evalWith Cat Ev K starts r).2).1) z w)
      else none)
    (hUnone : ∀ z : Fin ps.length → Fin Q.labels,
      (∀ i c, forcedFin (siteFrom Q.X (Record.plusWith Cat starts K r).1 L isl (Record.plusWith Cat starts K r).2
          (Record.evalWith Cat Ev K starts r).2).2 i = some c → z i = c) → prop z = none →
      liftSum A dim σ P mat Pi Q.readers Θ Q.code Q.readers_le ρ₀ E'
        ((keptIdx (srcFin (N := ps.length) (siteFrom Q.X (Record.plusWith Cat starts K r).1 L isl
          (Record.plusWith Cat starts K r).2 (Record.evalWith Cat Ev K starts r).2).1 :
            Fin ps'.length → Option (Fin ps.length))).map fun j => ps'[j.val])
        (keptVal (srcFin (N := ps.length) (siteFrom Q.X (Record.plusWith Cat starts K r).1 L isl
          (Record.plusWith Cat starts K r).2 (Record.evalWith Cat Ev K starts r).2).1 :
            Fin ps'.length → Option (Fin ps.length)) z) = 0)
    (hUsome : ∀ (z : Fin ps.length → Fin Q.labels) w,
      (∀ i c, forcedFin (siteFrom Q.X (Record.plusWith Cat starts K r).1 L isl (Record.plusWith Cat starts K r).2
          (Record.evalWith Cat Ev K starts r).2).2 i = some c → z i = c) →
      prop z = some w → ∀ t : Fin ps'.length → Fin Q.labels,
        (∀ j i, srcFin (siteFrom Q.X (Record.plusWith Cat starts K r).1 L isl (Record.plusWith Cat starts K r).2
          (Record.evalWith Cat Ev K starts r).2).1 j = some i → t j = z i) →
        (∃ j, srcFin (N := ps.length) (siteFrom Q.X (Record.plusWith Cat starts K r).1 L isl
          (Record.plusWith Cat starts K r).2 (Record.evalWith Cat Ev K starts r).2).1 j = none ∧ t j ≠ w j) →
        liftSum A dim σ P mat Pi Q.readers Θ Q.code Q.readers_le ρ₀ E' ps' (List.ofFn t) = 0) :
    PrivateAlternatives (wsOf := wsOf) (cOf := cOf) { Q.X with table := tbl } (Record.plusWith Cat starts K r).1
      (Record.plusWith Cat starts K r).2 x φL hE := by
  refine privateAlternatives_of_match _ _ _ x φL hE hE' A dim σ P mat Pi Θ comul h ζ ρ₀ hrec
    (siteFrom Q.X (Record.plusWith Cat starts K r).1 L isl (Record.plusWith Cat starts K r).2
      (Record.evalWith Cat Ev K starts r).2).1
    (siteFrom Q.X (Record.plusWith Cat starts K r).1 L isl (Record.plusWith Cat starts K r).2
      (Record.evalWith Cat Ev K starts r).2).2 ?_ prop hφ hUnone hUsome
  rw [hws, hc]
  intro u v
  exact matchAt_plusWith_evalWith Cat Ev K r L isl A dim σ P mat Pi Θ tbl more complete readers_complete ht hL
    starts hwt hcov hmore hletters hdet

/-- **The private expression of a record expands** wherever the public one does: the closed expansion of
`Record.plusWith` gives a closed expansion of `Record.evalWith` with the table `tbl` (`matchAt_plusWith_evalWith`). -/
theorem exists_evalWith_expands (starts : ℕ → ℕ → ℕ → Bool)
    (tbl : ℕ → (u v : Word) → Option (OExpr Q.R.signature (u.map Q.X.letterOf) (v.map Q.X.letterOf)))
    (more : WordProgram) (hmore : Record.evalProgram Cat Ev K r = Cat.plusProgram r.program ++ more)
    {Λ : Type} [Fintype Λ] [DecidableEq Λ] {H : Type} [Group H]
    (A : RegAlgebra Λ Q.L.K) (dim : Fin Q.R.letters → ℕ) (σ : Fin Q.R.letters → H)
    (P : H → ∀ a, RefPassage Λ (Fin (dim a)) Q.L.K)
    (mat : ∀ k, Matrix (WordIdx dim (Q.R.signature.output k)) (WordIdx dim (Q.R.signature.input k)) Q.L.K)
    (Pi : H → Q.lists → Matrix (Λ × Λ) (Λ × Λ) Q.L.K)
    (Θ : H → ∀ a, Fin (Q.readers a) → Matrix (Λ × WordIdx dim [a]) (Λ × WordIdx dim [a]) Q.L.K)
    (complete : ∀ t, ∑ g, Pi t g = 1) (readers_complete : ∀ l a, ∑ i, Θ l a i = 1)
    (ht : ∀ l, L l → tbl l = Q.X.table l) (hL : L Cat.transLabel)
    (hwt : r.WellTyped K) (hcov : r.Covered Cat K)
    (hletters : ∀ (i t : ℕ) (s g : List ℕ) (k : Fin Q.R.signature.coupons),
      Cat.fixed t (legWord r.program s) (legWord r.program g) = some k →
      ∀ a ∈ Cat.flatW (legWord r.program g), a ∈ Cat.letters)
    (hdet : ∀ (env : ℕ → Option (CExpr Q.R.signature)) (i : ℕ) (t : RTree) (w : ℕ),
      r.exprs.getD i (.cup 0) = .detached t w → Cat.NodeCovered r.program K (.detached t w) →
      (∀ c, Cat.nodePlus r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) K (r.exprLegs K) env i
        (.detached t w) = some c → Cat.PB r.program c) →
      OptRel (EntryGood Cat r L isl A dim σ P mat Pi Θ tbl more)
        (Cat.nodePlus r.program (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) K (r.exprLegs K) env i
          (.detached t w))
        (evalIsland Cat Ev K (Cat.stdLegS r.program (Record.fwdOut Cat K r) starts) r i t w))
    {E : OExpr Q.R.signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars Q.X (Record.plusWith Cat starts K r).1 (Record.plusWith Cat starts K r).2 =
      some (⟨[], [], E⟩, ps)) :
    ∃ (E' : OExpr Q.R.signature [] []) (ps' : List ℕ),
      CExpr.expandVars { Q.X with table := tbl } (Record.evalWith Cat Ev K starts r).1
        (Record.evalWith Cat Ev K starts r).2 = some (⟨[], [], E'⟩, ps') := by
  obtain ⟨E', ps', h, -⟩ := matchAt_plusWith_evalWith Cat Ev K r L isl A dim σ P mat Pi Θ tbl more complete
    readers_complete ht hL starts hwt hcov hmore hletters hdet E ps hE
  exact ⟨E', ps', h⟩

end SymPlGH.Paper.Section14Record
