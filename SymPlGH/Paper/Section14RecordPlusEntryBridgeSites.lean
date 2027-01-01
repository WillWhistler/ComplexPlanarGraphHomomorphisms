module

public import SymPlGH.Paper.Section14RecordPlusEntryBridge
public import SymPlGH.Paper.Section14RecordPlusEntryPrivateLedger

/-!
# The alternatives of the conversion from the comparison on the sites (Lemma 14.37)

Where the record of the expansion is the root reading of the lifted terms at one right lift, the alternatives of the
conversion of the tuples (`PrivateAlternatives`) follow from the comparison of the public and the private closed
expressions on their sites (`liftSum_sites`): a conversion rejecting a public tuple exactly where a forced value is
missing or the propagation of the added positions fails, and otherwise giving the tuple of the sites
(`privateAlternatives_of_sites`).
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

variable {Q : PlusData} {Ctx : Type} {cb : BitEncoding Ctx} {wsOf : Ctx → WordProgram}
  {cOf : Ctx → CExpr Q.R.signature}

/-- **The alternatives of the conversion from the comparison on the sites**: the record being the root reading of
the lifted terms at the right lift `ρ₀`, a conversion `φL` rejecting a public tuple exactly where a forced value is
missing or the propagation `prop` fails, and otherwise giving the site tuple, has the alternatives of the conversion
where the public expression vanishes off the forced values (`hZ`), matches the private one at its kept positions on
them (`hW`), and the private expression vanishes where the propagation fails (`hUnone`) and off the propagated values
(`hUsome`). -/
theorem privateAlternatives_of_sites (Xe : CompressedExpansion Q.R.signature) (wsPub : WordProgram)
    (cPub : CExpr Q.R.signature) (x : Ctx)
    (φL : Program (RecordEntryQuery Ctx Q.labels) (Option (List (Fin Q.labels))) (recordEntryQueryBits cb)
      (optionBitEncoding (listBitEncoding (finBitEncoding Q.labels))))
    {E : OExpr Q.R.signature [] []} {ps : List ℕ} (hE : CExpr.expandVars Q.X wsPub cPub = some (⟨[], [], E⟩, ps))
    {E' : OExpr Q.R.signature [] []} {ps' : List ℕ}
    (hE' : CExpr.expandVars Xe (wsOf x) (cOf x) = some (⟨[], [], E'⟩, ps'))
    {Λ : Type} [Fintype Λ] [DecidableEq Λ] {H : Type} [Group H]
    (A : RegAlgebra Λ Q.L.K) (dim : Fin Q.R.letters → ℕ) (σ : Fin Q.R.letters → H)
    (P : H → ∀ a, RefPassage Λ (Fin (dim a)) Q.L.K)
    (mat : ∀ k, Matrix (WordIdx dim (Q.R.signature.output k)) (WordIdx dim (Q.R.signature.input k)) Q.L.K)
    (Pi : H → Q.lists → Matrix (Λ × Λ) (Λ × Λ) Q.L.K)
    (Θ : H → ∀ a, Fin (Q.readers a) → Matrix (Λ × WordIdx dim [a]) (Λ × WordIdx dim [a]) Q.L.K)
    (comul : Matrix (Λ × Λ) Λ Q.L.K) (h ζ : Λ → Q.L.K) (ρ₀ : H)
    (hrec : ∀ (e : Expr Q.R.signature [] []) (ℓ : Expr.Labels Q.lists Q.readers e),
      Q.recOf e ℓ = Expr.readRoot (dim := dim) comul h ζ (Expr.liftTerm A dim σ P mat Pi Q.readers Θ ρ₀ e ℓ))
    (src : Fin ps'.length → Option (Fin ps.length)) (forced : Fin ps.length → Option (Fin Q.labels))
    (prop : (Fin ps.length → Fin Q.labels) → Option (Fin ps'.length → Fin Q.labels))
    (hφ : ∀ z : Fin ps.length → Fin Q.labels, φL.run (x, List.ofFn z) =
      if ∀ i c, forced i = some c → z i = c then (prop z).map fun w => List.ofFn (siteTuple src z w) else none)
    (hZ : ∀ z : Fin ps.length → Fin Q.labels, (∃ i c, forced i = some c ∧ z i ≠ c) →
      liftSum A dim σ P mat Pi Q.readers Θ Q.code Q.readers_le ρ₀ E ps (List.ofFn z) = 0)
    (hW : ∀ z : Fin ps.length → Fin Q.labels, (∀ i c, forced i = some c → z i = c) →
      liftSum A dim σ P mat Pi Q.readers Θ Q.code Q.readers_le ρ₀ E ps (List.ofFn z) =
        liftSum A dim σ P mat Pi Q.readers Θ Q.code Q.readers_le ρ₀ E' ((keptIdx src).map fun j => ps'[j.val])
          (keptVal src z))
    (hUnone : ∀ z : Fin ps.length → Fin Q.labels, (∀ i c, forced i = some c → z i = c) → prop z = none →
      liftSum A dim σ P mat Pi Q.readers Θ Q.code Q.readers_le ρ₀ E' ((keptIdx src).map fun j => ps'[j.val])
        (keptVal src z) = 0)
    (hUsome : ∀ (z : Fin ps.length → Fin Q.labels) w, (∀ i c, forced i = some c → z i = c) → prop z = some w →
      ∀ t : Fin ps'.length → Fin Q.labels, (∀ j i, src j = some i → t j = z i) → (∃ j, src j = none ∧ t j ≠ w j) →
        liftSum A dim σ P mat Pi Q.readers Θ Q.code Q.readers_le ρ₀ E' ps' (List.ofFn t) = 0) :
    PrivateAlternatives (wsOf := wsOf) (cOf := cOf) Xe wsPub cPub x φL hE := by
  have hrec' : Q.recOf = fun e ℓ => Expr.readRoot (dim := dim) comul h ζ
      (Expr.liftTerm A dim σ P mat Pi Q.readers Θ ρ₀ e ℓ) := by
    funext e ℓ
    exact hrec e ℓ
  have hps' := (CExpr.expandVars_spec Xe (wsOf x) (cOf x) hE').2
  intro z
  have hs := liftSum_sites A dim σ P mat Pi Q.readers Θ Q.code Q.readers_le ρ₀ (e := E) (e' := E') hps' src forced
    prop z (hZ z) (hW z) (hUnone z) (fun w => hUsome z w)
  have pub : marginal (CExpr.selectOf Q.X wsPub hE)
      (SymPlGH.Evaluation.Odd.Record.Expr.tupleRecord Q.code (Q.recOf E)) z =
      Expr.readRoot (dim := dim) comul h ζ
        (liftSum A dim σ P mat Pi Q.readers Θ Q.code Q.readers_le ρ₀ E ps (List.ofFn z)) := by
    rw [hrec']
    exact marginal_liftRecord_eq_readRoot A dim σ P mat Pi Q.readers Θ Q.code Q.readers_le hE comul h ζ ρ₀ z
  rw [hφ z]
  by_cases hc : ∀ i c, forced i = some c → z i = c
  · rw [if_pos hc]
    cases hp : prop z with
    | none =>
        simp only [Option.map_none]
        rw [pub, hs.1 (Or.inr hp), map_zero]
    | some w =>
        simp only [Option.map_some]
        refine ⟨E', ps', hE', by simp, ?_⟩
        have hfun : (fun j : Fin ps'.length => (List.ofFn (siteTuple src z w))[j.val]'(by simp)) =
            siteTuple src z w := by
          funext j
          simp
        rw [pub, hs.2 w hc hp, hfun, hrec']
        exact (marginal_liftRecord_eq_readRoot A dim σ P mat Pi Q.readers Θ Q.code Q.readers_le hE' comul h ζ ρ₀
          (siteTuple src z w)).symm
  · rw [if_neg hc]
    rw [pub, hs.1 (Or.inl hc), map_zero]

end SymPlGH.Paper.Section14Record
