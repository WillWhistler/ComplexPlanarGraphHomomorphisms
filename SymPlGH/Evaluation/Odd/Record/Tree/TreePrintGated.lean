module

public import SymPlGH.Evaluation.Odd.Record.Tree.TreePrintTables
public import SymPlGH.Evaluation.Odd.Record.Tree.TreeVPrime
public import SymPlGH.Evaluation.Odd.Record.PhaseAssemblyGated

/-!
# The gated tree program of the record with the compressed cup tree

Lemma 15.24 (the slot lists are tested, a failure giving zero, and `u`
and `v′` are printed), Theorem 12.10.

`phaseTreesGated_V`: for an injective label code with room for the reader slots and a program for
the product pair of the realization condition that is correct on gated shaped inputs, the gated tree program of the tree
format `recordTreeEncodingV` with the slot transport `slotAct` exists. The program is
`printProgram` with the tables of `exists_printTables`. On a domain of shaped inputs it is enough that the
program of the pair is correct on the gated inputs of the domain (`phaseTreesGatedOn_V`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

namespace RecordDatum

open TreePrint TreeFold SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Evaluation.Odd.Phase (PTree)
open SymPlGH.Evaluation.Odd.Overlap (RawProductPair rawProductPairBits)

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- The raw trees of a shaped input are the raw trees of its parts and labels. -/
theorem rawTreesV_eq (act : R.Perms → Fin R.letters → ℕ → ℕ) (x : ShapedInput R) :
    R.rawTreesV laws act x = R.printedTrees laws act x.tree x.caps x.treeLabels x.capLabels := by
  unfold rawTreesV printedTrees
  cases R.treeOf laws x.tree x.treeLabels <;> cases R.cupTreeOf laws x.caps x.capLabels <;> rfl

/-- **The gated tree program of the record with the compressed cup tree on a domain of shaped inputs**
(Section 15), for a program of the product pair correct on the gated shaped inputs of the domain. -/
theorem phaseTreesGatedOn_V (P : PhaseRecipe R laws) {d : ℕ} (code : R.Perms ↪ Fin d)
    (hr : ∀ a, R.readerCount a ≤ d) (D : ShapedInput R → Prop)
    (ov : Program (List ExprToken × List (Fin d)) (RawProductPair P.sites P.spinors.size)
      (prodBitEncoding tokensBits (listBitEncoding (finBitEncoding d)))
      (rawProductPairBits P.sites P.spinors.size))
    (hov : ∀ x : ShapedInput R, D x → x.gate → ∀ z : Fin (Expr.arity x.expr) → Fin d,
      Expr.decode code x.expr (List.ofFn z) = some (x.labels, []) →
        ov.run (x.expr.tokens, List.ofFn z) = P.overlapInput x) :
    PhaseTreesGatedOn P code (R.recordTreeEncodingV laws P code code.injective R.slotAct) D := by
  obtain ⟨T, M₀, B, M, tb, hS, hT, hX, hact, hin⟩ := R.exists_printTables code
  refine ⟨printProgram R.letters T hT hX (R.validCodes code) _ (R.physCodes_nodes_pos code) ov, ?_⟩
  rintro e ⟨w, t, c, rfl, ht, hc⟩ hD z
  have hrun := R.printProgram_run laws code hT hX (R.validCodes code) ov hr hS hact hin
    (R.mem_validCodes code) (R.physCodes_nodes_pos code) ht hc (List.ofFn z)
  constructor
  · intro hnone
    have hnone := hrun.symm.trans hnone
    unfold Expr.tupleRecord
    revert hnone
    rcases hdec : Expr.decode code (Expr.comp t c) (List.ofFn z) with _ | ⟨⟨k, ℓt, ℓc⟩, _ | _⟩
    · intro; rfl
    · intro hnone
      dsimp only at hnone ⊢
      rw [R.recordOf_shaped laws t c ℓt ℓc k]
      by_cases hg : k = 1 ∧ R.topLabel c ℓc * R.topLabel t ℓt = 1
      · simp only [hg, and_self, ↓reduceIte, reduceCtorEq] at hnone
      · simp only [hg, ↓reduceIte]
    · intro; rfl
  · intro raw hraw
    have hraw := hrun.symm.trans hraw
    revert hraw
    rcases hdec : Expr.decode code (Expr.comp t c) (List.ofFn z) with _ | ⟨⟨k, ℓt, ℓc⟩, _ | _⟩
    · intro h; exact absurd h (by simp)
    · intro hraw
      dsimp only at hraw
      by_cases hg : k = 1 ∧ R.topLabel c ℓc * R.topLabel t ℓt = 1
      · simp only [hg, and_self, ↓reduceIte] at hraw
        let x : ShapedInput R := ⟨w, t, c, ht, hc, k, ℓt, ℓc⟩
        have hxdec : Expr.decode code x.expr (List.ofFn z) = some (x.labels, []) := hdec
        refine ⟨x, hD x rfl, hg, z, rfl, hxdec, ?_⟩
        refine (Option.some_inj.mp hraw).symm.trans ?_
        dsimp only [recordTreeEncodingV]
        rw [PTree.preorder_map, PTree.preorder_map, R.rawTreesV_eq laws, ← hov x (hD x rfl) hg z hxdec]
        rfl
      · simp only [hg, ↓reduceIte, reduceCtorEq] at hraw
    · intro h; exact absurd h (by simp)

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
