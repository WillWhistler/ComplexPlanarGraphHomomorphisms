module

public import SymPlGH.Paper.Section14PlusDetachedSim
public import SymPlGH.Paper.Section14PlusNodeSimInv

/-!
# The step of the simulation at a detached tree, with the counts and the facts of the earlier discs
(proof of Lemma 14.36, with Lemma 14.43, 'Trees')

Away from the maps of rotated forms the family with seams is the family of discs (`nodePartsWith`), and the step at a
detached tree reads neither the counts nor the facts of the earlier nodes: the step at a detached tree
(`nodeSimStep_detached`) is the step in the form of the root induction (`nodeSimStepCI'_detached`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum

variable {d : ℕ} {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) (Dt : PTData P.R.signature d)
  (X : CompressedExpansion P.R.signature) (K : RecordKit) (legs : ℕ → Option (List Item × List Item)) (G : List ℕ)
  (cands : Bool → List Letter)
  (rotT : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → List PlusVarKey) → List PlusVarKey)
  (rotD : ℕ → ℕ → ℕ → ℕ → ℕ → List PlusVarKey → List PlusVarKey) (i : ℕ)

/-- **The step at a detached tree in the form of the root induction.** -/
theorem nodeSimStepCI'_detached (legT legD : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (t : RTree) (w : ℕ)
    {A : Set (PlusVarKey → Option (Fin d))}
    (hDH : ∀ s, DetHyps Cat ws Dt X s)
    (htree : ∀ s, TreeSim Cat ws legD Dt X i s t 2)
    (hnb : t.NodesBelow ws.length)
    (hsp : ∀ m, (K.detached t ws w).src = [m] → RTree.SpellsV Cat ws (Cat.side m) t)
    (hleg : ∀ m, (K.detached t ws w).src = [m] → ∀ o a,
      legD i (treeKeys Cat legD i (Cat.side m) t 2).2 o a = .identity (Cat.leafAddr ws a, false))
    (hV : ∀ m k l, (K.detached t ws w).src = [m] → Cat.eqTwo (Cat.side m) = some k → t.items = some l →
      DetValues Cat ws Dt X (Cat.side m) (detTwo Cat ws legD i (treeKeys Cat legD i (Cat.side m) t 2).2 (Cat.side m) k)
        (Cat.ports ws (dualItems l)))
    (hkΔ : ∀ s G' (Δ : Disc Letter (Section14Composite.Piece P)) j', detTree Cat ws legD i s t 2 G' = some (Δ, j') →
      plusVarCount (flatten Cat ws (Disc.term (plusKinds Cat ws) Δ)) = (treeKeys Cat legD i s t 2).1.length)
    (hA : ∀ (penv : ℕ → NodeParts P) (envKP : ℕ → KeyParts) (α : PlusVarKey → Option (Fin d)), ∃ α' ∈ A,
      ∀ key ∈ (nodeDiscKeys Cat ws legD K legs rotD penv envKP i (.detached t w)).disc, α' key = α key) :
    NodeSimStepCI' Cat K ws Dt X A legT legD legs G cands rotT rotD i (.detached t w) :=
  fun hl env penv envK envKP _ _ _ hs =>
    nodeSimStep_detached Cat ws Dt X K legs G rotT rotD i legT legD t w hDH htree hnb hsp hleg hV hkΔ hA
      hl env penv envK envKP hs

end SymPlGH.Paper.Section14Record
