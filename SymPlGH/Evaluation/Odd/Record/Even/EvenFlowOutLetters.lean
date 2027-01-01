module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkSpecL
public import SymPlGH.Evaluation.Odd.Record.Even.EvenStripHandle
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeEval

/-!
# The output letters along the output of an island core

Lemmas 14.36 and 14.37. Where the condition `C'` of the output-only walk
holds along the output of a node (`FlowOutL`), and every leaf outputs the output letters of its expansion under `C'`,
the output selected word of the node has the output letters of its expansion (`letters_outOL_flowOut`): the composites
and the tensor products pass the outputs of their arms, each leaf reading its own input under `C'`. Its length is the
length of the output word of the node (`length_outOL_flowOut`, `outLenC_spec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion OExpr)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n} {H : Type} [Group H]
  {readers : Fin n → ℕ} {d : ℕ} (code : R.Perms ↪ Fin d) (act : H → R.Perms → R.Perms) (inProgram outP : CExpr S → H)
  (X : CompressedExpansion S) (ws : SymPlGH.Record.Direct.WordProgram)
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  (AL : LiftSelAlg n readers R.Perms H mv) (HoutL : CExpr S → List (Fin d) → ℕ → H → AL.Sel → AL.Sel)
  (C' : CExpr S → List (Fin d) → ℕ → H → AL.Sel → Prop)

/-- **The output selected word along the output of a node has the output letters of its expansion** (Lemma 14.24):
when the condition `C'` holds along the output of the node and every leaf outputs, under `C'`, the output letters of
its expansion. -/
theorem letters_outOL_flowOut
    (hleaf : ∀ s, IsLeafC s → ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws s = some (E, ps) →
      ∀ (y : List (Fin d)) (off : ℕ) (ρ : H) (τ : AL.Sel), C' s y off ρ τ →
        (AL.den (HoutL s y off ρ τ)).map Sigma.fst = E.2.1) :
    ∀ (s : CExpr S) {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws s = some (E, ps) →
      ∀ (y : List (Fin d)) (off : ℕ) (ρ : H) (τ : AL.Sel), FlowOutL code act inProgram outP ws AL HoutL C' s y off ρ τ →
        (AL.den (outOL code act inProgram outP ws AL HoutL s y off ρ τ)).map Sigma.fst = E.2.1
  | .comp f g, E, ps, hE, y, off, ρ, τ, h => by
      obtain ⟨u, v, w, e, e', pf, pg, hf, hg, rfl, -⟩ := expandVars_comp_inv hE
      exact letters_outOL_flowOut hleaf g hg _ _ ρ _ h.2
  | .tensor f g, E, ps, hE, y, off, ρ, τ, h => by
      obtain ⟨u, v, u', v', e, e', pf, pg, hf, hg, rfl, -⟩ := expandVars_tensor_inv hE
      change (AL.den (AL.cat (outOL code act inProgram outP ws AL HoutL f (y.take (nVars f)) off (permLift (outP g) ρ)
          (AL.move (topCL code act inProgram outP g (y.drop (nVars f)) ρ) (permLift (inProgram f) (permLift (outP g) ρ))
            (AL.take (inLen ws f) τ)))
        (outOL code act inProgram outP ws AL HoutL g (y.drop (nVars f)) (off + nWord f) ρ (AL.drop (inLen ws f) τ)))).map
          Sigma.fst = v ++ v'
      rw [AL.den_cat, List.map_append, letters_outOL_flowOut hleaf f hf _ off _ _ h.1,
        letters_outOL_flowOut hleaf g hg _ _ ρ _ h.2]
  | .occ k, _, _, hE, y, off, ρ, τ, h => hleaf (.occ k) trivial hE y off ρ τ h
  | .read a, _, _, hE, y, off, ρ, τ, h => hleaf (.read a) trivial hE y off ρ τ h
  | .select ls, _, _, hE, y, off, ρ, τ, h => hleaf (.select ls) trivial hE y off ρ τ h
  | .table l a b, _, _, hE, y, off, ρ, τ, h => hleaf (.table l a b) trivial hE y off ρ τ h
  | .identity w, _, _, hE, y, off, ρ, τ, h => hleaf (.identity w) trivial hE y off ρ τ h
  | .cup w, _, _, hE, y, off, ρ, τ, h => hleaf (.cup w) trivial hE y off ρ τ h
  | .cap w, _, _, hE, y, off, ρ, τ, h => hleaf (.cap w) trivial hE y off ρ τ h

/-- **The length of the output selected word along the output of a node is the length of its output word**
(`letters_outOL_flowOut`, `outLenC_spec`). -/
theorem length_outOL_flowOut
    (hleaf : ∀ s, IsLeafC s → ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws s = some (E, ps) →
      ∀ (y : List (Fin d)) (off : ℕ) (ρ : H) (τ : AL.Sel), C' s y off ρ τ →
        (AL.den (HoutL s y off ρ τ)).map Sigma.fst = E.2.1)
    (s : CExpr S) (hs : ∃ (E : Σ u v, OExpr S u v) (ps : List ℕ), CExpr.expandVars X ws s = some (E, ps))
    (y : List (Fin d)) (off : ℕ) (ρ : H) (τ : AL.Sel) (h : FlowOutL code act inProgram outP ws AL HoutL C' s y off ρ τ) :
    (AL.den (outOL code act inProgram outP ws AL HoutL s y off ρ τ)).length = outLenC ws s := by
  obtain ⟨E, ps, hE⟩ := hs
  rw [← List.length_map Sigma.fst, letters_outOL_flowOut code act inProgram outP X ws AL HoutL C' hleaf s hE y off ρ τ h,
    outLenC_spec X ws s hE]

end SymPlGH.Evaluation.Odd.Record.EvenProg
