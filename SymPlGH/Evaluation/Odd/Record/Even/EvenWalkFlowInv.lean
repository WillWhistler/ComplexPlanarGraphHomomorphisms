module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkSpecL

/-!
# The conditions of the walk at the lifts from invariants of the frames

Lemma 14.37, at the lifts of the letters (Section 14). The walk
at the lifts asks a condition `C` at every block and a condition `C'` at every leaf of the output-only walk along the
island cores, at the frames passed there (`FlowIL`, `FlowOutL`). Both follow from invariants of the frames closed under
the steps of the walk (`flowIL_of`, `flowOutL_of`): an invariant `J` of the frames of the walk passed from a composite
that is neither an island core nor read at an occurrence to its two arms, and from a tensor product to its arms with
the condition on the letters of the first part of the input, giving `C` at the blocks and an invariant `J'` of the
output-only walk at the island cores; and `J'` passed to the arms of the composites and tensor products of the
output-only walk, giving `C'` at its leaves.

The letters of the output selected words follow the expansions (`letters_outOL`): when every leaf outputs the output
letters of its expansion on an input of its input letters, so does every node.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n} {H : Type} [Group H]
  {readers : Fin n → ℕ}

section Inv

variable {d : ℕ} (code : R.Perms ↪ Fin d) (act : H → R.Perms → R.Perms) (inProgram outP : CExpr S → H)
  (ws : SymPlGH.Record.Direct.WordProgram)
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  (AL : LiftSelAlg n readers R.Perms H mv) (HoutL : CExpr S → List (Fin d) → ℕ → H → AL.Sel → AL.Sel)
  (carries : Fin S.coupons → Bool) (isIslandC : CExpr S → Bool)
  (C : CExpr S → List (Fin d) → ℕ → H → R.Perms → H → AL.Sel → Prop)
  (C' : CExpr S → List (Fin d) → ℕ → H → AL.Sel → Prop) (lift : Fin n → H)

/-- **The condition of the output-only walk from an invariant of its frames**: an invariant `J'` passed from a
composite to its two arms, the second on the output of the first, and from a tensor product to the first arm on its
part of the input moved by the label of the second and to the second arm on the rest, giving `C'` at the leaves. -/
theorem flowOutL_of (J' : CExpr S → List (Fin d) → ℕ → H → AL.Sel → Prop)
    (hleaf : ∀ s y off ρ τ, IsLeafC s → J' s y off ρ τ → C' s y off ρ τ)
    (hcomp : ∀ f g y off ρ τ, J' (.comp f g) y off ρ τ →
      J' f (y.take (nVars f)) off ρ τ ∧
        J' g (y.drop (nVars f)) (off + nWord f) ρ (outOL code act inProgram outP ws AL HoutL f (y.take (nVars f)) off ρ τ))
    (htensor : ∀ f g y off ρ τ, J' (.tensor f g) y off ρ τ →
      J' f (y.take (nVars f)) off (permLift (outP g) ρ)
          (AL.move (topCL code act inProgram outP g (y.drop (nVars f)) ρ) (permLift (inProgram f) (permLift (outP g) ρ))
            (AL.take (inLen ws f) τ)) ∧
        J' g (y.drop (nVars f)) (off + nWord f) ρ (AL.drop (inLen ws f) τ)) :
    ∀ (s : CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H) (τ : AL.Sel), J' s y off ρ τ →
      FlowOutL code act inProgram outP ws AL HoutL C' s y off ρ τ
  | .comp f g, y, off, ρ, τ, hJ => by
      obtain ⟨hf, hg⟩ := hcomp f g y off ρ τ hJ
      exact ⟨flowOutL_of J' hleaf hcomp htensor f _ _ _ _ hf, flowOutL_of J' hleaf hcomp htensor g _ _ _ _ hg⟩
  | .tensor f g, y, off, ρ, τ, hJ => by
      obtain ⟨hf, hg⟩ := htensor f g y off ρ τ hJ
      exact ⟨flowOutL_of J' hleaf hcomp htensor f _ _ _ _ hf, flowOutL_of J' hleaf hcomp htensor g _ _ _ _ hg⟩
  | .occ _, y, off, ρ, τ, hJ => hleaf _ y off ρ τ trivial hJ
  | .read _, y, off, ρ, τ, hJ => hleaf _ y off ρ τ trivial hJ
  | .select _, y, off, ρ, τ, hJ => hleaf _ y off ρ τ trivial hJ
  | .table _ _ _, y, off, ρ, τ, hJ => hleaf _ y off ρ τ trivial hJ
  | .identity _, y, off, ρ, τ, hJ => hleaf _ y off ρ τ trivial hJ
  | .cup _, y, off, ρ, τ, hJ => hleaf _ y off ρ τ trivial hJ
  | .cap _, y, off, ρ, τ, hJ => hleaf _ y off ρ τ trivial hJ

/-- **The conditions of the walk at the lifts from invariants of its frames** (`FlowIL`): an invariant `J` of the
frames of the walk giving `C` at the leaves and at the composites read at an occurrence and, at an island core, the
invariant `J'` of the output-only walk on the input moved by the label at the left lift of the input; passed from a
composite that is neither to its two arms, the second at the label and the twist `1` on the output of the first; and
from a tensor product to its arms, with the condition on the letters of the first part of the input. -/
theorem flowIL_of (J : CExpr S → List (Fin d) → ℕ → H → R.Perms → H → AL.Sel → Prop)
    (J' : CExpr S → List (Fin d) → ℕ → H → AL.Sel → Prop)
    (hleaf : ∀ s y off ρ h t σ, IsLeafC s → J s y off ρ h t σ → C s y off ρ h t σ)
    (hisl : ∀ f g y off ρ h t σ, isIslandC (.comp f g) = true → J (.comp f g) y off ρ h t σ →
      J' (.comp f g) y off ρ (AL.move h (permLift (inProgram (.comp f g)) ρ) σ))
    (hocc : ∀ f g y off ρ h t σ, isIslandC (.comp f g) = false → occReadNode carries f g = true →
      J (.comp f g) y off ρ h t σ → C (.comp f g) y off ρ h t σ)
    (hcomp : ∀ f g y off ρ h t σ, isIslandC (.comp f g) = false → occReadNode carries f g = false →
      J (.comp f g) y off ρ h t σ →
        J f (y.take (nVars f)) off ρ h t σ ∧
          J g (y.drop (nVars f)) (off + nWord f) ρ 1 1
            (outOL code act inProgram outP ws AL HoutL f (y.take (nVars f)) off ρ (AL.move h (permLift (inProgram f) ρ) σ)))
    (htensor : ∀ f g y off ρ h t σ, J (.tensor f g) y off ρ h t σ →
      wordPerm lift (((AL.den σ).take (inLen ws f)).map Sigma.fst) = inProgram f ∧
        J f (y.take (nVars f)) off (permLift (outP g) ρ)
            (topCL code act inProgram outP g (y.drop (nVars f)) ρ * act (permTwist (inProgram g) (outP g) ρ) h)
            (permTwist (inProgram g) (outP g) ρ * t) (AL.take (inLen ws f) σ) ∧
          J g (y.drop (nVars f)) (off + nWord f) ρ h t (AL.drop (inLen ws f) σ))
    (hleaf' : ∀ s y off ρ τ, IsLeafC s → J' s y off ρ τ → C' s y off ρ τ)
    (hcomp' : ∀ f g y off ρ τ, J' (.comp f g) y off ρ τ →
      J' f (y.take (nVars f)) off ρ τ ∧
        J' g (y.drop (nVars f)) (off + nWord f) ρ (outOL code act inProgram outP ws AL HoutL f (y.take (nVars f)) off ρ τ))
    (htensor' : ∀ f g y off ρ τ, J' (.tensor f g) y off ρ τ →
      J' f (y.take (nVars f)) off (permLift (outP g) ρ)
          (AL.move (topCL code act inProgram outP g (y.drop (nVars f)) ρ) (permLift (inProgram f) (permLift (outP g) ρ))
            (AL.take (inLen ws f) τ)) ∧
        J' g (y.drop (nVars f)) (off + nWord f) ρ (AL.drop (inLen ws f) τ)) :
    ∀ (s : CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H) (h : R.Perms) (t : H) (σ : AL.Sel), J s y off ρ h t σ →
      FlowIL code act inProgram outP ws AL HoutL carries isIslandC C C' lift s y off ρ h t σ
  | .comp f g, y, off, ρ, h, t, σ, hJ => by
      show (if isIslandC (.comp f g) then
          FlowOutL code act inProgram outP ws AL HoutL C' (.comp f g) y off ρ (AL.move h (permLift (inProgram (.comp f g)) ρ) σ)
        else if occReadNode carries f g then C (.comp f g) y off ρ h t σ
        else FlowIL code act inProgram outP ws AL HoutL carries isIslandC C C' lift f (y.take (nVars f)) off ρ h t σ ∧
          FlowIL code act inProgram outP ws AL HoutL carries isIslandC C C' lift g (y.drop (nVars f)) (off + nWord f) ρ 1 1
            (outOL code act inProgram outP ws AL HoutL f (y.take (nVars f)) off ρ (AL.move h (permLift (inProgram f) ρ) σ)))
      cases hi : isIslandC (.comp f g) with
      | true =>
          rw [ite_eq_left rfl]
          exact flowOutL_of code act inProgram outP ws AL HoutL C' J' hleaf' hcomp' htensor' _ _ _ _ _
            (hisl f g y off ρ h t σ hi hJ)
      | false =>
          rw [ite_eq_right Bool.false_ne_true]
          cases ho : occReadNode carries f g with
          | true =>
              rw [ite_eq_left rfl]
              exact hocc f g y off ρ h t σ hi ho hJ
          | false =>
              rw [ite_eq_right Bool.false_ne_true]
              obtain ⟨hf, hg⟩ := hcomp f g y off ρ h t σ hi ho hJ
              exact ⟨flowIL_of J J' hleaf hisl hocc hcomp htensor hleaf' hcomp' htensor' f _ _ _ _ _ _ hf,
                flowIL_of J J' hleaf hisl hocc hcomp htensor hleaf' hcomp' htensor' g _ _ _ _ _ _ hg⟩
  | .tensor f g, y, off, ρ, h, t, σ, hJ => by
      obtain ⟨hl, hf, hg⟩ := htensor f g y off ρ h t σ hJ
      exact ⟨hl, flowIL_of J J' hleaf hisl hocc hcomp htensor hleaf' hcomp' htensor' f _ _ _ _ _ _ hf,
        flowIL_of J J' hleaf hisl hocc hcomp htensor hleaf' hcomp' htensor' g _ _ _ _ _ _ hg⟩
  | .occ _, y, off, ρ, h, t, σ, hJ => hleaf _ y off ρ h t σ trivial hJ
  | .read _, y, off, ρ, h, t, σ, hJ => hleaf _ y off ρ h t σ trivial hJ
  | .select _, y, off, ρ, h, t, σ, hJ => hleaf _ y off ρ h t σ trivial hJ
  | .table _ _ _, y, off, ρ, h, t, σ, hJ => hleaf _ y off ρ h t σ trivial hJ
  | .identity _, y, off, ρ, h, t, σ, hJ => hleaf _ y off ρ h t σ trivial hJ
  | .cup _, y, off, ρ, h, t, σ, hJ => hleaf _ y off ρ h t σ trivial hJ
  | .cap _, y, off, ρ, h, t, σ, hJ => hleaf _ y off ρ h t σ trivial hJ

variable {X : CompressedExpansion S}

end Inv

end SymPlGH.Evaluation.Odd.Record.EvenProg
