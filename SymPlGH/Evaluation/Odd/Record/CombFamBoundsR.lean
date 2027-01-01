module

public import SymPlGH.Evaluation.Odd.Record.CombCapR
public import SymPlGH.Evaluation.Odd.Record.Corner.CornerLevelsR

/-!
# The families of the comb over a representation

Theorem 15.20 and Lemma 15.24 with its proof.

The family of a join of the comb over a representation is a family of projected candidates of the prefix and the
letter (`NodeFactsR`); the corner projections of the prefix and of the letter juxtapose to a block average acting on
chain composites as the product of the two (the field `juxt` of `ElemLawsR`); so the family of a join is bounded at
the sum of the levels of its halves (`PhaseComp.ElemRep.famBounded_join_levelR`), and the families of the comb are
bounded at the levels `ρ.level` of the prefixes (`PhaseComp.famBounded_combTreeKR`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Statement
open RecordDatum JoinCore JoinProg
open scoped BigOperators
open CombExt (pfx clsPfx length_pfx clsPfx_refines)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace PhaseComp

open VerificationData (classThreeCycles)
open VerShared (opCoords classAverageOp permOp)
open _root_.SymPlGH.Evaluation.Odd.Record.Height (FamBounded KeyBounded famConst)

variable {V : VerShared R laws} {A : PhaseAction V} {C : PhaseComp A} {ρ : ElemRep A}
  {Rch : List (Fin V.pieces) → Prop} {Cl : Type} [Fintype Cl] [DecidableEq Cl] {d : ℕ}

/-- **The family of the prefix of length `k + 1` of the comb over a representation is bounded at the level of the
prefix** (Section 15): the family of a join is a family of projected candidates of the prefix and the
letter (`NodeFactsR`), bounded at the sum of the levels of its halves (`ElemRep.famBounded_join_levelR`) through the
juxtaposed corner projections of the halves (the field `juxt`), when the first letter and the right letters are bounded
at their levels, and the left and right actions of the class
three-cycles of the prefix of length `k + 2` are keys of its level. -/
theorem famBounded_combTreeKR {G : List (Fin V.pieces) → Prop} {letCut : List (Fin V.pieces) → R.Reg → L.K}
    {St : ElemStaticR C ρ Rch Cl d} {a : ℕ → Fin V.pieces} {cl : ℕ → Cl} {Dn : ∀ k, C.NMor [] (pfx a k)}
    {xs : (b : Fin V.pieces) → ℕ → A.St [b]} (Λ : ElemLawsR G letCut St a cl Dn xs) (hd : 0 < d)
    {Kf D₀ B₀ T dmax : ℕ} (hdmax : ∀ x, R.letterDim x ≤ dmax)
    (hKf : 2 * famConst L R D₀ B₀ T dmax ≤ Kf)
    (htest : ∀ k, ∀ g ∈ classThreeCycles (clsPfx cl a (k + 2)), ∀ S : C.NMor [] (pfx a (k + 2)),
      S.ω = opCoords (pfx a (k + 2)) (V.permOp (pfx a (k + 2)) g) →
        KeyBounded D₀ B₀ T (ρ.level (pfx a (k + 2))) (ρ.rep (pfx a (k + 2)) S.1) ∧
          KeyBounded D₀ B₀ T (ρ.level (pfx a (k + 2))) (ρ.repR (pfx a (k + 2)) S.1))
    (hfirst : FamBounded Kf (ρ.level (pfx a 1))
      (ρ.labelFamily (pfx a 1) (Dn 1).1 (St.fval (a 0) (cl 0)).1.2.2))
    (hright : ∀ k, FamBounded Kf (ρ.level [a (k + 1)])
      (ρ.labelFamily [a (k + 1)] (St.letCor (pfx a (k + 1)) (a (k + 1)))
        (St.rval (pfx a (k + 1)) (a (k + 1)) (cl (k + 1))).1.2.2)) :
    ∀ k, FamBounded Kf (ρ.level (pfx a (k + 1)))
      (ρ.labelFamily (pfx a (k + 1)) (Dn (k + 1)).1 (combEvalR St a cl (k + 1)).1.2.2)
  | 0 => hfirst
  | k + 1 => by
    have ih := famBounded_combTreeKR Λ hd hdmax hKf htest hfirst hright k
    obtain ⟨-, -, -, labs₁, Cs₁, n₁, -, -, hf₁, hv₁, -⟩ := elemInvR_combTreeKR Λ hd k
    obtain ⟨ℓ₂, -, hf₂, hl₂, -, hrep, -⟩ := nodeFactsR_combTreeKR Λ hd k
    have hlabs := congrArg (fun x => x.2.2) hv₁
    simp only at hlabs
    rw [← hlabs] at hf₁
    obtain ⟨y, hy, hjoin⟩ := Λ.juxt k
    have hb₂ := hright k
    rw [hl₂] at hb₂
    have e : ρ.level (pfx a (k + 1) ++ [a (k + 1)]) = ρ.level (pfx a (k + 1)) + ρ.level [a (k + 1)] :=
      ElemRep.level_append _ _
    have hl₁ : 1 ≤ ρ.level (pfx a (k + 1)) :=
      (show 1 ≤ (pfx a (k + 1)).length by rw [length_pfx]; omega).trans (ElemRep.length_le_level _)
    have hσ : (pfx a (k + 1) ++ [a (k + 1)]).length ≤ ρ.level (pfx a (k + 1)) + ρ.level [a (k + 1)] :=
      (ElemRep.length_le_level _).trans e.le
    have hσw : (ρ.wm.w (pfx a (k + 1) ++ [a (k + 1)])).length ≤ ρ.level (pfx a (k + 1)) + ρ.level [a (k + 1)] :=
      (ElemRep.length_wm_le_level _).trans e.le
    have htest' : ∀ g ∈ classThreeCycles (clsPfx cl a (k + 2)), ∀ S : C.NMor [] (pfx a (k + 1) ++ [a (k + 1)]),
        S.ω = opCoords (pfx a (k + 1) ++ [a (k + 1)]) (V.permOp (pfx a (k + 1) ++ [a (k + 1)]) g) →
          KeyBounded D₀ B₀ T (ρ.level (pfx a (k + 1)) + ρ.level [a (k + 1)])
              (ρ.rep (pfx a (k + 1) ++ [a (k + 1)]) S.1) ∧
            KeyBounded D₀ B₀ T (ρ.level (pfx a (k + 1)) + ρ.level [a (k + 1)])
              (ρ.repR (pfx a (k + 1) ++ [a (k + 1)]) S.1) := fun g hg S hS => by
      rw [← e]
      exact htest k g hg S hS
    have h := ElemRep.famBounded_join_levelR Λ.hA Λ.hρ (pfx a (k + 1)) [a (k + 1)] (Λ.liveP (k + 2)) hl₁
      (ElemRep.one_le_level_single _) hσ hσw (clsPfx cl a (k + 2)) (clsPfx_refines cl a Λ.hcl (k + 2)) (Dn (k + 2))
      (Λ.hD (k + 2)) y hy _ _
      hjoin _ _ hf₁.nodeFamily hf₂.nodeFamily hdmax hKf ih hb₂ htest' _ hrep
    show FamBounded Kf (ρ.level (pfx a (k + 1) ++ [a (k + 1)])) _
    rw [e]
    exact h

end PhaseComp

end SymPlGH.Evaluation.Odd.Record
