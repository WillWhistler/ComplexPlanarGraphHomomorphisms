module

public import SymPlGH.Evaluation.Odd.Record.CombCapAt
public import SymPlGH.Evaluation.Odd.Record.HeightLevelsAt
public import SymPlGH.Evaluation.Odd.Record.Corner.CornerMemberAt

/-!
# The families of the comb at a member of a family

See Section 15.

The family of a join of the comb is a family of projected candidates of the prefix and the letter (`NodeFacts`); the
corner of the prefix and the corner of the letter, read at the member reached at the right end of the prefix,
juxtapose to a block average acting on chain composites as the product of the two corners (`juxt_corner_join`); so the
family of a join is bounded at the sum of the levels of its halves (`famBounded_join_level`), and the families of the
comb are bounded at the levels `k + 2` (`PhaseWire.famBounded_combTreeK`).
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

namespace PhaseWire

open VerificationData (classThreeCycles)
open VerShared (clsL_clsPfx letterCls_clsR_clsPfx)
open VerShared (opCoords classAverageOp permOp clsL clsR)
open _root_.SymPlGH.Evaluation.Odd.Record.Height (FamBounded KeyBounded famConst matBound_zero)

variable {V : VerShared R laws} {A : PhaseAction V} {Wa : PhaseWire A} {F : PhaseFamily A} {i₀ : F.ι}
  {Cl : Type} [Fintype Cl] [DecidableEq Cl] {d : ℕ}

/-- **The family of the prefix of length `k + 1` of the comb is bounded at the level `k + 2`**
(Section 15): the family of a join is a family of projected candidates of the prefix and the letter
(`NodeFacts`), bounded
at the sum of the levels of its halves (`famBounded_join_level`) through the juxtaposed corners of the halves
(`juxt_corner_join`), when the first letter is bounded at the level `2`, every right letter at the level `1`, and the
actions of the class three-cycles of the prefix of length `k + 2`, when the member reaches a member along it, are keys
of the level `k + 3`; at a node the member does not reach, the corner projection and the family vanish. -/
theorem famBounded_combTreeK {St : F.ElemStatic i₀ Cl d} {a : ℕ → Fin V.pieces} {cl : ℕ → Cl}
    {Dn : ∀ k, (F.F i₀).NMor [] (pfx a k)} {xs : (b : Fin V.pieces) → ℕ → A.St [b]}
    (Λ : ElemLaws Wa St a cl Dn xs) (hd : 0 < d) {Kf D₀ B₀ T dmax : ℕ} (hdmax : ∀ x, R.letterDim x ≤ dmax)
    (hKf : famConst L R D₀ B₀ T dmax ≤ Kf)
    (htest : ∀ k, (F.trm i₀ (pfx a (k + 2))).isSome →
      ∀ g ∈ classThreeCycles (clsPfx cl a (k + 2)), ∀ S : (F.F i₀).NMor [] (pfx a (k + 2)),
      S.ω = opCoords (pfx a (k + 2)) (V.permOp (pfx a (k + 2)) g) →
        KeyBounded D₀ B₀ T (k + 3) (PhaseComp.stateMat (pfx a (k + 2)) S))
    (hfirst : FamBounded Kf 2 (PhaseComp.labelFamily (pfx a 1) (Dn 1) (St.fval (a 0) (cl 0)).1.2.2))
    (hright : ∀ k (D₂ : (F.F (St.jOf (pfx a (k + 1)))).NMor [] [a (k + 1)]),
      D₂.ω = opCoords [a (k + 1)] (V.classAverageOp [a (k + 1)] fun _ => cl (k + 1)) →
      FamBounded Kf 1 (PhaseComp.labelFamily [a (k + 1)] D₂
        (St.rval (St.jOf (pfx a (k + 1))) (a (k + 1)) (cl (k + 1))).1.2.2)) :
    ∀ k, FamBounded Kf (k + 2) (PhaseComp.labelFamily (pfx a (k + 1)) (Dn (k + 1)) (combEval St a cl (k + 1)).1.2.2)
  | 0 => hfirst
  | k + 1 => by
    -- a node the member does not reach: its corner projection vanishes, and so does its family
    cases hs : F.trm i₀ (pfx a (k + 2)) with
    | none =>
      have h0 := PhaseComp.stateMat_eq_zero_of_readers Λ.hA (Dn (k + 1 + 1)) (Λ.hF.trm_none i₀ _ hs)
      refine ⟨1, 0, fun s => ?_, Nat.one_pos, Nat.one_le_two_pow, Nat.zero_le _⟩
      rw [show PhaseComp.labelFamily (pfx a (k + 1 + 1)) (Dn (k + 1 + 1)) (combEval St a cl (k + 1 + 1)).1.2.2 s =
        0 by simp only [PhaseComp.labelFamily, h0, Matrix.zero_mul]]
      exact matBound_zero
    | some j =>
      have hs₁ : F.trm i₀ (pfx a (k + 1)) = some (St.jOf (pfx a (k + 1))) := by
        refine Λ.trm k ?_
        have hs₂ : (F.trm i₀ (pfx a (k + 1) ++ [a (k + 1)])).isSome := by
          rw [show pfx a (k + 1) ++ [a (k + 1)] = pfx a (k + 2) from rfl, hs]
          rfl
        rw [PhaseFamily.trm_left_of_isSome Λ.hF i₀ (pfx a (k + 1)) [a (k + 1)] hs₂]
        rfl
      have ih := famBounded_combTreeK Λ hd hdmax hKf htest hfirst hright k
      obtain ⟨-, -, -, labs₁, Cs₁, n₁, -, -, hf₁, hv₁, -⟩ := elemInv_combTreeK Λ hd k
      obtain ⟨-, hfacts⟩ := elemInv_step Λ hd k _ (elemInv_combTreeK Λ hd k)
      obtain ⟨D₂, ℓ₂, hD₂, -, hf₂, hl₂, -, hrep, -⟩ := hfacts
      have hlabs := congrArg (fun x => x.2.2) hv₁
      simp only at hlabs
      rw [← hlabs] at hf₁
      have hcR : clsR (V := V) (pfx a (k + 1)) [a (k + 1)] (clsPfx cl a (k + 2)) = fun _ => cl (k + 1) := by
        funext x
        have hx : x = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by
          have h1 := x.isLt
          simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.lt_one_iff] at h1
          exact h1)
        rw [hx]
        exact letterCls_clsR_clsPfx cl a (k + 1)
      have hD₂' : D₂.ω = opCoords [a (k + 1)]
          (V.classAverageOp [a (k + 1)]
            (clsR (V := V) (pfx a (k + 1)) [a (k + 1)] (clsPfx cl a (k + 2)))) := by
        rw [hcR]
        exact hD₂
      have hD₁' : (Dn (k + 1)).ω = opCoords (pfx a (k + 1))
          (V.classAverageOp (pfx a (k + 1))
            (clsL (V := V) (pfx a (k + 1)) [a (k + 1)] (clsPfx cl a (k + 2)))) := by
        rw [clsL_clsPfx]
        exact Λ.hD (k + 1)
      obtain ⟨y, hy, hjoin⟩ := PhaseFamily.juxt_corner_join Λ.hA Λ.hF Λ.hAL i₀ (St.jOf (pfx a (k + 1)))
        (pfx a (k + 1)) [a (k + 1)] hs₁ (clsPfx cl a (k + 2)) (clsPfx_refines cl a Λ.hcl (k + 2))
        (Λ.liveP (k + 2)) (Λ.live k) (Dn (k + 1)) hD₁' D₂ hD₂'
      have hb₂ := hright k D₂ hD₂
      rw [hl₂] at hb₂
      have hσ : (pfx a (k + 1) ++ [a (k + 1)]).length ≤ k + 2 + 1 := by
        rw [List.length_append, length_pfx]
        simp
      exact PhaseComp.famBounded_join_level (Λ.hAL i₀) (pfx a (k + 1)) [a (k + 1)] (Λ.liveP (k + 2)) (by omega) le_rfl
        hσ (clsPfx cl a (k + 2)) (clsPfx_refines cl a Λ.hcl (k + 2)) (Dn (k + 2)) (Λ.hD (k + 2)) y hy _ _ hjoin _ _
        hf₁.nodeFamily hf₂.nodeFamily hdmax hKf ih hb₂ (fun g hg S hS => htest k (by rw [hs]; rfl) g hg S hS) _
        hrep

end PhaseWire

end SymPlGH.Evaluation.Odd.Record
