module

public import SymPlGH.Evaluation.Odd.Record.AvailableRoot

/-!
# A minimal available projection below a given one (Section 15)

Lemma 15.17 (the available projections: central idempotents of the unit, closed under
products, finitely many), Theorem 15.1 (a minimal nonzero available projection `h`).

Below every nonzero available projection `e` there is a minimal nonzero available projection
(`exists_minimalAvailableProj_le`): the one of least rank among the nonzero available projections below `e`. Every
nonzero available projection below it is below `e`, so it is minimal among all available projections.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.ComplexRecordData

open Matrix

variable {C : ComplexRecordData} {Act : (Fin C.rdim → ℂ) → Prop}

/-- **Below a nonzero available projection there is a minimal nonzero available projection** (Section 15). -/
theorem exists_minimalAvailableProj_le (laws : C.ReferenceLaws) {e : Fin C.rdim → ℂ} (he : AvailableProj Act e)
    (he0 : e ≠ 0) : ∃ h, MinimalAvailableProj Act h ∧ C.prod h e = h := by
  classical
  let Q : ℕ → Prop := fun n => ∃ r, AvailableProj Act r ∧ r ≠ 0 ∧ C.prod r e = r ∧ (C.leftMul r).rank = n
  have hex : ∃ n, Q n := ⟨_, e, he, he0, he.2.1, rfl⟩
  obtain ⟨h, hav, h0, hhe, hrank⟩ := Nat.find_spec hex
  refine ⟨h, ⟨hav, h0, fun p hp hph => ?_⟩, hhe⟩
  by_cases hp0 : p = 0
  · exact Or.inl hp0
  right
  by_contra hne
  have hpe : C.prod p e = p := by
    apply eq_of_leftMul laws
    calc C.leftMul (C.prod p e) = C.leftMul (C.prod p h) * C.leftMul e := by rw [leftMul_prod laws, hph]
      _ = C.leftMul p * C.leftMul (C.prod h e) := by
        rw [leftMul_prod laws, leftMul_prod laws, Matrix.mul_assoc]
      _ = C.leftMul p := by rw [hhe, ← leftMul_prod laws, hph]
  have hLhh : C.leftMul h * C.leftMul h = C.leftMul h := by rw [← leftMul_prod laws, hav.2.1]
  have hLpp : C.leftMul p * C.leftMul p = C.leftMul p := by rw [← leftMul_prod laws, hp.2.1]
  have hLph : C.leftMul p * C.leftMul h = C.leftMul p := by rw [← leftMul_prod laws, hph]
  have hLhp : C.leftMul h * C.leftMul p = C.leftMul p := by
    rw [← leftMul_prod laws, ← (isCentral_iff_prod p).mp hp.1 h, hph]
  have hLne : C.leftMul p ≠ C.leftMul h := fun e' => hne (eq_of_leftMul laws e')
  have hlt := rank_lt_of_lt hLhh hLhp hLpp hLph hLne
  have hle := Nat.find_min' hex ⟨p, hp, hp0, hpe, rfl⟩
  rw [hrank] at hlt
  omega

end SymPlGH.Evaluation.Odd.Record.ComplexRecordData
