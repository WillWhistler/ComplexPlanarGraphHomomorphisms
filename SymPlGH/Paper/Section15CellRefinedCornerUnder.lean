module

public import SymPlGH.Paper.Section15RefineTensor
public import SymPlGH.Evaluation.Odd.Fine.PassingComponentBelow
public import SymPlGH.Evaluation.Odd.Fine.CutUnitReading

@[expose] public section

attribute [local simp] Function.swap

/-!
# A corner of a refined reference under the image of an old corner (Lemma 15.17, step 15.p.4)

At a reference refined by new codes, the cut is opened at a corner `V'` of the refined reference that passes the
refined strand carriers, is minimal among the projections passing them, and lies under the image of the old corner
`V`: `ρ(V Vᴴ) (V' V'ᴴ) = V' V'ᴴ` (`Under`), with `ρ` the star homomorphism of the column chain. Under this clause
the refined identity is the identity (`refineMat_one_of_under`).

* `mul_proj_of_le`: a matrix of the reference fixing a passing projection `h` fixes every corner below `h`;
* `exists_carrierComponent_under_le`: below a nonzero passing projection `h` under the image of `V` there is a
  minimal passing corner `V'` of positive rank under the image of `V`;
* `exists_carrierComponent_under`: the same when the image `ρ(V Vᴴ)` itself passes the refined carriers and is
  nonzero.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Structure

/-- The projection `V Vᴴ` of coordinates of rank zero is zero. -/
theorem rank_pos_of_ne_zero {k r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ} (h : V * Vᴴ ≠ 0) : 0 < r := by
  rcases Nat.eq_zero_or_pos r with hr | hr
  · subst hr
    exact absurd (by ext i j; simp [Matrix.mul_apply]) h
  · exact hr

/-- **A matrix fixing a central projection `h` fixes every projection below `h`.** -/
theorem mul_proj_of_le {k : ℕ} {A : StarSubalgebra ℂ (Matrix (Fin k) (Fin k) ℂ)} {u h q : Matrix (Fin k) (Fin k) ℂ}
    (hq : q ∈ A) (hcent : ∀ T ∈ A, h * T = T * h) (hu : u * h = h) (hqh : q * h = q) : u * q = q := by
  calc u * q = u * (h * q) := by rw [hcent q hq, hqh]
    _ = q := by rw [← Matrix.mul_assoc, hu, hcent q hq, hqh]

variable {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
  {F : CodeFamily σ} {G : CodeFamily τ} {C : MixedCrossing F G}
  {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ} {R : F.SlotResolution sort k}
  {n' : ℕ} {sort' : Fin (n' + 2) → σ ⊕ τ} {k' : ℕ} {R' : (F.sum G C).SlotResolution sort' k'}
  (Cn : RefChain R ((F.sum G C).compMulOf sort' R'.ι) R'.unitCol)
  {r : ℕ} (V : Matrix (Fin k) (Fin r) ℂ)
  {J : Type} {Y : J → Type} [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)] (P' : ∀ j, (F.sum G C).Carrier (Y j))

/-- **A minimal passing corner under the image of the old corner, below a passing projection** (Lemma 15.17): below
a nonzero projection `h` of the refined reference passing the compressed passages of the refined carriers and fixed
by the image `ρ(V Vᴴ)` of the old corner, there is a corner `V'` of the refined reference of positive rank, with
`V' V'ᴴ h = V' V'ᴴ`, under the image of `V`, passing the carriers, below which every passing projection is `0` or
`V' V'ᴴ`. Its corner algebra has positive dimension. -/
theorem exists_carrierComponent_under_le {h : Matrix (Fin k') (Fin k') ℂ}
    (hh : PassingProj ((F.sum G C).compMulOf sort' R'.ι) R'.unitCol R'.specialDaggerFrobenius
      (fun j => (F.sum G C).compPass (P' j) sort' R'.ι) h) (hh0 : h ≠ 0)
    (hunder : frobeniusLeftAction ((F.sum G C).compMulOf sort' R'.ι) (Cn.K * (V * Vᴴ * R.unitCol)) * h = h) :
    ∃ (r' : ℕ) (V' : Matrix (Fin k') (Fin r') ℂ) (hV' : CornerData R'.refAlg V') (_ : V' * V'ᴴ ∈ R'.refAlg),
      0 < r' ∧ 0 < (cornerRefFrobenius hV').k ∧ V' * V'ᴴ * h = V' * V'ᴴ ∧ Under Cn V V' ∧
      PassingProj ((F.sum G C).compMulOf sort' R'.ι) R'.unitCol R'.specialDaggerFrobenius
        (fun j => (F.sum G C).compPass (P' j) sort' R'.ι) (V' * V'ᴴ) ∧
      (∀ z, PassingProj ((F.sum G C).compMulOf sort' R'.ι) R'.unitCol R'.specialDaggerFrobenius
        (fun j => (F.sum G C).compPass (P' j) sort' R'.ι) z → z * (V' * V'ᴴ) = V' * V'ᴴ ∨ z * (V' * V'ᴴ) = 0) := by
  obtain ⟨z, hz, hz0, hzh, hmin⟩ :=
    exists_passingComponent_le (fun j => (R'.compPass_unitary' (P' j)).2) hh hh0
  obtain ⟨r', V', hV', hVz⟩ := exists_cornerData hz.idem hz.adj hz.central
  have hp' : V' * V'ᴴ ∈ R'.refAlg := hVz ▸ hz.mem
  have hne : V' * V'ᴴ ≠ 0 := hVz ▸ hz0
  have hle : V' * V'ᴴ * h = V' * V'ᴴ := hVz ▸ hzh
  exact ⟨r', V', hV', hp', rank_pos_of_ne_zero hne, cornerRefFrobenius_k_pos_of_ne R' hV' hp' hne, hle,
    mul_proj_of_le hp' hh.central hunder hle, hVz ▸ hz, fun z' hz' => hVz ▸ hmin z' hz'⟩

/-- **A minimal passing corner under the image of the old corner** (Lemma 15.17): when the image `ρ(V Vᴴ)` of the
old corner is a nonzero projection passing the refined carriers, there is a minimal passing corner `V'` of the
refined reference of positive rank under the image of `V`. -/
theorem exists_carrierComponent_under
    (hh : PassingProj ((F.sum G C).compMulOf sort' R'.ι) R'.unitCol R'.specialDaggerFrobenius
      (fun j => (F.sum G C).compPass (P' j) sort' R'.ι)
      (frobeniusLeftAction ((F.sum G C).compMulOf sort' R'.ι) (Cn.K * (V * Vᴴ * R.unitCol))))
    (hh0 : frobeniusLeftAction ((F.sum G C).compMulOf sort' R'.ι) (Cn.K * (V * Vᴴ * R.unitCol)) ≠ 0) :
    ∃ (r' : ℕ) (V' : Matrix (Fin k') (Fin r') ℂ) (hV' : CornerData R'.refAlg V') (_ : V' * V'ᴴ ∈ R'.refAlg),
      0 < r' ∧ 0 < (cornerRefFrobenius hV').k ∧ Under Cn V V' ∧
      PassingProj ((F.sum G C).compMulOf sort' R'.ι) R'.unitCol R'.specialDaggerFrobenius
        (fun j => (F.sum G C).compPass (P' j) sort' R'.ι) (V' * V'ᴴ) ∧
      (∀ z, PassingProj ((F.sum G C).compMulOf sort' R'.ι) R'.unitCol R'.specialDaggerFrobenius
        (fun j => (F.sum G C).compPass (P' j) sort' R'.ι) z → z * (V' * V'ᴴ) = V' * V'ᴴ ∨ z * (V' * V'ᴴ) = 0) := by
  obtain ⟨r', V', hV', hp', hr, hk, -, hU, hpass, hmin⟩ :=
    exists_carrierComponent_under_le Cn V P' hh hh0 hh.idem
  exact ⟨r', V', hV', hp', hr, hk, hU, hpass, hmin⟩

end SymPlGH.Paper.Section15
