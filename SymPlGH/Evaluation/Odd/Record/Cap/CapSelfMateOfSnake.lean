module

public import SymPlGH.Evaluation.Odd.Record.OMateTwist
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedActMirror
public import SymPlGH.Evaluation.Odd.Record.PhysicalAdjointTrace

@[expose] public section

attribute [local simp] Function.swap

/-!
# A projection compressing a self-pairing to an exact pairing is its own mate (Lemma 15.17)

Lemma 15.17 (the cup of the vacuum is symmetric: the counit is tracial, and the squared Hilbert–Schmidt norm of
`W - Wᵀ` vanishes; with standard bends the contractions are ordinary positive traces).

For a self-pairing `P` of an opened word `w` whose cap is the adjoint of its cup, and whose bend trace
`A ↦ cap (A ⊗ 1) cup` has the trace of `A` at the unit, let `e` be a self-adjoint idempotent bimodule map of `w` and
`g` its mate. If `e g e = e` (the snake identity of the pairing compressed by `e`), then `e` is its own mate for the
cap: `cap (e ⊗ 1) = cap (1 ⊗ e)` (`RecordDatum.OPairing.cap_selfMate_of_snake`).

The adjoint of the mate is an involution (`mateAdjoint_mateAdjoint`), so `e g e = e` gives `g e g = g`. The four
densities of `σ₁ = cap (e ⊗ 1)` and `σ₂ = cap (1 ⊗ e)` are bend traces of `e`, `g` and `g e`, whose traces at the
unit agree by cyclicity, so `σ₁ - σ₂` has density of trace zero and vanishes by positivity.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Structure (mateAdjoint mateAdjoint_comp)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace OPairing

variable {w : List (Fin R.letters)}

/-- **The bend trace through a self-pairing**: `cap (A ⊗ 1) cup : [] → []`. -/
def pairTrace (P : OPairing laws w w) (A : R.OMap w w) : R.OMap [] [] :=
  ocomp laws P.cap (ocomp laws (otensor laws A (oid laws w)) P.cup)

/-- The pairing trace of a bimodule map is a bimodule map. -/
theorem obimod_pairTrace (P : OPairing laws w w) {A : R.OMap w w} (hA : R.OBimod laws A) :
    R.OBimod laws (pairTrace P A) :=
  obimod_ocomp P.obimod_cap (obimod_ocomp (obimod_otensor hA (obimod_oid laws w)) P.obimod_cup)

/-- The reading of the bend trace. -/
theorem wordRd_pairTrace (P : OPairing laws w w) {A : R.OMap w w} (hA : R.OBimod laws A) :
    wordRd laws (pairTrace P A) =
      P.P.coevaluation' ≫ (wordRd laws A ▷ (⟨w⟩ : WordCat laws)) ≫ P.P.evaluation' := by
  unfold pairTrace
  rw [wordRd_ocomp laws (obimod_ocomp (obimod_otensor hA (obimod_oid laws w)) P.obimod_cup) P.obimod_cap,
    wordRd_ocomp laws P.obimod_cup (obimod_otensor hA (obimod_oid laws w)),
    wordRd_otensor laws hA (obimod_oid laws w), wordRd_oid, ← P.hcup, ← P.hcap, MonoidalCategory.tensorHom_id,
    Category.assoc]

omit laws in
/-- The adjoint of a difference is the difference of the adjoints. -/
alias adj_sub' := SymPlGH.Evaluation.Odd.Record.RecordDatum.adj_sub

set_option maxHeartbeats 800000 in
/-- **A projection compressing a self-pairing to an exact pairing is its own mate** (Section 15): for a
self-pairing whose cap is the adjoint of its cup and whose bend trace keeps traces at the unit, a self-adjoint
idempotent bimodule map `e` with `e g e = e` for its mate `g` satisfies `cap (e ⊗ 1) = cap (1 ⊗ e)`. -/
theorem cap_selfMate_of_snake (P : OPairing laws w w)
    (hdag : P.P.evaluation' = (wordDagger laws).adjoint P.P.coevaluation')
    (htr : ∀ A : R.OMap w w, R.OBimod laws A →
      Matrix.trace (atUnit (R.regAlgebra laws) (pairTrace P A)) = Matrix.trace (atUnit (R.regAlgebra laws) A))
    {e : R.OMap w w} (he : R.OBimod laws e) (hee : ocomp laws e e = e) (hea : oadj laws e = e)
    (hsn : ocomp laws e (ocomp laws (obend P P e) e) = e) :
    ocomp laws P.cap (otensor laws e (oid laws w)) = ocomp laws P.cap (otensor laws (oid laws w) e) := by
  have hg : R.OBimod laws (obend P P e) := obimod_obend P P he
  have hgr := wordRd_obend P P he
  -- the readings
  have hea' : (wordDagger laws).adjoint (wordRd laws e) = wordRd laws e := by rw [← wordRd_oadj laws he, hea]
  have hee' : wordRd laws e ≫ wordRd laws e = wordRd laws e := by rw [← wordRd_ocomp laws he he, hee]
  have hsn' : wordRd laws e ≫ wordRd laws (obend P P e) ≫ wordRd laws e = wordRd laws e := by
    have k := congrArg (wordRd laws) hsn
    rw [wordRd_ocomp laws (obimod_ocomp hg he) he, wordRd_ocomp laws he hg] at k
    rw [← Category.assoc]
    exact k
  have heta : (wordDagger laws).adjoint P.P.evaluation' = P.P.coevaluation' := by
    rw [hdag, (wordDagger laws).adjoint_adjoint]
  -- the mate passes the cap
  have hW1 : (wordRd laws (obend P P e) ▷ (⟨w⟩ : WordCat laws)) ≫ P.P.evaluation' =
      ((⟨w⟩ : WordCat laws) ◁ wordRd laws e) ≫ P.P.evaluation' := by
    rw [hgr]
    exact @rightAdjointMate_comp_evaluation (WordCat laws) _ _ ⟨w⟩ ⟨w⟩
      (@HasRightDual.mk (WordCat laws) _ _ ⟨w⟩ ⟨w⟩ P.P) (@HasRightDual.mk (WordCat laws) _ _ ⟨w⟩ ⟨w⟩ P.P)
      (wordRd laws e)
  -- `g g = g`
  have hgg' : wordRd laws (obend P P e) ≫ wordRd laws (obend P P e) = wordRd laws (obend P P e) := by
    rw [hgr]
    refine (@comp_rightAdjointMate (WordCat laws) _ _ ⟨w⟩ ⟨w⟩ ⟨w⟩
      (@HasRightDual.mk (WordCat laws) _ _ ⟨w⟩ ⟨w⟩ P.P) (@HasRightDual.mk (WordCat laws) _ _ ⟨w⟩ ⟨w⟩ P.P)
      (@HasRightDual.mk (WordCat laws) _ _ ⟨w⟩ ⟨w⟩ P.P) (wordRd laws e) (wordRd laws e)).symm.trans ?_
    rw [hee']
  -- `g e g = g`, by the adjoint of the mate
  have hM : mateAdjoint (wordDagger laws) P.P P.P (wordRd laws e) =
      (wordDagger laws).adjoint (wordRd laws (obend P P e)) := by
    rw [hgr]
    rfl
  have hMM : mateAdjoint (wordDagger laws) P.P P.P ((wordDagger laws).adjoint (wordRd laws (obend P P e))) =
      wordRd laws e := by
    rw [← hM]
    exact mateAdjoint_mateAdjoint (wordDagger laws) P.P P.P P.P P.P hdag hdag (wordRd laws e)
  have h1 : wordRd laws e ≫ (wordDagger laws).adjoint (wordRd laws (obend P P e)) ≫ wordRd laws e =
      wordRd laws e := by
    have k := congrArg (wordDagger laws).adjoint hsn'
    simp only [(wordDagger laws).adjoint_comp, hea', Category.assoc] at k
    exact k
  have h2 : (wordDagger laws).adjoint (wordRd laws (obend P P e)) ≫ wordRd laws e ≫
      (wordDagger laws).adjoint (wordRd laws (obend P P e)) =
        (wordDagger laws).adjoint (wordRd laws (obend P P e)) := by
    have k := congrArg (mateAdjoint (wordDagger laws) P.P P.P) h1
    rw [mateAdjoint_comp (wordDagger laws) P.P P.P P.P, mateAdjoint_comp (wordDagger laws) P.P P.P P.P, hM, hMM] at k
    exact k
  have hgeg' : wordRd laws (obend P P e) ≫ wordRd laws e ≫ wordRd laws (obend P P e) =
      wordRd laws (obend P P e) := by
    have k := congrArg (wordDagger laws).adjoint h2
    simp only [(wordDagger laws).adjoint_comp, (wordDagger laws).adjoint_adjoint, hea', Category.assoc] at k
    exact k
  -- back to opened maps
  have hgg : ocomp laws (obend P P e) (obend P P e) = obend P P e :=
    wordRd_injective laws (obimod_ocomp hg hg) hg (by rw [wordRd_ocomp laws hg hg, hgg'])
  have hgeg : ocomp laws (obend P P e) (ocomp laws e (obend P P e)) = obend P P e :=
    wordRd_injective laws (obimod_ocomp hg (obimod_ocomp he hg)) hg (by
      rw [wordRd_ocomp laws (obimod_ocomp he hg) hg, wordRd_ocomp laws hg he, Category.assoc, hgeg'])
  -- the two caps and their densities
  set σ₁ := ocomp laws P.cap (otensor laws e (oid laws w)) with hσ₁d
  set σ₂ := ocomp laws P.cap (otensor laws (oid laws w) e) with hσ₂d
  have hσ₁ : R.OBimod laws σ₁ := obimod_ocomp P.obimod_cap (obimod_otensor he (obimod_oid laws w))
  have hσ₂ : R.OBimod laws σ₂ := obimod_ocomp P.obimod_cap (obimod_otensor (obimod_oid laws w) he)
  have r₁ : wordRd laws σ₁ = (wordRd laws e ▷ (⟨w⟩ : WordCat laws)) ≫ P.P.evaluation' := by
    rw [hσ₁d, wordRd_ocomp laws (obimod_otensor he (obimod_oid laws w)) P.obimod_cap,
      wordRd_otensor laws he (obimod_oid laws w), wordRd_oid, ← P.hcap, MonoidalCategory.tensorHom_id]
  have r₂ : wordRd laws σ₂ = ((⟨w⟩ : WordCat laws) ◁ wordRd laws e) ≫ P.P.evaluation' := by
    rw [hσ₂d, wordRd_ocomp laws (obimod_otensor (obimod_oid laws w) he) P.obimod_cap,
      wordRd_otensor laws (obimod_oid laws w) he, wordRd_oid, ← P.hcap, MonoidalCategory.id_tensorHom]
  have a₁ : (wordDagger laws).adjoint (wordRd laws σ₁) =
      P.P.coevaluation' ≫ (wordRd laws e ▷ (⟨w⟩ : WordCat laws)) := by
    rw [r₁, (wordDagger laws).adjoint_comp, (wordDagger laws).adjoint_whiskerRight, hea', heta]
  have a₂ : (wordDagger laws).adjoint (wordRd laws σ₂) =
      P.P.coevaluation' ≫ ((⟨w⟩ : WordCat laws) ◁ wordRd laws e) := by
    rw [r₂, (wordDagger laws).adjoint_comp, (wordDagger laws).adjoint_whiskerLeft, hea', heta]
  have dens : ∀ {σ σ' : R.OMap (w ++ w) []}, R.OBimod laws σ → R.OBimod laws σ' →
      wordRd laws (ocomp laws σ (oadj laws σ')) = (wordDagger laws).adjoint (wordRd laws σ') ≫ wordRd laws σ :=
    fun hs hs' => by rw [wordRd_ocomp laws (obimod_oadj laws hs') hs, wordRd_oadj laws hs']
  have hge := obimod_ocomp hg he
  have d11 : ocomp laws σ₁ (oadj laws σ₁) = pairTrace P e :=
    wordRd_injective laws (obimod_ocomp hσ₁ (obimod_oadj laws hσ₁)) (obimod_pairTrace P he) (by
      rw [dens hσ₁ hσ₁, a₁, r₁, wordRd_pairTrace P he, Category.assoc, ← Category.assoc (wordRd laws e ▷ _),
        ← MonoidalCategory.comp_whiskerRight, hee'])
  have d22 : ocomp laws σ₂ (oadj laws σ₂) = pairTrace P (obend P P e) :=
    wordRd_injective laws (obimod_ocomp hσ₂ (obimod_oadj laws hσ₂)) (obimod_pairTrace P hg) (by
      rw [dens hσ₂ hσ₂, a₂, r₂, wordRd_pairTrace P hg, Category.assoc, ← Category.assoc (_ ◁ wordRd laws e),
        ← MonoidalCategory.whiskerLeft_comp, hee', hW1])
  have d12 : ocomp laws σ₁ (oadj laws σ₂) = pairTrace P (ocomp laws (obend P P e) e) :=
    wordRd_injective laws (obimod_ocomp hσ₁ (obimod_oadj laws hσ₂)) (obimod_pairTrace P hge) (by
      rw [dens hσ₁ hσ₂, a₂, r₁, wordRd_pairTrace P hge, wordRd_ocomp laws he hg,
        MonoidalCategory.comp_whiskerRight]
      simp only [Category.assoc, hW1, MonoidalCategory.whisker_exchange_assoc])
  have d21 : ocomp laws σ₂ (oadj laws σ₁) = pairTrace P (ocomp laws (obend P P e) e) :=
    wordRd_injective laws (obimod_ocomp hσ₂ (obimod_oadj laws hσ₁)) (obimod_pairTrace P hge) (by
      rw [dens hσ₂ hσ₁, a₁, r₂, wordRd_pairTrace P hge, wordRd_ocomp laws he hg,
        MonoidalCategory.comp_whiskerRight]
      simp only [Category.assoc, hW1])
  -- traces at the unit
  have hc : ∀ {u v x : List (Fin R.letters)} (a : R.OMap v x) (b : R.OMap u v),
      atUnit (R.regAlgebra laws) (ocomp laws a b) = atUnit (R.regAlgebra laws) a * atUnit (R.regAlgebra laws) b :=
    fun a b => atUnit_compNode _ a b
  set E := atUnit (R.regAlgebra laws) e
  set G := atUnit (R.regAlgebra laws) (obend P P e)
  have hEE : E * E = E := by rw [← hc, hee]
  have hEGE : E * (G * E) = E := by rw [← hc, ← hc, hsn]
  have hGEG : G * (E * G) = G := by rw [← hc, ← hc, hgeg]
  have hGG : G * G = G := by rw [← hc, hgg]
  have tGE : Matrix.trace (G * E) = Matrix.trace E := by
    calc Matrix.trace (G * E) = Matrix.trace ((G * E) * E) := by rw [Matrix.mul_assoc, hEE]
      _ = Matrix.trace (E * (G * E)) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace E := by rw [hEGE]
  have tG : Matrix.trace G = Matrix.trace E := by
    calc Matrix.trace G = Matrix.trace (G * (E * G)) := by rw [hGEG]
      _ = Matrix.trace ((E * G) * G) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (G * E) := by rw [Matrix.mul_assoc, hGG, Matrix.trace_mul_comm]
      _ = Matrix.trace E := tGE
  set M₁ := atUnit (R.regAlgebra laws) σ₁
  set M₂ := atUnit (R.regAlgebra laws) σ₂
  have tr : ∀ {σ σ' : R.OMap (w ++ w) []},
      Matrix.trace (atUnit (R.regAlgebra laws) σ * R.adj (atUnit (R.regAlgebra laws) σ')) =
        Matrix.trace (atUnit (R.regAlgebra laws) (ocomp laws σ (oadj laws σ'))) :=
    fun {σ σ'} => by rw [hc, atUnit_oadj]
  have t11 : Matrix.trace (M₁ * R.adj M₁) = Matrix.trace E := by rw [tr, d11, htr e he]
  have t22 : Matrix.trace (M₂ * R.adj M₂) = Matrix.trace E := by rw [tr, d22, htr _ hg, tG]
  have t12 : Matrix.trace (M₁ * R.adj M₂) = Matrix.trace E := by rw [tr, d12, htr _ hge, hc, tGE]
  have t21 : Matrix.trace (M₂ * R.adj M₁) = Matrix.trace E := by rw [tr, d21, htr _ hge, hc, tGE]
  -- positivity
  have hD : M₁ - M₂ = 0 := by
    apply eq_zero_of_trace_adj_mul_self laws
    rw [Matrix.trace_mul_comm, adj_sub', Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub,
      Matrix.trace_sub, Matrix.trace_sub, t11, t12, t21, t22]
    ring
  rw [R.eq_leftExtend_atUnit laws hσ₁.1, R.eq_leftExtend_atUnit laws hσ₂.1]
  exact congrArg _ (sub_eq_zero.mp hD)

end OPairing

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
