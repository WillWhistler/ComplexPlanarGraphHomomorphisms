module

public import SymPlGH.Paper.Section15Theorem1520PrinterGeneralInput

/-!
# A dictionary covering the nodes of bounded size

See Section 15 (Theorem 15.20, Steps 6 and 7).

When the values of the states on every word of at most `N` letters lie on finitely many rays (finite type at the
boundary, `rays_finite_termOf`), one value is chosen on every ray, and the entries of the dictionary are their images
in the datum with the wire, with the zero map on every word. The value of the image of every node of size at most `N`
is then a scalar times an entry (`exists_coverDict`): its ray is the ray of an entry, and two maps over `L` on the same
complex ray differ by a scalar of `L`; a nonzero entry is twisted by the top label and right linear because the value
is, and the zero entry is.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.EntryForm

open Matrix
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- A twisted map has twisted multiples. -/
theorem twisted_smul {laws : R.Laws} {V Y : Type} [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V]
    {g : R.Perms} {X : Matrix (R.Reg × V) (R.Reg × Y) L.K} (hX : R.Twisted laws g X) (a : L.K) :
    R.Twisted laws g (a • X) := fun x => by
  rw [Matrix.smul_mul, hX x, Matrix.mul_smul]

/-- A right-linear map has right-linear multiples. -/
theorem rightLin_smul {Λ 𝕜 Y V : Type} [Fintype Λ] [DecidableEq Λ] [CommRing 𝕜] [Fintype Y] [DecidableEq Y]
    [Fintype V] [DecidableEq V] {A : RegAlgebra Λ 𝕜} {PY : RefPassage Λ Y 𝕜} {PV : RefPassage Λ V 𝕜}
    {X : Matrix (Λ × V) (Λ × Y) 𝕜} (hX : RightLin A PY PV X) (a : 𝕜) : RightLin A PY PV (a • X) := fun z => by
  rw [Matrix.smul_mul, hX z, Matrix.mul_smul]

/-- **Two maps over `L` on the same nonzero complex ray differ by a scalar of `L`.** -/
theorem exists_smul_of_ray {u v : List (Fin R.letters)} {f f' : R.OMap u v}
    (h : SymPlGH.projectiveRay ℂ (cplx f) = SymPlGH.projectiveRay ℂ (cplx f')) (hf' : f' ≠ 0) :
    ∃ c : L.K, f = c • f' := by
  obtain ⟨z, hz⟩ := (SymPlGH.projectiveRay_eq_iff ℂ _ _).1 h.symm
  obtain ⟨p₀, q₀, hp⟩ : ∃ p q, f' p q ≠ 0 := by
    by_contra hc
    exact hf' (Matrix.ext fun p q => by
      by_contra hpq
      exact hc ⟨p, q, hpq⟩)
  refine ⟨f p₀ q₀ / f' p₀ q₀, Matrix.ext fun p q => ?_⟩
  have e : ∀ p q, (z : ℂ) * L.complexEmbedding (f' p q) = L.complexEmbedding (f p q) := fun p q => by
    have := congrFun (congrFun hz p) q
    simpa [Units.smul_def] using this
  have hinj := L.complexEmbedding.injective
  have key : f p q * f' p₀ q₀ = f p₀ q₀ * f' p q := by
    apply hinj
    rw [map_mul, map_mul, ← e p q, ← e p₀ q₀]
    ring
  rw [Matrix.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hp]
  exact key

variable (laws : R.Laws) (W : R.WireLetters) (hW : W.Laws) (N : ℕ)

/-- The words of at most `N` letters. -/
abbrev BWord (R : RecordDatum L) (N : ℕ) := {w : List (Fin R.letters) // w.length ≤ N}

/-- The words of at most `N` letters are finitely many. -/
instance (N : ℕ) : Finite (BWord R N) := (List.finite_length_le (Fin R.letters) N).to_subtype

open Classical in
/-- **A dictionary covering the nodes of size at most `N`**, from finitely many rays of the values of the states on
every word of at most `N` letters: on every ray one chosen value, and the zero map, carried to the datum with the
wire. -/
theorem exists_coverDict
    (hray : ∀ w : List (Fin R.letters), w.length ≤ N →
      (SymPlGH.projectiveRay ℂ '' (cplx '' {f : R.OMap [] w |
        ∃ (e : Expr R.signature [] w) (ℓ : Expr.Labels R.Perms R.readerCount e),
          f = SymPlGH.Evaluation.Odd.Record.termOf R laws e ℓ})).Finite) :
    ∃ pd : PrintDict R W, pd.Covers laws hW N := by
  -- the values of the states on a word
  let Val : ∀ w : List (Fin R.letters), Set (R.OMap [] w) := fun w =>
    {f | ∃ (e : Expr R.signature [] w) (ℓ : Expr.Labels R.Perms R.readerCount e),
      f = SymPlGH.Evaluation.Odd.Record.termOf R laws e ℓ}
  -- a value on every ray
  let rep : ∀ w : List (Fin R.letters), Submodule ℂ (R.OMapC [] w) → R.OMap [] w := fun w r =>
    if h : ∃ f ∈ Val w, SymPlGH.projectiveRay ℂ (cplx f) = r then Classical.choose h else 0
  let Rays : BWord R N → Type := fun w =>
    ↥(hray w.1 w.2).toFinset
  have hfinR : ∀ w, Finite (Rays w) := fun w => inferInstance
  let Idx : Type := Σ w : BWord R N, Option (Rays w)
  have : Finite Idx := inferInstance
  let D : (R.adjoinWire W).NodeDict :=
    { idx := Idx
      word := fun j => j.1.1.map wemb
      mat := fun j => match j.2 with
        | none => 0
        | some r => stR W (atUnit (R.regAlgebra laws) (rep j.1.1 r.1)) }
  let eI := Finite.equivFin Idx
  have : Finite (R.adjoinWire W).Perms := inferInstance
  let eP := Finite.equivFin (R.adjoinWire W).Perms
  refine ⟨⟨D, Nat.card Idx, eI, eI.injective, Nat.card (R.adjoinWire W).Perms, eP, eP.injective,
    ⟨⟨[], Nat.zero_le _⟩, none⟩⟩, fun {w} e hw ℓ' => ?_⟩
  -- the value of the image of the node
  set ℓ := (wembLabels W e).symm ℓ' with hℓ
  have hℓ' : ℓ' = wembLabels W e ℓ := by rw [hℓ, Equiv.apply_symm_apply]
  have hX : (R.adjoinWire W).termX (adjoinWire_laws laws hW) (wembExpr W e) ℓ' =
      stR W (R.termX laws e ℓ) := by
    rw [hℓ']
    exact termX_wembExpr_stR W laws hW e ℓ
  have htw := (R.adjoinWire W).twisted_termX (adjoinWire_laws laws hW) (wembExpr W e) ℓ'
  have hrl := (R.adjoinWire W).term_rightLin (adjoinWire_laws laws hW) (wembExpr W e) ℓ'
  let f := SymPlGH.Evaluation.Odd.Record.termOf R laws e ℓ
  have hfV : f ∈ Val w := ⟨e, ℓ, rfl⟩
  by_cases hf0 : f = 0
  · -- the zero entry
    refine ⟨(⟨⟨w, hw⟩, none⟩, 0), rfl, ?_, ?_, ?_⟩
    · show _ = (0 : L.K) • (0 : Matrix _ _ L.K)
      rw [smul_zero, hX]
      show stR W (atUnit (R.regAlgebra laws) f) = 0
      rw [hf0]
      ext p q
      simp [atUnit]
    · intro x
      show (0 : Matrix _ _ L.K) * _ = _ * 0
      rw [Matrix.zero_mul, Matrix.mul_zero]
    · intro z
      show (0 : Matrix _ _ L.K) * _ = _ * 0
      rw [Matrix.zero_mul, Matrix.mul_zero]
  · -- the entry of the ray of the value
    have hmem : SymPlGH.projectiveRay ℂ (cplx f) ∈ (hray w hw).toFinset :=
      (Set.Finite.mem_toFinset _).2 ⟨cplx f, ⟨f, hfV, rfl⟩, rfl⟩
    let r : Rays ⟨w, hw⟩ := ⟨_, hmem⟩
    have hex : ∃ f' ∈ Val w, SymPlGH.projectiveRay ℂ (cplx f') = SymPlGH.projectiveRay ℂ (cplx f) := ⟨f, hfV, rfl⟩
    have hrep : rep w (SymPlGH.projectiveRay ℂ (cplx f)) = Classical.choose hex := by
      simp [rep, hex]
    obtain ⟨-, hray'⟩ := Classical.choose_spec hex
    generalize Classical.choose hex = f₀ at hrep hray'
    have hne : f₀ ≠ 0 := by
      intro h0
      rw [h0] at hray'
      have : cplx (0 : R.OMap [] w) = 0 := by ext; simp
      rw [this, SymPlGH.projectiveRay_zero] at hray'
      have h2 := (SymPlGH.projectiveRay_eq_bot_iff ℂ (cplx f)).1 hray'.symm
      apply hf0
      ext p q
      have := congrFun (congrFun h2 p) q
      simpa using this
    obtain ⟨c, hc⟩ := exists_smul_of_ray hray'.symm hne
    have hc0 : c ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at hc
      exact hf0 hc
    have hval : (R.adjoinWire W).termX (adjoinWire_laws laws hW) (wembExpr W e) ℓ' =
        c • stR W (atUnit (R.regAlgebra laws) f₀) := by
      rw [hX]
      show stR W (atUnit (R.regAlgebra laws) f) = _
      rw [hc, atUnit_smul]
      ext p q
      rfl
    have hentry : D.matAt (⟨⟨w, hw⟩, some r⟩ : Idx) rfl = stR W (atUnit (R.regAlgebra laws) f₀) := by
      show stR W (atUnit (R.regAlgebra laws) (rep w (SymPlGH.projectiveRay ℂ (cplx f)))) = _
      rw [hrep]
    have hinv : D.matAt (⟨⟨w, hw⟩, some r⟩ : Idx) rfl =
        c⁻¹ • (R.adjoinWire W).termX (adjoinWire_laws laws hW) (wembExpr W e) ℓ' := by
      rw [hval, smul_smul, inv_mul_cancel₀ hc0, one_smul, hentry]
    refine ⟨(⟨⟨w, hw⟩, some r⟩, c), rfl, ?_, ?_, ?_⟩
    · show _ = c • D.matAt (⟨⟨w, hw⟩, some r⟩ : Idx) rfl
      rw [hentry, hval]
    · show (R.adjoinWire W).Twisted _ _ (D.matAt (⟨⟨w, hw⟩, some r⟩ : Idx) rfl)
      rw [hinv]
      exact twisted_smul htw _
    · show RightLin _ _ _ (D.matAt (⟨⟨w, hw⟩, some r⟩ : Idx) rfl)
      rw [hinv]
      exact rightLin_smul hrl _

end SymPlGH.Paper.EntryForm
