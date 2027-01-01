module

public import SymPlGH.Paper.PumpNeutral

@[expose] public section

attribute [local simp] Function.swap

/-!
# The pump theorem with the positive semidefinite second form (Theorem 26.7)

Theorem 26.7 of the paper: if every one-terminal value of the twinned Hadamard matrix at a
neutral terminal is torsion and the matrix has infinite type, then it has a pump; and it has one
that is a nonzero multiple of `F Fᵀ` for a two-terminal value `F` which is a complex multiple of
a matrix with nonnegative entries, or a nonzero multiple of `F ∘ F̄` for a two-terminal value
`F` which is a complex multiple of a positive semidefinite matrix.

The second matrix of the alternative at a cap is `G_h ∘ Ḡ_h` for the Gram matrix `G_h` of the
cap, which is positive semidefinite (`readD_posSemidef`); the pump found by the proof records
it (`ActualReturnPSD`), along the same chain as the actual return of `SymPlGH.FiniteType`.

* `ActualReturnPSD`: an actual return whose second source `D` is positive semidefinite.
* `ordinary_actualReturnPSD`, `sorted_actualReturnPSD`: the return of a sheet, both modes.
* `PrintedPumpPSD`, `printedPumpPSD_of_actualReturnPSD`: the printed form of the pump.
* `EdgeProblem.pump_of_neutralUnaryTest_psd`: **Theorem 26.7**.
-/

noncomputable section

namespace SymPlGH.Paper.PumpPSD

open PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Assembly
open scoped BigOperators Matrix ComplexConjugate ComplexOrder

section Core

variable {C K : Type} [Fintype C] [DecidableEq C] [Field K] (ι : K →+* ℂ)
  (Ex : Set (Matrix C C K))

/-- A return `D ∘ D̄` for a positive semidefinite `D` realized by `Ex`. -/
def SchurReturnPSD (P : Matrix C C ℝ) : Prop :=
  ∃ D : Matrix C C ℂ, D.PosSemidef ∧ RealizedBy ι Ex D ∧
    P = Matrix.of fun x y => Complex.normSq (D x y)

/-- **An actual return with a positive semidefinite second source.** -/
def ActualReturnPSD : Prop :=
  ∃ P : Matrix C C ℝ, IsPump P ∧ RealizedBy ι Ex (P.map (↑)) ∧
    (GramReturn ι Ex P ∨ SchurReturnPSD ι Ex P)

omit [DecidableEq C] in
/-- The Gram matrix `G_h` of a cap is positive semidefinite. -/
theorem readD_posSemidef {m : ℕ} (X : Disk C (m + 1)) : (readD X).PosSemidef := by
  rw [readD_eq_gram]
  have e : gram (dvec X) =
      (Matrix.of fun x p => dvec X x p) * (Matrix.of fun x p => dvec X x p)ᴴ := by
    ext x y
    simp [gram, cdot, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [e]
  exact Matrix.posSemidef_self_mul_conjTranspose _

/-- A pump at a realized cap is an actual return with a positive semidefinite second source. -/
theorem actualReturnPSD_of_pumpAt (hG : GramClosed ι Ex) (hS : SchurClosed ι Ex) {m : ℕ}
    (X : Disk C (m + 1)) (hB : RealizedBy ι Ex (readB X)) (hD : RealizedBy ι Ex (readD X))
    (hp : PumpAt m X) : ActualReturnPSD ι Ex := by
  unfold PumpAt at hp
  have hBre : (readBre X).map (↑) = readB X := by
    ext x y; simp only [Matrix.map_apply, readB_eq_readBre]
  rcases hp with hp | hp
  · refine ⟨gramB X, by convert hp, ?_, Or.inl ⟨readBre X, readBre_nonneg X, by rw [hBre]; exact hB,
      rfl⟩⟩
    obtain ⟨t, ht, c, hc⟩ := hB
    have e : (gramB X).map (↑) = (c ^ 2) • Matrix.of fun x y => ι (∑ z, t x z * t y z) := by
      ext x y
      have hxy : ∀ u v, (readBre X u v : ℂ) = c * ι (t u v) := fun u v => by
        rw [← readB_eq_readBre, hc]; rfl
      simp only [gramB, Matrix.map_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Complex.ofReal_sum, Complex.ofReal_mul, hxy, Matrix.smul_apply, Matrix.of_apply,
        smul_eq_mul, map_sum, map_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      ring
    rw [e]
    exact realizedBy_smul (hG t ht) _
  · refine ⟨schurD X, by convert hp, ?_, Or.inr ⟨readD X, readD_posSemidef X, hD, rfl⟩⟩
    obtain ⟨t, ht, c, hc⟩ := hD
    have e : (schurD X).map (↑) = ((Complex.normSq c : ℝ) : ℂ) •
        Matrix.of fun x y => (Complex.normSq (ι (t x y)) : ℂ) := by
      ext x y
      simp only [schurD, Matrix.map_apply, Matrix.of_apply, hc, Matrix.smul_apply, smul_eq_mul,
        Complex.normSq_mul, Complex.ofReal_mul]
    rw [e]
    exact realizedBy_smul (hS t ht) _

/-- A return with a positive semidefinite second source from infinitely many rays of word
tensors. -/
theorem actualReturnPSD_of_infinite [NumberField K] (hU : RowColTest Ex) (hG : GramClosed ι Ex)
    (hS : SchurClosed ι Ex) {w : ℕ} (S : Set ((Fin w → C) → K))
    (readings : ∀ F ∈ S, ∀ G ∈ S,
      ReadingsIn (RealizedBy ι Ex) w (pairDisk (fun x => ι (F x)) (fun x => ι (G x))))
    (infinite : ¬ (projectiveRay K '' S).Finite) : ActualReturnPSD ι Ex := by
  let S' : Set ((Fin w → C) → ℂ) := (fun F x => ι (F x)) '' S
  have hR : ∀ F ∈ S', ∀ G ∈ S', ReadingsIn (RealizedBy ι Ex) w (pairDisk F G) := by
    rintro _ ⟨F, hF, rfl⟩ _ ⟨G, hG', rfl⟩
    exact readings F hF G hG'
  rcases finite_rays_or_pump ι Ex S' hR
      (fun F hF G hG' => atCaps_of_readings ι Ex hU w _ (hR F hF G hG')) with h | h
  · exact absurd ((finite_projectiveRay_map_iff ι _).mp h.1) infinite
  · obtain ⟨F, hF, G, hG', hs⟩ := h
    obtain ⟨m, X, -, hB, hD, hp⟩ := someCap_extract w _ (hR F hF G hG') hs
    exact actualReturnPSD_of_pumpAt ι Ex hG hS X hB hD hp

/-- A return with a positive semidefinite second source from infinitely many rays at an encoded
boundary. -/
theorem actualReturnPSD_of_encoding [NumberField K] (hU : RowColTest Ex) (hG : GramClosed ι Ex)
    (hS : SchurClosed ι Ex) {Y : Type} [AddCommGroup Y] [Module K Y] (T : Set Y)
    (S : (w : ℕ) → Set ((Fin w → C) → K)) (k : ℕ) (len : Fin k → ℕ)
    (Λ : (i : Fin k) → ((Fin (len i) → C) → K) →ₗ[K] Y)
    (encode : ∀ f ∈ T, ∃ i, ∃ s ∈ S (len i), f = Λ i s)
    (readings : ∀ w, ∀ F ∈ S w, ∀ G ∈ S w,
      ReadingsIn (RealizedBy ι Ex) w (pairDisk (fun x => ι (F x)) (fun x => ι (G x))))
    (infinite : ¬ (projectiveRay K '' T).Finite) : ActualReturnPSD ι Ex := by
  by_contra hno
  apply infinite
  refine finite_of_encoding T S k len Λ encode fun i => ?_
  by_contra hi
  exact hno (actualReturnPSD_of_infinite ι Ex hU hG hS (S (len i)) (readings _) hi)

end Core

section Ordinary

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y))

/-- **The return of an ordinary sheet, with a positive semidefinite second source.** -/
theorem ordinary_actualReturnPSD [NumberField K]
    (unary : ∀ f ∈ ordinaryMarkedTensors M 1, HasTorsionRatios f) (notFRT : ¬ OrdinaryFRT M) :
    ActualReturnPSD ι (ordinaryExactTables M L.period) := by
  rw [ordinaryFRT_iff_distinct] at notFRT
  push Not at notFRT
  obtain ⟨m, hm⟩ := notFRT
  obtain ⟨k, len, Λ, -, -, henc⟩ := ordinaryEncoding_of_lift L m
  exact actualReturnPSD_of_encoding ι _ (ordinary_rowColTest L unary) (ordinary_gramClosed L)
    (ordinary_schurClosed L) _ (ordinaryDegreeOneTensors M) k len Λ henc
    (ordinaryReadings_of_lift L) hm

end Ordinary

section Sorted

variable {l r : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {B : Fin l → Fin r → K}
  (P : PeriodicLift fun x y => ι (B x y))

/-- **The return of a sorted sheet, with a positive semidefinite second source.** -/
theorem sorted_actualReturnPSD [NumberField K]
    (unary : ∀ f ∈ sortedMarkedTensors (Matrix.of B) (fun _ : Fin 1 => (0 : Fin 2)),
      HasTorsionRatios f)
    (notFRT : ¬ SortedFRT (Matrix.of B)) :
    ActualReturnPSD ι (sortedExactTables (Matrix.of B) P.period) := by
  rw [sortedFRT_iff_distinct] at notFRT
  push Not at notFRT
  obtain ⟨m, word, hm⟩ := notFRT
  obtain ⟨k, len, Λ, -, -, henc⟩ := sortedEncoding_of_lift P m word
  exact actualReturnPSD_of_encoding ι _ (sorted_rowColTest P unary) (sorted_gramClosed P)
    (sorted_schurClosed P) _ (sortedDegreeOneTensors (Matrix.of B)) k len Λ henc
    (sortedReadings_of_lift P) hm

end Sorted

/-- An actual neutral return of a sheet with a positive semidefinite second source. -/
def _root_.SymPlGH.Assembly.EdgeProblem.NeutralReturnPSD :
    (S : EdgeProblem) → S.IsSheet → Prop
  | .ordinary P, h => ActualReturnPSD P.field.complexEmbedding
      (ordinaryExactTables (Matrix.of P.interaction.table) ((EdgeProblem.ordinary P).sheetPeriod h))
  | .sorted F B, h => ActualReturnPSD F.complexEmbedding
      (sortedExactTables (Matrix.of B) ((EdgeProblem.sorted F B).sheetPeriod h))

/-- The unary test and infinite type give an actual neutral return with a positive
semidefinite second source. -/
theorem _root_.SymPlGH.Assembly.EdgeProblem.neutralReturnPSD_of_unaryTest (S : EdgeProblem)
    (h : S.IsSheet) (unary : S.UnaryTest) (notFRT : ¬ S.FRT) : S.NeutralReturnPSD h := by
  cases S with
  | ordinary P =>
    have := SymPlGH.FiniteType.ExactFieldPresentation.numberField P.field
    exact ordinary_actualReturnPSD (Classical.choice h) unary notFRT
  | sorted F B =>
    have := SymPlGH.FiniteType.ExactFieldPresentation.numberField F
    exact sorted_actualReturnPSD (Classical.choice h) unary notFRT

section Form

variable {C K : Type} [Fintype C] [DecidableEq C] [Field K]

/-- **A pump in the printed form of Theorem 26.7** among the tables `Ex`: a pump `P` that is a
nonzero complex multiple of a table of `Ex`, and which is a nonzero multiple of `F Fᵀ` for a
table `F` of `Ex` that is a complex multiple of a matrix with nonnegative entries, or a nonzero
multiple of `F ∘ F̄` for a table `F` of `Ex` that is a complex multiple of a positive
semidefinite matrix. -/
def PrintedPumpPSD (ι : K →+* ℂ) (Ex : Set (Matrix C C K)) : Prop :=
  ∃ P : Matrix C C ℝ, IsPump P ∧
    (∃ t ∈ Ex, ∃ c : ℂ, c ≠ 0 ∧ P.map Complex.ofReal = c • t.map ι) ∧
    ((∃ t ∈ Ex, (∃ (c : ℂ) (N : Matrix C C ℝ), (∀ x y, 0 ≤ N x y) ∧
        t.map ι = c • N.map Complex.ofReal) ∧
      ∃ k : ℂ, k ≠ 0 ∧ P.map Complex.ofReal = k • (t.map ι * (t.map ι)ᵀ)) ∨
    (∃ t ∈ Ex, (∃ (c : ℂ) (N : Matrix C C ℂ), N.PosSemidef ∧ t.map ι = c • N) ∧
      ∃ k : ℂ, k ≠ 0 ∧
      P.map Complex.ofReal = k • Matrix.of fun x y => ι (t x y) * conj (ι (t x y))))

/-- An actual return with a positive semidefinite second source is a pump in the printed
form. -/
theorem printedPumpPSD_of_actualReturnPSD {ι : K →+* ℂ} {Ex : Set (Matrix C C K)}
    (hR : ActualReturnPSD ι Ex) : PrintedPumpPSD ι Ex := by
  obtain ⟨P, hP, ⟨t, ht, c, hc⟩, source⟩ := hR
  have live : ∀ {Q : Matrix C C ℂ} {c : ℂ} {u : Matrix C C K}, Q = c • u.map ι →
      Q ≠ 0 → c ≠ 0 := by
    rintro Q c u rfl hQ rfl
    exact hQ (by simp)
  have hP0 : P.map Complex.ofReal ≠ (0 : Matrix C C ℂ) := by
    intro zero
    apply SymPlGH.Paper.PumpNeutral.isPump_ne_zero hP
    ext x y
    have := congrFun (congrFun zero x) y
    simpa using this
  refine ⟨P, hP, ⟨t, ht, c, live hc hP0, hc⟩, ?_⟩
  rcases source with ⟨R, hR0, ⟨u, hu, c', hc'⟩, hPR⟩ | ⟨D, hDpsd, ⟨u, hu, c', hc'⟩, hPD⟩
  · have hR : R.map Complex.ofReal ≠ (0 : Matrix C C ℂ) := by
      intro zero
      apply hP0
      have : R = 0 := by
        ext x y
        have := congrFun (congrFun zero x) y
        simpa using this
      rw [hPR, this]
      simp
    have c0 := live hc' hR
    refine Or.inl ⟨u, hu, ⟨c'⁻¹, R, hR0, ?_⟩, c' ^ 2, pow_ne_zero 2 c0, ?_⟩
    · rw [hc', smul_smul, inv_mul_cancel₀ c0, one_smul]
    · have e : P.map Complex.ofReal = R.map Complex.ofReal * (R.map Complex.ofReal)ᵀ := by
        rw [hPR]
        ext x y
        simp [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]
      rw [e, hc', Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq]
  · have hD : D ≠ 0 := by
      rintro rfl
      apply hP0
      rw [hPD]
      ext x y
      simp
    have c0 := live hc' hD
    refine Or.inr ⟨u, hu, ⟨c'⁻¹, D, hDpsd, ?_⟩, (Complex.normSq c' : ℂ),
      Complex.ofReal_ne_zero.mpr (Complex.normSq_pos.mpr c0).ne', ?_⟩
    · rw [hc', smul_smul, inv_mul_cancel₀ c0, one_smul]
    · rw [hPD, hc']
      ext x y
      simp only [Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
        Complex.normSq_mul, Complex.ofReal_mul, ← Complex.mul_conj]

end Form

/-- A pump in the printed form of Theorem 26.7 for a sheet, among the connected two-terminal
values at two distinct terminals of the chosen shore, both of degree exactly the full period. -/
def _root_.SymPlGH.Assembly.EdgeProblem.PrintedNeutralPumpPSD :
    (S : EdgeProblem) → S.IsSheet → Prop
  | .ordinary P, h => PrintedPumpPSD P.field.complexEmbedding
      (ordinaryExactTables (Matrix.of P.interaction.table) ((EdgeProblem.ordinary P).sheetPeriod h))
  | .sorted F B, h => PrintedPumpPSD F.complexEmbedding
      (sortedExactTables (Matrix.of B) ((EdgeProblem.sorted F B).sheetPeriod h))

/-- **Theorem 26.7 (the pump theorem).** If every one-terminal value of a sheet at a neutral
terminal is torsion and the sheet has infinite type, then it has a pump; and it has one that is
a nonzero multiple of `F Fᵀ` for a two-terminal value `F` which is a complex multiple of a matrix
with nonnegative entries, or a nonzero multiple of `F ∘ F̄` for a two-terminal value `F` which is
a complex multiple of a positive semidefinite matrix. -/
theorem _root_.SymPlGH.Assembly.EdgeProblem.pump_of_neutralUnaryTest_psd (S : EdgeProblem)
    (h : S.IsSheet) (neutral : S.NeutralUnaryTest h) (infinite : ¬ S.FRT) :
    S.NeutralReturnPSD h ∧ S.PrintedNeutralPumpPSD h := by
  have ret := S.neutralReturnPSD_of_unaryTest h (S.unaryTest_of_neutralUnaryTest h neutral) infinite
  refine ⟨ret, ?_⟩
  cases S with
  | ordinary P => exact printedPumpPSD_of_actualReturnPSD ret
  | sorted F B => exact printedPumpPSD_of_actualReturnPSD ret

end SymPlGH.Paper.PumpPSD
