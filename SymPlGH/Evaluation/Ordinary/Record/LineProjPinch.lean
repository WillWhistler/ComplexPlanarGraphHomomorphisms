module

public import SymPlGH.Evaluation.Ordinary.ProbeLineProj
public import SymPlGH.Evaluation.Ordinary.Palette.LineDual
public import SymPlGH.Evaluation.Ordinary.Record.LineProbeCharge
public import SymPlGH.Evaluation.Ordinary.ProbePinchNatural

@[expose] public section

attribute [local simp] Function.swap

/-!
# The projection onto the state of a line letter is passed by the aggregate probe

See Lemmas 17.8 and 17.9. The state
of a line letter and the state of its dual line letter (the conjugate state on the reversed word,
`Palette.dualLine`) move the aggregate probe by their transports, and the class cup of the word (the
unit cup, the class diagonal, the nested cup) pairs them to one, while its cap turns the dual state into
the conjugate state. So the projection onto the state is passed by the probe
(`lineProj_pinchPasses`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Ordinary PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Assembly
open SymPlGH.Evaluation.Ordinary.Palette (dualLine live_neg_iff even_neg_iff liftMoment_neg
  liftMoment_dualRep_neg lineT_congr evenLineT_conj)
open OrderedCoordinateMatrix Matrix
open scoped BigOperators Matrix Kronecker

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (Lf : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)) (hdiag : ∀ a, Lf.core a a = 1)
  (scale : Lf.scale = 1) (frt : SymPlGH.FiniteType.OrdinaryFRT M) {r₀ : ℕ} (hr₀ : Odd r₀)
  (hrh₀ : r₀ < Lf.period) (hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0)

local notation "D₀" => triangleDataOfLift Lf hdiag
local notation "C₀" => liftAtoms Lf frt

/-- Summing a function restricted to the diagonal. -/
theorem diag_bend {α : Type} [Fintype α] [DecidableEq α] (f : α → ℂ) (y : α) :
    ∑ x, (if x = y then f x else 0) = f y := by simp

/-- Bending a state by the dual cap gives the conjugate swapped state. -/
theorem capDual_bend {n : ℕ} (t t' : Fin n × Fin n → ℂ) (hc : ∀ p, t' p = star (t (p.2, p.1)))
    (y : Fin n × Fin n) : ∑ y', capDualTilde (n := n) () (y', y) * t' y' = star (t y) := by
  rw [Finset.sum_eq_single (y.2, y.1)]
  · simp [capDualTilde, hc]
  · intro b _ hb
    simp only [capDualTilde]
    split_ifs with h
    · exact absurd (Prod.ext h.2 h.1) hb
    · simp
  · simp

/-- Bending a state by the dual cap, with the conjugation on the other side. -/
theorem capDual_bend' {n : ℕ} (t t' : Fin n × Fin n → ℂ) (hc : ∀ p, t p = star (t' (p.2, p.1)))
    (y : Fin n × Fin n) : ∑ y', capDualTilde (n := n) () (y', y) * t' y' = star (t y) :=
  capDual_bend t t' (fun p => by rw [hc, star_star]) y

/-- The pairing of the state of a line letter with the state of its dual line letter. -/
theorem lineDual_pairing (ℓ : LineLetter Lf.period) (lp₁ lp₂ : LetterPass Lf hdiag frt)
    (h₁ : lp₁ = lineLetterPass Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ)
    (h₂ : lp₂ = lineLetterPass Lf hdiag scale frt hr₀ hrh₀ hW₀ (dualLine ℓ))
    (hn₁ : ∑ x, star (lp₁.state x) * lp₁.state x = 1) (hn₂ : ∑ x, star (lp₂.state x) * lp₂.state x = 1) :
    (∃ Ω : Matrix (cI D₀ (codePK C₀) (.tensor lp₁.word lp₂.word)) (cI D₀ (codePK C₀) .empty) ℂ,
      Ω ∈ (codeAlphabet D₀ (codePK C₀)).homSpan .empty (.tensor lp₁.word lp₂.word) ∧
      ∑ p : cI D₀ (codePK C₀) lp₁.word × cI D₀ (codePK C₀) lp₂.word,
        star (Ω p ()) * (lp₁.state p.1 * lp₂.state p.2) = 1) ∧
    (∃ cap : Matrix (cI D₀ (codePK C₀) .empty) (cI D₀ (codePK C₀) (.tensor lp₂.word lp₁.word)) ℂ,
      cap ∈ (codeAlphabet D₀ (codePK C₀)).homSpan (.tensor lp₂.word lp₁.word) .empty ∧
      ∀ y, ∑ y', cap () (y', y) * lp₂.state y' = star (lp₁.state y)) := by
  obtain ⟨r, d⟩ := ℓ
  by_cases hW : ∃ a, liftMoment Lf a ((r : ℕ) + Lf.period) ≠ 0
  · have hW' := (live_neg_iff Lf r).mpr hW
    by_cases hd : Even ((r : ℕ) + Lf.period)
    · have hd' := (even_neg_iff Lf r).mpr hd
      obtain ⟨ch, ps, e⟩ := lineLetterPass_eq_even Lf hdiag scale frt hr₀ hrh₀ hW₀ (r, d) hW hd
      obtain ⟨ch', ps', e'⟩ := lineLetterPass_eq_even Lf hdiag scale frt hr₀ hrh₀ hW₀ (dualLine (r, d)) hW' hd'
      rw [e] at h₁
      rw [e'] at h₂
      subst h₁ h₂
      have hc : evenLineT Lf (((-r : Fin Lf.period) : ℕ) + Lf.period) =
          fun C => star (evenLineT Lf ((r : ℕ) + Lf.period) C) := evenLineT_conj Lf (liftMoment_neg Lf r)
      refine ⟨⟨classDiag (n := Lf.order), structural_mem _ _ (classDiag_mem _), ?_⟩,
        ⟨(classDiag (n := Lf.order))ᴴ, (codeAlphabet _ _).adjoint_mem (structural_mem _ _ (classDiag_mem _)), ?_⟩⟩
      · change ∑ p : Fin Lf.order × Fin Lf.order, star (classDiag (n := Lf.order) p ()) *
          (evenLineT Lf ((r : ℕ) + Lf.period) p.1 * evenLineT Lf (((-r : Fin Lf.period) : ℕ) + Lf.period) p.2) = 1
        rw [hc, Fintype.sum_prod_type]
        simp only [classDiag, apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        rw [← hn₁]
        exact Finset.sum_congr rfl fun a _ => mul_comm _ _
      · intro y
        change ∑ y' : Fin Lf.order, (classDiag (n := Lf.order))ᴴ () (y', y) *
          evenLineT Lf (((-r : Fin Lf.period) : ℕ) + Lf.period) y' = star (evenLineT Lf ((r : ℕ) + Lf.period) y)
        rw [hc]
        simp only [classDiag, Matrix.conjTranspose_apply, apply_ite star, star_one, star_zero, one_mul, zero_mul, ite_mul]
        exact diag_bend _ y
    · have hd' : ¬ Even (((-r : Fin Lf.period) : ℕ) + Lf.period) := fun h => hd ((even_neg_iff Lf r).mp h)
      cases d
      · obtain ⟨ch, ps, e⟩ := lineLetterPass_eq_odd Lf hdiag scale frt hr₀ hrh₀ hW₀ (r, false) hW hd rfl
        obtain ⟨ch', ps', e'⟩ := lineLetterPass_eq_dual Lf hdiag scale frt hr₀ hrh₀ hW₀
          (dualLine (r, false)) hW' hd' rfl
        rw [e] at h₁
        rw [e'] at h₂
        subst h₁ h₂
        have hc : ∀ p : Fin Lf.order × Fin Lf.order,
            dualLineT Lf r₀ (dualRep Lf (((-r : Fin Lf.period) : ℕ) + Lf.period)) p =
              star (lineT Lf r₀ ((r : ℕ) + Lf.period) (p.2, p.1)) := fun p => by
          unfold dualLineT
          rw [lineT_congr Lf (liftMoment_dualRep_neg Lf r)]
        refine ⟨⟨nestedCupDual (n := Lf.order), structural_mem _ _ (nestedCupDual_mem _), ?_⟩,
          ⟨capDualTilde (n := Lf.order), structural_mem _ _ (capDualTilde_mem _), ?_⟩⟩
        · change ∑ p : (Fin Lf.order × Fin Lf.order) × (Fin Lf.order × Fin Lf.order),
            star (nestedCupDual (n := Lf.order) p ()) * (lineT Lf r₀ ((r : ℕ) + Lf.period) p.1 *
              dualLineT Lf r₀ (dualRep Lf (((-r : Fin Lf.period) : ℕ) + Lf.period)) p.2) = 1
          rw [Fintype.sum_prod_type, ← hn₁]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_eq_single (a.2, a.1)]
          · simp [nestedCupDual, hc, mul_comm]
          · intro b _ hb
            simp only [nestedCupDual]
            split_ifs with h
            · exact absurd (Prod.ext h.1.symm h.2.symm) hb
            · simp
          · simp
        · intro y
          change ∑ y' : Fin Lf.order × Fin Lf.order, capDualTilde (n := Lf.order) () (y', y) *
            dualLineT Lf r₀ (dualRep Lf (((-r : Fin Lf.period) : ℕ) + Lf.period)) y' =
              star (lineT Lf r₀ ((r : ℕ) + Lf.period) y)
          exact capDual_bend _ _ hc y
      · obtain ⟨ch, ps, e⟩ := lineLetterPass_eq_dual Lf hdiag scale frt hr₀ hrh₀ hW₀ (r, true) hW hd rfl
        obtain ⟨ch', ps', e'⟩ := lineLetterPass_eq_odd Lf hdiag scale frt hr₀ hrh₀ hW₀
          (dualLine (r, true)) hW' hd' rfl
        rw [e] at h₁
        rw [e'] at h₂
        subst h₁ h₂
        have hm : ∀ a, liftMoment Lf a (dualRep Lf ((r : ℕ) + Lf.period)) =
            liftMoment Lf a (((-r : Fin Lf.period) : ℕ) + Lf.period) := fun a => by
          rw [liftMoment_dualRep, liftMoment_neg]
        have hc : ∀ p : Fin Lf.order × Fin Lf.order,
            dualLineT Lf r₀ (dualRep Lf ((r : ℕ) + Lf.period)) p =
              star (lineT Lf r₀ (((-r : Fin Lf.period) : ℕ) + Lf.period) (p.2, p.1)) := fun p => by
          unfold dualLineT
          rw [lineT_congr Lf hm]
        refine ⟨⟨nestedCupDual (n := Lf.order), structural_mem _ _ (nestedCupDual_mem _), ?_⟩,
          ⟨capDualTilde (n := Lf.order), structural_mem _ _ (capDualTilde_mem _), ?_⟩⟩
        · change ∑ p : (Fin Lf.order × Fin Lf.order) × (Fin Lf.order × Fin Lf.order),
            star (nestedCupDual (n := Lf.order) p ()) * (dualLineT Lf r₀ (dualRep Lf ((r : ℕ) + Lf.period)) p.1 *
              lineT Lf r₀ (((-r : Fin Lf.period) : ℕ) + Lf.period) p.2) = 1
          rw [Fintype.sum_prod_type, ← hn₁]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_eq_single (a.2, a.1)]
          · simp [nestedCupDual, hc, mul_comm]
          · intro b _ hb
            simp only [nestedCupDual]
            split_ifs with h
            · exact absurd (Prod.ext h.1.symm h.2.symm) hb
            · simp
          · simp
        · intro y
          change ∑ y' : Fin Lf.order × Fin Lf.order, capDualTilde (n := Lf.order) () (y', y) *
            lineT Lf r₀ (((-r : Fin Lf.period) : ℕ) + Lf.period) y' =
              star (dualLineT Lf r₀ (dualRep Lf ((r : ℕ) + Lf.period)) y)
          exact capDual_bend' _ _ hc y
  · have hW' : ¬ ∃ a, liftMoment Lf a (((-r : Fin Lf.period) : ℕ) + Lf.period) ≠ 0 :=
      fun h => hW ((live_neg_iff Lf r).mp h)
    obtain ⟨ch, ps, e⟩ := lineLetterPass_eq_vanish Lf hdiag scale frt hr₀ hrh₀ hW₀ (r, d) hW
    obtain ⟨ch', ps', e'⟩ := lineLetterPass_eq_vanish Lf hdiag scale frt hr₀ hrh₀ hW₀ (dualLine (r, d)) hW'
    rw [e] at h₁
    rw [e'] at h₂
    subst h₁ h₂
    refine ⟨⟨(ofEquiv (Equiv.prodUnique Unit Unit))ᴴ,
      (codeAlphabet _ _).adjoint_mem ((codeAlphabet _ _).read_mem (.unitR .empty)), ?_⟩,
      ⟨ofEquiv (Equiv.prodUnique Unit Unit), (codeAlphabet _ _).read_mem (.unitR .empty), ?_⟩⟩
    · simp [ofEquiv_adj]
    · intro y
      simp

/-- A line letter moves the aggregate probe by the transport of its state. -/
theorem lineLetter_probeMoves (ℓ : LineLetter Lf.period) :
    ProbeMoves (D := D₀) (PK := codePK C₀) C₀ (lineLetterPass Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ).word
      (lineLetterPass Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ).state
      ⇑(lineTransport Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ) := by
  have h := probeMoves_of_laws (D := D₀) (PK := codePK C₀) (C := C₀) (liftAtoms_transpose Lf frt)
    (lineLetterPass Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ).word
    (σ := (lineLetterPass Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ).state)
    (lineLetter_laws Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ).2 (lineLetter_laws Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ).1
  exact h

/-- **The projection onto the state of a line letter is passed by the aggregate probe** (Lemma 17.8). -/
theorem lineProj_pinchPasses (ℓ : LineLetter Lf.period) :
    ProjPasses D₀ (codePK C₀) (pinchChannel C₀)
      (X := (lineLetterPass Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ).word)
      (Y := (lineLetterPass Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ).word)
      (Matrix.of fun y x => (lineLetterPass Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ).state y *
        star ((lineLetterPass Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ).state x)) := by
  obtain ⟨⟨Ω, hΩ, hpair⟩, ⟨cap, hcap, hbend⟩⟩ := lineDual_pairing Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ _ _ rfl rfl
    (lineLetter_laws Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ).2
    (lineLetter_laws Lf hdiag scale frt hr₀ hrh₀ hW₀ (dualLine ℓ)).2
  exact projPasses_ketBra_of_pair (fun hg => pinch_hgen Lf hdiag scale frt hg) (pinch_idem Lf frt)
    (pinch_natE Lf hdiag scale frt) (T := lineTransport Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ)
    (T' := lineTransport Lf hdiag scale frt hr₀ hrh₀ hW₀ (dualLine ℓ))
    (lineLetter_probeMoves Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ)
    (fun X hX => probeTransport_mem (lineLetter_laws Lf hdiag scale frt hr₀ hrh₀ hW₀ ℓ).1
      (liftAtoms_transpose Lf frt) hX)
    (lineLetter_probeMoves Lf hdiag scale frt hr₀ hrh₀ hW₀ (dualLine ℓ)) hΩ hpair hcap hbend

end SymPlGH.Evaluation.Ordinary.TypedRecord
