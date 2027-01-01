module

public import SymPlGH.Paper.Section17AnyPeriod
public import SymPlGH.Evaluation.Ordinary.Record.LineOddClosed

/-!
# Section 17 at any period: the lines and their translations (Lemma 17.8)

At a period `ℓ` of the choice the line letters are the residues modulo `ℓ` with a direction
(`LineLetter ℓ`); a letter `(d, b)` carries the line of the degree `d + ℓ`. The states of the lines
are read from the moments only: the even line `W(r)/‖W(r)‖`, the odd line built from `W(r)` and the
reference vector `W(r₀)`, and the dual odd line at the conjugate moments. The reference residue
`r₀ < ℓ` enters through its moments, which are those of `r₀ mod gcd(ℓ, h)`
(`lineT_mod_reference`, `dualLineT_mod_reference`).

* `lineTransport_comm_at`: the transports of any two line letters at the period `ℓ` commute on the
  aggregate probe (Lemma 17.8, the commutation of the translations);
* `lineProbeGroup_finite_at`: the group they generate is finite;
* `lineTransport_congr`: the transport of a letter depends only on the moments at its degree, on the
  parity of the degree and on its direction, so that a letter at the period `ℓ` and the letter of the
  reduced residue at the full period have the same transport (`lineTransport_reduce`).
-/

@[expose] public section


noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section17AnyPeriod

open SymPlGH.Assembly SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Parity
open SymPlGH.Evaluation.Ordinary.TypedRecord
open scoped BigOperators

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}

section States

variable (L : OrdinaryLift fun x y => ι (M x y))

theorem evenLineT_congr {r r' : ℕ} (h : ∀ a, liftMoment L a r = liftMoment L a r') :
    evenLineT L r = evenLineT L r' := by
  funext C
  simp only [evenLineT, evenLineNorm, h]

theorem lineT_congr {r₀ r₀' r r' : ℕ} (h₀ : ∀ a, liftMoment L a r₀ = liftMoment L a r₀')
    (h : ∀ a, liftMoment L a r = liftMoment L a r') : lineT L r₀ r = lineT L r₀' r' := by
  funext p
  simp only [lineT, lineNorm, lineG, fieldV, h₀, h]

theorem dualLineT_congr {r₀ r₀' r r' : ℕ} (h₀ : ∀ a, liftMoment L a r₀ = liftMoment L a r₀')
    (h : ∀ a, liftMoment L a r = liftMoment L a r') : dualLineT L r₀ r = dualLineT L r₀' r' := by
  funext p
  simp only [dualLineT, lineT_congr L h₀ h]

variable {L}

/-- The odd line at the reduced reference is the odd line at the reference `r₀`. -/
theorem lineT_mod_reference {ℓ : ℕ} (hℓ : L.toPeriodicLift.IsPeriod ℓ) (r₀ r : ℕ) :
    lineT L (r₀ % gcdPeriod L ℓ) r = lineT L r₀ r :=
  lineT_congr L (liftMoment_mod_gcdPeriod hℓ · r₀) fun _ => rfl

/-- The dual odd line at the reduced reference is the dual odd line at the reference `r₀`. -/
theorem dualLineT_mod_reference {ℓ : ℕ} (hℓ : L.toPeriodicLift.IsPeriod ℓ) (r₀ r : ℕ) :
    dualLineT L (r₀ % gcdPeriod L ℓ) r = dualLineT L r₀ r :=
  dualLineT_congr L (liftMoment_mod_gcdPeriod hℓ · r₀) fun _ => rfl

end States

section Transports

variable (Lf : OrdinaryLift fun x y => ι (M x y)) (hdiag : ∀ a, Lf.core a a = 1)
  (scale : Lf.scale = 1) (frt : SymPlGH.FiniteType.OrdinaryFRT M) {r₀ : ℕ} (hr₀ : Odd r₀)
  (hrh₀ : r₀ < Lf.period) (hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0)

/-- **The transport of a line letter is read from the moments at its degree**, the parity of the
degree and its direction: two letters, at any two periods, with the same data have the same
transport. -/
theorem lineTransport_congr {N₁ N₂ : ℕ} (x : LineLetter N₁) (y : LineLetter N₂)
    (hm : ∀ a, liftMoment Lf a ((x.1 : ℕ) + N₁) = liftMoment Lf a ((y.1 : ℕ) + N₂))
    (hpar : Even ((x.1 : ℕ) + N₁) ↔ Even ((y.1 : ℕ) + N₂)) (hb : x.2 = y.2) :
    lineTransport Lf hdiag scale frt hr₀ hrh₀ hW₀ x = lineTransport Lf hdiag scale frt hr₀ hrh₀ hW₀ y := by
  have hWiff : (∃ a, liftMoment Lf a ((x.1 : ℕ) + N₁) ≠ 0) ↔
      (∃ a, liftMoment Lf a ((y.1 : ℕ) + N₂) ≠ 0) := by simp only [hm]
  by_cases hW : ∃ a, liftMoment Lf a ((x.1 : ℕ) + N₁) ≠ 0
  · have hW' := hWiff.mp hW
    by_cases hd : Even ((x.1 : ℕ) + N₁)
    · obtain ⟨ch, ps, e⟩ := lineLetterPass_eq_even Lf hdiag scale frt hr₀ hrh₀ hW₀ x hW hd
      obtain ⟨ch', ps', e'⟩ := lineLetterPass_eq_even Lf hdiag scale frt hr₀ hrh₀ hW₀ y hW' (hpar.mp hd)
      rw [lineTransport, lineTransport, e, e']
      exact congrArg (probeTransportₗ _) (evenLineT_congr Lf hm)
    · have hd' : ¬ Even ((y.1 : ℕ) + N₂) := fun h => hd (hpar.mpr h)
      have hdm : ∀ a, liftMoment Lf a (dualRep Lf ((x.1 : ℕ) + N₁)) =
          liftMoment Lf a (dualRep Lf ((y.1 : ℕ) + N₂)) := fun a => by
        rw [liftMoment_dualRep, liftMoment_dualRep, hm]
      cases hx : x.2 with
      | true =>
        have hy : y.2 = true := hb ▸ hx
        obtain ⟨ch, ps, e⟩ := lineLetterPass_eq_dual Lf hdiag scale frt hr₀ hrh₀ hW₀ x hW hd hx
        obtain ⟨ch', ps', e'⟩ := lineLetterPass_eq_dual Lf hdiag scale frt hr₀ hrh₀ hW₀ y hW' hd' hy
        rw [lineTransport, lineTransport, e, e']
        exact congrArg (probeTransportₗ _) (dualLineT_congr Lf (fun _ => rfl) hdm)
      | false =>
        have hy : y.2 = false := hb ▸ hx
        obtain ⟨ch, ps, e⟩ := lineLetterPass_eq_odd Lf hdiag scale frt hr₀ hrh₀ hW₀ x hW hd hx
        obtain ⟨ch', ps', e'⟩ := lineLetterPass_eq_odd Lf hdiag scale frt hr₀ hrh₀ hW₀ y hW' hd' hy
        rw [lineTransport, lineTransport, e, e']
        exact congrArg (probeTransportₗ _) (lineT_congr Lf (fun _ => rfl) hm)
  · have hW' : ¬ ∃ a, liftMoment Lf a ((y.1 : ℕ) + N₂) ≠ 0 := fun h => hW (hWiff.mpr h)
    obtain ⟨ch, ps, e⟩ := lineLetterPass_eq_vanish Lf hdiag scale frt hr₀ hrh₀ hW₀ x hW
    obtain ⟨ch', ps', e'⟩ := lineLetterPass_eq_vanish Lf hdiag scale frt hr₀ hrh₀ hW₀ y hW'
    rw [lineTransport, lineTransport, e, e']

variable {Lf}

/-- A line letter at the period `ℓ` read at the full period: its residue reduced modulo the common
period, with the same direction. -/
def reduceLetter {ℓ : ℕ} (hℓ : Lf.toPeriodicLift.IsPeriod ℓ) (x : LineLetter ℓ) :
    LineLetter Lf.period :=
  (⟨(x.1 : ℕ) % gcdPeriod Lf ℓ, mod_gcdPeriod_lt hℓ _⟩, x.2)

theorem reduceLetter_degree_mod {ℓ : ℕ} (hℓ : Lf.toPeriodicLift.IsPeriod ℓ) (x : LineLetter ℓ) :
    (((reduceLetter hℓ x).1 : ℕ) + Lf.period) % gcdPeriod Lf ℓ =
      ((x.1 : ℕ) + ℓ) % gcdPeriod Lf ℓ := by
  have hN : Lf.period % gcdPeriod Lf ℓ = 0 := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right _ _)
  have hl : ℓ % gcdPeriod Lf ℓ = 0 := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left _ _)
  simp only [reduceLetter]
  rw [Nat.add_mod, hN, Nat.mod_mod, Nat.add_mod ((x.1 : ℕ)), hl]

theorem reduceLetter_even_iff {ℓ : ℕ} (hℓ : Lf.toPeriodicLift.IsPeriod ℓ) (x : LineLetter ℓ) :
    Even (((reduceLetter hℓ x).1 : ℕ) + Lf.period) ↔ Even ((x.1 : ℕ) + ℓ) := by
  have h2 : 2 ∣ gcdPeriod Lf ℓ := even_iff_two_dvd.mp (isPeriod_gcdPeriod hℓ).even
  obtain ⟨a, ha⟩ := Lf.toPeriodicLift.isPeriod_period.even
  obtain ⟨b, hb⟩ := hℓ.even
  have hm : (x.1 : ℕ) % gcdPeriod Lf ℓ % 2 = (x.1 : ℕ) % 2 := Nat.mod_mod_of_dvd _ h2
  show Even ((x.1 : ℕ) % gcdPeriod Lf ℓ + Lf.period) ↔ _
  generalize (x.1 : ℕ) % gcdPeriod Lf ℓ = u at hm ⊢
  rw [Nat.even_iff, Nat.even_iff]
  omega

/-- **A letter at the period `ℓ` and its reduced letter at the full period have the same
transport.** -/
theorem lineTransport_reduce {ℓ : ℕ} (hℓ : Lf.toPeriodicLift.IsPeriod ℓ) (x : LineLetter ℓ) :
    lineTransport Lf hdiag scale frt hr₀ hrh₀ hW₀ x =
      lineTransport Lf hdiag scale frt hr₀ hrh₀ hW₀ (reduceLetter hℓ x) :=
  lineTransport_congr Lf hdiag scale frt hr₀ hrh₀ hW₀ x (reduceLetter hℓ x)
    (fun a => liftMoment_eq_of_modEq (isPeriod_gcdPeriod hℓ) (reduceLetter_degree_mod hℓ x).symm a)
    (reduceLetter_even_iff hℓ x).symm rfl

end Transports

section Commute

variable (Lf : OrdinaryLift fun x y => ι (M x y)) (hdiag : ∀ a, Lf.core a a = 1)
  (scale : Lf.scale = 1) (frt : SymPlGH.FiniteType.OrdinaryFRT M)

/-- **Lemma 17.8 at the period `ℓ`: the translations of two lines commute.** For a period `ℓ` and a
reference odd residue `r₀ < ℓ` with `W(r₀) ≠ 0`, the transports of any two line letters at the
period `ℓ` commute on the aggregate probe. The reference is read through its moments, those of
`r₀ mod gcd(ℓ, h)`. -/
theorem lineTransport_comm_at {ℓ : ℕ} (hℓ : Lf.toPeriodicLift.IsPeriod ℓ) {r₀ : ℕ} (hr₀ : Odd r₀)
    (_hrh₀ : r₀ < ℓ) (hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0) (x y : LineLetter ℓ)
    {X : Matrix (Fin Lf.order) (Fin Lf.order) ℂ} (hX : X ∈ probeComm (liftAtoms Lf frt)) :
    lineTransport Lf hdiag scale frt (odd_mod_gcdPeriod hℓ hr₀) (mod_gcdPeriod_lt hℓ r₀)
        (live_mod_gcdPeriod hℓ hW₀) x
      (lineTransport Lf hdiag scale frt (odd_mod_gcdPeriod hℓ hr₀) (mod_gcdPeriod_lt hℓ r₀)
        (live_mod_gcdPeriod hℓ hW₀) y X) =
    lineTransport Lf hdiag scale frt (odd_mod_gcdPeriod hℓ hr₀) (mod_gcdPeriod_lt hℓ r₀)
        (live_mod_gcdPeriod hℓ hW₀) y
      (lineTransport Lf hdiag scale frt (odd_mod_gcdPeriod hℓ hr₀) (mod_gcdPeriod_lt hℓ r₀)
        (live_mod_gcdPeriod hℓ hW₀) x X) := by
  have h := lineProbeCharge_commute Lf hdiag scale frt (odd_mod_gcdPeriod hℓ hr₀)
    (mod_gcdPeriod_lt hℓ r₀) (live_mod_gcdPeriod hℓ hW₀)
    (oddProbeTransportsCommute_lift Lf hdiag scale frt (N := ℓ) (odd_mod_gcdPeriod hℓ hr₀)
      (mod_gcdPeriod_lt hℓ r₀) (live_mod_gcdPeriod hℓ hW₀)) x y
  exact congrArg Subtype.val (LinearEquiv.congr_fun h ⟨X, hX⟩)

/-- **Lemma 17.8 at the period `ℓ`: the group of the translations is finite.** -/
theorem lineProbeGroup_finite_at {ℓ : ℕ} (hℓ : Lf.toPeriodicLift.IsPeriod ℓ) {r₀ : ℕ}
    (hr₀ : Odd r₀) (_hrh₀ : r₀ < ℓ) (hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0) :
    Finite (lineProbeGroup Lf hdiag scale frt (N := ℓ) (odd_mod_gcdPeriod hℓ hr₀)
      (mod_gcdPeriod_lt hℓ r₀) (live_mod_gcdPeriod hℓ hW₀)) :=
  lineProbeGroup_finite_lift Lf hdiag scale frt (odd_mod_gcdPeriod hℓ hr₀)
    (mod_gcdPeriod_lt hℓ r₀) (live_mod_gcdPeriod hℓ hW₀)

end Commute

end SymPlGH.Paper.Section17AnyPeriod
