module

public import SymPlGH.Paper.Section17AnyPeriodLines
public import SymPlGH.Evaluation.Ordinary.Palette.StateOpeningFibre
public import SymPlGH.Paper.Section17Entries

/-!
# Section 17 at any period: the palette, the hidden structure and the entries

The data of the palette at a period `ℓ` of the choice (`PaletteDataAt`): unit diagonal, scalar `1`,
the period `ℓ`, a reference odd residue `r₀ < ℓ` with a nonzero moment, and finite type. Its line
letters are the residues modulo `ℓ` with a direction, and the words of the palette are words of such
letters.

The palette is read from the states of its letters, and these are the same at `ℓ` and at the full
period `h`: the reference `r₀` and its reduction modulo `g = gcd(ℓ, h)` have the same moments
(`PaletteDataAt.toPaletteData`, `toPaletteData_moments`); a letter at `ℓ` and its reduced letter at
`h` have the same transport and the same probe charge (`lineTransport_reduce`,
`lineProbeCharge_reduce`); and conversely every letter at `h` has the transport of a letter at `ℓ`
(`liftLetter`, `lineTransport_liftLetter`). So the palette of words at `ℓ` is the palette of the reduced
words at `h` (`reduceWords`), and a word at `ℓ` has trivial total probe charge exactly when its
reduced word has (`neutral_reduceWords_iff`).

* `openingCoordinates_at`: Lemma 17.16 (the hidden structure), the coordinates of the even fibre and
  the structural pointed palette, for the palette of words at the period `ℓ`;
* `entries_at_cut_at`: Lemma 17.27 (Entries) at every fermionic cut, for a reference residue below
  the period `ℓ`.
-/

@[expose] public section


noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section17AnyPeriod

open SymPlGH.Assembly SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Parity
open SymPlGH.Evaluation.Ordinary.TypedRecord SymPlGH.Evaluation.Ordinary.Palette
open scoped BigOperators

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}

/-- **The data of the palette at a period `ℓ`**: unit diagonal, scalar `1`, the period `ℓ` of the
choice, a reference odd residue `r₀ < ℓ` with a nonzero moment, and finite type. -/
structure PaletteDataAt (L : OrdinaryLift fun x y => ι (M x y)) (ℓ : ℕ) where
  hdiag : ∀ a, L.core a a = 1
  scale : L.scale = 1
  period : L.toPeriodicLift.IsPeriod ℓ
  r₀ : ℕ
  odd₀ : Odd r₀
  lt₀ : r₀ < ℓ
  live₀ : ∃ a, liftMoment L a r₀ ≠ 0
  frt : SymPlGH.FiniteType.OrdinaryFRT M

namespace PaletteDataAt

variable {L : OrdinaryLift fun x y => ι (M x y)} {ℓ : ℕ} (P : PaletteDataAt L ℓ)

/-- The palette data at the full period with the reference reduced modulo the gcd period. -/
def toPaletteData : PaletteData L where
  hdiag := P.hdiag
  scale := P.scale
  r₀ := P.r₀ % gcdPeriod L ℓ
  odd₀ := odd_mod_gcdPeriod P.period P.odd₀
  lt₀ := mod_gcdPeriod_lt P.period P.r₀
  live₀ := live_mod_gcdPeriod P.period P.live₀
  frt := P.frt

/-- The reduced reference has the moments of the reference. -/
theorem toPaletteData_moments (a : Fin L.order) :
    liftMoment L a P.toPaletteData.r₀ = liftMoment L a P.r₀ :=
  liftMoment_mod_gcdPeriod P.period a P.r₀

/-- The transport of a line letter at the period `ℓ`, with the reference read through its moments. -/
abbrev letterTransport (x : LineLetter ℓ) :
    Matrix (Fin L.order) (Fin L.order) ℂ →ₗ[ℂ] Matrix (Fin L.order) (Fin L.order) ℂ :=
  lineTransport L P.hdiag P.scale P.frt P.toPaletteData.odd₀ P.toPaletteData.lt₀ P.toPaletteData.live₀ x

/-- The probe charge of a line letter at the period `ℓ`. -/
abbrev charge (x : LineLetter ℓ) :=
  lineProbeCharge L P.hdiag P.scale P.frt P.toPaletteData.odd₀ P.toPaletteData.lt₀
    P.toPaletteData.live₀ x

/-- The words at the period `ℓ` read at the full period, letter by letter. -/
def reduceWords {W : Type} (words : W → List (LineLetter ℓ)) : W → List (LineLetter L.period) :=
  fun w => (words w).map (reduceLetter P.period)

/-- **A letter at `ℓ` and its reduced letter at `h` have the same probe charge.** -/
theorem lineProbeCharge_reduce (x : LineLetter ℓ) :
    P.charge x =
      lineProbeCharge L P.hdiag P.scale P.frt P.toPaletteData.odd₀ P.toPaletteData.lt₀
        P.toPaletteData.live₀ (reduceLetter P.period x) := by
  refine LinearEquiv.ext fun X => Subtype.ext ?_
  rw [lineProbeCharge_apply, lineProbeCharge_apply]
  exact LinearMap.congr_fun (lineTransport_reduce P.hdiag P.scale P.frt P.toPaletteData.odd₀
    P.toPaletteData.lt₀ P.toPaletteData.live₀ P.period x) X.1

/-- A word at `ℓ` has trivial total probe charge exactly when its reduced word has. -/
theorem neutral_reduceWords_iff {W : Type} (words : W → List (LineLetter ℓ)) (w : W) :
    ((words w).map P.charge).prod = 1 ↔
      ((P.reduceWords words w).map (lineProbeCharge L P.toPaletteData.hdiag P.toPaletteData.scale
        P.toPaletteData.frt P.toPaletteData.odd₀ P.toPaletteData.lt₀ P.toPaletteData.live₀)).prod = 1 := by
  simp only [reduceWords, List.map_map]
  have e : (P.charge) = (lineProbeCharge L P.toPaletteData.hdiag P.toPaletteData.scale
      P.toPaletteData.frt P.toPaletteData.odd₀ P.toPaletteData.lt₀ P.toPaletteData.live₀) ∘
        reduceLetter P.period := funext fun x => P.lineProbeCharge_reduce x
  rw [e]

/-- A line letter at the full period read at the period `ℓ`: its residue reduced modulo the common
period, which lies below `ℓ`. -/
def liftLetter (x : LineLetter L.period) : LineLetter ℓ :=
  (⟨(x.1 : ℕ) % gcdPeriod L ℓ,
    lt_of_lt_of_le (Nat.mod_lt _ (gcdPeriod_pos P.period))
      (Nat.le_of_dvd P.period.pos (gcdPeriod_dvd ℓ))⟩, x.2)

/-- **Every letter at the full period has the transport of a letter at `ℓ`.** -/
theorem lineTransport_liftLetter (x : LineLetter L.period) :
    lineTransport L P.hdiag P.scale P.frt P.toPaletteData.odd₀ P.toPaletteData.lt₀ P.toPaletteData.live₀ x =
      P.letterTransport (P.liftLetter x) := by
  have hg := isPeriod_gcdPeriod P.period
  have hN : L.period % gcdPeriod L ℓ = 0 := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right _ _)
  have hl : ℓ % gcdPeriod L ℓ = 0 := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left _ _)
  have h2 : 2 ∣ gcdPeriod L ℓ := even_iff_two_dvd.mp hg.even
  refine lineTransport_congr L P.hdiag P.scale P.frt _ _ _ x (P.liftLetter x) (fun a => ?_) ?_ rfl
  · refine liftMoment_eq_of_modEq hg ?_ a
    simp only [liftLetter]
    rw [Nat.add_mod (x.1 : ℕ) L.period, hN, Nat.add_mod ((x.1 : ℕ) % gcdPeriod L ℓ) ℓ, hl]
    simp only [Nat.add_zero, Nat.mod_mod]
  · obtain ⟨a, ha⟩ := L.toPeriodicLift.isPeriod_period.even
    obtain ⟨b, hb⟩ := P.period.even
    have hm : (x.1 : ℕ) % gcdPeriod L ℓ % 2 = (x.1 : ℕ) % 2 := Nat.mod_mod_of_dvd _ h2
    show Even ((x.1 : ℕ) + L.period) ↔ Even ((x.1 : ℕ) % gcdPeriod L ℓ + ℓ)
    generalize (x.1 : ℕ) % gcdPeriod L ℓ = u at hm ⊢
    rw [Nat.even_iff, Nat.even_iff]
    omega

end PaletteDataAt

section Hidden

variable {L : OrdinaryLift fun x y => ι (M x y)} {ℓ : ℕ} (P : PaletteDataAt L ℓ) {W : Type}
  (words : W → List (LineLetter ℓ)) (hneutral : ∀ w, ((words w).map P.charge).prod = 1)

/-- **Lemma 17.16 (the hidden structure) at the period `ℓ`**: for words of line letters at the
period `ℓ` whose blocks have trivial total probe charge, the even fibre of the palette has unitary
coordinates (a faithful fibre functor reading adjoints as conjugate transposes, with unitary
tensorator and the unit read by the basis), and the completed second opening is a structural pointed
palette. The palette is that of the reduced words at the full period, whose letters carry the same
states. -/
theorem openingCoordinates_at :
    type_of% (openingCoordinates P.toPaletteData (P.reduceWords words)
      (fun w => (P.neutral_reduceWords_iff words w).mp (hneutral w))) :=
  openingCoordinates P.toPaletteData (P.reduceWords words)
    (fun w => (P.neutral_reduceWords_iff words w).mp (hneutral w))

end Hidden

section Entries

open PlanarCounting.Statement SymPlGH.GHStatement

/-- **Lemma 17.27 (Entries) at the period `ℓ`, at every fermionic cut**: for a period `ℓ` of the
choice and a reference odd residue `r₀ < ℓ` with a nonzero moment, the statement of the entries at
the faces holds at the reference read through its moments (`r₀ mod gcd(ℓ, h)`). -/
theorem entries_at_cut_at {q : ℕ} {P : Presentation q}
    {Lf : OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
    {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
    {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)} {ℓ : ℕ}
    (hℓ : Lf.toPeriodicLift.IsPeriod ℓ) {r₀ : ℕ} (hr₀ : Odd r₀) (_hrh₀ : r₀ < ℓ)
    (hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0) :
    Ribbon.CutAssemblyFaceStatement (Lf := Lf) (hdiag := hdiag) (scale := scale) (frt := frt)
      (hr₀ := odd_mod_gcdPeriod hℓ hr₀) (hrh₀ := mod_gcdPeriod_lt hℓ r₀)
      (hW₀ := live_mod_gcdPeriod hℓ hW₀) :=
  SymPlGH.Paper.Section17.entries_at_cut

end Entries

end SymPlGH.Paper.Section17AnyPeriod
