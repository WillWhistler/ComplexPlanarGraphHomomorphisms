module

public import SymPlGH.Paper.Section17AnyPeriodPrinted
public import SymPlGH.Paper.Section17OddWireAtPeriod

/-!
# Section 17 at any period, at the reference residue itself: Lemma 17.8

The standing hypotheses of Section 17 fix a period `ℓ` of the choice and an odd `r₀ < ℓ` at which some moment is
not zero. Here the objects of Lemma 17.8 are built from `r₀` itself and from the line letters at `ℓ` (the residues
modulo `ℓ` with a direction):

* `dualRepAt`: the conjugate representative `d (2ℓ - 1)` of a degree `d`, whose moments are the conjugate moments
  (`liftMoment_dualRepAt`);
* `lineWordStateAt`, `lineTransportAt`: the word and the state of a line letter at `ℓ`, read from the moments at its
  degree `d + ℓ` and from the reference `r₀`, and the translation it induces on matrices;
* `lineProbeChargeAt`, `lineProbeGroupAt`: the translation as an automorphism of the commutant `𝒜′` and the group
  that the translations generate;
* `groupChart` and `probeRefChart` at `r₀`: the charts of the odd wire of `r₀`.

Each object at `r₀` is the object of the full period at `r₀ mod gcd(ℓ, h)`, which has the same moments
(`lineWordStateAt_eq`, `lineTransportAt_eq`, `lineProbeChargeAt_eq`, `lineProbeGroupAt_eq`, `groupChart_congr`,
`probeRefChart_congr`).

* `lemma_17_8_at_full`: Lemma 17.8 at the period `ℓ` and the reference `r₀`, with the letters at `ℓ`; the
  translation of the moment vector of `μ_{r₀}` on the odd wire is that of the letter `(r₀, ↓)` at `ℓ`, of degree
  `r₀ + ℓ` (`lineTransportAt_ref_eq_self`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section17AnyPeriod

open SymPlGH.Paper.OddMoment
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Structural
open SymPlGH.Assembly SymPlGH.FiniteType PlanarHom SymPlGH SymPlGH.ChannelProjection
open SymPlGH.Evaluation.Ordinary.TypedRecord (LineLetter lineTransport lineProbeGroup lineProbeCharge
  lineLetterPass lineLetter_laws lineProbeCharge_apply dualRep liftMoment_dualRep lineLetterPass_eq_even
  lineLetterPass_eq_odd lineLetterPass_eq_dual lineLetterPass_eq_vanish)
open scoped Matrix Kronecker

section Lines

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y)) (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1)
  (frt : OrdinaryFRT M) {ℓ : ℕ}

/-- The conjugate representative `d (2ℓ - 1)` of a degree `d` at the period `ℓ`. -/
def dualRepAt (ℓ d : ℕ) : ℕ := d * (2 * ℓ - 1)

/-- The moments at the conjugate representative at a period `ℓ` are the conjugate moments. -/
theorem liftMoment_dualRepAt (hℓ : L.toPeriodicLift.IsPeriod ℓ) (a : Fin L.order) (d : ℕ) :
    liftMoment L a (dualRepAt ℓ d) = star (liftMoment L a d) := by
  unfold liftMoment
  rw [star_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs
  · have hu := phase_unit L x d
    have hp : L.rowPhase x ^ dualRepAt ℓ d * L.rowPhase x ^ d = 1 := by
      have hh := hℓ.rowPhase_pow x
      have hpos := hℓ.pos
      rw [← pow_add, dualRepAt, show d * (2 * ℓ - 1) + d = ℓ * (2 * d) by
        rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]; ring,
        pow_mul, hh, one_pow]
    have hne : L.rowPhase x ^ d ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hp; exact zero_ne_one hp
    exact mul_right_cancel₀ hne (hp.trans hu.symm)
  · simp

open Classical in
/-- **The word and the state of a line letter at the period `ℓ`**, for the reference `r₀`: a letter `(d, b)` carries
the line of the degree `d + ℓ`; the even line `W(d + ℓ)/‖W(d + ℓ)‖` on a colour wire at an even degree, the odd line
built from `W(d + ℓ)` and `W(r₀)` on two colour wires at an odd degree, the dual odd line at the conjugate
representative for a reversed letter, and the empty word at a zero moment vector. -/
def lineWordStateAt (ℓ r₀ : ℕ) (x : LineLetter ℓ) :
    Σ w : Word Unit, (cI (triangleDataOfLift L hdiag) (codePK (codeAtomsOf (liftCodeModel L frt))) w → ℂ) :=
  if ∃ a, liftMoment L a ((x.1 : ℕ) + ℓ) ≠ 0 then
    if Even ((x.1 : ℕ) + ℓ) then ⟨.letter (), evenLineT L ((x.1 : ℕ) + ℓ)⟩
    else if x.2 then ⟨pair, dualLineT L r₀ (dualRepAt ℓ ((x.1 : ℕ) + ℓ))⟩
    else ⟨pair, lineT L r₀ ((x.1 : ℕ) + ℓ)⟩
  else ⟨.empty, fun _ => 1⟩

/-- **The translation of a line letter at the period `ℓ`**, for the reference `r₀`: the transport of its state. -/
def lineTransportAt (ℓ r₀ : ℕ) (x : LineLetter ℓ) :
    Matrix (Fin L.order) (Fin L.order) ℂ →ₗ[ℂ] Matrix (Fin L.order) (Fin L.order) ℂ :=
  probeTransportₗ (wordCable (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt))
    (lineWordStateAt L hdiag frt ℓ r₀ x).1) (lineWordStateAt L hdiag frt ℓ r₀ x).2

variable {L hdiag frt}
variable (hℓ : L.toPeriodicLift.IsPeriod ℓ) {r₀ : ℕ} (hr₀ : Odd r₀) (hW₀ : ∃ a, liftMoment L a r₀ ≠ 0)

/-- The word and the state of a line letter at `ℓ` for the reference `r₀` are those of the letter at the reduced
reference `r₀ mod gcd(ℓ, h)`. -/
theorem lineWordStateAt_eq (x : LineLetter ℓ) :
    lineWordStateAt L hdiag frt ℓ r₀ x =
      ⟨(lineLetterPass L hdiag scale frt (odd_mod_gcdPeriod hℓ hr₀) (mod_gcdPeriod_lt hℓ r₀)
          (live_mod_gcdPeriod hℓ hW₀) x).word,
        (lineLetterPass L hdiag scale frt (odd_mod_gcdPeriod hℓ hr₀) (mod_gcdPeriod_lt hℓ r₀)
          (live_mod_gcdPeriod hℓ hW₀) x).state⟩ := by
  have h₀ : ∀ a, liftMoment L a (r₀ % gcdPeriod L ℓ) = liftMoment L a r₀ :=
    fun a => liftMoment_mod_gcdPeriod hℓ a r₀
  by_cases hW : ∃ a, liftMoment L a ((x.1 : ℕ) + ℓ) ≠ 0
  · by_cases hd : Even ((x.1 : ℕ) + ℓ)
    · obtain ⟨ch, ps, e⟩ := lineLetterPass_eq_even L hdiag scale frt (odd_mod_gcdPeriod hℓ hr₀)
        (mod_gcdPeriod_lt hℓ r₀) (live_mod_gcdPeriod hℓ hW₀) x hW hd
      rw [e]
      simp only [lineWordStateAt, hW, hd, ite_true]
    · cases hb : x.2 with
      | true =>
        obtain ⟨ch, ps, e⟩ := lineLetterPass_eq_dual L hdiag scale frt (odd_mod_gcdPeriod hℓ hr₀)
          (mod_gcdPeriod_lt hℓ r₀) (live_mod_gcdPeriod hℓ hW₀) x hW hd hb
        rw [e]
        simp only [lineWordStateAt, hW, hd, hb, ite_true, ite_false]
        have e2 : dualLineT L r₀ (dualRepAt ℓ ((x.1 : ℕ) + ℓ)) =
            dualLineT L (r₀ % gcdPeriod L ℓ) (dualRep L ((x.1 : ℕ) + ℓ)) :=
          dualLineT_congr L (fun a => (h₀ a).symm) (fun a => by
            rw [liftMoment_dualRepAt L hℓ, liftMoment_dualRep])
        rw [e2]
      | false =>
        obtain ⟨ch, ps, e⟩ := lineLetterPass_eq_odd L hdiag scale frt (odd_mod_gcdPeriod hℓ hr₀)
          (mod_gcdPeriod_lt hℓ r₀) (live_mod_gcdPeriod hℓ hW₀) x hW hd hb
        rw [e]
        simp only [lineWordStateAt, hW, hd, hb, Bool.false_eq_true, ite_true, ite_false]
        rw [lineT_mod_reference hℓ r₀]
  · obtain ⟨ch, ps, e⟩ := lineLetterPass_eq_vanish L hdiag scale frt (odd_mod_gcdPeriod hℓ hr₀)
      (mod_gcdPeriod_lt hℓ r₀) (live_mod_gcdPeriod hℓ hW₀) x hW
    rw [e]
    simp only [lineWordStateAt, hW, ite_false]

/-- The translation of a line letter at `ℓ` for the reference `r₀` is the translation of the letter at the reduced
reference. -/
theorem lineTransportAt_eq (x : LineLetter ℓ) :
    lineTransportAt L hdiag frt ℓ r₀ x =
      lineTransport L hdiag scale frt (odd_mod_gcdPeriod hℓ hr₀) (mod_gcdPeriod_lt hℓ r₀)
        (live_mod_gcdPeriod hℓ hW₀) x := by
  unfold lineTransportAt
  rw [lineWordStateAt_eq scale hℓ hr₀ hW₀ x]

variable (L hdiag frt) in
/-- **The translation of a line letter at `ℓ` for the reference `r₀`, on the commutant `𝒜′`.** -/
def lineProbeChargeAt (x : LineLetter ℓ) :
    probeComm (liftAtoms L frt) ≃ₗ[ℂ] probeComm (liftAtoms L frt) :=
  probeCharge (lineTransportAt L hdiag frt ℓ r₀ x)
    (fun X hX => by
      rw [lineTransportAt_eq scale hℓ hr₀ hW₀ x]
      have h := (lineProbeCharge L hdiag scale frt (odd_mod_gcdPeriod hℓ hr₀) (mod_gcdPeriod_lt hℓ r₀)
        (live_mod_gcdPeriod hℓ hW₀) x ⟨X, hX⟩).2
      rw [lineProbeCharge_apply] at h
      exact h)
    (fun X hX h0 => by
      rw [lineTransportAt_eq scale hℓ hr₀ hW₀ x] at h0
      have h := (lineProbeCharge L hdiag scale frt (odd_mod_gcdPeriod hℓ hr₀) (mod_gcdPeriod_lt hℓ r₀)
        (live_mod_gcdPeriod hℓ hW₀) x).injective (a₁ := ⟨X, hX⟩) (a₂ := 0)
        (Subtype.ext (by rw [lineProbeCharge_apply, map_zero]; exact h0))
      exact congrArg Subtype.val h)

/-- The translation of a letter at `ℓ` for the reference `r₀`, on `𝒜′`, is that of the letter at the reduced
reference. -/
theorem lineProbeChargeAt_eq (x : LineLetter ℓ) :
    lineProbeChargeAt L hdiag scale frt hℓ hr₀ hW₀ x =
      lineProbeCharge L hdiag scale frt (odd_mod_gcdPeriod hℓ hr₀) (mod_gcdPeriod_lt hℓ r₀)
        (live_mod_gcdPeriod hℓ hW₀) x := by
  refine LinearEquiv.ext fun X => Subtype.ext ?_
  rw [lineProbeCharge_apply]
  show lineTransportAt L hdiag frt ℓ r₀ x X.1 = _
  rw [lineTransportAt_eq scale hℓ hr₀ hW₀ x]
  rfl

variable (L hdiag frt) in
/-- **The group generated by the translations of the letters at `ℓ`**, for the reference `r₀`. -/
abbrev lineProbeGroupAt : Subgroup (probeComm (liftAtoms L frt) ≃ₗ[ℂ] probeComm (liftAtoms L frt)) :=
  probeGroup (lineProbeChargeAt L hdiag scale frt hℓ hr₀ hW₀)

theorem lineProbeChargeAt_funext :
    lineProbeChargeAt L hdiag scale frt hℓ hr₀ hW₀ =
      lineProbeCharge L hdiag scale frt (N := ℓ) (odd_mod_gcdPeriod hℓ hr₀) (mod_gcdPeriod_lt hℓ r₀)
        (live_mod_gcdPeriod hℓ hW₀) :=
  funext fun x => lineProbeChargeAt_eq scale hℓ hr₀ hW₀ x

/-- The group of the translations at `ℓ` for the reference `r₀` is that at the reduced reference. -/
theorem lineProbeGroupAt_eq :
    lineProbeGroupAt L hdiag scale frt hℓ hr₀ hW₀ =
      lineProbeGroup L hdiag scale frt (N := ℓ) (odd_mod_gcdPeriod hℓ hr₀) (mod_gcdPeriod_lt hℓ r₀)
        (live_mod_gcdPeriod hℓ hW₀) := by
  show probeGroup _ = probeGroup _
  rw [lineProbeChargeAt_funext scale hℓ hr₀ hW₀]

end Lines

section Charts

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y)) (hdiag : ∀ a, L.core a a = 1) (frt : OrdinaryFRT M)

/-- The vector `φ` of the odd wire depends on the reference only through its moments. -/
theorem probeRefPhi_congr {r₀ r₀' : ℕ} (h : ∀ a, liftMoment L a r₀ = liftMoment L a r₀') :
    probeRefPhi L r₀ = probeRefPhi L r₀' := by
  funext b
  simp only [probeRefPhi, probeRefNorm, liftPhi, h]

/-- The chart of a group of colour and odd wires depends on the reference only through its moments. -/
theorem groupChart_congr {r₀ r₀' : ℕ} (h : ∀ a, liftMoment L a r₀ = liftMoment L a r₀') (ks : List WireKind) :
    groupChart L hdiag frt (r₀ := r₀) ks = groupChart L hdiag frt (r₀ := r₀') ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [groupChart]
    rw [ih]
    congr 1
    cases k with
    | colour => rfl
    | odd => exact SymPlGH.Paper.PrintedFirstB2.probeRefChart_congr L hdiag h
    | reversed =>
      show oddDualIso (triangleDataOfLift L hdiag) (probeRefPhi L r₀) =
        oddDualIso (triangleDataOfLift L hdiag) (probeRefPhi L r₀')
      rw [probeRefPhi_congr L h]

end Charts

section Translations

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y)) (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1)
  (frt : OrdinaryFRT M) {ℓ : ℕ} (hℓ : L.toPeriodicLift.IsPeriod ℓ) {r₀ : ℕ} (hr₀ : Odd r₀)
  (hrh₀ : r₀ < ℓ) (hW₀ : ∃ a, liftMoment L a r₀ ≠ 0)

include scale hℓ hr₀ hrh₀ hW₀ in
/-- **The translation of the moment vector of `μ_{r₀}` on the odd wire is the identity**: the letter `(r₀, ↓)` at
the period `ℓ`, of degree `r₀ + ℓ`, has the translation that fixes `𝒜′`. -/
theorem lineTransportAt_ref_eq_self (x : LineLetter ℓ) (hx : (x.1 : ℕ) = r₀) (hb : x.2 = false) :
    ∀ X ∈ probeComm (liftAtoms L frt), lineTransportAt L hdiag frt ℓ r₀ x X = X := by
  have ho₁ : Odd (r₀ % gcdPeriod L ℓ) := odd_mod_gcdPeriod hℓ hr₀
  let y : LineLetter (r₀ % gcdPeriod L ℓ) := (⟨0, ho₁.pos⟩, false)
  have hy : ((y.1 : ℕ) + r₀ % gcdPeriod L ℓ) = r₀ % gcdPeriod L ℓ := by simp [y]
  have hm : ∀ a, liftMoment L a ((x.1 : ℕ) + ℓ) = liftMoment L a ((y.1 : ℕ) + r₀ % gcdPeriod L ℓ) := fun a => by
    rw [hy, hx, SymPlGH.Paper.PrintedFirstB2.liftMoment_add_period_at hℓ hrh₀ a,
      liftMoment_mod_gcdPeriod hℓ a r₀]
  have hpar : Even ((x.1 : ℕ) + ℓ) ↔ Even ((y.1 : ℕ) + r₀ % gcdPeriod L ℓ) := by
    rw [hy, hx]
    have h1 : ¬ Even (r₀ + ℓ) := Nat.not_even_iff_odd.mpr (Odd.add_even hr₀ hℓ.even)
    have h2 : ¬ Even (r₀ % gcdPeriod L ℓ) := Nat.not_even_iff_odd.mpr ho₁
    exact ⟨fun h => absurd h h1, fun h => absurd h h2⟩
  intro X hX
  rw [lineTransportAt_eq scale hℓ hr₀ hW₀ x,
    lineTransport_congr L hdiag scale frt (odd_mod_gcdPeriod hℓ hr₀) (mod_gcdPeriod_lt hℓ r₀)
      (live_mod_gcdPeriod hℓ hW₀) x y hm hpar (by rw [hb])]
  exact translation_ref_eq_self L hdiag scale frt (odd_mod_gcdPeriod hℓ hr₀) (mod_gcdPeriod_lt hℓ r₀)
    (live_mod_gcdPeriod hℓ hW₀) y hy rfl X hX

include scale hr₀ hrh₀ hW₀ in
/-- **Lemma 17.8 (translations by a moment) at the period `ℓ` and the reference `r₀`**, on an ordinary sheet with
unit diagonal, scale one and finite type, for a period `ℓ` of the choice and an odd `r₀ < ℓ` at which a moment does
not vanish, with the line letters at `ℓ` (residues modulo `ℓ` with a direction) and every object built from `r₀`
itself. For every line letter at `ℓ` the translation `trl` (`lineTransportAt`, on `𝒜′` `lineProbeChargeAt`) is a
linear bijection of the commutant `𝒜′` that preserves products, adjoints and the inner product of matrices, has
finite order, fixes `I` and satisfies `c (vec X ⊗ t) = t ⊗ vec (trl X)`; the translations commute and generate a
finite abelian group. (i) Each translation is the restriction of a class map; a translation whose moment vector has a
nonzero inner product with a vector passed unchanged is the identity, and so is that of the moment vector of `μ_{r₀}`
on the odd wire, the letter `(r₀, ↓)`. (ii) The passages of two colour wires through one colour wire and through the
odd wire of `r₀` map `vec(𝒜′)` beside the wire onto the wire beside `vec(𝒜′)`, with blocks `P_{a'a}` orthogonal
projections whose rows and columns sum to the identity and `V_{a'a}` partial isometries with initial and final
projection `P_{a'a}`. Finally the passage of two colour wires through every group of colour and odd wires maps
`vec(𝒜′)` beside the group onto the group beside `vec(𝒜′)`, and its entries commute with every translation. -/
theorem lemma_17_8_at_full :
    -- the translations
    (∀ x : LineLetter ℓ,
      (∀ X : probeComm (liftAtoms L frt),
        ((lineProbeChargeAt L hdiag scale frt hℓ hr₀ hW₀ x X : probeComm (liftAtoms L frt)) :
          Matrix (Fin L.order) (Fin L.order) ℂ) = lineTransportAt L hdiag frt ℓ r₀ x X) ∧
      (∀ X ∈ probeComm (liftAtoms L frt), ∀ Z ∈ probeComm (liftAtoms L frt),
        lineTransportAt L hdiag frt ℓ r₀ x (X * Z) =
          lineTransportAt L hdiag frt ℓ r₀ x X * lineTransportAt L hdiag frt ℓ r₀ x Z) ∧
      (∀ X : Matrix (Fin L.order) (Fin L.order) ℂ,
        lineTransportAt L hdiag frt ℓ r₀ x Xᴴ = (lineTransportAt L hdiag frt ℓ r₀ x X)ᴴ) ∧
      (∀ X ∈ probeComm (liftAtoms L frt), ∀ Z ∈ probeComm (liftAtoms L frt),
        ∑ a, ∑ b, star (lineTransportAt L hdiag frt ℓ r₀ x X a b) *
            lineTransportAt L hdiag frt ℓ r₀ x Z a b = ∑ a, ∑ b, star (X a b) * Z a b) ∧
      IsOfFinOrder (lineProbeChargeAt L hdiag scale frt hℓ hr₀ hW₀ x) ∧
      lineTransportAt L hdiag frt ℓ r₀ x 1 = 1 ∧
      (∀ X ∈ probeComm (liftAtoms L frt), ∀ z a' b',
        passVec (wordCable (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt))
            (lineWordStateAt L hdiag frt ℓ r₀ x).1)
            (lineWordStateAt L hdiag frt ℓ r₀ x).2 X (z, (a', b')) =
          (lineWordStateAt L hdiag frt ℓ r₀ x).2 z * lineTransportAt L hdiag frt ℓ r₀ x X a' b')) ∧
    (∀ x x' : LineLetter ℓ, lineProbeChargeAt L hdiag scale frt hℓ hr₀ hW₀ x * lineProbeChargeAt L hdiag scale frt hℓ hr₀ hW₀ x' =
      lineProbeChargeAt L hdiag scale frt hℓ hr₀ hW₀ x' * lineProbeChargeAt L hdiag scale frt hℓ hr₀ hW₀ x) ∧
    Finite (lineProbeGroupAt L hdiag scale frt hℓ hr₀ hW₀) ∧
    -- (i)
    ((∀ x : LineLetter ℓ,
      ∃ T : Matrix (Fin L.order × Fin L.order) (Fin L.order × Fin L.order) ℂ,
        Nonempty (PlacedRectangular (classLibrary L) (RingHom.id ℂ)
          (T.submatrix (finTwoArrowEquiv (Fin L.order)) (finTwoArrowEquiv (Fin L.order)))) ∧
        ∀ X ∈ probeComm (liftAtoms L frt),
          T *ᵥ entries X = entries (lineTransportAt L hdiag frt ℓ r₀ x X)) ∧
    (∀ (x : LineLetter ℓ)
         (u : cI (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt))
           (lineWordStateAt L hdiag frt ℓ r₀ x).1 → ℂ)
         (_hu : ColourPassesUnchanged (wordCable (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt))
           (lineWordStateAt L hdiag frt ℓ r₀ x).1) u)
         (_hne : ∑ z, star (u z) * (lineWordStateAt L hdiag frt ℓ r₀ x).2 z ≠ 0),
      ∀ X ∈ probeComm (liftAtoms L frt), lineTransportAt L hdiag frt ℓ r₀ x X = X) ∧
    (∀ (x : LineLetter ℓ) (_hx : (x.1 : ℕ) = r₀) (_hb : x.2 = false),
      ∀ X ∈ probeComm (liftAtoms L frt), lineTransportAt L hdiag frt ℓ r₀ x X = X)) ∧
    -- (ii)
    ((∀ ks ∈ [[WireKind.colour], [WireKind.odd]],
      cpairM (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) (groupWord ks) *
          (pinchChannel (liftAtoms L frt) ⊗ₖ
            (groupChart L hdiag frt (r₀ := r₀) ks * (groupChart L hdiag frt (r₀ := r₀) ks)ᴴ)) =
        ((groupChart L hdiag frt (r₀ := r₀) ks * (groupChart L hdiag frt (r₀ := r₀) ks)ᴴ) ⊗ₖ
            pinchChannel (liftAtoms L frt)) *
          cpairM (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) (groupWord ks) ∧
      (∀ w, ((groupChart L hdiag frt (r₀ := r₀) ks * (groupChart L hdiag frt (r₀ := r₀) ks)ᴴ) ⊗ₖ
            pinchChannel (liftAtoms L frt)) *ᵥ w = w →
        ∃ u, (pinchChannel (liftAtoms L frt) ⊗ₖ
            (groupChart L hdiag frt (r₀ := r₀) ks * (groupChart L hdiag frt (r₀ := r₀) ks)ᴴ)) *ᵥ u = u ∧
          cpairM (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) (groupWord ks) *ᵥ u = w)) ∧
    (∀ a' a : Fin L.order, ∀ X ∈ probeComm (liftAtoms L frt),
      passBlock (D := triangleDataOfLift L hdiag) (C := liftAtoms L frt) strand a' a X ∈
        probeComm (liftAtoms L frt)) ∧
    (∀ a' a : Fin L.order, ∀ X ∈ probeComm (liftAtoms L frt),
      passBlock (D := triangleDataOfLift L hdiag) (C := liftAtoms L frt) strand a' a
          (passBlock (D := triangleDataOfLift L hdiag) (C := liftAtoms L frt) strand a' a X) =
        passBlock (D := triangleDataOfLift L hdiag) (C := liftAtoms L frt) strand a' a X) ∧
    (∀ a' a : Fin L.order, ∀ X ∈ probeComm (liftAtoms L frt), ∀ Z ∈ probeComm (liftAtoms L frt),
      ∑ i, ∑ j, star (passBlock (D := triangleDataOfLift L hdiag) (C := liftAtoms L frt) strand a' a X i j) *
          Z i j =
        ∑ i, ∑ j, star (X i j) *
          passBlock (D := triangleDataOfLift L hdiag) (C := liftAtoms L frt) strand a' a Z i j) ∧
    (∀ a' : Fin L.order, ∀ X ∈ probeComm (liftAtoms L frt),
      ∑ a : Fin L.order, passBlock (D := triangleDataOfLift L hdiag) (C := liftAtoms L frt) strand a' a X = X) ∧
    (∀ a : Fin L.order, ∀ X ∈ probeComm (liftAtoms L frt),
      ∑ a' : Fin L.order, passBlock (D := triangleDataOfLift L hdiag) (C := liftAtoms L frt) strand a' a X = X) ∧
    (∀ a' a : Fin L.order, ∀ X ∈ probeComm (liftAtoms L frt),
      chartPassBlock (D := triangleDataOfLift L hdiag) (C := liftAtoms L frt) (V := pair)
        (probeRefChart L hdiag r₀) a' a X ∈ probeComm (liftAtoms L frt)) ∧
    (∀ a' a : Fin L.order, ∀ X ∈ probeComm (liftAtoms L frt), ∀ Z ∈ probeComm (liftAtoms L frt),
      ∑ i, ∑ j, star (chartPassBlock (D := triangleDataOfLift L hdiag) (C := liftAtoms L frt) (V := pair)
          (probeRefChart L hdiag r₀) a' a X i j) *
        chartPassBlock (D := triangleDataOfLift L hdiag) (C := liftAtoms L frt) (V := pair)
          (probeRefChart L hdiag r₀) a' a Z i j =
      ∑ i, ∑ j, star (passBlock (D := triangleDataOfLift L hdiag) (C := liftAtoms L frt) strand a' a X i j) *
          Z i j) ∧
    (∀ a' a : Fin L.order, ∃ W : Matrix (Fin L.order) (Fin L.order) ℂ → Matrix (Fin L.order) (Fin L.order) ℂ,
      (∀ X ∈ probeComm (liftAtoms L frt), W X ∈ probeComm (liftAtoms L frt)) ∧
      (∀ X ∈ probeComm (liftAtoms L frt), ∀ Z ∈ probeComm (liftAtoms L frt),
        ∑ i, ∑ j, star (chartPassBlock (D := triangleDataOfLift L hdiag) (C := liftAtoms L frt) (V := pair)
            (probeRefChart L hdiag r₀) a' a X i j) * Z i j =
          ∑ i, ∑ j, star (X i j) * W Z i j) ∧
      ∀ X ∈ probeComm (liftAtoms L frt),
        chartPassBlock (D := triangleDataOfLift L hdiag) (C := liftAtoms L frt) (V := pair)
            (probeRefChart L hdiag r₀) a' a (W X) =
          passBlock (D := triangleDataOfLift L hdiag) (C := liftAtoms L frt) strand a' a X)) ∧
    (∀ ks : List WireKind,
      cpairM (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) (groupWord ks) *
          (pinchChannel (liftAtoms L frt) ⊗ₖ
            (groupChart L hdiag frt (r₀ := r₀) ks * (groupChart L hdiag frt (r₀ := r₀) ks)ᴴ)) =
        ((groupChart L hdiag frt (r₀ := r₀) ks * (groupChart L hdiag frt (r₀ := r₀) ks)ᴴ) ⊗ₖ
            pinchChannel (liftAtoms L frt)) *
          cpairM (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) (groupWord ks) ∧
      (∀ w, ((groupChart L hdiag frt (r₀ := r₀) ks * (groupChart L hdiag frt (r₀ := r₀) ks)ᴴ) ⊗ₖ
            pinchChannel (liftAtoms L frt)) *ᵥ w = w →
        ∃ u, (pinchChannel (liftAtoms L frt) ⊗ₖ
            (groupChart L hdiag frt (r₀ := r₀) ks * (groupChart L hdiag frt (r₀ := r₀) ks)ᴴ)) *ᵥ u = u ∧
          cpairM (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) (groupWord ks) *ᵥ u = w) ∧
      ∀ g ∈ lineProbeGroupAt L hdiag scale frt hℓ hr₀ hW₀, ∀ k k₀ Z,
        g (chartPassBlockₗ L hdiag scale frt (groupChart L hdiag frt (r₀ := r₀) ks) k k₀ Z) =
          chartPassBlockₗ L hdiag scale frt (groupChart L hdiag frt (r₀ := r₀) ks) k k₀ (g Z)) := by
  have hm : ∀ a, liftMoment L a r₀ = liftMoment L a (r₀ % gcdPeriod L ℓ) :=
    fun a => (liftMoment_mod_gcdPeriod hℓ a r₀).symm
  have eWS : lineWordStateAt L hdiag frt ℓ r₀ = fun x =>
      ⟨(lineLetterPass L hdiag scale frt (odd_mod_gcdPeriod hℓ hr₀) (mod_gcdPeriod_lt hℓ r₀)
          (live_mod_gcdPeriod hℓ hW₀) x).word,
        (lineLetterPass L hdiag scale frt (odd_mod_gcdPeriod hℓ hr₀) (mod_gcdPeriod_lt hℓ r₀)
          (live_mod_gcdPeriod hℓ hW₀) x).state⟩ :=
    funext fun x => lineWordStateAt_eq scale hℓ hr₀ hW₀ x
  have eT : lineTransportAt L hdiag frt ℓ r₀ = lineTransport L hdiag scale frt (odd_mod_gcdPeriod hℓ hr₀)
      (mod_gcdPeriod_lt hℓ r₀) (live_mod_gcdPeriod hℓ hW₀) :=
    funext fun x => lineTransportAt_eq scale hℓ hr₀ hW₀ x
  have eC := lineProbeChargeAt_funext (hdiag := hdiag) (frt := frt) scale hℓ hr₀ hW₀
  have eG := lineProbeGroupAt_eq (hdiag := hdiag) (frt := frt) scale hℓ hr₀ hW₀
  have eR := SymPlGH.Paper.PrintedFirstB2.probeRefChart_congr L hdiag hm
  have eK := groupChart_congr L hdiag frt hm
  have href := lineTransportAt_ref_eq_self L hdiag scale frt hℓ hr₀ hrh₀ hW₀
  obtain ⟨tA, tB, tC, ⟨i1, i2, -⟩, tE, tF⟩ :=
    SymPlGH.Paper.PrintedFirstB2.lemma_17_8_printed_core L hdiag scale frt (N := ℓ) (odd_mod_gcdPeriod hℓ hr₀)
      (mod_gcdPeriod_lt hℓ r₀) (live_mod_gcdPeriod hℓ hW₀)
  refine ⟨?_, ?_, ?_, ⟨?_, ?_, href⟩, ?_, ?_⟩
  · rw [eC, eT, eWS]; exact tA
  · rw [eC]; exact tB
  · rw [eG]; exact tC
  · rw [eT]; exact i1
  · rw [eT, eWS]; exact i2
  · simp only [eR, eK]
    exact tE
  · rw [eG]
    simp only [eK]
    exact tF

end Translations

end SymPlGH.Paper.Section17AnyPeriod
