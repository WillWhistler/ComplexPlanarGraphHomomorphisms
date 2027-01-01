module

public import SymPlGH.Paper.OpeningPeriod
public import SymPlGH.Paper.Section17ClassTensors
public import SymPlGH.Evaluation.Ordinary.OddExtrasHZ

/-!
# Section 17 at any period: residues, class tensors and the odd extras

The standing hypotheses of Section 17 fix a period `ℓ` of the choice: an even positive number with
`ξ_x^ℓ = h(a, a')^ℓ = 1` throughout (`PeriodicLift.IsPeriod`), not necessarily the least, and an odd
number `r₀ < ℓ` at which some moment is not zero. The full period `h` of the lift
(`PeriodicLift.period`) is one period. Let `g = gcd(ℓ, h)`, again a period (`gcdPeriod`,
`isPeriod_gcdPeriod`). Reduction modulo `g` keeps the parity of an odd residue, lands below `h`,
and keeps every moment, since the moments depend on the degree modulo any period
(`odd_mod_gcdPeriod`, `mod_gcdPeriod_lt`, `liftMoment_mod_gcdPeriod`). Every statement of
Section 17 that reads a residue below the period through its moments therefore holds at `ℓ`.

* Lemma 17.2 at the period `ℓ`: a class network whose degrees at the marks are multiples of `ℓ` has
  no phase and lies in the class library (`classNet_mem_classLibrary_at`); the tensors `g_{r,r'}`
  for odd `r, r' < ℓ` are class tensors (`classTensor_g_at`).
* Lemma 17.7 at the period `ℓ`: the odd extras with field states at the live odd residues below `ℓ`
  (`OddExtraAt`, `oddExtraMatAt`) are passed by the code (`oddExtras_code_passes_at`) and pass the
  grade zero centrally (`oddExtras_centralPasses_at`); their matrices are those of the odd extras at
  the reduced residues (`oddExtraMatAt_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section17AnyPeriod

open PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Evaluation.Parity SymPlGH.Assembly
open SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Frames SymPlGH.Decision.Spaces Word
open OrderedCoordinateMatrix Matrix
open scoped BigOperators Matrix Kronecker

section Residues

variable {q : ℕ} {D : Fin q → Fin q → ℂ} (L : OrdinaryLift D)

/-- The gcd period `gcd(ℓ, h)` of a period `ℓ` and the full period `h` of the lift. -/
def gcdPeriod (ℓ : ℕ) : ℕ := Nat.gcd ℓ L.period

variable {L}

theorem isPeriod_gcdPeriod {ℓ : ℕ} (hℓ : L.toPeriodicLift.IsPeriod ℓ) :
    L.toPeriodicLift.IsPeriod (gcdPeriod L ℓ) :=
  hℓ.gcd L.toPeriodicLift.isPeriod_period

theorem gcdPeriod_pos {ℓ : ℕ} (hℓ : L.toPeriodicLift.IsPeriod ℓ) : 0 < gcdPeriod L ℓ :=
  (isPeriod_gcdPeriod hℓ).pos

theorem gcdPeriod_le_period (ℓ : ℕ) : gcdPeriod L ℓ ≤ L.period :=
  Nat.le_of_dvd L.toPeriodicLift.period_pos (Nat.gcd_dvd_right _ _)

theorem gcdPeriod_dvd (ℓ : ℕ) : gcdPeriod L ℓ ∣ ℓ := Nat.gcd_dvd_left _ _

/-- A residue reduced modulo the gcd period lies below the full period. -/
theorem mod_gcdPeriod_lt {ℓ : ℕ} (hℓ : L.toPeriodicLift.IsPeriod ℓ) (r : ℕ) :
    r % gcdPeriod L ℓ < L.period :=
  lt_of_lt_of_le (Nat.mod_lt _ (gcdPeriod_pos hℓ)) (gcdPeriod_le_period ℓ)

/-- Reduction modulo the gcd period, which is even, keeps an odd residue odd. -/
theorem odd_mod_gcdPeriod {ℓ : ℕ} (hℓ : L.toPeriodicLift.IsPeriod ℓ) {r : ℕ} (hr : Odd r) :
    Odd (r % gcdPeriod L ℓ) := by
  have h2 : 2 ∣ gcdPeriod L ℓ := even_iff_two_dvd.mp (isPeriod_gcdPeriod hℓ).even
  rw [Nat.odd_iff, Nat.mod_mod_of_dvd r h2]
  exact Nat.odd_iff.mp hr

/-- The moments at a residue and at its reduction modulo the gcd period agree. -/
theorem liftMoment_mod_gcdPeriod {ℓ : ℕ} (hℓ : L.toPeriodicLift.IsPeriod ℓ) (a : Fin L.order)
    (r : ℕ) : liftMoment L a (r % gcdPeriod L ℓ) = liftMoment L a r :=
  liftMoment_mod L (isPeriod_gcdPeriod hℓ).rowPhase_pow a r

/-- Two residues congruent modulo a period have the same moments. -/
theorem liftMoment_eq_of_modEq {g : ℕ} (hg : L.toPeriodicLift.IsPeriod g) {r r' : ℕ}
    (h : r % g = r' % g) (a : Fin L.order) : liftMoment L a r = liftMoment L a r' := by
  rw [← liftMoment_mod L hg.rowPhase_pow a r, h, liftMoment_mod L hg.rowPhase_pow a r']

theorem live_mod_gcdPeriod {ℓ : ℕ} (hℓ : L.toPeriodicLift.IsPeriod ℓ) {r : ℕ}
    (hW : ∃ a, liftMoment L a r ≠ 0) : ∃ a, liftMoment L a (r % gcdPeriod L ℓ) ≠ 0 := by
  obtain ⟨a, ha⟩ := hW
  exact ⟨a, by rwa [liftMoment_mod_gcdPeriod hℓ]⟩

/-- The reference residue at the period `ℓ`, reduced: an odd residue below the full period with the
same moments. -/
theorem reference_mod_gcdPeriod {ℓ : ℕ} (hℓ : L.toPeriodicLift.IsPeriod ℓ) {r₀ : ℕ}
    (hr₀ : Odd r₀) (hW₀ : ∃ a, liftMoment L a r₀ ≠ 0) :
    Odd (r₀ % gcdPeriod L ℓ) ∧ r₀ % gcdPeriod L ℓ < L.period ∧
      (∃ a, liftMoment L a (r₀ % gcdPeriod L ℓ) ≠ 0) ∧
      ∀ a, liftMoment L a (r₀ % gcdPeriod L ℓ) = liftMoment L a r₀ :=
  ⟨odd_mod_gcdPeriod hℓ hr₀, mod_gcdPeriod_lt hℓ r₀, live_mod_gcdPeriod hℓ hW₀,
    fun a => liftMoment_mod_gcdPeriod hℓ a r₀⟩

end Residues

section ClassTensors

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}

/-- **Lemma 17.2 at the period `ℓ`, class networks.** A class network whose physical degrees at the
marks are multiples of a period `ℓ` has no phase: its class value lies in the class library. -/
theorem classNet_mem_classLibrary_at (L : OrdinaryLift fun x y => ι (M x y)) {ℓ : ℕ}
    (hℓ : L.toPeriodicLift.IsPeriod ℓ) {w : List ℕ} {d : ℕ → ℕ} {g : (ℕ → Fin L.order) → ℂ}
    (h : ClassNet ι L w d g) (hper : ∀ i : Fin w.length, ℓ ∣ d (w.get i)) :
    (fun y => g (namesOf L w y)) ∈ (classLibrary L).values w.length := by
  obtain ⟨_, _, f, hf, κ, hκ, hval⟩ := h
  refine ⟨fun x => ι (f x), ?_, κ, hκ, ?_⟩
  · have hm := degTensors_mem_values hf
    rw [show orderedBoundaryGraphValues ({M.map ι} : Set (Matrix (Fin q) (Fin q) ℂ)) w.length =
      ordinaryMarkedTensors (M.map ι) w.length from rfl, ordinaryMarkedTensors_map]
    exact ⟨f, hm, rfl⟩
  · funext x
    rw [hval]
    have one : ∏ i, L.rowPhase (x i) ^ d (w.get i) = 1 := by
      refine Finset.prod_eq_one fun i _ => ?_
      obtain ⟨k, hk⟩ := hper i
      rw [hk, pow_mul, hℓ.rowPhase_pow, one_pow]
    rw [one, mul_one, assign_eq_namesOf]
    rfl

/-- **Lemma 17.2 at the period `ℓ`, the tensors `g_{r,r'}`**: for odd `r, r'` below a period `ℓ`,
`g_{r,r'}(a, a') = conj h(a, a') W_a(r) Σ_{a''} h(a', a'') conj W_{a''}(r')` lies in the class
library at two legs. -/
theorem classTensor_g_at (L : OrdinaryLift fun x y => ι (M x y)) (hdiag : ∀ a, L.core a a = 1)
    {ℓ : ℕ} (hℓ : L.toPeriodicLift.IsPeriod ℓ) {r r' : ℕ} (hr : Odd r) (hr' : Odd r')
    (_hrh : r < ℓ) (_hrh' : r' < ℓ) :
    (fun y : Fin 2 → Fin L.order => star (L.core (y 0) (y 1)) * liftMoment L (y 0) r *
      ∑ a'', L.core (y 1) a'' * star (liftMoment L a'' r')) ∈ (classLibrary L).values 2 := by
  have h := SymPlGH.Paper.Section17.classTensor_g L hdiag (odd_mod_gcdPeriod hℓ hr)
    (odd_mod_gcdPeriod hℓ hr') (mod_gcdPeriod_lt hℓ r) (mod_gcdPeriod_lt hℓ r')
  simpa only [liftMoment_mod_gcdPeriod hℓ] using h

end ClassTensors

section OddExtras

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y)) (ℓ : ℕ)

/-- **The odd extras at the period `ℓ`**: the field states of the live odd residues below `ℓ`, the
split tilde and the left action tilde on `Xᵛ`. -/
inductive OddExtraAt : Word Unit → Word Unit → Type
  | field (r : ℕ) (hr : Odd r) (hrh : r < ℓ) (hW : ∃ a, liftMoment L a r ≠ 0) :
      OddExtraAt .empty pair
  | split : OddExtraAt pair (.tensor pair (.letter ()))
  | leftAct : OddExtraAt (.tensor (.letter ()) pair) pair

/-- The matrices of the odd extras at the period `ℓ`, for the reference residue `r₀` and the
normalisation `c₀`. -/
def oddExtraMatAt (hdiag : ∀ a, L.core a a = 1) (frt : OrdinaryFRT M) (r₀ : ℕ) (c₀ : ℂ) :
    {X Y : Word Unit} → OddExtraAt L ℓ X Y → Mat (liftAlph L hdiag frt).dim X Y
  | _, _, .field r _ _ _ =>
    pairStateMat (triangleDataOfLift L hdiag) (codeAtomsOf (liftCodeModel L frt)) (fieldT L r)
  | _, _, .split => splitTilde (triangleDataOfLift L hdiag) (liftPhi L r₀ c₀)
  | _, _, .leftAct => leftActDualTilde (triangleDataOfLift L hdiag) (liftPhi L r₀ c₀)

variable {L ℓ}

/-- An odd extra at the period `ℓ` read at the full period, with its residue reduced modulo the
gcd period. -/
def OddExtraAt.reduce (hℓ : L.toPeriodicLift.IsPeriod ℓ) :
    {X Y : Word Unit} → OddExtraAt L ℓ X Y → OddExtra L X Y
  | _, _, .field r hr _ hW =>
    .field (r % gcdPeriod L ℓ) (odd_mod_gcdPeriod hℓ hr) (mod_gcdPeriod_lt hℓ r)
      (live_mod_gcdPeriod hℓ hW)
  | _, _, .split => .split
  | _, _, .leftAct => .leftAct

theorem fieldT_mod_gcdPeriod (hℓ : L.toPeriodicLift.IsPeriod ℓ) (r : ℕ) :
    fieldT L (r % gcdPeriod L ℓ) = fieldT L r := by
  funext p
  simp only [fieldT, fieldG, momentNorm, liftMoment_mod_gcdPeriod hℓ]

theorem liftPhi_mod_gcdPeriod (hℓ : L.toPeriodicLift.IsPeriod ℓ) (r : ℕ) (c : ℂ) :
    liftPhi L (r % gcdPeriod L ℓ) c = liftPhi L r c := by
  funext b
  simp only [liftPhi, liftMoment_mod_gcdPeriod hℓ]

/-- The matrices of the odd extras at the period `ℓ` are those of the odd extras at the full period
with the residues reduced modulo the gcd period. -/
theorem oddExtraMatAt_eq (hdiag : ∀ a, L.core a a = 1) (frt : OrdinaryFRT M)
    (hℓ : L.toPeriodicLift.IsPeriod ℓ) (r₀ : ℕ) (c₀ : ℂ) {X Y : Word Unit}
    (e : OddExtraAt L ℓ X Y) :
    oddExtraMatAt L ℓ hdiag frt r₀ c₀ e =
      oddExtraMat L hdiag frt (r₀ % gcdPeriod L ℓ) c₀ (e.reduce hℓ) := by
  cases e with
  | field r hr hrh hW =>
    simp only [oddExtraMatAt, OddExtraAt.reduce, oddExtraMat, fieldT_mod_gcdPeriod hℓ]
  | split => simp only [oddExtraMatAt, OddExtraAt.reduce, oddExtraMat, liftPhi_mod_gcdPeriod hℓ]
  | leftAct => simp only [oddExtraMatAt, OddExtraAt.reduce, oddExtraMat, liftPhi_mod_gcdPeriod hℓ]

/-- **Lemma 17.7 at the period `ℓ`: the code passes every odd extra.** For a period `ℓ`, a
reference odd residue `r₀ < ℓ` with `W(r₀) ≠ 0` and a normalisation `c₀ ≠ 0`, the code passes the
field states of the live odd residues below `ℓ`, the split tilde and the left action tilde. -/
theorem oddExtras_code_passes_at (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1)
    (frt : OrdinaryFRT M) (hℓ : L.toPeriodicLift.IsPeriod ℓ) {r₀ : ℕ} (hr₀ : Odd r₀)
    (_hrh₀ : r₀ < ℓ) {c₀ : ℂ} (hc₀ : c₀ ≠ 0) (hW₀ : ∃ a, liftMoment L a r₀ ≠ 0)
    {X Y : Word Unit} (e : OddExtraAt L ℓ X Y) :
    codePassK (liftTypedFamily L hdiag scale frt) (liftCodeOpeningInput L hdiag scale frt) Y *
        ((1 : Matrix (Index (liftAlph L hdiag frt).dim pair) (Index (liftAlph L hdiag frt).dim pair) ℂ) ⊗ₖ
          oddExtraMatAt L ℓ hdiag frt r₀ c₀ e) =
      (oddExtraMatAt L ℓ hdiag frt r₀ c₀ e ⊗ₖ
        (1 : Matrix (Index (liftAlph L hdiag frt).dim pair) (Index (liftAlph L hdiag frt).dim pair) ℂ)) *
        codePassK (liftTypedFamily L hdiag scale frt) (liftCodeOpeningInput L hdiag scale frt) X := by
  rw [oddExtraMatAt_eq hdiag frt hℓ]
  exact oddExtras_code_passes L hdiag scale frt (odd_mod_gcdPeriod hℓ hr₀)
    (mod_gcdPeriod_lt hℓ r₀) hc₀ (live_mod_gcdPeriod hℓ hW₀) _

/-- **Lemma 17.7 at the period `ℓ`: the odd extras pass the grade zero centrally.** -/
theorem oddExtras_centralPasses_at (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1)
    (frt : OrdinaryFRT M) (h : (codeAtomsOf (liftCodeModel L frt)).FusionInput)
    (hℓ : L.toPeriodicLift.IsPeriod ℓ) {r₀ : ℕ} (hr₀ : Odd r₀) (_hrh₀ : r₀ < ℓ) {c₀ : ℂ}
    (hc₀ : c₀ ≠ 0) (hW₀ : ∃ a, liftMoment L a r₀ ≠ 0) (W : Word Unit) {X Y : Word Unit}
    (e : OddExtraAt L ℓ X Y) :
    letI := (codeAtomsOf (liftCodeModel L frt)).fusionGroup h
    CentralPasses (D := triangleDataOfLift L hdiag) (PK := codePK (codeAtomsOf (liftCodeModel L frt)))
      W (gradeM (triangleDataOfLift L hdiag) (codePK (codeAtomsOf (liftCodeModel L frt)))
        (codeAtomsOf (liftCodeModel L frt)) W 0) (oddExtraMatAt L ℓ hdiag frt r₀ c₀ e) := by
  rw [oddExtraMatAt_eq hdiag frt hℓ]
  exact oddExtras_centralPasses L hdiag scale frt h (odd_mod_gcdPeriod hℓ hr₀)
    (mod_gcdPeriod_lt hℓ r₀) hc₀ (live_mod_gcdPeriod hℓ hW₀) W _

end OddExtras

end SymPlGH.Paper.Section17AnyPeriod
