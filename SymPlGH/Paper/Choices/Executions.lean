module

public import SymPlGH.Paper.ProcedureOrdinary
public import SymPlGH.Paper.ProcedureFinite

/-!
# The steps do not depend on their choices

The steps of the procedure on a block (`Labelling`, `ProcedureTheorem`) make
choices: the magnitudes `ρ(x)` aligned across the classes, a colour fixed in
each twin class and a base index on each side (`Labelling.rowRep`,
`Labelling.rowBase` and their column versions), the labelling of the classes by
bit vectors and indices, a square root of each cross ratio
(`Labelling.coupling`), and, to test the two laws at finitely many degrees, a
common order of the phases. This file shows that whether the tests pass does
not depend on any of these choices.

* **Colours, magnitudes, labelling and square roots**
  (`Labelling.passes_iff_of_choices`; nonbipartite:
  `Labelling.passes_iff_of_symmetric_choices`): for two labellings, each found
  by Steps 1 to 7 and each with square roots of its cross ratios, Steps 8 and 9
  pass for one exactly when they pass for the other.
* **Orders** (`Labelling.step9AtOrders_iff`, `Labelling.step9AtOrders_iff_of_orders`):
  testing the profile law at the degrees `0 ≤ d < h` and the sign law at the
  degrees `1 ≤ d ≤ h'`, for any common multiples `h`, `h'` of the orders of the
  phases, is testing the two laws at every degree.
* **All the choices at once** (`Labelling.passes_iff_of_executions`): two
  executions with any such choices pass or fail together.

The reason in each case is that the tests pass exactly when the block has a
normal form (soundness `hasBipartiteNormalForm_of_steps` and completeness
`steps_pass_of_form`), a condition that mentions no choice.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Procedure

open SymPlGH.Structure SymPlGH.Structure.Grid SymPlGH.Paper.Choices
open scoped BigOperators

/-! ### The two laws at one degree -/

section Degrees

variable {X : Type} [Fintype X] {e m : ℕ} (word : X → Fin e → Bool) (index : X → Fin m)
  (mag θ : X → ℂ)

/-- The profile law at the degree `d`: the profiles of the classes of bit
vector `0` are multiples of one vector, each by a root of unity or by zero. -/
def ProfileLawAt (d : ℕ) : Prop :=
  ∃ π : ℂ → ℂ, ∀ a : Fin m, ∃ ε : ℂ, (IsOfFinOrder ε ∨ ε = 0) ∧
    colourProfile word index mag θ (fun _ => false) a d = ε • π

/-- The sign law at the degree `d`: one sign character of the bit vectors,
the same for all indices. -/
def SignLawAt (d : ℕ) : Prop :=
  ∃ b : Fin e → Bool, ∀ (s : Fin e → Bool) (a : Fin m),
    colourProfile word index mag θ s a d = wordSign b s • colourProfile word index mag θ (fun _ => false) a d

theorem colourProfileLaw_iff_forall : ColourProfileLaw word index mag θ ↔ ∀ d, ProfileLawAt word index mag θ d :=
  Iff.rfl

theorem colourSignLaw_iff_forall : ColourSignLaw word index mag θ ↔ ∀ d, SignLawAt word index mag θ d :=
  Iff.rfl

variable {N : ℕ}

theorem profileLawAt_mod (hN : ∀ x, θ x ^ N = 1) (d : ℕ) :
    ProfileLawAt word index mag θ d ↔ ProfileLawAt word index mag θ (d % N) := by
  unfold ProfileLawAt
  simp only [colourProfile_mod word index mag θ hN _ _ d,
    colourProfile_mod word index mag θ hN _ _ (d % N), Nat.mod_mod]

theorem signLawAt_mod (hN : ∀ x, θ x ^ N = 1) (d : ℕ) :
    SignLawAt word index mag θ d ↔ SignLawAt word index mag θ (d % N) := by
  unfold SignLawAt
  simp only [colourProfile_mod word index mag θ hN _ _ d,
    colourProfile_mod word index mag θ hN _ _ (d % N), Nat.mod_mod]

/-- A law that is periodic with period `N` holds at every degree as soon as it
holds on a set of degrees meeting every residue modulo `N`. -/
theorem forall_of_residues {P : ℕ → Prop} (hP : ∀ d, P d ↔ P (d % N)) {D : ℕ → Prop}
    (hD : ∀ d, ∃ d', D d' ∧ d' % N = d % N) : (∀ d, D d → P d) ↔ ∀ d, P d := by
  refine ⟨fun h d => ?_, fun h d _ => h d⟩
  obtain ⟨d', hd', e⟩ := hD d
  rw [hP d, ← e, ← hP d']
  exact h d' hd'

/-- The degrees `0 ≤ d < N` meet every residue modulo `N`. -/
theorem residues_below (hN : 0 < N) (d : ℕ) : ∃ d', d' < N ∧ d' % N = d % N :=
  ⟨d % N, Nat.mod_lt d hN, Nat.mod_mod d N⟩

/-- The degrees `1 ≤ d ≤ N` meet every residue modulo `N`. -/
theorem residues_one_to (hN : 0 < N) (d : ℕ) : ∃ d', (1 ≤ d' ∧ d' ≤ N) ∧ d' % N = d % N := by
  by_cases h : d % N = 0
  · exact ⟨N, ⟨hN, le_rfl⟩, by rw [Nat.mod_self, h]⟩
  · exact ⟨d % N, ⟨Nat.one_le_iff_ne_zero.mpr h, (Nat.mod_lt d hN).le⟩, Nat.mod_mod d N⟩

/-- **The profile law at the degrees below a common order of the phases** is
the profile law at every degree. -/
theorem profileLaw_below_iff (hN0 : 0 < N) (hN : ∀ x, θ x ^ N = 1) :
    (∀ d, d < N → ProfileLawAt word index mag θ d) ↔ ColourProfileLaw word index mag θ :=
  forall_of_residues (profileLawAt_mod word index mag θ hN) (residues_below hN0)

/-- **The sign law at the degrees `1 ≤ d ≤ h'`, for a common order `h'` of the
phases**, is the sign law at every degree. -/
theorem signLaw_one_to_iff (hN0 : 0 < N) (hN : ∀ x, θ x ^ N = 1) :
    (∀ d, (1 ≤ d ∧ d ≤ N) → SignLawAt word index mag θ d) ↔ ColourSignLaw word index mag θ :=
  forall_of_residues (signLawAt_mod word index mag θ hN) (residues_one_to hN0)

end Degrees

/-! ### Bipartite blocks -/

variable {l r q : ℕ}

namespace Labelling

variable {A : Fin l → Fin r → ℂ}

/-- **Step 9 at the orders `h`, `h'`**: the profile law at the degrees
`0 ≤ d < h` and the sign law at the degrees `1 ≤ d ≤ h'`, on both sides. -/
structure Step9AtOrders (L : Labelling A) (h h' : ℕ) : Prop where
  rowProfile : ∀ d, d < h → ProfileLawAt L.rowWord L.rowIndex L.rowMag L.rowPhaseOf d
  rowSign : ∀ d, (1 ≤ d ∧ d ≤ h') → SignLawAt L.rowWord L.rowIndex L.rowMag L.rowPhaseOf d
  colProfile : ∀ d, d < h → ProfileLawAt L.colWord L.colIndex L.colMag L.colPhaseOf d
  colSign : ∀ d, (1 ≤ d ∧ d ≤ h') → SignLawAt L.colWord L.colIndex L.colMag L.colPhaseOf d

/-- `h` is a common order of the phases of a labelling: a positive number with
`θ(x)^h = 1` and `θ'(y)^h = 1` for all rows and columns. -/
def CommonOrder (L : Labelling A) (h : ℕ) : Prop :=
  0 < h ∧ (∀ x, L.rowPhaseOf x ^ h = 1) ∧ ∀ y, L.colPhaseOf y ^ h = 1

/-- **The orders do not matter**: for common orders `h`, `h'` of the phases,
Step 9 at the orders `h`, `h'` is Step 9 at every degree. -/
theorem step9AtOrders_iff (L : Labelling A) {h h' : ℕ} (hh : L.CommonOrder h)
    (hh' : L.CommonOrder h') : L.Step9AtOrders h h' ↔ L.Step9Pass := by
  obtain ⟨h0, hr, hc⟩ := hh
  obtain ⟨h0', hr', hc'⟩ := hh'
  constructor
  · intro H
    exact ⟨(profileLaw_below_iff _ _ _ _ h0 hr).mp H.rowProfile,
      (signLaw_one_to_iff _ _ _ _ h0' hr').mp H.rowSign,
      (profileLaw_below_iff _ _ _ _ h0 hc).mp H.colProfile,
      (signLaw_one_to_iff _ _ _ _ h0' hc').mp H.colSign⟩
  · intro H
    exact ⟨(profileLaw_below_iff _ _ _ _ h0 hr).mpr H.rowProfile,
      (signLaw_one_to_iff _ _ _ _ h0' hr').mpr H.rowSign,
      (profileLaw_below_iff _ _ _ _ h0 hc).mpr H.colProfile,
      (signLaw_one_to_iff _ _ _ _ h0' hc').mpr H.colSign⟩

/-- **Two choices of the orders give the same answer.** -/
theorem step9AtOrders_iff_of_orders (L : Labelling A) {h₁ h₁' h₂ h₂' : ℕ} (o₁ : L.CommonOrder h₁)
    (o₁' : L.CommonOrder h₁') (o₂ : L.CommonOrder h₂) (o₂' : L.CommonOrder h₂') :
    L.Step9AtOrders h₁ h₁' ↔ L.Step9AtOrders h₂ h₂' :=
  (L.step9AtOrders_iff o₁ o₁').trans (L.step9AtOrders_iff o₂ o₂').symm

/-- **The colours, magnitudes, labelling and square roots do not matter**: for
two labellings found by Steps 1 to 7, with any colours fixed in the classes,
any aligned magnitudes and any square roots of the cross ratios, Steps 8 and 9
pass for one exactly when they pass for the other. -/
theorem passes_iff_of_choices [NeZero l] (L L' : Labelling A) (hC : L.ClassPass)
    (hQ : L.QuotientSpec) (hsq : ∀ ν, L.coupling ν ^ 2 = L.crossRatioAt ν) (hC' : L'.ClassPass)
    (hQ' : L'.QuotientSpec) (hsq' : ∀ ν, L'.coupling ν ^ 2 = L'.crossRatioAt ν) :
    (L.Step8Pass ∧ L.Step9Pass) ↔ (L'.Step8Pass ∧ L'.Step9Pass) := by
  constructor
  · rintro ⟨h8, h9⟩
    obtain ⟨F⟩ := hasBipartiteNormalForm_of_steps L hC h8 h9
    exact steps_pass_of_form F L' hC' hQ' hsq'
  · rintro ⟨h8, h9⟩
    obtain ⟨F⟩ := hasBipartiteNormalForm_of_steps L' hC' h8 h9
    exact steps_pass_of_form F L hC hQ hsq

/-- **An execution passes exactly when the block has a bipartite normal form**,
whatever its choices: a labelling found by Steps 1 to 7, square roots of its
cross ratios, and common orders `h`, `h'` of its phases (when Step 8 passes,
the phases are roots of unity, so such orders exist). -/
theorem passes_iff_hasBipartiteNormalForm [NeZero l] (L : Labelling A) (hC : L.ClassPass)
    (hQ : L.QuotientSpec) (hsq : ∀ ν, L.coupling ν ^ 2 = L.crossRatioAt ν) {h h' : ℕ}
    (hh : L.CommonOrder h) (hh' : L.CommonOrder h') :
    (L.Step8Pass ∧ L.Step9AtOrders h h') ↔ HasBipartiteNormalForm A := by
  rw [L.step9AtOrders_iff hh hh']
  constructor
  · rintro ⟨h8, h9⟩
    exact hasBipartiteNormalForm_of_steps L hC h8 h9
  · rintro ⟨F⟩
    exact steps_pass_of_form F L hC hQ hsq

/-- **Two executions pass or fail together**: whatever labellings, colours fixed
in the classes, aligned magnitudes, square roots and common orders of the
phases they use. -/
theorem passes_iff_of_executions [NeZero l] (L L' : Labelling A) (hC : L.ClassPass)
    (hQ : L.QuotientSpec) (hsq : ∀ ν, L.coupling ν ^ 2 = L.crossRatioAt ν) {h h' : ℕ}
    (hh : L.CommonOrder h) (hh' : L.CommonOrder h') (hC' : L'.ClassPass) (hQ' : L'.QuotientSpec)
    (hsq' : ∀ ν, L'.coupling ν ^ 2 = L'.crossRatioAt ν) {k k' : ℕ} (hk : L'.CommonOrder k)
    (hk' : L'.CommonOrder k') :
    (L.Step8Pass ∧ L.Step9AtOrders h h') ↔ (L'.Step8Pass ∧ L'.Step9AtOrders k k') :=
  (L.passes_iff_hasBipartiteNormalForm hC hQ hsq hh hh').trans
    (L'.passes_iff_hasBipartiteNormalForm hC' hQ' hsq' hk hk').symm

/-- Common orders exist once Step 8 passes: the product of the orders of the
phases of both sides. -/
theorem exists_commonOrder (L : Labelling A) (h8 : L.Step8Pass) : ∃ h, L.CommonOrder h :=
  ⟨commonPeriod L.rowPhaseOf * commonPeriod L.colPhaseOf,
    Nat.mul_pos (commonPeriod_pos _ (L.rowPhaseOf_torsion h8))
      (commonPeriod_pos _ (L.colPhaseOf_torsion h8)),
    fun x => by rw [pow_mul, pow_commonPeriod, one_pow],
    fun y => by rw [mul_comm, pow_mul, pow_commonPeriod, one_pow]⟩

end Labelling

/-! ### Nonbipartite blocks -/

namespace Labelling

variable {A : Fin q → Fin q → ℂ}

/-- **Nonbipartite blocks: the colours, magnitudes, labelling and square roots
do not matter.** For two symmetric labellings found by Steps 1 to 7 on the
rows, with any colours fixed in the classes, any aligned magnitudes and any
square roots of the cross ratios, Steps 8 and 9 pass for one exactly when they
pass for the other. -/
theorem passes_iff_of_symmetric_choices [NeZero q] (hA : ∀ x y, A x y = A y x) (L L' : Labelling A)
    (hS : L.Symmetric) (hC : L.ClassPass) (hR : L.RowSpec)
    (hsq : ∀ ν, L.coupling ν ^ 2 = L.crossRatioAt ν) (hS' : L'.Symmetric) (hC' : L'.ClassPass)
    (hR' : L'.RowSpec) (hsq' : ∀ ν, L'.coupling ν ^ 2 = L'.crossRatioAt ν) :
    (L.Step8Pass ∧ L.Step9Pass) ↔ (L'.Step8Pass ∧ L'.Step9Pass) := by
  constructor
  · rintro ⟨h8, h9⟩
    obtain ⟨F⟩ := hasNormalForm_of_steps hA L hS hC h8 h9
    exact steps_pass_of_normalForm F L' hS' hC' hR' hsq'
  · rintro ⟨h8, h9⟩
    obtain ⟨F⟩ := hasNormalForm_of_steps hA L' hS' hC' h8 h9
    exact steps_pass_of_normalForm F L hS hC hR hsq

/-- **Nonbipartite blocks: an execution passes exactly when the block has a
normal form**, whatever its choices of labelling, colours, magnitudes, square
roots and common orders of the phases. -/
theorem passes_iff_hasNormalForm_of_orders [NeZero q] (hA : ∀ x y, A x y = A y x)
    (L : Labelling A) (hS : L.Symmetric) (hC : L.ClassPass) (hR : L.RowSpec)
    (hsq : ∀ ν, L.coupling ν ^ 2 = L.crossRatioAt ν) {h h' : ℕ} (hh : L.CommonOrder h)
    (hh' : L.CommonOrder h') : (L.Step8Pass ∧ L.Step9AtOrders h h') ↔ HasNormalForm A := by
  rw [L.step9AtOrders_iff hh hh']
  constructor
  · rintro ⟨h8, h9⟩
    exact hasNormalForm_of_steps hA L hS hC h8 h9
  · rintro ⟨F⟩
    exact steps_pass_of_normalForm F L hS hC hR hsq

/-- **Nonbipartite blocks: two executions pass or fail together**, whatever
their choices. -/
theorem passes_iff_of_symmetric_executions [NeZero q] (hA : ∀ x y, A x y = A y x)
    (L L' : Labelling A) (hS : L.Symmetric) (hC : L.ClassPass) (hR : L.RowSpec)
    (hsq : ∀ ν, L.coupling ν ^ 2 = L.crossRatioAt ν) {h h' : ℕ} (hh : L.CommonOrder h)
    (hh' : L.CommonOrder h') (hS' : L'.Symmetric) (hC' : L'.ClassPass) (hR' : L'.RowSpec)
    (hsq' : ∀ ν, L'.coupling ν ^ 2 = L'.crossRatioAt ν) {k k' : ℕ} (hk : L'.CommonOrder k)
    (hk' : L'.CommonOrder k') :
    (L.Step8Pass ∧ L.Step9AtOrders h h') ↔ (L'.Step8Pass ∧ L'.Step9AtOrders k k') :=
  (L.passes_iff_hasNormalForm_of_orders hA hS hC hR hsq hh hh').trans
    (L'.passes_iff_hasNormalForm_of_orders hA hS' hC' hR' hsq' hk hk').symm

end Labelling

end SymPlGH.Paper.Procedure
