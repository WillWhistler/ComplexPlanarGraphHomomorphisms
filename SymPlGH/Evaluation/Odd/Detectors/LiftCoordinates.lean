module

public import SymPlGH.Evaluation.Odd.Detectors.Alpha.Lifted
public import SymPlGH.Evaluation.Odd.Detectors.PaddedDensity

@[expose] public section

attribute [local simp] Function.swap

/-!
# The lifts of total-zero projections and their rules from coordinates of the probe powers
(Lemma 15.16 and Section 44)

Lemma 15.16 (`X` is the lift of `P_B B`, the range of the projection
that `P_B` induces on the corresponding word in `P` and `Pᵛ`; `P_B` passes the
S-host and the seed cables, so in the representative of Section 15 it induces a projection by acting on
the probe in the middle, whose `p`-part is `pF(P_B B)` in the seed gauge), Lemma 15.16,
and Section 44.

* `ProbeCoordinates s n I`: coordinates of the power `Pⁿ` of a probe `s` by matrices on `I` (the ordinary
  space of the word `B` in the physical probe): a class `natural` of matrices (those passing the host and
  code passages) carried to endomorphisms of `Pⁿ` multiplicatively and with adjoints, to actual maps on a
  class `bank`, commuting with the passages of `Pⁿ` through the letters, fixing the tensor of units when the
  matrix fixes the vector of ones, and carrying the transpose through a reversal `rev` of the coordinates to
  the mate under a cup of `Pⁿ`; actual projections of `Pⁿ` split. `PowerCoordinates D b n I`: those of the
  probe of the side `b` of the datum.
* `ProbeCoordinates.lift`: the lift of a natural actual orthogonal projection, a `TotalZeroLift` with
  projection the image of the matrix (`lift_proj`); `lift_fix` (the lift fixes the tensor of units) and
  `lift_selfMate` (the projection of the lift is its own mate under the cup when the matrix is fixed by
  the reversed transpose).
* `anchorLaw_of_paddedDensity`: the anchor rule Lemma 15.16, on the block of each position, of a family of word
  passages from the padded ordinary passages, their dualities and the padded densities (Lemma 15.16 on the ordinary
  spaces): the padded route needs only a nonzero anchor, and an anchor carried to a nonzero position is nonzero.
* `liftSymm_of_agree`: Lemma 15.16 on the lifts from the agreement of each crossing with the inverse of the
  opposite crossing.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  LiftDagger SymPlGH.Evaluation.Odd.Detectors.Alpha
open scoped Matrix

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {act : ActualClass d}

/-- **A splitting of a projection** by an actual isometric inclusion of its range. -/
structure RangeSplit {A : C} (P : A ⟶ A) where
  range : C
  incl : range ⟶ A
  incl_actual : incl ∈ act.actual
  incl_iso : incl ≫ d.adjoint incl = 𝟙 range
  incl_proj : d.adjoint incl ≫ incl = P

/-- **Coordinates of a power of a probe** by matrices on `I` (Lemma 15.16, the construction of the lift;
Section 15, the representative with the free presentation of the probe). -/
structure ProbeCoordinates {D : ChainData d act} (s : D.ProbeSide) (n : ℕ) (I : Type) [Fintype I]
    [DecidableEq I] where
  /-- The matrices passing the host and code passages. -/
  natural : Matrix I I ℂ → Prop
  /-- The actual matrices. -/
  bank : Matrix I I ℂ → Prop
  /-- The induced endomorphism of `Pⁿ`. -/
  map : Matrix I I ℂ → (s.power n ⟶ s.power n)
  map_mul : ∀ A B, natural A → natural B → map (A * B) = map B ≫ map A
  map_adjoint : ∀ A, natural A → map Aᴴ = d.adjoint (map A)
  map_actual : ∀ A, natural A → bank A → map A ∈ act.actual
  /-- A natural matrix induces an endomorphism commuting with the passages of `Pⁿ`. -/
  passes : ∀ A, natural A → ∀ c, (map A ▷ D.letter c) ≫ (s.powerPassage c n).map =
    (s.powerPassage c n).map ≫ (D.letter c ◁ map A)
  /-- The tensor of units of `Pⁿ` is read by the vector of ones. -/
  unit : ∀ A, natural A → A *ᵥ (fun _ => 1) = (fun _ => 1) → s.unitPow n ≫ map A = s.unitPow n
  /-- The reversal of the letters, and the cup of `Pⁿ` carrying a matrix to its reversed transpose. -/
  rev : I ≃ I
  cup : 𝟙_ C ⟶ s.power n ⊗ s.power n
  cup_transpose : ∀ A, natural A →
    cup ≫ (map A ▷ _) = cup ≫ (_ ◁ map ((Aᵀ).submatrix rev rev))
  /-- Actual orthogonal projections of `Pⁿ` split (range letters). -/
  split : ∀ P : s.power n ⟶ s.power n, P ∈ act.actual → P ≫ P = P →
    d.adjoint P = P → RangeSplit (act := act) P

namespace ProbeCoordinates

variable {D : ChainData d act} {s : D.ProbeSide} {n : ℕ} {I : Type} [Fintype I] [DecidableEq I]
  (Φ : ProbeCoordinates s n I)

/-- The image of a natural idempotent is idempotent. -/
theorem map_idem {A : Matrix I I ℂ} (hn : Φ.natural A) (idem : A * A = A) : Φ.map A ≫ Φ.map A = Φ.map A := by
  rw [← Φ.map_mul A A hn hn, idem]

/-- The image of a natural self-adjoint matrix is self-adjoint. -/
theorem map_self_adjoint {A : Matrix I I ℂ} (hn : Φ.natural A) (herm : Aᴴ = A) :
    d.adjoint (Φ.map A) = Φ.map A := by
  rw [← Φ.map_adjoint A hn, herm]

/-- **The lift of a natural actual orthogonal projection** (Lemma 15.16 preamble). -/
def lift (A : Matrix I I ℂ) (hn : Φ.natural A) (hb : Φ.bank A) (herm : Aᴴ = A) (idem : A * A = A) :
    TotalZeroLift s :=
  let sp := Φ.split (Φ.map A) (Φ.map_actual A hn hb) (Φ.map_idem hn idem) (Φ.map_self_adjoint hn herm)
  { n := n
    range := sp.range
    incl := sp.incl
    incl_actual := sp.incl_actual
    incl_iso := sp.incl_iso
    passes := fun c => by
      rw [sp.incl_proj]
      exact Φ.passes A hn c }

variable (A : Matrix I I ℂ) (hn : Φ.natural A) (hb : Φ.bank A) (herm : Aᴴ = A) (idem : A * A = A)

/-- The lift has the given power. -/
theorem lift_n : (Φ.lift A hn hb herm idem).n = n := rfl

/-- The projection of the lift of a total-zero projection `A` is the image of `A`. -/
theorem lift_proj : (Φ.lift A hn hb herm idem).proj = Φ.map A :=
  (Φ.split (Φ.map A) (Φ.map_actual A hn hb) (Φ.map_idem hn idem) (Φ.map_self_adjoint hn herm)).incl_proj

/-- **The lift fixes the tensor of units** (Lemma 15.16) when the matrix
fixes the vector of ones. -/
theorem lift_fix (fix : A *ᵥ (fun _ => 1) = (fun _ => 1)) :
    s.unitPow n ≫ (Φ.lift A hn hb herm idem).proj = s.unitPow n := by
  rw [lift_proj]
  exact Φ.unit A hn fix

/-- **The projection of the lift is its own mate** under the cup of `Pⁿ` when the matrix is fixed by
the reversed transpose (Section 15: the total-zero projection is closed under the reversal of grades). -/
theorem lift_selfMate (mate : (Aᵀ).submatrix Φ.rev Φ.rev = A) :
    Φ.cup ≫ ((Φ.lift A hn hb herm idem).proj ▷ _) = Φ.cup ≫ (_ ◁ (Φ.lift A hn hb herm idem).proj) := by
  have h := Φ.cup_transpose A hn
  rw [mate] at h
  have e := Φ.lift_proj A hn hb herm idem
  simp only [lift_n] at e
  rw [e]
  exact h

end ProbeCoordinates

/-! ### The anchor rule from the padded densities -/

/-- **(Lemma 15.16) for a family of word passages from the padded densities**: with the padded ordinary
passages of the words, their ordinary dualities and the padded densities of every actual map, the word
passages satisfy the anchor rule on the block of each position. A map supported on the block of the zero
position is zero; otherwise the anchor is nonzero and the padded anchor rule applies. -/
theorem anchorLaw_of_paddedDensity {D : ChainData d act} {X : C} {r : ∀ T, Passage d X (D.wordObj T)}
    (Pd : PaddedReading X D.wordObj r) (E : Pd.PaddedDuality)
    (dens : Pd.DensityPasses E (fun f => f ∈ act.actual)) : AnchorLaw r := by
  intro T T' f hf g h z ρ e hg hh hρ hs
  by_cases hz : z = 0
  · have hf0 : f = 0 := by
      rw [← hs, hz]
      simp [SymPlGH.Decision.Spaces.Pair.ract]
    unfold WordNatural
    rw [hf0]
    simp
  · have h0 : h ≠ 0 := by
      rintro rfl
      exact hz (hρ.symm.trans Limits.zero_comp)
    exact Pd.anchorRule_of_density E dens hf e h0 hg hh

/-! ### The symmetry of the lift crossings -/

/-- **(Section 15) on the lifts** from the agreement of each crossing with the inverse of the opposite
crossing, the latter being unitary. -/
theorem liftSymm_of_agree {D : ChainData d act} {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S]
    (real : ∀ b, ProbeRealization D (S b)) {Ξ : Type} {side : Ξ → Pk} (X : ∀ x, TotalZeroLift (S (side x)))
    (agree : ∀ x y, liftCross real X x y = d.adjoint (liftCross real X y x))
    (unitary : ∀ x y, d.adjoint (liftCross real X y x) ≫ liftCross real X y x = 𝟙 _) :
    LiftSymm real X := fun x y => by
  rw [agree x y]
  exact unitary x y

end SymPlGH.Evaluation.Odd.Detectors
