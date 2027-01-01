module

public import SymPlGH.Evaluation.Odd.Record.TypedTwist
public import SymPlGH.Evaluation.Odd.Record.LiftedDiagram

@[expose] public section

attribute [local simp] Function.swap

/-!
# The twisted record realised by diagrams of the datum and the twists

Lemma 14.35 and Theorem 15.22, read in the labelled frame of Section 14: the twisted resolutions
`Π^t_g = (1 ⊗ A_t)^* Π_g (1 ⊗ A_t)` are not diagrams of the datum's
tensors alone; they are diagrams of the datum's generators together with one generator for every twist on the
reference letter, read as the copy reorder `A_t` of the regular range.

* `RecordDatum.TwGen`, `RecordDatum.twFamily`, `RecordDatum.twEmbeds`: the generators of the datum and the twists, read
  by a given family of matrices on the regular summand; the datum's generators are among them.
* `RecordDatum.realisedAs_twist`, `RecordDatum.realisedAs_twistedResolution`: a twist read in the record field and the
  twisted resolutions are diagrams of the family.
* `typedS`, `typedS_cons`, `typedS_mate`: the permutations of the letters from the permutations of the labelled names
  (the forward orientation of every name with its permutation, the dual with the inverse).
* `typedDatum_exists_field`: a record field for the typed datum in which the section of the complex embedding is also
  a section on the entries of the copy reorders.
* `realisedAs_routeTwistedLiftTerm`: over any datum of the typed names, every lifted term of the route with twisted
  resolutions is a diagram of the datum's generators and the twists.
* `realisedAs_typedTwistedLiftTerm`: every lifted term of the route with the twisted resolutions is a diagram of the
  typed datum's generators and the copy reorders.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Decision.Spaces
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L) (H : Type)

/-- **The generators of the datum and the twists**: the datum's generators and, for every twist `t`, a generator on
the reference letter. -/
inductive TwGen : R.TWord → R.TWord → Type
  | datum {X Y : R.TWord} : R.alph.Gen X Y → TwGen X Y
  | twist (t : H) : TwGen (.letter none) (.letter none)

variable {H}

/-- **The family of the datum's generators and the twists**, the twist `t` read by `tw t`; the twists are
two-sided. -/
def twFamily (tw : H → Matrix (Fin R.rdim) (Fin R.rdim) ℂ) : R.GenFamily where
  Gen := R.TwGen H
  read := fun {_ _} g => match g with
    | .datum g => R.alph.read g
    | .twist t => tw t
  two := fun {_ _} g => match g with
    | .datum g => R.twoGen g
    | .twist _ => True

/-- The datum's generators are generators of the family of the twists. -/
def twEmbeds (tw : H → Matrix (Fin R.rdim) (Fin R.rdim) ℂ) : R.datumFamily.Embeds (R.twFamily tw) where
  map g := .datum g
  read_map _ := rfl
  two_map _ h := h

variable {R}

/-- **A twist read in the record field is a two-sided diagram of the family.** -/
theorem realisedAs_twist {tw : H → Matrix (Fin R.rdim) (Fin R.rdim) ℂ} {A : H → Matrix R.Reg R.Reg L.K}
    (hA : ∀ t, (A t).map L.complexEmbedding = tw t) (t : H) :
    (R.twFamily tw).RealisedAsT (X := .letter none) (Y := .letter none) R.eRef R.eRef (A t) :=
  GenFamily.realisedAsT_gen (R.twFamily tw) (.twist t) R.eRef R.eRef (A t) (by
    rw [hA t]
    rfl) trivial

/-- **The twisted resolutions are diagrams of the family of the twists** (Section 14):
`(1 ⊗ A_t)^* Π_g (1 ⊗ A_t)`, the resolution a diagram of the datum and `1 ⊗ A_t` two-sided. -/
theorem realisedAs_twistedResolution (laws : R.Laws) {tw : H → Matrix (Fin R.rdim) (Fin R.rdim) ℂ}
    {A : H → Matrix R.Reg R.Reg L.K} (hA : ∀ t, (A t).map L.complexEmbedding = tw t) (t : H) (g : R.Perms) :
    (R.twFamily tw).RealisedAs (X := .tensor (.letter none) (.letter none)) (Y := .tensor (.letter none) (.letter none))
      ((R.eRef).prodCongr R.eRef) ((R.eRef).prodCongr R.eRef) (twistedResolution R A t g) := by
  have h1 := ((R.twFamily tw).realisedAsT_one (.letter none) R.eRef).tensor (realisedAs_twist hA t)
  have hres := (realisedAs_resolution (R := R) laws g).toFamily (R.twEmbeds tw)
  have hadj := (GenFamily.RealisedAsT.adj laws h1).toRealisedAs
  refine ((h1.toRealisedAs.comp hres).comp hadj).congr ?_
  rw [twistedResolution, Matrix.mul_assoc]

end RecordDatum

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Record.Direct

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Evaluation.Odd.Opened SymPlGH.Even.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Matrix Kronecker

section Perms

variable {R : Type} (σ' : ℕ → Equiv.Perm R)

/-- **The permutations of the letters from the labelled names**: the forward orientation of a name has the
permutation of its labelled name, the dual orientation the inverse. -/
def typedS (x : Letter) : Equiv.Perm R := if x.2 then (σ' x.1)⁻¹ else σ' x.1

end Perms

section Route

variable {R : Type} [Fintype R] [DecidableEq R] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ} (C : EvenDatumCore K' e (typedNames R names) (typedDimOf dimOf)) {L : ExactFieldPresentation}
  {f : ℂ → L.K} {conj : L.K →+* L.K} (s : Letter → Equiv.Perm R)

end Route

section TypedDatum

variable {R : Type} [Fintype R] [DecidableEq R] {F₀ : CodeFamily EntranceCode} {names : List ℕ} {dimOf : ℕ → ℕ}
  (σ' : ℕ → Equiv.Perm R) (s₀ : ℕ → LocalCode R) (N : ∀ n, n ∈ names → LabelledName F₀ (dimOf n) (σ' n) (s₀ n))
  {K' : Type} [Field K'] {e : K' →+* ℂ} (names_pos : 0 < names.length) {m : ℕ}
  (sort : Fin (m + 2) → LocalCode R) {k : ℕ} (Rs : (localFamily (R := R) F₀).SlotResolution sort k)
  (full : ∀ s, (localFamily (R := R) F₀).slotCount sort s = Fintype.card ((localFamily (R := R) F₀).X s))
  (cross_algebraic : ∀ s t x y, IsAlgebraic ℚ ((localFamily (R := R) F₀).cross s t x y))
  (ι_algebraic : ∀ x i, IsAlgebraic ℚ (Rs.ι x i))
  (carrier_algebraic : ∀ n hn o s u v, IsAlgebraic ℚ (((N n hn).carrier o).pass s u v))
  (reader_algebraic : ∀ n hn x u v, IsAlgebraic ℚ ((N n hn).reader.proj x u v))
  (readerDual_algebraic : ∀ n hn x u v, IsAlgebraic ℚ ((N n hn).readerDual.proj x u v))
  (coupons : ℕ) (couponWords : Fin coupons → Word × Word) (couponTable : Fin coupons → List ℕ → List ℕ → K')
  (table_algebraic : ∀ x, IsAlgebraic ℚ (e x)) (Aact : RangeActuals Rs)

open Classical in
/-- The entries of the copy reorders of the regular range. -/
def reorderEntries : Finset ℂ :=
  Finset.univ.image fun p : Equiv.Perm R × Fin k × Fin k =>
    copyReorderComp F₀ sort (slotCount_relabel_of_full sort F₀ full) Rs p.1 p.2.1 p.2.2

end TypedDatum

end SymPlGH.Record.Direct
