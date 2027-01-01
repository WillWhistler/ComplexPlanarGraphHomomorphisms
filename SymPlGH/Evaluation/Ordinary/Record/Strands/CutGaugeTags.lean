module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.CutCupGauge

/-!
# The tags in the gauge matched by the cups

See Lemma 17.27 and Lemma 17.16. Let the tags of the letters
be complete families of orthogonal projections (`TagFamilies`), the identity on every letter but `A` and of rank at
most one on `A`. In the gauge on the letters in which every cup is a matching (`exists_cutGauge`) every coordinate
carries a tag: on `A` its tag in the gauge, on another letter its only tag (`cutFam`). The coordinates of the other
letters are numbered (`cutMult`), and the partner tags of `A` are the involution of its tags (`cutIota`). These are
gauge data of the tags (`GaugeTags`); the cup of `A` is the matching of the partner tags, every coordinate of `A` has a
partner, the typed `X` are matched by one bijection keeping the numbering and the cups of the lines have the entry one
(`exists_cutGaugeTags`), as the frames at the cut need (`cut_hcupM`, `cut_hspDual`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs
open Matrix SymPlGH.Evaluation.Odd.Overlap.ShiftClock
open scoped Matrix BigOperators

section CutTags

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {N : ℕ} {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp}
  (ρ : CompiledRoles T N W) {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {R : RegularFibre F J₀} (σ' : Fin T.letters → ι) {Gy : Option ι → Type}

open Classical in
/-- **The tags of the coordinates at the cut**: on `A` its tag `famA`, on another letter the tag `dflt`. -/
def cutFam (famA : ∀ l m : J₀, R.Idx (.letter (someL σ' (ρ.letter .even))) l m → Gy (someL σ' (ρ.letter .even)))
    (dflt : ∀ y (l l' : J₀), R.Idx (.letter y) l l' → Gy y) : ∀ y (l l' : J₀), R.Idx (.letter y) l l' → Gy y :=
  fun y => if h : y = someL σ' (ρ.letter .even) then by subst h; exact famA else dflt y

/-- The gauge family at the strand letter is `famA`. -/
theorem cutFam_A (famA : ∀ l m : J₀, R.Idx (.letter (someL σ' (ρ.letter .even))) l m → Gy (someL σ' (ρ.letter .even)))
    (dflt : ∀ y (l l' : J₀), R.Idx (.letter y) l l' → Gy y) :
    cutFam ρ σ' famA dflt (someL σ' (ρ.letter .even)) = famA := by
  unfold cutFam
  exact dite_eq_left rfl

/-- The gauge family at a letter other than the strand is the default. -/
theorem cutFam_ne (famA : ∀ l m : J₀, R.Idx (.letter (someL σ' (ρ.letter .even))) l m → Gy (someL σ' (ρ.letter .even)))
    (dflt : ∀ y (l l' : J₀), R.Idx (.letter y) l l' → Gy y) {y : Option ι} (hy : y ≠ someL σ' (ρ.letter .even)) :
    cutFam ρ σ' famA dflt y = dflt y := by
  unfold cutFam
  exact dite_eq_right hy

open Classical in
/-- **The partner tags at the cut**: the involution `ιg` of the tags of `A`, the identity on the other letters. -/
def cutIota (ιg : Gy (someL σ' (ρ.letter .even)) → Gy (someL σ' (ρ.letter .even))) : ∀ y, Gy y → Gy y :=
  fun y => if h : y = someL σ' (ρ.letter .even) then by subst h; exact ιg else id

/-- The gauge involution at the strand letter is `ιg`. -/
theorem cutIota_A (ιg : Gy (someL σ' (ρ.letter .even)) → Gy (someL σ' (ρ.letter .even))) :
    cutIota ρ σ' ιg (someL σ' (ρ.letter .even)) = ιg := by
  unfold cutIota
  exact dite_eq_left rfl

end CutTags

section Gauge

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} [NeZero N] {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W)
  {d : ℕ} (tagTr : Fin d → G)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀]
  (lineR : LineLetter N → Equiv.Perm J₀) (trXL : Bool → J₀ → J₀ → G)
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {R : RegularFibre F J₀} (P : PlainPalette R line neutral evenSort reader) (σ' : Fin T.letters → ι)
  (B : LetterBends ρ F σ')
  {Gy : Option ι → Type} [∀ y, Fintype (Gy y)] [∀ y, DecidableEq (Gy y)]
  (Tf : ∀ y, Gy y → ∀ a b, Matrix (R.Idx (.letter y) a b) (R.Idx (.letter y) a b) ℂ)
  {M : Option ι → ℕ} (grOf : ∀ y, Gy y → G) (tagged : Option ι → Prop)
  (tagIx : ∀ x : Fin T.letters, Fin d → Gy (someL σ' x))

omit [DecidableEq G] [NeZero N] in
/-- A letter with a coordinate at a pair of labels has a tag, the tags summing to the identity. -/
theorem nonempty_tag (TF : TagFamilies R Gy Tf M grOf tagged) (y : Option ι) (l l' : J₀) (i : R.Idx (.letter y) l l') :
    Nonempty (Gy y) := by
  by_contra h
  rw [not_nonempty_iff] at h
  have e := congrFun (congrFun (TF.sum y l l') i) i
  rw [Finset.univ_eq_empty, Finset.sum_empty, Matrix.zero_apply, Matrix.one_apply_eq] at e
  exact zero_ne_one e

end Gauge

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
