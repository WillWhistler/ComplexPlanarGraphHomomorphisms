module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.CupKron
public import SymPlGH.Evaluation.Ordinary.Record.Strands.CupGaugeA

@[expose] public section

attribute [local simp] Function.swap

/-!
# A gauge of the letters matched by their cups

See Lemma 17.27. The letters of the compiled record are `A`, which is self-dual, the typed `X` and its dual,
and the lines and their duals. Call the dual `X` and the dual lines the letters on the reversed side
(`IsDualSide`). A gauge on the letters (`cutGaugeT` on the letters of the tables, `cutGaugeP` on the palette) is:

* on `A`, bases diagonalizing the tags and matched by the cup of `A` (`exists_cupGaugeA`);
* on a letter on the reversed side, the partner basis across its own cup (`partnerGauge`), the coordinates numbered
  alike on both sides of the cup;
* the identity on the other letters.

When the cups are unitary and the cap of every letter is the adjoint of its cup, the cup of every letter is in the
gauge the matching of a bijection of the coordinates (`exists_cutLetterGauge`): on `A` the matching of the
coordinates whose tags correspond under the involution of the tags, on a letter on the reversed side the matching of
the numbering, and on the other letters the matching carried to them through the cup of the dual letter
(`dualCup_mul`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary Strand LabelProp CodeLegs
open Matrix SymPlGH.OrderedCoordinateMatrix SymPlGH.Evaluation.Odd.Overlap.ShiftClock
open scoped Matrix BigOperators

namespace Ribbon

/-- **The letters on the reversed side**: the dual typed `X` and the dual lines. -/
def IsDualSide {N : ℕ} : CompiledLetter N → Bool
  | .even => false
  | .odd b => b
  | .line _ b => b

/-- For a letter other than the strand, its dual is on the dual side exactly when the letter is
    not. -/
theorem isDualSide_dualL {N : ℕ} [NeZero N] (x : CompiledLetter N) (hx : x ≠ .even) :
    IsDualSide (CompiledLetter.dualL x) = !IsDualSide x := by
  cases x with
  | even => exact absurd rfl hx
  | odd b => rfl
  | line r b => rfl

section Gauge

variable {N : ℕ} [NeZero N] {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables L} (ρ : CompiledRoles T N W)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {R : RegularFibre F J₀} (σ' : Fin T.letters → ι)

open Classical in
/-- **The gauge on the letters of the tables**: `VA` on `A`, `VO y` on a letter `y` on the reversed side, the identity
elsewhere. -/
def cutGaugeT
    (VA : ∀ l m : J₀, Matrix (R.Idx (.letter (someL σ' (ρ.letter .even))) l m)
      (R.Idx (.letter (someL σ' (ρ.letter .even))) l m) ℂ)
    (VO : ∀ (y : CompiledLetter N) (l m : J₀), Matrix (R.Idx (.letter (someL σ' (ρ.letter y))) l m)
      (R.Idx (.letter (someL σ' (ρ.letter y))) l m) ℂ)
    (u : Fin T.letters) (l m : J₀) : Matrix (R.Idx (.letter (someL σ' u)) l m) (R.Idx (.letter (someL σ' u)) l m) ℂ :=
  if hA : ρ.letter .even = u then hA ▸ VA l m
  else if hD : ∃ y, IsDualSide y = true ∧ ρ.letter y = u then hD.choose_spec.2 ▸ VO hD.choose l m
  else 1

open Classical in
/-- **The gauge on the palette**: the gauge of the letter of the tables of a palette letter, the identity elsewhere. -/
def cutGaugeP (V' : ∀ (u : Fin T.letters) (l m : J₀), Matrix (R.Idx (.letter (someL σ' u)) l m)
      (R.Idx (.letter (someL σ' u)) l m) ℂ)
    (y : Option ι) (l m : J₀) : Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ :=
  if h : ∃ u, someL σ' u = y then h.choose_spec ▸ V' h.choose l m else 1

variable {σ'}

omit [NeZero N] in
/-- The partner gauge at the letter `someL σ' u` is `V' u`. -/
theorem cutGaugeP_someL (hσ : Function.Injective σ')
    (V' : ∀ (u : Fin T.letters) (l m : J₀), Matrix (R.Idx (.letter (someL σ' u)) l m)
      (R.Idx (.letter (someL σ' u)) l m) ℂ) (u : Fin T.letters) :
    cutGaugeP σ' V' (someL σ' u) = V' u := by
  funext l m
  simp only [cutGaugeP]
  rw [dite_eq_left ⟨u, rfl⟩]
  have key : ∀ u' (e : someL σ' u' = someL σ' u), (e ▸ V' u' l m : Matrix (R.Idx (.letter (someL σ' u)) l m)
      (R.Idx (.letter (someL σ' u)) l m) ℂ) = V' u l m := fun u' e => by
    obtain rfl : u' = u := hσ (Option.some.inj e)
    rfl
  exact key _ _

omit [NeZero N] in
/-- The cup gauge at the strand letter is `VA`. -/
theorem cutGaugeT_even
    (VA : ∀ l m : J₀, Matrix (R.Idx (.letter (someL σ' (ρ.letter .even))) l m)
      (R.Idx (.letter (someL σ' (ρ.letter .even))) l m) ℂ)
    (VO : ∀ (y : CompiledLetter N) (l m : J₀), Matrix (R.Idx (.letter (someL σ' (ρ.letter y))) l m)
      (R.Idx (.letter (someL σ' (ρ.letter y))) l m) ℂ) :
    cutGaugeT ρ σ' VA VO (ρ.letter .even) = VA := by
  funext l m
  simp only [cutGaugeT]
  exact dite_eq_left trivial

omit [NeZero N] in
/-- The cup gauge at a dual-side letter `y` is `VO y`. -/
theorem cutGaugeT_dual
    (VA : ∀ l m : J₀, Matrix (R.Idx (.letter (someL σ' (ρ.letter .even))) l m)
      (R.Idx (.letter (someL σ' (ρ.letter .even))) l m) ℂ)
    (VO : ∀ (y : CompiledLetter N) (l m : J₀), Matrix (R.Idx (.letter (someL σ' (ρ.letter y))) l m)
      (R.Idx (.letter (someL σ' (ρ.letter y))) l m) ℂ) (y : CompiledLetter N) (hy : IsDualSide y = true) :
    cutGaugeT ρ σ' VA VO (ρ.letter y) = VO y := by
  funext l m
  simp only [cutGaugeT]
  have hA : ¬ ρ.letter .even = ρ.letter y := fun e => by
    have := ρ.letter_injective e
    subst this
    exact absurd hy (by simp [IsDualSide])
  rw [dite_eq_right hA, dite_eq_left ⟨y, hy, rfl⟩]
  have key : ∀ y' (e : ρ.letter y' = ρ.letter y), (e ▸ VO y' l m : Matrix (R.Idx (.letter (someL σ' (ρ.letter y))) l m)
      (R.Idx (.letter (someL σ' (ρ.letter y))) l m) ℂ) = VO y l m := fun y' e => by
    obtain rfl : y' = y := ρ.letter_injective e
    rfl
  exact key _ _

omit [NeZero N] in
/-- The cup gauge at a free letter is the identity. -/
theorem cutGaugeT_free
    (VA : ∀ l m : J₀, Matrix (R.Idx (.letter (someL σ' (ρ.letter .even))) l m)
      (R.Idx (.letter (someL σ' (ρ.letter .even))) l m) ℂ)
    (VO : ∀ (y : CompiledLetter N) (l m : J₀), Matrix (R.Idx (.letter (someL σ' (ρ.letter y))) l m)
      (R.Idx (.letter (someL σ' (ρ.letter y))) l m) ℂ) (z : CompiledLetter N) (hz0 : z ≠ .even)
    (hz : IsDualSide z = false) (l m : J₀) :
    cutGaugeT ρ σ' VA VO (ρ.letter z) l m = 1 := by
  simp only [cutGaugeT]
  have hA : ¬ ρ.letter .even = ρ.letter z := fun e => hz0 (ρ.letter_injective e).symm
  have hD : ¬ ∃ y, IsDualSide y = true ∧ ρ.letter y = ρ.letter z := fun ⟨y, hy, e⟩ => by
    have := ρ.letter_injective e
    subst this
    rw [hz] at hy
    exact Bool.false_ne_true hy
  rw [dite_eq_right hA, dite_eq_right hD]

omit [NeZero N] in
/-- The cup gauges are unitary. -/
theorem cutGaugeT_unitary
    (VA : ∀ l m : J₀, Matrix (R.Idx (.letter (someL σ' (ρ.letter .even))) l m)
      (R.Idx (.letter (someL σ' (ρ.letter .even))) l m) ℂ)
    (VO : ∀ (y : CompiledLetter N) (l m : J₀), Matrix (R.Idx (.letter (someL σ' (ρ.letter y))) l m)
      (R.Idx (.letter (someL σ' (ρ.letter y))) l m) ℂ)
    (hVA : ∀ l m, (VA l m)ᴴ * VA l m = 1 ∧ VA l m * (VA l m)ᴴ = 1)
    (hVO : ∀ y l m, (VO y l m)ᴴ * VO y l m = 1 ∧ VO y l m * (VO y l m)ᴴ = 1) (u : Fin T.letters) (l m : J₀) :
    (cutGaugeT ρ σ' VA VO u l m)ᴴ * cutGaugeT ρ σ' VA VO u l m = 1 ∧
      cutGaugeT ρ σ' VA VO u l m * (cutGaugeT ρ σ' VA VO u l m)ᴴ = 1 := by
  have key : ∀ y (u : Fin T.letters) (e : ρ.letter y = u),
      ((e ▸ VO y l m : Matrix (R.Idx (.letter (someL σ' u)) l m) (R.Idx (.letter (someL σ' u)) l m) ℂ))ᴴ *
        (e ▸ VO y l m) = 1 ∧
      (e ▸ VO y l m : Matrix (R.Idx (.letter (someL σ' u)) l m) (R.Idx (.letter (someL σ' u)) l m) ℂ) *
        (e ▸ VO y l m)ᴴ = 1 := fun y u e => by
    subst e
    exact hVO y l m
  simp only [cutGaugeT]
  split_ifs with hA hD
  · subst hA
    exact hVA l m
  · exact key _ _ _
  · simp

omit [NeZero N] in
/-- The cup gauges have algebraic entries. -/
theorem cutGaugeT_alg
    (VA : ∀ l m : J₀, Matrix (R.Idx (.letter (someL σ' (ρ.letter .even))) l m)
      (R.Idx (.letter (someL σ' (ρ.letter .even))) l m) ℂ)
    (VO : ∀ (y : CompiledLetter N) (l m : J₀), Matrix (R.Idx (.letter (someL σ' (ρ.letter y))) l m)
      (R.Idx (.letter (someL σ' (ρ.letter y))) l m) ℂ)
    (hVA : ∀ l m i j, VA l m i j ∈ algNum) (hVO : ∀ y l m i j, VO y l m i j ∈ algNum) (u : Fin T.letters)
    (l m : J₀) (i j : R.Idx (.letter (someL σ' u)) l m) : cutGaugeT ρ σ' VA VO u l m i j ∈ algNum := by
  have key : ∀ y (u : Fin T.letters) (e : ρ.letter y = u) (i j : R.Idx (.letter (someL σ' u)) l m),
      (e ▸ VO y l m : Matrix (R.Idx (.letter (someL σ' u)) l m) (R.Idx (.letter (someL σ' u)) l m) ℂ) i j ∈
        algNum := fun y u e => by
    subst e
    exact hVO y l m
  simp only [cutGaugeT]
  split_ifs with hA hD
  · subst hA
    exact hVA l m i j
  · exact key _ _ _ i j
  · rw [Matrix.one_apply]
    split_ifs
    · exact one_mem _
    · exact zero_mem _

omit [NeZero N] in
/-- The partner gauges are unitary. -/
theorem cutGaugeP_unitary
    (V' : ∀ (u : Fin T.letters) (l m : J₀), Matrix (R.Idx (.letter (someL σ' u)) l m)
      (R.Idx (.letter (someL σ' u)) l m) ℂ)
    (hV' : ∀ u l m, (V' u l m)ᴴ * V' u l m = 1 ∧ V' u l m * (V' u l m)ᴴ = 1) (y : Option ι) (l m : J₀) :
    (cutGaugeP σ' V' y l m)ᴴ * cutGaugeP σ' V' y l m = 1 ∧ cutGaugeP σ' V' y l m * (cutGaugeP σ' V' y l m)ᴴ = 1 := by
  have key : ∀ u (y : Option ι) (e : someL σ' u = y),
      ((e ▸ V' u l m : Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ))ᴴ * (e ▸ V' u l m) = 1 ∧
      (e ▸ V' u l m : Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ) * (e ▸ V' u l m)ᴴ = 1 :=
    fun u y e => by
      subst e
      exact hV' u l m
  simp only [cutGaugeP]
  split_ifs with h
  · exact key _ _ _
  · simp

omit [NeZero N] in
/-- The partner gauges have algebraic entries. -/
theorem cutGaugeP_alg
    (V' : ∀ (u : Fin T.letters) (l m : J₀), Matrix (R.Idx (.letter (someL σ' u)) l m)
      (R.Idx (.letter (someL σ' u)) l m) ℂ)
    (hV' : ∀ u l m i j, V' u l m i j ∈ algNum) (y : Option ι) (l m : J₀) (i j : R.Idx (.letter y) l m) :
    cutGaugeP σ' V' y l m i j ∈ algNum := by
  have key : ∀ u (y : Option ι) (e : someL σ' u = y) (i j : R.Idx (.letter y) l m),
      (e ▸ V' u l m : Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ) i j ∈ algNum := fun u y e => by
    subst e
    exact hV' u l m
  simp only [cutGaugeP]
  split_ifs with h
  · exact key _ _ _ i j
  · rw [Matrix.one_apply]
    split_ifs
    · exact one_mem _
    · exact zero_mem _

end Gauge

section Letters

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {N : ℕ} [NeZero N] {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables L} (ρ : CompiledRoles T N W)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {R : RegularFibre F J₀} (P : PlainPalette R line neutral evenSort reader) {σ' : Fin T.letters → ι}
  (B : LetterBends ρ F σ')

/-- **A gauge of the letters in which every cup is a matching** (Lemma 17.27): when the cups of the letters are unitary
(`hC1`), the cap of every letter is the adjoint of its cup (`hC2`), and the tags of `A` form complete families of
orthogonal projections of rank at most one carried by the cup of `A` to the transposed tags through an involution
(`hC3`), all with algebraic entries, there is an algebraic gauge on the letters such that

* on `A` it diagonalizes the tags with injective indices `famA`, and the cup of `A` is the matching of the coordinates
  whose tags correspond under the involution;
* the cup of a letter on the reversed side is the matching of a bijection `πO` keeping the numbering of the
  coordinates;
* the cup of any other letter is the matching of the bijection of the dual letter, carried through the identification
  of the double dual. -/
theorem exists_cutLetterGauge (hσ : Function.Injective σ')
    {G' : Type} [Fintype G'] [DecidableEq G']
    (TA : G' → ∀ l m : J₀, Matrix (R.Idx (.letter (someL σ' (ρ.letter .even))) l m)
      (R.Idx (.letter (someL σ' (ρ.letter .even))) l m) ℂ)
    (hH : ∀ g l m, (TA g l m)ᴴ = TA g l m) (hidem : ∀ g l m, TA g l m * TA g l m = TA g l m)
    (horth : ∀ g h l m, g ≠ h → TA g l m * TA h l m = 0) (hsum : ∀ l m, ∑ g, TA g l m = 1)
    (hrank : ∀ g l m, (TA g l m).rank ≤ 1) (halg : ∀ g l m i j, TA g l m i j ∈ algNum)
    (ιg : G' → G') (hιg : Function.Involutive ιg)
    (hC1 : ∀ x l m, (cupKB ρ P.fibre σ' B x l m)ᴴ * cupKB ρ P.fibre σ' B x l m = 1 ∧
      cupKB ρ P.fibre σ' B x l m * (cupKB ρ P.fibre σ' B x l m)ᴴ = 1)
    (hC2 : ∀ x l m, capKB ρ P.fibre σ' B x m l = (cupKB ρ P.fibre σ' B x l m)ᴴ)
    (hC3 : ∀ g l m, TA g l m * cupKBA ρ P.fibre σ' B l m = cupKBA ρ P.fibre σ' B l m * (TA (ιg g) m l)ᵀ)
    (hCalg : ∀ x l m i j, cupKB ρ P.fibre σ' B x l m i j ∈ algNum) :
    ∃ (V : ∀ (y : Option ι) (l m : J₀), Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ)
      (famA : ∀ l m : J₀, R.Idx (.letter (someL σ' (ρ.letter .even))) l m → G')
      (πO : ∀ (y : CompiledLetter N) (l m : J₀), R.Idx (.letter (someL σ' (ρ.letter y))) l m ≃
        R.Idx (.letter (someL σ' (ρ.letter (CompiledLetter.dualL y)))) m l),
      (∀ y l m, (V y l m)ᴴ * V y l m = 1 ∧ V y l m * (V y l m)ᴴ = 1) ∧
      (∀ y l m i j, V y l m i j ∈ algNum) ∧
      (∀ g l m, V (someL σ' (ρ.letter .even)) l m * TA g l m * (V (someL σ' (ρ.letter .even)) l m)ᴴ =
        diagonal fun i => if famA l m i = g then 1 else 0) ∧
      (∀ l m, Function.Injective (famA l m)) ∧
      (∀ l m i' i, (V (someL σ' (ρ.letter .even)) l m * cupKBA ρ P.fibre σ' B l m *
        (V (someL σ' (ρ.letter .even)) m l)ᵀ) i' i = if famA l m i' = ιg (famA m l i) then 1 else 0) ∧
      (∀ y l m i, (Fintype.equivFin _ (πO y l m i) : ℕ) = Fintype.equivFin _ i) ∧
      (∀ y, IsDualSide y = true → ∀ l m, V (someL σ' (ρ.letter (CompiledLetter.dualL y))) m l *
        cupKB ρ P.fibre σ' B y m l * (V (someL σ' (ρ.letter y)) l m)ᵀ = (matchMat (πO y l m).symm)ᵀ) ∧
      (∀ z, z ≠ .even → IsDualSide z = false → ∀ l m, V (someL σ' (ρ.letter (CompiledLetter.dualL z))) l m *
        cupKB ρ P.fibre σ' B z l m * (V (someL σ' (ρ.letter z)) m l)ᵀ =
          matchMat ((letterCast P.fibre σ' (congrArg ρ.letter (CompiledLetter.dualL_dualL z)) m l).symm.trans
            (πO (CompiledLetter.dualL z) l m).symm)) := by
  classical
  have hsym : ∀ l m, cupKBA ρ P.fibre σ' B m l = (cupKBA ρ P.fibre σ' B l m)ᵀ := fun l m => by
    ext j i'
    exact cupKB_dual_of_cap ρ P.fibre σ' B .even l m (hC2 .even l m) j i'
  obtain ⟨VA, famA, hVAu, hVAd, hVAc, hVAa, hVAi⟩ :=
    exists_cupGaugeA (X := fun l m => R.Idx (.letter (someL σ' (ρ.letter .even))) l m) TA hH hidem horth hsum
      hrank halg (fun l m => cupKBA ρ P.fibre σ' B l m) (fun l m => hC1 .even l m) hsym ιg hιg hC3
      (fun l m => hCalg .even l m)
  have hcard : ∀ (y : CompiledLetter N) (l m : J₀), Fintype.card (R.Idx (.letter (someL σ' (ρ.letter y))) l m) =
      Fintype.card (R.Idx (.letter (someL σ' (ρ.letter (CompiledLetter.dualL y)))) m l) := fun y l m =>
    card_eq_of_unitary (cupKB ρ P.fibre σ' B y m l) (hC1 y m l).1 (hC1 y m l).2
  let πO : ∀ (y : CompiledLetter N) (l m : J₀), R.Idx (.letter (someL σ' (ρ.letter y))) l m ≃
      R.Idx (.letter (someL σ' (ρ.letter (CompiledLetter.dualL y)))) m l := fun y l m =>
    (Fintype.equivFin _).trans ((finCongr (hcard y l m)).trans (Fintype.equivFin _).symm)
  let VO : ∀ (y : CompiledLetter N) (l m : J₀), Matrix (R.Idx (.letter (someL σ' (ρ.letter y))) l m)
      (R.Idx (.letter (someL σ' (ρ.letter y))) l m) ℂ := fun y l m =>
    partnerGauge (πO y l m).symm 1 (cupKB ρ P.fibre σ' B y m l)ᵀ
  have hVOu : ∀ y l m, (VO y l m)ᴴ * VO y l m = 1 ∧ VO y l m * (VO y l m)ᴴ = 1 := fun y l m =>
    partnerGauge_unitary (πO y l m).symm 1 _ (by simp) (transpose_unitary _ (hC1 y m l))
  have hVOa : ∀ y l m i j, VO y l m i j ∈ algNum := fun y l m i j =>
    partnerGauge_alg (πO y l m).symm 1 _ (fun i j => by rw [Matrix.one_apply]; split_ifs <;> simp)
      (fun i j => hCalg y m l j i) i j
  let V' := cutGaugeT ρ σ' VA VO
  let V := cutGaugeP σ' V'
  have hV : ∀ u, V (someL σ' u) = V' u := cutGaugeP_someL hσ V'
  have hVA : V (someL σ' (ρ.letter .even)) = VA := by rw [hV]; exact cutGaugeT_even ρ VA VO
  have hVD : ∀ y, IsDualSide y = true → V (someL σ' (ρ.letter y)) = VO y := fun y hy => by
    rw [hV]; exact cutGaugeT_dual ρ VA VO y hy
  have hVF : ∀ z, z ≠ .even → IsDualSide z = false → ∀ l m, V (someL σ' (ρ.letter z)) l m = 1 := fun z hz0 hz l m => by
    rw [hV]; exact cutGaugeT_free ρ VA VO z hz0 hz l m
  refine ⟨V, famA, πO, fun y l m => cutGaugeP_unitary V' (cutGaugeT_unitary ρ VA VO hVAu hVOu) y l m,
    fun y l m i j => cutGaugeP_alg V' (cutGaugeT_alg ρ VA VO hVAa hVOa) y l m i j,
    fun g l m => by rw [hVA]; exact hVAd g l m, hVAi, fun l m i' i => by rw [hVA]; exact hVAc l m i' i,
    fun y l m i => ?_, fun y hy l m => ?_, fun z hz0 hz l m => ?_⟩
  · simp only [πO, Equiv.trans_apply, Equiv.apply_symm_apply, finCongr_apply, Fin.val_cast]
  · have hy0 : y ≠ .even := fun e => by subst e; simp [IsDualSide] at hy
    have hdy0 : CompiledLetter.dualL y ≠ .even := fun e => by
      apply hy0
      rw [← CompiledLetter.dualL_dualL y, e]
      rfl
    have hdy : IsDualSide (CompiledLetter.dualL y) = false := by rw [isDualSide_dualL y hy0, hy]; rfl
    rw [hVF _ hdy0 hdy m l, hVD y hy, Matrix.one_mul]
    have h := partnerGauge_cup (πO y l m).symm 1 (cupKB ρ P.fibre σ' B y m l)ᵀ (by simp)
      (transpose_unitary _ (hC1 y m l)).1
    have h' := congrArg Matrix.transpose h
    simp only [transpose_mul, transpose_transpose, transpose_one, Matrix.one_mul] at h'
    exact h'
  · have hdz : IsDualSide (CompiledLetter.dualL z) = true := by rw [isDualSide_dualL z hz0, hz]; rfl
    rw [hVF z hz0 hz m l, transpose_one, Matrix.mul_one, hVD _ hdz]
    show partnerGauge (πO (CompiledLetter.dualL z) l m).symm 1 (cupKB ρ P.fibre σ' B (CompiledLetter.dualL z) m l)ᵀ *
      cupKB ρ P.fibre σ' B z l m = _
    simp only [partnerGauge]
    have e1 : ((cupKB ρ P.fibre σ' B (CompiledLetter.dualL z) m l)ᵀ)ᴴ =
        (cupKB ρ P.fibre σ' B (CompiledLetter.dualL z) m l).map star := by ext i j; simp
    rw [e1, Matrix.map_one _ (star_zero ℂ) (star_one ℂ), Matrix.mul_one, Matrix.mul_assoc,
      dualCup_mul ρ P.fibre σ' B z l m (hC1 z l m).1 (hC2 z l m), matchMat_mul]

/-- **A gauge of the letters in which every cup is a matching, letter by letter** (`exists_cutLetterGauge`, the letters
written out): on `A` the matching of the coordinates whose tags correspond under the involution; on a typed `X` and
its dual the matchings of one bijection `πX` keeping the numbering; on a line, which has at most one coordinate at its
labels, the entry one. -/
theorem exists_cutGauge (hσ : Function.Injective σ')
    {G' : Type} [Fintype G'] [DecidableEq G']
    (TA : G' → ∀ l m : J₀, Matrix (R.Idx (.letter (someL σ' (ρ.letter .even))) l m)
      (R.Idx (.letter (someL σ' (ρ.letter .even))) l m) ℂ)
    (hH : ∀ g l m, (TA g l m)ᴴ = TA g l m) (hidem : ∀ g l m, TA g l m * TA g l m = TA g l m)
    (horth : ∀ g h l m, g ≠ h → TA g l m * TA h l m = 0) (hsum : ∀ l m, ∑ g, TA g l m = 1)
    (hrank : ∀ g l m, (TA g l m).rank ≤ 1) (halg : ∀ g l m i j, TA g l m i j ∈ algNum)
    (ιg : G' → G') (hιg : Function.Involutive ιg)
    (hC1 : ∀ x l m, (cupKB ρ P.fibre σ' B x l m)ᴴ * cupKB ρ P.fibre σ' B x l m = 1 ∧
      cupKB ρ P.fibre σ' B x l m * (cupKB ρ P.fibre σ' B x l m)ᴴ = 1)
    (hC2 : ∀ x l m, capKB ρ P.fibre σ' B x m l = (cupKB ρ P.fibre σ' B x l m)ᴴ)
    (hC3 : ∀ g l m, TA g l m * cupKBA ρ P.fibre σ' B l m = cupKBA ρ P.fibre σ' B l m * (TA (ιg g) m l)ᵀ)
    (hCalg : ∀ x l m i j, cupKB ρ P.fibre σ' B x l m i j ∈ algNum)
    (hLd : ∀ (ℓ : LineLetter N) (a c : J₀),
      Fintype.card (R.Idx (.letter (someL σ' (ρ.letter (CompiledLetter.ofLine ℓ)))) a c) ≤ 1) :
    ∃ (V : ∀ (y : Option ι) (l m : J₀), Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ)
      (famA : ∀ l m : J₀, R.Idx (.letter (someL σ' (ρ.letter .even))) l m → G')
      (πX : ∀ l m : J₀, R.Idx (.letter (someL σ' (ρ.letter (.odd true)))) l m ≃
        R.Idx (.letter (someL σ' (ρ.letter (.odd false)))) m l),
      (∀ y l m, (V y l m)ᴴ * V y l m = 1 ∧ V y l m * (V y l m)ᴴ = 1) ∧
      (∀ y l m i j, V y l m i j ∈ algNum) ∧
      (∀ g l m, V (someL σ' (ρ.letter .even)) l m * TA g l m * (V (someL σ' (ρ.letter .even)) l m)ᴴ =
        diagonal fun i => if famA l m i = g then 1 else 0) ∧
      (∀ l m, Function.Injective (famA l m)) ∧
      (∀ l m i' i, (V (someL σ' (ρ.letter .even)) l m * cupKBA ρ P.fibre σ' B l m *
        (V (someL σ' (ρ.letter .even)) m l)ᵀ) i' i = if famA l m i' = ιg (famA m l i) then 1 else 0) ∧
      (∀ (l m : J₀) (i : R.Idx (.letter (someL σ' (ρ.letter .even))) m l),
        ∃ i' : R.Idx (.letter (someL σ' (ρ.letter .even))) l m, famA l m i' = ιg (famA m l i)) ∧
      (∀ l m i, (Fintype.equivFin _ (πX l m i) : ℕ) = Fintype.equivFin _ i) ∧
      (∀ l m, V (someL σ' (ρ.letter (.odd false))) m l * cupKBX1 ρ P.fibre σ' B m l *
        (V (someL σ' (ρ.letter (.odd true))) l m)ᵀ = (matchMat (πX l m).symm)ᵀ) ∧
      (∀ l m, V (someL σ' (ρ.letter (.odd true))) l m * cupKBX0 ρ P.fibre σ' B l m *
        (V (someL σ' (ρ.letter (.odd false))) m l)ᵀ = matchMat (πX l m).symm) ∧
      (∀ (r : Fin N) (o : Bool) (l m : J₀) j' j, (V (someL σ' (ρ.letter (.line (-r) (!o)))) l m *
        cupKBL ρ P.fibre σ' B r o l m * (V (someL σ' (ρ.letter (.line r o))) m l)ᵀ) j' j = 1) := by
  classical
  obtain ⟨V, famA, πO, hu, ha, hd, hi, hc, hπ, hD, hF⟩ := exists_cutLetterGauge ρ P B hσ TA hH hidem horth hsum
    hrank halg ιg hιg hC1 hC2 hC3 hCalg
  refine ⟨V, famA, πO (.odd true), hu, ha, hd, hi, hc, fun l m i => ?_, hπ (.odd true),
    fun l m => hD (.odd true) rfl l m, fun l m => ?_, fun r o l m j' j => ?_⟩
  · set M := V (someL σ' (ρ.letter .even)) l m * cupKBA ρ P.fibre σ' B l m * (V (someL σ' (ρ.letter .even)) m l)ᵀ
      with hM
    have hMu : Mᴴ * M = 1 := by
      have hVt := transpose_unitary _ (hu (someL σ' (ρ.letter .even)) m l)
      simp only [hM, conjTranspose_mul, Matrix.mul_assoc]
      calc ((V (someL σ' (ρ.letter .even)) m l)ᵀ)ᴴ * ((cupKBA ρ P.fibre σ' B l m)ᴴ *
            ((V (someL σ' (ρ.letter .even)) l m)ᴴ * (V (someL σ' (ρ.letter .even)) l m *
              (cupKBA ρ P.fibre σ' B l m * (V (someL σ' (ρ.letter .even)) m l)ᵀ))))
          = ((V (someL σ' (ρ.letter .even)) m l)ᵀ)ᴴ * ((cupKBA ρ P.fibre σ' B l m)ᴴ *
            (((V (someL σ' (ρ.letter .even)) l m)ᴴ * V (someL σ' (ρ.letter .even)) l m) *
              (cupKBA ρ P.fibre σ' B l m * (V (someL σ' (ρ.letter .even)) m l)ᵀ))) := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by
            rw [(hu _ l m).1, Matrix.one_mul, ← Matrix.mul_assoc (cupKBA ρ P.fibre σ' B l m)ᴴ,
              show (cupKBA ρ P.fibre σ' B l m)ᴴ * cupKBA ρ P.fibre σ' B l m = 1 from (hC1 .even l m).1,
              Matrix.one_mul, hVt.1]
    by_contra hno
    push Not at hno
    have h0 : ∀ i', M i' i = 0 := fun i' => by
      rw [hM, hc l m i' i, ite_eq_right (hno i')]
    have e := congrFun (congrFun hMu i) i
    rw [one_apply_eq, Matrix.mul_apply] at e
    simp [h0] at e
  · refine (hF (.odd false) (by simp) rfl l m).trans ?_
    ext j' j
    rfl
  · cases o with
    | false =>
      have hs : Subsingleton (R.Idx (.letter (someL σ' (ρ.letter (.line (-r) (!false))))) l m) :=
        Fintype.card_le_one_iff_subsingleton.mp (hLd (-r, true) l m)
      refine (congrFun (congrFun (hF (.line r false) (by simp) rfl l m) j') j).trans ?_
      exact ite_eq_left (hs.elim _ _)
    | true =>
      have hs : Subsingleton (R.Idx (.letter (someL σ' (ρ.letter (.line r true)))) m l) :=
        Fintype.card_le_one_iff_subsingleton.mp (hLd (r, true) m l)
      refine (congrFun (congrFun (hD (.line r true) rfl m l) j') j).trans ?_
      exact ite_eq_left (hs.elim _ _)

end Letters

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
