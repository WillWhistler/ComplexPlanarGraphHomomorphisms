module

public import SymPlGH.Decision.Spaces.Pair.CornerSum
public import SymPlGH.Decision.Spaces.Pair.SymRetag
public import SymPlGH.Decision.Spaces.Pair.OrthSumAlphabet

/-!
# The alphabet of the sum of the corners of a separated family

Section 44 (the graded test over the resulting sum of corners; in the absence of letters between groups the
checks separate by group), Lemma 43.6 (`T, L, D` are used in the proof of the pair criterion, reassembled
over the components, with `D, D̄` with positive symmetric cups chosen componentwise) and Theorem 44.4 (the
alphabet).

For a separated family `o` (`CornerSep`), the symmetric ranges of the sum `oSum o` are symmetric ranges of each `o_κ`
(`symRange_retag`), and the flattening of a range of the corner of `o_κ` into the symmetric ranges of the sum retags to
its flattening into the symmetric ranges of `o_κ` (`flatS_retag`). The flattened alphabet of the pair setup of each
corner (Theorem 44.4) is therefore read in the symmetric ranges of the sum: the half-braidings of the letters
(`cornerLetterHb`), the conjugate pairs (`flatSPair`), and the decompositions of the products of two restricted
remainders (`cornerDecomp`). Products of ranges of two distinct corners vanish (`flatS_tensor_zero`: the right action
of `o_κ` and the left action of `o_λ` on the middle unit multiply to zero).

Summed over the corners (Lemma 43.6), these give the alphabet of the sum: central letters `sumLetters` with conjugate
cups `sumLetterPair`, exchanged (`sumLetterPair_exchanged`) and with the snakes (`sumLetter_conjugateCups`); the
pairings of the words (`sumPairW`); the duals of the remainders of the sum with their pairings (`sumDualRem`,
`sumPairRem`); and the isometric decompositions of the products of two remainders of the sum (`sumBlockDecomp`,
`sumBlockDecomp_isometric`), the blocks of the corners side by side, with the words of the corners
(`sumBlockDecomp_wlen`) and at most `|ι|` times their number of blocks (`sumBlockDecomp_length`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Tensor.Symmetry SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Sharp SymPlGH.Decision.Spaces.Fibres

universe u v

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {ι : Type} [Fintype ι] {o : ι → (𝟙_ C ⟶ 𝟙_ C)} [∀ κ, Fact (UnitProj d (o κ))]

/-! ### Retagging to one corner, and products across corners -/

/-- The symmetric ranges of the sum are symmetric ranges of each unit of a separated family. -/
theorem symRange_retag (hsep : CornerSep o) (κ : ι) :
    ∀ X : TargetRanges d, SymRange d (oSum o) X → SymRange d (o κ) X :=
  fun _ hX => symRange_of_oSum hsep κ hX

/-- **The product of ranges absorbed by two distinct units of a separated family vanishes**: on the middle unit the
right action of `o_κ` and the left action of `o_λ` multiply to `o_κ o_λ = 0`. -/
theorem id_tensor_eq_zero_of_absorbs (hsep : CornerSep o) {κ κ' : ι} (hne : κ ≠ κ') {X Y : TargetRanges d}
    (hX : Absorbs d (o κ) X) (hY : Absorbs d (o κ') Y) : 𝟙 (X ⊗ Y) = 0 := by
  have h1 : 𝟙 (X ⊗ Y) = ract (unitK d (o κ)) X ▷ Y := by rw [ract_absorbs hX, id_whiskerRight]
  have h2 : 𝟙 (X ⊗ Y) = ract (unitK d (o κ')) X ▷ Y := by
    rw [← whiskerLeft_lact, lact_absorbs hY, MonoidalCategory.whiskerLeft_id]
  calc 𝟙 (X ⊗ Y) = (ract (unitK d (o κ)) X ▷ Y) ≫ (ract (unitK d (o κ')) X ▷ Y) := by
        rw [← h1, ← h2, Category.comp_id]
    _ = ract (unitK d (o κ ≫ o κ')) X ▷ Y := by rw [← comp_whiskerRight, ract_comp, unitK_comp]
    _ = 0 := by rw [hsep.orth hne, unitK_zero, ract_zero, MonoidalPreadditive.zero_whiskerRight]

/-- **Products of flattened ranges of two distinct corners vanish.** -/
theorem flatS_tensor_zero (hsep : CornerSep o) {κ κ' : ι} (hne : κ ≠ κ')
    (A : TargetRanges (Corner.dagger (d := d) (o := o κ))) (B : TargetRanges (Corner.dagger (d := d) (o := o κ'))) :
    𝟙 (flatS o hsep κ A ⊗ flatS o hsep κ' B) = 0 := by
  apply symRange_hom_ext
  change A.obj.p.hom ⊗ₘ B.obj.p.hom = 0
  exact eq_zero_of_id_eq_zero_left (id_tensor_eq_zero_of_absorbs hsep hne A.obj.X.property B.obj.X.property) _

/-! ### The flattened alphabet of one corner, read in the symmetric ranges of the sum -/

/-- **The half-braiding of a flattened central letter of the corner of `o_κ`** through the symmetric ranges of the
sum: the flattened half-braiding (`flatLetters`) through the retagged ranges. -/
def cornerLetterHb (hsep : CornerSep o) (κ : ι) {Λ : Type}
    {D : Λ → TargetRanges (Corner.dagger (d := d) (o := o κ))}
    (Z : CentralLetters D (DaggerKaroubi.monoidalDagger (Corner.dagger (d := d) (o := o κ)))) (a : Λ) :
    HalfBraiding (DaggerKaroubi.monoidalDagger (symDagger d (oSum o))) (flatS o hsep κ (D a)) :=
  HalfBraiding.symUnretag (symRange_retag hsep κ) (A := flatS o hsep κ (D a))
    { hb := (flatLetters (o κ) Z).hb a
      natural := fun f => (flatLetters (o κ) Z).natural a f
      tensor := (flatLetters (o κ) Z).tensor a
      unit := (flatLetters (o κ) Z).unit a
      unitary := (flatLetters (o κ) Z).unitary a
      unitary' := (flatLetters (o κ) Z).unitary' a }

/-- The flattened swaps of two corner letters are inverse. -/
theorem cornerLetterHb_symm (hsep : CornerSep o) (κ : ι) {Λ : Type}
    {D : Λ → TargetRanges (Corner.dagger (d := d) (o := o κ))}
    (Z : CentralLetters D (DaggerKaroubi.monoidalDagger (Corner.dagger (d := d) (o := o κ)))) (a b : Λ) :
    (cornerLetterHb hsep κ Z a).hb (flatS o hsep κ (D b)) ≫ (cornerLetterHb hsep κ Z b).hb (flatS o hsep κ (D a)) =
      𝟙 _ :=
  symRetagM_injective (symRange_retag hsep κ) ((flatLetters (o κ) Z).symm a b)

/-- **A conjugate pair of the corner of `o_κ`, flattened into the symmetric ranges of the sum**: the flattened pair
(`flatPair`) through the retagged ranges. -/
def flatSPair (hsep : CornerSep o) (κ : ι) {X : TargetRanges (Corner.dagger (d := d) (o := o κ))}
    (P : ConjugatePair (DaggerKaroubi.monoidalDagger (Corner.dagger (d := d) (o := o κ))) X) :
    ConjugatePair (DaggerKaroubi.monoidalDagger (symDagger d (oSum o))) (flatS o hsep κ X) where
  dual := flatS o hsep κ P.dual
  s := symUnretagM (symRange_retag hsep κ) (Y := 𝟙_ _) (Y' := flatS o hsep κ X ⊗ flatS o hsep κ P.dual)
    (flatPair (o κ) P).s
  r := symUnretagM (symRange_retag hsep κ) (Y := 𝟙_ _) (Y' := flatS o hsep κ P.dual ⊗ flatS o hsep κ X)
    (flatPair (o κ) P).r
  zig := by
    apply symRetagM_injective (symRange_retag hsep κ)
    simp only [symRetagM_comp, symRetagM_whiskerLeft, symRetagM_whiskerRight, symRetagM_adjoint,
      symRetagM_associator_inv, symRetagM_rightUnitor_hom, symRetagM_leftUnitor_inv]
    exact (flatPair (o κ) P).zig
  zag := by
    apply symRetagM_injective (symRange_retag hsep κ)
    simp only [symRetagM_comp, symRetagM_whiskerLeft, symRetagM_whiskerRight, symRetagM_adjoint,
      symRetagM_associator_hom, symRetagM_leftUnitor_hom, symRetagM_rightUnitor_inv]
    exact (flatPair (o κ) P).zag

/-- **The decompositions of the products of two remainders of the corner of `o_κ`**, flattened into the symmetric
ranges of the sum. -/
def cornerDecomp (hsep : CornerSep o) (κ : ι) {κ' Λ : Type} {R : κ' → TargetRanges (Corner.dagger (d := d) (o := o κ))}
    {D : Λ → TargetRanges (Corner.dagger (d := d) (o := o κ))} (E : Decompositions κ' Λ R D) :
    Decompositions κ' Λ (fun j => flatS o hsep κ (R j)) (fun a => flatS o hsep κ (D a)) :=
  Decompositions.symUnretag (symRange_retag hsep κ) (R := fun j => flatS o hsep κ (R j))
    (D := fun a => flatS o hsep κ (D a)) (flatDecomp (o κ) E)

/-- Flattening an isometric decomposition at a corner gives an isometric decomposition. -/
theorem cornerDecomp_isometric (hsep : CornerSep o) (κ : ι) {κ' Λ : Type}
    {R : κ' → TargetRanges (Corner.dagger (d := d) (o := o κ))}
    {D : Λ → TargetRanges (Corner.dagger (d := d) (o := o κ))} {E : Decompositions κ' Λ R D}
    (hE : E.Isometric (DaggerKaroubi.monoidalDagger (Corner.dagger (d := d) (o := o κ)))) :
    (cornerDecomp hsep κ E).Isometric (DaggerKaroubi.monoidalDagger (symDagger d (oSum o))) :=
  Decompositions.symUnretag_isometric (symRange_retag hsep κ) (R := fun j => flatS o hsep κ (R j))
    (D := fun a => flatS o hsep κ (D a)) (flatDecomp_isometric hE)

/-- Flattening a decomposition keeps the number of blocks. -/
theorem cornerDecomp_length (hsep : CornerSep o) (κ : ι) {κ' Λ : Type}
    {R : κ' → TargetRanges (Corner.dagger (d := d) (o := o κ))}
    {D : Λ → TargetRanges (Corner.dagger (d := d) (o := o κ))} (E : Decompositions κ' Λ R D) (i : Option κ')
    (l : κ') : ((cornerDecomp hsep κ E).blocks i l).length = (E.blocks i l).length :=
  (Decompositions.symUnretag_length _ _ i l).trans (length_flatDecomp E i l)

/-- Every block of a flattened decomposition has the word of some block of the decomposition. -/
theorem mem_cornerDecomp (hsep : CornerSep o) (κ : ι) {κ' Λ : Type}
    {R : κ' → TargetRanges (Corner.dagger (d := d) (o := o κ))}
    {D : Λ → TargetRanges (Corner.dagger (d := d) (o := o κ))} {E : Decompositions κ' Λ R D} {i : Option κ'}
    {l : κ'} {x : Block (fun j => flatS o hsep κ (R j)) (fun a => flatS o hsep κ (D a))
      (rem (fun j => flatS o hsep κ (R j)) i ⊗ gl (fun j => flatS o hsep κ (R j)) (fun a => flatS o hsep κ (D a))
        (.inr l))}
    (hx : x ∈ (cornerDecomp hsep κ E).blocks i l) : ∃ y ∈ E.blocks i l, x.2.1 = y.2.1 := by
  obtain ⟨y, hy, -, e⟩ := Decompositions.mem_symUnretag (symRange_retag hsep κ) hx
  obtain ⟨z, hz, e'⟩ := mem_flatDecomp hy
  exact ⟨z, hz, e.trans e'⟩

/-! ### The alphabet of the sum -/

section Alphabet

variable (hsep : CornerSep o) (sums : HasOrthSums d) {Λ : Type} {Zl : Λ → TargetRanges d}
  (U : ∀ κ, PairSetup (Corner.dagger (d := d) (o := o κ)) (fun l => cmp (o κ) (Zl l)))
  {Γ : Type} [Fintype Γ] (lt : Γ → Λ)

/-- The decomposition of a letter of the sum into the flattened letters of the corners. -/
def sumLetterDecomp (b : Bool) :
    OrthDecomp (DaggerKaroubi.monoidalDagger (symDagger d (oSum o))) (sumLetter hsep sums U lt b) _
      (fun j => flatS o hsep (cornerEnum ι j) ((U (cornerEnum ι j)).letter lt (corner_has_orth_sums sums) b)) :=
  cornerSumDecomp o sums _

/-- Different indices enumerate different corners. -/
theorem cornerEnum_ne {j k : Fin (Fintype.card ι)} (hjk : j ≠ k) : cornerEnum ι j ≠ cornerEnum ι k :=
  fun h => hjk ((cornerEnum ι).injective h)

/-- **The central letters of the sum** (Theorem 43.9): the half-braidings of the flattened letters
of the corners, summed
over the corners. -/
def sumLetters : CentralLetters (sumLetter hsep sums U lt) (DaggerKaroubi.monoidalDagger (symDagger d (oSum o))) :=
  sumCentralLetters (sumLetter hsep sums U lt)
    (fun j b => flatS o hsep (cornerEnum ι j) ((U (cornerEnum ι j)).letter lt (corner_has_orth_sums sums) b))
    (sumLetterDecomp hsep sums U lt)
    (fun j b => cornerLetterHb hsep (cornerEnum ι j) ((U (cornerEnum ι j)).pairLetters lt (corner_has_orth_sums sums)) b)
    (fun j a b => cornerLetterHb_symm hsep (cornerEnum ι j) _ a b)
    (fun _ _ hjk _ _ => flatS_tensor_zero hsep (cornerEnum_ne hjk) _ _)

/-- **The conjugate cups of the letter `D` of the sum**: the direct sum of the flattened cups of the corners. -/
def sumLetterPair :
    ConjugatePair (DaggerKaroubi.monoidalDagger (symDagger d (oSum o))) (sumLetter hsep sums U lt true) :=
  ConjugatePair.directSum
    (fun j => flatSPair hsep (cornerEnum ι j) ((U (cornerEnum ι j)).letterPair lt (corner_has_orth_sums sums)))
    (sumLetterDecomp hsep sums U lt true) (sumLetterDecomp hsep sums U lt false)

/-- **The cups of the sum are exchanged** by the half-braiding of `D`. -/
theorem sumLetterPair_exchanged :
    (sumLetterPair hsep sums U lt).s ≫ (sumLetters hsep sums U lt).hb true (sumLetter hsep sums U lt false) =
      (sumLetterPair hsep sums U lt).r :=
  directSum_exchanged _ _ _ _ fun j =>
    symRetagM_injective (symRange_retag hsep (cornerEnum ι j))
      ((U (cornerEnum ι j)).flat_exchanged lt (corner_has_orth_sums sums))

/-- **Both snakes for the cups of the sum.** -/
theorem sumLetter_conjugateCups :
    ConjugateCups (TargetRanges (symDagger d (oSum o))) (DaggerKaroubi.monoidalDagger (symDagger d (oSum o)))
      (sumLetter hsep sums U lt) (sumLetterPair hsep sums U lt).r (sumLetterPair hsep sums U lt).s :=
  ConjugatePair.cups (sumLetterPair hsep sums U lt)

/-- **The exact pairings of the words of the letters of the sum** with their duals. -/
@[instance_reducible]
def sumPairW : ∀ V : Word Bool,
    ExactPairing (real (sumLetter hsep sums U lt) (dualD V)) (real (sumLetter hsep sums U lt) V) :=
  wordPairs (sumLetter hsep sums U lt) (sumLetterPair hsep sums U lt).dualPair.exactPairing
    (sumLetterPair hsep sums U lt).exactPairing

variable [LinearOrder Γ] (Pc : Γ → TargetRanges d) (selfDual : ∀ p, ExactPairing (Pc p) (Pc p))

/-- The decomposition of a remainder of the sum into the flattened restricted remainders of the corners. -/
def sumRemDecomp (x : Finset Γ × Bool) :
    OrthDecomp (DaggerKaroubi.monoidalDagger (symDagger d (oSum o))) (sumRem hsep sums U lt Pc x) _
      (fun j => flatS o hsep (cornerEnum ι j) ((U (cornerEnum ι j)).remObjO lt (corner_has_orth_sums sums) Pc x)) :=
  cornerSumDecomp o sums _

/-- **The duals of the remainders of the sum**: the unit at `none`, else the orthogonal sum over the corners of the
flattened duals of the restricted remainders. -/
def sumDualRem : Option (Finset Γ × Bool) → TargetRanges (symDagger d (oSum o))
  | none => 𝟙_ _
  | some x => cornerSumObj o sums fun κ =>
      flatS o hsep κ ((U κ).dualRemO lt (corner_has_orth_sums sums) Pc selfDual (some x))

/-- The conjugate pair of a remainder of the sum: the direct sum of the flattened pairs of the corners. -/
def sumRemPair (x : Finset Γ × Bool) :
    ConjugatePair (DaggerKaroubi.monoidalDagger (symDagger d (oSum o))) (sumRem hsep sums U lt Pc x) :=
  ConjugatePair.directSum
    (fun j => flatSPair hsep (cornerEnum ι j)
      ((U (cornerEnum ι j)).remPairO lt (corner_has_orth_sums sums) Pc selfDual (some x)))
    (sumRemDecomp hsep sums U lt Pc x)
    (cornerSumDecomp o sums fun κ => flatS o hsep κ ((U κ).dualRemO lt (corner_has_orth_sums sums) Pc selfDual (some x)))

/-- **The exact pairings of the remainders of the sum with their duals.** -/
@[instance_reducible]
def sumPairRem : ∀ i : Option (Finset Γ × Bool),
    ExactPairing (sumDualRem hsep sums U lt Pc selfDual i) (rem (sumRem hsep sums U lt Pc) i)
  | none => exactPairingUnit
  | some x => (sumRemPair hsep sums U lt Pc selfDual x).dualPair.exactPairing

/-- **The decompositions of the products of two remainders of the sum** (Lemma 43.6 and Theorem 44.4): the flattened
decompositions of the corners, embedded side by side. -/
def sumBlockDecomp (E : ∀ κ, Decompositions (Finset Γ × Bool) Bool ((U κ).remObjO lt (corner_has_orth_sums sums) Pc)
      ((U κ).letter lt (corner_has_orth_sums sums))) :
    Decompositions (Finset Γ × Bool) Bool (sumRem hsep sums U lt Pc) (sumLetter hsep sums U lt) :=
  Decompositions.orthSum (sumRemDecomp hsep sums U lt Pc) (sumLetterDecomp hsep sums U lt)
    fun j => cornerDecomp hsep (cornerEnum ι j) (E (cornerEnum ι j))

variable {hsep sums U lt Pc}

/-- The block decompositions of the sum alphabet are isometric when those of the components are. -/
theorem sumBlockDecomp_isometric
    {E : ∀ κ, Decompositions (Finset Γ × Bool) Bool ((U κ).remObjO lt (corner_has_orth_sums sums) Pc)
      ((U κ).letter lt (corner_has_orth_sums sums))}
    (hE : ∀ κ, (E κ).Isometric (DaggerKaroubi.monoidalDagger (Corner.dagger (d := d) (o := o κ)))) :
    (sumBlockDecomp hsep sums U lt Pc E).Isometric (DaggerKaroubi.monoidalDagger (symDagger d (oSum o))) :=
  Decompositions.orthSum_isometric _ _ (fun j => cornerDecomp_isometric hsep (cornerEnum ι j) (hE _))
    fun _ _ hjk _ _ => flatS_tensor_zero hsep (cornerEnum_ne hjk) _ _

/-- If every block of every component decomposition has word length at most `B`, so does every
    block of the sum decomposition. -/
theorem sumBlockDecomp_wlen
    {E : ∀ κ, Decompositions (Finset Γ × Bool) Bool ((U κ).remObjO lt (corner_has_orth_sums sums) Pc)
      ((U κ).letter lt (corner_has_orth_sums sums))} {B : ℕ}
    (hw : ∀ κ i l, ∀ x ∈ (E κ).blocks i l, wlen x.2.1 ≤ B) :
    ∀ i l, ∀ x ∈ (sumBlockDecomp hsep sums U lt Pc E).blocks i l, wlen x.2.1 ≤ B := by
  intro i l x hx
  obtain ⟨j, y, hy, e⟩ := Decompositions.mem_orthSum _ _ hx
  obtain ⟨z, hz, e'⟩ := mem_cornerDecomp hsep (cornerEnum ι j) hy
  rw [e, e']
  exact hw _ i l z hz

/-- If every component decomposition has at most `B` blocks at each place, the sum decomposition
    has at most `card ι * B` blocks there. -/
theorem sumBlockDecomp_length
    (E : ∀ κ, Decompositions (Finset Γ × Bool) Bool ((U κ).remObjO lt (corner_has_orth_sums sums) Pc)
      ((U κ).letter lt (corner_has_orth_sums sums))) {B : ℕ}
    (hn : ∀ κ i l, ((E κ).blocks i l).length ≤ B) (i : Option (Finset Γ × Bool)) (l : Finset Γ × Bool) :
    ((sumBlockDecomp hsep sums U lt Pc E).blocks i l).length ≤ Fintype.card ι * B :=
  Decompositions.orthSum_length _ _ _ i l fun _ => (cornerDecomp_length hsep _ _ i l).trans_le (hn _ i l)

end Alphabet

end SymPlGH.Decision.Spaces.Pair
