module

public import SymPlGH.Evaluation.Odd.Record.WordComponent
public import SymPlGH.Evaluation.Odd.Record.Lift.LiftSlotCovariance
public import SymPlGH.Evaluation.Odd.Structure.WholeLiftCorner

/-!
# Realized vacua at a component of the reference

Lemma 15.16 (the lifted vacua, their passages through the letters and their crossings:
unitary, natural, involutive, satisfying the braid relations), Lemma 15.17 (the vacuum blocks, the
block cuts `Q_i`, one block dimension `d_B`, the standard scaling by `√b`), Lemma 15.17 (the cuts by the
central supports, the slot covariance).

* `RecordDatum.letterCable`: the record cable of the passages of a word through the letters of another word, with the
  projection of the passing word on the empty word; `RecordDatum.wcable`: the same cable of maps of opened words, and
  `RecordDatum.wordRd_letterCable`: the reading of the record cable is the cable of the readings.
* `RecordDatum.RecordVacua`: at a component `o` of the reference, vacua on opened words (`host`) with record
  projections, products, units, block cuts `Q` and passages through every letter, the supports `s` of the blocks and
  incidences `z` below `o` acting equally on both sides of every letter, each block cut lying on its support, the block
  dimension `b` with `√b` in the field, and the slot covariance of the block cuts, the supports and the incidences; all
  record maps are bimodule maps cut by `o`; `RecordVacua.sW`: the support of a block as an endomorphism of the empty
  word.
* `RecordVacua.vcross`: the crossing of two vacua, the cable of the passages of the first through the host of the
  second, cut by the two projections (the crossings are not separate data); `RecordVacua.ccross`, `RecordVacua.cpass`,
  ...: the readings of the record maps as arrows of the corner `Corner (wordDagger laws) oW`.
* `RecordVacua.Vacua`: the vacua with their block cuts as range vacua of the corner, read by the record maps;
  `Vacua.Laws`: the laws of the crossings and of the passages (Lemma 15.16); `Vacua.rv`: the range vacua with
  their crossings, and `Vacua.letter c`: the passages of the vacua through the letter `c`.
* `RecordVacua.CupCap`: the passages of the vacua through the cups and caps of the letters are trivial;
  `RecordVacua.Readers rd`: the passages of the vacua through the letters of the pieces are natural for the readers and
  their mates.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Idempotents
open PlanarCounting.Statement (ExactFieldPresentation)
open Chains (BimCat)
open SymPlGH.Decision.Spaces.Pair SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Odd.Structure (RangeCentre RangeVacua)
open scoped Matrix

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal CompactOpening.karoubi_monoidal_preadditive
  CompactOpening.karoubi_monoidal_linear Corner.monoidal

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-! ### Cables of passages through the letters of a word -/

/-- **The record cable of the passages of a word `h` through the letters of a word `x`**: the passages through the
letters one after the other, with the projection `e` of `h` on the empty word. -/
def letterCable {h : List (Fin R.letters)} (e : R.OMap h h) (pass : ∀ c, R.OMap (h ++ [c]) ([c] ++ h)) :
    ∀ x : List (Fin R.letters), R.OMap (h ++ x) (x ++ h)
  | [] => ocast R (by simp) (by simp) e
  | c :: x => ocast R (by simp) (by simp)
      (ocomp laws (otensor laws (oid laws [c]) (letterCable e pass x))
        (ocast R (u' := (h ++ [c]) ++ x) (v' := [c] ++ (h ++ x)) (by simp) (by simp)
          (otensor laws (pass c) (oid laws x))))

/-- The letter cable of bimodule maps is a bimodule map. -/
theorem obimod_letterCable {h : List (Fin R.letters)} {e : R.OMap h h} {pass : ∀ c, R.OMap (h ++ [c]) ([c] ++ h)}
    (he : R.OBimod laws e) (hp : ∀ c, R.OBimod laws (pass c)) :
    ∀ x : List (Fin R.letters), R.OBimod laws (letterCable laws e pass x)
  | [] => obimod_ocast _ _ he
  | c :: x => obimod_ocast _ _ (obimod_ocomp (obimod_otensor (obimod_oid laws [c]) (obimod_letterCable he hp x))
      (obimod_ocast _ _ (obimod_otensor (hp c) (obimod_oid laws x))))

/-- **The cable of passages of an opened word through the letters of a word**, with the projection `E` on the empty
word. -/
def wcable {h : WordCat laws} (E : h ⟶ h) (p : ∀ c, h ⊗ (⟨[c]⟩ : WordCat laws) ⟶ ⟨[c]⟩ ⊗ h) :
    ∀ x : List (Fin R.letters), h ⊗ (⟨x⟩ : WordCat laws) ⟶ ⟨x⟩ ⊗ h
  | [] => (ρ_ h).hom ≫ E ≫ (λ_ h).inv
  | c :: x => (α_ h ⟨[c]⟩ ⟨x⟩).inv ≫ (p c ▷ ⟨x⟩) ≫ (α_ ⟨[c]⟩ h ⟨x⟩).hom ≫ (⟨[c]⟩ ◁ wcable E p x) ≫
      (α_ (⟨[c]⟩ : WordCat laws) ⟨x⟩ h).inv

/-- The word cable of the empty word is the vacuum projection between the unitors. -/
theorem wcable_nil {h : WordCat laws} (E : h ⟶ h) (p : ∀ c, h ⊗ (⟨[c]⟩ : WordCat laws) ⟶ ⟨[c]⟩ ⊗ h) :
    wcable laws E p [] = (ρ_ h).hom ≫ E ≫ (λ_ h).inv := rfl

/-- The word cable of `c :: x` is the passage of `c` followed by the cable of `x`. -/
theorem wcable_cons {h : WordCat laws} (E : h ⟶ h) (p : ∀ c, h ⊗ (⟨[c]⟩ : WordCat laws) ⟶ ⟨[c]⟩ ⊗ h)
    (c : Fin R.letters) (x : List (Fin R.letters)) :
    wcable laws E p (c :: x) = (α_ h ⟨[c]⟩ ⟨x⟩).inv ≫ (p c ▷ ⟨x⟩) ≫ (α_ ⟨[c]⟩ h ⟨x⟩).hom ≫
      (⟨[c]⟩ ◁ wcable laws E p x) ≫ (α_ (⟨[c]⟩ : WordCat laws) ⟨x⟩ h).inv := rfl

/-- **The reading of the record cable is the cable of the readings.** -/
theorem wordRd_letterCable {h : List (Fin R.letters)} {e : R.OMap h h} {pass : ∀ c, R.OMap (h ++ [c]) ([c] ++ h)}
    (he : R.OBimod laws e) (hp : ∀ c, R.OBimod laws (pass c)) :
    ∀ x : List (Fin R.letters), wordRd laws (letterCable laws e pass x) =
      wcable laws (wordRd laws e) (fun c => wordRd laws (pass c)) x
  | [] => by
    simp only [letterCable, wordRd_ocast]
    rfl
  | c :: x => by
    simp only [letterCable]
    rw [wordRd_ocast, wordRd_ocomp, wordRd_ocast, wordRd_otensor laws (hp c) (obimod_oid laws x),
      wordRd_otensor laws (obimod_oid laws [c]) (obimod_letterCable laws he hp x), wordRd_oid, wordRd_oid,
      wordRd_letterCable he hp x, MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom, wcable_cons]
    · have e1 : (α_ (⟨[c]⟩ : WordCat laws) ⟨h⟩ ⟨x⟩).hom = 𝟙 _ := rfl
      have e2 : (α_ (⟨[c]⟩ : WordCat laws) ⟨x⟩ ⟨h⟩).inv = 𝟙 _ := rfl
      rw [e1, e2]
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      rfl
    · exact obimod_ocast _ _ (obimod_otensor (hp c) (obimod_oid laws x))
    · exact obimod_otensor (obimod_oid laws [c]) (obimod_letterCable laws he hp x)

/-! ### Realized vacua at a component -/

/-- **Realized vacua at a component of the reference** (Lemmas 15.16 and 15.17): vacua on opened
words with record projections, products, units, block cuts and passages through every letter, all bimodule maps cut
by the component; the supports of the blocks and the incidences below the component, central self-adjoint idempotents
acting equally on both sides of every letter, each block cut lying on its support; the block dimension `b` with `√b`
in the field; the slot covariance of the block cuts, the supports and the incidences for a group of slot
permutations. -/
structure RecordVacua extends WordComponent laws where
  /-- The vacua. -/
  V : Type
  /-- The host word of a vacuum. -/
  host : V → List (Fin R.letters)
  /-- The projection of a vacuum. -/
  e : ∀ v, R.OMap (host v) (host v)
  /-- The product of a vacuum. -/
  mul : ∀ v, R.OMap (host v ++ host v) (host v)
  /-- The unit of a vacuum. -/
  unit : ∀ v, R.OMap [] (host v)
  /-- The passage of a vacuum through a letter. -/
  pass : ∀ v (c : Fin R.letters), R.OMap (host v ++ [c]) ([c] ++ host v)
  /-- The blocks of a vacuum. -/
  ι : V → Type
  /-- The block cuts. -/
  Q : ∀ v, ι v → R.OMap (host v) (host v)
  /-- The support of a block. -/
  s : ∀ v, ι v → R.Reg → L.K
  /-- The incidences of a vacuum. -/
  Inc : V → Type
  /-- The central projection of an incidence. -/
  z : ∀ v, Inc v → R.Reg → L.K
  /-- The block dimension. -/
  b : V → ℕ
  /-- The square root of the block dimension in the field. -/
  sqrtb : V → L.K
  /-- The slot translate of a vacuum. -/
  slotV : R.Perms → V → V
  /-- The slot translate of a block. -/
  slotι : ∀ g v, ι v → ι (slotV g v)
  /-- The slot translate of an incidence. -/
  slotInc : ∀ g v, Inc v → Inc (slotV g v)
  /-- The group of the slot permutations for which the vacua are covariant. -/
  slotGroup : Subgroup R.Perms
  obimod_e : ∀ v, R.OBimod laws (e v)
  obimod_mul : ∀ v, R.OBimod laws (mul v)
  obimod_unit : ∀ v, R.OBimod laws (unit v)
  obimod_pass : ∀ v c, R.OBimod laws (pass v c)
  obimod_Q : ∀ v i, R.OBimod laws (Q v i)
  cut_e : ∀ v, ocut R o (e v) = e v
  cut_mul : ∀ v, ocut R o (mul v) = mul v
  cut_unit : ∀ v, ocut R o (unit v) = unit v
  cut_pass : ∀ v c, ocut R o (pass v c) = pass v c
  cut_Q : ∀ v i, ocut R o (Q v i) = Q v i
  z_central : ∀ v d, R.IsCentral (z v d)
  z_star : ∀ v d, R.star (z v d) = z v d
  z_idem : ∀ v d, R.prod (z v d) (z v d) = z v d
  z_letter : ∀ v d c, ocut R (z v d) (oid laws [c]) = rcut laws (z v d) (oid laws [c])
  z_le : ∀ v d, R.prod o (z v d) = z v d
  s_central : ∀ v i, R.IsCentral (s v i)
  s_star : ∀ v i, R.star (s v i) = s v i
  s_idem : ∀ v i, R.prod (s v i) (s v i) = s v i
  s_letter : ∀ v i c, ocut R (s v i) (oid laws [c]) = rcut laws (s v i) (oid laws [c])
  s_le : ∀ v i, R.prod o (s v i) = s v i
  Q_s : ∀ v i, ocut R (s v i) (Q v i) = Q v i
  sqrtb_spec : ∀ v, L.complexEmbedding (sqrtb v) = ((Real.sqrt (b v : ℝ) : ℝ) : ℂ)
  slot_host : ∀ g v, host (slotV g v) = host v
  slot_Q : ∀ g ∈ slotGroup, ∀ v i, ocast R (slot_host g v).symm (slot_host g v).symm (otwist laws g (Q v i)) =
    Q (slotV g v) (slotι g v i)
  slot_s : ∀ g ∈ slotGroup, ∀ v i, R.slotAction g *ᵥ s v i = s (slotV g v) (slotι g v i)
  slot_z : ∀ g ∈ slotGroup, ∀ v d, R.slotAction g *ᵥ z v d = z (slotV g v) (slotInc g v d)
  slot_surj : ∀ g ∈ slotGroup, ∀ (v' : V) (i' j' : ι v') (d' : Inc v'), ∃ (v : V) (i j : ι v) (d : Inc v),
    (⟨slotV g v, slotι g v i, slotι g v j, slotInc g v d⟩ : Σ v, ι v × ι v × Inc v) = ⟨v', i', j', d'⟩

namespace RecordVacua

variable {laws} (X : RecordVacua laws)

/-- **The cable of the passages of a vacuum through a word.** -/
def vcable (v : X.V) : ∀ x : List (Fin R.letters), R.OMap (X.host v ++ x) (x ++ X.host v) :=
  letterCable laws (X.e v) (X.pass v)

/-- The vacuum cable is a bimodule map. -/
theorem obimod_vcable (v : X.V) (x : List (Fin R.letters)) : R.OBimod laws (X.vcable v x) :=
  obimod_letterCable laws (X.obimod_e v) (X.obimod_pass v) x

/-- **The crossing of two vacua** (Lemma 15.16): the cable of the passages of the first through the host of the
second, cut by the projections of both. -/
def vcross (v w : X.V) : R.OMap (X.host v ++ X.host w) (X.host w ++ X.host v) :=
  ocomp laws (otensor laws (X.e w) (X.e v)) (ocomp laws (X.vcable v (X.host w)) (otensor laws (X.e v) (X.e w)))

/-- The vacuum crossing is a bimodule map. -/
theorem obimod_vcross (v w : X.V) : R.OBimod laws (X.vcross v w) :=
  obimod_ocomp (obimod_otensor (X.obimod_e w) (X.obimod_e v))
    (obimod_ocomp (X.obimod_vcable v _) (obimod_otensor (X.obimod_e v) (X.obimod_e w)))

/-- The vacuum crossing is fixed by the cut. -/
theorem cut_vcross (v w : X.V) : ocut R X.o (X.vcross v w) = X.vcross v w := by
  unfold vcross
  rw [ocut_ocomp, ← otensor_ocut_left laws X.central, X.cut_e]

/-- **The support of a block as an endomorphism of the empty opened word.** -/
abbrev sW (v : X.V) (i : X.ι v) : 𝟙_ (WordCat laws) ⟶ 𝟙_ (WordCat laws) := wordCentral laws (X.s_central v i)

/-- The corner of the component. -/
abbrev Cat := Corner (wordDagger laws) X.oW

/-- The monoidal dagger of the corner. -/
abbrev dag : MonoidalDagger X.Cat := Corner.dagger (d := wordDagger laws) (o := X.oW)

/-- The host of a vacuum as an object of the corner. -/
abbrev H (v : X.V) : X.Cat := X.K (X.host v)

/-- Every host object is cut. -/
theorem isCut_H (v : X.V) : X.IsCut (X.H v) := X.isCut_K _

/-- Tensor products of host objects are cut. -/
theorem isCut_HH (v w : X.V) : X.IsCut (X.H v ⊗ X.H w) := X.isCut_tensor (X.isCut_H v) (X.isCut_H w)

/-- The projection of a vacuum in the corner. -/
def ce (v : X.V) : X.H v ⟶ X.H v :=
  X.cMk (X.isCut_H v) (X.isCut_H v) (wordRd laws (X.e v)) (X.wordRd_supp (X.obimod_e v) (X.cut_e v))

/-- The product of a vacuum in the corner. -/
def cmul (v : X.V) : X.H v ⊗ X.H v ⟶ X.H v :=
  X.cMk (X.isCut_HH v v) (X.isCut_H v) (wordRd laws (X.mul v)) (X.wordRd_supp (X.obimod_mul v) (X.cut_mul v))

/-- The unit of a vacuum in the corner. -/
def cunit (v : X.V) : 𝟙_ X.Cat ⟶ X.H v :=
  X.cMk X.isCut_unit (X.isCut_H v) (wordRd laws (X.unit v)) (X.wordRd_supp (X.obimod_unit v) (X.cut_unit v))

/-- A block cut in the corner. -/
def cQ (v : X.V) (i : X.ι v) : X.H v ⟶ X.H v :=
  X.cMk (X.isCut_H v) (X.isCut_H v) (wordRd laws (X.Q v i)) (X.wordRd_supp (X.obimod_Q v i) (X.cut_Q v i))

/-- The crossing of two vacua in the corner. -/
def ccross (v w : X.V) : X.H v ⊗ X.H w ⟶ X.H w ⊗ X.H v :=
  X.cMk (X.isCut_HH v w) (X.isCut_HH w v) (wordRd laws (X.vcross v w))
    (X.wordRd_supp (X.obimod_vcross v w) (X.cut_vcross v w))

/-- The passage of a vacuum through a letter in the corner. -/
def cpass (v : X.V) (c : Fin R.letters) : X.H v ⊗ X.K [c] ⟶ X.K [c] ⊗ X.H v :=
  X.cMk (X.isCut_tensor (X.isCut_H v) (X.isCut_K _)) (X.isCut_tensor (X.isCut_K _) (X.isCut_H v))
    (wordRd laws (X.pass v c)) (X.wordRd_supp (X.obimod_pass v c) (X.cut_pass v c))

/-- The underlying map of a block projection corner is its reading. -/
theorem und_cQ (v : X.V) (i : X.ι v) : Corner.und (X.cQ v i) = wordRd laws (X.Q v i) := rfl

/-- **The vacua with their block cuts, as range vacua of the corner, read by the record maps**, the supports of the
blocks read as the supports of the block cuts. -/
structure Vacua where
  /-- The vacua as range vacua of the corner. -/
  vac : ∀ v, RangeCentre X.dag (X.H v)
  /-- Their block cuts. -/
  cuts : ∀ v, (vac v).BlockCuts (X.ι v)
  vac_e : ∀ v, (vac v).e = X.ce v
  vac_mul : ∀ v, (vac v).mul = X.cmul v
  vac_unit : ∀ v, (vac v).unit = X.cunit v
  vac_self : ∀ v, (vac v).self = X.ccross v v
  cuts_Q : ∀ v i, (cuts v).Q i = X.cQ v i
  cuts_s : ∀ v i, Corner.und ((cuts v).sB i) = X.sW v i
  dB_eq : ∀ v, (vac v).dB = (X.b v : ℝ)

namespace Vacua

variable {X} (Y : X.Vacua)

/-- **The laws of the crossings and of the passages of the vacua** (Lemma 15.16): the crossings are supported
and unitary on the ranges, involutive, natural for the product and the unit of the crossing vacuum, satisfy the braid
relations and pass the block cuts on both slots; the passages through every letter are supported and unitary on the
range, natural for the product and the unit, the crossings pass them and the block cuts pass them. -/
structure Laws : Prop where
  cross_supp : ∀ v w, ((Y.vac v).e ⊗ₘ (Y.vac w).e) ≫ X.ccross v w ≫ ((Y.vac w).e ⊗ₘ (Y.vac v).e) = X.ccross v w
  cross_unitary : ∀ v w, X.ccross v w ≫ X.dag.adjoint (X.ccross v w) = (Y.vac v).e ⊗ₘ (Y.vac w).e
  cross_inv : ∀ v w, X.ccross v w ≫ X.ccross w v = (Y.vac v).e ⊗ₘ (Y.vac w).e
  cross_mul : ∀ v w, ((Y.vac v).mul ▷ X.H w) ≫ X.ccross v w = (α_ (X.H v) (X.H v) (X.H w)).hom ≫
    (X.H v ◁ X.ccross v w) ≫ (α_ (X.H v) (X.H w) (X.H v)).inv ≫ (X.ccross v w ▷ X.H v) ≫
      (α_ (X.H w) (X.H v) (X.H v)).hom ≫ (X.H w ◁ (Y.vac v).mul)
  cross_unit : ∀ v w, ((Y.vac v).unit ▷ X.H w) ≫ X.ccross v w =
    (λ_ (X.H w)).hom ≫ (Y.vac w).e ≫ (ρ_ (X.H w)).inv ≫ (X.H w ◁ (Y.vac v).unit)
  cross_braid : ∀ x y z, (X.ccross x y ▷ X.H z) ≫ ((α_ (X.H y) (X.H x) (X.H z)).hom ≫ (X.H y ◁ X.ccross x z) ≫
      (α_ (X.H y) (X.H z) (X.H x)).inv ≫ (X.ccross y z ▷ X.H x) ≫ (α_ (X.H z) (X.H y) (X.H x)).hom) =
    ((α_ (X.H x) (X.H y) (X.H z)).hom ≫ (X.H x ◁ X.ccross y z) ≫ (α_ (X.H x) (X.H z) (X.H y)).inv ≫
      (X.ccross x z ▷ X.H y) ≫ (α_ (X.H z) (X.H x) (X.H y)).hom) ≫ (X.H z ◁ X.ccross x y)
  cross_cut_left : ∀ v w i, ((Y.cuts v).Q i ▷ X.H w) ≫ X.ccross v w = X.ccross v w ≫ (X.H w ◁ (Y.cuts v).Q i)
  cross_cut_right : ∀ v w j, (X.H v ◁ (Y.cuts w).Q j) ≫ X.ccross v w = X.ccross v w ≫ ((Y.cuts w).Q j ▷ X.H v)
  pass_supp : ∀ c v, ((Y.vac v).e ▷ X.K [c]) ≫ X.cpass v c ≫ (X.K [c] ◁ (Y.vac v).e) = X.cpass v c
  pass_unitary : ∀ c v, X.cpass v c ≫ X.dag.adjoint (X.cpass v c) = (Y.vac v).e ▷ X.K [c]
  pass_unitary' : ∀ c v, X.dag.adjoint (X.cpass v c) ≫ X.cpass v c = X.K [c] ◁ (Y.vac v).e
  pass_mul : ∀ c v, ((Y.vac v).mul ▷ X.K [c]) ≫ X.cpass v c = (α_ (X.H v) (X.H v) (X.K [c])).hom ≫
    (X.H v ◁ X.cpass v c) ≫ (α_ (X.H v) (X.K [c]) (X.H v)).inv ≫ (X.cpass v c ▷ X.H v) ≫
      (α_ (X.K [c]) (X.H v) (X.H v)).hom ≫ (X.K [c] ◁ (Y.vac v).mul)
  pass_unit : ∀ c v, ((Y.vac v).unit ▷ X.K [c]) ≫ X.cpass v c =
    (λ_ (X.K [c])).hom ≫ (ρ_ (X.K [c])).inv ≫ (X.K [c] ◁ (Y.vac v).unit)
  pass_braid : ∀ c v w, (X.ccross v w ▷ X.K [c]) ≫ ((α_ (X.H w) (X.H v) (X.K [c])).hom ≫ (X.H w ◁ X.cpass v c) ≫
      (α_ (X.H w) (X.K [c]) (X.H v)).inv ≫ (X.cpass w c ▷ X.H v) ≫ (α_ (X.K [c]) (X.H w) (X.H v)).hom) =
    ((α_ (X.H v) (X.H w) (X.K [c])).hom ≫ (X.H v ◁ X.cpass w c) ≫ (α_ (X.H v) (X.K [c]) (X.H w)).inv ≫
      (X.cpass v c ▷ X.H w) ≫ (α_ (X.K [c]) (X.H v) (X.H w)).hom) ≫ (X.K [c] ◁ X.ccross v w)
  pass_cut : ∀ c v i, ((Y.cuts v).Q i ▷ X.K [c]) ≫ X.cpass v c = X.cpass v c ≫ (X.K [c] ◁ (Y.cuts v).Q i)

variable {Y}

/-- **The range vacua with their crossings.** -/
abbrev rv (hY : Y.Laws) : RangeVacua X.dag X.V where
  H := X.H
  vac := Y.vac
  ι := X.ι
  cuts := Y.cuts
  cross := X.ccross
  cross_supp := hY.cross_supp
  cross_unitary := hY.cross_unitary
  cross_self v := (Y.vac_self v).symm
  cross_inv := hY.cross_inv
  cross_mul := hY.cross_mul
  cross_unit := hY.cross_unit
  cross_braid := hY.cross_braid
  cross_cut_left := hY.cross_cut_left
  cross_cut_right := hY.cross_cut_right

/-- **The passages of the vacua through a letter.** -/
def letter (hY : Y.Laws) (c : Fin R.letters) : (rv hY).Letter (X.K [c]) where
  pass v := X.cpass v c
  supp := hY.pass_supp c
  unitary := hY.pass_unitary c
  unitary' := hY.pass_unitary' c
  mul := hY.pass_mul c
  unit := hY.pass_unit c
  braid := hY.pass_braid c
  cut := hY.pass_cut c

/-- The vacuum of the realized vacua is the vacuum. -/
theorem rv_vac (hY : Y.Laws) (v : X.V) : (rv hY).vac v = Y.vac v := rfl

/-- The block projection of the realized vacua is the block projection corner. -/
theorem rv_bQ (hY : Y.Laws) (k : Σ v, X.ι v) : (rv hY).bQ k = X.cQ k.1 k.2 := Y.cuts_Q k.1 k.2

/-- The passage of a letter is the passage corner. -/
theorem letter_pass (hY : Y.Laws) (c : Fin R.letters) (v : X.V) : (letter hY c).pass v = X.cpass v c := rfl

end Vacua

/-- **The passages of the vacua through the cups and the caps of the letters are trivial**: the cable of the passages
of a vacuum through the word of a cup, on the cup, is the cup beside the projection of the vacuum; dually for the
caps. -/
structure CupCap : Prop where
  cup : ∀ v c, ocomp laws (X.vcable v [c, R.dual c]) (otensor laws (oid laws (X.host v)) (ocup laws c)) =
    ocast R (by simp) rfl (otensor laws (ocup laws c) (X.e v))
  cap : ∀ v c, ocomp laws (otensor laws (ocap laws c) (oid laws (X.host v))) (X.vcable v [R.dual c, c]) =
    ocast R rfl (by simp) (otensor laws (X.e v) (ocap laws c))

variable {p : ℕ} {base : Fin p → Fin R.letters}

/-- **The readers pass the vacua** (Lemma 15.16): the passages of every vacuum through the letter of a
piece and through its dual letter are natural for the reader of the piece and for its mate. -/
structure Readers (rd : R.PieceReaders base) : Prop where
  reader : ∀ v a, ocomp laws (X.pass v (base a)) (otensor laws (oid laws (X.host v)) (rd a)) =
    ocomp laws (otensor laws (rd a) (oid laws (X.host v))) (X.pass v (base a))
  mate : ∀ v a, ocomp laws (X.pass v (R.dual (base a)))
      (otensor laws (oid laws (X.host v)) (mateLetter laws (base a) (rd a))) =
    ocomp laws (otensor laws (mateLetter laws (base a) (rd a)) (oid laws (X.host v))) (X.pass v (R.dual (base a)))

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
