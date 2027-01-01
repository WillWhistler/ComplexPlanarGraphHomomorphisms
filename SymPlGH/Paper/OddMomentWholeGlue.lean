module

public import SymPlGH.Paper.OddMomentWholeUnits
public import SymPlGH.Paper.OddMomentSquaresRemainders
public import SymPlGH.Decision.Spaces.Pair.CornerSumAlphabet

/-!
# Lemma 43.6: the signed alphabets of the central components, summed

Section 43: the family is the orthogonal sum of its corners at the central unit components, and the wires `Y`,
`Y⁺`, `Y⁻`, `Ex` of Lemma 43.6 are the orthogonal sums of those of the corners. For a separated family `o` of unit
projections, with a pair setup of the corner of every `o_κ`, the data of the corners are flattened into the
symmetric ranges of the sum (`flatS`) and summed there (`cornerSumObj`):

* maps between orthogonal sums with the same summands, summand by summand (`bdMap`), with their composition,
  adjoints and sums; the orthogonal sum of the products `A_j ⊗ B_j` when the products across summands vanish
  (`tensorDecomp`);
* the flattened half-braiding of a half-braided range of a corner (`cornerHb`);
* **the signed alphabet of the sum** (`wholeSigned`): the letters `Z` and their duals, their even and odd parts, the
  wire `Ex`, the odd wire `Y⁻` with its decomposition and its passage, each the sum over the corners;
* **the wire `Ex` of the sum and its dual** (`wholeEx`), central letters with the summed half-braidings
  (`wholeExLetters`), with the summed cups (`wholeExPair`), both zigzag identities (`wholeEx_conjugateCups`) and
  exchanged by the exchange (`wholeEx_exchanged`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.OddMoment

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Tensor.Symmetry
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Pair
open SymPlGH.Decision.Spaces.Sharp SymPlGH.Decision.Spaces.Fibres

universe u v

/-! ### Maps between orthogonal sums, summand by summand -/

section Block

variable {K : Type u} [Category.{v} K] [MonoidalCategory K] [Preadditive K] [Linear ℂ K]
  [MonoidalPreadditive K] [MonoidalLinear ℂ K] {dd : MonoidalDagger K}
variable {n : ℕ} {X Y Z : K} {A B E : Fin n → K}

/-- **The map between two orthogonal sums given summand by summand.** -/
def bdMap (DX : OrthDecomp dd X n A) (DY : OrthDecomp dd Y n B) (f : ∀ j, A j ⟶ B j) : X ⟶ Y :=
  ∑ j, dd.adjoint (DX.ι j) ≫ f j ≫ DY.ι j

variable (DX : OrthDecomp dd X n A) (DY : OrthDecomp dd Y n B) (DZ : OrthDecomp dd Z n E)

theorem ι_bdMap (f : ∀ j, A j ⟶ B j) (j : Fin n) : DX.ι j ≫ bdMap DX DY f = f j ≫ DY.ι j := by
  rw [bdMap, Preadditive.comp_sum, Finset.sum_eq_single j]
  · rw [← Category.assoc, DX.iso, Category.id_comp]
  · intro k _ hk; rw [← Category.assoc, DX.orth j k (Ne.symm hk), Limits.zero_comp]
  · intro h; exact absurd (Finset.mem_univ j) h

theorem bdMap_comp (f : ∀ j, A j ⟶ B j) (g : ∀ j, B j ⟶ E j) :
    bdMap DX DY f ≫ bdMap DY DZ g = bdMap DX DZ (fun j => f j ≫ g j) :=
  DX.ext_left fun j => by
    rw [← Category.assoc, ι_bdMap, Category.assoc, ι_bdMap, ι_bdMap, Category.assoc]

theorem bdMap_adjoint (f : ∀ j, A j ⟶ B j) :
    dd.adjoint (bdMap DX DY f) = bdMap DY DX (fun j => dd.adjoint (f j)) := by
  simp only [bdMap, map_sum, dd.adjoint_comp, dd.adjoint_adjoint, Category.assoc]

theorem bdMap_id : bdMap DX DX (fun j => 𝟙 (A j)) = 𝟙 X := by
  simp only [bdMap, Category.id_comp]
  exact DX.total

theorem bdMap_eq_id {f : ∀ j, A j ⟶ A j} (hf : ∀ j, f j = 𝟙 _) : bdMap DX DX f = 𝟙 X := by
  rw [show f = fun j => 𝟙 (A j) from funext hf, bdMap_id]

theorem bdMap_add (f g : ∀ j, A j ⟶ B j) :
    bdMap DX DY (fun j => f j + g j) = bdMap DX DY f + bdMap DX DY g :=
  DX.ext_left fun j => by rw [Preadditive.comp_add, ι_bdMap, ι_bdMap, ι_bdMap, Preadditive.add_comp]

theorem bdMap_zero : bdMap DX DY (fun _ => 0) = 0 :=
  DX.ext_left fun j => by rw [ι_bdMap, Limits.zero_comp, Limits.comp_zero]

theorem bdMap_sum {κ : Type*} (s : Finset κ) (f : κ → ∀ j, A j ⟶ B j) :
    bdMap DX DY (fun j => ∑ k ∈ s, f k j) = ∑ k ∈ s, bdMap DX DY (f k) :=
  DX.ext_left fun j => by
    rw [ι_bdMap, Preadditive.comp_sum, Preadditive.sum_comp]
    exact Finset.sum_congr rfl fun k _ => (ι_bdMap DX DY (f k) j).symm

theorem bdMap_isometry {f : ∀ j, A j ⟶ B j} (hf : ∀ j, f j ≫ dd.adjoint (f j) = 𝟙 _) :
    bdMap DX DY f ≫ dd.adjoint (bdMap DX DY f) = 𝟙 X := by
  rw [bdMap_adjoint, bdMap_comp]; exact bdMap_eq_id DX hf

theorem bdMap_orth {f g : ∀ j, A j ⟶ B j} (h : ∀ j, f j ≫ dd.adjoint (g j) = 0) :
    bdMap DX DY f ≫ dd.adjoint (bdMap DX DY g) = 0 := by
  rw [bdMap_adjoint, bdMap_comp, show (fun j => f j ≫ dd.adjoint (g j)) = fun _ => 0 from funext h, bdMap_zero]

theorem bdMap_orth' (DZ : OrthDecomp dd Z n E) {f : ∀ j, A j ⟶ B j} {g : ∀ j, E j ⟶ B j}
    (h : ∀ j, f j ≫ dd.adjoint (g j) = 0) :
    bdMap DX DY f ≫ dd.adjoint (bdMap DZ DY g) = 0 := by
  rw [bdMap_adjoint, bdMap_comp, show (fun j => f j ≫ dd.adjoint (g j)) = fun _ => 0 from funext h, bdMap_zero]

/-- **The orthogonal sum of the products of the summands**, when the products across summands vanish. -/
def tensorDecomp (hz : ∀ j k, j ≠ k → 𝟙 (A j ⊗ B k) = 0) :
    OrthDecomp dd (X ⊗ Y) n (fun j => A j ⊗ B j) where
  ι j := DX.ι j ⊗ₘ DY.ι j
  iso j := by rw [adjoint_tensorHom', tensorHom_comp_tensorHom, DX.iso, DY.iso, tensorHom_id, id_whiskerRight]
  orth j k h := by
    rw [adjoint_tensorHom', tensorHom_comp_tensorHom, DX.orth j k h, MonoidalPreadditive.zero_tensor]
  total := by
    have e : 𝟙 (X ⊗ Y) = ∑ j, ∑ k, (dd.adjoint (DX.ι j) ≫ DX.ι j) ⊗ₘ (dd.adjoint (DY.ι k) ≫ DY.ι k) := by
      rw [← id_tensorHom_id, ← DX.total, ← DY.total, sum_tensor]
      exact Finset.sum_congr rfl fun j _ => tensor_sum _ _ _
    rw [e]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single j, adjoint_tensorHom', tensorHom_comp_tensorHom]
    · intro k _ hk
      rw [← tensorHom_comp_tensorHom, ← Category.id_comp (DX.ι j ⊗ₘ DY.ι k),
        hz j k (Ne.symm hk), Limits.zero_comp, Limits.comp_zero]
    · intro h; exact absurd (Finset.mem_univ j) h

theorem tensorDecomp_ι (hz : ∀ j k, j ≠ k → 𝟙 (A j ⊗ B k) = 0) (j : Fin n) :
    (tensorDecomp DX DY hz).ι j = DX.ι j ⊗ₘ DY.ι j := rfl

end Block

/-! ### Flattened maps and half-braidings of the corners -/

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

variable {ι : Type} [Fintype ι] {o : ι → (𝟙_ C ⟶ 𝟙_ C)} [∀ κ, Fact (UnitProj d (o κ))]

local notation "dS" => DaggerKaroubi.monoidalDagger (symDagger d (oSum o))

local notation "dC" κ => DaggerKaroubi.monoidalDagger (Corner.dagger (d := d) (o := o κ))

variable (hsep : CornerSep o)

/-- **A flattened map of the corner of `o_κ`**, between the flattened ranges in the symmetric ranges of the sum. -/
def flatSM (κ : ι) {A B : TargetRanges (Corner.dagger (d := d) (o := o κ))} (f : A ⟶ B) :
    flatS o hsep κ A ⟶ flatS o hsep κ B :=
  symUnretagM (symRange_retag hsep κ) (Y := flatS o hsep κ A) (Y' := flatS o hsep κ B) (flatM (o κ) f)

variable {hsep}

theorem flatSM_comp (κ : ι) {A B E : TargetRanges (Corner.dagger (d := d) (o := o κ))} (f : A ⟶ B) (g : B ⟶ E) :
    flatSM hsep κ (f ≫ g) = flatSM hsep κ f ≫ flatSM hsep κ g := rfl

theorem flatSM_id (κ : ι) (A : TargetRanges (Corner.dagger (d := d) (o := o κ))) :
    flatSM hsep κ (𝟙 A) = 𝟙 _ := rfl

theorem flatSM_adjoint (κ : ι) {A B : TargetRanges (Corner.dagger (d := d) (o := o κ))} (f : A ⟶ B) :
    (dS).adjoint (flatSM hsep κ f) = flatSM hsep κ ((dC κ).adjoint f) := rfl

theorem flatSM_add (κ : ι) {A B : TargetRanges (Corner.dagger (d := d) (o := o κ))} (f g : A ⟶ B) :
    flatSM hsep κ (f + g) = flatSM hsep κ f + flatSM hsep κ g := rfl

theorem flatSM_zero (κ : ι) {A B : TargetRanges (Corner.dagger (d := d) (o := o κ))} :
    flatSM hsep κ (0 : A ⟶ B) = 0 := rfl

theorem flatSM_sum (κ : ι) {A B : TargetRanges (Corner.dagger (d := d) (o := o κ))} {κ' : Type*} (s : Finset κ')
    (f : κ' → (A ⟶ B)) : flatSM hsep κ (∑ k ∈ s, f k) = ∑ k ∈ s, flatSM hsep κ (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, flatSM_add, ih]

variable (hsep)

/-- **The flattened half-braiding of a half-braided range of the corner of `o_κ`**, through the symmetric ranges of
the sum. -/
def cornerHb (κ : ι) {A : TargetRanges (Corner.dagger (d := d) (o := o κ))}
    (H : HalfBraiding (dC κ) A) : HalfBraiding dS (flatS o hsep κ A) :=
  HalfBraiding.symUnretag (symRange_retag hsep κ) (A := flatS o hsep κ A)
    { hb := flatHb (o κ) H.hb
      natural := fun f => flatHb_natural H.natural f
      tensor := flatHb_tensor H.natural H.tensor
      unit := flatHb_unit H.natural H.unit
      unitary := flatHb_unitary H.unitary
      unitary' := flatHb_unitary' H.unitary' }

/-! ### Sums over the corners -/

variable (sums : HasOrthSums d)

/-- **The sum over the corners** of flattened ranges of the corners. -/
abbrev wObj (A : ∀ κ, TargetRanges (Corner.dagger (d := d) (o := o κ))) : TargetRanges (symDagger d (oSum o)) :=
  cornerSumObj o sums fun κ => flatS o hsep κ (A κ)

/-- The decomposition of a sum over the corners. -/
abbrev wDec (A : ∀ κ, TargetRanges (Corner.dagger (d := d) (o := o κ))) :
    OrthDecomp dS (wObj hsep sums A) _ (fun j => flatS o hsep (cornerEnum ι j) (A (cornerEnum ι j))) :=
  cornerSumDecomp o sums _

/-- **The sum over the corners of maps of the corners.** -/
def wMap {A B : ∀ κ, TargetRanges (Corner.dagger (d := d) (o := o κ))} (f : ∀ κ, A κ ⟶ B κ) :
    wObj hsep sums A ⟶ wObj hsep sums B :=
  bdMap (wDec hsep sums A) (wDec hsep sums B) fun j => flatSM hsep (cornerEnum ι j) (f (cornerEnum ι j))

variable {hsep sums}

theorem wMap_comp {A B E : ∀ κ, TargetRanges (Corner.dagger (d := d) (o := o κ))} (f : ∀ κ, A κ ⟶ B κ)
    (g : ∀ κ, B κ ⟶ E κ) : wMap hsep sums f ≫ wMap hsep sums g = wMap hsep sums (fun κ => f κ ≫ g κ) :=
  bdMap_comp _ _ _ _ _

theorem wMap_adjoint {A B : ∀ κ, TargetRanges (Corner.dagger (d := d) (o := o κ))} (f : ∀ κ, A κ ⟶ B κ) :
    (dS).adjoint (wMap hsep sums f) = wMap hsep sums (fun κ => (dC κ).adjoint (f κ)) :=
  bdMap_adjoint _ _ _

theorem wMap_eq_id {A : ∀ κ, TargetRanges (Corner.dagger (d := d) (o := o κ))} {f : ∀ κ, A κ ⟶ A κ}
    (hf : ∀ κ, f κ = 𝟙 (A κ)) : wMap hsep sums f = 𝟙 (wObj hsep sums A) := by
  unfold wMap
  refine bdMap_eq_id (wDec hsep sums A) (f := fun j => flatSM hsep (cornerEnum ι j) (f (cornerEnum ι j))) ?_
  intro j
  rw [hf (cornerEnum ι j)]
  rfl

theorem wMap_add {A B : ∀ κ, TargetRanges (Corner.dagger (d := d) (o := o κ))} (f g : ∀ κ, A κ ⟶ B κ) :
    wMap hsep sums (fun κ => f κ + g κ) = wMap hsep sums f + wMap hsep sums g := by
  unfold wMap
  rw [← bdMap_add]
  rfl

theorem wMap_zero {A B : ∀ κ, TargetRanges (Corner.dagger (d := d) (o := o κ))} :
    wMap hsep sums (fun κ => (0 : A κ ⟶ B κ)) = 0 := by
  unfold wMap
  rw [← bdMap_zero (wDec hsep sums A) (wDec hsep sums B)]
  rfl

theorem wMap_sum {A B : ∀ κ, TargetRanges (Corner.dagger (d := d) (o := o κ))} {κ' : Type*} (s : Finset κ')
    (f : κ' → ∀ κ, A κ ⟶ B κ) : wMap hsep sums (fun κ => ∑ k ∈ s, f k κ) = ∑ k ∈ s, wMap hsep sums (f k) := by
  unfold wMap
  rw [← bdMap_sum]
  congr 1
  funext j
  exact flatSM_sum _ _ _

theorem wMap_isometry {A B : ∀ κ, TargetRanges (Corner.dagger (d := d) (o := o κ))} {f : ∀ κ, A κ ⟶ B κ}
    (hf : ∀ κ, f κ ≫ (dC κ).adjoint (f κ) = 𝟙 _) :
    wMap hsep sums f ≫ (dS).adjoint (wMap hsep sums f) = 𝟙 _ := by
  rw [wMap_adjoint, wMap_comp]; exact wMap_eq_id hf

theorem wMap_orth {A A' B : ∀ κ, TargetRanges (Corner.dagger (d := d) (o := o κ))} {f : ∀ κ, A κ ⟶ B κ}
    {g : ∀ κ, A' κ ⟶ B κ} (h : ∀ κ, f κ ≫ (dC κ).adjoint (g κ) = 0) :
    wMap hsep sums f ≫ (dS).adjoint (wMap hsep sums g) = 0 :=
  bdMap_orth' _ _ _ fun j => (congrArg (flatSM hsep (cornerEnum ι j)) (h (cornerEnum ι j)) :)

/-- Products of the summands of two sums over distinct corners vanish. -/
theorem wObj_cross (A B : ∀ κ, TargetRanges (Corner.dagger (d := d) (o := o κ))) (j k : Fin (Fintype.card ι))
    (h : j ≠ k) :
    𝟙 (flatS o hsep (cornerEnum ι j) (A (cornerEnum ι j)) ⊗ flatS o hsep (cornerEnum ι k) (B (cornerEnum ι k))) = 0 :=
  flatS_tensor_zero hsep (cornerEnum_ne h) _ _

/-- **The sum over the corners of maps out of products of the corners.** -/
def wMap2 {A B E : ∀ κ, TargetRanges (Corner.dagger (d := d) (o := o κ))} (f : ∀ κ, A κ ⊗ B κ ⟶ E κ) :
    wObj hsep sums A ⊗ wObj hsep sums B ⟶ wObj hsep sums E :=
  bdMap (tensorDecomp (wDec hsep sums A) (wDec hsep sums B) (wObj_cross A B)) (wDec hsep sums E)
    fun j => flatSM hsep (cornerEnum ι j) (f (cornerEnum ι j))

theorem wMap2_isometry {A B E : ∀ κ, TargetRanges (Corner.dagger (d := d) (o := o κ))} {f : ∀ κ, A κ ⊗ B κ ⟶ E κ}
    (hf : ∀ κ, f κ ≫ (dC κ).adjoint (f κ) = 𝟙 _) :
    wMap2 (hsep := hsep) (sums := sums) f ≫ (dS).adjoint (wMap2 (hsep := hsep) (sums := sums) f) = 𝟙 _ :=
  bdMap_isometry _ _ fun j =>
    (congrArg (flatSM hsep (cornerEnum ι j)) (hf (cornerEnum ι j)) :)

theorem wMap2_orth {A B A' B' E : ∀ κ, TargetRanges (Corner.dagger (d := d) (o := o κ))}
    {f : ∀ κ, A κ ⊗ B κ ⟶ E κ} {g : ∀ κ, A' κ ⊗ B' κ ⟶ E κ}
    (h : ∀ κ, f κ ≫ (dC κ).adjoint (g κ) = 0) :
    wMap2 (hsep := hsep) (sums := sums) f ≫ (dS).adjoint (wMap2 (hsep := hsep) (sums := sums) g) = 0 :=
  bdMap_orth' _ _ _ fun j =>
    (congrArg (flatSM hsep (cornerEnum ι j)) (h (cornerEnum ι j)) :)

/-! ### The signed alphabet and the wire `Ex` of the sum -/

section Alphabet

variable (hsep sums) {Λ : Type} {Zk : ∀ κ, Λ → Corner d (o κ)}
  (U : ∀ κ, PairSetup (Corner.dagger (d := d) (o := o κ)) (Zk κ)) {Ι : Type} [Fintype Ι] (lt : Ι → Λ)

/-- The signed alphabet of the corner of `o_κ`. -/
abbrev cornerSigned (κ : ι) : SignedAlphabet (dC κ) Ι := (U κ).signedEx lt (corner_has_orth_sums sums)

/-- **The wire `Ex` of the sum and its dual**: the sums over the corners of the wires `Ex` of the corners. -/
abbrev wholeEx (b : Bool) : TargetRanges (symDagger d (oSum o)) :=
  wObj hsep sums fun κ => (U κ).letterEx lt (corner_has_orth_sums sums) b

/-- The decomposition of the odd wire of the sum into the odd parts. -/
def wholeLdecomp : OrthDecomp dS (wObj hsep sums fun κ => (U κ).Lobj lt (corner_has_orth_sums sums))
    (Fintype.card Ι) (fun k => wObj hsep sums fun κ => (U κ).negSummand lt k) where
  ι k := wMap hsep sums fun κ => ((U κ).Ldecomp lt (corner_has_orth_sums sums)).ι k
  iso k := wMap_isometry fun κ => ((U κ).Ldecomp lt (corner_has_orth_sums sums)).iso k
  orth k k' h := wMap_orth fun κ => ((U κ).Ldecomp lt (corner_has_orth_sums sums)).orth k k' h
  total := by
    simp only [wMap_adjoint, wMap_comp]
    rw [← wMap_sum]
    exact wMap_eq_id fun κ => ((U κ).Ldecomp lt (corner_has_orth_sums sums)).total

/-- **The signed alphabet of the sum**: every piece is the sum over the corners of the pieces of the corners. -/
def wholeSigned : SignedAlphabet dS Ι where
  z i := wObj hsep sums fun κ => (U κ).zObj lt i
  pos i := wObj hsep sums fun κ => (U κ).pieceOf lt i true
  neg i := wObj hsep sums fun κ => (U κ).pieceOf lt i false
  posInc i := wMap hsep sums fun κ => (U κ).posInc lt i
  negInc i := wMap hsep sums fun κ => (U κ).negInc lt i
  split i := by
    rw [wMap_adjoint, wMap_adjoint, wMap_comp, wMap_comp, ← wMap_add]
    exact wMap_eq_id fun κ => (cornerSigned sums U lt κ).split i
  D := wholeEx hsep sums U lt true
  posD i := wMap hsep sums fun κ => (U κ).exι lt (corner_has_orth_sums sums) (some (.inl i))
  posD_iso i := wMap_isometry fun κ => (U κ).exι_iso lt (corner_has_orth_sums sums) _
  nL := Fintype.card Ι
  oddEnum := PairSetup.letterEquiv (Γ := Ι)
  L := wObj hsep sums fun κ => (U κ).Lobj lt (corner_has_orth_sums sums)
  Ldecomp := wholeLdecomp hsep sums U lt
  nnD i j := wMap2 (A := fun κ => (U κ).pieceOf lt i false) (B := fun κ => (U κ).pieceOf lt j false)
    fun κ => (U κ).exι lt (corner_has_orth_sums sums) (some (.inr (i, j)))
  nnD_iso i j := wMap2_isometry fun κ => (U κ).exι_iso lt (corner_has_orth_sums sums) _
  nnD_orth i j i' j' h := wMap2_orth fun κ => (U κ).exι_orth lt (corner_has_orth_sums sums) _ _ (fun e => h (by
    simp only [Option.some.injEq, Sum.inr.injEq] at e
    exact e))
  pass X := (HalfBraiding.ofDecomp (wDec hsep sums fun κ => (U κ).Lobj lt (corner_has_orth_sums sums))
    fun j => cornerHb hsep (cornerEnum ι j) ((U (cornerEnum ι j)).Lhb lt (corner_has_orth_sums sums) true)).hb X
  pass_iso X := (HalfBraiding.ofDecomp (wDec hsep sums fun κ => (U κ).Lobj lt (corner_has_orth_sums sums))
    fun j => cornerHb hsep (cornerEnum ι j) ((U (cornerEnum ι j)).Lhb lt (corner_has_orth_sums sums) true)).unitary' X
  pass_iso' X := (HalfBraiding.ofDecomp (wDec hsep sums fun κ => (U κ).Lobj lt (corner_has_orth_sums sums))
    fun j => cornerHb hsep (cornerEnum ι j) ((U (cornerEnum ι j)).Lhb lt (corner_has_orth_sums sums) true)).unitary X

theorem wholeSigned_D : (wholeSigned hsep sums U lt).D = wholeEx hsep sums U lt true := rfl

/-- **The wire `Ex` and its dual are central letters of the sum**: the half-braidings of the corners, summed. -/
def wholeExLetters : CentralLetters (wholeEx hsep sums U lt) dS :=
  sumCentralLetters (wholeEx hsep sums U lt)
    (fun j b => flatS o hsep (cornerEnum ι j) ((U (cornerEnum ι j)).letterEx lt (corner_has_orth_sums sums) b))
    (fun b => wDec hsep sums fun κ => (U κ).letterEx lt (corner_has_orth_sums sums) b)
    (fun j b => cornerLetterHb hsep (cornerEnum ι j) ((U (cornerEnum ι j)).pairLettersEx lt
      (corner_has_orth_sums sums)) b)
    (fun j a b => cornerLetterHb_symm hsep (cornerEnum ι j) _ a b)
    (fun _ _ hjk _ _ => flatS_tensor_zero hsep (cornerEnum_ne hjk) _ _)

/-- **The cups of `Ex`**: the sums of the flattened cups of the corners. -/
def wholeExPair : ConjugatePair dS (wholeEx hsep sums U lt true) :=
  ConjugatePair.directSum
    (fun j => flatSPair hsep (cornerEnum ι j) ((U (cornerEnum ι j)).letterExPair lt (corner_has_orth_sums sums)))
    (wDec hsep sums fun κ => (U κ).letterEx lt (corner_has_orth_sums sums) true)
    (wDec hsep sums fun κ => (U κ).letterEx lt (corner_has_orth_sums sums) false)

theorem wholeExPair_dual : (wholeExPair hsep sums U lt).dual = wholeEx hsep sums U lt false := rfl

/-- **The cups of `Ex` are exchanged** by the exchange of the sum. -/
theorem wholeEx_exchanged :
    (wholeExPair hsep sums U lt).s ≫ (wholeExLetters hsep sums U lt).hb true (wholeEx hsep sums U lt false) =
      (wholeExPair hsep sums U lt).r :=
  directSum_exchanged _ _ _ _ fun j =>
    symRetagM_injective (symRange_retag hsep (cornerEnum ι j)) (by
      change (flatPair (o (cornerEnum ι j)) _).s ≫ (flatLetters (o (cornerEnum ι j)) _).hb true
        (flatR (o (cornerEnum ι j)) _) = (flatPair (o (cornerEnum ι j)) _).r
      rw [flatLetters_hb]
      exact (Category.assoc _ _ _).trans (congrArg (fun g => flatUnitπ (o (cornerEnum ι j)) ≫
        flatM (o (cornerEnum ι j)) g) ((U (cornerEnum ι j)).letterEx_exchanged lt (corner_has_orth_sums sums))))

/-- **Both zigzag identities for the cups of `Ex`.** -/
theorem wholeEx_conjugateCups :
    ConjugateCups (TargetRanges (symDagger d (oSum o))) dS (wholeEx hsep sums U lt)
      (wholeExPair hsep sums U lt).r (wholeExPair hsep sums U lt).s :=
  ConjugatePair.cups (wholeExPair hsep sums U lt)

end Alphabet

end SymPlGH.Paper.OddMoment
