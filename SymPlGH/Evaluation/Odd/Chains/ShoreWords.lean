module

public import SymPlGH.Evaluation.Odd.Chains.ShoreAssembly
public import SymPlGH.Evaluation.Odd.Chains.WordLift
public import SymPlGH.Evaluation.Odd.Chains.RangeLetters

/-!
# The inputs of Section 15 read in the word category of the support pair (Section 15)

Section 15 (a word is a tensor word `T = T_1 … T_n`, kept with its `K`-cuts; a supported actual map is the
restriction of an actual map to the ranges of actual orthogonal projections at its two ends; the palette has whole
finite type at every typed boundary) and Section 44 (a full chain at every old position on each shore).

The structures of Section 15 are proved in the opened category `C` (the bimodules over the reference);
whole finite type is a statement about the actual maps between words. Shores on one wire (`Shores`: a wire, a
dimension function and a family of shores indexed by `σ`) give letters (`ShoreLetter σ`: the wire `W`, its dual,
and on each shore `M`, `Mᵛ`, `D`, `P`, `N`) read by the objects of the shores (`Shores.read`), so every object of a
shore is the reading of a word and every map of a shore is a map of the word category with the same underlying map:

* `Shores.liftEA`, `liftProbe`, `liftSeed`, `liftRight`, `liftDagger`, `liftWire`, `liftSquares`, `liftDim`:
  the structures of one shore and of the wire, with the same maps; `Shores.shoreToWords`: one shore in the word
  category, for an actual class there in which its inputs are actual (`Shores.ShoreActual`);
* `Shores.inputs`: the inputs of Section 15 in the word category from two shores of the words, with the wire and the
  positions of the shores; `Shores.inputsCore` the same without the resolutions of the identity by the positions;
* `Shores.rangeAct`, `Shores.rangeAct_finite`: the letters as ranges of actual projections on words in base
  letters (`RangeLetterData`), the supported actual maps, and their whole finite type from that of the base.

The inputs of Section 15 in `C` (`SupportPairPre`: with any actual class, without finite type) are the shores indexed by
`Bool` (`false` the left one; `SupportPairLetter`, `r195Read`); on them:

* `liftEA`, `liftProbe`, …, `shoreToWords`, `r195ToWords`: the inputs of Section 15 in the word category, for an actual
  class there in which the inputs are actual and which has whole finite type;
* `r195Act`, `r195Act_finite`: the supported actual maps;
* `exists_chainData_words`: the one-shore chains in the word category.

`SupportPairPreCore` is `SupportPairPre` without the resolutions of the identity by the positions (Section 15 at
one specified pair of slots); its shores (`SupportPairPreCore.toShores`) are read by the same letters, and
`SupportPairPreCore.toWords`, `exists_chainCore_words` give the inputs and the one-shore chains (`ChainCore`) in the word
category.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains.ReadWords

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Spaces
open EndAlgebra EndAlgebra.FrobeniusProbe

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

section Pack

variable {act' : ActualClass d} {Wi : WireData d} {dim : DimData d}

/-- One shore with its own and opposite positions. -/
structure ShorePack (act' : ActualClass d) (Wi : WireData d) (dim : DimData d) where
  ho : ℕ
  hp : ℕ
  own : Fin ho → (𝟙_ C ⟶ 𝟙_ C)
  opp : Fin hp → (𝟙_ C ⟶ 𝟙_ C)
  S : ShoreData act' Wi dim own opp

end Pack

/-- **The letters of shores on one wire**: the wire, its dual, and on each shore `s` the cut wire, its dual, the
probe, the descended probe and the neutral algebra. -/
inductive ShoreLetter (σ : Type) : Type
  | W
  | Wd
  | M (s : σ)
  | Md (s : σ)
  | D (s : σ)
  | P (s : σ)
  | N (s : σ)

variable {act' : ActualClass d}

/-- **Shores on one wire**: a wire with a dimension function and a family of shores on it, indexed by `σ`. -/
structure Shores (act' : ActualClass d) (σ : Type) where
  Wi : WireData d
  dim : DimData d
  sh : σ → ShorePack act' Wi dim

namespace Shores

variable {σ : Type} (Sh : Shores act' σ)

/-- **The reading of the letters** by the objects of the shores. -/
def read : ShoreLetter σ → C
  | .W => Sh.Wi.W
  | .Wd => Sh.Wi.Wd
  | .M s => (Sh.sh s).S.A.M
  | .Md s => (Sh.sh s).S.A.Md
  | .D s => (Sh.sh s).S.X.DF.obj
  | .P s => (Sh.sh s).S.X.P
  | .N s => (Sh.sh s).S.Rd.N.obj

/-- An endomorphism of the unit of `C` as an endomorphism of the empty word. -/
abbrev hmU (z : 𝟙_ C ⟶ 𝟙_ C) : 𝟙_ (Words Sh.read) ⟶ 𝟙_ (Words Sh.read) := hm z

variable (s : σ)

/-- The neutral algebra of a shore, in the word category. -/
def liftN : FrobeniusAlgebra (dagger Sh.read d) where
  obj := .letter (.N s)
  mul := hm (Sh.sh s).S.Rd.N.mul
  unit := hm (Sh.sh s).S.Rd.N.unit
  mul_assoc := by ext; exact (Sh.sh s).S.Rd.N.mul_assoc
  unit_mul := by ext; exact (Sh.sh s).S.Rd.N.unit_mul
  mul_unit := by ext; exact (Sh.sh s).S.Rd.N.mul_unit
  special := by ext; exact (Sh.sh s).S.Rd.N.special
  frobenius := by ext; exact (Sh.sh s).S.Rd.N.frobenius

/-- The probe algebra of a shore, in the word category. -/
def liftD : FrobeniusAlgebra (dagger Sh.read d) where
  obj := .letter (.D s)
  mul := hm (Sh.sh s).S.X.DF.mul
  unit := hm (Sh.sh s).S.X.DF.unit
  mul_assoc := by ext; exact (Sh.sh s).S.X.DF.mul_assoc
  unit_mul := by ext; exact (Sh.sh s).S.X.DF.unit_mul
  mul_unit := by ext; exact (Sh.sh s).S.X.DF.mul_unit
  special := by ext; exact (Sh.sh s).S.X.DF.special
  frobenius := by ext; exact (Sh.sh s).S.X.DF.frobenius

/-- The endomorphism algebra `E = M Mᵛ` of a shore, in the word category. -/
def liftEA : EndAlgebra (dagger Sh.read d) where
  M := .letter (.M s)
  Md := .letter (.Md s)
  ev := hm (Sh.sh s).S.A.ev
  unit := hm (Sh.sh s).S.A.unit

/-- The lifted endomorphism algebra of a shore satisfies the algebra laws. -/
theorem liftEA_laws : (Sh.liftEA s).Laws where
  mul_assoc := by ext; exact (Sh.sh s).S.hl.mul_assoc
  unit_mul := by ext; exact (Sh.sh s).S.hl.unit_mul
  mul_unit := by ext; exact (Sh.sh s).S.hl.mul_unit
  special := by ext; exact (Sh.sh s).S.hl.special
  frobenius := by ext; exact (Sh.sh s).S.hl.frobenius

/-- The lifted endomorphism algebra of a shore satisfies the snake identity. -/
theorem liftEA_snake : (Sh.liftEA s).Snake := by
  have h := (Sh.sh s).S.hs
  unfold EndAlgebra.Snake at *; ext; exact h

/-- The lifted endomorphism algebra of a shore has a normalized evaluation. -/
theorem liftEA_evNorm : (Sh.liftEA s).EvNorm := by
  have h := (Sh.sh s).S.he
  unfold EndAlgebra.EvNorm at *; ext; exact h

/-- The probe of a shore, in the word category. -/
def liftProbe : (Sh.liftEA s).FrobeniusProbe (Sh.liftEA_laws s) (Sh.liftEA_snake s) where
  DF := Sh.liftD s
  c := ⟨hm (Sh.sh s).S.X.c.map, by ext; exact (Sh.sh s).S.X.c.unitary_left,
    by ext; exact (Sh.sh s).S.X.c.unitary_right⟩
  c_mul := by ext; exact (Sh.sh s).S.X.c_mul
  c_unit := by ext; exact (Sh.sh s).S.X.c_unit
  c_comul := by ext; exact (Sh.sh s).S.X.c_comul
  c_Dmul := by ext; exact (Sh.sh s).S.X.c_Dmul
  c_Dunit := by ext; exact (Sh.sh s).S.X.c_Dunit
  P := .letter (.P s)
  ι := hm (Sh.sh s).S.X.ι
  iso := by ext; exact (Sh.sh s).S.X.iso
  range := by ext; exact (Sh.sh s).S.X.range

/-- The seed data of a shore, in the word category. -/
def liftSeed : (Sh.liftProbe s).SeedData where
  p := hm (Sh.sh s).S.G.p
  v := hm (Sh.sh s).S.G.v
  sv := hm (Sh.sh s).S.G.sv
  v_norm := by ext; exact (Sh.sh s).S.G.v_norm
  v_supp := by ext; exact (Sh.sh s).S.G.v_supp
  sv_act := by ext; exact (Sh.sh s).S.G.sv_act
  sv_fixed := by ext; exact (Sh.sh s).S.G.sv_fixed
  D_supp := by ext; exact (Sh.sh s).S.G.D_supp

/-- The right-action data of a shore, in the word category. -/
def liftRight : (Sh.liftProbe s).RightActionData where
  N := Sh.liftN s
  r := hm (Sh.sh s).S.Rd.r
  φ := hm (Sh.sh s).S.Rd.φ
  r_assoc := by ext; exact (Sh.sh s).S.Rd.r_assoc
  r_unit := by ext; exact (Sh.sh s).S.Rd.r_unit
  φ_linear := by ext; exact (Sh.sh s).S.Rd.φ_linear
  φ_coiso := by ext; exact (Sh.sh s).S.Rd.φ_coiso
  π := hm (Sh.sh s).S.Rd.π
  theta_eq := by ext; exact (Sh.sh s).S.Rd.theta_eq
  c_pi := by ext; exact (Sh.sh s).S.Rd.c_pi

/-- The dagger of the right action of a shore, in the word category. -/
def liftDagger : (Sh.liftRight s).Dagger where
  r_dagger := by ext; exact (Sh.sh s).S.Dg.r_dagger
  s := (Sh.sh s).S.Dg.s
  unit_phi := by ext; exact (Sh.sh s).S.Dg.unit_phi

/-- The wire of the chains, in the word category. -/
def liftWire : WireData (dagger Sh.read d) where
  W := .letter .W
  Wd := .letter .Wd
  cup := hm Sh.Wi.cup
  cap := hm Sh.Wi.cap
  snake_W := by ext; exact Sh.Wi.snake_W
  snake_Wd := by ext; exact Sh.Wi.snake_Wd
  seed := hm Sh.Wi.seed
  seed_iso := by ext; exact Sh.Wi.seed_iso

/-- The chain squares of a shore, in the word category. -/
def liftSquares : ChainSquares (Sh.liftSeed s) (Sh.liftRight s) Sh.liftWire where
  Γ := hm (Sh.sh s).S.CS.Γ
  hΓ := by ext; exact (Sh.sh s).S.CS.hΓ
  ι := hm (Sh.sh s).S.CS.ι
  ι_iso := by ext; exact (Sh.sh s).S.CS.ι_iso
  h := (Sh.sh s).S.CS.h
  ι_range := by ext; exact (Sh.sh s).S.CS.ι_range
  sv := (Sh.sh s).S.CS.sv
  seed_rel := by ext; exact (Sh.sh s).S.CS.seed_rel
  mate_unitary := ⟨by ext; exact (Sh.sh s).S.CS.mate_unitary.1,
    by ext; exact (Sh.sh s).S.CS.mate_unitary.2⟩

/-- The dimensions of the readings of words. -/
def liftDim : DimData (dagger Sh.read d) where
  dim u := Sh.dim.dim (Words.real Sh.read u)
  unitary_of_isometry f hf h := by
    ext
    exact Sh.dim.unitary_of_isometry f.hom (congrArg InducedCategory.Hom.hom hf) h

/-- **The actuality of the inputs of one shore**, in the word category (Section 15). -/
structure ShoreActual (act : ActualClass (dagger Sh.read d)) : Prop where
  c : (Sh.liftProbe s).c.map ∈ act.actual
  ev : (Sh.liftEA s).ev ∈ act.actual
  ι : (Sh.liftProbe s).ι ∈ act.actual
  Dmul : (Sh.liftProbe s).DF.mul ∈ act.actual
  Dunit : (Sh.liftProbe s).DF.unit ∈ act.actual
  v : (Sh.liftSeed s).v ∈ act.actual
  r : (Sh.liftRight s).r ∈ act.actual
  φ : (Sh.liftRight s).φ ∈ act.actual
  Nunit : (Sh.liftRight s).N.unit ∈ act.actual
  W : (Sh.liftSquares s).ι ∈ act.actual

/-- **One shore, in the word category.** -/
def shoreToWords (act : ActualClass (dagger Sh.read d)) (ha : Sh.ShoreActual s act) :
    ShoreData act Sh.liftWire Sh.liftDim (fun i => Sh.hmU ((Sh.sh s).own i))
      (fun j => Sh.hmU ((Sh.sh s).opp j)) where
  A := Sh.liftEA s
  hl := Sh.liftEA_laws s
  hs := Sh.liftEA_snake s
  he := Sh.liftEA_evNorm s
  X := Sh.liftProbe s
  G := Sh.liftSeed s
  Rd := Sh.liftRight s
  Dg := Sh.liftDagger s
  free := (Sh.sh s).S.free
  CS := Sh.liftSquares s
  M_supp := by ext; exact (Sh.sh s).S.M_supp
  p_fixed := by
    obtain ⟨t, h1, h2⟩ := (Sh.sh s).S.p_fixed
    exact ⟨hm t, by ext; exact h1, by ext; exact h2⟩
  opp_fixed k := by
    obtain ⟨t, h1, h2⟩ := (Sh.sh s).S.opp_fixed k
    exact ⟨hm t, by ext; exact h1, by ext; exact h2⟩
  own_N i := by
    have h := (Sh.sh s).S.own_N i
    unfold UnitCommutes at *; ext; exact h
  own_D i := by
    have h := (Sh.sh s).S.own_D i
    unfold UnitCommutes at *; ext; exact h
  h' := (Sh.sh s).S.h'
  full := by ext; exact (Sh.sh s).S.full
  e := hm (Sh.sh s).S.e
  split := by ext; exact (Sh.sh s).S.split
  c_actual := ha.c
  ev_actual := ha.ev
  ι_actual := ha.ι
  Dmul_actual := ha.Dmul
  Dunit_actual := ha.Dunit
  v_actual := ha.v
  r_actual := ha.r
  φ_actual := ha.φ
  Nunit_actual := ha.Nunit
  W_actual := ha.W

/-- The underlying map, as an additive map. -/
def homAdd (X Y : Words Sh.read) : (X ⟶ Y) →+ (Words.real Sh.read X ⟶ Words.real Sh.read Y) where
  toFun f := f.hom
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Lifts of orthogonal idempotent scalars are orthogonal idempotents. -/
theorem lift_idem {n : ℕ} (z : Fin n → (𝟙_ C ⟶ 𝟙_ C))
    (h : ∀ i j, z i ≫ z j = if i = j then z i else 0) (i j : Fin n) :
    Sh.hmU (z i) ≫ Sh.hmU (z j) = if i = j then Sh.hmU (z i) else 0 := by
  ext
  change z i ≫ z j = (if i = j then Sh.hmU (z i) else 0).hom
  rw [h]
  split_ifs <;> rfl

/-- Lifts of scalars summing to one sum to the identity. -/
theorem lift_sum {n : ℕ} (z : Fin n → (𝟙_ C ⟶ 𝟙_ C)) (h : ∑ i, z i = 𝟙 (𝟙_ C)) :
    ∑ i, Sh.hmU (z i) = 𝟙 _ := by
  ext
  change (Sh.homAdd _ _) (∑ i, Sh.hmU (z i)) = _
  rw [map_sum]
  exact h

/-- **The inputs of Section 15 in the word category of the shores, positions without the resolution of the identity**
(Section 15): the wire, the dimensions and positions `zL`, `zR` of `C` read in the words, two
shores of the words with these positions, an actual class of the words in which the wire and the positions are
actual, and whole finite type. -/
def inputsCore (act : ActualClass (dagger Sh.read d))
    (cup_actual : Sh.liftWire.cup ∈ act.actual) (cap_actual : Sh.liftWire.cap ∈ act.actual)
    (seed_actual : Sh.liftWire.seed ∈ act.actual) {hL hR : ℕ} {zL : Fin hL → (𝟙_ C ⟶ 𝟙_ C)}
    {zR : Fin hR → (𝟙_ C ⟶ 𝟙_ C)} (zL_idem : ∀ i j, zL i ≫ zL j = if i = j then zL i else 0)
    (zR_idem : ∀ i j, zR i ≫ zR j = if i = j then zR i else 0)
    (zL_actual : ∀ i, Sh.hmU (zL i) ∈ act.actual) (zR_actual : ∀ j, Sh.hmU (zR j) ∈ act.actual)
    (left : ShoreData act Sh.liftWire Sh.liftDim (fun i => Sh.hmU (zL i)) (fun j => Sh.hmU (zR j)))
    (right : ShoreData act Sh.liftWire Sh.liftDim (fun j => Sh.hmU (zR j)) (fun i => Sh.hmU (zL i)))
    (finite : ActualFiniteRays act) :
    SupportPairInputsCore (dagger Sh.read d) act where
  Wi := Sh.liftWire
  cup_actual := cup_actual
  cap_actual := cap_actual
  seed_actual := seed_actual
  hL := hL
  hR := hR
  zL i := Sh.hmU (zL i)
  zR j := Sh.hmU (zR j)
  zL_idem := Sh.lift_idem zL zL_idem
  zR_idem := Sh.lift_idem zR zR_idem
  zL_actual := zL_actual
  zR_actual := zR_actual
  dim := Sh.liftDim
  left := left
  right := right
  finite := finite

/-- **The inputs of Section 15 in the word category of the shores** (Section 15): the wire, the dimensions and positions
`zL`, `zR` of `C` read in the words, two shores of the words with these positions, an actual class of the words in
which the wire and the positions are actual, and whole finite type. -/
def inputs (act : ActualClass (dagger Sh.read d))
    (cup_actual : Sh.liftWire.cup ∈ act.actual) (cap_actual : Sh.liftWire.cap ∈ act.actual)
    (seed_actual : Sh.liftWire.seed ∈ act.actual) {hL hR : ℕ} {zL : Fin hL → (𝟙_ C ⟶ 𝟙_ C)}
    {zR : Fin hR → (𝟙_ C ⟶ 𝟙_ C)} (zL_idem : ∀ i j, zL i ≫ zL j = if i = j then zL i else 0)
    (zR_idem : ∀ i j, zR i ≫ zR j = if i = j then zR i else 0)
    (zL_sum : ∑ i, zL i = 𝟙 (𝟙_ C)) (zR_sum : ∑ j, zR j = 𝟙 (𝟙_ C))
    (zL_actual : ∀ i, Sh.hmU (zL i) ∈ act.actual) (zR_actual : ∀ j, Sh.hmU (zR j) ∈ act.actual)
    (left : ShoreData act Sh.liftWire Sh.liftDim (fun i => Sh.hmU (zL i)) (fun j => Sh.hmU (zR j)))
    (right : ShoreData act Sh.liftWire Sh.liftDim (fun j => Sh.hmU (zR j)) (fun i => Sh.hmU (zL i)))
    (finite : ActualFiniteRays act) :
    SupportPairInputs (dagger Sh.read d) act where
  toSupportPairInputsCore := Sh.inputsCore act cup_actual cap_actual seed_actual zL_idem zR_idem zL_actual zR_actual left
    right finite
  zL_sum := Sh.lift_sum zL zL_sum
  zR_sum := Sh.lift_sum zR zR_sum

end Shores

/-- **The inputs of Section 15 without whole finite type, positions without the resolution of the identity**
(Section 15 at one specified pair of slots): the data and laws of `SupportPairInputsCore` (the wire, the
positions, the dimensions and the two shores) for an actual class of `C` that need not have finite type. -/
structure SupportPairPreCore (d : MonoidalDagger C) (act : ActualClass d) where
  Wi : WireData d
  cup_actual : Wi.cup ∈ act.actual
  cap_actual : Wi.cap ∈ act.actual
  seed_actual : Wi.seed ∈ act.actual
  hL : ℕ
  hR : ℕ
  zL : Fin hL → (𝟙_ C ⟶ 𝟙_ C)
  zR : Fin hR → (𝟙_ C ⟶ 𝟙_ C)
  zL_idem : ∀ i j, zL i ≫ zL j = if i = j then zL i else 0
  zR_idem : ∀ i j, zR i ≫ zR j = if i = j then zR i else 0
  zL_actual : ∀ i, zL i ∈ act.actual
  zR_actual : ∀ j, zR j ∈ act.actual
  dim : DimData d
  left : ShoreData act Wi dim zL zR
  right : ShoreData act Wi dim zR zL

/-- **The inputs of Section 15 without whole finite type**: the data and laws of `SupportPairInputs` (the wire,
the positions, the dimensions and the two shores) for an actual class of `C` that need not have
finite type (for instance all maps of `C`); finite type is then a property of the word category. -/
structure SupportPairPre (d : MonoidalDagger C) (act : ActualClass d) extends SupportPairPreCore d act where
  zL_sum : ∑ i, zL i = 𝟙 (𝟙_ C)
  zR_sum : ∑ j, zR j = 𝟙 (𝟙_ C)

/-- The inputs of Section 15 without their finite type. -/
def SupportPairInputs.toPre {act : ActualClass d} (I : SupportPairInputs d act) : SupportPairPre d act where
  Wi := I.Wi
  cup_actual := I.cup_actual
  cap_actual := I.cap_actual
  seed_actual := I.seed_actual
  hL := I.hL
  hR := I.hR
  zL := I.zL
  zR := I.zR
  zL_idem := I.zL_idem
  zR_idem := I.zR_idem
  zL_actual := I.zL_actual
  zR_actual := I.zR_actual
  dim := I.dim
  left := I.left
  right := I.right
  zL_sum := I.zL_sum
  zR_sum := I.zR_sum

/-- **The letters of the support pair**: the letters of its two shores (`false` the left one). -/
abbrev SupportPairLetter : Type := ShoreLetter Bool

/-- The two shores of the inputs. -/
def SupportPairPreCore.shoreAt (I : SupportPairPreCore d act') : Bool → ShorePack act' I.Wi I.dim
  | false => ⟨I.hL, I.hR, I.zL, I.zR, I.left⟩
  | true => ⟨I.hR, I.hL, I.zR, I.zL, I.right⟩

/-- The two shores of the inputs. -/
abbrev shoreAt (I : SupportPairPre d act') : Bool → ShorePack act' I.Wi I.dim := I.toSupportPairPreCore.shoreAt

/-- The two shores of the inputs on their wire. -/
abbrev SupportPairPreCore.toShores (I : SupportPairPreCore d act') : Shores act' Bool := ⟨I.Wi, I.dim, I.shoreAt⟩

/-- **The reading of the letters** by the objects of the inputs. -/
abbrev r195Read (I : SupportPairPre d act') : SupportPairLetter → C := I.toShores.read

variable (I : SupportPairPre d act') (s : Bool)

/-- An endomorphism of the unit of `C` as an endomorphism of the empty word. -/
abbrev hmU (z : 𝟙_ C ⟶ 𝟙_ C) : 𝟙_ (Words (r195Read I)) ⟶ 𝟙_ (Words (r195Read I)) := hm z

/-- The neutral algebra of a shore, in the word category. -/
abbrev liftN : FrobeniusAlgebra (dagger (r195Read I) d) := I.toShores.liftN s

/-- The probe algebra of a shore, in the word category. -/
abbrev liftD : FrobeniusAlgebra (dagger (r195Read I) d) := I.toShores.liftD s

/-- The endomorphism algebra `E = M Mᵛ` of a shore, in the word category. -/
abbrev liftEA : EndAlgebra (dagger (r195Read I) d) := I.toShores.liftEA s

/-- The lifted endomorphism algebra of the input satisfies the algebra laws. -/
theorem liftEA_laws : (liftEA I s).Laws := I.toShores.liftEA_laws s

/-- The lifted endomorphism algebra of the input satisfies the snake identity. -/
theorem liftEA_snake : (liftEA I s).Snake := I.toShores.liftEA_snake s

/-- The lifted endomorphism algebra at a shore of the input has a normalized evaluation. -/
theorem liftEA_evNorm : (liftEA I s).EvNorm := I.toShores.liftEA_evNorm s

/-- The probe of a shore, in the word category. -/
abbrev liftProbe : (liftEA I s).FrobeniusProbe (liftEA_laws I s) (liftEA_snake I s) := I.toShores.liftProbe s

/-- The seed data of a shore, in the word category. -/
abbrev liftSeed : (liftProbe I s).SeedData := I.toShores.liftSeed s

/-- The right-action data of a shore, in the word category. -/
abbrev liftRight : (liftProbe I s).RightActionData := I.toShores.liftRight s

/-- The dagger of the right action of a shore, in the word category. -/
abbrev liftDagger : (liftRight I s).Dagger := I.toShores.liftDagger s

/-- The wire of the chains, in the word category. -/
abbrev liftWire : WireData (dagger (r195Read I) d) := I.toShores.liftWire

/-- The chain squares of a shore, in the word category. -/
abbrev liftSquares : ChainSquares (liftSeed I s) (liftRight I s) (liftWire I) := I.toShores.liftSquares s

/-- The dimensions of the readings of words. -/
abbrev liftDim : DimData (dagger (r195Read I) d) := I.toShores.liftDim

/-- **The actuality of the inputs of one shore**, in the word category (Section 15). -/
abbrev ShoreActual (act : ActualClass (dagger (r195Read I) d)) : Prop := I.toShores.ShoreActual s act

/-- **One shore of the support pair, in the word category.** -/
abbrev shoreToWords (act : ActualClass (dagger (r195Read I) d)) (ha : ShoreActual I s act) :
    ShoreData act (liftWire I) (liftDim I) (fun i => hmU I ((shoreAt I s).own i))
      (fun j => hmU I ((shoreAt I s).opp j)) :=
  I.toShores.shoreToWords s act ha

/-- The underlying map, as an additive map. -/
abbrev homAdd (X Y : Words (r195Read I)) :
    (X ⟶ Y) →+ (Words.real (r195Read I) X ⟶ Words.real (r195Read I) Y) :=
  I.toShores.homAdd X Y

/-- Lifts of orthogonal idempotent scalars are orthogonal idempotents. -/
theorem lift_idem {n : ℕ} (z : Fin n → (𝟙_ C ⟶ 𝟙_ C))
    (h : ∀ i j, z i ≫ z j = if i = j then z i else 0) (i j : Fin n) :
    hmU I (z i) ≫ hmU I (z j) = if i = j then hmU I (z i) else 0 :=
  I.toShores.lift_idem z h i j

/-- Lifts of scalars summing to one sum to the identity. -/
theorem lift_sum {n : ℕ} (z : Fin n → (𝟙_ C ⟶ 𝟙_ C)) (h : ∑ i, z i = 𝟙 (𝟙_ C)) :
    ∑ i, hmU I (z i) = 𝟙 _ :=
  I.toShores.lift_sum z h

/-- **The inputs of Section 15 in the word category** (Section 15): the inputs of `C` read by the letters of
the support pair, with an actual class of the words in which the inputs are actual, and whole finite
type. -/
abbrev r195ToWords (act : ActualClass (dagger (r195Read I) d))
    (cup_actual : (liftWire I).cup ∈ act.actual) (cap_actual : (liftWire I).cap ∈ act.actual)
    (seed_actual : (liftWire I).seed ∈ act.actual)
    (zL_actual : ∀ i, hmU I (I.zL i) ∈ act.actual) (zR_actual : ∀ j, hmU I (I.zR j) ∈ act.actual)
    (left : ShoreActual I false act) (right : ShoreActual I true act)
    (finite : ActualFiniteRays act) :
    SupportPairInputs (dagger (r195Read I) d) act :=
  I.toShores.inputs act cup_actual cap_actual seed_actual I.zL_idem I.zR_idem I.zL_sum I.zR_sum zL_actual
    zR_actual (shoreToWords I false act left) (shoreToWords I true act right) finite

/-- **The inputs of Section 15 in the word category, positions without the resolution of the
identity** (Section 15): the
inputs of `C` read by the letters of the support pair, with an actual class of the
words in which the inputs are actual, and whole finite type. -/
abbrev SupportPairPreCore.toWords (J : SupportPairPreCore d act') (act : ActualClass (dagger J.toShores.read d))
    (cup_actual : J.toShores.liftWire.cup ∈ act.actual) (cap_actual : J.toShores.liftWire.cap ∈ act.actual)
    (seed_actual : J.toShores.liftWire.seed ∈ act.actual)
    (zL_actual : ∀ i, J.toShores.hmU (J.zL i) ∈ act.actual) (zR_actual : ∀ j, J.toShores.hmU (J.zR j) ∈ act.actual)
    (left : J.toShores.ShoreActual false act) (right : J.toShores.ShoreActual true act)
    (finite : ActualFiniteRays act) :
    SupportPairInputsCore (dagger J.toShores.read d) act :=
  J.toShores.inputsCore act cup_actual cap_actual seed_actual J.zL_idem J.zR_idem zL_actual zR_actual
    (J.toShores.shoreToWords false act left) (J.toShores.shoreToWords true act right) finite

section Ranges

variable {L₀ : Type} {read₀ : L₀ → C} (act₀ : ActualClass (dagger read₀ d))

/-- **An object as a range letter** (Section 15; a supported actual map is the restriction of an actual
map to the ranges of actual orthogonal projections): an isometry into the reading of a word in the
base letters whose range projection is actual. -/
structure RangeLetterData (X : C) where
  base : Word L₀
  j : X ⟶ Words.real read₀ base
  iso : j ≫ d.adjoint j = 𝟙 X
  proj : (InducedCategory.homMk (d.adjoint j ≫ j) : @Quiver.Hom (Words read₀) _ base base) ∈
    act₀.actual

/-- **The supported actual maps** on the words in the letters of shores. -/
abbrev Shores.rangeAct {σ : Type} (Sh : Shores act' σ) (rl : ∀ a, RangeLetterData act₀ (Sh.read a)) :
    ActualClass (dagger Sh.read d) :=
  rangeLetterAct act₀ Sh.read (fun a => (rl a).base) (fun a => (rl a).j) (fun a => (rl a).iso)
    (fun a => (rl a).proj)

/-- Finiteness of the actual rays passes to the actual class with range letters of the shores. -/
theorem Shores.rangeAct_finite {σ : Type} (Sh : Shores act' σ) (rl : ∀ a, RangeLetterData act₀ (Sh.read a))
    (h : ActualFiniteRays act₀) : ActualFiniteRays (Sh.rangeAct act₀ rl) :=
  rangeLetterAct_finite act₀ _ _ _ _ _ h

/-- **The supported actual maps** on the words in the letters of the support pair. -/
abbrev r195Act (rl : ∀ a, RangeLetterData act₀ (r195Read I a)) :
    ActualClass (dagger (r195Read I) d) :=
  I.toShores.rangeAct act₀ rl

/-- Finiteness of the actual rays passes to the actual class with range letters of the input. -/
theorem r195Act_finite (rl : ∀ a, RangeLetterData act₀ (r195Read I a))
    (h : ActualFiniteRays act₀) : ActualFiniteRays (r195Act I act₀ rl) :=
  I.toShores.rangeAct_finite act₀ rl h

end Ranges

end SymPlGH.Evaluation.Odd.Chains.ReadWords
