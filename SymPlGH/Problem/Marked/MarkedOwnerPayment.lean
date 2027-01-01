module

public import SymPlGH.Problem.Marked.MarkedOwnerCut

/-!
# Exact field payment on marked owner cuts

A recipe records the original marked generators. Its wire connections
respect the shores and order of both cuts, including for changes of
bracketing. Cut scales are ratios of coordinate lengths. They cancel at
a sequential join, leaving a product of exact field multipliers.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedOwnerCut

open SymPlGH CategoryTheory MonoidalCategory
open scoped Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {embed : P.field.K →+* ℂ}

local notation "E" => MarkedOwnerCut.Category R embed
local notation "D[" X "," Y "]" => MixedMatrixDiagram (Placement R) X Y

/-- Only the empty cut has a structural identity. Occupied identities
are paid marked projectors. Inverse structural arrows only restore the
order of parentheses and units. -/
inductive OrderedRecipe : {X Y : MixedMatrixWord} →
    MarkedOwnerCut X → MarkedOwnerCut Y → D[X,Y] → Prop
  | generator {X Y} (g : Placement R X Y) : OrderedRecipe g.input g.output (.generator g)
  | empty : OrderedRecipe .empty .empty (.identity .empty)
  | associate {X Y Z} (a : MarkedOwnerCut X) (b : MarkedOwnerCut Y) (c : MarkedOwnerCut Z) :
      OrderedRecipe ((a.pair b).pair c) (a.pair (b.pair c)) (.associate X Y Z)
  | associateInv {X Y Z} (a : MarkedOwnerCut X) (b : MarkedOwnerCut Y) (c : MarkedOwnerCut Z) :
      OrderedRecipe (a.pair (b.pair c)) ((a.pair b).pair c) (.adjoint (.associate X Y Z))
  | leftUnit {X} (a : MarkedOwnerCut X) :
      OrderedRecipe (.pair .empty a) a (.leftUnit X)
  | leftUnitInv {X} (a : MarkedOwnerCut X) :
      OrderedRecipe a (.pair .empty a) (.adjoint (.leftUnit X))
  | rightUnit {X} (a : MarkedOwnerCut X) :
      OrderedRecipe (.pair a .empty) a (.rightUnit X)
  | rightUnitInv {X} (a : MarkedOwnerCut X) :
      OrderedRecipe a (.pair a .empty) (.adjoint (.rightUnit X))
  | compose {X Y Z} {a : MarkedOwnerCut X} {b : MarkedOwnerCut Y} {c : MarkedOwnerCut Z}
      {f : D[X,Y]} {g : D[Y,Z]} :
      OrderedRecipe a b f → OrderedRecipe b c g → OrderedRecipe a c (.compose f g)
  | parallel {X Y Z W} {a : MarkedOwnerCut X} {b : MarkedOwnerCut Y}
      {c : MarkedOwnerCut Z} {d : MarkedOwnerCut W} {f : D[X,Y]} {g : D[Z,W]} :
      OrderedRecipe a b f → OrderedRecipe c d g → OrderedRecipe (a.pair c) (b.pair d) (.parallel f g)

/-- The original cut together with its nonzero coordinate length. -/
structure MeasuredCut (A : E) where
  ports : MarkedOwnerCut A.X.word
  gauge : ℂˣ

namespace MeasuredCut

variable {A B : MarkedOwnerCut.Category R embed}

/-- The empty measured cut. -/
abbrev empty : MeasuredCut (𝟙_ E) := ⟨.empty,1⟩

/-- The tensor product of measured cuts. -/
abbrev tensor (a : MeasuredCut (R := R) (embed := embed) A) (b : MeasuredCut B) : MeasuredCut (A ⊗ B) :=
  ⟨a.ports.pair b.ports,a.gauge * b.gauge⟩

/-- The multiplier of the original table, using the same gauge on
each occurrence of an occupied cut. -/
def multiplier (a : MeasuredCut (R := R) (embed := embed) A) (b : MeasuredCut B) (s : P.field.Kˣ) : ℂ :=
  embed (s : P.field.K) * ((b.gauge / a.gauge : ℂˣ) : ℂ)

/-- Owner payment multipliers are nonzero. -/
theorem multiplier_ne_zero (a : MeasuredCut (R := R) (embed := embed) A) (b : MeasuredCut B) (s : P.field.Kˣ) :
    a.multiplier (embed := embed) b s ≠ 0 :=
  mul_ne_zero ((map_ne_zero embed).mpr s.ne_zero) (b.gauge / a.gauge).ne_zero

/-- The owner payment multiplier of a cut with itself is the embedded scale. -/
@[simp]
theorem multiplier_same (a : MeasuredCut (R := R) (embed := embed) A) (s : P.field.Kˣ) :
    a.multiplier (embed := embed) a s = embed (s : P.field.K) := by
  simp [multiplier]

end MeasuredCut

/-- A checked literal recipe for an analytic owner map. The marks
themselves have field coefficients. Only the displayed cut lengths
appear when comparing to the occupied Hilbert coordinates. -/
structure PaidMap {A B : MarkedOwnerCut.Category R embed} (a : MeasuredCut (R := R) (embed := embed) A) (b : MeasuredCut B) (f : A ⟶ B) where
  recipe : D[A.X.word,B.X.word]
  ordered : OrderedRecipe a.ports b.ports recipe
  payment : P.field.Kˣ
  read : (alphabet R embed).diagramRead recipe = a.multiplier (embed := embed) b payment • fullRead R embed f

namespace PaidMap

variable {A B C A' B' : MarkedOwnerCut.Category R embed}

/-- The paid identity of the empty cut. -/
abbrev empty : PaidMap MeasuredCut.empty MeasuredCut.empty (𝟙 (𝟙_ E)) :=
  ⟨.identity .empty,.empty,1, by
    rw [MeasuredCut.multiplier_same, Units.val_one, map_one, one_smul]
    rfl⟩

/-- Recover the displayed morphism from a single literal marked table. -/
def generator {a : MeasuredCut (R := R) (embed := embed) A} {b : MeasuredCut B} {f : A ⟶ B}
    (g : Placement R A.X.word B.X.word)
    (input : g.input = a.ports) (output : g.output = b.ports) (s : P.field.Kˣ)
    (read : (alphabet R embed).read g = a.multiplier (embed := embed) b s • fullRead R embed f) :
    PaidMap a b f :=
  ⟨.generator g, input ▸ output ▸ .generator g,s,read⟩

/-- Remove a nonzero payment after reindexing its marked table. -/
def ofNormalized {a : MeasuredCut (R := R) (embed := embed) A} {b : MeasuredCut B} {f : A ⟶ B}
    (g : Placement R A.X.word B.X.word)
    (input : g.input = a.ports) (output : g.output = b.ports) (s : P.field.Kˣ)
    (read : MixedMatrixCategory.read (normalized R embed g (a.multiplier b s)) = fullRead R embed f) :
    PaidMap a b f := by
  apply generator g input output s
  change (a.multiplier b s)⁻¹ • (alphabet R embed).read g = fullRead R embed f at read
  rw [← read, smul_smul, mul_inv_cancel₀ (a.multiplier_ne_zero b s), one_smul]

/-- The composite of two paid maps. -/
def comp {a : MeasuredCut (R := R) (embed := embed) A} {b : MeasuredCut B} {c : MeasuredCut C}
    {f : A ⟶ B} {g : B ⟶ C} (p : PaidMap a b f) (q : PaidMap b c g) :
    PaidMap a c (f ≫ g) := by
  refine ⟨.compose p.recipe q.recipe,.compose p.ordered q.ordered,p.payment * q.payment,?_⟩
  dsimp only [MixedMatrixAlphabet.diagramRead]
  rw [q.read, p.read, fullRead_comp, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  simp only [MeasuredCut.multiplier, Units.val_mul, map_mul]
  rw [mul_mul_mul_comm, ← Units.val_mul, div_mul_div_cancel,
    mul_comm (embed (q.payment : P.field.K))]

/-- The tensor product of two paid maps. -/
def tensor {a : MeasuredCut (R := R) (embed := embed) A} {a' : MeasuredCut A'} {b : MeasuredCut B} {b' : MeasuredCut B'}
    {f : A ⟶ B} {g : A' ⟶ B'} (p : PaidMap a b f) (q : PaidMap a' b' g) :
    PaidMap (a.tensor a') (b.tensor b') (f ⊗ₘ g) := by
  refine ⟨.parallel p.recipe q.recipe,.parallel p.ordered q.ordered,p.payment * q.payment,?_⟩
  dsimp only [MixedMatrixAlphabet.diagramRead]
  rw [p.read, q.read, fullRead_tensor, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
  congr 1
  simp only [MeasuredCut.multiplier, Units.val_mul, map_mul]
  rw [mul_mul_mul_comm, ← Units.val_mul, div_mul_div_comm]

def MarkedOwnerPayment.structural {a : MeasuredCut (R := R) (embed := embed) A} {b : MeasuredCut B} {f : A ⟶ B}
    (id : PaidMap a a (𝟙 A)) (d : D[A.X.word,B.X.word])
    (ordered : OrderedRecipe a.ports b.ports d) (gauge : b.gauge = a.gauge)
    (read : fullRead R embed f = (alphabet R embed).diagramRead d * fullRead R embed (𝟙 A)) :
    PaidMap a b f := by
  refine ⟨.compose id.recipe d, .compose id.ordered ordered, id.payment,?_⟩
  dsimp only [MixedMatrixAlphabet.diagramRead]
  have same : a.multiplier b id.payment = embed (id.payment : P.field.K) := by
    simp [MeasuredCut.multiplier, gauge]
  rw [id.read, Matrix.mul_smul, read, MeasuredCut.multiplier_same, same]
open MarkedOwnerPayment

/-- Structural moves only change the grouping of the same marked
projected identities. -/
def assoc (a : MeasuredCut (R := R) (embed := embed) A) (b : MeasuredCut B) (c : MeasuredCut C)
    (ha : PaidMap a a (𝟙 A)) (hb : PaidMap b b (𝟙 B)) (hc : PaidMap c c (𝟙 C)) :
    PaidMap ((a.tensor b).tensor c) (a.tensor (b.tensor c)) (α_ A B C).hom :=
  structural (by simpa only [id_tensorHom_id] using (ha.tensor hb).tensor hc)
    (.associate _ _ _) (.associate _ _ _) (mul_assoc _ _ _).symm rfl

/-- The inverse associator, as a paid map. -/
def assocInv (a : MeasuredCut (R := R) (embed := embed) A) (b : MeasuredCut B) (c : MeasuredCut C)
    (ha : PaidMap a a (𝟙 A)) (hb : PaidMap b b (𝟙 B)) (hc : PaidMap c c (𝟙 C)) :
    PaidMap (a.tensor (b.tensor c)) ((a.tensor b).tensor c) (α_ A B C).inv :=
  structural (by simpa only [id_tensorHom_id] using ha.tensor (hb.tensor hc))
    (.adjoint (.associate _ _ _)) (.associateInv _ _ _) (mul_assoc _ _ _) rfl

/-- The left unitor, as a paid map. -/
def leftUnit (a : MeasuredCut (R := R) (embed := embed) A) (ha : PaidMap a a (𝟙 A)) :
    PaidMap (MeasuredCut.empty.tensor a) a (λ_ A).hom :=
  structural (by simpa only [id_tensorHom_id] using empty.tensor ha)
    (.leftUnit _) (.leftUnit _) (one_mul _).symm rfl

/-- The inverse left unitor, as a paid map. -/
def leftUnitInv (a : MeasuredCut (R := R) (embed := embed) A) (ha : PaidMap a a (𝟙 A)) :
    PaidMap a (MeasuredCut.empty.tensor a) (λ_ A).inv :=
  structural ha (.adjoint (.leftUnit _)) (.leftUnitInv _) (one_mul _) rfl

/-- The right unitor, as a paid map. -/
def rightUnit (a : MeasuredCut (R := R) (embed := embed) A) (ha : PaidMap a a (𝟙 A)) :
    PaidMap (a.tensor MeasuredCut.empty) a (ρ_ A).hom :=
  structural (by simpa only [id_tensorHom_id] using ha.tensor empty)
    (.rightUnit _) (.rightUnit _) (mul_one _).symm rfl

/-- The inverse right unitor, as a paid map. -/
def rightUnitInv (a : MeasuredCut (R := R) (embed := embed) A) (ha : PaidMap a a (𝟙 A)) :
    PaidMap a (a.tensor MeasuredCut.empty) (ρ_ A).inv :=
  structural ha (.adjoint (.rightUnit _)) (.rightUnitInv _) (mul_one _) rfl

end PaidMap
end SymPlGH.TwoSorted.MarkedOwnerCut
