module

public import SymPlGH.Decision.Bounded.BalShapeDataB
public import SymPlGH.Decision.Compile.Bal.Univ.FillComplete
public import SymPlGH.Decision.Compile.Bal.Univ.JointProof
public import SymPlGH.Decision.Bounded.Fill

/-!
# Sharp data give a passing shape with its universal diagram lists

Theorem 45.2 with Section 43 and Theorem 43.9,
completeness direction. The shape of sharp data read in the balanced word category is
listed with any query list covering the pairs of words whose symmetric maps enter the spaces `H` of the
listed checks (`Model.Covers`). Its completion by the universal diagram
lists (`Shape.fillUniv`) carries the conclusions of `exists_balShapeDataB` (`exists_balShapeDataU`):
the universal lists span by `Model.listedChecksAt_univ`, the symmetric maps of the data having jointly
faithful ordinary readings (`Model.jointFibres_of_slots`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Sharp SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Run
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Compile SymPlGH.Decision.Spaces.Fibres

universe u v

/-- The pairs of words entering the spaces `H` are queries of `qs`. -/
def Model.Covers {s : Shape} {A : ℕ → FM} (M : Model s A) (Dt : M.WData)
    (qs : List (List ℕ × List ℕ × List (List ℕ))) : Prop :=
  ∀ p ∈ M.hpairs Dt, ∃ e ∈ qs, s.canonS e.1 = p.1 ∧ s.canonS e.2.1 = p.2

/-- **The pairs of words entering the spaces `H` are queries** of the shape with any covering query
list. -/
theorem Model.hq_of_covers {s : Shape} {A : ℕ → FM} (M : Model s A) (Dt : M.WData)
    {qs : List (List ℕ × List ℕ × List (List ℕ))} (h : M.Covers Dt qs) :
    ∀ p ∈ (M.withQ qs).hpairs (Dt.withQ qs), ∃ e ∈ (s.withQueries qs).queries,
      (s.withQueries qs).canonS e.1 = p.1 ∧ (s.withQueries qs).canonS e.2.1 = p.2 := by
  intro p hp
  rw [Model.hpairs_withQ] at hp
  exact h p hp

/-- **Universal lists at covering queries keep the listed checks** (Lemmas 43.1 and 43.2 with Theorem 45.2). -/
theorem Model.listedChecksAt_covers {s : Shape} {A : ℕ → FM} (M : Model s A) {Dt : M.WData}
    {qs : List (List ℕ × List ℕ × List (List ℕ))} (hcov : M.Covers Dt qs)
    (hD : Dt.Matches) (hS : M.SlotsRead)
    (hsym : (s.withQueries qs).SymChecks A) (hok : (s.withQueries qs).SymShapeOK)
    (hA : (s.withQueries qs).ActionChecks A)
    (ch : AppendChecks Dt.sym Dt.bs Dt.P Dt.E Dt.gens)
    (hg : ∀ (X Y : Word (s.Sym ⊕ s.Rem)), ∀ g ∈ Dt.G X Y,
      (∀ a, SlideWord Dt.P (.letter a) g) ∧ ContextTest Dt.sym Dt.bs Dt.P Dt.E g) :
    ((M.withQ qs).withQ (Model.univQs (s.withQueries qs))).ListedChecksAt
      ((Dt.withQ qs).withQ (Model.univQs (s.withQueries qs))) :=
  Model.listedChecksAt_univ (hD.withQ _) (hS.withQ _) hok
    (Model.jointFibres_of_slots (hD.withQ _) (hS.withQ _) hsym hok hA) ch hg (Model.hq_of_covers M Dt hcov)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {κ : Type} {R : κ → C} {D : Bool → C} {d : MonoidalDagger C}

variable (dims : List ℕ) (e : κ ≃ Fin (dims.length - 2))
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (A₀ : ℕ → BimCat F)
  (hcard : ∀ g, Fintype.card (A₀ g).bim.ι = dims.getD g 0)
  (Φ : WordFunctor d (BalObj.monoidalDagger A₀) (gl R D) (balW A₀ e))
  (Z : CentralLetters D d) (bs : RemainderMaps κ Bool R D) (hbs : ∀ i j, Finite (bs.idx i j))
  (E : Decompositions κ Bool R D) (sg : List (Σ U V : Word Bool, real D U ⟶ real D V))
  (consts G : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y))
  (lit : ℕ → Option (List (List NumC))) (extra : List (List MTok × List MTok))
  (𝒮 : SymmetricSpaces D d)

local notation "SK" => balSkel dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra
local notation "BD" => balData A₀ dims hcard
local notation "M" => balM dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra
local notation "Dt" => balDt dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra

variable (qs : List (List ℕ × List ℕ × List (List ℕ)))

/-- The balanced shape with the queries `qs`. -/
abbrev balShape0 : Shape := (SK).shape.withQueries qs

local notation "S0" => balShape0 dims e A₀ hcard Φ Z bs hbs E sg consts G lit extra qs

end SymPlGH.Decision.Compile.Bal
