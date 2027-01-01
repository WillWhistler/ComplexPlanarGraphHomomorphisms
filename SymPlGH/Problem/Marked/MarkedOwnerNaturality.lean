module

public import SymPlGH.Problem.Marked.MarkedOwnerTensorRead

/-!
# Read bank naturality and vacua on the placed cuts

The normalized matrix equalities determine the categorical
squares because the source and target corners are occupied.
The tensor of two marked vacua is their single ordered column.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedOwnerCut.Chart

open SymPlGH CategoryTheory Idempotents MonoidalCategory
open SymPlGH.CopyPartition OrderedCoordinateMatrix
open scoped Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {embed : P.field.K →+* ℂ} {A B H : MarkedOwnerCut.Category R embed}

local notation "E" => MarkedOwnerCut.Category R embed

/-- A numbered whole passage equation supplies the square
of the exact same placed maps. -/
theorem passage_natural_of_read (J : Chart R embed A) (K : Chart R embed B) (L : Chart R embed H)
    (v : A ⊗ H ⟶ H ⊗ A) (w : B ⊗ H ⟶ H ⊗ B) (f : A ⟶ B)
    (read : MatrixPassNatural ((J.tensor L).read (L.tensor J) v)
      ((K.tensor L).read (L.tensor K) w) (J.read K f)) :
    (f ▷ H) ≫ w = v ≫ H ◁ f := by
  apply (J.tensor L).read_injective (L.tensor K)
  rw [read_comp _ (K.tensor L), read_comp _ (L.tensor J), ← tensorHom_id, ← id_tensorHom,
    read_tensor, read_tensor, read_id]
  exact read

/-- The marked state is a column on the original atom label. -/
def vacuumColumn {A : Type} [DecidableEq A] (root : A) : Matrix A Unit ℂ :=
  Matrix.of fun a _ => (Pi.single root 1 : A → ℂ) a

/-- If `M` sends the basis vector at `a` to the basis vector at `b`, then `M` times the vacuum
    column at `a` is the vacuum column at `b`. -/
theorem mul_vacuumColumn {A B : Type} [Fintype A] [DecidableEq A] [DecidableEq B]
    (M : Matrix B A ℂ) (a : A) (b : B)
    (read : M *ᵥ Pi.single a 1 = Pi.single b 1) :
    M * vacuumColumn a = vacuumColumn b := by
  ext x ⟨⟩
  exact congrFun read x

private theorem read_unit_split :
    let U := unit (R := R) (embed := embed)
    U.read (U.tensor U) (λ_ (𝟙_ E)).inv = (Matrix.of fun (_ : Unit × Unit) (_ : Unit) => (1 : ℂ)) := by
  intro U
  let i : Matrix Unit Unit ℂ := 1
  let e := Equiv.uniqueProd Unit Unit
  change (i ⊗ₖ i)ᴴ * ((ofEquiv e)ᴴ * i) * i = _
  rw [show i ⊗ₖ i = 1 from Matrix.one_kronecker_one, Matrix.conjTranspose_one, Matrix.one_mul,
    show i = 1 from rfl, Matrix.mul_one, Matrix.mul_one, ofEquiv_adj]
  ext ⟨⟨⟩,⟨⟩⟩ ⟨⟩
  simp

/-- The category's marked tensor state is the column at the
ordered pair of atom labels. -/
theorem read_pairVacuum (J : Chart R embed A) (K : Chart R embed B)
    (v : 𝟙_ E ⟶ A) (w : 𝟙_ E ⟶ B) (a : J.Index) (b : K.Index)
    (vRead : (unit (R := R) (embed := embed)).read J v = vacuumColumn a)
    (wRead : (unit (R := R) (embed := embed)).read K w = vacuumColumn b) :
    (unit (R := R) (embed := embed)).read (J.tensor K) (FixedReference.pairState v w) =
      vacuumColumn (a,b) := by
  let U := unit (R := R) (embed := embed)
  unfold FixedReference.pairState
  rw [read_comp _ (U.tensor U), read_tensor, vRead, wRead, read_unit_split]
  ext ⟨x,y⟩ ⟨⟩
  change (∑ z : Unit × Unit, (vacuumColumn a ⊗ₖ vacuumColumn b) (x,y) z *
          (1 : ℂ)) = (Pi.single (a,b) 1 : J.Index × K.Index → ℂ) (x,y)
  simp only [mul_one, vacuumColumn]
  by_cases hx : x = a <;> by_cases hy : y = b <;> simp [hx, hy, Prod.mk.injEq]

/-- Equality of the two numbered marked state columns proves
the equation of actual states. -/
theorem vacuum_natural_of_read (J : Chart R embed A) (K : Chart R embed B)
    (f : A ⟶ B) (v : 𝟙_ E ⟶ A) (w : 𝟙_ E ⟶ B)
    (read : J.read K f * (unit (R := R) (embed := embed)).read J v =
      (unit (R := R) (embed := embed)).read K w) :
    v ≫ f = w := by
  apply (unit (R := R) (embed := embed)).read_injective K
  rw [read_comp _ J, read]

end SymPlGH.TwoSorted.MarkedOwnerCut.Chart
