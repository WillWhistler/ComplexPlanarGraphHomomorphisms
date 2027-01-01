module

public import SymPlGH.Problem.Native.NativeLeftSquareEnvelope
public import SymPlGH.Problem.Marked.MarkedTypedCutRead
public import SymPlGH.Core.Boolean.BooleanGroupQuadraticPhase
public import SymPlGH.Core.Boolean.BooleanModFourQuadraticAffinePullback
public import Mathlib.Algebra.Ring.Commute
public import Mathlib.Tactic.Ring
public import SymPlGH.Core.Finite.FiniteGroupCopyEasyMarkFactorClosure
public import SymPlGH.Problem.OneRootHostRecord
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.Data.Set.Card
public import SymPlGH.Core.ProjectiveFrame
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Order
/-!
# Transport of a left envelope to a fundamental right word

The original two-edge adjoint transports each positive left
carrier in its own position. The seam sums precisely the left
colours. The normalized target uses the source unitary adjoint
on each factor of the fundamental word.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FieldReaderCycle

open SymPlGH.Envelope SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix BigOperators Classical

variable {q n : ℕ} {P : Presentation q q} {R : ResiduePalette P}

local notation "leftSite[" m "]" => (fun _ : Fin m => false)
local notation "rightSite[" m "]" => (fun _ : Fin m => true)
local notation "g" => inverseSquareFundamentalCurrent R
local notation "h" => leftSquareFundamentalCurrent R

/-- The original inverse square source with its physical
left and right charge components at the two cuts. -/
def inverseSquareSourcePlacement (M : MarkedMirrorPlacement R) :
    MarkedRectangularOperator R leftSite[1] rightSite[1] (fun _ => h) (fun _ => g) where
  gadget := ((markedSourceTurnBundle R 2).adjoint M).gadget
  entry i := (markedSourceTurnBundle R 2).adjoint M |>.entry i
  exit i := (markedSourceTurnBundle R 2).adjoint M |>.exit i

private def leftSquareWordPins (m : ℕ) : (Fin m → Fin q) ↪ (Fin m → Fin q ⊕ Fin q) where
  toFun x := Sum.inl ∘ x
  inj' := fun _ _ equal => funext fun i => Sum.inl.inj (congrFun equal i)

private theorem leftSquareWordPins_complete (m : ℕ) (pins : Fin m → Fin q ⊕ Fin q)
    (typed : ∀ i, shoreSide (pins i) = false) : pins ∈ Set.range (leftSquareWordPins m) := by
  have occupied (i : Fin m) : ∃ x : Fin q, (Sum.inl x : Fin q ⊕ Fin q) = pins i := by
    cases atPort : pins i with
    | inl x => exact ⟨x,rfl⟩
    | inr y =>
      have impossible := typed i
      rw [atPort] at impossible
      cases impossible
  choose x atPort using occupied
  exact ⟨x,funext atPort⟩

private theorem hostWordMatrix_mul_repeatedClassInclusion
    {A B C : Type*} [Fintype B] (M : Matrix A B ℂ) (J : Matrix B C ℂ) (m : ℕ) :
    hostWordMatrix m M * repeatedClassInclusion J m = repeatedClassInclusion (M*J) m := by
  ext out a
  simp only [hostWordMatrix_apply,repeatedClassInclusion,Matrix.mul_apply,Matrix.of_apply,← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i b => M (out i) b * J b a)).symm

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- Apply the actual inverse square source at each boundary
position of a placed left envelope. The ordered right word
then uses the same normalized source unitary in every slot. -/
theorem table_nativeSquareWordTransport
    (embed : P.field.K →+* ℂ) (M : MarkedMirrorPlacement R) (k : ℕ)
    (G : MarkedRectangularOperator R leftSite[1] leftSite[n+1] (fun _ => k • h) (fun _ => h))
    (J Jk : Matrix (Fin q) A ℂ) (K : Matrix (Fin q) B ℂ) (T : Matrix A B ℂ)
    (jIso : Jᴴ*J=1) (kIso : Kᴴ*K=1) (tCoiso : T*Tᴴ=1)
    (scale sourceScale : ℂ)
    (leftRead : (G.table.submatrix (fun out : Fin (n+1) → Fin q => Sum.inl ∘ out) (leftColourEmbedding q q)).map embed =
      scale • (repeatedClassInclusion J (n+1)*Jkᴴ))
    (source_read : (((markedSourceTurnBundle R 2).adjoint M).table.submatrix
        (controlEmbedding q q) (leftColourEmbedding q q)).map embed = sourceScale • (K*Tᴴ*Jᴴ)) :
    let F := G.series (chargedRectangularLineBundle (inverseSquareSourcePlacement M) n)
    let W := repeatedClassInclusion (K*Tᴴ) (n+1)
    Wᴴ*W=1 ∧
    (F.table.submatrix (fun out : Fin (n+1) → Fin q => Sum.inr ∘ out) (leftColourEmbedding q q)).map embed =
      (sourceScale^(n+1)*scale) • (W*Jkᴴ) := by
  dsimp only
  let H := inverseSquareSourcePlacement M
  let map := K*Tᴴ*Jᴴ
  have oneRead (u v : Fin q) : embed (H.table (fun _ => .inr u) (fun _ => .inl v)) = sourceScale * map u v :=
    congrFun (congrFun source_read u) v
  have bundled : ((chargedRectangularLineBundle H n).table.submatrix
      (fun out : Fin (n+1) → Fin q => Sum.inr ∘ out) (leftSquareWordPins (q := q) (n+1))).map embed =
      sourceScale^(n+1) • hostWordMatrix (n+1) map := by
    ext y x
    change embed ((chargedRectangularLineBundle H n).table (Sum.inr ∘ y) (Sum.inl ∘ x)) =
      sourceScale^(n+1) * ∏ i, map (y i) (x i)
    rw [table_chargedRectangularLineBundle,map_prod]
    simp only [Function.comp_apply,oneRead,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  have intoRight : (K*Tᴴ)ᴴ * (K*Tᴴ) = 1 := by
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc T,← Matrix.mul_assoc Kᴴ,
      kIso,Matrix.one_mul,tCoiso]
  refine ⟨repeatedClassInclusion_isometry _ intoRight n,?_⟩
  have readLeft : (G.table.submatrix (leftSquareWordPins (q := q) (n+1)) (leftColourEmbedding q q)).map embed =
      scale • (repeatedClassInclusion J (n+1)*Jkᴴ) := leftRead
  have through : map*J=K*Tᴴ := by rw [show map=K*Tᴴ*Jᴴ from rfl,Matrix.mul_assoc,jIso,Matrix.mul_one]
  rw [G.table_series_submatrix _ _ (leftSquareWordPins (q := q) (n+1)) _ (leftSquareWordPins_complete _),
    Matrix.map_mul,bundled,readLeft,Matrix.smul_mul,Matrix.mul_smul,smul_smul,← Matrix.mul_assoc,
    hostWordMatrix_mul_repeatedClassInclusion,through]

end SymPlGH.TwoSorted.FieldReaderCycle
