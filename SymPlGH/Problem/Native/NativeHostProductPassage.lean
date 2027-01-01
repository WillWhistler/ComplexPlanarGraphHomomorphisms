module

public import SymPlGH.Core.HostProductPassage
public import SymPlGH.Core.JointTransparentCablePoint
public import SymPlGH.Core.StaticHostActionMatrices
public import SymPlGH.Core.Code.CodeProjectionReaderSlide
public import SymPlGH.Problem.LayeredHostProduct
public import SymPlGH.Problem.White.WhiteBigonStraddlingWord

/-!
# Read the native matrix host squares on the old word

The actual matrix passage supplies its linear slices. Its naturality
for the identity, matrix product, and regular embeddings gives
the ordered host reader on those same coordinates.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open Matrix SymPlGH.CopyPartition SymPlGH.NativeOwner SymPlGH.Record
open scoped BigOperators

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]

local notation "Host" => Matrix I I ℂ
local notation "Passage" => Matrix (X × (I × I)) ((I × I) × X) ℂ

def NativeHostProductPassage.hostRead (Γ : Passage) (value : Host) (a : I × I) : Matrix X X ℂ :=
  ∑ b : I × I, value b.1 b.2 • passageBlock Γ a b
open NativeHostProductPassage

omit [DecidableEq I] [Fintype X] [DecidableEq X] in
theorem hostRead_slice (Γ : Passage) (value : Host) (a : I × I) (t s : X) :
    hostRead Γ value a t s = whiteBigonHostSlice Γ s t value a.1 a.2 := by
  simp only [hostRead,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,passageBlock,
    whiteBigonHostSlice,LinearMap.coe_mk,AddHom.coe_mk,Matrix.of_apply]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

private theorem weighted_sum_swap {U V M : Type*} [Fintype U] [Fintype V] [AddCommMonoid M] [Module ℂ M]
    (weight : U → ℂ) (coeff : V → U → ℂ) (read : V → M) :
    (∑ v, (∑ u, coeff v u * weight u) • read v) = ∑ u, weight u • ∑ v, coeff v u • read v := by
  simp only [Finset.sum_smul,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by rw [mul_comm]))

private theorem hostComposition_sum {M : Type*} [AddCommMonoid M] [Module ℂ M] (a b : I)
    (value : (I × I) × (I × I) → M) :
    (∑ k, (staticHostCompositionMatrix (K := ℂ)) (a,b) k • value k) = ∑ j, value ((a,j),(j,b)) := by
  simp [Fintype.sum_prod_type,staticHostCompositionMatrix,ite_and,ite_smul,
    Finset.sum_ite_irrel,Finset.sum_ite_eq]

private theorem hostComposition_coeff (f g : Host) (a : I × I) :
    (∑ k : (I × I) × (I × I), staticHostCompositionMatrix a k * (f k.1.1 k.1.2 * g k.2.1 k.2.2)) =
      (f*g) a.1 a.2 := by
  change (∑ k, (staticHostCompositionMatrix (K := ℂ)) (a.1,a.2) k •
    (f k.1.1 k.1.2 * g k.2.1 k.2.2)) = _
  rw [hostComposition_sum,Matrix.mul_apply]

theorem hostRead_product (Γ : Passage)
    (product : MatrixPassNatural (successiveCablePassage Γ Γ) Γ (staticHostCompositionMatrix (K := ℂ)))
    (f g : Host) (a b : I) :
    hostRead Γ (f*g) (a,b) = ∑ j, hostRead Γ f (a,j) * hostRead Γ g (j,b) := by
  let coeff : Matrix (I × I) ((I × I) × (I × I)) ℂ := staticHostCompositionMatrix
  let value (k : (I × I) × (I × I)) := f k.1.1 k.1.2 * g k.2.1 k.2.2
  have natural := (matrixPassNatural_iff_block _ _ _).mp product (a,b)
  calc
    _ = ∑ w : I × I, (∑ k, coeff w k * value k) • passageBlock Γ (a,b) w := by
      apply Finset.sum_congr rfl
      intro w _
      rw [hostComposition_coeff f g w]
    _ = ∑ k, value k • ∑ w : I × I, coeff w k • passageBlock Γ (a,b) w :=
      weighted_sum_swap value coeff (passageBlock Γ (a,b))
    _ = ∑ k, value k • ∑ w : (I × I) × (I × I), coeff (a,b) w • passageBlock (successiveCablePassage Γ Γ) w k := by
      simp only [coeff,natural]
    _ = ∑ w : (I × I) × (I × I), coeff (a,b) w • ∑ k, value k • passageBlock (successiveCablePassage Γ Γ) w k := by
      simp only [Finset.smul_sum,smul_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by rw [mul_comm]))
    _ = ∑ w : (I × I) × (I × I), coeff (a,b) w • (hostRead Γ f w.1 * hostRead Γ g w.2) := by
      apply Finset.sum_congr rfl
      intro w _
      congr 1
      change (∑ k, value k • (passageBlock Γ w.1 k.1 * passageBlock Γ w.2 k.2)) = _
      exact scalar_block_product (fun i : I × I => f i.1 i.2) (fun i : I × I => g i.1 i.2)
        (passageBlock Γ w.1) (passageBlock Γ w.2)
    _ = _ := hostComposition_sum a b (fun w => hostRead Γ f w.1 * hostRead Γ g w.2)

/-- Use the actual native host passage in the ordered archive
reader. The product square is on ordinary matrix coordinates. -/
def nativeHostProductPassage (Γ : Passage)
    (unit : MatrixPassNatural unitCarrierPassage Γ (codeCarrierCup (V := I)))
    (product : MatrixPassNatural (successiveCablePassage Γ Γ) Γ (staticHostCompositionMatrix (K := ℂ))) :
    HostProductPassage ℂ Host X where
  block t s := whiteBigonHostSlice Γ s t
  unit t s := by
    ext a b
    rw [← hostRead_slice Γ 1 (a,b) t s]
    have read := (matrixPassNatural_unitPoint_iff Γ (codeCarrierCup (V := I))).mp unit (a,b)
    change hostRead Γ 1 (a,b) = _ at read
    rw [read]
    by_cases same : t = s <;> simp [same,codeCarrierCup,Matrix.one_apply]
  product t s f g := by
    ext a b
    rw [← hostRead_slice Γ (f*g) (a,b) t s,hostRead_product Γ product f g]
    simp only [Matrix.sum_apply,Matrix.mul_apply,hostRead_slice]
    exact Finset.sum_comm

/-- The regular embedding of one original shore vector into
the two ordered matrix coordinates of the old host. -/
def hostRegularVector (J : Matrix (I × I) I ℂ) (v : I → ℂ) : Host :=
  Matrix.of (fun a b => (J *ᵥ v) (a,b))

/-- The actual shore passage on a vector at the displayed
old input and output. -/
def shorePassageVector (P : Matrix (X × I) (I × X) ℂ) (t s : X) (v : I → ℂ) : I → ℂ :=
  fun a => ∑ b, P (t,a) (b,s) * v b

omit [DecidableEq I] in
theorem native_host_regular_block (Γ : Passage) (P : Matrix (X × I) (I × X) ℂ)
    (J : Matrix (I × I) I ℂ) (regular : MatrixPassNatural P Γ J)
    (t s : X) (v : I → ℂ) :
    whiteBigonHostSlice Γ s t (hostRegularVector J v) = hostRegularVector J (shorePassageVector P t s v) := by
  ext a b
  rw [← hostRead_slice Γ _ (a,b) t s]
  have moved := (matrixPassNatural_iff_block _ _ _).mp regular (a,b)
  have read : hostRead Γ (hostRegularVector J v) (a,b) = ∑ i, v i • ∑ j, J (a,b) j • passageBlock P j i := by
    change (∑ p : I × I, (∑ i, J p i * v i) • passageBlock Γ (a,b) p) = _
    rw [weighted_sum_swap v J (passageBlock Γ (a,b))]
    exact Finset.sum_congr rfl (fun i _ => by rw [moved i])
  rw [read]
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,hostRegularVector,Matrix.of_apply,Matrix.mulVec,
    dotProduct,shorePassageVector,passageBlock,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))

/-- Both supplied regular squares act at their original
shore blocks in the same native host passage. -/
def nativeRegularHostProductPassage (Γ : Passage)
    (unit : MatrixPassNatural unitCarrierPassage Γ (codeCarrierCup (V := I)))
    (product : MatrixPassNatural (successiveCablePassage Γ Γ) Γ (staticHostCompositionMatrix (K := ℂ)))
    (J : Bool → Matrix (I × I) I ℂ) (P : Bool → Matrix (X × I) (I × X) ℂ)
    (regular : ∀ side, MatrixPassNatural (P side) Γ (J side)) :
    RegularHostProductPassage (K := ℂ) (fun side => hostRegularVector (J side)) X where
  whole := nativeHostProductPassage Γ unit product
  shore side := shorePassageVector (P side)
  read side t s v := native_host_regular_block Γ (P side) (J side) (regular side) t s v

end SymPlGH.TwoSorted
