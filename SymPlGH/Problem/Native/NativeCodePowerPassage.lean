module

public import SymPlGH.Problem.NativePacket.NativePacketOrderedReindex
public import SymPlGH.Problem.Native.NativeReferenceCodeCut
public import SymPlGH.Core.OrderedCablePassage

/-!
# Move an original code word through a marked carrier

One marked code crossing suffices on every positive power. The
output read uses the canonical code word chart, and each original
spectator projector and crossing supplies its field factor.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Kronecker BigOperators

variable {U V X : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] [Fintype X]

/-- On fixed code indices the physical reference bundle read is
the ordered cable with the right crossing first. -/
theorem referenceBundlePass_eq (f : Matrix (X × U) (U × X) ℂ) (g : Matrix (X × V) (V × X) ℂ) :
    referenceBundlePass f g = successiveCablePassage f g := by
  ext ⟨y,u,v⟩ ⟨⟨a,b⟩,x⟩
  unfold referenceBundlePass
  rw [Matrix.mul_apply]
  change (∑ z : U × (X × V),
    (f (y,u) (z.1,z.2.1) * (1 : Matrix V V ℂ) v z.2.2) *
      ((1 : Matrix U U ℂ) z.1 a * g (z.2.1,z.2.2) (b,x))) = _
  rw [Fintype.sum_prod_type,Finset.sum_eq_single a]
  · simp only [Matrix.one_apply_eq,one_mul,Fintype.sum_prod_type]
    change (∑ z : X, ∑ w : V, (f (y,u) (a,z) * (1 : Matrix V V ℂ) v w) * g (z,w) (b,x)) =
      ∑ z : X, f (y,u) (a,z) * g (z,v) (b,x)
    apply Finset.sum_congr rfl
    intro z _
    rw [Finset.sum_eq_single v]
    · rw [Matrix.one_apply_eq,mul_one]
    · intro w _ different
      rw [Matrix.one_apply_ne (Ne.symm different),mul_zero,zero_mul]
    · simp
  · intro e _ different
    simp [Matrix.one_apply_ne different]
  · simp

end SymPlGH.CopyPartition

namespace SymPlGH.TwoSorted.NativeCodeDiagramPlacement

open SymPlGH CopyPartition SymPlGH.TwoSorted.NativePacketCut SymPlGH.TwoSorted.MarkedRectangularOperator Matrix
open scoped Matrix

variable {l r width₀ width₁ : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {emb : P.field.K →+* ℂ} {side₀ side₁ : Bool} {C : Type} [Fintype C] [DecidableEq C] [Nonempty C]
  {S T : CodeDiagramSeed C}
  (A : NativeCodeDiagramPlacement R side₀ width₀ emb S)
  (B : NativeCodeDiagramPlacement R side₁ width₁ emb T)

theorem NativeCodePowerPassage.appendConstant {α : Type} (value : α) {a b : ℕ} :
    Fin.append (fun _ : Fin a => value) (fun _ : Fin b => value) = fun _ => value :=
  funext fun i => Fin.addCases (fun j => Fin.append_left _ _ j) (fun j => Fin.append_right _ _ j) i
open NativeCodePowerPassage

/-- The complete code word uses the same occupied chart as the
ordered concatenation of its two physical intervals. -/
def joinOccupiedReference (a b : ℕ) :
    ((A.occupiedReference a).cut.tensor (A.occupiedReference b).cut).OrderedReindex
      (A.occupiedReference (a+b)).cut where
  arity := Nat.mul_add width₀ a b
  labels := (Fin.appendEquiv a b).symm
  shore := by
    change Fin.append (fun _ : Fin (width₀*a) => side₀) (fun _ : Fin (width₀*b) => side₀) ∘ _ = _
    rw [appendConstant]
    rfl
  currents := by
    change Fin.append (fun _ : Fin (width₀*a) => (0 : R.PortCurrent)) (fun _ : Fin (width₀*b) => 0) ∘ _ = _
    rw [appendConstant]
    rfl
  gauge := mul_one 1
  chart := A.concatenate a b

variable (carrier : NativeReferenceChart R emb)
  (f : Matrix (carrier.Label × C) (C × carrier.Label) ℂ)

local notation "Pass[" k "]" => NativePacketCut.PaidMap
  (NativePacketCut.tensor (NativeReferenceChart.cut (A.occupiedReference k)) carrier.cut)
  (NativePacketCut.tensor carrier.cut (NativeReferenceChart.cut (B.occupiedReference k))) (orderedCablePassage f k)

/-- Place the positive code word through the same marked letter.
The shortest word is the supplied genuine one-code passage. -/
def occupiedReferencePowerPassage (single : Pass[1]) : (n : ℕ) → Pass[n+1]
  | 0 => single
  | n+1 => by
    let previous := occupiedReferencePowerPassage single n
    let together := previous.referenceThroughBundle single
    let inChart := (A.joinOccupiedReference (n+1) 1).tensor (OrderedReindex.refl carrier.cut)
    let outChart := (OrderedReindex.refl carrier.cut).tensor (B.joinOccupiedReference (n+1) 1)
    let placed := outChart.output (inChart.input together)
    refine ⟨placed.placed,placed.scale,?_⟩
    exact placed.read.trans (congrArg
      (fun matrix => ((A.occupiedReference ((n+1)+1)).cut.tensor carrier.cut).multiplier
        (carrier.cut.tensor (B.occupiedReference ((n+1)+1)).cut) placed.scale •
        ((carrier.cut.tensor (B.occupiedReference ((n+1)+1)).cut).chart * matrix *
          ((A.occupiedReference ((n+1)+1)).cut.tensor carrier.cut).chartᴴ)) (by
      change reindexMatrixPassage (Fin.appendEquiv (n+1) 1).symm
        (referenceBundlePass (orderedCablePassage f (n+1)) (orderedCablePassage f 1)) =
        orderedCablePassage f ((n+1)+1)
      rw [referenceBundlePass_eq,orderedCablePassage_append f (n+1) 1]))

end SymPlGH.TwoSorted.NativeCodeDiagramPlacement
