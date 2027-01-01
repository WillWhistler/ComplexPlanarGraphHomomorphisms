module

public import SymPlGH.Problem.Native.NativeCodeExchangePower

/-!
# Native COPY in the ordered two-block chart

Grouping the actual interleaved COPY uses the paid code permutation
and retains its original two output blocks.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.TwoSorted.NativePacketCut.OrderedReindex

open Matrix

variable {l r m n : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {emb : P.field.K →+* ℂ}
  {u : Fin m → Bool} {v : Fin n → Bool} {p : Fin m → R.PortCurrent} {q : Fin n → R.PortCurrent}
  {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {A : NativePacketCut R emb u p X} {B : NativePacketCut R emb v q Y}

/-- Renumber back to the original occupied chart. -/
def reverse (tag : A.OrderedReindex B) : B.OrderedReindex A where
  arity := tag.arity.symm
  labels := tag.labels.symm
  shore := by
    funext i
    have read := congrFun tag.shore (Fin.cast tag.arity.symm i)
    simpa only [Function.comp_apply,Fin.cast_cast,Fin.cast_refl,id_eq] using read.symm
  currents := by
    funext i
    have read := congrFun tag.currents (Fin.cast tag.arity.symm i)
    simpa only [Function.comp_apply,Fin.cast_cast,Fin.cast_refl,id_eq] using read.symm
  gauge := tag.gauge.symm
  chart := by
    ext z x
    have read := congrFun (congrFun tag.chart (z ∘ Fin.cast tag.arity)) (tag.labels.symm x)
    have same : (z ∘ Fin.cast tag.arity) ∘ Fin.cast tag.arity.symm = z := by
      funext i
      simp only [Function.comp_apply,Fin.cast_cast,Fin.cast_refl,id_eq]
    rw [Matrix.submatrix_apply,Equiv.apply_symm_apply,same] at read
    exact read.symm

end SymPlGH.TwoSorted.NativePacketCut.OrderedReindex

namespace SymPlGH.TwoSorted.FramedProductData

open SymPlGH.CopyPartition SymPlGH.TwoSorted.NativePacketCut Matrix
open scoped Classical Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} (D : FramedProductData P R)
  {I A Source : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A] [Nonempty A]
  {side : Bool} {colour : I ↪ Fin l ⊕ Fin r}
  (L : NativeRegularBankFactor D side colour Source A) (name : Source)

local notation "Code[" k "]" => (L.placement.occupiedReference k)

end SymPlGH.TwoSorted.FramedProductData
