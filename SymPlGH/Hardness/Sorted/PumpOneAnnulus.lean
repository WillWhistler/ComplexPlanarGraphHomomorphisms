module

public import SymPlGH.Hardness.Sorted.PumpOneBox
public import SymPlGH.Hardness.Sorted.PumpChannel
public import SymPlGH.FiniteType.SheetAlgebra

/-!
# The annulus of `Φ` on the actual tables

Section 28: this is a plane annulus (Section 26). The
annulus `ann` of a two-mark row tensor `X` is the box from rows to
columns followed by the box from columns to rows, with bundles of `1` and
`h - 1 = m` edges:

  `ann X (x₁,x₂) = ∑_{z,z'} ∑_{s,s'} X(s,s') B(x₁,z) B(x₂,z)^m B(x₁,z')^m B(x₂,z')
                       B(s,z)^m B(s,z') B(s',z) B(s',z')^m`.

The two new terminals `x₁, x₂` are distinct row marks on the outer face
(`mem_ann`). Each of them meets one edge and one bundle of `m` edges,
so its degree is `h`. Through a periodic lift with full period
`h = m + 1` the phases cancel at every vertex (each meets `h` or `2h`
edges), and the class-level value is `Φ` of the class-level value of `X`
up to the nonzero constant `c^{4h} |row class|² |column class|² q³`
(`ann_read`).
-/

@[expose] public section

set_option linter.unusedSimpArgs false

noncomputable section

namespace SymPlGH.Hardness.Sorted.PumpOne

open PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Assembly
open scoped BigOperators Classical ComplexConjugate

variable {L R K : Type} [Fintype L] [Fintype R] [Field K] (B : Matrix L R K)

omit [Fintype L] [Fintype R] in
/-- A sum over `Fin 2 → α` is a double sum over the entries. -/
theorem sum_fin_two_fun {M : Type*} [AddCommMonoid M] {α : Type*} [Fintype α]
    (f : (Fin 2 → α) → M) : ∑ z, f z = ∑ u, ∑ v, f ![u, v] := by
  rw [← (piFinTwoEquiv fun _ => α).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  first | (refine congrArg (HMul.hMul _) ?_; rfl) | (refine congrArg (HSMul.hSMul _) ?_; rfl) | congr 1

/-- The box from rows to columns at two column colours. -/
theorem box_zero_apply (a₁ a₂ b₁ b₂ : ℕ) (X : (Fin 2 → L ⊕ R) → K) (z₁ z₂ : R) :
    box B 0 a₁ a₂ b₁ b₂ X ![Sum.inr z₁, Sum.inr z₂] =
      ∑ s : L, ∑ s' : L, X ![Sum.inl s, Sum.inl s'] *
        (B s z₁ ^ a₁ * B s z₂ ^ a₂ * B s' z₁ ^ b₁ * B s' z₂ ^ b₂) := by
  unfold box
  rw [sum_fin_two_fun]
  simp only [Fintype.sum_sum_type]
  simp [edge_apply, shoreOf, doubleTable]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
  ring

/-- The box from columns to rows at two row colours. -/
theorem box_one_apply (a₁ a₂ b₁ b₂ : ℕ) (W : (Fin 2 → L ⊕ R) → K) (x₁ x₂ : L) :
    box B 1 a₁ a₂ b₁ b₂ W ![Sum.inl x₁, Sum.inl x₂] =
      ∑ z : R, ∑ z' : R, W ![Sum.inr z, Sum.inr z'] *
        (B x₁ z ^ a₁ * B x₂ z ^ a₂ * B x₁ z' ^ b₁ * B x₂ z' ^ b₂) := by
  unfold box
  rw [sum_fin_two_fun]
  simp only [Fintype.sum_sum_type]
  simp [edge_apply, shoreOf, doubleTable]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
  ring

/-- **The annulus** with bundles of `m` edges for the conjugate edges. -/
def ann (m : ℕ) (X : (Fin 2 → L ⊕ R) → K) : (Fin 2 → L ⊕ R) → K :=
  box B 1 1 m m 1 (box B 0 m 1 1 m X)

/-- **The annulus is plane**, with its two new terminals on the outer
face, both on the row shore. -/
theorem mem_ann (m : ℕ) {X : (Fin 2 → L ⊕ R) → K} (hX : X ∈ rowTensors B 2) :
    ann B m X ∈ rowTensors B 2 := by
  have w0 : (fun _ : Fin 2 => (0 : Fin 2)) = ![0, 0] := by funext i; fin_cases i <;> rfl
  have hX' : X ∈ sortedMarkedTensors B ![0, 0] := by rw [← w0]; exact hX
  have h1 := mem_box B 0 m 1 1 m hX'
  have w1 : (![1 - 0, 1 - 0] : Fin 2 → Fin 2) = ![1, 1] := by funext i; fin_cases i <;> rfl
  rw [w1] at h1
  have h2 := mem_box B 1 1 m m 1 h1
  have w2 : (![1 - 1, 1 - 1] : Fin 2 → Fin 2) = fun _ => 0 := by funext i; fin_cases i <;> rfl
  rw [w2] at h2
  exact h2

/-- The annulus of a two-mark row tensor at row colours `x₁, x₂` is the fourfold sum over `z, z'`
    in `R` and `s, s'` in `L` of the table at `(s, s')` times a product of eight entries of `B`. -/
theorem ann_apply (m : ℕ) (X : (Fin 2 → L ⊕ R) → K) (x₁ x₂ : L) :
    ann B m X ![Sum.inl x₁, Sum.inl x₂] =
      ∑ z : R, ∑ z' : R, ∑ s : L, ∑ s' : L, X ![Sum.inl s, Sum.inl s'] *
        ((B x₁ z * B x₂ z ^ m * B x₁ z' ^ m * B x₂ z') *
          (B s z ^ m * B s z' * B s' z * B s' z' ^ m)) := by
  unfold ann
  rw [box_one_apply]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun z' _ => ?_
  rw [box_zero_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun s' _ => ?_
  simp only [pow_one]
  ring

end SymPlGH.Hardness.Sorted.PumpOne
