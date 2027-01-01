module

public import SymPlGH.Evaluation.Frames.CentralSlots
public import SymPlGH.Paper.Section13NumberedWires

/-!
# Lemma 17.10: the zero grade keeps its number

The label wire of the grades is a code `s` of a family of codes (`CodeFamily`) with as many numbers
as grades (`n + 2`, at least two). In coordinates the algebra of numberings `𝒩` is the range of the
regular projection `O` on the list wire, with the regular product (`numProd`), and `ι_i(k_δ)` is the
slot image of the grade `δ` at the number `i` (`iota`). The zero grade `p₀` is crossed literally by
every code (`PointFlips`), and passes the wires `Y` (carriers of the family) unchanged.

`zero_grade_keeps_its_number`: for every number `i`, the element `z₀ = ι_i(k_0)` of `𝒩`

* is equal to its square;
* passes every wire unchanged that the zero grade passes unchanged: the passage of the list wire
  through the wire, restricted to `𝒩`, sends `z₀ ⊗ y` to `y ⊗ z₀`;
* is central;
* and on `z₀ 𝒩`, `η ι_i(k_δ) = [δ = 0] η` for all `η` and all grades `δ`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section17Steps

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ) (s : σ) (n : ℕ)

/-- The product of the algebra of numberings, on coordinate vectors of the list wire. -/
def numProd (w w' : (Fin (n + 2) → F.X s) → ℂ) : (Fin (n + 2) → F.X s) → ℂ :=
  fun k => ∑ a, ∑ b, F.regularMul s n k (a, b) * w a * w' b

/-- `ι_i(k_δ)`: the grade `δ` numbered `i`, a vector of the algebra of numberings. -/
def iota (i : Fin (n + 2)) (δ : F.X s) : (Fin (n + 2) → F.X s) → ℂ :=
  fun k => F.slotImage s n i δ k ()

theorem sum_comm4 {H : Type} [Fintype H] (f : H → H → H → H → ℂ) :
    ∑ x, ∑ c, ∑ a, ∑ b, f x c a b = ∑ a, ∑ b, ∑ c, ∑ x, f x c a b := by
  calc ∑ x, ∑ c, ∑ a, ∑ b, f x c a b = ∑ c, ∑ x, ∑ a, ∑ b, f x c a b := Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ x, ∑ b, f x c a b := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, ∑ x, f x c a b :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a, ∑ c, ∑ b, ∑ x, f x c a b := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem sum_comm4' {H : Type} [Fintype H] (f : H → H → H → H → ℂ) :
    ∑ a, ∑ y, ∑ b, ∑ c, f a y b c = ∑ a, ∑ b, ∑ c, ∑ y, f a y b c := by
  refine Finset.sum_congr rfl fun _ _ => ?_
  calc ∑ y, ∑ b, ∑ c, _ = ∑ b, ∑ y, ∑ c, _ := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- The product of the algebra of numberings is associative. -/
theorem numProd_assoc (u v w : (Fin (n + 2) → F.X s) → ℂ) :
    numProd F s n (numProd F s n u v) w = numProd F s n u (numProd F s n v w) := by
  funext k
  have e := fun a b c => SymPlGH.Paper.NumberedWires.regularMul_assoc F s n k a b c
  simp only [numProd, Finset.mul_sum, Finset.sum_mul]
  rw [sum_comm4]
  conv_rhs => rw [sum_comm4']
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => ?_
  have h := congrArg (fun t => t * u a * v b * w c) (e a b c)
  simp only [Finset.sum_mul] at h
  calc _ = ∑ x, F.regularMul s n k (x, c) * F.regularMul s n x (a, b) * u a * v b * w c :=
        Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ x, F.regularMul s n k (a, x) * F.regularMul s n x (b, c) * u a * v b * w c := h
    _ = _ := Finset.sum_congr rfl fun _ _ => by ring

/-- `ι_i` is a homomorphism: `ι_i(k_δ) ι_i(k_δ') = [δ = δ'] ι_i(k_δ)`. -/
theorem numProd_iota (i : Fin (n + 2)) (δ δ' : F.X s) :
    numProd F s n (iota F s n i δ) (iota F s n i δ') = if δ = δ' then iota F s n i δ else 0 := by
  funext k
  have h := congrFun (congrFun (F.regularMul_slotImage s n i δ δ') k) ()
  rw [Matrix.mul_apply, Fintype.sum_prod_type] at h
  simp only [columnTensor_apply] at h
  unfold numProd iota
  by_cases hd : δ = δ'
  · subst hd
    rw [if_pos rfl] at h ⊢
    rw [← h]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  · rw [if_neg hd] at h ⊢
    rw [Pi.zero_apply, ← show (0 : Matrix (Fin (n + 2) → F.X s) Unit ℂ) k () = 0 from rfl, ← h]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- `ι_i(k_δ)` lies in the algebra of numberings, the range of the regular projection. -/
theorem regularProjection_iota (i : Fin (n + 2)) (δ : F.X s) :
    F.regularProjection s n *ᵥ iota F s n i δ = iota F s n i δ := by
  have h := physicalRegularSlotPoint_supported (n := n) (F.selfPorts s) (F.selfPorts_square s)
    (F.selfPorts_braid s) (F.selfPorts_adjoint s) (F.selfPorts_fix s) (F.selfPorts_natural s)
    (oneWireBasisPoint (fun _ => δ)) i
  funext k
  have hk := congrFun (congrFun h k) ()
  simpa [iota, CodeFamily.slotImage, CodeFamily.regularProjection, Matrix.mulVec, dotProduct,
    Matrix.mul_apply] using hk

/-- **Lemma 17.10 (the zero grade keeps its number).** Let the zero grade `p₀` be crossed literally
by every code of the family. For every number `i`, the element `z₀ = ι_i(k_0)` of the algebra of
numberings is equal to its square; it passes unchanged every wire `Y` that the zero grade passes
unchanged (the passage of the list wire through `Y`, restricted to the numberings, sends `z₀ ⊗ y` to
`y ⊗ z₀`); it is central; and on `z₀ 𝒩`, `η ι_i(k_δ) = [δ = 0] η` for all `η` and all grades `δ`. -/
theorem zero_grade_keeps_its_number (full : Fintype.card (F.X s) = n + 2) (p₀ : F.X s)
    (flips : F.PointFlips s p₀) (i : Fin (n + 2)) :
    F.regularProjection s n *ᵥ iota F s n i p₀ = iota F s n i p₀ ∧
    numProd F s n (iota F s n i p₀) (iota F s n i p₀) = iota F s n i p₀ ∧
    (∀ {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y),
      (∀ y' x y, P.pass s (y', x) (p₀, y) = if x = p₀ ∧ y' = y then 1 else 0) →
      ∀ y' k y, ∑ a, projectedMatrixPassage (F.regularProjection s n)
          (orderedCablePassage (P.pass s) (n + 2)) (y', k) (a, y) * iota F s n i p₀ a =
        if y' = y then iota F s n i p₀ k else 0) ∧
    (∀ w, numProd F s n (iota F s n i p₀) w = numProd F s n w (iota F s n i p₀)) ∧
    (∀ η, numProd F s n (iota F s n i p₀) η = η →
      ∀ δ, numProd F s n η (iota F s n i δ) = if δ = p₀ then η else 0) := by
  have central := F.regularSlots_central s n full flips
  have hc : ∀ k b, ∑ a, F.regularMul s n k (a, b) * iota F s n i p₀ a =
      ∑ a, F.regularMul s n k (b, a) * iota F s n i p₀ a := fun k b => central i k b
  have comm : ∀ w, numProd F s n (iota F s n i p₀) w = numProd F s n w (iota F s n i p₀) := by
    intro w
    funext k
    simp only [numProd]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    calc ∑ a, F.regularMul s n k (a, b) * iota F s n i p₀ a * w b
        = (∑ a, F.regularMul s n k (a, b) * iota F s n i p₀ a) * w b := by rw [Finset.sum_mul]
      _ = (∑ a, F.regularMul s n k (b, a) * iota F s n i p₀ a) * w b := by rw [hc k b]
      _ = _ := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => by ring
  refine ⟨regularProjection_iota F s n i p₀, ?_, ?_, comm, ?_⟩
  · rw [numProd_iota]; simp
  · intro Y _ _ P hT
    have h : orderedCablePassage (P.pass s) (n + 2) *
        ((Matrix.of fun a x => iota F s n i x a) ⊗ₖ (1 : Matrix Y Y ℂ)) =
        ((1 : Matrix Y Y ℂ) ⊗ₖ (Matrix.of fun a x => iota F s n i x a)) * P.pass s :=
      F.opening_slotPassage s n full p₀ P i
    have cable : ∀ y' k y, ∑ a, orderedCablePassage (P.pass s) (n + 2) (y', k) (a, y) *
        iota F s n i p₀ a = if y' = y then iota F s n i p₀ k else 0 := by
      intro y' k y
      have hk := congrFun (congrFun h (y', k)) (p₀, y)
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
        hT, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
        Finset.sum_const_zero] at hk
      simp only [Matrix.of_apply] at hk
      rw [hk]
      rw [Finset.sum_eq_single y (fun x _ hx => Finset.sum_eq_zero fun x' _ => by simp [hx])
        (by simp)]
      rw [Finset.sum_eq_single p₀ (fun x _ hx => by simp [hx]) (by simp)]
      simp [eq_comm]
    intro y' k y
    unfold projectedMatrixPassage
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, cable]
    have hO := congrFun (regularProjection_iota F s n i p₀) k
    simp only [Matrix.mulVec, dotProduct] at hO
    split_ifs with hy
    · simpa using hO
    · simp
  · intro η hη δ
    have hη' : numProd F s n η (iota F s n i p₀) = η := by rw [← comm]; exact hη
    rw [← hη', numProd_assoc, numProd_iota]
    by_cases h : p₀ = δ
    · subst h; simp [hη']
    · rw [if_neg h, if_neg (Ne.symm h)]
      funext k; simp [numProd]

end SymPlGH.Paper.Section17Steps
