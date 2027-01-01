module

public import PlanarHom.ColoredSignatureFieldMap
public import PlanarHom.TwoTerminalParallelDegree

/-!
# Parallel colored gadgets and conjugate signatures

Each edge occurrence in a colored two-terminal gadget can carry a
separate matrix. Parallel composition multiplies the two signatures
entrywise. Applying a ring endomorphism to every edge table in the
second copy gives the endomorphism of the first signature at unit
internal weights.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.TwoTerminal

variable {I J E F C R : Type}
  [Fintype I] [Fintype J] [Fintype E] [Fintype F]
  [Fintype C] [CommSemiring R]

omit [Fintype C] in
private theorem parallel_colored_weight
    (G : TwoTerminal I E) (H : TwoTerminal J F)
    (W : E → Matrix C C R) (Z : F → Matrix C C R)
    (w : C → R) (i j : C) (σ : I ⊕ J → C) :
    ((∏ v : I ⊕ J, w (σ v)) *
      ∏ e : E ⊕ F,
        (Sum.elim W Z) e
          (extend i j σ ((G.parallel H).src e))
          (extend i j σ ((G.parallel H).dst e))) =
      ((∏ v : I, w (σ (Sum.inl v))) *
        ∏ e : E,
          W e (extend i j (fun x => σ (Sum.inl x)) (G.src e))
            (extend i j (fun x => σ (Sum.inl x)) (G.dst e))) *
      ((∏ v : J, w (σ (Sum.inr v))) *
        ∏ e : F,
          Z e (extend i j (fun x => σ (Sum.inr x)) (H.src e))
            (extend i j (fun x => σ (Sum.inr x)) (H.dst e))) := by
  simp only [Fintype.prod_sum_type, parallel,
    Sum.elim_inl, Sum.elim_inr,
    extend_parallelLeft, extend_parallelRight]
  ac_rfl

theorem coloredSignature_parallel
    (G : TwoTerminal I E) (H : TwoTerminal J F)
    (W : E → Matrix C C R) (Z : F → Matrix C C R)
    (w : C → R) (i j : C) :
    coloredSignature (G.parallel H) (Sum.elim W Z) w i j =
      coloredSignature G W w i j *
        coloredSignature H Z w i j := by
  unfold coloredSignature
  rw [sum_colorings_sum]
  simp only [parallel_colored_weight]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]

theorem coloredSignature_parallel_endomorphism
    {K : Type} [CommSemiring K]
    (G : TwoTerminal I E)
    (W : E → Matrix C C K) (φ : K →+* K)
    (i j : C) :
    coloredSignature (G.parallel G)
        (Sum.elim W (fun e a b => φ (W e a b)))
        (fun _ => 1) i j =
      coloredSignature G W (fun _ => 1) i j *
        φ (coloredSignature G W (fun _ => 1) i j) := by
  let Z : E → Matrix C C K := fun e a b => φ (W e a b)
  have hparallel := coloredSignature_parallel G G W Z
    (fun _ => 1) i j
  have hmap := map_coloredSignature φ G W (fun _ => 1) i j
  simp only [map_one] at hmap
  exact hparallel.trans (by rw [hmap])

theorem oddType_parallel_endomorphism
    {K : Type} [CommSemiring K]
    (G : TwoTerminal I E) (hodd : OddType G)
    (W : E → Matrix C C K) (φ : K →+* K) :
    (∀ v : Bool ⊕ (I ⊕ I),
      Even ((G.parallel G).degree v)) ∧
    (∀ i j : C,
      coloredSignature (G.parallel G)
          (Sum.elim W (fun e a b => φ (W e a b)))
          (fun _ => 1) i j =
        coloredSignature G W (fun _ => 1) i j *
          φ (coloredSignature G W (fun _ => 1) i j)) :=
  ⟨parallel_evenDegree_of_oddType G G hodd hodd,
    coloredSignature_parallel_endomorphism G W φ⟩

end PlanarHom.TwoTerminal
