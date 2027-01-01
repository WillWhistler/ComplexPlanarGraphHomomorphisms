module

public import SymPlGH.Hardness.Sorted.PumpFinalAccess

/-!
# (Section 28): label edges on the bit labels

See Section 28. A single edge of a
physical label between two ports tied by a root block tie (`labelEdge`) is a
physical left signature. If the label reads, on pairs of colours of the root
block, a constant times a binary tensor at the cube colours, its compression
is that binary on the cube colours times the constant and the square of the
number `w_{tag₀} a` of root-block colours of each cube colour
(`compressed_label_eq`); nothing is asked of the label off the root block.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace SymPlGH.Hardness.Sorted.Pump

open PlanarHom SymPlGH SymPlGH.TwoSorted SymPlGH.TwoSorted.TwinPhaseCompletionData
open PlanarCounting.Statement Channel SymPlGH.HolantNetwork
open SymPlGH.Hardness.Ordinary SymPlGH.Hardness.Sorted.Compress SymPlGH.Bridge
open PlanarHom.Boolean (Cube)
open scoped BigOperators Classical

variable {h : ℕ} {host : SymPlGH.GHStatement.Presentation h} {F : ExactFieldPresentation} {e : ℕ}
  {pal : ℕ → Set (Cycles.Tensor e)} (P : PumpAtomData host F pal)

/-- The value of a label edge. -/
theorem labelEdge_table (L : Fin P.b) (z : Fin 2 → Fin (P.l + P.r)) :
    (labelEdge P L).table z = P.M P.blockTieLabel (z 0) (z 1) * P.M L (z 0) (z 1) := by
  have hw : (fun ε => P.M (Sum.elim (fun _ : Unit => L) (fun _ => P.blockTieLabel) ε)) =
      Sum.elim (fun _ : Unit => P.M L) (fun _ : Fin (2 - 1) => P.M P.blockTieLabel) := by
    funext y
    rcases y <;> rfl
  change boundaryGraphValue (rimGraph boundaryEdgeGraph) _ (fun _ => 1) z = _
  rw [hw, boundaryGraphValue_rim]
  congr 1
  · simp [PlanarHom.Fisher.pathSource, PlanarHom.Fisher.pathTarget]
  · simp [boundaryGraphValue, boundaryEdgeGraph]

/-- The number of root-block colours of a cube colour is `w_{tag₀} a`. -/
theorem card_cubeColour (y : Fin P.d) :
    (∑ x : P.BlockColour, if P.cubeColour x = y then (1 : ℂ) else 0) =
      (P.w P.tag₀ : ℂ) * P.a := by
  have split : ∀ x : P.BlockColour, (if P.cubeColour x = y then (1 : ℂ) else 0) =
      ∑ c : Fin P.q, if P.D.quotientClass x.1 = c ∧
        P.cube.symm (P.lab (P.D.quotientClass x.1)).1.2 = y then (1 : ℂ) else 0 := by
    intro x
    rw [Finset.sum_eq_single (P.D.quotientClass x.1)]
    · by_cases hy : P.cubeColour x = y
      · have hy' : P.cube.symm (P.lab (P.D.quotientClass x.1)).1.2 = y := hy
        simp only [hy, hy', and_self, ↓reduceIte]
      · have hy' : ¬ P.cube.symm (P.lab (P.D.quotientClass x.1)).1.2 = y := hy
        simp only [hy, hy', and_false, ↓reduceIte]
    · intro c _ hc
      simp [Ne.symm hc]
    · simp
  rw [Finset.sum_congr rfl fun x _ => split x, Finset.sum_comm]
  simp only [PumpAtomData.count_block]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  have hcard : (Finset.univ.filter fun c : Fin P.q => (P.lab c).1 = (P.l₀, P.cube y)).card = P.a := by
    rw [← Finset.card_map P.lab.toEmbedding]
    have : (Finset.univ.filter fun c : Fin P.q => (P.lab c).1 = (P.l₀, P.cube y)).map
        P.lab.toEmbedding = (Finset.univ : Finset (Fin P.a)).map
          ⟨fun j => ((P.l₀, P.cube y), j), fun i j hij => by simpa using hij⟩ := by
      ext ⟨t, j⟩
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨c, hc, hct⟩
        rw [hct] at hc
        simp only at hc
        subst hc
        exact ⟨j, rfl⟩
      · rintro ⟨j', hj'⟩
        refine ⟨P.lab.symm (t, j), ?_, by simp⟩
        simp only [Equiv.apply_symm_apply]
        exact (congrArg Prod.fst hj').symm
    rw [this, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  rw [hcard]

/-- The number `w_{tag₀} a` is not zero once the root block holds a colour. -/
theorem blockCount_ne (c₀ : Fin (P.l + P.r)) : ((P.w P.tag₀ * P.a : ℕ) : F.K) ≠ 0 := by
  have : CharZero F.K := F.charZero
  have ha : P.a ≠ 0 := fun h0 => by
    have j := (P.lab (P.D.quotientClass c₀)).2
    exact (h0 ▸ j).elim0
  exact Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (P.w_ne _) ha)

/-- **The compressed label edge** is the binary read by its label on the
root block, times the constant and the square of `w_{tag₀} a`. -/
theorem compressed_label_eq (L : Fin P.b) (c : F.K) (f : Cycles.Tensor e)
    (hL : ∀ u v : P.BlockColour, F.complexEmbedding (P.M L u.1 v.1) =
      F.complexEmbedding c * f [P.cube (P.cubeColour u), P.cube (P.cubeColour v)])
    (τ : SymPlGH.Statement.Signature F.K P.d) (hτ : 2 = τ.arity)
    (hread : ∀ y : Fin 2 → Fin P.d,
      F.complexEmbedding (τ.table (y ∘ Fin.cast hτ.symm)) = f (List.ofFn fun p => P.cube (y p)))
    (y : Fin 2 → Fin P.d) :
    (compressSignature P.kappa
      (restrictDomainSignature (fun y => (P.blockEquiv y).val) (labelEntry P L).sig)).table y =
      (c * ((P.w P.tag₀ * P.a : ℕ) : F.K) ^ 2) * τ.table (y ∘ Fin.cast hτ.symm) := by
  apply F.complexEmbedding.injective
  rw [map_mul, map_mul, hread, map_pow, map_natCast]
  change F.complexEmbedding (∑ x : Fin 2 → Fin (Fintype.card P.BlockColour),
      (labelEdge P L).table (fun p => (P.blockEquiv (x p)).val) *
        ∏ p : Fin 2, compressKernel P.kappa (x p) (y p)) = _
  have hrow : ∀ x : Fin 2 → Fin (Fintype.card P.BlockColour),
      F.complexEmbedding ((labelEdge P L).table (fun p => (P.blockEquiv (x p)).val) *
        ∏ p : Fin 2, compressKernel P.kappa (x p) (y p)) =
      F.complexEmbedding c * f (List.ofFn fun p => P.cube (y p)) *
        ∏ p : Fin 2, (if P.kappa (x p) = y p then (1 : ℂ) else 0) := by
    intro x
    have hv : (labelEdge P L).table (fun p => (P.blockEquiv (x p)).val) =
        P.M L (P.blockEquiv (x 0)).val (P.blockEquiv (x 1)).val := by
      refine (labelEdge_table P L _).trans ?_
      have h0 : P.blockOf (P.blockEquiv (x 0)).val = .inl P.l₀ := (P.blockEquiv (x 0)).2
      have h1 : P.blockOf (P.blockEquiv (x 1)).val = .inl P.l₀ := (P.blockEquiv (x 1)).2
      have hb : P.blockOf (P.blockEquiv (x 0)).val = P.blockOf (P.blockEquiv (x 1)).val := h0.trans h1.symm
      rw [P.blockTie]
      simp only [hb, ↓reduceIte, one_mul]
    have hv' : F.complexEmbedding ((labelEdge P L).table (fun p => (P.blockEquiv (x p)).val)) =
        F.complexEmbedding c * f [P.cube (P.cubeColour (P.blockEquiv (x 0))),
          P.cube (P.cubeColour (P.blockEquiv (x 1)))] := by
      rw [hv]
      exact hL (P.blockEquiv (x 0)) (P.blockEquiv (x 1))
    rw [map_mul, hv', map_prod]
    by_cases h0 : P.kappa (x 0) = y 0
    · by_cases h1 : P.kappa (x 1) = y 1
      · have hy : List.ofFn (fun p => P.cube (y p)) =
            [P.cube (P.cubeColour (P.blockEquiv (x 0))), P.cube (P.cubeColour (P.blockEquiv (x 1)))] := by
          change List.ofFn (fun p : Fin 2 => P.cube (y p)) = [P.cube (P.kappa (x 0)), P.cube (P.kappa (x 1))]
          rw [h0, h1]
          simp [List.ofFn_succ]
        rw [hy]
        simp [Fin.prod_univ_two, compressKernel, h0, h1]
      · simp [Fin.prod_univ_two, compressKernel, h1]
    · simp [Fin.prod_univ_two, compressKernel, h0]
  rw [map_sum, Finset.sum_congr rfl fun x _ => hrow x, ← Finset.mul_sum]
  rw [← Fintype.prod_sum (fun (p : Fin 2) (i : Fin (Fintype.card P.BlockColour)) =>
    if P.kappa i = y p then (1 : ℂ) else 0)]
  have hcount : ∀ p : Fin 2,
      (∑ i : Fin (Fintype.card P.BlockColour), if P.kappa i = y p then (1 : ℂ) else 0) =
        (P.w P.tag₀ : ℂ) * P.a := by
    intro p
    rw [← card_cubeColour P (y p)]
    exact Fintype.sum_equiv P.blockEquiv _ _ fun i => rfl
  rw [Finset.prod_congr rfl fun p _ => hcount p, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  push_cast
  ring

end SymPlGH.Hardness.Sorted.Pump
