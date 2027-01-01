module

public import SymPlGH.Evaluation.Frames.Frame
public import SymPlGH.Evaluation.Frames.CodeLibrary
public import SymPlGH.Core.Physical.PhysicalExchangeLocality
public import SymPlGH.Core.Physical.PhysicalRegularProduct
public import SymPlGH.Core.CableGroupingRecursion

/-!
# The frame product of one code is the adjoint of the grouped cable COPY (Section 13)

See Lemma 13.19. The
frame product (`CodeFamily.frameMul`) interleaves recursively in the first slot: the head
of the second factor passes the tail of the first by the cabled crossing. The one-code
library (Core/PhysicalRegularProduct) copies every wire and groups the copies by the coherent
exchange representation of the self-passage (`groupedPhysicalCableCopy`). For a family with one
code these agree: `CodeFamily.frameMul_eq_physicalCableCopy` says
`frameMul = (physicalCableCopy R)ᴴ` at `n + 2` slots, `R` the self-passage on two ports.

The proof reads the frame product as `ρ(shuffle)(interleave z, x ++ y)`, the matrix entry of the
coherent exchange of the grouped-to-interleaved shuffle. The shuffle of `r + 2` slots is the
shuffle of `r + 1` slots on the last `2r + 2` wires after the slide of wire `r + 2` to position `1`
(`cableCopyOutputShuffle_succ_head`), and the coherent exchange of a slide is the cabled crossing
(`exchange_slide_apply`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames

open Matrix SymPlGH.CopyPartition Equiv SymPlGH.Evaluation.Odd.Opened
open scoped Matrix

/-- A sum over tuples on `k + 1` positions split at the first position. -/
theorem sum_fin_cons {k : ℕ} {C : Type} [Fintype C] {M : Type} [AddCommMonoid M]
    (f : (Fin (k + 1) → C) → M) :
    ∑ w, f w = ∑ a : C, ∑ w : Fin k → C, f (Fin.cons a w) := by
  rw [← (Fin.consEquiv (fun _ : Fin (k + 1) => C)).sum_comp, Fintype.sum_prod_type]
  rfl

/-- The slide moving the last of `k + 1` wires to the front by adjacent exchanges. -/
def headSlide : (k : ℕ) → Perm (Fin (k + 1))
  | 0 => 1
  | k + 1 => adjacentSwap (0 : Fin (k + 1)) * Perm.viaEmbeddingHom (Fin.succEmb (k + 1)) (headSlide k)

/-- The successor embedding preserves consecutive ports. -/
theorem succEmb_consecutive (k : ℕ) : PreservesConsecutivePorts (Fin.succEmb (k + 1)) := by
  intro i
  simp

/-- Two port words agree off the image of the successor embedding iff they agree at port `0`. -/
theorem equalOffPorts_succEmb {k : ℕ} {C : Type} (w v : Fin (k + 2) → C) :
    EqualOffPorts (Fin.succEmb (k + 1)) w v ↔ w 0 = v 0 := by
  constructor
  · intro h
    exact h 0 (by rintro ⟨j, hj⟩; exact Fin.succ_ne_zero j hj)
  · intro h j hj
    by_cases j0 : j = 0
    · subst j0; exact h
    · exact (hj ⟨j.pred j0, by simp⟩).elim

/-- Two port words agree off the first adjacent pair of wire ports iff they agree from port `2` on. -/
theorem equalOffPorts_adjacentWirePorts_zero {k : ℕ} {C : Type} (u w : Fin (k + 2) → C) :
    EqualOffPorts (adjacentWirePorts (0 : Fin (k + 1))) u w ↔
      (fun j : Fin k => u j.succ.succ) = fun j => w j.succ.succ := by
  constructor
  · intro h
    funext j
    refine h _ ?_
    rintro ⟨p, hp⟩
    have := congrArg Fin.val hp
    simp [adjacentWirePorts] at this
    have := p.isLt
    omega
  · intro h j hj
    have j2 : 2 ≤ j.val := by
      by_contra lt
      apply hj
      refine ⟨⟨j.val, by omega⟩, ?_⟩
      ext
      simp [adjacentWirePorts]
    have := congrFun h ⟨j.val - 2, by omega⟩
    have e : (⟨j.val - 2, by omega⟩ : Fin k).succ.succ = j := by ext; simp; omega
    rwa [e] at this

/-- A sum whose terms vanish outside the range of an injective map. -/
theorem sum_eq_sum_comp_of_support {A B M : Type} [Fintype A] [Fintype B] [DecidableEq B]
    [AddCommMonoid M] (W : A → B) (hW : Function.Injective W) (f : B → M)
    (hf : ∀ b, f b ≠ 0 → b ∈ Set.range W) : ∑ b, f b = ∑ a, f (W a) := by
  rw [← Finset.sum_image (fun a _ b _ h => hW h)]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro b _ hb
  by_contra h
  obtain ⟨a, rfl⟩ := hf b h
  exact hb (Finset.mem_image_of_mem W (Finset.mem_univ a))

/-- The entries of an appended tuple. -/
theorem fin_append_apply {m n : ℕ} {C : Type} (x : Fin m → C) (y : Fin n → C) (j : Fin (m + n)) :
    Fin.append x y j =
      if h : j.val < m then x ⟨j.val, h⟩ else y ⟨j.val - m, by have := j.isLt; omega⟩ := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp [Fin.append_left]
  · simp [Fin.append_right]

/-- The head slide sends position `k` to `0` and every other position `j` to `j + 1`. -/
theorem headSlide_val : ∀ (k : ℕ) (j : Fin (k + 1)),
    (headSlide k j).val = if j.val = k then 0 else j.val + 1
  | 0, j => by
    have : j = 0 := Fin.ext (by have := j.isLt; omega)
    subst this; simp [headSlide]
  | k + 1, j => by
    have ih := headSlide_val k
    rw [headSlide, Perm.mul_apply, Perm.viaEmbeddingHom_apply]
    by_cases j0 : j = 0
    · subst j0
      rw [Perm.viaEmbedding_apply_of_notMem _ _ _ (by rintro ⟨i, hi⟩; exact Fin.succ_ne_zero i hi)]
      simp [adjacentSwap]
    · obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr j0
      have e : (Fin.succEmb (k + 1)) i = i.succ := rfl
      rw [← e, Perm.viaEmbedding_apply, Fin.coe_succEmb]
      have hv := ih i
      by_cases hi : i.val = k
      · have h0 : headSlide k i = 0 := Fin.ext (by rw [hv]; simp [hi])
        rw [h0]
        simp [adjacentSwap, hi]
      · rw [adjacentSwap, Equiv.swap_apply_of_ne_of_ne]
        · simp [hv, hi]
        · intro h; have := congrArg Fin.val h; simp [hv, hi] at this
        · intro h; have := congrArg Fin.val h; simp [hv, hi] at this

/-- The first two wires of the grouped double cable of `r + 2` slots skipped. -/
def skipTwo (r : ℕ) : Fin ((r + 1) + (r + 1)) ↪ Fin ((r + 2) + (r + 2)) :=
  ⟨fun j => ⟨j.val + 2, by have := j.isLt; omega⟩, fun a b h => Fin.ext (by
    have := congrArg Fin.val h; simp at this; omega)⟩

/-- The wires `1, …, r + 2` of the grouped double cable of `r + 2` slots. -/
def skipOne (r : ℕ) : Fin (r + 2) ↪ Fin ((r + 2) + (r + 2)) :=
  ⟨fun j => ⟨j.val + 1, by have := j.isLt; omega⟩, fun a b h => Fin.ext (by
    have := congrArg Fin.val h; simp at this; omega)⟩

/-- Skipping two ports shifts by two. -/
@[simp] theorem skipTwo_val (r : ℕ) (j : Fin ((r + 1) + (r + 1))) :
    (skipTwo r j).val = j.val + 2 := rfl

/-- Skipping one port shifts by one. -/
@[simp] theorem skipOne_val (r : ℕ) (j : Fin (r + 2)) : (skipOne r j).val = j.val + 1 := rfl

/-- Skipping two ports preserves consecutive ports. -/
theorem skipTwo_consecutive (r : ℕ) : PreservesConsecutivePorts (skipTwo r) := by
  intro i; simp only [skipTwo_val, Fin.val_castSucc, Fin.val_succ]

/-- Skipping one port preserves consecutive ports. -/
theorem skipOne_consecutive (r : ℕ) : PreservesConsecutivePorts (skipOne r) := by
  intro i; simp only [skipOne_val, Fin.val_castSucc, Fin.val_succ]

/-- **The grouping shuffle in the first slot**: grouping `r + 2` copied wires is the slide of the
head of the second block to position `1` followed by the grouping of the remaining `r + 1`
copied wires. -/
theorem cableCopyOutputShuffle_succ_head (r : ℕ) :
    Core.cableCopyOutputShuffle (r + 2) =
      Perm.viaEmbeddingHom (skipTwo r) (Core.cableCopyOutputShuffle (r + 1)) *
        Perm.viaEmbeddingHom (skipOne r) (headSlide (r + 1)) := by
  ext j
  rw [Perm.mul_apply, Perm.viaEmbeddingHom_apply, Perm.viaEmbeddingHom_apply,
    cableCopyOutputShuffle_val]
  have notOne : ∀ j' : Fin ((r + 2) + (r + 2)), j'.val = 0 ∨ r + 3 ≤ j'.val →
      j' ∉ Set.range (skipOne r) := by
    rintro j' h ⟨i, hi⟩; have := congrArg Fin.val hi; have := i.isLt
    simp only [skipOne_val] at *; omega
  have notTwo : ∀ j' : Fin ((r + 2) + (r + 2)), j'.val < 2 → j' ∉ Set.range (skipTwo r) := by
    rintro j' h ⟨i, hi⟩; have := congrArg Fin.val hi; simp only [skipTwo_val] at *; omega
  by_cases j0 : j.val = 0
  · rw [Perm.viaEmbedding_apply_of_notMem _ _ j (notOne j (Or.inl j0)),
      Perm.viaEmbedding_apply_of_notMem _ _ j (notTwo j (by omega))]
    simp [j0]
  · by_cases jr : j.val ≤ r + 2
    · let i : Fin (r + 2) := ⟨j.val - 1, by omega⟩
      have hi : skipOne r i = j := Fin.ext (by simp only [skipOne_val, i]; omega)
      rw [← hi, Perm.viaEmbedding_apply]
      have hv := headSlide_val (r + 1) i
      simp only [i] at hv
      by_cases last : j.val = r + 2
      · have h1 : (skipOne r (headSlide (r + 1) i)).val = 1 := by
          rw [skipOne_val, hv]; simp [last]
        rw [Perm.viaEmbedding_apply_of_notMem _ _ _ (notTwo _ (by omega)), h1, hi]
        simp [last]
      · let i' : Fin ((r + 1) + (r + 1)) := ⟨j.val - 1, by omega⟩
        have h2 : skipOne r (headSlide (r + 1) i) = skipTwo r i' := Fin.ext (by
          rw [skipOne_val, skipTwo_val, hv]; simp only [i']; split_ifs <;> omega)
        rw [h2, Perm.viaEmbedding_apply, skipTwo_val, cableCopyOutputShuffle_val, hi]
        simp only [i']
        split_ifs <;> omega
    · let i' : Fin ((r + 1) + (r + 1)) := ⟨j.val - 2, by have := j.isLt; omega⟩
      rw [Perm.viaEmbedding_apply_of_notMem _ _ j (notOne j (Or.inr (by omega)))]
      have h2 : j = skipTwo r i' := Fin.ext (by simp only [skipTwo_val, i']; omega)
      rw [h2, Perm.viaEmbedding_apply, skipTwo_val, skipTwo_val, cableCopyOutputShuffle_val]
      simp only [i']
      split_ifs <;> omega

/-- Agreement off the skip-two ports. -/
theorem equalOffPorts_skipTwo {r : ℕ} {C : Type} (u w : Fin ((r + 2) + (r + 2)) → C) :
    EqualOffPorts (skipTwo r) u w ↔ ∀ j : Fin ((r + 2) + (r + 2)), j.val < 2 → u j = w j := by
  constructor
  · intro h j hj
    exact h j (by rintro ⟨i, hi⟩; have := congrArg Fin.val hi; simp only [skipTwo_val] at this; omega)
  · intro h j hj
    refine h j ?_
    by_contra lt
    exact hj ⟨⟨j.val - 2, by have := j.isLt; omega⟩, Fin.ext (by simp only [skipTwo_val]; omega)⟩

/-- Two words agree off the skip-one ports iff they agree at port `0` and at every port from `r +
    3` on. -/
theorem equalOffPorts_skipOne {r : ℕ} {C : Type} (w v : Fin ((r + 2) + (r + 2)) → C) :
    EqualOffPorts (skipOne r) w v ↔
      ∀ j : Fin ((r + 2) + (r + 2)), (j.val = 0 ∨ r + 3 ≤ j.val) → w j = v j := by
  constructor
  · intro h j hj
    exact h j (by
      rintro ⟨i, hi⟩; have h1 := congrArg Fin.val hi; have h2 := i.isLt
      simp only [skipOne_val] at h1; omega)
  · intro h j hj
    refine h j ?_
    by_contra lt
    exact hj ⟨⟨j.val - 1, by omega⟩, Fin.ext (by simp only [skipOne_val]; omega)⟩

/-- The output shuffle of the cable copy of one wire is trivial. -/
theorem cableCopyOutputShuffle_one : Core.cableCopyOutputShuffle 1 = 1 := by
  ext j
  rw [cableCopyOutputShuffle_val]
  have := j.isLt
  simp only [Perm.one_apply]
  split_ifs <;> omega

/-- The tuple of the double cable of `r + 2` slots with the copied head `z₀` in the first two
wires, `a` in the next `r + 1` and the tail of `y` in the last `r + 1`. -/
def headWires {r : ℕ} {C : Type} (z₀ : C) (a : Fin (r + 1) → C) (y : Fin (r + 2) → C) :
    Fin ((r + 2) + (r + 2)) → C := fun j =>
  if j.val < 2 then z₀ else
    if h : j.val < r + 3 then a ⟨j.val - 2, by omega⟩ else
      y ⟨j.val - (r + 2), by have := j.isLt; omega⟩

/-- Adding head wires is injective. -/
theorem headWires_injective {r : ℕ} {C : Type} (z₀ : C) (y : Fin (r + 2) → C) :
    Function.Injective fun a : Fin (r + 1) → C => headWires z₀ a y := by
  intro a b h
  have h' : headWires z₀ a y = headWires z₀ b y := h
  funext i
  have := congrFun h' ⟨i.val + 2, by omega⟩
  unfold headWires at this
  have c1 : ¬ ((⟨i.val + 2, by omega⟩ : Fin ((r + 2) + (r + 2))).val < 2) := by simp
  have c2 : (⟨i.val + 2, by omega⟩ : Fin ((r + 2) + (r + 2))).val < r + 3 := by simp; omega
  simp only [c1, c2, ↓reduceIte, ↓reduceDIte] at this
  simpa using this

/-- The head wires take the value `z₀` at the first two ports. -/
theorem headWires_low {r : ℕ} {C : Type} (z₀ : C) (a : Fin (r + 1) → C) (y : Fin (r + 2) → C)
    (j : Fin ((r + 2) + (r + 2))) (h : j.val < 2) : headWires z₀ a y j = z₀ := by
  simp [headWires, h]

/-- At the ports `2 ≤ j < r + 3` the head wires read `a` at position `j - 2`. -/
theorem headWires_mid {r : ℕ} {C : Type} (z₀ : C) (a : Fin (r + 1) → C) (y : Fin (r + 2) → C)
    (j : Fin ((r + 2) + (r + 2))) (h₁ : 2 ≤ j.val) (h₂ : j.val < r + 3) :
    headWires z₀ a y j = a ⟨j.val - 2, by omega⟩ := by
  have : ¬ j.val < 2 := by omega
  simp [headWires, this, h₂]

/-- The high entries of the head wires. -/
theorem headWires_high {r : ℕ} {C : Type} (z₀ : C) (a : Fin (r + 1) → C) (y : Fin (r + 2) → C)
    (j : Fin ((r + 2) + (r + 2))) (h : r + 3 ≤ j.val) :
    headWires z₀ a y j = y ⟨j.val - (r + 2), by have := j.isLt; omega⟩ := by
  have h1 : ¬ j.val < 2 := by omega
  have h2 : ¬ j.val < r + 3 := by omega
  simp [headWires, h1, h2]

/-- The entries of an appended tuple in the first part. -/
theorem fin_append_low {m n : ℕ} {C : Type} (x : Fin m → C) (y : Fin n → C) (j : Fin (m + n))
    (h : j.val < m) : Fin.append x y j = x ⟨j.val, h⟩ := by
  rw [fin_append_apply]; simp [h]

/-- The entries of an appended tuple in the second part. -/
theorem fin_append_high {m n : ℕ} {C : Type} (x : Fin m → C) (y : Fin n → C) (j : Fin (m + n))
    (h : m ≤ j.val) : Fin.append x y j = y ⟨j.val - m, by have := j.isLt; omega⟩ := by
  rw [fin_append_apply]
  have : ¬ j.val < m := by omega
  simp [this]

/-- The first adjacent pair of wire ports sends `0` to `0`. -/
theorem adjacentWirePorts_zero_zero {k : ℕ} : adjacentWirePorts (0 : Fin (k + 1)) 0 = 0 := by
  ext; simp [adjacentWirePorts]

/-- The first adjacent pair of wire ports sends `1` to `1`. -/
theorem adjacentWirePorts_zero_one {k : ℕ} : adjacentWirePorts (0 : Fin (k + 1)) 1 = 1 := by
  ext; simp [adjacentWirePorts]

namespace CodeFamily

variable (G : CodeFamily Unit)

/-- The self-ports of a code are its self-crossing. -/
theorem selfPorts_apply (x y : Fin 2 → G.X ()) :
    G.selfPorts () x y = G.cross () () (x 0, x 1) (y 0, y 1) := rfl

/-- **The coherent exchange of a slide is the cabled crossing**: moving the last wire to the front
passes it through the others by the crossing. -/
theorem exchange_headSlide_apply : ∀ (k : ℕ) (u v : Fin (k + 1) → G.X ()),
    physicalExchangeRepresentation (n := k) (G.selfPorts ()) (G.selfPorts_square ())
        (G.selfPorts_braid ()) (headSlide k) u v =
      cableBlocks (fun _ : Fin k => G.cross () ()) (fun i => u i.succ) (fun i => v i.castSucc)
        (u 0) (v (Fin.last k))
  | 0, u, v => by
    simp only [headSlide, map_one, Matrix.one_apply]
    have : cableBlocks (fun _ : Fin 0 => G.cross () ()) (fun i => u i.succ)
        (fun i => v i.castSucc) = 1 := by simp [cableBlocks]
    rw [this, Matrix.one_apply]
    have e : (u = v) ↔ (u 0 = v (Fin.last 0)) := by
      constructor
      · rintro rfl; rfl
      · intro h; funext i; fin_cases i; exact h
    simp only [e]
  | k + 1, u, v => by
    have ih := exchange_headSlide_apply k
    rw [headSlide, map_mul, physicalExchangeRepresentation_swap,
      physicalExchangeRepresentation_viaEmbedding _ _ _ _ (succEmb_consecutive k), Matrix.mul_apply,
      sum_fin_cons, Finset.sum_eq_single (v 0)]
    · rw [sum_fin_cons, Finset.sum_comm, Finset.sum_eq_single (fun j : Fin k => u j.succ.succ)]
      · rw [cableBlocks_succ, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [placedExchange, localizeMatrix_apply, equalOffPorts_adjacentWirePorts_zero,
          equalOffPorts_succEmb, Fin.cons_succ, Fin.cons_zero, ite_true, ih, selfPorts_apply,
          Function.comp_apply, adjacentWirePorts_zero_zero, adjacentWirePorts_zero_one]
        simp only [Fin.coe_succEmb, Fin.cons_one, Fin.cons_succ, Fin.cons_zero, Fin.succ_last,
          ← Fin.succ_castSucc, Fin.succ_zero_eq_one, Fin.castSucc_zero]
        rfl
      · intro c _ hc
        refine Finset.sum_eq_zero fun b _ => ?_
        have : ¬ ((fun j : Fin k => u j.succ.succ) =
            fun j => (Fin.cons (v 0) (Fin.cons b c) : Fin (k + 2) → G.X ()) j.succ.succ) := by
          intro h; apply hc; funext j; have := congrFun h j; simpa using this.symm
        simp only [placedExchange, localizeMatrix_apply, equalOffPorts_adjacentWirePorts_zero,
          this, ite_false, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a _ ha
      refine Finset.sum_eq_zero fun w _ => ?_
      have : ¬ ((Fin.cons a w : Fin (k + 2) → G.X ()) 0 = v 0) := by simpa using ha
      simp only [localizeMatrix_apply, equalOffPorts_succEmb, this, ite_false, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- **The frame product of one code as a coherent exchange**: at `r + 1` slots,
`frameMul(z; x, y) = ρ(shuffle)(z interleaved with itself, x ++ y)`. -/
theorem frameMul_eq_exchange_shuffle : ∀ (r : ℕ) (z x y : Fin (r + 1) → G.X ()),
    G.frameMul (fun _ : Fin (r + 1) => ()) z (x, y) =
      physicalExchangeRepresentation (n := (r + 1) + r) (G.selfPorts ()) (G.selfPorts_square ())
        (G.selfPorts_braid ()) (Core.cableCopyOutputShuffle (r + 1))
        (Core.interleavedCableCopyRow (r + 1) z) (Fin.append x y : Fin ((r + 1) + (r + 1)) → G.X ())
  | 0, z, x, y => by
    rw [cableCopyOutputShuffle_one, map_one, Matrix.one_apply, frameMul_succ]
    have hsum : ∀ c : G.Tup (fun i : Fin 0 => ((fun _ : Fin (0 + 1) => ()) i.succ)),
        c = fun i => i.elim0 := fun c => funext fun i => i.elim0
    rw [Fintype.sum_eq_single (fun i => i.elim0) (fun c hc => (hc (hsum c)).elim)]
    have one : G.headCross (fun _ : Fin (0 + 1) => ()) (fun i => i.elim0) (Fin.tail x) = 1 := by
      simp [headCross, cableBlocks]
    rw [one, frameMul_zero, mul_one, Matrix.one_apply]
    have e : (Core.interleavedCableCopyRow 1 z = Fin.append x y) ↔ (x 0 = z 0 ∧ z 0 = y 0) := by
      constructor
      · intro h
        have h0 := congrFun h 0
        have h1 := congrFun h 1
        simp only [Core.interleavedCableCopyRow, fin_append_apply] at h0 h1
        simp at h0 h1
        exact ⟨h0.symm, h1⟩
      · rintro ⟨h0, h1⟩
        funext j
        simp only [Core.interleavedCableCopyRow, fin_append_apply]
        have := j.isLt
        have one : ∀ (f : Fin (0 + 1) → G.X ()) (i : Fin (0 + 1)), f i = f 0 :=
          fun f i => congrArg f (Fin.ext (by have := i.isLt; simp only [Fin.val_zero]; omega))
        split_ifs with hj
        · rw [one z, one x]; exact h0.symm
        · rw [one z, one y]; exact h1
    by_cases h0 : x 0 = z 0 <;> by_cases h1 : z 0 = y 0 <;> simp [e, h0, h1]
  | r + 1, z, x, y => by
    have ih := frameMul_eq_exchange_shuffle r
    rw [frameMul_succ, cableCopyOutputShuffle_succ_head, map_mul,
      physicalExchangeRepresentation_viaEmbedding _ _ _ _ (skipTwo_consecutive r),
      physicalExchangeRepresentation_viaEmbedding _ _ _ _ (skipOne_consecutive r), Matrix.mul_apply]
    simp only [localizeMatrix_apply, equalOffPorts_skipTwo, equalOffPorts_skipOne]
    have row0 : ∀ j : Fin ((r + 2) + (r + 2)), j.val < 2 →
        Core.interleavedCableCopyRow (r + 2) z j = z 0 := by
      intro j hj
      simp only [Core.interleavedCableCopyRow]
      congr 1; ext; simp; omega
    by_cases hx : x 0 = z 0
    · rw [ite_eq_left hx]
      refine Eq.trans ?_ (sum_eq_sum_comp_of_support (fun a => headWires (z 0) a y)
        (headWires_injective _ _) _ ?_).symm
      · refine Finset.sum_congr rfl fun a _ => ?_
        have c1 : ∀ j : Fin ((r + 2) + (r + 2)), j.val < 2 →
            Core.interleavedCableCopyRow (r + 2) z j = headWires (z 0) a y j := by
          intro j hj; rw [row0 j hj, headWires_low _ _ _ _ hj]
        have c2 : ∀ j : Fin ((r + 2) + (r + 2)), (j.val = 0 ∨ r + 3 ≤ j.val) →
            headWires (z 0) a y j = Fin.append x y j := by
          intro j hj
          rcases hj with hj | hj
          · rw [headWires_low _ _ _ _ (by omega), fin_append_low _ _ _ (by omega), ← hx]
            first | (congr 1; ext; simp; omega) | (congr 1; ext; simp) | (congr 1) | rfl
          · rw [headWires_high _ _ _ _ hj, fin_append_high _ _ _ (by omega)]
        rw [ite_eq_left c1, ite_eq_left c2, ih, exchange_headSlide_apply, mul_comm]
        have rowT : Core.interleavedCableCopyRow (r + 2) z ∘ skipTwo r =
            Core.interleavedCableCopyRow (r + 1) (Fin.tail z) := by
          funext j
          simp only [Function.comp_apply, Core.interleavedCableCopyRow, Fin.tail]
          first | (congr 1; ext; simp; omega) | (congr 1; ext; simp) | (congr 1) | rfl
        have wT : headWires (z 0) a y ∘ skipTwo r = Fin.append a (Fin.tail y) := by
          funext j
          rw [Function.comp_apply]
          by_cases hj : j.val < r + 1
          · rw [headWires_mid _ _ _ _ (by simp) (by simp; omega), fin_append_low _ _ _ hj]
            first | (congr 1; ext; simp; omega) | (congr 1; ext; simp) | (congr 1) | rfl
          · rw [headWires_high _ _ _ _ (by simp; omega), fin_append_high _ _ _ (by omega)]
            simp only [Fin.tail]
            first | (congr 1; ext; simp; omega) | (congr 1; ext; simp) | (congr 1) | rfl
        have e1 : (fun i : Fin (r + 1) => (headWires (z 0) a y ∘ skipOne r) i.succ) = a := by
          funext i
          rw [Function.comp_apply, headWires_mid _ _ _ _ (by simp) (by simp; omega)]
          first | (congr 1; ext; simp; omega) | (congr 1; ext; simp) | (congr 1) | rfl
        have e2 : (fun i : Fin (r + 1) => (Fin.append x y ∘ skipOne r) i.castSucc) = Fin.tail x := by
          funext i
          rw [Function.comp_apply, fin_append_low _ _ _ (by simp; omega)]
          simp only [Fin.tail]
          first | (congr 1; ext; simp; omega) | (congr 1; ext; simp) | (congr 1) | rfl
        have e3 : (headWires (z 0) a y ∘ skipOne r) 0 = z 0 := by
          rw [Function.comp_apply, headWires_low _ _ _ _ (by simp)]
        have e4 : (Fin.append x y ∘ skipOne r) (Fin.last (r + 1)) = y 0 := by
          rw [Function.comp_apply, fin_append_high _ _ _ (by simp)]
          first | (congr 1; ext; simp; omega) | (congr 1; ext; simp) | (congr 1) | rfl
        simp only [rowT, wT, e1, e2, e3, e4]
        rfl
      · intro w hw
        refine ⟨fun i => w ⟨i.val + 2, by omega⟩, ?_⟩
        have hw1 : ∀ j : Fin ((r + 2) + (r + 2)), j.val < 2 →
            Core.interleavedCableCopyRow (r + 2) z j = w j := by
          by_contra h; apply hw; rw [ite_eq_right h, zero_mul]
        have hw2 : ∀ j : Fin ((r + 2) + (r + 2)), (j.val = 0 ∨ r + 3 ≤ j.val) →
            w j = Fin.append x y j := by
          by_contra h; apply hw; rw [ite_eq_right h, mul_zero]
        funext j
        beta_reduce
        by_cases h1 : j.val < 2
        · rw [headWires_low _ _ _ _ h1, ← hw1 j h1, row0 j h1]
        · by_cases h2 : j.val < r + 3
          · rw [headWires_mid _ _ _ _ (by omega) h2]
            congr 1; ext; simp; omega
          · rw [headWires_high _ _ _ _ (by omega), hw2 j (Or.inr (by omega)),
              fin_append_high _ _ _ (by omega)]
    · rw [ite_eq_right hx]
      symm
      refine Finset.sum_eq_zero fun w _ => ?_
      by_cases h1 : ∀ j : Fin ((r + 2) + (r + 2)), j.val < 2 →
          Core.interleavedCableCopyRow (r + 2) z j = w j
      · by_cases h2 : ∀ j : Fin ((r + 2) + (r + 2)), (j.val = 0 ∨ r + 3 ≤ j.val) →
            w j = Fin.append x y j
        · exfalso
          apply hx
          have a1 := h1 ⟨0, by omega⟩ (by simp)
          have a2 := h2 ⟨0, by omega⟩ (Or.inl rfl)
          rw [row0 _ (by simp)] at a1
          rw [a1, a2, fin_append_apply, dite_eq_left (by simp)]
          rfl
        · rw [ite_eq_right h2, mul_zero]
      · rw [ite_eq_right h1, zero_mul]

/-- **The frame product of one code is the adjoint of the grouped cable COPY** of the
one-code library, at `n + 2` slots. -/
theorem frameMul_eq_physicalCableCopy (n : ℕ) :
    G.frameMul (fun _ : Fin (n + 2) => ()) =
      (physicalCableCopy (n := n) (G.selfPorts ()) (G.selfPorts_square ())
        (G.selfPorts_braid ()))ᴴ := by
  ext z ⟨x, y⟩
  rw [frameMul_eq_exchange_shuffle G (n + 1)]
  have hc := congrFun (congrFun (physicalExchangeRepresentation_conjTranspose (n := (n + 2) + (n + 1))
    (G.selfPorts ()) (G.selfPorts_square ()) (G.selfPorts_braid ()) (G.selfPorts_adjoint ())
    (Core.cableCopyOutputShuffle (n + 2))⁻¹) (Core.interleavedCableCopyRow (n + 2) z))
    (Fin.append x y : Fin ((n + 2) + (n + 2)) → G.X ())
  rw [inv_inv, conjTranspose_apply] at hc
  rw [← hc]
  change _ = star (∑ v, physicalExchangeRepresentation (n := (n + 2) + (n + 1)) (G.selfPorts ())
    (G.selfPorts_square ()) (G.selfPorts_braid ()) (Core.cableCopyOutputShuffle (n + 2)).symm
      (Fin.append x y : Fin ((n + 2) + (n + 2)) → G.X ()) v * interleavedCableCopy (C := G.X ()) (n + 2) v z)
  simp only [interleavedCableCopy_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  rfl

end CodeFamily

end SymPlGH.Evaluation.Frames
