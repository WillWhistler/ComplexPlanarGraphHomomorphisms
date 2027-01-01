module

public import SymPlGH.Evaluation.Frames.FusedCode
public import SymPlGH.Evaluation.Frames.Frame
public import SymPlGH.Evaluation.Frames.FrameCableCopy

/-!
# The frame of a family as a sector of the frame of the fused code (Section 13)

See Lemma 13.19: the full frame has slots of given sorts; the product moves the second
factor past the first by the crossings of the codes and multiplies slotwise. For the fused code
(`CodeFamily.fused`, one code on the points `Σ s, X s` of all codes) the frame on `N` slots has
tuples `Fin N → Σ s, X s`. A tuple of the family's frame on slots `sort` is the tuple of the fused
frame whose labels lie in the sorts `sort` (`CodeFamily.sectorEmb`); these tuples form the sector
`CodeFamily.InSector sort`.

* `CodeFamily.frameMul_sector`: the family's frame product is the fused frame product on the sector.
* `CodeFamily.fused_frameMul_ne_zero`: the fused frame product only multiplies tuples with equal
  sorts slot by slot, so it preserves every sector.
* `CodeFamily.sum_sector`: a sum over the fused tuples whose terms vanish off a sector is the sum
  over the family's tuples.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Opened
open scoped Matrix

namespace CodeFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ)

/-- The frame product of the fused code on `N` slots. -/
def fusedMul (N : ℕ) : Matrix (Fin N → F.Pt) ((Fin N → F.Pt) × (Fin N → F.Pt)) ℂ :=
  F.fused.frameMul (fun _ : Fin N => ())

/-- On the empty word every entry of the fused frame product is `1`. -/
theorem fusedMul_zero (z x y : Fin 0 → F.Pt) : F.fusedMul 0 z (x, y) = 1 := rfl

/-- Recursive formula for the fused frame product on `N + 1` slots: the head slot must agree with
    the output, and the fused head crossing is summed against the product of the tails. -/
theorem fusedMul_succ {N : ℕ} (z x y : Fin (N + 1) → F.Pt) :
    F.fusedMul (N + 1) z (x, y) = if x 0 = z 0 then
      ∑ a : Fin N → F.Pt, cableBlocks (fun _ : Fin N => F.fusedCross) a (Fin.tail x) (z 0) (y 0) *
        F.fusedMul N (Fin.tail z) (a, Fin.tail y) else 0 := rfl

/-- The tuple of the fused frame whose label at slot `i` is `x i` of sort `sort i`. -/
def sectorEmb {N : ℕ} (sort : Fin N → σ) (x : F.Tup sort) : Fin N → F.Pt := fun i => ⟨sort i, x i⟩

/-- The embedding of the tuples of a sort word into the fused tuples is injective. -/
theorem sectorEmb_injective {N : ℕ} (sort : Fin N → σ) : Function.Injective (F.sectorEmb sort) := by
  intro x y h
  funext i
  have := congrFun h i
  simp only [sectorEmb, Sigma.mk.inj_iff, heq_eq_eq, true_and] at this
  exact this

/-- The sector of the fused tuples whose labels have the sorts `sort`. -/
def InSector {N : ℕ} (sort : Fin N → σ) (w : Fin N → F.Pt) : Prop := ∀ i, (w i).1 = sort i

instance {N : ℕ} (sort : Fin N → σ) (w : Fin N → F.Pt) : Decidable (F.InSector sort w) := by
  unfold InSector; infer_instance

/-- The embedded tuples of a sort word lie in its sector. -/
theorem inSector_sectorEmb {N : ℕ} (sort : Fin N → σ) (x : F.Tup sort) :
    F.InSector sort (F.sectorEmb sort x) := fun _ => rfl

/-- A fused tuple lies in the sector of a sort word iff it is in the range of the sector embedding. -/
theorem inSector_iff {N : ℕ} (sort : Fin N → σ) (w : Fin N → F.Pt) :
    F.InSector sort w ↔ w ∈ Set.range (F.sectorEmb sort) := by
  constructor
  · intro h
    refine ⟨fun i => cast (congrArg F.X (h i)) (w i).2, ?_⟩
    funext i
    exact Sigma.ext (h i).symm (cast_heq _ _)
  · rintro ⟨x, rfl⟩
    exact F.inSector_sectorEmb sort x

/-- A sum over fused tuples whose terms vanish off the sector of `sort`. -/
theorem sum_sector {N : ℕ} (sort : Fin N → σ) {M : Type} [AddCommMonoid M]
    (f : (Fin N → F.Pt) → M) (hf : ∀ w, ¬ F.InSector sort w → f w = 0) :
    ∑ w, f w = ∑ x, f (F.sectorEmb sort x) := by
  apply sum_eq_sum_comp_of_support _ (F.sectorEmb_injective sort)
  intro w hw
  by_contra h
  exact hw (hf w (fun hs => h ((F.inSector_iff sort w).1 hs)))

/-- A nonzero entry of a fused block connects points of the same sort on both sides. -/
theorem fusedBlock_apply_ne_zero {a b u w : F.Pt} (h : F.fusedBlock a b u w ≠ 0) :
    b.1 = a.1 ∧ u.1 = w.1 := by
  obtain ⟨s, a⟩ := a
  obtain ⟨s', b⟩ := b
  by_cases hs : s' = s
  · subst hs
    refine ⟨rfl, ?_⟩
    rw [fusedBlock_mk] at h
    obtain ⟨t, u⟩ := u
    obtain ⟨t', w⟩ := w
    by_contra ht
    exact h (blockDiagonal'_apply_ne _ u w ht)
  · exact absurd (by rw [F.fusedBlock_ne hs]; rfl) h

/-- The cabled fused crossing only connects labels of equal sorts. -/
theorem cableBlocks_fused_ne_zero : ∀ {k : ℕ} (a c : Fin k → F.Pt) (u v : F.Pt),
    cableBlocks (fun _ : Fin k => F.fusedCross) a c u v ≠ 0 →
      (∀ i, (a i).1 = (c i).1) ∧ u.1 = v.1
  | 0, a, c, u, v, h => by
    refine ⟨fun i => i.elim0, ?_⟩
    have : cableBlocks (fun _ : Fin 0 => F.fusedCross) a c = 1 := by simp [cableBlocks]
    rw [this, Matrix.one_apply] at h
    by_contra hu
    exact h (ite_eq_right (fun e => hu (congrArg Sigma.fst e)))
  | k + 1, a, c, u, v, h => by
    rw [cableBlocks_succ, Matrix.mul_apply] at h
    obtain ⟨w, _, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have h1 := F.fusedBlock_apply_ne_zero (left_ne_zero_of_mul hw)
    have h2 := cableBlocks_fused_ne_zero (fun i => a i.succ) (fun i => c i.succ) w v
      (right_ne_zero_of_mul hw)
    refine ⟨fun i => ?_, h1.2.trans h2.2⟩
    refine Fin.cases ?_ (fun j => h2.1 j) i
    exact h1.1.symm

/-- On tuples of given sorts the cabled fused crossing is block diagonal, with the cabled crossings
of the codes as blocks. -/
theorem cableBlocks_fused_sector : ∀ {k : ℕ} (w : Fin k → σ) (a c : ∀ i, F.X (w i)),
    cableBlocks (fun _ : Fin k => F.fusedCross) (fun i => (⟨w i, a i⟩ : F.Pt))
        (fun i => (⟨w i, c i⟩ : F.Pt)) =
      blockDiagonal' fun t => cableBlocks (fun i => F.cross (w i) t) a c
  | 0, w, a, c => by
    simp only [cableBlocks, List.ofFn_zero, List.prod_nil]
    exact blockDiagonal'_one.symm
  | k + 1, w, a, c => by
    rw [cableBlocks_succ, cableBlocks_fused_sector (fun i => w i.succ) (fun i => a i.succ)
      (fun i => c i.succ), passageBlock_fusedCross, fusedBlock_mk, ← blockDiagonal'_mul]
    congr 1
    funext t
    rw [cableBlocks_succ]

/-- **The family's frame product is the fused frame product on the sector** (for Lemma 13.28). -/
theorem frameMul_sector : ∀ {N : ℕ} (sort : Fin N → σ) (z x y : F.Tup sort),
    F.frameMul sort z (x, y) =
      F.fusedMul N (F.sectorEmb sort z) (F.sectorEmb sort x, F.sectorEmb sort y)
  | 0, sort, z, x, y => rfl
  | N + 1, sort, z, x, y => by
    have ih := frameMul_sector (fun i : Fin N => sort i.succ)
    rw [frameMul_succ, fusedMul_succ]
    have e0 : (F.sectorEmb sort x 0 = F.sectorEmb sort z 0) ↔ x 0 = z 0 := by
      simp [sectorEmb]
    simp only [e0]
    split_ifs with hx
    · rw [F.sum_sector (fun i : Fin N => sort i.succ)]
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [ih]
        congr 1
        change _ = cableBlocks (fun _ : Fin N => F.fusedCross)
          (fun i => (⟨sort i.succ, a i⟩ : F.Pt)) (fun i => (⟨sort i.succ, Fin.tail x i⟩ : F.Pt))
          ⟨sort 0, z 0⟩ ⟨sort 0, y 0⟩
        rw [F.cableBlocks_fused_sector (fun i : Fin N => sort i.succ), blockDiagonal'_apply_eq]
        rfl
      · intro a ha
        have hne : ¬ (∀ i, (a i).1 = (F.sectorEmb (fun i : Fin N => sort i.succ) (Fin.tail x) i).1) :=
          fun h => ha h
        by_contra h
        exact hne (F.cableBlocks_fused_ne_zero _ _ _ _ (left_ne_zero_of_mul h)).1
    · rfl

/-- **The fused frame product preserves sorts**: a nonzero entry multiplies tuples with the same
sort at every slot. -/
theorem fused_frameMul_ne_zero : ∀ {N : ℕ} (z x y : Fin N → F.Pt),
    F.fusedMul N z (x, y) ≠ 0 → (∀ i, (x i).1 = (z i).1) ∧ (∀ i, (y i).1 = (z i).1)
  | 0, z, x, y, _ => ⟨fun i => i.elim0, fun i => i.elim0⟩
  | N + 1, z, x, y, h => by
    rw [fusedMul_succ] at h
    split_ifs at h with hx
    · obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      have h1 := F.cableBlocks_fused_ne_zero _ _ _ _ (left_ne_zero_of_mul ha)
      have h2 := fused_frameMul_ne_zero (Fin.tail z) a (Fin.tail y) (right_ne_zero_of_mul ha)
      refine ⟨fun i => Fin.cases ?_ (fun j => ?_) i, fun i => Fin.cases ?_ (fun j => ?_) i⟩
      · rw [hx]
      · exact (h1.1 j).symm.trans (h2.1 j)
      · exact h1.2.symm
      · exact h2.2 j
    · exact absurd rfl h

end CodeFamily

end SymPlGH.Evaluation.Frames
