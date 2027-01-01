module

public import SymPlGH.Evaluation.Frames.FusedSlotCopySorts
public import SymPlGH.Evaluation.Frames.SlotResolution

/-!
# The COPY of the last wire read on the sectors of the fused frame (Lemma 13.19)

See Lemma 13.19 and Theorem 13.16 (all calculations can be made faithfully with literal exchanges and
coordinate COPY on abstract sets `X_s`; slot products, units, adjoints and permutations on the full frame are
actual; the merges `β_i=m(I⊗γ_i)`).

The COPY of the last wire of the fused code, read between the sector of the sorts `w` and the sector of the sorts
with the last one repeated, is the COPY of the code of the last slot beside the identity on the other slots (the
exchanges of the fused code read in the same way are `SymPlGH.Record.Direct.adjacentZero_apply` and
`adjacentSucc_apply`):

* `sectorConj_apply`: the reading of a fused matrix between two sectors, in entries;
* `copyLastWireMatrix_cons_apply`: the COPY of the last wire is the identity on the first wire beside the COPY of the
  last wire of the others;
* `sector_copyLast_one`: on one slot of sort `s`, the reading is the COPY `copyMatrix` of the code `s`;
* `sector_copyLast_succ_eq`: on more slots, it is the identity on the first slot tensored with the
  reading on the others.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames

open Matrix SymPlGH.CopyPartition
open scoped Kronecker

/-- **The COPY of the last wire is the identity on the first wire beside the COPY of the last wire of the others.** -/
theorem copyLastWireMatrix_cons_apply {C : Type*} [DecidableEq C] {m : ℕ} (a b : C) (y : Fin (m + 2) → C)
    (x : Fin (m + 1) → C) :
    copyLastWireMatrix (C := C) (K := ℂ) (n := m + 1) (Fin.cons a y) (Fin.cons b x) =
      if a = b then copyLastWireMatrix (C := C) (K := ℂ) (n := m) y x else 0 := by
  have hcopy : appendLastCopy (Fin.cons b x : Fin (m + 2) → C) = Fin.cons b (appendLastCopy x) := by
    unfold appendLastCopy
    rw [Fin.cons_snoc_eq_snoc_cons]
    congr 1
  simp only [copyLastWireMatrix]
  rw [hcopy]
  by_cases h : a = b
  · subst h
    by_cases e : appendLastCopy x = y
    · rw [ite_eq_left e, ite_eq_left rfl, ite_eq_left (by rw [e])]
    · rw [ite_eq_right e, ite_eq_left rfl, ite_eq_right (fun e' => e (Fin.cons_inj.mp e').2)]
  · rw [ite_eq_right h, ite_eq_right]
    intro e
    exact h (Fin.cons_inj.mp e).1.symm

namespace CodeFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ)

/-- **The reading of a fused matrix between two sectors, in entries.** -/
theorem sectorConj_apply {N N' : ℕ} (w : Fin N → σ) (v : Fin N' → σ) (M : Matrix (Fin N' → F.Pt) (Fin N → F.Pt) ℂ)
    (x : F.Tup v) (y : F.Tup w) :
    ((F.sectorMat v)ᴴ * M * F.sectorMat w) x y = M (F.sectorEmb v x) (F.sectorEmb w y) := by
  simp [sectorMat, Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- **The tuples on the sorts `cons s r`**: the point of the first slot and the tuple on `r`. -/
def consSplit {m : ℕ} (s : σ) (r : Fin m → σ) : F.Tup (Fin.cons s r : Fin (m + 1) → σ) ≃ F.X s × F.Tup r :=
  (Fin.consEquiv fun i => F.X ((Fin.cons s r : Fin (m + 1) → σ) i)).symm

/-- The embedded tuple of a tuple on the sorts `cons s r`: its first point, then the embedded tail. -/
theorem sectorEmb_cons {m : ℕ} (s : σ) (r : Fin m → σ) (y : F.Tup (Fin.cons s r : Fin (m + 1) → σ)) :
    F.sectorEmb (Fin.cons s r : Fin (m + 1) → σ) y =
      Fin.cons ⟨s, (F.consSplit s r y).1⟩ (F.sectorEmb r (F.consSplit s r y).2) := by
  funext i
  refine Fin.cases rfl (fun j => rfl) i

/-- **The COPY of the last wire on one slot of sort `s`, read on the sectors, is the COPY of the code `s`.** -/
theorem sector_copyLast_one (s : σ) (x : F.Tup ![s, s]) (y : F.Tup ![s]) :
    ((F.sectorMat ![s, s])ᴴ * copyLastWireMatrix (C := F.Pt) (K := ℂ) (n := 0) * F.sectorMat ![s]) x y =
      copyMatrix (F.X s) (x 0, x 1) (y 0) := by
  have hy : F.sectorEmb ![s] y = Fin.cons ⟨s, y 0⟩ Fin.elim0 := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    rfl
  have hx : F.sectorEmb ![s, s] x = Fin.cons ⟨s, x 0⟩ (Fin.cons ⟨s, x 1⟩ Fin.elim0) := by
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    have hj : j = 0 := Subsingleton.elim _ _
    subst hj
    rfl
  have hc : appendLastCopy (Fin.cons (⟨s, y 0⟩ : F.Pt) Fin.elim0 : Fin 1 → F.Pt) =
      Fin.cons ⟨s, y 0⟩ (Fin.cons ⟨s, y 0⟩ Fin.elim0) := by
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    have hj : j = 0 := Subsingleton.elim _ _
    subst hj
    rfl
  rw [sectorConj_apply, hx, hy]
  simp only [copyLastWireMatrix, copyMatrix]
  rw [hc]
  split_ifs with h1 h2 h2
  · rfl
  · exfalso
    apply h2
    have e0 := congrFun h1 0
    have e1 := congrFun h1 1
    simp only [Fin.cons_zero, Fin.cons_one] at e0 e1
    exact ⟨(eq_of_heq (Sigma.mk.inj_iff.mp e0).2).symm, (eq_of_heq (Sigma.mk.inj_iff.mp e1).2).symm⟩
  · exfalso
    apply h1
    obtain ⟨a, b⟩ := h2
    rw [a, b]
  · rfl

/-- **The COPY of the last wire on the slots of sorts `cons s r`, read on the sectors**: the identity on the first slot
tensored with the reading on the others. -/
theorem sector_copyLast_succ_eq {m : ℕ} (s : σ) (r : Fin (m + 1) → σ) (r' : Fin (m + 2) → σ) :
    (F.sectorMat (Fin.cons s r' : Fin (m + 3) → σ))ᴴ * copyLastWireMatrix (C := F.Pt) (K := ℂ) (n := m + 1) *
        F.sectorMat (Fin.cons s r : Fin (m + 2) → σ) =
      ((1 : Matrix (F.X s) (F.X s) ℂ) ⊗ₖ
          ((F.sectorMat r')ᴴ * copyLastWireMatrix (C := F.Pt) (K := ℂ) (n := m) * F.sectorMat r)).submatrix
        (F.consSplit s r') (F.consSplit s r) := by
  ext x y
  rw [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, sectorConj_apply, sectorEmb_cons,
    sectorEmb_cons, copyLastWireMatrix_cons_apply, sectorConj_apply]
  by_cases h : (F.consSplit s r' x).1 = (F.consSplit s r y).1
  · rw [ite_eq_left (by rw [h]), ite_eq_left h, one_mul]
  · rw [ite_eq_right (fun e => h (eq_of_heq (Sigma.mk.inj_iff.mp e).2)), ite_eq_right h, zero_mul]

end CodeFamily

end SymPlGH.Evaluation.Frames
