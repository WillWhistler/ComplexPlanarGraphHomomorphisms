module

public import SymPlGH.FiniteType.DegreeTensors

/-!
# Fans of paths at a mark

See Lemma 7.6: at an old terminal of
degree `k` on `L` choose `1 ≤ r ≤ h` with `r ≡ k mod h`, put `r` paths to distinct new terminals in its
exterior sector, with `h-1` edges at the old end and one at the new end of each path, and close the old
vertex and the middle vertices. Here the first mark is the old terminal; the new
terminals are appended at the end of the ordered boundary.
-/

@[expose] public section

set_option linter.unusedSimpArgs false

noncomputable section

namespace SymPlGH.FiniteType

open PlanarHom SymPlGH
open scoped BigOperators Classical

variable {C K : Type} [Fintype C] [Field K] {M : Matrix C C K}

/-- The path with one edge at `y` and `h-1` parallel edges at `X`. -/
def pathT (M : Matrix C C K) (h : ℕ) (y X : C) : K := ∑ z, M y z * M z X ^ (h - 1)

/-- Degrees after one pendant path at the first mark. -/
def pendDeg (h n : ℕ) (d : Fin (n + 1) → ℕ) : Fin (n + 2) → ℕ :=
  Fin.snoc (α := fun _ => ℕ) (fun k => d k + if k = 0 then h - 1 else 0) 1

/-- The cast from `n + 1 + 2` to `1 + (n + 2)` sends index zero to the single index of the first
    block. -/
theorem cast_zero_eq (n : ℕ) : (Fin.cast (by omega : n + 1 + 2 = 1 + (n + 2)) 0 : Fin (1 + (n + 2))) =
    Fin.castAdd (n + 2) (0 : Fin 1) := by
  ext; simp

/-- The cast from `n + 1 + 2` to `1 + (n + 2)` sends index one to the first index of the second
    block. -/
theorem cast_one_eq (n : ℕ) :
    (Fin.cast (by omega : n + 1 + 2 = 1 + (n + 2)) (Fin.succ 0) : Fin (1 + (n + 2))) =
    Fin.natAdd 1 (0 : Fin (n + 2)) := by
  ext; simp

/-- The cast from `n + 1 + 2` to `1 + (n + 2)` sends `k + 2` to the index `k + 1` of the second
    block. -/
theorem cast_succ_succ_eq {n : ℕ} (k : Fin (n + 1)) :
    (Fin.cast (by omega : n + 1 + 2 = 1 + (n + 2)) k.succ.succ : Fin (1 + (n + 2))) =
    Fin.natAdd 1 k.succ := by
  ext; simp; omega

/-- **One pendant path** at the first mark, appended as a new last mark. -/
theorem degTensors_pendant (h : ℕ) {n : ℕ} {d : Fin (n + 1) → ℕ} {f : (Fin (n + 1) → C) → K}
    (hf : f ∈ degTensors M (n + 1) d) :
    (fun p : Fin (n + 2) → C => f (fun i => p (Fin.castSucc i)) * pathT M h (p (Fin.last _)) (p 0))
      ∈ degTensors M (n + 2) (pendDeg h n d) := by
  have h1 := degTensors_prepend hf
  have h2 := degTensors_edge01_pow h1 (h - 1)
  have h3 := degTensors_prepend h2
  have h4 := degTensors_edge01 h3
  have h5 := degTensors_cast h4 (by omega : n + 1 + 2 = 1 + (n + 2))
  have h6 := degTensors_rotateBlocks h5
  have h7 := degTensors_hide (n := n + 1) h6
  refine degTensors_congr h7 ?_ ?_
  · funext i
    simp only [Function.comp_apply]
    refine Fin.lastCases ?_ (fun k => ?_) i
    · have e1 : (finAddFlip.symm (Fin.last (n + 1)).succ : Fin (1 + (n + 2))) =
          Fin.castAdd (n + 2) (0 : Fin 1) := by
        rw [Equiv.symm_apply_eq, finAddFlip_apply_castAdd]; ext; simp
      have e2 : (Fin.cast (by omega : 1 + (n + 2) = n + 1 + 2) (Fin.castAdd (n + 2) (0 : Fin 1)) :
          Fin (n + 1 + 2)) = 0 := by ext; simp
      rw [e1, e2, pendDeg, Fin.snoc_last]
      simp
    · have e1 : (finAddFlip.symm (k.castSucc).succ : Fin (1 + (n + 2))) = Fin.natAdd 1 k.succ := by
        rw [Equiv.symm_apply_eq, finAddFlip_apply_natAdd]; ext; simp
      have e2 : (Fin.cast (by omega : 1 + (n + 2) = n + 1 + 2) (Fin.natAdd 1 k.succ) :
          Fin (n + 1 + 2)) = k.succ.succ := by ext; simp
      rw [e1, e2, pendDeg, Fin.snoc_castSucc]
      have z1 : (k.succ.succ : Fin (n + 1 + 2)) ≠ 0 := Fin.succ_ne_zero _
      have z2 : (k.succ.succ : Fin (n + 1 + 2)) ≠ 1 := by
        intro h; have := congrArg Fin.val h; simp at this
      have z3 : (k.succ : Fin (n + 2)) ≠ 0 := Fin.succ_ne_zero _
      simp only [z1, z2, z3, ite_false, Fin.cons_succ, add_zero]
      by_cases hk : k = 0
      · subst hk; simp
      · have : (k.succ : Fin (n + 2)) ≠ 1 := by
          intro h; apply hk; ext; have := congrArg Fin.val h; simp at this; omega
        simp [hk, this]
  · funext p
    unfold pathT
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hq : ((Fin.cons c p ∘ finAddFlip) ∘ Fin.cast (by omega : n + 1 + 2 = 1 + (n + 2))) =
        Fin.cons (p (Fin.last _)) (Fin.cons c (fun k => p (Fin.castSucc k))) := by
      funext i
      simp only [Function.comp_apply]
      refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
      · rw [cast_zero_eq, finAddFlip_apply_castAdd, Fin.cons_zero]
        have : (Fin.natAdd (n + 2) (0 : Fin 1) : Fin (n + 2 + 1)) = (Fin.last (n + 1)).succ := by
          ext; simp
        rw [this, Fin.cons_succ]
      · rw [cast_one_eq, finAddFlip_apply_natAdd, Fin.cons_succ, Fin.cons_zero]
        exact Fin.cons_zero _ _
      · rw [cast_succ_succ_eq, finAddFlip_apply_natAdd, Fin.cons_succ, Fin.cons_succ]
        have : (Fin.castAdd 1 k.succ : Fin (n + 2 + 1)) = (k.castSucc).succ := by ext; simp
        rw [this, Fin.cons_succ]
    rw [hq]
    have e3 : (Fin.cons (p (Fin.last (n + 1))) (Fin.cons c fun k => p k.castSucc) ∘ Fin.succ) ∘
        Fin.succ = fun k : Fin (n + 1) => p k.castSucc := by
      funext k; simp
    rw [e3]
    simp only [Function.comp_apply, Fin.cons_succ, Fin.cons_zero, Fin.cons_one, Fin.castSucc_zero]
    ring

/-- Degrees after `r` pendant paths at the first mark. -/
def pendsDeg (h n r : ℕ) (d : Fin (n + 1) → ℕ) : Fin (n + r + 1) → ℕ := fun i =>
  if hi : (i : ℕ) < n + 1 then d ⟨i, hi⟩ + (if (i : ℕ) = 0 then r * (h - 1) else 0) else 1

/-- `r` pendant paths at the first mark, appended at the end. -/
theorem degTensors_pendants (h : ℕ) {n : ℕ} {d : Fin (n + 1) → ℕ} {f : (Fin (n + 1) → C) → K}
    (hf : f ∈ degTensors M (n + 1) d) : ∀ r : ℕ,
    (fun p : Fin (n + r + 1) → C => f (fun i : Fin (n + 1) => p ⟨i, by omega⟩) *
      ∏ l : Fin r, pathT M h (p ⟨n + 1 + l, by omega⟩) (p 0)) ∈
        degTensors M (n + r + 1) (pendsDeg h n r d)
  | 0 => by
    refine degTensors_congr hf ?_ ?_
    · funext i
      have : (i : ℕ) < n + 1 := i.isLt
      simp [pendsDeg, this]
    · funext p
      simp
  | r + 1 => by
    have := degTensors_pendant h (degTensors_pendants h hf r)
    refine degTensors_congr this ?_ ?_
    · funext i
      refine Fin.lastCases ?_ (fun k => ?_) i
      · have : ¬ ((Fin.last (n + r + 1) : Fin (n + (r + 1) + 1)) : ℕ) < n + 1 := by simp
        simp only [pendDeg, Fin.snoc_last, pendsDeg, this, dite_false]
      · simp only [pendDeg, Fin.snoc_castSucc, pendsDeg, Fin.val_castSucc]
        by_cases hk : (k : ℕ) < n + 1
        · have hk0 : (k = 0) ↔ ((k : ℕ) = 0) := Fin.ext_iff
          simp only [hk, dite_true, hk0]
          split_ifs <;> ring
        · have hk0 : ¬ (k = 0) := by intro h; subst h; simp at hk
          simp [hk, hk0]
    · funext p
      simp only [Fin.prod_univ_castSucc, Fin.val_castSucc, Fin.val_last]
      have e1 : (p (Fin.last (n + r + 1))) = p ⟨n + 1 + r, by omega⟩ := by
        congr 1; ext; simp; omega
      have e2 : (fun i : Fin (n + 1) => (fun i => p (Fin.castSucc i)) ⟨i, by omega⟩) =
          fun i : Fin (n + 1) => p ⟨i, by omega⟩ := rfl
      rw [e1]
      simp only [Fin.castSucc_mk, Fin.castSucc_zero]
      ring

/-- **A fan at the first mark** (for Lemma 7.6): `r+1` paths to new marks
appended at the end, then the old mark is closed. -/
theorem degTensors_fan (h : ℕ) {n : ℕ} {d : Fin (n + 1) → ℕ} {f : (Fin (n + 1) → C) → K}
    (hf : f ∈ degTensors M (n + 1) d) (r : ℕ) :
    (fun p : Fin (n + r + 1) → C => ∑ X, f (Fin.cons X (fun i : Fin n => p ⟨i, by omega⟩)) *
      ∏ l : Fin (r + 1), pathT M h (p ⟨n + l, by omega⟩) X) ∈
        degTensors M (n + r + 1) (fun i => if hi : (i : ℕ) < n then d ⟨i + 1, by omega⟩ else 1) := by
  have := degTensors_hide (n := n + r) (degTensors_pendants h hf (r + 1))
  refine degTensors_congr this ?_ ?_
  · funext i
    simp only [pendsDeg, Fin.val_succ]
    by_cases hi : (i : ℕ) < n
    · have h1 : (i : ℕ) + 1 < n + 1 := by omega
      simp [hi, h1]
    · have h1 : ¬ ((i : ℕ) + 1 < n + 1) := by omega
      simp [hi, h1]
  · funext p
    refine Finset.sum_congr rfl fun X _ => ?_
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
    · congr 1
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · simp only [Fin.cons_succ, Fin.val_succ]
        have e : (⟨(j : ℕ) + 1, by omega⟩ : Fin (n + r + 1 + 1)) = Fin.succ ⟨j, by omega⟩ := by
          ext; simp
        rw [e, Fin.cons_succ]
    · refine Finset.prod_congr rfl fun l _ => ?_
      have e : (⟨n + 1 + l, by omega⟩ : Fin (n + (r + 1) + 1)) = Fin.succ ⟨n + l, by omega⟩ := by
        ext; simp; omega
      rw [e, Fin.cons_succ]
      rfl

end SymPlGH.FiniteType
