module

public import SymPlGH.FiniteType.SortedDegree
public import SymPlGH.FiniteType.Fans

/-!
# Fans at a mark, sorted mode

See Lemma 7.6: at an old terminal of
degree `k` on `L` choose `1 ≤ r ≤ h` with `r ≡ k mod h`, put `r` paths to distinct new terminals in its
exterior sector, with `h-1` edges at the old end and one at the new end of each path, and close the old
vertex and the middle vertices. At an old terminal `y` on the other shore take
`r ≡ -k mod h` in the same range, attach `r` single edges directly to
distinct new `L` terminals, and sum `y` with the empty placement.

Here the first mark is the old terminal; the new terminals are appended
at the end of the ordered boundary, all on the row shore `L`; the
middle vertices of the paths are on the column shore.

* `sDeg_pendant`: one path (one edge at the new mark, `h-1` at the old);
* `sDeg_spoke`: one single edge;
* `sDeg_iter`, `sDeg_iterFan`: `r` of either kind, then the old mark is
  closed (`sDeg_rowFan`, `sDeg_colFan`).
-/

@[expose] public section

set_option linter.unusedSimpArgs false

noncomputable section

namespace SymPlGH.FiniteType

open PlanarHom SymPlGH
open scoped BigOperators Classical

variable {L R K : Type} [Fintype L] [Fintype R] [Field K] {B : Matrix L R K}

variable (B) in
/-- The path through a column vertex with one edge at `y` and `h-1`
parallel edges at `X`. -/
def pathS (h : ℕ) (y X : L ⊕ R) : K :=
  ∑ z, if shoreOf z = 1 then doubleTable B y z * doubleTable B z X ^ (h - 1) else 0

/-- Shores after appended row marks. -/
def pendsWord (n r : ℕ) (w : Fin (n + 1) → Fin 2) : Fin (n + r + 1) → Fin 2 := fun i =>
  if hi : (i : ℕ) < n + 1 then w ⟨i, hi⟩ else 0

/-- Shores after a fan at the first mark. -/
def fanWord (n r : ℕ) (w : Fin (n + 1) → Fin 2) : Fin (n + r + 1) → Fin 2 := fun i =>
  if hi : (i : ℕ) < n then w ⟨i + 1, by omega⟩ else 0

/-- **One pendant path** at the first mark, appended as a new last mark of
the row shore; the middle vertex is on the column shore. -/
theorem sDeg_pendant (h : ℕ) {n : ℕ} {w : Fin (n + 1) → Fin 2} {d : Fin (n + 1) → ℕ}
    {f : (Fin (n + 1) → L ⊕ R) → K} (hf : f ∈ sDeg B (n + 1) w d) :
    (fun p : Fin (n + 2) → L ⊕ R => f (fun i => p (Fin.castSucc i)) *
      pathS B h (p (Fin.last _)) (p 0)) ∈
        sDeg B (n + 2) (Fin.snoc (α := fun _ => Fin 2) w 0) (pendDeg h n d) := by
  have h1 := sDeg_prepend 1 hf
  have h2 := sDeg_edge01_pow h1 (h - 1)
  have h3 := sDeg_prepend 0 h2
  have h4 := sDeg_edge01 h3
  have h5 := sDeg_cast h4 (by omega : n + 1 + 2 = 1 + (n + 2))
  have h6 := sDeg_rotateBlocks h5
  have h7 := sDeg_hide (n := n + 1) h6
  have e1 : (finAddFlip.symm (Fin.last (n + 1)).succ : Fin (1 + (n + 2))) =
      Fin.castAdd (n + 2) (0 : Fin 1) := by
    rw [Equiv.symm_apply_eq, finAddFlip_apply_castAdd]; ext; simp
  have e2 : (Fin.cast (by omega : 1 + (n + 2) = n + 1 + 2) (Fin.castAdd (n + 2) (0 : Fin 1)) :
      Fin (n + 1 + 2)) = 0 := by ext; simp
  have e1' : ∀ k : Fin (n + 1),
      (finAddFlip.symm (k.castSucc).succ : Fin (1 + (n + 2))) = Fin.natAdd 1 k.succ := by
    intro k; rw [Equiv.symm_apply_eq, finAddFlip_apply_natAdd]; ext; simp
  have e2' : ∀ k : Fin (n + 1), (Fin.cast (by omega : 1 + (n + 2) = n + 1 + 2)
      (Fin.natAdd 1 k.succ) : Fin (n + 1 + 2)) = k.succ.succ := by intro k; ext; simp
  have e0 : (finAddFlip.symm (0 : Fin (n + 2 + 1)) : Fin (1 + (n + 2))) =
      Fin.natAdd 1 (0 : Fin (n + 2)) := by
    rw [Equiv.symm_apply_eq, finAddFlip_apply_natAdd]; ext; simp
  have e0' : (Fin.cast (by omega : 1 + (n + 2) = n + 1 + 2) (Fin.natAdd 1 (0 : Fin (n + 2))) :
      Fin (n + 1 + 2)) = (0 : Fin (n + 2)).succ := by ext; simp
  refine sDeg_congr h7 ?_ ?_ ?_
  · funext i
    simp only [Function.comp_apply]
    refine Fin.lastCases ?_ (fun k => ?_) i
    · rw [e1, e2, Fin.snoc_last]
      rfl
    · rw [e1' k, e2' k, Fin.snoc_castSucc, Fin.cons_succ, Fin.cons_succ]
  · funext i
    simp only [Function.comp_apply]
    refine Fin.lastCases ?_ (fun k => ?_) i
    · rw [e1, e2, pendDeg, Fin.snoc_last]
      simp
    · rw [e1' k, e2' k, pendDeg, Fin.snoc_castSucc]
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
  · intro p _
    have hw0 : (((Fin.cons (0 : Fin 2) (Fin.cons (1 : Fin 2) w) : Fin (n + 1 + 2) → Fin 2) ∘
        Fin.cast (by omega : 1 + (n + 2) = n + 1 + 2)) ∘ finAddFlip.symm) 0 = 1 := by
      simp only [Function.comp_apply]
      rw [e0, e0', Fin.cons_succ, Fin.cons_zero]
    rw [hw0]
    unfold pathS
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
    have e3 : (Fin.cons (p (Fin.last (n + 1))) (Fin.cons c fun k => p k.castSucc) ∘ Fin.succ) ∘
        Fin.succ = fun k : Fin (n + 1) => p k.castSucc := by
      funext k; simp
    by_cases hc : shoreOf c = 1
    · rw [ite_eq_left hc, ite_eq_left hc]
      rw [hq, e3]
      simp only [Function.comp_apply, Fin.cons_succ, Fin.cons_zero, Fin.cons_one,
        Fin.castSucc_zero]
      ring
    · rw [ite_eq_right hc, ite_eq_right hc, mul_zero]

/-- **One single edge** from the first mark to a new last mark of the row
shore. -/
theorem sDeg_spoke {n : ℕ} {w : Fin (n + 1) → Fin 2} {d : Fin (n + 1) → ℕ}
    {f : (Fin (n + 1) → L ⊕ R) → K} (hf : f ∈ sDeg B (n + 1) w d) :
    (fun p : Fin (n + 2) → L ⊕ R => f (fun i => p (Fin.castSucc i)) *
      doubleTable B (p (Fin.last _)) (p 0)) ∈
        sDeg B (n + 2) (Fin.snoc (α := fun _ => Fin 2) w 0) (pendDeg 2 n d) := by
  have h1 := sDeg_prepend 0 hf
  have h2 := sDeg_edge01 h1
  have h3 := sDeg_cast h2 (by omega : n + 2 = 1 + (n + 1))
  have h4 := sDeg_rotateBlocks h3
  have e1 : (finAddFlip.symm (Fin.last (n + 1)) : Fin (1 + (n + 1))) =
      Fin.castAdd (n + 1) (0 : Fin 1) := by
    rw [Equiv.symm_apply_eq, finAddFlip_apply_castAdd]; ext; simp
  have e2 : (Fin.cast (by omega : 1 + (n + 1) = n + 2) (Fin.castAdd (n + 1) (0 : Fin 1)) :
      Fin (n + 2)) = 0 := by ext; simp
  have e1' : ∀ k : Fin (n + 1),
      (finAddFlip.symm k.castSucc : Fin (1 + (n + 1))) = Fin.natAdd 1 k := by
    intro k; rw [Equiv.symm_apply_eq, finAddFlip_apply_natAdd]; ext; simp
  have e2' : ∀ k : Fin (n + 1), (Fin.cast (by omega : 1 + (n + 1) = n + 2)
      (Fin.natAdd 1 k) : Fin (n + 2)) = k.succ := by
    intro k; ext; simp only [Fin.val_cast, Fin.val_natAdd, Fin.val_succ]; omega
  refine sDeg_congr h4 ?_ ?_ ?_
  · funext i
    simp only [Function.comp_apply]
    refine Fin.lastCases ?_ (fun k => ?_) i
    · rw [e1, e2, Fin.snoc_last]
      rfl
    · rw [e1' k, e2' k, Fin.snoc_castSucc, Fin.cons_succ]
  · funext i
    simp only [Function.comp_apply]
    refine Fin.lastCases ?_ (fun k => ?_) i
    · rw [e1, e2, pendDeg, Fin.snoc_last]
      simp
    · rw [e1' k, e2' k, pendDeg, Fin.snoc_castSucc, Fin.cons_succ]
      have z1 : (k.succ : Fin (n + 2)) ≠ 0 := Fin.succ_ne_zero _
      simp only [z1, ite_false, add_zero]
      by_cases hk : k = 0
      · subst hk; simp
      · have : (k.succ : Fin (n + 2)) ≠ 1 := by
          intro h; apply hk; ext; have := congrArg Fin.val h; simp at this; omega
        simp [hk, this]
  · intro p _
    have hq : (p ∘ (finAddFlip : Fin (1 + (n + 1)) ≃ Fin (n + 1 + 1))) ∘
        Fin.cast (by omega : n + 2 = 1 + (n + 1)) =
        Fin.cons (p (Fin.last _)) (fun k => p (Fin.castSucc k)) := by
      funext i
      simp only [Function.comp_apply]
      refine Fin.cases ?_ (fun k => ?_) i
      · have : Fin.cast (by omega : n + 2 = 1 + (n + 1)) (0 : Fin (n + 2)) =
            Fin.castAdd (n + 1) (0 : Fin 1) := by ext; simp
        rw [this, finAddFlip_apply_castAdd, Fin.cons_zero]
        congr 1
      · have : Fin.cast (by omega : n + 2 = 1 + (n + 1)) (k.succ : Fin (n + 2)) =
            Fin.natAdd 1 k := by
          ext; simp only [Fin.val_cast, Fin.val_natAdd, Fin.val_succ]; omega
        rw [this, finAddFlip_apply_natAdd, Fin.cons_succ]
        rfl
    rw [hq]
    have e3 : (Fin.cons (p (Fin.last (n + 1))) fun k => p k.castSucc) ∘ Fin.succ =
        fun k : Fin (n + 1) => p k.castSucc := by
      funext k; simp
    simp only [Fin.cons_zero, Fin.cons_one, Function.comp_apply, Fin.cons_succ, e3,
      Fin.castSucc_zero]

/-- `r` steps of a pendant kind at the first mark, appended at the end. -/
theorem sDeg_iter (φ : L ⊕ R → L ⊕ R → K) (k : ℕ)
    (step : ∀ {n : ℕ} {w : Fin (n + 1) → Fin 2} {d : Fin (n + 1) → ℕ}
      {f : (Fin (n + 1) → L ⊕ R) → K}, f ∈ sDeg B (n + 1) w d →
        (fun p : Fin (n + 2) → L ⊕ R => f (fun i => p (Fin.castSucc i)) *
          φ (p (Fin.last _)) (p 0)) ∈
            sDeg B (n + 2) (Fin.snoc (α := fun _ => Fin 2) w 0) (pendDeg k n d))
    {n : ℕ} {w : Fin (n + 1) → Fin 2} {d : Fin (n + 1) → ℕ} {f : (Fin (n + 1) → L ⊕ R) → K}
    (hf : f ∈ sDeg B (n + 1) w d) : ∀ r : ℕ,
    (fun p : Fin (n + r + 1) → L ⊕ R => f (fun i : Fin (n + 1) => p ⟨i, by omega⟩) *
      ∏ l : Fin r, φ (p ⟨n + 1 + l, by omega⟩) (p 0)) ∈
        sDeg B (n + r + 1) (pendsWord n r w) (pendsDeg k n r d)
  | 0 => by
    refine sDeg_congr hf ?_ ?_ ?_
    · funext i
      have : (i : ℕ) < n + 1 := i.isLt
      simp [pendsWord, this]
    · funext i
      have : (i : ℕ) < n + 1 := i.isLt
      simp [pendsDeg, this]
    · intro p _
      simp
  | r + 1 => by
    have := step (sDeg_iter φ k step hf r)
    refine sDeg_congr this ?_ ?_ ?_
    · funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · have : ¬ ((Fin.last (n + r + 1) : Fin (n + (r + 1) + 1)) : ℕ) < n + 1 := by simp
        simp only [Fin.snoc_last, pendsWord, this, dite_false]
      · simp only [Fin.snoc_castSucc, pendsWord, Fin.val_castSucc]
    · funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · have : ¬ ((Fin.last (n + r + 1) : Fin (n + (r + 1) + 1)) : ℕ) < n + 1 := by simp
        simp only [pendDeg, Fin.snoc_last, pendsDeg, this, dite_false]
      · simp only [pendDeg, Fin.snoc_castSucc, pendsDeg, Fin.val_castSucc]
        by_cases hj : (j : ℕ) < n + 1
        · have hj0 : (j = 0) ↔ ((j : ℕ) = 0) := Fin.ext_iff
          simp only [hj, dite_true, hj0]
          split_ifs <;> ring
        · have hj0 : ¬ (j = 0) := by intro h; subst h; simp at hj
          simp [hj, hj0]
    · intro p _
      simp only [Fin.prod_univ_castSucc, Fin.val_castSucc, Fin.val_last]
      have e1 : (p (Fin.last (n + r + 1))) = p ⟨n + 1 + r, by omega⟩ := by
        congr 1; ext; simp; omega
      rw [e1]
      simp only [Fin.castSucc_mk, Fin.castSucc_zero]
      ring

/-- **A fan at the first mark**: `r+1` steps of a pendant kind to new
marks appended at the end, then the old mark is closed. -/
theorem sDeg_iterFan (φ : L ⊕ R → L ⊕ R → K) (k : ℕ)
    (step : ∀ {n : ℕ} {w : Fin (n + 1) → Fin 2} {d : Fin (n + 1) → ℕ}
      {f : (Fin (n + 1) → L ⊕ R) → K}, f ∈ sDeg B (n + 1) w d →
        (fun p : Fin (n + 2) → L ⊕ R => f (fun i => p (Fin.castSucc i)) *
          φ (p (Fin.last _)) (p 0)) ∈
            sDeg B (n + 2) (Fin.snoc (α := fun _ => Fin 2) w 0) (pendDeg k n d))
    {n : ℕ} {w : Fin (n + 1) → Fin 2} {d : Fin (n + 1) → ℕ} {f : (Fin (n + 1) → L ⊕ R) → K}
    (hf : f ∈ sDeg B (n + 1) w d) (r : ℕ) :
    (fun p : Fin (n + r + 1) → L ⊕ R => ∑ X, if shoreOf X = w 0 then
      f (Fin.cons X (fun i : Fin n => p ⟨i, by omega⟩)) *
        ∏ l : Fin (r + 1), φ (p ⟨n + l, by omega⟩) X else 0) ∈
        sDeg B (n + r + 1) (fanWord n r w) (fun i => if hi : (i : ℕ) < n then d ⟨i + 1, by omega⟩ else 1) := by
  have := sDeg_hide (n := n + r) (sDeg_iter φ k step hf (r + 1))
  have hw0 : pendsWord n (r + 1) w 0 = w 0 := by simp [pendsWord]
  refine sDeg_congr this ?_ ?_ ?_
  · funext i
    simp only [pendsWord, fanWord, Fin.val_succ]
    by_cases hi : (i : ℕ) < n
    · have h1 : (i : ℕ) + 1 < n + 1 := by omega
      simp [hi, h1]
    · have h1 : ¬ ((i : ℕ) + 1 < n + 1) := by omega
      simp [hi, h1]
  · funext i
    simp only [pendsDeg, Fin.val_succ]
    by_cases hi : (i : ℕ) < n
    · have h1 : (i : ℕ) + 1 < n + 1 := by omega
      simp [hi, h1]
    · have h1 : ¬ ((i : ℕ) + 1 < n + 1) := by omega
      simp [hi, h1]
  · intro p _
    refine Finset.sum_congr rfl fun X _ => ?_
    rw [hw0]
    by_cases hX : shoreOf X = w 0
    · rw [ite_eq_left hX, ite_eq_left hX]
      congr 1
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
    · rw [ite_eq_right hX, ite_eq_right hX]

/-- **The row fan** (Lemma 7.6): `r+1` paths, then the old mark closed. -/
theorem sDeg_rowFan (h : ℕ) {n : ℕ} {w : Fin (n + 1) → Fin 2} {d : Fin (n + 1) → ℕ}
    {f : (Fin (n + 1) → L ⊕ R) → K} (hf : f ∈ sDeg B (n + 1) w d) (r : ℕ) :
    (fun p : Fin (n + r + 1) → L ⊕ R => ∑ X, if shoreOf X = w 0 then
      f (Fin.cons X (fun i : Fin n => p ⟨i, by omega⟩)) *
        ∏ l : Fin (r + 1), pathS B h (p ⟨n + l, by omega⟩) X else 0) ∈
        sDeg B (n + r + 1) (fanWord n r w) (fun i => if hi : (i : ℕ) < n then d ⟨i + 1, by omega⟩ else 1) :=
  sDeg_iterFan (pathS B h) h (fun hf => sDeg_pendant h hf) hf r

/-- **The column fan** (Lemma 7.6): `r+1` single edges, then the old
mark closed. -/
theorem sDeg_colFan {n : ℕ} {w : Fin (n + 1) → Fin 2} {d : Fin (n + 1) → ℕ}
    {f : (Fin (n + 1) → L ⊕ R) → K} (hf : f ∈ sDeg B (n + 1) w d) (r : ℕ) :
    (fun p : Fin (n + r + 1) → L ⊕ R => ∑ X, if shoreOf X = w 0 then
      f (Fin.cons X (fun i : Fin n => p ⟨i, by omega⟩)) *
        ∏ l : Fin (r + 1), doubleTable B (p ⟨n + l, by omega⟩) X else 0) ∈
        sDeg B (n + r + 1) (fanWord n r w) (fun i => if hi : (i : ℕ) < n then d ⟨i + 1, by omega⟩ else 1) :=
  sDeg_iterFan (doubleTable B) 2 (fun hf => sDeg_spoke hf) hf r

end SymPlGH.FiniteType
