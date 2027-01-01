module

public import SymPlGH.Hardness.Ordinary.RecordReduction
public import SymPlGH.Hardness.Ordinary.ResidualLift
public import SymPlGH.Paper.NeutralRecord.RecordAlgebra

@[expose] public section

attribute [local simp] Function.swap

/-!
# Chains and cycles of tagged coupons (Section 38)

On compiler data at neutral terminals (`NeutralCompilerData`, Lemma 38.3).

Lemma 38.3 and Theorem 38.8 (the tag tables). Given a tagged
coupon of compiler data `D` (two terminals and `t₀` outer tags, whose slice
at the outer labels of the tags is the sum of the tag matrices `T_t` with
that encoding), the chain of `k` coupons, each terminal glued to the next,
is an approximable even tensor whose value at the terminals `u, v` and the
tag blocks (the newest block first) is the sum over tag words `t` matching
the blocks of the entry `(T_{t_0} ⋯ T_{t_{k-1}})(u, v)` (`chainValue_mem_neutral`).
-/

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open SymPlGH.Assembly SymPlGH.FiniteType PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open CompilerFactorization
open scoped BigOperators ComplexConjugate Classical

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}
  {C : SeparatedChart P L X} {M : Matrix (Fin L.order) (Fin L.order) P.field.K} {r : ℝ}
  (D : NeutralCompilerData C M r)

/-- The tag matrix `E_{out} (R_t ⊗ G_t) E_{in}ᵀ` of a tag. -/
def couponTagMatrix_neutral (t : D.F.Tag) : Matrix (Fin L.order) (Fin L.order) D.F.K' :=
  fibreInclusion (K := D.F.K') C.label (D.F.outLabel t) *
    Matrix.kroneckerMap (· * ·) (D.F.R t) (D.F.G t) *
    (fibreInclusion (K := D.F.K') C.label (D.F.inLabel t)).transpose

variable {t₀ : ℕ} (enc : D.F.Tag → Fin t₀ → Fin C.h)

/-- The outer label of a class. -/
def outerOf_neutral (c : Fin L.order) : Fin C.h := (C.label c).1

/-- The tag words matching a list of tag blocks, the newest block first. -/
def MatchBlocks_neutral : (k : ℕ) → (Fin k → D.F.Tag) → List (Fin L.order) → Prop
  | 0, _, Z => Z = []
  | k + 1, t, Z => List.ofFn (enc (t (Fin.last k))) = (Z.take t₀).map (outerOf_neutral (C := C)) ∧
      MatchBlocks_neutral k (fun i => t (Fin.castSucc i)) (Z.drop t₀)

/-- The value of the chain of `k` coupons. -/
def chainValue_neutral (k : ℕ) : List (Fin L.order) → ℂ
  | u :: v :: Z => ∑ t : Fin k → D.F.Tag, (if MatchBlocks_neutral D enc k t Z then (1 : ℂ) else 0) *
      D.F.φ (wordProd (couponTagMatrix_neutral D) k t u v)
  | _ => 0

/-- The coupon read on lists. -/
def couponList_neutral (coupon : (Fin (2 + t₀) → Fin L.order) → ℂ) (l : List (Fin L.order)) : ℂ :=
  if h : l.length = 2 + t₀ then coupon (fun i => l.get (Fin.cast h.symm i)) else 0

variable {coupon : (Fin (2 + t₀) → Fin L.order) → ℂ}

/-- The list form of an even approximable coupon lies in the lift set. -/
theorem couponList_mem_neutral (approx : coupon ∈ ApproxEven P L (2 + t₀)) :
    couponList_neutral coupon ∈ LiftSet P L (2 + t₀) :=
  ApproxEven.congr approx fun x => by
    simp only [couponList_neutral, List.length_ofFn, dite_true, List.get_eq_getElem, List.getElem_ofFn]
    rfl

/-- The list form of a sliced coupon at `u :: v :: z` is the sum, over the tags read from `z`, of
    the tag matrices at `u, v`. -/
theorem couponList_cons_neutral
    (slice : ∀ u v (z : Fin t₀ → Fin L.order), coupon (Fin.append ![u, v] z) =
      ∑ t ∈ Finset.univ.filter (fun t => enc t = fun j => (C.label (z j)).1),
        D.F.φ (couponTagMatrix_neutral D t u v))
    (u v : Fin L.order) (z : List (Fin L.order)) (hz : z.length = t₀) :
    couponList_neutral coupon (u :: v :: z) = ∑ t : D.F.Tag,
      (if List.ofFn (enc t) = z.map (outerOf_neutral (C := C)) then (1 : ℂ) else 0) *
        D.F.φ (couponTagMatrix_neutral D t u v) := by
  subst hz
  have hl : (u :: v :: z).length = 2 + z.length := by simp; omega
  rw [couponList_neutral, dite_eq_left hl]
  have e : (fun i : Fin (2 + z.length) => (u :: v :: z).get (Fin.cast hl.symm i)) =
      Fin.append ![u, v] (fun j : Fin z.length => z.get j) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · fin_cases j <;> simp
    · simp [Fin.append_right]
  first | rw [e, slice, Finset.sum_filter] | (rw [e, slice]; dsimp only; rw [Finset.sum_filter])
  refine Finset.sum_congr rfl fun t _ => ?_
  have hzl : z.map (outerOf_neutral (C := C)) = List.ofFn (fun j : Fin z.length => (C.label (z.get j)).1) := by
    apply List.ext_get (by simp)
    intro n h1 h2
    simp [outerOf_neutral]
  have iff : (enc t = fun j => (C.label (z.get j)).1) ↔ List.ofFn (enc t) = z.map (outerOf_neutral (C := C)) := by
    rw [hzl]
    exact ⟨fun h => by rw [h], fun h => List.ofFn_injective h⟩
  by_cases h : enc t = fun j => (C.label (z.get j)).1
  · have h2 := iff.mp h
    simp only [h2, ↓reduceIte, one_mul]
    simp only [h, ↓reduceIte]
  · have h' : ¬ List.ofFn (enc t) = z.map (outerOf_neutral (C := C)) := fun h' => h (iff.mpr h')
    simp only [h, h', ↓reduceIte, zero_mul]

/-- Sums over tag words of length `k + 1` split off the last tag. -/
theorem sum_snoc_tags_neutral {k : ℕ} (g : (Fin (k + 1) → D.F.Tag) → ℂ) :
    ∑ t, g t = ∑ s : Fin k → D.F.Tag, ∑ a : D.F.Tag, g (Fin.snoc s a) := by
  rw [← (Fin.snocEquiv fun _ => D.F.Tag).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

/-- A list of length `n + 2` is `u :: v :: Z` with `Z` of length `n`. -/
theorem exists_cons_cons_neutral {α : Type} {n : ℕ} {l : List α} (hl : l.length = n + 2) :
    ∃ u v Z, l = u :: v :: Z ∧ Z.length = n := by
  match l, hl with
  | u :: v :: Z, h => exact ⟨u, v, Z, rfl, by simpa using h⟩

/-- **The chain of coupons is approximable.** -/
theorem chainValue_mem_neutral (approx : coupon ∈ ApproxEven P L (2 + t₀))
    (slice : ∀ u v (z : Fin t₀ → Fin L.order), coupon (Fin.append ![u, v] z) =
      ∑ t ∈ Finset.univ.filter (fun t => enc t = fun j => (C.label (z j)).1),
        D.F.φ (couponTagMatrix_neutral D t u v)) :
    ∀ k : ℕ, chainValue_neutral D enc (k + 1) ∈ LiftSet P L (2 + (k + 1) * t₀)
  | 0 => by
    refine LiftSet.congr (LiftSet.cast (couponList_mem_neutral approx) (by ring)) fun l hl => ?_
    obtain ⟨u, v, Z, rfl, hZ⟩ := exists_cons_cons_neutral (n := t₀) (by rw [hl]; ring)
    rw [couponList_cons_neutral D enc slice u v Z hZ, chainValue_neutral]
    rw [← (Equiv.funUnique (Fin 1) D.F.Tag).symm.sum_comp]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [MatchBlocks_neutral, Equiv.funUnique_symm_apply, wordProd, one_mul]
    have h1 : Z.take t₀ = Z := List.take_of_length_le (by omega)
    have h2 : Z.drop t₀ = [] := List.drop_eq_nil_of_le (by omega)
    simp [h1, h2]
  | k + 1 => by
    have hch := chainValue_mem_neutral approx slice k
    set n := (k + 1) * t₀ with hn
    have R1 := LiftSet.cast (LiftSet.rotateN hch n) (show 2 + n = 2 + n from rfl)
    have J := LiftSet.juxt R1 (couponList_mem_neutral approx)
    have R2 := LiftSet.rotateN J (3 + t₀)
    have CAP := LiftSet.cap (LiftSet.cast R2 (show 2 + n + (2 + t₀) = 2 + (n + 2 + t₀) by omega))
    have R3 := LiftSet.rotateN CAP 1
    refine LiftSet.congr (LiftSet.cast R3 (by rw [hn]; ring)) fun f hf => ?_
    obtain ⟨u, v', rest, rfl, hrest⟩ := exists_cons_cons_neutral (n := n + t₀) (by rw [hf, hn]; ring)
    set z' := rest.take t₀ with hz'
    set Z := rest.drop t₀ with hZ
    have hz'len : z'.length = t₀ := by simp [hz']; omega
    have hZlen : Z.length = n := by simp [hZ]; omega
    have hrest' : rest = z' ++ Z := (List.take_append_drop t₀ rest).symm
    have hrot1 : (u :: v' :: rest).rotate 1 = v' :: rest ++ [u] := by simp [List.rotate_cons_succ]
    have hrot2 : ∀ w, (w :: w :: (v' :: rest ++ [u])).rotate (3 + t₀) = (Z ++ [u]) ++ ([w, w, v'] ++ z') := by
      intro w
      have e : w :: w :: (v' :: rest ++ [u]) = ([w, w, v'] ++ z') ++ (Z ++ [u]) := by
        rw [hrest']; simp
      have hl : ([w, w, v'] ++ z').length = 3 + t₀ := by simp [hz'len]; omega
      rw [e, ← hl, List.rotate_append_length_eq]
    have htake : ∀ w, ((Z ++ [u]) ++ ([w, w, v'] ++ z')).take (2 + n) = Z ++ [u, w] := by
      intro w
      have e : (Z ++ [u]) ++ ([w, w, v'] ++ z') = (Z ++ [u, w]) ++ (w :: v' :: z') := by simp
      rw [e, List.take_left' (by simp [hZlen]; omega)]
    have hdrop : ∀ w, ((Z ++ [u]) ++ ([w, w, v'] ++ z')).drop (2 + n) = w :: v' :: z' := by
      intro w
      have e : (Z ++ [u]) ++ ([w, w, v'] ++ z') = (Z ++ [u, w]) ++ (w :: v' :: z') := by simp
      rw [e, List.drop_left' (by simp [hZlen]; omega)]
    have hrot3 : ∀ w, (Z ++ [u, w]).rotate n = u :: w :: Z := by
      intro w
      rw [← hZlen, List.rotate_append_length_eq]
      rfl
    simp only [hrot1, hrot2, htake, hdrop, hrot3]
    simp only [couponList_cons_neutral D enc slice _ _ z' hz'len, chainValue_neutral]
    rw [sum_snoc_tags_neutral D]
    have hmb : ∀ s a, MatchBlocks_neutral D enc (k + 1 + 1) (Fin.snoc s a) rest ↔
        (List.ofFn (enc a) = z'.map (outerOf_neutral (C := C)) ∧ MatchBlocks_neutral D enc (k + 1) s Z) := by
      intro s a
      simp only [MatchBlocks_neutral, Fin.snoc_last, Fin.snoc_castSucc]
      exact Iff.rfl
    have hW : ∀ s a, wordProd (couponTagMatrix_neutral D) (k + 1 + 1) (Fin.snoc s a) =
        wordProd (couponTagMatrix_neutral D) (k + 1) s * couponTagMatrix_neutral D a := by
      intro s a
      simp only [wordProd, Fin.snoc_last, Fin.snoc_castSucc]
    simp only [hmb, hW, Matrix.mul_apply, map_sum, map_mul]
    simp only [Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s' _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h1 : List.ofFn (enc a) = z'.map (outerOf_neutral (C := C)) <;>
      by_cases h2 : MatchBlocks_neutral D enc (k + 1) s' Z <;> simp [h1, h2]

end SymPlGH.Hardness.Ordinary
