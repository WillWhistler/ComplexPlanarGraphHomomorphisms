module

public import SymPlGH.Hardness.Ordinary.CouponTorsion

@[expose] public section

attribute [local simp] Function.swap

/-!
# The record block of (Lemma 38.5)

Lemma 38.5: the block
`K_{a,a'}(Y) = J_F^* m E_C(T_a m E_C(J_F Y J_F^*) T_{a'}^*) J_F` built from the
tagged coupon, its conjugate reflection and two copies of the band. With the
coupon read through its plane cyclic order (terminals, then tags), the
block uses the transposed tag matrices, which keeps all ports on the
outer boundary: outer band `(x₁, u₁, u₂, x₂)`, coupon from `u₁` to `w₁`, inner
band `(w₁, y₁, y₂, w₂)`, reflected coupon from `w₂` to `u₂`
(`kBlock_mem`, ports `x₂, x₁, tags, y₁, y₂, reversed tags`).
-/

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open SymPlGH.Assembly SymPlGH.FiniteType PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open CompilerFactorization Residual
open scoped BigOperators ComplexConjugate Classical

variable {q : ℕ} {P : Presentation q} {L : OrdLift P}

/-- A four-mark class tensor read on lists. -/
def fourList (B : (Fin 4 → Fin L.order) → ℂ) (l : List (Fin L.order)) : ℂ :=
  if h : l.length = 4 then B (fun i => l.get (Fin.cast h.symm i)) else 0

/-- The list form of an even approximable four-mark tensor lies in the lift set. -/
theorem fourList_mem {B : (Fin 4 → Fin L.order) → ℂ} (hB : B ∈ ApproxEven P L 4) :
    fourList B ∈ LiftSet P L 4 :=
  ApproxEven.congr hB fun x => by
    simp only [fourList, List.length_ofFn, dite_true, List.get_eq_getElem, List.getElem_ofFn]
    rfl

/-- The list form of a four-mark tensor at `[a, b, c, d]` is its value there. -/
theorem fourList_cons (B : (Fin 4 → Fin L.order) → ℂ) (a b c d : Fin L.order) :
    fourList B [a, b, c, d] = B ![a, b, c, d] := by
  simp only [fourList, List.length_cons, List.length_nil, dite_true]
  congr 1
  funext i
  fin_cases i <;> rfl

variable {t₀ : ℕ}

/-- The value of the record block at the ports `x₂, x₁, tags, y₁, y₂, reversed tags`. -/
def kBlockV (B : (Fin 4 → Fin L.order) → ℂ) (cl : List (Fin L.order) → ℂ)
    (x₂ x₁ : Fin L.order) (za : List (Fin L.order)) (y₁ y₂ : Fin L.order) (zr : List (Fin L.order)) : ℂ :=
  ∑ u₂, ∑ w₂, ∑ w₁, ∑ u₁, B ![x₁, u₁, u₂, x₂] * cl (w₁ :: u₁ :: za) * B ![w₁, y₁, y₂, w₂] *
    conj (cl (w₂ :: u₂ :: zr.reverse))

/-- The record block read on lists. -/
def kBlockL (B : (Fin 4 → Fin L.order) → ℂ) (cl : List (Fin L.order) → ℂ) (l : List (Fin L.order)) : ℂ :=
  kBlockV B cl (l.getD 0 (classZero L)) (l.getD 1 (classZero L)) ((l.drop 2).take t₀)
    (l.getD (2 + t₀) (classZero L)) (l.getD (3 + t₀) (classZero L)) ((l.drop (4 + t₀)).take t₀)

/-- Stage one of the record block: outer band and coupon, ports `u₂, x₂, x₁, tags, w₁`. -/
def kStage1 (B : (Fin 4 → Fin L.order) → ℂ) (cl : List (Fin L.order) → ℂ) (l : List (Fin L.order)) : ℂ :=
  ∑ u₁, B ![l.getD 2 (classZero L), u₁, l.getD 0 (classZero L), l.getD 1 (classZero L)] *
    cl (l.getD (3 + t₀) (classZero L) :: u₁ :: (l.drop 3).take t₀)

/-- The first stage of the record block lies in the lift set. -/
theorem kStage1_mem {B : (Fin 4 → Fin L.order) → ℂ} (hB : B ∈ ApproxEven P L 4)
    {cl : List (Fin L.order) → ℂ} (hcl : cl ∈ LiftSet P L (2 + t₀)) :
    kStage1 (t₀ := t₀) B cl ∈ LiftSet P L (t₀ + 4) := by
  have Bl := fourList_mem hB
  have B1 := LiftSet.rotateN Bl 2
  have P1 := LiftSet.rotateN hcl (1 + t₀)
  have J1 := LiftSet.juxt B1 P1
  have C1 := LiftSet.contract (m := 3) (k := t₀ + 1) (LiftSet.cast J1 (by omega : 4 + (2 + t₀) = 3 + 2 + (t₀ + 1)))
  refine LiftSet.congr (LiftSet.cast C1 (by omega)) fun l hl => ?_
  obtain ⟨u₂, x₂, r1, rfl, hr1⟩ := exists_cons_cons (n := t₀ + 2) (by rw [hl])
  obtain ⟨x₁, r2, rfl⟩ : ∃ x₁ r2, r1 = x₁ :: r2 := by
    cases r1 with
    | nil => simp at hr1
    | cons a b => exact ⟨a, b, rfl⟩
  have hr2 : r2.length = t₀ + 1 := by simpa using hr1
  obtain ⟨tags, q, rfl⟩ : ∃ tags q, r2 = tags ++ [q] :=
    ⟨r2.dropLast, r2.getLast (by intro h; rw [h] at hr2; simp at hr2), (List.dropLast_append_getLast _).symm⟩
  have ht : tags.length = t₀ := by simpa using hr2
  unfold kStage1
  refine Finset.sum_congr rfl fun c _ => ?_
  have e1 : (u₂ :: x₂ :: x₁ :: (tags ++ [q])).take 3 = [u₂, x₂, x₁] := rfl
  have e2 : (u₂ :: x₂ :: x₁ :: (tags ++ [q])).drop 3 = tags ++ [q] := rfl
  rw [e1, e2]
  have e3 : ([u₂, x₂, x₁] ++ c :: c :: (tags ++ [q])).take 4 = [u₂, x₂, x₁, c] := rfl
  have e4 : ([u₂, x₂, x₁] ++ c :: c :: (tags ++ [q])).drop 4 = c :: (tags ++ [q]) := rfl
  rw [e3, e4]
  have e5 : [u₂, x₂, x₁, c].rotate 2 = [x₁, c, u₂, x₂] := rfl
  have e6 : (c :: (tags ++ [q])).rotate (1 + t₀) = q :: c :: tags := by
    have e : c :: (tags ++ [q]) = (c :: tags) ++ [q] := rfl
    have hl' : (c :: tags).length = 1 + t₀ := by simp [ht]; omega
    rw [e, ← hl', List.rotate_append_length_eq]
    rfl
  rw [e5, e6, fourList_cons]
  have g0 : (u₂ :: x₂ :: x₁ :: (tags ++ [q])).getD 2 (classZero L) = x₁ := rfl
  have g1 : (u₂ :: x₂ :: x₁ :: (tags ++ [q])).getD 0 (classZero L) = u₂ := rfl
  have g2 : (u₂ :: x₂ :: x₁ :: (tags ++ [q])).getD 1 (classZero L) = x₂ := rfl
  have g3 : (u₂ :: x₂ :: x₁ :: (tags ++ [q])).getD (3 + t₀) (classZero L) = q := by
    rw [show 3 + t₀ = t₀ + 1 + 1 + 1 by omega]
    simp only [List.getD_cons_succ]
    rw [List.getD_append_right _ _ _ _ (by omega), ht, Nat.sub_self]
    rfl
  rw [g0, g1, g2, g3, List.take_left' ht]

/-- Reading past three heads and the tags reads the rest. -/
theorem getD_tail3 {α : Type} (a b c : α) (tags rest : List α) (ht : tags.length = t₀) (i : ℕ) (d : α) :
    (a :: b :: c :: (tags ++ rest)).getD (3 + t₀ + i) d = rest.getD i d := by
  rw [show 3 + t₀ + i = (t₀ + i) + 1 + 1 + 1 by omega]
  simp only [List.getD_cons_succ]
  rw [List.getD_append_right _ _ _ _ (by omega), ht, Nat.add_sub_cancel_left]

/-- Dropping three heads and taking `t₀` entries gives the tags. -/
theorem take_drop3 {α : Type} (a b c : α) (tags rest : List α) (ht : tags.length = t₀) :
    ((a :: b :: c :: (tags ++ rest)).drop 3).take t₀ = tags := by
  show (tags ++ rest).take t₀ = tags
  rw [List.take_left' ht]

/-- Stage two: with the inner band, ports `u₂, x₂, x₁, tags, y₁, y₂, w₂`. -/
def kStage2 (B : (Fin 4 → Fin L.order) → ℂ) (cl : List (Fin L.order) → ℂ) (l : List (Fin L.order)) : ℂ :=
  ∑ w₁, ∑ u₁, B ![l.getD 2 (classZero L), u₁, l.getD 0 (classZero L), l.getD 1 (classZero L)] *
    cl (w₁ :: u₁ :: (l.drop 3).take t₀) *
    B ![w₁, l.getD (3 + t₀) (classZero L), l.getD (3 + t₀ + 1) (classZero L),
      l.getD (3 + t₀ + 2) (classZero L)]

/-- The second stage of the record block lies in the lift set. -/
theorem kStage2_mem {B : (Fin 4 → Fin L.order) → ℂ} (hB : B ∈ ApproxEven P L 4)
    {cl : List (Fin L.order) → ℂ} (hcl : cl ∈ LiftSet P L (2 + t₀)) :
    kStage2 (t₀ := t₀) B cl ∈ LiftSet P L (t₀ + 6) := by
  have J2 := LiftSet.juxt (kStage1_mem (t₀ := t₀) hB hcl) (fourList_mem hB)
  have C2 := LiftSet.contract (m := t₀ + 3) (k := 3) (LiftSet.cast J2 (by omega : t₀ + 4 + 4 = t₀ + 3 + 2 + 3))
  refine LiftSet.congr (LiftSet.cast C2 (by omega)) fun l hl => ?_
  obtain ⟨u₂, x₂, r1, rfl, hr1⟩ := exists_cons_cons (n := t₀ + 4) (by rw [hl])
  obtain ⟨x₁, r2, rfl⟩ : ∃ x₁ r2, r1 = x₁ :: r2 := by
    cases r1 with
    | nil => simp at hr1
    | cons a b => exact ⟨a, b, rfl⟩
  have hr2 : r2.length = t₀ + 3 := by simpa using hr1
  set tags := r2.take t₀ with htags
  have ht : tags.length = t₀ := by simp [htags]; omega
  obtain ⟨y₁, y₂, r3, hy, hr3⟩ := exists_cons_cons (n := 1) (l := r2.drop t₀) (by simp; omega)
  obtain ⟨w₂, rfl⟩ : ∃ w₂, r3 = [w₂] := List.length_eq_one_iff.mp hr3
  have hr2' : r2 = tags ++ [y₁, y₂, w₂] := by rw [← hy, htags, List.take_append_drop]
  rw [hr2']
  unfold kStage2
  refine Finset.sum_congr rfl fun z _ => ?_
  have e1 : (u₂ :: x₂ :: x₁ :: (tags ++ [y₁, y₂, w₂])).take (t₀ + 3) = u₂ :: x₂ :: x₁ :: tags := by
    rw [show u₂ :: x₂ :: x₁ :: (tags ++ [y₁, y₂, w₂]) = (u₂ :: x₂ :: x₁ :: tags) ++ [y₁, y₂, w₂] by simp,
      List.take_left' (by simp [ht])]
  have e2 : (u₂ :: x₂ :: x₁ :: (tags ++ [y₁, y₂, w₂])).drop (t₀ + 3) = [y₁, y₂, w₂] := by
    rw [show u₂ :: x₂ :: x₁ :: (tags ++ [y₁, y₂, w₂]) = (u₂ :: x₂ :: x₁ :: tags) ++ [y₁, y₂, w₂] by simp,
      List.drop_left' (by simp [ht])]
  have e3 : ((u₂ :: x₂ :: x₁ :: tags) ++ z :: z :: [y₁, y₂, w₂]).take (t₀ + 4) =
      u₂ :: x₂ :: x₁ :: (tags ++ [z]) := by
    rw [show (u₂ :: x₂ :: x₁ :: tags) ++ z :: z :: [y₁, y₂, w₂] =
      (u₂ :: x₂ :: x₁ :: (tags ++ [z])) ++ [z, y₁, y₂, w₂] by simp,
      List.take_left' (by simp [ht])]
  have e4 : ((u₂ :: x₂ :: x₁ :: tags) ++ z :: z :: [y₁, y₂, w₂]).drop (t₀ + 4) = [z, y₁, y₂, w₂] := by
    rw [show (u₂ :: x₂ :: x₁ :: tags) ++ z :: z :: [y₁, y₂, w₂] =
      (u₂ :: x₂ :: x₁ :: (tags ++ [z])) ++ [z, y₁, y₂, w₂] by simp,
      List.drop_left' (by simp [ht])]
  simp only [e1, e2, e3, e4, fourList_cons]
  unfold kStage1
  rw [Finset.sum_mul]
  have g3 := getD_tail3 u₂ x₂ x₁ tags [z] ht 0 (classZero L)
  have g3' := getD_tail3 u₂ x₂ x₁ tags [y₁, y₂, w₂] ht 0 (classZero L)
  have g4 := getD_tail3 u₂ x₂ x₁ tags [y₁, y₂, w₂] ht 1 (classZero L)
  have g5 := getD_tail3 u₂ x₂ x₁ tags [y₁, y₂, w₂] ht 2 (classZero L)
  simp only [Nat.add_zero] at g3 g3'
  rw [g3, g3', g4, g5, take_drop3 u₂ x₂ x₁ tags [z] ht, take_drop3 u₂ x₂ x₁ tags [y₁, y₂, w₂] ht]
  rfl

/-- Stage three: with the reflected coupon, ports `u₂, x₂, x₁, tags, y₁, y₂, reversed tags, v`. -/
def kStage3 (B : (Fin 4 → Fin L.order) → ℂ) (cl : List (Fin L.order) → ℂ) (l : List (Fin L.order)) : ℂ :=
  ∑ w₂, ∑ w₁, ∑ u₁, B ![l.getD 2 (classZero L), u₁, l.getD 0 (classZero L), l.getD 1 (classZero L)] *
    cl (w₁ :: u₁ :: (l.drop 3).take t₀) *
    B ![w₁, l.getD (3 + t₀) (classZero L), l.getD (3 + t₀ + 1) (classZero L), w₂] *
    conj (cl (w₂ :: l.getD (3 + t₀ + 2 + t₀) (classZero L) :: ((l.drop (5 + t₀)).take t₀).reverse))

/-- The third stage of the record block lies in the lift set. -/
theorem kStage3_mem {B : (Fin 4 → Fin L.order) → ℂ} (hB : B ∈ ApproxEven P L 4)
    {cl : List (Fin L.order) → ℂ} (hcl : cl ∈ LiftSet P L (2 + t₀)) :
    kStage3 (t₀ := t₀) B cl ∈ LiftSet P L (2 * t₀ + 6) := by
  have P2 := LiftSet.rotate (LiftSet.mirror hcl)
  have J3 := LiftSet.juxt (kStage2_mem (t₀ := t₀) hB hcl) P2
  have C3 := LiftSet.contract (m := t₀ + 5) (k := t₀ + 1)
    (LiftSet.cast J3 (by omega : t₀ + 6 + (2 + t₀) = t₀ + 5 + 2 + (t₀ + 1)))
  refine LiftSet.congr (LiftSet.cast C3 (by omega)) fun l hl => ?_
  obtain ⟨u₂, x₂, r1, rfl, hr1⟩ := exists_cons_cons (n := 2 * t₀ + 4) (by rw [hl])
  obtain ⟨x₁, r2, rfl⟩ : ∃ x₁ r2, r1 = x₁ :: r2 := by
    cases r1 with
    | nil => simp at hr1
    | cons a b => exact ⟨a, b, rfl⟩
  have hr2 : r2.length = 2 * t₀ + 3 := by simpa using hr1
  set tags := r2.take t₀ with htags
  have ht : tags.length = t₀ := by simp [htags]; omega
  obtain ⟨y₁, y₂, r3, hy, hr3⟩ := exists_cons_cons (n := t₀ + 1) (l := r2.drop t₀) (by simp; omega)
  obtain ⟨zr, v, rfl⟩ : ∃ zr v, r3 = zr ++ [v] :=
    ⟨r3.dropLast, r3.getLast (by intro h; rw [h] at hr3; simp at hr3), (List.dropLast_append_getLast _).symm⟩
  have hzr : zr.length = t₀ := by simpa using hr3
  have hr2' : r2 = tags ++ y₁ :: y₂ :: (zr ++ [v]) := by rw [← hy, htags, List.take_append_drop]
  rw [hr2']
  unfold kStage3
  refine Finset.sum_congr rfl fun z _ => ?_
  have hsplit : u₂ :: x₂ :: x₁ :: (tags ++ y₁ :: y₂ :: (zr ++ [v])) =
      (u₂ :: x₂ :: x₁ :: (tags ++ [y₁, y₂])) ++ (zr ++ [v]) := by simp
  have e1 : (u₂ :: x₂ :: x₁ :: (tags ++ y₁ :: y₂ :: (zr ++ [v]))).take (t₀ + 5) =
      u₂ :: x₂ :: x₁ :: (tags ++ [y₁, y₂]) := by
    rw [hsplit, List.take_left' (by simp [ht])]
  have e2 : (u₂ :: x₂ :: x₁ :: (tags ++ y₁ :: y₂ :: (zr ++ [v]))).drop (t₀ + 5) = zr ++ [v] := by
    rw [hsplit, List.drop_left' (by simp [ht])]
  have hsplit2 : (u₂ :: x₂ :: x₁ :: (tags ++ [y₁, y₂])) ++ z :: z :: (zr ++ [v]) =
      (u₂ :: x₂ :: x₁ :: (tags ++ [y₁, y₂, z])) ++ (z :: (zr ++ [v])) := by simp
  have e3 : ((u₂ :: x₂ :: x₁ :: (tags ++ [y₁, y₂])) ++ z :: z :: (zr ++ [v])).take (t₀ + 6) =
      u₂ :: x₂ :: x₁ :: (tags ++ [y₁, y₂, z]) := by
    rw [hsplit2, List.take_left' (by simp [ht])]
  have e4 : ((u₂ :: x₂ :: x₁ :: (tags ++ [y₁, y₂])) ++ z :: z :: (zr ++ [v])).drop (t₀ + 6) =
      z :: (zr ++ [v]) := by
    rw [hsplit2, List.drop_left' (by simp [ht])]
  have e5 : ((z :: (zr ++ [v])).rotate 1).reverse = z :: v :: zr.reverse := by
    simp [List.rotate_cons_succ]
  simp only [e1, e2, e3, e4, e5]
  unfold kStage2
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun w₁ _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun u₁ _ => ?_
  have g0 := getD_tail3 u₂ x₂ x₁ tags [y₁, y₂, z] ht 0 (classZero L)
  have g1 := getD_tail3 u₂ x₂ x₁ tags [y₁, y₂, z] ht 1 (classZero L)
  have g2 := getD_tail3 u₂ x₂ x₁ tags [y₁, y₂, z] ht 2 (classZero L)
  have h0 := getD_tail3 u₂ x₂ x₁ tags (y₁ :: y₂ :: (zr ++ [v])) ht 0 (classZero L)
  have h1 := getD_tail3 u₂ x₂ x₁ tags (y₁ :: y₂ :: (zr ++ [v])) ht 1 (classZero L)
  have h2 := getD_tail3 u₂ x₂ x₁ tags (y₁ :: y₂ :: (zr ++ [v])) ht (2 + t₀) (classZero L)
  simp only [Nat.add_zero] at g0 h0
  rw [show 3 + t₀ + 2 + t₀ = 3 + t₀ + (2 + t₀) by omega, h2, g0, g1, g2, h0, h1,
    take_drop3 u₂ x₂ x₁ tags [y₁, y₂, z] ht, take_drop3 u₂ x₂ x₁ tags (y₁ :: y₂ :: (zr ++ [v])) ht]
  have hv : (y₁ :: y₂ :: (zr ++ [v])).getD (2 + t₀) (classZero L) = v := by
    rw [show 2 + t₀ = t₀ + 1 + 1 by omega]
    simp only [List.getD_cons_succ]
    rw [List.getD_append_right _ _ _ _ (by omega), hzr, Nat.sub_self]
    rfl
  have hz : ((u₂ :: x₂ :: x₁ :: (tags ++ y₁ :: y₂ :: (zr ++ [v]))).drop (5 + t₀)).take t₀ = zr := by
    rw [show 5 + t₀ = (t₀ + 2) + 3 by omega]
    show ((tags ++ y₁ :: y₂ :: (zr ++ [v])).drop (t₀ + 2)).take t₀ = zr
    rw [show tags ++ y₁ :: y₂ :: (zr ++ [v]) = (tags ++ [y₁, y₂]) ++ (zr ++ [v]) by simp,
      List.drop_left' (by simp [ht]), List.take_left' hzr]
  rw [hv, hz]
  rfl

/-- The record block is a class tensor on its `2 t₀ + 4` ports. -/
theorem kBlock_mem {B : (Fin 4 → Fin L.order) → ℂ} (hB : B ∈ ApproxEven P L 4)
    {cl : List (Fin L.order) → ℂ} (hcl : cl ∈ LiftSet P L (2 + t₀)) :
    kBlockL (t₀ := t₀) B cl ∈ LiftSet P L (2 * t₀ + 4) := by
  have R := LiftSet.cast (LiftSet.rotateN (kStage3_mem (t₀ := t₀) hB hcl) (2 * t₀ + 5))
    (show 2 * t₀ + 6 = (2 * t₀ + 4) + 2 + 0 by omega)
  have C := LiftSet.cast (LiftSet.contract R) (show 2 * t₀ + 4 + 0 = 2 * t₀ + 4 by omega)
  refine LiftSet.congr C fun l hl => ?_
  obtain ⟨x₂, x₁, r1, rfl, hr1⟩ := exists_cons_cons (n := 2 * t₀ + 2) (by rw [hl])
  set tags := r1.take t₀ with htags
  have ht : tags.length = t₀ := by simp [htags]; omega
  obtain ⟨y₁, y₂, zr, hy, hzr⟩ := exists_cons_cons (n := t₀) (l := r1.drop t₀) (by simp; omega)
  have hr1' : r1 = tags ++ y₁ :: y₂ :: zr := by rw [← hy, htags, List.take_append_drop]
  rw [hr1']
  unfold kBlockL kBlockV
  refine Finset.sum_congr rfl fun c _ => ?_
  have hlen : (x₂ :: x₁ :: (tags ++ y₁ :: y₂ :: zr)).length = 2 * t₀ + 4 := by
    simp [ht, hzr]; omega
  have e1 : (x₂ :: x₁ :: (tags ++ y₁ :: y₂ :: zr)).take (2 * t₀ + 4) ++ c :: c ::
      (x₂ :: x₁ :: (tags ++ y₁ :: y₂ :: zr)).drop (2 * t₀ + 4) =
      (x₂ :: x₁ :: (tags ++ y₁ :: y₂ :: zr) ++ [c]) ++ [c] := by
    rw [← hlen, List.take_length, List.drop_length]; simp
  have e2 : ((x₂ :: x₁ :: (tags ++ y₁ :: y₂ :: zr) ++ [c]) ++ [c]).rotate (2 * t₀ + 5) =
      c :: x₂ :: x₁ :: (tags ++ y₁ :: y₂ :: (zr ++ [c])) := by
    have hl5 : (x₂ :: x₁ :: (tags ++ y₁ :: y₂ :: zr) ++ [c]).length = 2 * t₀ + 5 := by
      simp [ht, hzr]; omega
    rw [← hl5, List.rotate_append_length_eq]
    simp
  simp only [e1, e2]
  unfold kStage3
  have g0 : (x₂ :: x₁ :: (tags ++ y₁ :: y₂ :: zr)).getD 0 (classZero L) = x₂ := rfl
  have g1 : (x₂ :: x₁ :: (tags ++ y₁ :: y₂ :: zr)).getD 1 (classZero L) = x₁ := rfl
  have g2 : ((x₂ :: x₁ :: (tags ++ y₁ :: y₂ :: zr)).drop 2).take t₀ = tags := by
    show (tags ++ y₁ :: y₂ :: zr).take t₀ = tags
    rw [List.take_left' ht]
  have g3 : (x₂ :: x₁ :: (tags ++ y₁ :: y₂ :: zr)).getD (2 + t₀) (classZero L) = y₁ := by
    rw [show 2 + t₀ = t₀ + 1 + 1 by omega]
    simp only [List.getD_cons_succ]
    rw [List.getD_append_right _ _ _ _ (by omega), ht, Nat.sub_self]
    rfl
  have g4 : (x₂ :: x₁ :: (tags ++ y₁ :: y₂ :: zr)).getD (3 + t₀) (classZero L) = y₂ := by
    rw [show 3 + t₀ = (t₀ + 1) + 1 + 1 by omega]
    simp only [List.getD_cons_succ]
    rw [List.getD_append_right _ _ _ _ (by omega), ht, show t₀ + 1 - t₀ = 1 by omega]
    rfl
  have g5 : ((x₂ :: x₁ :: (tags ++ y₁ :: y₂ :: zr)).drop (4 + t₀)).take t₀ = zr := by
    rw [show 4 + t₀ = (t₀ + 2) + 2 by omega]
    show ((tags ++ y₁ :: y₂ :: zr).drop (t₀ + 2)).take t₀ = zr
    rw [show tags ++ y₁ :: y₂ :: zr = (tags ++ [y₁, y₂]) ++ zr by simp,
      List.drop_left' (by simp [ht]), ← hzr, List.take_length]
  have h0 := getD_tail3 c x₂ x₁ tags (y₁ :: y₂ :: (zr ++ [c])) ht 0 (classZero L)
  have h1 := getD_tail3 c x₂ x₁ tags (y₁ :: y₂ :: (zr ++ [c])) ht 1 (classZero L)
  have h2 := getD_tail3 c x₂ x₁ tags (y₁ :: y₂ :: (zr ++ [c])) ht (2 + t₀) (classZero L)
  simp only [Nat.add_zero] at h0
  have hv : (y₁ :: y₂ :: (zr ++ [c])).getD (2 + t₀) (classZero L) = c := by
    rw [show 2 + t₀ = t₀ + 1 + 1 by omega]
    simp only [List.getD_cons_succ]
    rw [List.getD_append_right _ _ _ _ (by omega), hzr, Nat.sub_self]
    rfl
  have hz : ((c :: x₂ :: x₁ :: (tags ++ y₁ :: y₂ :: (zr ++ [c]))).drop (5 + t₀)).take t₀ = zr := by
    rw [show 5 + t₀ = (t₀ + 2) + 3 by omega]
    show ((tags ++ y₁ :: y₂ :: (zr ++ [c])).drop (t₀ + 2)).take t₀ = zr
    rw [show tags ++ y₁ :: y₂ :: (zr ++ [c]) = (tags ++ [y₁, y₂]) ++ (zr ++ [c]) by simp,
      List.drop_left' (by simp [ht]), List.take_left' hzr]
  rw [g0, g1, g2, g3, g4, g5, show 3 + t₀ + 2 + t₀ = 3 + t₀ + (2 + t₀) by omega, h2, hv, h0, h1, hz,
    take_drop3 c x₂ x₁ tags (y₁ :: y₂ :: (zr ++ [c])) ht]
  rfl

end SymPlGH.Hardness.Ordinary
