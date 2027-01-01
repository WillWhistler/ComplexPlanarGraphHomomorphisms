module

public import SymPlGH.Evaluation.Odd.Record.Tree.TreeSource
public import SymPlGH.Evaluation.Odd.Record.Cap.CapLegNorm

/-!
# The positions of a tree state copied by its partial trees

Lemmas 12.7, 12.8 and 15.23 and Theorem 15.20.

A position of the partial tree before a step of a flat tree state either copies a position of the state or is new:
the identity before a coupon, and the label and the identity of a juxtaposition before its check (`partSrcN`). A copied
position has the kind and, at the labels read from those of the state, the code of the position it copies
(`partSpec_flat`); a new position is a slot permutation (`partNew_flat`). At labels of the partial tree with a nonzero
value which agree with the labels read from those of the state at the copied positions, the new positions carry the
labels of the partial tree: the identities `1`, the juxtapositions the product of the top labels of their parts
(`partForce_flat`). The copied positions are exactly the positions read by the earlier steps (`partImage_flat`), and the
partial trees have adjoints when the state has (`good_treePart`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Problem.CaiChen SymPlGH.Record SymPlGH.Evaluation.Summation
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L)

/-- **The positions copied by the partial tree before a step**: the position of the expression copied by a position
of the partial tree; none at the identity before a coupon or a reader and at the label and the identity of a
juxtaposition before its check. -/
def partSrcN : ∀ {u v : List (Fin R.letters)}, Expr R.signature u v → ℕ → ℕ → Option ℕ
  | _, _, .coupon _, j, i => if j = 0 then none else if i = 0 then some 0 else none
  | _, _, .id _, _, i => if i = 0 then some 0 else none
  | _, _, .read _, j, i => if j = 0 then none else if i < 2 then some i else none
  | _, _, .comp s L, j, i =>
      if j ≤ R.treeStepCount s then (partSrcN s j i).map (1 + ·)
      else if i < Expr.arity (Expr.comp s L) then some i else none
  | _, _, .tensor f g, j, i =>
      if j < R.treeStepCount g then
        if i < 2 then none else (partSrcN g j (i - 2)).map (1 + Expr.arity f + ·)
      else if j ≤ R.treeStepCount g + R.treeStepCount f then
        if i = 0 then none
        else if i - 1 < Expr.arity (R.treePart f (j - R.treeStepCount g)).P then
          (partSrcN f (j - R.treeStepCount g) (i - 1)).map (1 + ·)
        else if i - 1 - Expr.arity (R.treePart f (j - R.treeStepCount g)).P < Expr.arity g then
          some (1 + Expr.arity f + (i - 1 - Expr.arity (R.treePart f (j - R.treeStepCount g)).P))
        else none
      else if i < Expr.arity (Expr.tensor f g) then some i else none

section Eqns

variable {u v' v : List (Fin R.letters)}

/-- Within the steps of `s`, the part source of `s ∘ L` is that of `s` shifted by one. -/
theorem partSrcN_comp_le (s : Expr R.signature u v') (L : Expr R.signature v' v) {j : ℕ}
    (h : j ≤ R.treeStepCount s) (i : ℕ) : R.partSrcN (Expr.comp s L) j i = (R.partSrcN s j i).map (1 + ·) := by
  simp only [partSrcN, h, ↓reduceIte]

/-- Past its steps, the part source of a composite is the identity on its positions. -/
theorem partSrcN_comp_gt (s : Expr R.signature u v') (L : Expr R.signature v' v) {j : ℕ}
    (h : R.treeStepCount s < j) (i : ℕ) :
    R.partSrcN (Expr.comp s L) j i = if i < Expr.arity (Expr.comp s L) then some i else none := by
  simp only [partSrcN, show ¬ j ≤ R.treeStepCount s by omega, ↓reduceIte]

variable {vf vg : List (Fin R.letters)} (f : Expr R.signature [] vf) (g : Expr R.signature [] vg)

/-- Within the steps of `g`, the part source of `f ⊗ g` is that of `g` shifted past `f`. -/
theorem partSrcN_tensor_lt {j : ℕ} (h : j < R.treeStepCount g) (i : ℕ) :
    R.partSrcN (Expr.tensor f g) j i =
      if i < 2 then none else (R.partSrcN g j (i - 2)).map (1 + Expr.arity f + ·) := by
  simp only [partSrcN, h, ↓reduceIte]

/-- Within the steps of `f`, the part source of `f ⊗ g` is that of `f`. -/
theorem partSrcN_tensor_le {j : ℕ} (h1 : R.treeStepCount g ≤ j) (h2 : j ≤ R.treeStepCount g + R.treeStepCount f)
    (i : ℕ) :
    R.partSrcN (Expr.tensor f g) j i =
      if i = 0 then none
      else if i - 1 < Expr.arity (R.treePart f (j - R.treeStepCount g)).P then
        (R.partSrcN f (j - R.treeStepCount g) (i - 1)).map (1 + ·)
      else if i - 1 - Expr.arity (R.treePart f (j - R.treeStepCount g)).P < Expr.arity g then
        some (1 + Expr.arity f + (i - 1 - Expr.arity (R.treePart f (j - R.treeStepCount g)).P))
      else none := by
  simp only [partSrcN, show ¬ j < R.treeStepCount g by omega, h2, ↓reduceIte]

/-- Past its steps, the part source of a tensor product is the identity on its positions. -/
theorem partSrcN_tensor_gt {j : ℕ} (h : R.treeStepCount g + R.treeStepCount f < j) (i : ℕ) :
    R.partSrcN (Expr.tensor f g) j i = if i < Expr.arity (Expr.tensor f g) then some i else none := by
  simp only [partSrcN, show ¬ j < R.treeStepCount g by omega,
    show ¬ j ≤ R.treeStepCount g + R.treeStepCount f by omega, ↓reduceIte]

end Eqns

/-- Reading past two heads reads the tail. -/
theorem getD_cons_cons_add_two {α : Type} (x y : α) (l : List α) (i : ℕ) (dflt : α) :
    (x :: y :: l).getD (2 + i) dflt = l.getD i dflt := by
  rw [show 2 + i = i + 1 + 1 by omega, List.getD_cons_succ, List.getD_cons_succ]

/-! ### Copied positions -/

section Spec

variable {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d)

/-- **The copied positions of the partial trees**: a copied position lies in the expression, has the kind of the
position it copies and, at the labels read from those of the expression, its code. -/
def PartSpec {u v : List (Fin R.letters)} (e : Expr R.signature u v) : Prop :=
  ∀ j i p, i < Expr.arity (R.treePart e j).P → R.partSrcN e j i = some p →
    p < Expr.arity e ∧ (Expr.kindIdx (R.treePart e j).P).getD i 0 = (Expr.kindIdx e).getD p 0 ∧
      ∀ ℓ, (Expr.encode code hr (R.treePart e j).P ((R.treePart e j).lab ℓ)).getD i (code 1) =
        (Expr.encode code hr e ℓ).getD p (code 1)

/-- The part specification holds for composites when it holds for the first factor. -/
theorem partSpec_comp {u v' v : List (Fin R.letters)} (s : Expr R.signature u v') (L : Expr R.signature v' v)
    (ih : R.PartSpec code hr s) : R.PartSpec code hr (Expr.comp s L) := by
  intro j i p hi hs
  by_cases hj : j ≤ R.treeStepCount s
  · rw [R.treePart_comp_of_le s L hj] at hi ⊢
    rw [R.partSrcN_comp_le s L hj] at hs
    obtain ⟨p', hp', rfl⟩ := Option.map_eq_some_iff.mp hs
    obtain ⟨hlt, hk, hc⟩ := ih j i p' hi hp'
    refine ⟨by simp only [Expr.arity]; omega, ?_, fun ℓ => ?_⟩
    · change (Expr.kindIdx (R.treePart s j).P).getD i 0 =
        (0 :: (Expr.kindIdx s ++ Expr.kindIdx L)).getD (1 + p') 0
      rw [getD_cons_append_left (by rw [Expr.length_kindIdx]; exact hlt)]
      exact hk
    · change (Expr.encode code hr (R.treePart s j).P ((R.treePart s j).lab ℓ.2.1)).getD i (code 1) =
        (code ℓ.1 :: (Expr.encode code hr s ℓ.2.1 ++ Expr.encode code hr L ℓ.2.2)).getD (1 + p') (code 1)
      rw [getD_cons_append_left (by rw [Expr.length_encode]; exact hlt)]
      exact hc ℓ.2.1
  · rw [R.treePart_comp_of_gt s L (by omega)] at hi ⊢
    simp only [R.partSrcN_comp_gt s L (show R.treeStepCount s < j by omega), hi, ↓reduceIte,
      Option.some.injEq] at hs
    subst hs
    exact ⟨hi, rfl, fun ℓ => rfl⟩

/-- The part specification holds for tensor products when it holds for both factors. -/
theorem partSpec_tensor {vf vg : List (Fin R.letters)} (f : Expr R.signature [] vf) (g : Expr R.signature [] vg)
    (ihf : R.PartSpec code hr f) (ihg : R.PartSpec code hr g) : R.PartSpec code hr (Expr.tensor f g) := by
  intro j i p hi hs
  by_cases h1 : j < R.treeStepCount g
  · rw [R.treePart_tensor_of_lt f g h1] at hi ⊢
    rw [R.partSrcN_tensor_lt f g h1] at hs
    by_cases hi2 : i < 2
    · simp [hi2] at hs
    · simp only [hi2, ↓reduceIte] at hs
      obtain ⟨p', hp', rfl⟩ := Option.map_eq_some_iff.mp hs
      obtain ⟨i', rfl⟩ : ∃ i', i = 2 + i' := ⟨i - 2, by omega⟩
      have hi' : i' < Expr.arity (R.treePart g j).P := by
        change 2 + i' < 1 + 1 + Expr.arity (R.treePart g j).P at hi
        omega
      rw [show 2 + i' - 2 = i' by omega] at hp'
      obtain ⟨hlt, hk, hc⟩ := ihg j i' p' hi' hp'
      refine ⟨by simp only [Expr.arity]; omega, ?_, fun ℓ => ?_⟩
      · change (0 :: 0 :: Expr.kindIdx (R.treePart g j).P).getD (2 + i') 0 =
          (0 :: (Expr.kindIdx f ++ Expr.kindIdx g)).getD (1 + Expr.arity f + p') 0
        rw [getD_cons_cons_add_two, ← Expr.length_kindIdx f, getD_cons_append_right]
        exact hk
      · change (code _ :: code 1 :: Expr.encode code hr (R.treePart g j).P ((R.treePart g j).lab ℓ.2.2)).getD
            (2 + i') (code 1) =
          (code ℓ.1 :: (Expr.encode code hr f ℓ.2.1 ++ Expr.encode code hr g ℓ.2.2)).getD (1 + Expr.arity f + p')
            (code 1)
        rw [getD_cons_cons_add_two, ← Expr.length_encode code hr f ℓ.2.1, getD_cons_append_right]
        exact hc ℓ.2.2
  · by_cases h2 : j ≤ R.treeStepCount g + R.treeStepCount f
    · rw [R.treePart_tensor_of_le f g (by omega) h2] at hi ⊢
      rw [R.partSrcN_tensor_le f g (by omega) h2] at hs
      set j' := j - R.treeStepCount g with hj'
      have hiA : i < 1 + Expr.arity (R.treePart f j').P + Expr.arity g := hi
      by_cases hi0 : i = 0
      · simp [hi0] at hs
      · obtain ⟨i', rfl⟩ : ∃ i', i = 1 + i' := ⟨i - 1, by omega⟩
        rw [show 1 + i' - 1 = i' by omega] at hs
        simp only [show 1 + i' ≠ 0 by omega, ↓reduceIte] at hs
        by_cases hf : i' < Expr.arity (R.treePart f j').P
        · simp only [hf, ↓reduceIte] at hs
          obtain ⟨p', hp', rfl⟩ := Option.map_eq_some_iff.mp hs
          obtain ⟨hlt, hk, hc⟩ := ihf j' i' p' hf hp'
          refine ⟨by simp only [Expr.arity]; omega, ?_, fun ℓ => ?_⟩
          · change (0 :: (Expr.kindIdx (R.treePart f j').P ++ Expr.kindIdx g)).getD (1 + i') 0 =
              (0 :: (Expr.kindIdx f ++ Expr.kindIdx g)).getD (1 + p') 0
            rw [getD_cons_append_left (by rw [Expr.length_kindIdx]; exact hf),
              getD_cons_append_left (by rw [Expr.length_kindIdx]; exact hlt)]
            exact hk
          · change (code _ :: (Expr.encode code hr (R.treePart f j').P ((R.treePart f j').lab ℓ.2.1) ++
                Expr.encode code hr g ℓ.2.2)).getD (1 + i') (code 1) =
              (code ℓ.1 :: (Expr.encode code hr f ℓ.2.1 ++ Expr.encode code hr g ℓ.2.2)).getD (1 + p') (code 1)
            rw [getD_cons_append_left (by rw [Expr.length_encode]; exact hf),
              getD_cons_append_left (by rw [Expr.length_encode]; exact hlt)]
            exact hc ℓ.2.1
        · obtain ⟨k, rfl⟩ : ∃ k, i' = Expr.arity (R.treePart f j').P + k := ⟨i' - Expr.arity (R.treePart f j').P,
            by omega⟩
          have hk : k < Expr.arity g := by omega
          simp only [hf, ↓reduceIte, show Expr.arity (R.treePart f j').P + k - Expr.arity (R.treePart f j').P = k by
            omega, hk, Option.some.injEq] at hs
          subst hs
          refine ⟨by simp only [Expr.arity]; omega, ?_, fun ℓ => ?_⟩
          · change (0 :: (Expr.kindIdx (R.treePart f j').P ++ Expr.kindIdx g)).getD
                (1 + (Expr.arity (R.treePart f j').P + k)) 0 =
              (0 :: (Expr.kindIdx f ++ Expr.kindIdx g)).getD (1 + Expr.arity f + k) 0
            rw [← Nat.add_assoc, ← Expr.length_kindIdx (R.treePart f j').P, getD_cons_append_right,
              ← Expr.length_kindIdx f, getD_cons_append_right]
          · change (code _ :: (Expr.encode code hr (R.treePart f j').P ((R.treePart f j').lab ℓ.2.1) ++
                Expr.encode code hr g ℓ.2.2)).getD (1 + (Expr.arity (R.treePart f j').P + k)) (code 1) =
              (code ℓ.1 :: (Expr.encode code hr f ℓ.2.1 ++ Expr.encode code hr g ℓ.2.2)).getD (1 + Expr.arity f + k)
                (code 1)
            rw [← Nat.add_assoc, ← Expr.length_encode code hr (R.treePart f j').P ((R.treePart f j').lab ℓ.2.1),
              getD_cons_append_right, ← Expr.length_encode code hr f ℓ.2.1, getD_cons_append_right]
    · rw [R.treePart_tensor_of_gt f g (by omega)] at hi ⊢
      simp only [R.partSrcN_tensor_gt f g (show R.treeStepCount g + R.treeStepCount f < j by omega), hi,
        ↓reduceIte, Option.some.injEq] at hs
      subst hs
      exact ⟨hi, rfl, fun ℓ => rfl⟩

/-- The part specification holds for a coupon. -/
theorem partSpec_coupon {u : List (Fin R.letters)} (k : Fin R.signature.coupons) (hu : R.signature.input k = u) :
    R.PartSpec code hr (hu ▸ Expr.coupon k : Expr R.signature u (R.signature.output k)) := by
  subst hu
  intro j i p hi hs
  by_cases hj : j = 0
  · simp [partSrcN, hj] at hs
  · have hT : R.treePart (Expr.coupon k) j = ⟨R.signature.output k, Expr.coupon k, id⟩ := by
      simp [treePart, hj]
    rw [hT] at hi ⊢
    change i < 1 at hi
    obtain rfl : i = 0 := by omega
    simp only [partSrcN, hj, ↓reduceIte, Option.some.injEq] at hs
    subst hs
    exact ⟨by simp [Expr.arity], rfl, fun ℓ => rfl⟩

/-- **The copied positions of the partial trees of a flat tree state.** -/
theorem partSpec_flat {v : List (Fin R.letters)} {e : Expr R.signature [] v} (he : Bend.IsFlatTreeState e) :
    R.PartSpec code hr e := by
  induction he with
  | state k h => exact R.partSpec_coupon code hr k h
  | insert s k h _ ih => exact R.partSpec_comp code hr s _ ih
  | read s _ ih => exact R.partSpec_comp code hr s _ ih
  | juxtapose s s' _ _ ih ih' => exact R.partSpec_tensor code hr s s' ih ih'

end Spec

/-! ### New positions -/

/-! ### The labels of the new positions -/

section Force

variable (laws : R.Laws) {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d)

/-- A nonzero term of an identity has the trivial label. -/
theorem termX_id_ne_zero {w : List (Fin R.letters)} {g : R.Perms} (h : R.termX laws (Expr.id w) g ≠ 0) :
    g = 1 := by
  rw [R.atUnit_term_id laws] at h
  split_ifs at h with h1
  · exact h1.symm
  · exact absurd rfl h

/-- A nonzero term of a tensor product has nonzero terms of both factors. -/
theorem termX_tensor_ne_zero {u v u' v' : List (Fin R.letters)} {X : Expr R.signature u v}
    {Y : Expr R.signature u' v'} {ℓ : Expr.Labels R.Perms R.readerCount (Expr.tensor X Y)}
    (h : R.termX laws (Expr.tensor X Y) ℓ ≠ 0) :
    R.topLabel X ℓ.2.1 * R.topLabel Y ℓ.2.2 = ℓ.1 ∧ R.termX laws X ℓ.2.1 ≠ 0 ∧ R.termX laws Y ℓ.2.2 ≠ 0 := by
  rw [R.atUnit_term_tensor laws] at h
  split_ifs at h with hc
  · refine ⟨hc, fun hX => h ?_, fun hY => h ?_⟩
    · rw [hX, R.extendRight_zero, Matrix.zero_mul]
      rfl
    · rw [hY, R.loopMap_zero, Matrix.mul_zero]
      rfl
  · exact absurd rfl h

/-- **The labels of the new positions are forced**: labels of a partial tree with a nonzero value which agree with
the labels read from those of the expression at the copied positions are those labels. -/
def PartForce {u v : List (Fin R.letters)} (e : Expr R.signature u v) : Prop :=
  ∀ j (ℓ : Expr.Labels R.Perms R.readerCount e) (a : Expr.Labels R.Perms R.readerCount (R.treePart e j).P),
    R.termX laws (R.treePart e j).P a ≠ 0 →
    (∀ i p, i < Expr.arity (R.treePart e j).P → R.partSrcN e j i = some p →
      (Expr.encode code hr (R.treePart e j).P a).getD i (code 1) =
        (Expr.encode code hr (R.treePart e j).P ((R.treePart e j).lab ℓ)).getD i (code 1)) →
    a = (R.treePart e j).lab ℓ

/-- Part forcing holds for composites when it holds for the first factor. -/
theorem partForce_comp {u v' v : List (Fin R.letters)} (s : Expr R.signature u v') (L : Expr R.signature v' v)
    (ih : R.PartForce laws code hr s) : R.PartForce laws code hr (Expr.comp s L) := by
  intro j ℓ
  by_cases hj : j ≤ R.treeStepCount s
  · rw [R.treePart_comp_of_le s L hj]
    intro a ha hcp
    exact ih j ℓ.2.1 a ha fun i p' hi hp' => hcp i (1 + p') hi (by rw [R.partSrcN_comp_le s L hj, hp']; rfl)
  · rw [R.treePart_comp_of_gt s L (by omega)]
    intro a _ hcp
    apply R.encode_inj code hr (Expr.comp s L)
    apply list_eq_of_getD (code 1) (Expr.length_encode _ _ _ _) (Expr.length_encode _ _ _ _)
    intro p hp
    exact hcp p p hp (by simp [R.partSrcN_comp_gt s L (show R.treeStepCount s < j by omega), hp])

/-- Part forcing holds for tensor products when it holds for both factors. -/
theorem partForce_tensor {vf vg : List (Fin R.letters)} (f : Expr R.signature [] vf) (g : Expr R.signature [] vg)
    (ihf : R.PartForce laws code hr f) (ihg : R.PartForce laws code hr g) :
    R.PartForce laws code hr (Expr.tensor f g) := by
  intro j ℓ
  by_cases h1 : j < R.treeStepCount g
  · rw [R.treePart_tensor_of_lt f g h1]
    rintro ⟨a0, a1, ag⟩ ha hcp
    obtain ⟨hc, h1', hg'⟩ := R.termX_tensor_ne_zero laws ha
    dsimp only at hc h1' hg'
    have ha1 : a1 = 1 := R.termX_id_ne_zero laws h1'
    have hag : ag = (R.treePart g j).lab ℓ.2.2 := ihg j ℓ.2.2 ag hg' fun i p' hi hp' => by
      have h3 := hcp (2 + i) (1 + Expr.arity f + p') (by change 2 + i < 1 + 1 + _; omega)
        (by rw [R.partSrcN_tensor_lt f g h1]; simp [show ¬ 2 + i < 2 by omega, hp'])
      change (code a0 :: code a1 :: Expr.encode code hr (R.treePart g j).P ag).getD (2 + i) (code 1) =
        (code _ :: code 1 :: Expr.encode code hr (R.treePart g j).P ((R.treePart g j).lab ℓ.2.2)).getD (2 + i)
          (code 1) at h3
      rwa [getD_cons_cons_add_two, getD_cons_cons_add_two] at h3
    subst ha1 hag
    change (a0, 1, (R.treePart g j).lab ℓ.2.2) =
      (R.topLabel (R.treePart g j).P ((R.treePart g j).lab ℓ.2.2), 1, (R.treePart g j).lab ℓ.2.2)
    rw [← hc]
    simp [topLabel]
  · by_cases h2 : j ≤ R.treeStepCount g + R.treeStepCount f
    · rw [R.treePart_tensor_of_le f g (by omega) h2]
      set j' := j - R.treeStepCount g with hj'
      rintro ⟨a0, af, ag⟩ ha hcp
      obtain ⟨hc, hf', -⟩ := R.termX_tensor_ne_zero laws ha
      dsimp only at hc hf'
      have haf : af = (R.treePart f j').lab ℓ.2.1 := ihf j' ℓ.2.1 af hf' fun i p' hi hp' => by
        have h3 := hcp (1 + i) (1 + p') (by change 1 + i < 1 + _ + _; omega)
          (by
            rw [R.partSrcN_tensor_le f g (by omega) h2, ← hj']
            simp only [show 1 + i ≠ 0 by omega, ↓reduceIte, show 1 + i - 1 = i by omega, hi, hp',
              Option.map_some])
        change (code a0 :: (Expr.encode code hr (R.treePart f j').P af ++ Expr.encode code hr g ag)).getD (1 + i)
            (code 1) =
          (code _ :: (Expr.encode code hr (R.treePart f j').P ((R.treePart f j').lab ℓ.2.1) ++
            Expr.encode code hr g ℓ.2.2)).getD (1 + i) (code 1) at h3
        rwa [getD_cons_append_left (by rw [Expr.length_encode]; exact hi),
          getD_cons_append_left (by rw [Expr.length_encode]; exact hi)] at h3
      have hag : ag = ℓ.2.2 := by
        apply R.encode_inj code hr g
        apply list_eq_of_getD (code 1) (Expr.length_encode _ _ _ _) (Expr.length_encode _ _ _ _)
        intro k hk
        have h3 := hcp (1 + Expr.arity (R.treePart f j').P + k) (1 + Expr.arity f + k)
          (by change _ < 1 + _ + _; omega)
          (by
            rw [R.partSrcN_tensor_le f g (by omega) h2, ← hj']
            simp only [show 1 + Expr.arity (R.treePart f j').P + k ≠ 0 by omega, ↓reduceIte,
              show 1 + Expr.arity (R.treePart f j').P + k - 1 = Expr.arity (R.treePart f j').P + k by omega,
              show ¬ Expr.arity (R.treePart f j').P + k < Expr.arity (R.treePart f j').P by omega,
              show Expr.arity (R.treePart f j').P + k - Expr.arity (R.treePart f j').P = k by omega, hk])
        change (code a0 :: (Expr.encode code hr (R.treePart f j').P af ++ Expr.encode code hr g ag)).getD
            (1 + Expr.arity (R.treePart f j').P + k) (code 1) =
          (code _ :: (Expr.encode code hr (R.treePart f j').P ((R.treePart f j').lab ℓ.2.1) ++
            Expr.encode code hr g ℓ.2.2)).getD (1 + Expr.arity (R.treePart f j').P + k) (code 1) at h3
        rwa [← Expr.length_encode code hr (R.treePart f j').P af, getD_cons_append_right,
          Expr.length_encode code hr (R.treePart f j').P af,
          ← Expr.length_encode code hr (R.treePart f j').P ((R.treePart f j').lab ℓ.2.1),
          getD_cons_append_right] at h3
      subst haf hag
      change (a0, (R.treePart f j').lab ℓ.2.1, ℓ.2.2) =
        (R.topLabel (R.treePart f j').P ((R.treePart f j').lab ℓ.2.1) * R.topLabel g ℓ.2.2,
          (R.treePart f j').lab ℓ.2.1, ℓ.2.2)
      rw [← hc]
    · rw [R.treePart_tensor_of_gt f g (by omega)]
      intro a _ hcp
      apply R.encode_inj code hr (Expr.tensor f g)
      apply list_eq_of_getD (code 1) (Expr.length_encode _ _ _ _) (Expr.length_encode _ _ _ _)
      intro p hp
      exact hcp p p hp
        (by simp [R.partSrcN_tensor_gt f g (show R.treeStepCount g + R.treeStepCount f < j by omega), hp])

/-- Part forcing holds for a coupon. -/
theorem partForce_coupon {u : List (Fin R.letters)} (k : Fin R.signature.coupons) (hu : R.signature.input k = u) :
    R.PartForce laws code hr (hu ▸ Expr.coupon k : Expr R.signature u (R.signature.output k)) := by
  subst hu
  intro j ℓ
  by_cases hj : j = 0
  · have hT : R.treePart (Expr.coupon k) j =
        ⟨R.signature.input k, Expr.id (R.signature.input k), fun _ => (1 : R.Perms)⟩ := by
      simp [treePart, hj]
    rw [hT]
    intro a ha _
    exact R.termX_id_ne_zero laws ha
  · have hT : R.treePart (Expr.coupon k) j = ⟨R.signature.output k, Expr.coupon k, id⟩ := by
      simp [treePart, hj]
    rw [hT]
    intro a _ hcp
    have h3 := hcp 0 0 (by simp [Expr.arity]) (by simp [partSrcN, hj])
    exact code.injective (by simpa [Expr.encode] using h3)

/-- **The labels of the new positions of the partial trees of a flat tree state are forced.** -/
theorem partForce_flat {v : List (Fin R.letters)} {e : Expr R.signature [] v} (he : Bend.IsFlatTreeState e) :
    R.PartForce laws code hr e := by
  induction he with
  | state k h => exact R.partForce_coupon laws code hr k h
  | insert s k h _ ih => exact R.partForce_comp laws code hr s _ ih
  | read s _ ih => exact R.partForce_comp laws code hr s _ ih
  | juxtapose s s' _ _ ih ih' => exact R.partForce_tensor laws code hr s s' ih ih'

end Force

/-! ### The copied positions are the positions read before -/

/-- **The copied positions of the partial tree before a step are the positions read by the earlier steps.** -/
def PartImage {u v : List (Fin R.letters)} (e : Expr R.signature u v) : Prop :=
  ∀ j, j ≤ R.treeStepCount e → ∀ p,
    (∃ j' < j, p ∈ R.treeKeyList e j') ↔ ∃ i < Expr.arity (R.treePart e j).P, R.partSrcN e j i = some p

/-- The part image condition holds for composites when it holds for the first factor and every
    position of the first factor is a key of one of its steps. -/
theorem partImage_comp {u v' v : List (Fin R.letters)} (s : Expr R.signature u v') (L : Expr R.signature v' v)
    (ih : R.PartImage s) (hcov : ∀ p < Expr.arity s, ∃ j < R.treeStepCount s, p ∈ R.treeKeyList s j) :
    R.PartImage (Expr.comp s L) := by
  intro j hj p
  change j ≤ R.treeStepCount s + 1 at hj
  by_cases hjs : j ≤ R.treeStepCount s
  · rw [R.treePart_comp_of_le s L hjs]
    simp only [R.partSrcN_comp_le s L hjs]
    constructor
    · rintro ⟨j', hj', hp⟩
      rw [R.treeKeyList_comp_of_lt s L (by omega)] at hp
      obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
      obtain ⟨i, hi, hi'⟩ := (ih j hjs p').mp ⟨j', hj', hp'⟩
      exact ⟨i, hi, by rw [hi', Option.map_some, Nat.add_comm]⟩
    · rintro ⟨i, hi, hs⟩
      obtain ⟨p', hp', rfl⟩ := Option.map_eq_some_iff.mp hs
      obtain ⟨j', hj', hp⟩ := (ih j hjs p').mpr ⟨i, hi, hp'⟩
      refine ⟨j', hj', ?_⟩
      rw [R.treeKeyList_comp_of_lt s L (by omega)]
      exact List.mem_map.mpr ⟨p', hp, by omega⟩
  · obtain rfl : j = R.treeStepCount s + 1 := by omega
    rw [R.treePart_comp_of_gt s L (by omega)]
    simp only [R.partSrcN_comp_gt s L (show R.treeStepCount s < R.treeStepCount s + 1 by omega)]
    have hcovc := R.treeKeyList_cover_comp s L hcov
    constructor
    · rintro ⟨j', -, hp⟩
      have hlt := R.treeKeyList_lt _ j' p hp
      exact ⟨p, hlt, by simp [hlt]⟩
    · rintro ⟨i, hi, hs⟩
      simp only [hi, ↓reduceIte, Option.some.injEq] at hs
      subst hs
      exact hcovc i hi

/-- The part image condition holds for tensor products when it holds for both factors. -/
theorem partImage_tensor {vf vg : List (Fin R.letters)} (f : Expr R.signature [] vf) (g : Expr R.signature [] vg)
    (ihf : R.PartImage f) (ihg : R.PartImage g)
    (hcovf : ∀ p < Expr.arity f, ∃ j < R.treeStepCount f, p ∈ R.treeKeyList f j)
    (hcovg : ∀ p < Expr.arity g, ∃ j < R.treeStepCount g, p ∈ R.treeKeyList g j) :
    R.PartImage (Expr.tensor f g) := by
  intro j hj p
  change j ≤ R.treeStepCount g + R.treeStepCount f + 1 at hj
  by_cases h1 : j < R.treeStepCount g
  · rw [R.treePart_tensor_of_lt f g h1]
    simp only [R.partSrcN_tensor_lt f g h1]
    constructor
    · rintro ⟨j', hj', hp⟩
      rw [R.treeKeyList_tensor_of_lt f g (by omega)] at hp
      obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
      obtain ⟨i, hi, hi'⟩ := (ihg j h1.le p').mp ⟨j', hj', hp'⟩
      refine ⟨2 + i, by change 2 + i < 1 + 1 + _; omega, ?_⟩
      simp only [show ¬ 2 + i < 2 by omega, ↓reduceIte, show 2 + i - 2 = i by omega, hi', Option.map_some,
        Option.some.injEq]
      omega
    · rintro ⟨i, hi, hs⟩
      by_cases hi2 : i < 2
      · simp [hi2] at hs
      · simp only [hi2, ↓reduceIte] at hs
        obtain ⟨p', hp', rfl⟩ := Option.map_eq_some_iff.mp hs
        have hi' : i - 2 < Expr.arity (R.treePart g j).P := by
          change i < 1 + 1 + Expr.arity (R.treePart g j).P at hi
          omega
        obtain ⟨j', hj', hp⟩ := (ihg j h1.le p').mpr ⟨i - 2, hi', hp'⟩
        refine ⟨j', hj', ?_⟩
        rw [R.treeKeyList_tensor_of_lt f g (by omega)]
        exact List.mem_map.mpr ⟨p', hp, by omega⟩
  · by_cases h2 : j ≤ R.treeStepCount g + R.treeStepCount f
    · rw [R.treePart_tensor_of_le f g (by omega) h2]
      simp only [R.partSrcN_tensor_le f g (by omega) h2]
      set j'' := j - R.treeStepCount g with hj''
      constructor
      · rintro ⟨j', hj', hp⟩
        by_cases hjg : j' < R.treeStepCount g
        · rw [R.treeKeyList_tensor_of_lt f g hjg] at hp
          obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
          have hp'g : p' < Expr.arity g := R.treeKeyList_lt g j' p' hp'
          refine ⟨1 + Expr.arity (R.treePart f j'').P + p', by change _ < 1 + _ + _; omega, ?_⟩
          simp only [show 1 + Expr.arity (R.treePart f j'').P + p' ≠ 0 by omega, ↓reduceIte,
            show 1 + Expr.arity (R.treePart f j'').P + p' - 1 = Expr.arity (R.treePart f j'').P + p' by omega,
            show ¬ Expr.arity (R.treePart f j'').P + p' < Expr.arity (R.treePart f j'').P by omega,
            show Expr.arity (R.treePart f j'').P + p' - Expr.arity (R.treePart f j'').P = p' by omega, hp'g,
            Option.some.injEq]
          omega
        · rw [R.treeKeyList_tensor_of_le f g (by omega) (by omega)] at hp
          obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
          obtain ⟨i, hi, hi'⟩ := (ihf j'' (by omega) p').mp ⟨j' - R.treeStepCount g, by omega, hp'⟩
          refine ⟨1 + i, by change _ < 1 + _ + _; omega, ?_⟩
          simp only [show 1 + i ≠ 0 by omega, ↓reduceIte, show 1 + i - 1 = i by omega, hi, hi', Option.map_some,
            Option.some.injEq]
          omega
      · rintro ⟨i, hi, hs⟩
        by_cases hi0 : i = 0
        · simp [hi0] at hs
        · simp only [hi0, ↓reduceIte] at hs
          by_cases hf : i - 1 < Expr.arity (R.treePart f j'').P
          · simp only [hf, ↓reduceIte] at hs
            obtain ⟨p', hp', rfl⟩ := Option.map_eq_some_iff.mp hs
            obtain ⟨j', hj', hp⟩ := (ihf j'' (by omega) p').mpr ⟨i - 1, hf, hp'⟩
            refine ⟨R.treeStepCount g + j', by omega, ?_⟩
            rw [R.treeKeyList_tensor_of_le f g (by omega) (by omega),
              show R.treeStepCount g + j' - R.treeStepCount g = j' by omega]
            exact List.mem_map.mpr ⟨p', hp, by omega⟩
          · have hk : i - 1 - Expr.arity (R.treePart f j'').P < Expr.arity g := by
              change i < 1 + _ + _ at hi
              omega
            simp only [hf, ↓reduceIte, hk, Option.some.injEq] at hs
            subst hs
            obtain ⟨j', hj', hp⟩ := hcovg (i - 1 - Expr.arity (R.treePart f j'').P) hk
            refine ⟨j', by omega, ?_⟩
            rw [R.treeKeyList_tensor_of_lt f g hj']
            exact List.mem_map.mpr ⟨_, hp, by omega⟩
    · obtain rfl : j = R.treeStepCount g + R.treeStepCount f + 1 := by omega
      rw [R.treePart_tensor_of_gt f g (by omega)]
      simp only [R.partSrcN_tensor_gt f g
        (show R.treeStepCount g + R.treeStepCount f < R.treeStepCount g + R.treeStepCount f + 1 by omega)]
      have hcovt := R.treeKeyList_cover_tensor f g hcovf hcovg
      constructor
      · rintro ⟨j', -, hp⟩
        have hlt := R.treeKeyList_lt _ j' p hp
        exact ⟨p, hlt, by simp [hlt]⟩
      · rintro ⟨i, hi, hs⟩
        simp only [hi, ↓reduceIte, Option.some.injEq] at hs
        subst hs
        exact hcovt i hi

/-- The part image condition holds for a coupon. -/
theorem partImage_coupon {u : List (Fin R.letters)} (k : Fin R.signature.coupons) (hu : R.signature.input k = u) :
    R.PartImage (hu ▸ Expr.coupon k : Expr R.signature u (R.signature.output k)) := by
  subst hu
  intro j hj p
  change j ≤ 1 at hj
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · simp [partSrcN]
  · have hT : R.treePart (Expr.coupon k) 1 = ⟨R.signature.output k, Expr.coupon k, id⟩ := by
      simp [treePart]
    rw [hT]
    constructor
    · rintro ⟨j', hj', hp⟩
      simp only [treeKeyList, List.mem_singleton] at hp
      subst hp
      exact ⟨0, by simp [Expr.arity], by simp [partSrcN]⟩
    · rintro ⟨i, hi, hs⟩
      change i < 1 at hi
      obtain rfl : i = 0 := by omega
      simp only [partSrcN, one_ne_zero, ↓reduceIte, Option.some.injEq] at hs
      subst hs
      exact ⟨0, Nat.one_pos, List.mem_singleton_self 0⟩

/-- **The copied positions of the partial trees of a flat tree state are the positions read before.** -/
theorem partImage_flat {v : List (Fin R.letters)} {e : Expr R.signature [] v} (he : Bend.IsFlatTreeState e) :
    R.PartImage e := by
  induction he with
  | state k h => exact R.partImage_coupon k h
  | insert s k h hs ih => exact R.partImage_comp s _ ih (R.treeKeyList_cover hs)
  | read s hs ih => exact R.partImage_comp s _ ih (R.treeKeyList_cover hs)
  | juxtapose s s' hs hs' ih ih' =>
    exact R.partImage_tensor s s' ih ih' (R.treeKeyList_cover hs) (R.treeKeyList_cover hs')

/-! ### Adjoints of the partial trees -/

/-- Every part of a good expression is good. -/
theorem good_treePart {laws : R.Laws} (A : R.TermAdjoints laws) {v : List (Fin R.letters)}
    {e : Expr R.signature [] v} (he : Bend.IsFlatTreeState e) (hA : A.Good e) : ∀ j, A.Good (R.treePart e j).P := by
  induction he with
  | state k h =>
    have key : ∀ {u' : List (Fin R.letters)} (hu : R.signature.input k = u'),
        A.Good (hu ▸ Expr.coupon k : Expr R.signature u' (R.signature.output k)) →
        ∀ j, A.Good (R.treePart (hu ▸ Expr.coupon k : Expr R.signature u' (R.signature.output k)) j).P := by
      intro u' hu hg j
      subst hu
      by_cases hj : j = 0
      · have hT : R.treePart (Expr.coupon k) j =
            ⟨R.signature.input k, Expr.id (R.signature.input k), fun _ => (1 : R.Perms)⟩ := by
          simp [treePart, hj]
        rw [hT]
        trivial
      · have hT : R.treePart (Expr.coupon k) j = ⟨R.signature.output k, Expr.coupon k, id⟩ := by
          simp [treePart, hj]
        rw [hT]
        exact hg
    exact key h hA
  | insert s k h _ ih =>
    intro j
    by_cases hj : j ≤ R.treeStepCount s
    · rw [R.treePart_comp_of_le s _ hj]
      exact ih hA.1 j
    · rw [R.treePart_comp_of_gt s _ (by omega)]
      exact hA
  | read s _ ih =>
    intro j
    by_cases hj : j ≤ R.treeStepCount s
    · rw [R.treePart_comp_of_le s _ hj]
      exact ih hA.1 j
    · rw [R.treePart_comp_of_gt s _ (by omega)]
      exact hA
  | juxtapose s s' _ _ ih ih' =>
    intro j
    by_cases h1 : j < R.treeStepCount s'
    · rw [R.treePart_tensor_of_lt s s' h1]
      exact ⟨trivial, ih' hA.2 j⟩
    · by_cases h2 : j ≤ R.treeStepCount s' + R.treeStepCount s
      · rw [R.treePart_tensor_of_le s s' (by omega) h2]
        exact ⟨ih hA.1 _, hA.2⟩
      · rw [R.treePart_tensor_of_gt s s' (by omega)]
        exact hA

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
