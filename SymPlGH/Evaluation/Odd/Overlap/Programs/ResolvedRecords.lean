module

public import SymPlGH.Evaluation.Odd.Overlap.Programs.CompressedMarginals

/-!
# The records of a resolution step

Theorem 15.22 (`b^* a` is the sum over `z` of `f(z)`, so Section 12 sums it
once the entries `f(z)` at complete `z` and a witness function of `supp f` are computed in polynomial
time).

The variables are the positions of the word. A label in `Fin d`, `d = ∏_t m_t`, chooses one point of
the resolution of every site type (the product code); at a position of type `t` only the point of `t`
is used. The record of an overlap input `x` at labels `z` is the overlap `f(z)` of the compressed
pair over the corners chosen by `z` (`record`); the overlap of `x` is `scale x · ∑_z record x z`
(`overlapValue_eq_sum_record`), where `scale x` divides out the labels unused at each position.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Resolved

open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable {L : ExactFieldPresentation} {S : SiteAlphabet} {conj : L.K →+* L.K}
  {C : ActualCollection L S conj} {m : Fin S.types → ℕ}
  {r : (t : Fin S.types) → Fin (m t) → SiteTensor L S [] [t]}

/-- The resolved types: those with at least one point (a type of dimension zero has none). -/
abbrev Live (m : Fin S.types → ℕ) := {t : Fin S.types // 0 < m t}

/-- The number of labels: one point of every resolution. -/
def labelCount (m : Fin S.types → ℕ) : ℕ := Fintype.card ((t : Live m) → Fin (m t.1))

/-- A label read as a choice of one point of every resolution. -/
def label (m : Fin S.types → ℕ) : Fin (labelCount m) ≃ ((t : Live m) → Fin (m t.1)) :=
  (Fintype.equivFin _).symm

/-- The number of labels is positive. -/
theorem labelCount_pos (m : Fin S.types → ℕ) : 0 < labelCount m := by
  unfold labelCount
  rw [Fintype.card_pos_iff]
  exact ⟨fun t => ⟨0, t.2⟩⟩

/-- The point of type `t` chosen by a label. -/
def pointOf (m : Fin S.types → ℕ) (l : Fin (labelCount m)) (t : Fin S.types) (ht : 0 < m t) : Fin (m t) :=
  label m l ⟨t, ht⟩

/-- The corner at each position chosen by the labels (`c0` beyond the word and at types without
points). -/
def cornerAt (K : ResCorners.Corners C m r) (word : List (Fin S.types)) (c0 : Fin K.S'.types)
    (z : Fin word.length → Fin (labelCount m)) (p : ℕ) : Fin K.S'.types :=
  if h : p < word.length then
    if ht : 0 < m word[p] then K.corner word[p] (pointOf m (z ⟨p, h⟩) word[p] ht) else c0
  else c0

/-- **The record**: the overlap of the compressed pair over the corners chosen by the labels. -/
def record (K : ResCorners.Corners C m r) (spinors : SpinorList L S) (c0 : Fin K.S'.types)
    (x : OverlapInstance (spinors.map K.ι)) (z : Fin x.val.1.length → Fin (labelCount m)) : K.E.K :=
  overlapValue (Compress.compressedSpinors K.data K.conjE (spinors.map K.ι)) K.conjE
    (Compress.compressedRaw K.data K.conjE (spinors.map K.ι) (cornerAt K x.val.1 c0 z) x.val)

/-- The number of label tuples over one choice of points: the labels unused at each position. -/
def multiplicity (m : Fin S.types → ℕ) (word : List (Fin S.types)) : ℕ :=
  ∏ i : Fin word.length, (labelCount m / m word[i])

open Classical in
/-- The factor of the records: zero when some position has a type without points (then the
overlap vanishes, there being no coordinates at that position). -/
def scale (K : ResCorners.Corners C m r) (word : List (Fin S.types)) : K.E.K :=
  if ∀ i : Fin word.length, 0 < m word[i] then ((multiplicity m word : ℕ) : K.E.K)⁻¹ else 0

/-- **Sums over tuples composed slotwise with maps of constant fibre size.** -/
theorem sum_comp_fibres {K : Type} [CommRing K] {n : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    {β : Fin n → Type} [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
    (f : (i : Fin n) → α → β i) (c : Fin n → ℕ)
    (hc : ∀ i b, Fintype.card {a : α // f i a = b} = c i) (G : ((i : Fin n) → β i) → K) :
    ∑ a : Fin n → α, G (fun i => f i (a i)) = ((∏ i, c i : ℕ) : K) * ∑ b, G b := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun a i => f i (a i)) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.mp ha).2], Finset.sum_const,
    nsmul_eq_mul]
  congr 2
  have e : {a : Fin n → α // (fun i => f i (a i)) = b} ≃ ((i : Fin n) → {x : α // f i x = b i}) :=
    { toFun := fun a i => ⟨a.1 i, congrFun a.2 i⟩
      invFun := fun g => ⟨fun i => (g i).1, funext fun i => (g i).2⟩
      left_inv := fun a => rfl
      right_inv := fun g => rfl }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_pi]
  exact Finset.prod_congr rfl fun i _ => hc i (b i)

/-- Each point at a live site is chosen by `labelCount / m t` labels. -/
theorem card_pointOf_fibre (m : Fin S.types → ℕ) (t : Fin S.types) (ht : 0 < m t) (v : Fin (m t)) :
    Fintype.card {l : Fin (labelCount m) // pointOf m l t ht = v} = labelCount m / m t := by
  classical
  let i : Live m := ⟨t, ht⟩
  let β : Live m → Type := fun j => Fin (m j.1)
  have e1 : {l : Fin (labelCount m) // pointOf m l t ht = v} ≃ {g : (j : Live m) → β j // g i = v} :=
    (label m).subtypeEquiv (p := fun l => pointOf m l t ht = v) (q := fun g => g i = v) fun l => Iff.rfl
  have e2 : {g : (j : Live m) → β j // g i = v} ≃ ((j : {j : Live m // j ≠ i}) → β j.1) :=
    { toFun := fun g j => g.1 j.1
      invFun := fun h => ⟨fun j => if hj : j = i then Fin.cast (by rw [hj]) v else h ⟨j, hj⟩, by simp⟩
      left_inv := fun g => by
        obtain ⟨g, hg⟩ := g
        apply Subtype.ext
        funext j
        by_cases hj : j = i
        · subst hj
          simp [hg]
        · simp [hj]
      right_inv := fun h => by
        funext j
        simp [j.2] }
  have e3 : Fin (labelCount m) ≃ β i × ((j : {j : Live m // j ≠ i}) → β j.1) :=
    (label m).trans (Equiv.piSplitAt i β)
  have h3 := Fintype.card_congr e3
  rw [Fintype.card_fin, Fintype.card_prod] at h3
  have hb : Fintype.card (β i) = m t := Fintype.card_fin _
  rw [Fintype.card_congr (e1.trans e2), h3, hb, Nat.mul_div_cancel_left _ ht]

/-- The number of labels per point is positive. -/
theorem labelCount_div_pos (m : Fin S.types → ℕ) (t : Fin S.types) (ht : 0 < m t) :
    0 < labelCount m / m t := by
  classical
  rw [← card_pointOf_fibre m t ht ⟨0, ht⟩]
  refine Fintype.card_pos_iff.mpr ⟨⟨(label m).symm fun j => ⟨0, j.2⟩, ?_⟩⟩
  simp [pointOf]

/-- A site with an empty resolution has spin zero. -/
theorem spin_zero_of_resolution {t : Fin S.types} (hr : IsResolution C t (m t) (r t)) (hm : m t = 0) :
    S.spin t = 0 := by
  by_contra h
  have : IsEmpty (Fin (m t)) := by rw [hm]; exact Fin.isEmpty'
  have hsum := congrFun (congrFun hr.sum ((⟨0, Nat.pos_of_ne_zero h⟩, ⟨0, Nat.pos_of_ne_zero h⟩), ())) ()
  rw [Finset.univ_eq_empty, Finset.sum_empty] at hsum
  simp [siteUnit] at hsum

/-- **The overlap is the scaled sum of the records** (Step 2's expansion over labels). -/
theorem overlapValue_eq_sum_record (K : ResCorners.Corners C m r)
    (hres : ∀ t, IsResolution C t (m t) (r t)) (spinors : SpinorList L S) (c0 : Fin K.S'.types)
    (x : OverlapInstance (spinors.map K.ι)) :
    overlapValue (spinors.map K.ι) K.conjE x.val =
      scale K x.val.1 * ∑ z, record K spinors c0 x z := by
  classical
  by_cases hall : ∀ i : Fin x.val.1.length, 0 < m x.val.1[i]
  · have hφ : ∀ zl : Fin x.val.1.length → Fin (labelCount m), cornerAt K x.val.1 c0 zl =
        Compress.czOf (ResCorners.cornerResolution K hres) c0
          (fun i => pointOf m (zl i) x.val.1[i] (hall i)) := by
      intro zl
      funext p
      unfold cornerAt Compress.czOf
      split_ifs with h1 h2 <;> first | rfl | exact absurd (hall ⟨p, h1⟩) h2
    rw [Compress.overlap_eq_sum (spinors := spinors.map K.ι) K.laws (ResCorners.cornerResolution K hres) c0
      x.val x.2]
    unfold record
    simp_rw [hφ]
    have key : ∑ zl : Fin x.val.1.length → Fin (labelCount m),
        overlapValue (Compress.compressedSpinors K.data K.conjE (spinors.map K.ι)) K.conjE
          (Compress.compressedRaw K.data K.conjE (spinors.map K.ι)
            (Compress.czOf (ResCorners.cornerResolution K hres) c0
              (fun i => pointOf m (zl i) x.val.1[i] (hall i))) x.val) =
        ((∏ i : Fin x.val.1.length, labelCount m / m x.val.1[i] : ℕ) : K.E.K) *
          ∑ b : (i : Fin x.val.1.length) → Fin (m x.val.1[i]),
            overlapValue (Compress.compressedSpinors K.data K.conjE (spinors.map K.ι)) K.conjE
              (Compress.compressedRaw K.data K.conjE (spinors.map K.ι)
                (Compress.czOf (ResCorners.cornerResolution K hres) c0 b) x.val) :=
      sum_comp_fibres (K := K.E.K) (α := Fin (labelCount m)) (β := fun i => Fin (m x.val.1[i]))
        (fun i l => pointOf m l x.val.1[i] (hall i))
        (fun i => labelCount m / m x.val.1[i]) (fun i b => card_pointOf_fibre m _ (hall i) b)
        (fun b => overlapValue (Compress.compressedSpinors K.data K.conjE (spinors.map K.ι)) K.conjE
          (Compress.compressedRaw K.data K.conjE (spinors.map K.ι)
            (Compress.czOf (ResCorners.cornerResolution K hres) c0 b) x.val))
    rw [key]
    have hne : ((multiplicity m x.val.1 : ℕ) : K.E.K) ≠ 0 := by
      have : CharZero K.E.K := algebraRat.charZero K.E.K
      exact Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ =>
        (labelCount_div_pos m _ (hall i)).ne')
    unfold scale
    simp only [hall, implies_true, ↓reduceIte]
    rw [← mul_assoc, show ((∏ i : Fin x.val.1.length, labelCount m / m x.val.1[i] : ℕ) : K.E.K) =
      (multiplicity m x.val.1 : K.E.K) from rfl, inv_mul_cancel₀ hne, one_mul]
    rfl
  · unfold scale
    simp only [hall, ↓reduceIte, zero_mul]
    obtain ⟨i, hi⟩ := not_forall.mp hall
    have hm : m x.val.1[i] = 0 := Nat.eq_zero_of_not_pos hi
    have hspin : S.spin x.val.1[i] = 0 := spin_zero_of_resolution (hres x.val.1[i]) hm
    have : IsEmpty (Assignment x.val.1) := ⟨fun a => Fin.elim0 (Fin.cast hspin (a i))⟩
    unfold overlapValue
    exact Finset.sum_of_isEmpty _

end Resolved

end SymPlGH.Evaluation.Odd.Overlap
