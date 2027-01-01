module

public import SymPlGH.Evaluation.Odd.Overlap.Programs.CompressedOverlap

/-!
# The compressed spinor list and the expansion of (Theorem 15.22)

See Lemma 12.7.

* `compressedSpinors`: the spinor list over the corner alphabet whose members are the compressions
  `χ = (⊗ V_{ζ_j}^*) ψ_k` of the spinors along every tuple `ζ` of corner sites; `compressedRaw`: the
  pair of block lists relabelled to these members, on the word of chosen corners.
* `overlapValue_compressedRaw`: the overlap of the compressed pair is `b^* (⊗ r_{c_i}) a`.
* `sum_projEntry`: for corners forming a resolution of every site type,
  `∑_z ⊗_i r_{z_i} = 1`, so the overlap is the sum of the compressed overlaps (`overlap_eq_sum`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Compress

open Corner Factor
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable {L : ExactFieldPresentation} {S S' : SiteAlphabet} (D : CornerData L S S')
  (conj : L.K →+* L.K) (spinors : SpinorList L S)

/-- The indices of the compressed spinors: a spinor and a corner site for each of its slots. -/
abbrev CIndex := Σ k : Fin spinors.size, (Fin (spinors.sites k).length → Fin S'.types)

/-- The enumeration of the compressed spinors. -/
def cEnum : CIndex (S' := S') spinors ≃ Fin (Fintype.card (CIndex (S' := S') spinors)) :=
  Fintype.equivFin _

/-- A tuple of corner sites lies over the sites of a spinor. -/
def Compat (k : Fin spinors.size) (ζ : Fin (spinors.sites k).length → Fin S'.types) : Prop :=
  ∀ j, D.base (ζ j) = (spinors.sites k)[j]

/-- **The compressed spinor list**: the compressions along tuples of corner sites over the sites of
the spinor, and zero along the other tuples. -/
def compressedSpinors : SpinorList L S' := by
  classical
  exact {
    size := Fintype.card (CIndex (S' := S') spinors)
    sites := fun n => List.ofFn ((cEnum spinors).symm n).2
    coeff := fun n ℓ' => if Compat D spinors ((cEnum spinors).symm n).1 ((cEnum spinors).symm n).2 then
      chi D conj spinors ((cEnum spinors).symm n).1 ((cEnum spinors).symm n).2 ℓ' else 0 }

/-- A block relabelled to its compression along the corners `cz`. -/
def cBlock (cz : ℕ → Fin S'.types) (β : Block spinors.size) :
    Block (compressedSpinors D conj spinors).size :=
  (cEnum spinors ⟨β.1, fun j => cz (β.2.getD j 0)⟩, β.2)

/-- **The compressed pair** on the word of chosen corners. -/
def compressedRaw (cz : ℕ → Fin S'.types) (raw : RawProductPair S spinors.size) :
    RawProductPair S' (compressedSpinors D conj spinors).size :=
  (List.ofFn fun i : Fin raw.1.length => cz i,
    (raw.2.1.map (cBlock D conj spinors cz), raw.2.2.map (cBlock D conj spinors cz)))

/-- Compressing blocks does not change their positions. -/
theorem positions_cBlock (cz : ℕ → Fin S'.types) (bl : List (Block spinors.size)) :
    positions (bl.map (cBlock D conj spinors cz)) = positions bl := by
  unfold positions
  induction bl with
  | nil => rfl
  | cons β bl ih => simp [ih, cBlock]

/-- For compatible blocks, the product value of the compressed spinors equals that of the original
    spinors on the base assignment. -/
theorem productValue_compressed (cz : ℕ → Fin S'.types) {word' : List (Fin S'.types)}
    (bl : List (Block spinors.size))
    (hc : ∀ β ∈ bl, Compat D spinors β.1 (fun j => cz (β.2.getD j 0))) (y : Assignment word') :
    productValue (compressedSpinors D conj spinors) (bl.map (cBlock D conj spinors cz)) y =
      compressedProduct D conj spinors cz bl y := by
  unfold productValue compressedProduct
  rw [positions_cBlock, List.map_map]
  congr 2
  refine List.map_congr_left fun β hβ => ?_
  have h : (cEnum spinors).symm (cEnum spinors ⟨β.1, fun j => cz (β.2.getD j 0)⟩) =
      ⟨β.1, fun j => cz (β.2.getD j 0)⟩ := Equiv.symm_apply_apply _ _
  classical
  change (if Compat D spinors ((cEnum spinors).symm (cEnum spinors ⟨β.1, fun j => cz (β.2.getD j 0)⟩)).1
      ((cEnum spinors).symm (cEnum spinors ⟨β.1, fun j => cz (β.2.getD j 0)⟩)).2 then
    chi D conj spinors ((cEnum spinors).symm (cEnum spinors ⟨β.1, fun j => cz (β.2.getD j 0)⟩)).1
    ((cEnum spinors).symm (cEnum spinors ⟨β.1, fun j => cz (β.2.getD j 0)⟩)).2
      (List.map (letterAt y) β.2) else 0) = _
  rw [h]
  simp only [hc β hβ, ↓reduceIte]

variable {D conj spinors}

/-- When the relabelling has base equal to the word, the relabelled word reads back the
    relabelling. -/
theorem compressedRaw_hcz {word : List (Fin S.types)} (cz : ℕ → Fin S'.types)
    (hbase : ∀ (p : ℕ) (hp : p < word.length), D.base (cz p) = word[p]) :
    ∀ (p : ℕ) (hp : p < word.length),
      (List.ofFn fun i : Fin word.length => cz i)[p]'(by simpa using hp) = cz p ∧
        D.base (cz p) = word[p] :=
  fun p hp => ⟨by simp, hbase p hp⟩

/-- Blocks that fit the word are compatible with a relabelling whose base is the word. -/
theorem compat_of_fit {word : List (Fin S.types)} (cz : ℕ → Fin S'.types)
    (hbase : ∀ (p : ℕ) (hp : p < word.length), D.base (cz p) = word[p])
    (bl : List (Block spinors.size)) (fit : BlocksFit spinors word bl) :
    ∀ β ∈ bl, Compat D spinors β.1 (fun j => cz (β.2.getD j 0)) := by
  intro β hβ j
  obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hβ
  have hlen := fit_length spinors fit hb
  have hj : j.val < bl[b].2.length := by rw [hlen]; exact j.isLt
  obtain ⟨hq, hs, he⟩ := fit_slot spinors fit hb hj
  simp only
  rw [List.getD_eq_getElem _ _ hj, hbase _ hq, he]
  rfl

/-- **The overlap of the compressed pair is `b^* (⊗ r_{c_i}) a`.** -/
theorem overlapValue_compressedRaw (laws : CornerLaws D conj) (cz : ℕ → Fin S'.types)
    (raw : RawProductPair S spinors.size) (valid : OverlapValid spinors raw)
    (hbase : ∀ (p : ℕ) (hp : p < raw.1.length), D.base (cz p) = raw.1[p]) :
    overlapValue (compressedSpinors D conj spinors) conj (compressedRaw D conj spinors cz raw) =
      ∑ x : Assignment raw.1, ∑ x' : Assignment raw.1, conj (productValue spinors raw.2.2 x) *
        projEntry (D := D) (conj := conj) cz x x' * productValue spinors raw.2.1 x' := by
  unfold overlapValue
  simp only [compressedRaw, productValue_compressed D conj spinors cz _
    (compat_of_fit cz hbase _ valid.1.1), productValue_compressed D conj spinors cz _
    (compat_of_fit cz hbase _ valid.2.1)]
  exact compressed_overlap laws spinors raw.2.1 raw.2.2 valid.1 valid.2 cz (by simp)
    (compressedRaw_hcz cz hbase)

/-- **The compressed pair is a valid overlap input.** -/
theorem compressedRaw_valid (cz : ℕ → Fin S'.types) (raw : RawProductPair S spinors.size)
    (valid : OverlapValid spinors raw) :
    OverlapValid (compressedSpinors D conj spinors) (compressedRaw D conj spinors cz raw) := by
  have key : ∀ bl : List (Block spinors.size), BlocksCover spinors raw.1 bl →
      BlocksCover (compressedSpinors D conj spinors) (List.ofFn fun i : Fin raw.1.length => cz i)
        (bl.map (cBlock D conj spinors cz)) := by
    intro bl cover
    refine ⟨⟨by rw [positions_cBlock]; exact cover.1.1, ?_⟩, fun p => ?_⟩
    · intro block hblock
      obtain ⟨β, hβ, rfl⟩ := List.mem_map.mp hblock
      have hfit := cover.1.2 β hβ
      have hlen : β.2.length = (spinors.sites β.1).length := by simpa using congrArg List.length hfit
      have hlt : ∀ q ∈ β.2, q < raw.1.length := fun q hq =>
        (cover.2 q).mp (List.mem_flatMap.mpr ⟨β, hβ, hq⟩)
      change β.2.map (fun p => (List.ofFn fun i : Fin raw.1.length => cz i)[p]?) =
        (List.ofFn ((cEnum spinors).symm (cEnum spinors ⟨β.1, fun j => cz (β.2.getD j 0)⟩)).2).map some
      rw [Equiv.symm_apply_apply]
      apply List.ext_getElem
      · simp [hlen]
      · intro j h1 h2
        have hj : j < β.2.length := by simpa using h1
        simp only [List.getElem_map, List.getElem_ofFn, List.getElem?_ofFn]
        have hq := hlt _ (List.getElem_mem hj)
        simp [hq, List.getElem?_eq_getElem hj]
    · rw [positions_cBlock, cover.2 p]
      simp
  exact ⟨key _ valid.1, key _ valid.2⟩

/-- **Corners resolving every site type**: for each type `t`, corners `c_{t,d}` over `t` whose
projections `r_{c_{t,d}} = V V^*` sum to the identity of `S_t`. -/
structure CornerResolution (D : CornerData L S S') (conj : L.K →+* L.K) where
  m : Fin S.types → ℕ
  corner : (t : Fin S.types) → Fin (m t) → Fin S'.types
  base_corner : ∀ t d, D.base (corner t d) = t
  complete : ∀ t (s s' : ℕ), s < S.spin t → s' < S.spin t →
    ∑ d, ∑ a ∈ Finset.range (S'.spin (corner t d)),
      Vn D (corner t d) s a * conj (Vn D (corner t d) s' a) = if s = s' then 1 else 0

/-- The corner over each position of a word for a choice of terms `z`. -/
def czOf (R : CornerResolution D conj) {word : List (Fin S.types)} (c0 : Fin S'.types)
    (z : (i : Fin word.length) → Fin (R.m word[i])) (p : ℕ) : Fin S'.types :=
  if h : p < word.length then R.corner word[p] (z ⟨p, h⟩) else c0

/-- The corner site chosen at position `p` lies over the site of the word at `p`. -/
theorem czOf_base (R : CornerResolution D conj) {word : List (Fin S.types)} (c0 : Fin S'.types)
    (z : (i : Fin word.length) → Fin (R.m word[i])) (p : ℕ) (hp : p < word.length) :
    D.base (czOf R c0 z p) = word[p] := by
  simp [czOf, hp, R.base_corner]

/-- **The terms of the resolutions sum to the identity**: `∑_z ⊗_i r_{z_i} = 1`. -/
theorem sum_projEntry (R : CornerResolution D conj) {word : List (Fin S.types)} (c0 : Fin S'.types)
    (x x' : Assignment word) :
    ∑ z : (i : Fin word.length) → Fin (R.m word[i]),
        projEntry (D := D) (conj := conj) (czOf R c0 z) x x' = if x = x' then 1 else 0 := by
  classical
  unfold projEntry
  have hz : ∀ (z : (i : Fin word.length) → Fin (R.m word[i])) (i : Fin word.length),
      czOf R c0 z i = R.corner word[i] (z i) := by
    intro z i; simp [czOf, i.isLt]
  simp only [hz]
  rw [← Fintype.prod_sum (fun (i : Fin word.length) (d : Fin (R.m word[i])) =>
    ∑ a ∈ Finset.range (S'.spin (R.corner word[i] d)),
      Vn D (R.corner word[i] d) (letterAt x i) a * conj (Vn D (R.corner word[i] d) (letterAt x' i) a))]
  have hi : ∀ i : Fin word.length, (∑ d : Fin (R.m word[i]),
      ∑ a ∈ Finset.range (S'.spin (R.corner word[i] d)),
        Vn D (R.corner word[i] d) (letterAt x i) a * conj (Vn D (R.corner word[i] d) (letterAt x' i) a)) =
      if x i = x' i then 1 else 0 := by
    intro i
    rw [R.complete word[i] _ _ (by simp [letterAt, i.isLt]) (by simp [letterAt, i.isLt])]
    simp [letterAt, i.isLt, Fin.val_inj]
  simp only [hi, Finset.prod_boole]
  congr 1
  apply propext
  constructor
  · intro h; funext i; exact h i (Finset.mem_univ i)
  · rintro rfl i _; rfl

/-- **The expansion of Theorem 15.22**: the overlap is the sum over the terms of the resolutions of the
overlaps of the compressed pairs. -/
theorem overlap_eq_sum (laws : CornerLaws D conj) (R : CornerResolution D conj) (c0 : Fin S'.types)
    (raw : RawProductPair S spinors.size) (valid : OverlapValid spinors raw) :
    overlapValue spinors conj raw =
      ∑ z : (i : Fin raw.1.length) → Fin (R.m raw.1[i]),
        overlapValue (compressedSpinors D conj spinors) conj
          (compressedRaw D conj spinors (czOf R c0 z) raw) := by
  classical
  simp only [fun z => overlapValue_compressedRaw laws (czOf R c0 z) raw valid (czOf_base R c0 z)]
  rw [Finset.sum_comm]
  unfold overlapValue
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  rw [Finset.sum_eq_single x]
  · rw [sum_projEntry R c0 x x]; simp
  · intro x' _ hne
    rw [sum_projEntry R c0 x x']
    simp [Ne.symm hne]
  · intro h; exact absurd (Finset.mem_univ _) h

end Compress

end SymPlGH.Evaluation.Odd.Overlap
