module

public import SymPlGH.Evaluation.Odd.Overlap.Programs.CapIdentities

/-!
# The supports of the cap order

Theorem 15.22 (at `j=0` the support is the conjunction of bounded nonzero-block
relations, and at the end one has a witness for `supp f`) and Lemmas 12.7 and 12.8 (cap rule).

For a valid input with product states `a, b`, the squared norm `N_j = Σ_{X,Y} |u_j(X,Y)|²` of the
partial overlap (`normSq`) decides the support of the cap order:
* `N_j ≠ 0` exactly when some `u_j(X, Y) ≠ 0` (`normSq_ne_zero_iff`);
* `N_{j+1} ≠ 0` implies `N_j ≠ 0` (`normSq_of_succ`): the supports decrease;
* `N_n ≠ 0` exactly when the overlap is not zero (`normSq_full_ne_zero_iff`);
* `N_0 ≠ 0` exactly when both product states are nonzero (`normSq_zero_ne_zero_iff`), and a product
  state of a covering block list is nonzero exactly when every block has a nonzero coordinate at
  valid letters (`exists_productValueL_ne_zero_iff`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Tests

open Twist Koszul CapBlocks
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable {L : ExactFieldPresentation} {S : SiteAlphabet}

/-- The squared norm of the partial overlap at the cut `j`. -/
def normSq (spinors : SpinorList L S) (conj : L.K →+* L.K) (raw : RawProductPair S spinors.size) (j : ℕ) :
    L.K :=
  ∑ X ∈ Factor.validLists (raw.1.drop j), ∑ Y ∈ Factor.validLists (raw.1.drop j),
    normU spinors conj raw j X Y * conj (normU spinors conj raw j X Y)

variable (spinors : SpinorList L S) {conj : L.K →+* L.K}
  (hconj : ∀ z, L.complexEmbedding (conj z) = starRingEnd ℂ (L.complexEmbedding z))
include hconj

/-- A sum of squared moduli is nonzero exactly when some term is nonzero. -/
theorem sum_mul_conj_ne_zero_iff {ρ : Type} (R : Finset ρ) (u : ρ → L.K) :
    ∑ r ∈ R, u r * conj (u r) ≠ 0 ↔ ∃ r ∈ R, u r ≠ 0 := by
  rw [Ne, sum_mul_conj_eq_zero_iff (emb := L.complexEmbedding) hconj L.complexEmbedding.injective]
  push Not
  rfl

/-- A double sum of squared moduli is nonzero exactly when some term is nonzero. -/
theorem sum_sum_mul_conj_ne_zero_iff {ρ ρ' : Type} (R : Finset ρ) (R' : Finset ρ') (u : ρ → ρ' → L.K) :
    ∑ r ∈ R, ∑ r' ∈ R', u r r' * conj (u r r') ≠ 0 ↔ ∃ r ∈ R, ∃ r' ∈ R', u r r' ≠ 0 := by
  rw [← Finset.sum_product', sum_mul_conj_ne_zero_iff hconj (R ×ˢ R') (fun p => u p.1 p.2)]
  simp [Finset.mem_product, and_assoc]

/-- `N_j ≠ 0` exactly when some partial overlap is not zero. -/
theorem normSq_ne_zero_iff (raw : RawProductPair S spinors.size) (j : ℕ) :
    normSq spinors conj raw j ≠ 0 ↔ ∃ X ∈ Factor.validLists (raw.1.drop j),
      ∃ Y ∈ Factor.validLists (raw.1.drop j), normU spinors conj raw j X Y ≠ 0 :=
  sum_sum_mul_conj_ne_zero_iff hconj _ _ _

/-- **The supports decrease**: `N_{j+1} ≠ 0` implies `N_j ≠ 0`. -/
theorem normSq_of_succ (raw : RawProductPair S spinors.size) {j : ℕ} (hj : j < raw.1.length)
    (h : normSq spinors conj raw (j + 1) ≠ 0) : normSq spinors conj raw j ≠ 0 := by
  rw [normSq_ne_zero_iff spinors hconj] at h ⊢
  obtain ⟨X, hX, Y, hY, hu⟩ := h
  rw [normU_succ spinors conj raw hj] at hu
  obtain ⟨e, he, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
  refine ⟨e :: X, ?_, e :: Y, ?_, hne⟩
  · rw [List.drop_eq_getElem_cons hj]
    exact Finset.mem_image.mpr ⟨(e, X), Finset.mem_product.mpr ⟨he, hX⟩, rfl⟩
  · rw [List.drop_eq_getElem_cons hj]
    exact Finset.mem_image.mpr ⟨(e, Y), Finset.mem_product.mpr ⟨he, hY⟩, rfl⟩

/-- **The last support is the support of the overlap.** -/
theorem normSq_full_ne_zero_iff (raw : RawProductPair S spinors.size) :
    normSq spinors conj raw raw.1.length ≠ 0 ↔ overlapValue spinors conj raw ≠ 0 := by
  rw [normSq_ne_zero_iff spinors hconj, List.drop_length, validLists_nil]
  simp [normU_full]

/-- **The first support**: both product states are nonzero. -/
theorem normSq_zero_ne_zero_iff (raw : RawProductPair S spinors.size) :
    normSq spinors conj raw 0 ≠ 0 ↔
      (∃ X ∈ Factor.validLists raw.1, productValueL spinors raw.1 raw.2.1 X ≠ 0) ∧
        ∃ Y ∈ Factor.validLists raw.1, productValueL spinors raw.1 raw.2.2 Y ≠ 0 := by
  rw [normSq_ne_zero_iff spinors hconj, List.drop_zero]
  simp only [normU_zero, ne_eq, mul_eq_zero, map_eq_zero, not_or]
  constructor
  · rintro ⟨X, hX, Y, hY, h1, h2⟩
    exact ⟨⟨X, hX, h2⟩, Y, hY, h1⟩
  · rintro ⟨⟨X, hX, h2⟩, Y, hY, h1⟩
    exact ⟨X, hX, Y, hY, h1, h2⟩

omit hconj

/-! ### Product states over covering blocks -/

/-- The letters `X` overwritten at the positions `ps` by `ℓ`. -/
def overwrite (X ps ℓ : List ℕ) : List ℕ :=
  (List.range X.length).map fun p => if p ∈ ps then ℓ.getD (ps.idxOf p) 0 else X.getD p 0

/-- Overwriting does not change the length. -/
theorem length_overwrite (X ps ℓ : List ℕ) : (overwrite X ps ℓ).length = X.length := by
  simp [overwrite]

/-- Entry formula for overwriting positions `ps` of `X` with the list `ℓ`. -/
theorem getD_overwrite (X ps ℓ : List ℕ) {p : ℕ} (hp : p < X.length) :
    (overwrite X ps ℓ).getD p 0 = if p ∈ ps then ℓ.getD (ps.idxOf p) 0 else X.getD p 0 := by
  simp [overwrite, List.getD_eq_getElem?_getD, hp]

/-- Reading the overwritten positions recovers `ℓ`, for distinct in-range positions and matching
    length. -/
theorem map_overwrite_self (X ps ℓ : List ℕ) (nd : ps.Nodup) (hlt : ∀ p ∈ ps, p < X.length)
    (hl : ℓ.length = ps.length) : ps.map (fun p => (overwrite X ps ℓ).getD p 0) = ℓ := by
  apply List.ext_getElem (by simp [hl])
  intro i h1 h2
  simp only [List.getElem_map]
  have hi : i < ps.length := by simpa using h1
  rw [getD_overwrite X ps ℓ (hlt _ (List.getElem_mem hi)), ite_eq_left (List.getElem_mem hi),
    nd.idxOf_getElem i hi, List.getD_eq_getElem _ _ h2]

/-- Positions disjoint from the overwritten ones keep their values. -/
theorem map_overwrite_disjoint (X ps ℓ qs : List ℕ) (hlt : ∀ q ∈ qs, q < X.length)
    (disj : ∀ q ∈ qs, q ∉ ps) : qs.map (fun p => (overwrite X ps ℓ).getD p 0) = qs.map (fun p => X.getD p 0) := by
  refine List.map_congr_left fun q hq => ?_
  rw [getD_overwrite X ps ℓ (hlt q hq), ite_eq_right (disj q hq)]

/-- Positions fitting a list of sites have matching length and read those sites. -/
theorem fit_get {w : List (Fin S.types)} {ps : List ℕ} {ts : List (Fin S.types)}
    (hfit : ps.map (fun p => w[p]?) = ts.map some) :
    ∃ hlen : ps.length = ts.length, ∀ (i : ℕ) (hi : i < ps.length), ∃ hp : ps[i] < w.length,
      w[ps[i]] = ts[i]'(lt_of_lt_of_eq hi hlen) := by
  have hlen : ps.length = ts.length := by simpa using congrArg List.length hfit
  refine ⟨hlen, fun i hi => ?_⟩
  have h := congrArg (fun l => l[i]?) hfit
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem (lt_of_lt_of_eq hi hlen), Option.map_some] at h
  have h' : w[ps[i]]? = some ts[i] := Option.some.inj h
  have hp : ps[i] < w.length := by
    by_contra hp
    rw [List.getElem?_eq_none (by omega)] at h'
    simp at h'
  exact ⟨hp, by rw [List.getElem?_eq_getElem hp] at h'; exact Option.some.inj h'⟩

/-- The letters of a fitting block read from valid letters of the word are valid letters of its
sites. -/
theorem block_letters_mem {w : List (Fin S.types)} {ps : List ℕ} {ts : List (Fin S.types)}
    (hfit : ps.map (fun p => w[p]?) = ts.map some) {X : List ℕ} (hX : X ∈ Factor.validLists w) :
    ps.map (fun p => X.getD p 0) ∈ Factor.validLists ts := by
  obtain ⟨hlen, hget⟩ := fit_get hfit
  have mX := (Factor.mem_validLists w X).mp hX
  rw [Factor.mem_validLists]
  refine ⟨by simp [hlen], fun i hi ht => ?_⟩
  have hi' : i < ps.length := by simpa using hi
  obtain ⟨hp, he⟩ := hget i hi'
  simp only [List.getElem_map]
  have hpX : ps[i] < X.length := by rw [mX.1]; exact hp
  rw [List.getD_eq_getElem _ _ hpX, ← he]
  exact mX.2 _ hpX hp

/-- For blocks with distinct positions that fit the word and each have a live valid list, there are
    letters realising all blocks at once. -/
theorem exists_letters_aux (bl : List (Block spinors.size)) {w : List (Fin S.types)}
    (nd : (positions bl).Nodup) (fit : ∀ β ∈ bl, β.2.map (fun p => w[p]?) = (spinors.sites β.1).map some)
    (live : ∀ β ∈ bl, ∃ ℓ ∈ Factor.validLists (spinors.sites β.1), spinors.coeff β.1 ℓ ≠ 0) :
    ∃ X : List ℕ, X.length = w.length ∧
      (∀ p ∈ positions bl, ∃ hp : p < w.length, X.getD p 0 < S.spin w[p]) ∧
      ∀ β ∈ bl, spinors.coeff β.1 (β.2.map fun p => X.getD p 0) ≠ 0 := by
  induction bl with
  | nil => exact ⟨List.replicate w.length 0, by simp, by simp [positions], by simp⟩
  | cons β bl ih =>
    have hpos : positions (β :: bl) = β.2 ++ positions bl := by simp [positions]
    rw [hpos] at nd
    have nd2 := List.nodup_append.mp nd
    obtain ⟨X, hXl, hXv, hXc⟩ := ih nd2.2.1 (fun β' h => fit β' (List.mem_cons_of_mem _ h))
      (fun β' h => live β' (List.mem_cons_of_mem _ h))
    obtain ⟨ℓ, hℓ, hc⟩ := live β List.mem_cons_self
    obtain ⟨hlen, hget⟩ := fit_get (fit β List.mem_cons_self)
    have mℓ := (Factor.mem_validLists _ ℓ).mp hℓ
    have hlt : ∀ p ∈ β.2, p < X.length := by
      intro p hp
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
      rw [hXl]; exact (hget i hi).1
    have disj : ∀ q ∈ positions bl, q ∉ β.2 := fun q hq hq' => nd2.2.2 q hq' q hq rfl
    refine ⟨overwrite X β.2 ℓ, by rw [length_overwrite, hXl], ?_, ?_⟩
    · intro p hp
      rw [hpos] at hp
      rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
        obtain ⟨hp', he⟩ := hget i hi
        refine ⟨hp', ?_⟩
        rw [getD_overwrite X β.2 ℓ (hlt _ hp), ite_eq_left hp, nd2.1.idxOf_getElem i hi, he]
        have hiℓ : i < ℓ.length := by rw [mℓ.1, ← hlen]; exact hi
        rw [List.getD_eq_getElem _ _ hiℓ]
        exact mℓ.2 i hiℓ _
      · obtain ⟨hp', hv⟩ := hXv p hp
        refine ⟨hp', ?_⟩
        rw [getD_overwrite X β.2 ℓ (by rw [hXl]; exact hp'), ite_eq_right (disj p hp)]
        exact hv
    · intro β' hβ'
      rcases List.mem_cons.mp hβ' with rfl | hβ'
      · rw [map_overwrite_self X _ ℓ nd2.1 hlt (by rw [mℓ.1, hlen])]
        exact hc
      · have hsub : ∀ q ∈ β'.2, q ∈ positions bl := fun q hq => List.mem_flatMap.mpr ⟨β', hβ', hq⟩
        rw [map_overwrite_disjoint X β.2 ℓ β'.2 (fun q hq => by
          rw [hXl]; exact (hXv q (hsub q hq)).1) (fun q hq => disj q (hsub q hq))]
        exact hXc β' hβ'

/-- **A product state of covering blocks is nonzero exactly when every block has a nonzero
coordinate.** -/
theorem exists_productValueL_ne_zero_iff {w : List (Fin S.types)} {bl : List (Block spinors.size)}
    (cover : BlocksCover spinors w bl) :
    (∃ X ∈ Factor.validLists w, productValueL spinors w bl X ≠ 0) ↔
      ∀ β ∈ bl, ∃ ℓ ∈ Factor.validLists (spinors.sites β.1), spinors.coeff β.1 ℓ ≠ 0 := by
  constructor
  · rintro ⟨X, hX, h⟩ β hβ
    refine ⟨_, block_letters_mem (cover.1.2 β hβ) hX, fun h0 => h ?_⟩
    unfold productValueL
    rw [List.prod_eq_zero (List.mem_map.mpr ⟨β, hβ, h0⟩), mul_zero]
  · intro live
    obtain ⟨X, hXl, hXv, hXc⟩ := exists_letters_aux spinors bl cover.1.1 cover.1.2 live
    refine ⟨X, ?_, ?_⟩
    · rw [Factor.mem_validLists]
      refine ⟨hXl, fun p hp ht => ?_⟩
      obtain ⟨_, hv⟩ := hXv p ((cover.2 p).mpr ht)
      rw [← List.getD_eq_getElem _ 0 hp]
      exact hv
    · unfold productValueL
      refine mul_ne_zero (by unfold signOf; split_ifs <;> simp) ?_
      refine List.prod_ne_zero fun h0 => ?_
      obtain ⟨β, hβ, e⟩ := List.mem_map.mp h0
      exact hXc β hβ e

end Tests

end SymPlGH.Evaluation.Odd.Overlap
