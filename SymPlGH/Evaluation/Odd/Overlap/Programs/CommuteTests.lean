module

public import SymPlGH.Evaluation.Odd.Overlap.Programs.CommuteRelabel
public import SymPlGH.Evaluation.Odd.Overlap.Programs.KernelWords
public import SymPlGH.Evaluation.Odd.Overlap.Programs.WitnessPins

/-!
# The tests commute with the compression

See Section 15.

**Theorem** (`commutation : CommutationStatement`). The record of the norm test at labels `z` is the
norm test of the compressed pair at `z`; the record of the kernel test at labels `z, z′` with the same
corner at `j` is the kernel test of the two compressed pairs. Every position of a test word copies a
position of the input and carries its label, so its corner is the corner of that position
(`cornerAt_placeN`, `cornerAt_placeK_left`, `cornerAt_placeK_right`); the compressed test word is the
test word of the compressed word (`normWord_compress`, `kernWord_compress`), and every compressed
placed twisted block is the placed twist of the compressed block (`sameBlock_placed`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Tests

open Twist Resolved Compress
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

/-! ### Blocks -/

section Blocks

variable {L₀ L : ExactFieldPresentation} {S S' : SiteAlphabet} {D : Corner.CornerData L S S'}
  {conj : L.K →+* L.K}

/-- **A compressed placed twisted block is the placed twist of the compressed block.** -/
theorem sameBlock_placed (laws : Corner.CornerLaws D conj) (spinors : SpinorList L₀ S) (ι : L₀.K →+* L.K)
    (τ : ℕ → Bool) (f : ℕ → ℕ) (cz' cz : ℕ → Fin S'.types) (β : Block spinors.size)
    (hlen : β.2.length = (spinors.sites β.1).length) (hcz : ∀ p ∈ β.2, cz' (f p) = cz p) :
    SameBlock (compressedSpinors D conj ((twistSpinors spinors).map ι))
      (twistSpinors (compressedSpinors D conj (spinors.map ι)))
      (cBlock D conj ((twistSpinors spinors).map ι) cz' (placeBlock spinors τ f β))
      (placeBlock (compressedSpinors D conj (spinors.map ι)) τ f (cBlock D conj (spinors.map ι) cz β)) := by
  refine ⟨rfl, fun ℓ' => ?_⟩
  have hζ : (fun i : Fin (((twistSpinors spinors).map ι).sites (tIdx spinors β.1 fun i => τ (β.2.getD i 0))).length =>
      cz' ((β.2.map f).getD i 0)) = fun i => cz (β.2.getD i.val 0) := by
    funext i
    have hi : i.val < β.2.length := by
      have := i.isLt
      have e : ((twistSpinors spinors).sites (tIdx spinors β.1 fun i => τ (β.2.getD i 0))).length =
          (spinors.sites β.1).length := by rw [sites_tIdx]
      change i.val < ((twistSpinors spinors).sites (tIdx spinors β.1 fun i => τ (β.2.getD i 0))).length at this
      omega
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ hi, List.getElem_map]
    exact hcz _ (List.getElem_mem hi)
  change (compressedSpinors D conj ((twistSpinors spinors).map ι)).coeff
      (cEnum ((twistSpinors spinors).map ι) ⟨tIdx spinors β.1 (fun i => τ (β.2.getD i 0)),
        fun i => cz' ((β.2.map f).getD i 0)⟩) ℓ' = _
  rw [hζ]
  exact coeff_compress_twist laws spinors ι β.1 (fun n => cz (β.2.getD n 0)) (fun n => τ (β.2.getD n 0)) ℓ'

/-- A pointwise relation between two pairs of lists holds for their concatenations. -/
theorem forall₂_append {α β : Type} {R : α → β → Prop} {l₁ l₁' : List α} {l₂ l₂' : List β}
    (h : List.Forall₂ R l₁ l₂) (h' : List.Forall₂ R l₁' l₂') : List.Forall₂ R (l₁ ++ l₁') (l₂ ++ l₂') := by
  induction h with
  | nil => simpa using h'
  | cons hab _ ih => exact List.Forall₂.cons hab ih

/-- A placed block list, compressed, against the compressed list, placed. -/
theorem sameBlocks_placed (laws : Corner.CornerLaws D conj) (spinors : SpinorList L₀ S) (ι : L₀.K →+* L.K)
    (τ : ℕ → Bool) (f : ℕ → ℕ) (cz' cz : ℕ → Fin S'.types) (bl : List (Block spinors.size))
    (hlen : ∀ β ∈ bl, β.2.length = (spinors.sites β.1).length) (hcz : ∀ β ∈ bl, ∀ p ∈ β.2, cz' (f p) = cz p) :
    List.Forall₂ (SameBlock (compressedSpinors D conj ((twistSpinors spinors).map ι))
        (twistSpinors (compressedSpinors D conj (spinors.map ι))))
      ((bl.map (placeBlock spinors τ f)).map (cBlock D conj ((twistSpinors spinors).map ι) cz'))
      ((bl.map (cBlock D conj (spinors.map ι) cz)).map (placeBlock (compressedSpinors D conj (spinors.map ι)) τ f)) := by
  induction bl with
  | nil => exact List.Forall₂.nil
  | cons β bl ih =>
    exact List.Forall₂.cons (sameBlock_placed laws spinors ι τ f cz' cz β (hlen β List.mem_cons_self)
      (hcz β List.mem_cons_self)) (ih (fun β' h => hlen β' (List.mem_cons_of_mem _ h))
        (fun β' h => hcz β' (List.mem_cons_of_mem _ h)))

end Blocks

/-! ### Positions of the test words -/

/-- Recovering the original position from a placed position returns it. -/
theorem origN_placeN {j n cA cB p : ℕ} (hj : j ≤ n) (hA : cA < 2) (hB : cB < 2) (hp : p < n) :
    origN j n (placeN j n cA cB p) = p := by
  unfold origN placeN
  interval_cases cA <;> interval_cases cB <;> split_ifs <;> omega

/-- Every position below `2n` is a placed position. -/
theorem placeN_onto {j n q : ℕ} (hj : j ≤ n) (hq : q < 2 * n) :
    ∃ cA cB p, cA < 2 ∧ cB < 2 ∧ p < n ∧ placeN j n cA cB p = q := by
  unfold placeN
  by_cases h1 : q < j
  · exact ⟨0, 0, q, by omega, by omega, by omega, by simp [h1]⟩
  by_cases h2 : q < 2 * j
  · exact ⟨1, 0, q - j, by omega, by omega, by omega, by simp [show q - j < j by omega]; omega⟩
  by_cases h3 : q < n + j
  · exact ⟨0, 0, q - j, by omega, by omega, by omega, by simp [show ¬ q - j < j by omega]; omega⟩
  · exact ⟨0, 1, q - n, by omega, by omega, by omega, by simp [show ¬ q - n < j by omega]; omega⟩

/-- Recovering the original position and copy from a four-copy placed position returns them, with
    the copy depending on the position relative to `j`. -/
theorem origK_placeK {j n cA cJ cC p : ℕ} (hj : j < n) (hA : cA < 4) (hJ : cJ < 4) (hC : cC < 4)
    (hp : p < n) :
    origK j n (placeK j n cA cJ cC p) = (p, if p < j then cA else if p = j then cJ else cC) := by
  have m1 := Nat.mul_le_mul_right j (show cA ≤ 3 by omega)
  have m2 := Nat.mul_le_mul_right (n - j - 1) (show cC ≤ 3 by omega)
  unfold origK placeK
  by_cases h1 : p < j
  · have hj0 : 0 < j := by omega
    have e : cA * j + p = p + cA * j := by ring
    simp only [h1, ↓reduceIte, show cA * j + p < 4 * j by omega]
    rw [e, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h1, Nat.add_mul_div_right _ _ hj0, Nat.div_eq_of_lt h1,
      zero_add]
  · by_cases h2 : p = j
    · subst h2
      simp only [lt_irrefl, ↓reduceIte, show ¬ 4 * p + cJ < 4 * p by omega, show 4 * p + cJ < 4 * p + 4 by omega]
      congr 1; omega
    · have hk : 0 < n - j - 1 := by omega
      have e : 4 * j + 4 + cC * (n - j - 1) + (p - j - 1) - 4 * j - 4 = (p - j - 1) + cC * (n - j - 1) := by omega
      simp only [h1, h2, ↓reduceIte, show ¬ 4 * j + 4 + cC * (n - j - 1) + (p - j - 1) < 4 * j by omega,
        show ¬ 4 * j + 4 + cC * (n - j - 1) + (p - j - 1) < 4 * j + 4 by omega]
      rw [e, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega), Nat.add_mul_div_right _ _ hk,
        Nat.div_eq_of_lt (by omega), zero_add]
      congr 1; omega

section Corners

variable {L : ExactFieldPresentation} {S : SiteAlphabet} {conj : L.K →+* L.K}
  {C : ActualCollection L S conj} {m : Fin S.types → ℕ}
  {r : (t : Fin S.types) → Fin (m t) → SiteTensor L S [] [t]}
  (K : ResCorners.Corners C m r) (spinors : SpinorList L S) (c0 : Fin K.S'.types)
  (x : OverlapInstance (spinors.map K.ι))

/-- **The corner at a position of the norm test word** is the corner of the position it copies. -/
theorem cornerAt_placeN {j : ℕ} (hj : j ≤ x.val.1.length) {cA cB : ℕ} (hA : cA < 2) (hB : cB < 2) {p : ℕ}
    (hp : p < x.val.1.length) (z : Fin x.val.1.length → Fin (labelCount m)) :
    cornerAt K (normRaw spinors x.val j).1 c0 (normLabels j z (normRaw spinors x.val j).1.length)
        (placeN j x.val.1.length cA cB p) = cornerAt K x.val.1 c0 z p := by
  have hlenW : (normRaw spinors x.val j).1.length = 2 * x.val.1.length := length_normWord x.val.1 hj
  have hq : placeN j x.val.1.length cA cB p < (normRaw spinors x.val j).1.length := by
    rw [hlenW]; unfold placeN; split_ifs <;> interval_cases cA <;> interval_cases cB <;> omega
  have hget : (normRaw spinors x.val j).1[placeN j x.val.1.length cA cB p] = x.val.1[p] := by
    have e : (normRaw spinors x.val j).1[placeN j x.val.1.length cA cB p]? = x.val.1[p]? :=
      normWord_get x.val.1 hj cA cB hA hB p hp
    rw [List.getElem?_eq_getElem hq, List.getElem?_eq_getElem hp] at e
    exact Option.some.inj e
  rw [cornerAt_of_get K c0 _ _ _ hq _ hget, cornerAt_of_get K c0 _ z p hp _ rfl]
  have hl : normLabels j z (normRaw spinors x.val j).1.length ⟨_, hq⟩ = z ⟨p, hp⟩ := by
    unfold normLabels
    simp only [origN_placeN hj hA hB hp, hp, ↓reduceDIte]
  rw [hl]

/-- **The corner at a position of the kernel test word** is the corner of the position it copies, for
the labels of its copy. -/
theorem cornerAt_placeK {j : ℕ} (hj : j < x.val.1.length) {cA cJ cC : ℕ} (hA : cA < 4) (hJ : cJ < 4)
    (hC : cC < 4) {p : ℕ} (hp : p < x.val.1.length) (z z' : Fin x.val.1.length → Fin (labelCount m)) :
    cornerAt K (kernRaw spinors x.val x.val j).1 c0 (kernLabels j z z' (kernRaw spinors x.val x.val j).1.length)
        (placeK j x.val.1.length cA cJ cC p) =
      cornerAt K x.val.1 c0 (if p = j ∨ (if p < j then cA else if p = j then cJ else cC) < 2 then z else z') p := by
  have hlenW : (kernRaw spinors x.val x.val j).1.length = 4 * x.val.1.length := length_kernWord x.val.1 hj
  have hq : placeK j x.val.1.length cA cJ cC p < (kernRaw spinors x.val x.val j).1.length := by
    have m1 := Nat.mul_le_mul_right j (show cA ≤ 3 by omega)
    have m2 := Nat.mul_le_mul_right (x.val.1.length - j - 1) (show cC ≤ 3 by omega)
    rw [hlenW]; unfold placeK; split_ifs <;> omega
  have hget : (kernRaw spinors x.val x.val j).1[placeK j x.val.1.length cA cJ cC p] = x.val.1[p] := by
    have e : (kernRaw spinors x.val x.val j).1[placeK j x.val.1.length cA cJ cC p]? = x.val.1[p]? :=
      kernWord_get x.val.1 hj cA cJ cC hA hJ hC p hp
    rw [List.getElem?_eq_getElem hq, List.getElem?_eq_getElem hp] at e
    exact Option.some.inj e
  rw [cornerAt_of_get K c0 _ _ _ hq _ hget, cornerAt_of_get K c0 _ _ p hp _ rfl]
  have hl : kernLabels j z z' (kernRaw spinors x.val x.val j).1.length ⟨_, hq⟩ =
      (if p = j ∨ (if p < j then cA else if p = j then cJ else cC) < 2 then z else z') ⟨p, hp⟩ := by
    unfold kernLabels
    simp only [origK_placeK hj hA hJ hC hp, hp, ↓reduceDIte]
    split_ifs <;> rfl
  rw [hl]

end Corners

/-- Every position below `4n` is a four-copy placed position. -/
theorem placeK_onto' {j n : ℕ} (hj : j < n) {q : ℕ} (hq : q < 4 * n) :
    ∃ cA cJ cC p, cA < 4 ∧ cJ < 4 ∧ cC < 4 ∧ p < n ∧ placeK j n cA cJ cC p = q := by
  rcases placeK_onto hj q hq with h | h | h
  · exact ⟨q / j, 0, 0, q % j, h.2.1, by decide, by decide, h.2.2.2.1, h.2.2.1⟩
  · exact ⟨0, q - 4 * j, 0, j, by decide, by omega, by decide, hj, h.2.2 0 0⟩
  · exact ⟨0, 0, _, _, by decide, by decide, h.2.1, h.2.2.1, h.2.2.2 0 0⟩

section Words

variable {L : ExactFieldPresentation} {S : SiteAlphabet} {conj : L.K →+* L.K}
  {C : ActualCollection L S conj} {m : Fin S.types → ℕ}
  {r : (t : Fin S.types) → Fin (m t) → SiteTensor L S [] [t]}
  (K : ResCorners.Corners C m r) (spinors : SpinorList L S) (c0 : Fin K.S'.types)
  (x : OverlapInstance (spinors.map K.ι))

/-- **The compressed norm test word is the norm test word of the compressed word.** -/
theorem normWord_compress {j : ℕ} (hj : j ≤ x.val.1.length) (z : Fin x.val.1.length → Fin (labelCount m)) :
    (List.ofFn fun i : Fin (normRaw spinors x.val j).1.length =>
        cornerAt K (normRaw spinors x.val j).1 c0 (normLabels j z (normRaw spinors x.val j).1.length) i) =
      (normRaw (compSp K spinors) (compY K spinors c0 x z) j).1 := by
  have hlenW : (normRaw spinors x.val j).1.length = 2 * x.val.1.length := length_normWord x.val.1 hj
  have hj' : j ≤ (compY K spinors c0 x z).1.length := by rw [compY_length]; exact hj
  apply List.ext_getElem
  · rw [List.length_ofFn, hlenW]
    exact ((length_normWord _ hj').trans (by rw [compY_length])).symm
  intro q h1 h2
  rw [List.length_ofFn, hlenW] at h1
  obtain ⟨cA, cB, p, hA, hB, hp, rfl⟩ := placeN_onto hj h1
  rw [List.getElem_ofFn]
  rw [cornerAt_placeN K spinors c0 x hj hA hB hp z]
  have hp' : p < (compY K spinors c0 x z).1.length := by rw [compY_length]; exact hp
  have e : (normRaw (compSp K spinors) (compY K spinors c0 x z) j).1[placeN j (compY K spinors c0 x z).1.length cA cB p]? =
      (compY K spinors c0 x z).1[p]? := normWord_get _ hj' cA cB hA hB p hp'
  rw [compY_length, List.getElem?_eq_getElem h2, List.getElem?_eq_getElem hp', compY_get] at e
  exact (Option.some.inj e).symm

/-- **The compressed kernel test word is the kernel test word of the two compressed words.** -/
theorem kernWord_compress {j : ℕ} (hj : j < x.val.1.length) (z z' : Fin x.val.1.length → Fin (labelCount m)) :
    (List.ofFn fun i : Fin (kernRaw spinors x.val x.val j).1.length =>
        cornerAt K (kernRaw spinors x.val x.val j).1 c0 (kernLabels j z z' (kernRaw spinors x.val x.val j).1.length) i) =
      (kernRaw (compSp K spinors) (compY K spinors c0 x z) (compY K spinors c0 x z') j).1 := by
  have hlenW : (kernRaw spinors x.val x.val j).1.length = 4 * x.val.1.length := length_kernWord x.val.1 hj
  have hj' : j < (compY K spinors c0 x z).1.length := by rw [compY_length]; exact hj
  have hl : (compY K spinors c0 x z').1.length = (compY K spinors c0 x z).1.length := by
    rw [compY_length, compY_length]
  apply List.ext_getElem
  · rw [List.length_ofFn, hlenW]
    show _ = (kernWord (compY K spinors c0 x z).1 (compY K spinors c0 x z').1 j).length
    simp [kernWord, compY_length]
    omega
  intro q h1 h2
  rw [List.length_ofFn, hlenW] at h1
  obtain ⟨cA, cJ, cC, p, hA, hJ, hC, hp, rfl⟩ := placeK_onto' hj h1
  rw [List.getElem_ofFn, cornerAt_placeK K spinors c0 x hj hA hJ hC hp z z']
  have hp' : p < (compY K spinors c0 x z).1.length := by rw [compY_length]; exact hp
  have e : (kernRaw (compSp K spinors) (compY K spinors c0 x z) (compY K spinors c0 x z') j).1[
      placeK j (compY K spinors c0 x z).1.length cA cJ cC p]? = _ :=
    kernWord_get_gen _ _ hj' hl cA cJ cC hA hJ hC p hp'
  rw [compY_length, List.getElem?_eq_getElem h2] at e
  have hp'' : p < (compY K spinors c0 x z').1.length := by rw [compY_length]; exact hp
  by_cases h3 : p < j
  · by_cases h4 : cA < 2
    · simp only [h3, h4, ↓reduceIte, List.getElem?_eq_getElem hp', compY_get, or_true] at e ⊢
      exact (Option.some.inj e).symm
    · simp only [h3, h4, ↓reduceIte, List.getElem?_eq_getElem hp'', compY_get, show p ≠ j by omega,
        false_or] at e ⊢
      exact (Option.some.inj e).symm
  · by_cases h5 : p = j
    · subst h5
      simp only [lt_irrefl, ↓reduceIte, List.getElem?_eq_getElem hp', compY_get, true_or] at e ⊢
      exact (Option.some.inj e).symm
    · by_cases h4 : cC < 2
      · simp only [h3, h5, h4, ↓reduceIte, List.getElem?_eq_getElem hp', compY_get, or_true] at e ⊢
        exact (Option.some.inj e).symm
      · simp only [h3, h5, h4, ↓reduceIte, List.getElem?_eq_getElem hp'', compY_get, false_or] at e ⊢
        exact (Option.some.inj e).symm

end Words

/-- **The tests commute with the compression** (for Theorem 15.22). -/
theorem commutation : CommutationStatement := by
  intro L S conj C m r K spinors c0 x
  have hlenK : ∀ β ∈ x.val.2.1, β.2.length = (spinors.sites β.1).length := fun β hβ => (fit_get (x.2.1.1.2 β hβ)).1
  have hlenB : ∀ β ∈ x.val.2.2, β.2.length = (spinors.sites β.1).length := fun β hβ => (fit_get (x.2.2.1.2 β hβ)).1
  have hltK : ∀ β ∈ x.val.2.1, ∀ p ∈ β.2, p < x.val.1.length := fun β hβ p hp =>
    (x.2.1.2 p).mp (List.mem_flatMap.mpr ⟨β, hβ, hp⟩)
  have hltB : ∀ β ∈ x.val.2.2, ∀ p ∈ β.2, p < x.val.1.length := fun β hβ p hp =>
    (x.2.2.2 p).mp (List.mem_flatMap.mpr ⟨β, hβ, hp⟩)
  constructor
  · intro j hj valid z
    show overlapValue (compressedSpinors K.data K.conjE ((twistSpinors spinors).map K.ι)) K.conjE
        (compressedRaw K.data K.conjE ((twistSpinors spinors).map K.ι)
          (cornerAt K (normRaw spinors x.val j).1 c0 (normLabels j z (normRaw spinors x.val j).1.length))
          (normRaw spinors x.val j)) = _
    refine overlapValue_sameBlocks K.conjE ?_ ?_ ?_
    · exact normWord_compress K spinors c0 x hj z
    · simp only [Compress.compressedRaw, normRaw, List.map_append, compY_length, compY_ket, compY_bra]
      exact forall₂_append
        (sameBlocks_placed K.laws spinors K.ι _ _ _ _ _ hlenK fun β hβ p hp =>
          cornerAt_placeN K spinors c0 x hj (by decide) (by decide) (hltK β hβ p hp) z)
        (sameBlocks_placed K.laws spinors K.ι _ _ _ _ _ hlenB fun β hβ p hp =>
          cornerAt_placeN K spinors c0 x hj (by decide) (by decide) (hltB β hβ p hp) z)
    · simp only [Compress.compressedRaw, normRaw, List.map_append, compY_length, compY_ket, compY_bra]
      exact forall₂_append
        (sameBlocks_placed K.laws spinors K.ι _ _ _ _ _ hlenK fun β hβ p hp =>
          cornerAt_placeN K spinors c0 x hj (by decide) (by decide) (hltK β hβ p hp) z)
        (sameBlocks_placed K.laws spinors K.ι _ _ _ _ _ hlenB fun β hβ p hp =>
          cornerAt_placeN K spinors c0 x hj (by decide) (by decide) (hltB β hβ p hp) z)
  · intro j hj valid z z' hzz
    have left : ∀ (cA cJ cC : ℕ), cA < 2 → cJ < 4 → cC < 2 → ∀ p, p < x.val.1.length →
        cornerAt K (kernRaw spinors x.val x.val j).1 c0
          (kernLabels j z z' (kernRaw spinors x.val x.val j).1.length) (placeK j x.val.1.length cA cJ cC p) =
        cornerAt K x.val.1 c0 z p := by
      intro cA cJ cC hA hJ hC p hp
      rw [cornerAt_placeK K spinors c0 x hj (by omega) hJ (by omega) hp z z']
      have hc : p = j ∨ (if p < j then cA else if p = j then cJ else cC) < 2 := by
        by_cases h1 : p < j
        · right; simp [h1, hA]
        · by_cases h2 : p = j
          · left; exact h2
          · right; simp [h1, h2, hC]
      rw [ite_eq_left hc]
    have right : ∀ (cA cJ cC : ℕ), 2 ≤ cA → cA < 4 → cJ < 4 → 2 ≤ cC → cC < 4 → ∀ p, p < x.val.1.length →
        cornerAt K (kernRaw spinors x.val x.val j).1 c0
          (kernLabels j z z' (kernRaw spinors x.val x.val j).1.length) (placeK j x.val.1.length cA cJ cC p) =
        cornerAt K x.val.1 c0 z' p := by
      intro cA cJ cC hA hA' hJ hC hC' p hp
      rw [cornerAt_placeK K spinors c0 x hj hA' hJ hC' hp z z']
      by_cases h2 : p = j
      · subst h2; rw [ite_eq_left (Or.inl rfl)]; exact hzz
      · have hc : ¬ (p = j ∨ (if p < j then cA else if p = j then cJ else cC) < 2) := by
          rintro (h | h)
          · exact h2 h
          · by_cases h1 : p < j
            · simp [h1] at h; omega
            · simp [h1, h2] at h; omega
        rw [ite_eq_right hc]
    show overlapValue (compressedSpinors K.data K.conjE ((twistSpinors spinors).map K.ι)) K.conjE
        (compressedRaw K.data K.conjE ((twistSpinors spinors).map K.ι)
          (cornerAt K (kernRaw spinors x.val x.val j).1 c0
            (kernLabels j z z' (kernRaw spinors x.val x.val j).1.length))
          (kernRaw spinors x.val x.val j)) = _
    refine overlapValue_sameBlocks K.conjE ?_ ?_ ?_
    · exact kernWord_compress K spinors c0 x hj z z'
    · simp only [Compress.compressedRaw, kernRaw, List.map_append, compY_length, compY_ket, compY_bra]
      refine forall₂_append (forall₂_append (forall₂_append ?_ ?_) ?_) ?_
      · exact sameBlocks_placed K.laws spinors K.ι _ _ _ _ _ hlenK fun β hβ p hp =>
          left 0 0 0 (by decide) (by decide) (by decide) p (hltK β hβ p hp)
      · exact sameBlocks_placed K.laws spinors K.ι _ _ _ _ _ hlenB fun β hβ p hp =>
          left 1 1 1 (by decide) (by decide) (by decide) p (hltB β hβ p hp)
      · exact sameBlocks_placed K.laws spinors K.ι _ _ _ _ _ hlenK fun β hβ p hp =>
          right 2 2 2 (by decide) (by decide) (by decide) (by decide) (by decide) p (hltK β hβ p hp)
      · exact sameBlocks_placed K.laws spinors K.ι _ _ _ _ _ hlenB fun β hβ p hp =>
          right 3 3 3 (by decide) (by decide) (by decide) (by decide) (by decide) p (hltB β hβ p hp)
    · simp only [Compress.compressedRaw, kernRaw, List.map_append, compY_length, compY_ket, compY_bra]
      refine forall₂_append (forall₂_append (forall₂_append ?_ ?_) ?_) ?_
      · exact sameBlocks_placed K.laws spinors K.ι _ _ _ _ _ hlenK fun β hβ p hp =>
          left 1 2 0 (by decide) (by decide) (by decide) p (hltK β hβ p hp)
      · exact sameBlocks_placed K.laws spinors K.ι _ _ _ _ _ hlenB fun β hβ p hp =>
          left 0 3 1 (by decide) (by decide) (by decide) p (hltB β hβ p hp)
      · exact sameBlocks_placed K.laws spinors K.ι _ _ _ _ _ hlenK fun β hβ p hp =>
          right 3 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) p (hltK β hβ p hp)
      · exact sameBlocks_placed K.laws spinors K.ι _ _ _ _ _ hlenB fun β hβ p hp =>
          right 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) p (hltB β hβ p hp)

end Tests

end SymPlGH.Evaluation.Odd.Overlap
