module

public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.PairMatching

/-!
# Reordering blocks by keys

See Lemma 10.8.

For two orders `X`, `Y` of one list of nonempty blocks with pairwise disjoint positions, keyed by
the first position of each block, the coordinates of the two product states differ, wherever they
are nonzero, by the sign of the Koszul exponents of the keys with the block parities
(`productValueL_perm_key`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

open Koszul
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable {L : ExactFieldPresentation} {S : SiteAlphabet}

/-- The key of a block: its first position. -/
def blockKey {m : ℕ} (β : Block m) : ℕ := β.2.headD 0

/-- The parity of the block of key `k` in a list, from a table of spinor parities. -/
def keyParity {m : ℕ} (par : Fin m → ZMod 2) (X : List (Block m)) (k : ℕ) : ZMod 2 :=
  ((X.find? fun β => decide (blockKey β = k)).map fun β => par β.1).getD 0

/-- The positions of the block of key `k`. -/
def keyPositions {m : ℕ} (X : List (Block m)) (k : ℕ) : List ℕ :=
  ((X.find? fun β => decide (blockKey β = k)).map Prod.snd).getD []

/-- Finding a block by its key in a list with distinct nonempty positions returns it. -/
theorem find_key {m : ℕ} {X : List (Block m)} (nd : (positions X).Nodup) (ne : ∀ β ∈ X, β.2 ≠ [])
    {β : Block m} (hβ : β ∈ X) : X.find? (fun γ => decide (blockKey γ = blockKey β)) = some β := by
  obtain ⟨a, l, hl⟩ : ∃ a l, β.2 = a :: l := by
    rcases h : β.2 with _ | ⟨a, l⟩
    · exact absurd h (ne β hβ)
    · exact ⟨a, l, rfl⟩
  have hk : blockKey β = a := by simp [blockKey, hl]
  rcases h : X.find? (fun γ => decide (blockKey γ = blockKey β)) with _ | γ
  · rw [List.find?_eq_none] at h
    exact absurd (by simp) (h β hβ)
  · have hγ := List.mem_of_find?_eq_some h
    have hkγ : blockKey γ = blockKey β := by simpa using List.find?_some h
    -- `γ` contains the position `a`
    have hγne := ne γ hγ
    obtain ⟨a', l', hl'⟩ : ∃ a l, γ.2 = a :: l := by
      rcases h' : γ.2 with _ | ⟨a, l⟩
      · exact absurd h' hγne
      · exact ⟨a, l, rfl⟩
    have ha' : a' = a := by rw [← hk, ← hkγ]; simp [blockKey, hl']
    have h1 : blockOf X a = some β := blockOf_eq nd hβ (by rw [hl]; simp)
    have h2 : blockOf X a = some γ := blockOf_eq nd hγ (by rw [hl', ha']; simp)
    rw [h1] at h2
    exact congrArg some (Option.some.inj h2).symm

/-- The keys of blocks with distinct nonempty positions are distinct. -/
theorem keys_nodup {m : ℕ} {X : List (Block m)} (nd : (positions X).Nodup) (ne : ∀ β ∈ X, β.2 ≠ []) :
    (X.map blockKey).Nodup := by
  have hX : X.Nodup := by
    unfold positions at nd
    obtain ⟨-, pw⟩ := List.nodup_flatMap.mp nd
    refine List.Pairwise.imp_of_mem ?_ pw
    intro a b ha _ hd hab
    subst hab
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (ne a ha)
    exact hd hx hx
  refine List.Nodup.map_on ?_ hX
  intro β hβ γ hγ hk
  have h1 := find_key nd ne hβ
  have h2 := find_key nd ne hγ
  rw [hk] at h1
  rw [h1] at h2
  exact Option.some.inj h2

/-- Looking up a block by its key recovers its positions. -/
theorem keyPositions_key {m : ℕ} {X : List (Block m)} (nd : (positions X).Nodup)
    (ne : ∀ β ∈ X, β.2 ≠ []) {β : Block m} (hβ : β ∈ X) : keyPositions X (blockKey β) = β.2 := by
  simp [keyPositions, find_key nd ne hβ]

/-- The key parity of a block is the parity of its label. -/
theorem keyParity_key {m : ℕ} (par : Fin m → ZMod 2) {X : List (Block m)} (nd : (positions X).Nodup)
    (ne : ∀ β ∈ X, β.2 ≠ []) {β : Block m} (hβ : β ∈ X) : keyParity par X (blockKey β) = par β.1 := by
  simp [keyParity, find_key nd ne hβ]

/-- Looking up the keys of a sublist of blocks recovers its positions. -/
theorem flatMap_keyPositions {m : ℕ} {X Z : List (Block m)} (nd : (positions X).Nodup)
    (ne : ∀ β ∈ X, β.2 ≠ []) (hZ : ∀ β ∈ Z, β ∈ X) :
    (Z.map blockKey).flatMap (keyPositions X) = positions Z := by
  unfold positions
  rw [List.flatMap_map]
  apply List.flatMap_congr
  intro β hβ
  exact keyPositions_key nd ne (hZ β hβ)

/-- **Reordering blocks by keys.** -/
theorem productValueL_perm_key (spinors : SpinorList L S) {par : Fin spinors.size → ZMod 2}
    (hpar : ParityTable spinors par) {u : List (Fin S.types)} {X Y : List (Block spinors.size)}
    (fitX : BlocksFit spinors u X) (ne : ∀ β ∈ X, β.2 ≠ []) (hXY : X.Perm Y) (y : List ℕ)
    (hy : y ∈ Factor.validLists u) :
    productValueL spinors u Y y =
      signOf L (kz (keyParity par X) (X.map blockKey) + kz (keyParity par X) (Y.map blockKey)) *
        productValueL spinors u X y := by
  classical
  have nd := fitX.1
  have hYX : ∀ β ∈ Y, β ∈ X := fun β h => hXY.symm.subset h
  set q := parL u y
  unfold productValueL
  rw [(hXY.map _).prod_eq.symm]
  by_cases hz : (X.map fun β => spinors.coeff β.1 (β.2.map fun p => y.getD p 0)).prod = 0
  · rw [hz]; ring
  · have hnz : ∀ β ∈ X, spinors.coeff β.1 (β.2.map fun p => y.getD p 0) ≠ 0 := by
      intro β hβ h0
      exact hz (List.prod_eq_zero (List.mem_map.mpr ⟨β, hβ, h0⟩))
    have hdisj : ∀ i ∈ X.map blockKey, ∀ j ∈ X.map blockKey, i ≠ j →
        ∀ v ∈ keyPositions X i, v ∉ keyPositions X j := by
      intro i hi j hj hij v hv hv'
      obtain ⟨β, hβ, rfl⟩ := List.mem_map.mp hi
      obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hj
      rw [keyPositions_key nd ne hβ] at hv
      rw [keyPositions_key nd ne hγ] at hv'
      have hb : blockOf X v = some β := blockOf_eq nd hβ hv
      have hc : blockOf X v = some γ := blockOf_eq nd hγ hv'
      rw [hb] at hc
      exact hij (by rw [Option.some.inj hc])
    have key := kz_flatMap_perm q (keyPositions X) (hXY.map blockKey) (keys_nodup nd ne) hdisj
    rw [flatMap_keyPositions nd ne (fun β h => h), flatMap_keyPositions nd ne hYX] at key
    have hpk : ∀ k ∈ X.map blockKey, ((keyPositions X k).map q).sum = keyParity par X k := by
      intro k hk
      obtain ⟨β, hβ, rfl⟩ := List.mem_map.mp hk
      rw [keyPositions_key nd ne hβ, keyParity_key par nd ne hβ, parL_sum_fits y _ _ (fitX.2 β hβ)]
      exact hpar _ _ (letters_mem_fits hy (fitX.2 β hβ)) (hnz β hβ)
    have hpk' : ∀ k ∈ Y.map blockKey, ((keyPositions X k).map q).sum = keyParity par X k :=
      fun k hk => hpk k ((hXY.map blockKey).symm.subset hk)
    rw [Koszul.kz_congr hpk, Koszul.kz_congr hpk'] at key
    have hrel : kz q (positions Y) = kz q (positions X) +
        (kz (keyParity par X) (X.map blockKey) + kz (keyParity par X) (Y.map blockKey)) := by
      have e : ∀ a b c d : ZMod 2, a + c = b + d → b = a + (c + d) := by decide
      exact e _ _ _ _ key
    rw [hrel, Doubling.signOf_add]
    ring

end SymPlGH.Evaluation.Odd.Overlap
