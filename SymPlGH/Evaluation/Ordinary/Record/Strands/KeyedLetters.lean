module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.LetterBlocks

/-!
# Letters read off from a block by keys

See Lemma 17.27.
The value of a role at strand coordinates is the product of the entries of its letters at positions of the strand
lists, under a condition on the lists (`posVal`). Letters are read off from a block when a nonzero value of the letters
comes from a nonzero entry with these strand lists and the value at a nonzero entry is the entry (`ReadOff`); the block
is then the value of its letters wherever the strand lists determine the coordinates (`block_eq_of_readOff`).

The nonzero entries of a block are keyed at a set of letters when their positions form a product over the letters and
the value of an entry depends only on its positions at the keys (`KeyedBy`); the other letters route the matrix indices
of the corners. With one key, the carrier, the carrier letter takes the preimages of the entries of the block at its
positions (`keyMat`) and every other letter is one at the positions of the nonzero entries (`suppMat`); these letters
are read off from the block (`keyLetters_readOff`). With several keys, when the dependence on every key besides the
carrier has rank one (`KeysSep`), the value is a product of one factor for each key: the carrier is read on the entries
whose other keys sit at the positions of a reference entry, every other key as its ratio to the value at the reference
(`keySetLetters`, `keySetLetters_readOff`). The coefficients are preimages of the entries under the field embedding
(`preK`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open scoped BigOperators

/-! ## Preimages under the field embedding -/

section Preimages

variable {K : Type} [Field K] (κ : K →+* ℂ)

/-- **A preimage under a field embedding**: a field element with the given image, and zero when there is none. -/
def preK (z : ℂ) : K :=
  haveI := Classical.propDecidable (∃ c, κ c = z)
  if h : ∃ c, κ c = z then Classical.choose h else 0

/-- The chosen preimage of an element in the range maps to it. -/
theorem κ_preK {z : ℂ} (h : ∃ c, κ c = z) : κ (preK κ z) = z := by
  unfold preK
  rw [dite_eq_left h]
  exact Classical.choose_spec h

end Preimages

/-! ## Letters of a block at keys -/

section Keys

variable {O I : Type} {n : ℕ} {K : Type} [Field K] (κ : K →+* ℂ)

open Classical in
/-- **The support letter of a block at keys**: one at the keys of the nonzero entries, zero elsewhere. -/
def suppMat (B : O → I → ℂ) (kR kC : O → I → Fin n) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun μ ν => if ∃ o i, B o i ≠ 0 ∧ kR o i = μ ∧ kC o i = ν then 1 else 0

open Classical in
/-- **The coefficient letter of a block at keys**: at the keys of a nonzero entry, the preimage of that entry; zero
elsewhere. -/
def keyMat (B : O → I → ℂ) (kR kC : O → I → Fin n) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun μ ν => if h : ∃ p : O × I, B p.1 p.2 ≠ 0 ∧ kR p.1 p.2 = μ ∧ kC p.1 p.2 = ν then
    preK κ (B h.choose.1 h.choose.2) else 0

/-- A nonzero entry of a support letter sits at the keys of a nonzero entry of the block. -/
theorem suppMat_ne_zero {B : O → I → ℂ} {kR kC : O → I → Fin n} {μ ν : Fin n}
    (h : suppMat (K := K) B kR kC μ ν ≠ 0) : ∃ o i, B o i ≠ 0 ∧ kR o i = μ ∧ kC o i = ν := by
  by_contra hn
  exact h (by simp only [suppMat, Matrix.of_apply]; exact ite_eq_right hn)

/-- A support letter is one at the keys of a nonzero entry of the block. -/
theorem suppMat_apply_of_ne {B : O → I → ℂ} {kR kC : O → I → Fin n} {o : O} {i : I} (h : B o i ≠ 0) :
    suppMat (K := K) B kR kC (kR o i) (kC o i) = 1 := by
  simp only [suppMat, Matrix.of_apply]
  exact ite_eq_left ⟨o, i, h, rfl, rfl⟩

/-- A nonzero entry of a coefficient letter sits at the keys of a nonzero entry of the block. -/
theorem keyMat_ne_zero {B : O → I → ℂ} {kR kC : O → I → Fin n} {μ ν : Fin n} (h : keyMat κ B kR kC μ ν ≠ 0) :
    ∃ o i, B o i ≠ 0 ∧ kR o i = μ ∧ kC o i = ν := by
  by_contra hn
  apply h
  simp only [keyMat, Matrix.of_apply]
  exact dite_eq_right fun hp => hn ⟨hp.choose.1, hp.choose.2, hp.choose_spec⟩

/-- **A coefficient letter at the keys of a nonzero entry** is the preimage of that entry, when the nonzero entries at
those keys agree with it. -/
theorem keyMat_apply_of_ne {B : O → I → ℂ} {kR kC : O → I → Fin n} {o : O} {i : I} (h : B o i ≠ 0)
    (hkey : ∀ o' i', B o' i' ≠ 0 → kR o' i' = kR o i → kC o' i' = kC o i → B o' i' = B o i) :
    keyMat κ B kR kC (kR o i) (kC o i) = preK κ (B o i) := by
  simp only [keyMat, Matrix.of_apply]
  have hex : ∃ p : O × I, B p.1 p.2 ≠ 0 ∧ kR p.1 p.2 = kR o i ∧ kC p.1 p.2 = kC o i := ⟨(o, i), h, rfl, rfl⟩
  rw [dite_eq_left hex]
  obtain ⟨h1, h2, h3⟩ := hex.choose_spec
  exact congrArg (preK κ) (hkey _ _ h1 h2 h3)

/-- **A coefficient letter at the keys of a nonzero entry** is the preimage of a nonzero entry with those keys. -/
theorem exists_keyMat_eq {B : O → I → ℂ} {kR kC : O → I → Fin n} {o : O} {i : I} (h : B o i ≠ 0) :
    ∃ o' i', B o' i' ≠ 0 ∧ kR o' i' = kR o i ∧ kC o' i' = kC o i ∧
      keyMat κ B kR kC (kR o i) (kC o i) = preK κ (B o' i') := by
  have hex : ∃ p : O × I, B p.1 p.2 ≠ 0 ∧ kR p.1 p.2 = kR o i ∧ kC p.1 p.2 = kC o i := ⟨(o, i), h, rfl, rfl⟩
  obtain ⟨h1, h2, h3⟩ := hex.choose_spec
  refine ⟨hex.choose.1, hex.choose.2, h1, h2, h3, ?_⟩
  simp only [keyMat, Matrix.of_apply]
  rw [dite_eq_left hex]

end Keys

/-! ## Values of letters at positions -/

section Values

variable {S : Type} {n m : ℕ} {K : Type} [Field K]

open Classical in
/-- **The value of letters at positions** of two strand lists satisfying a condition: the product of the entries of
the letters at their positions; zero when the condition fails. -/
def posVal (cond : S → S → Prop) (pos : Fin m → S → S → Fin n × Fin n) (M : Fin m → Matrix (Fin n) (Fin n) K)
    (ys xs : S) : K :=
  if cond ys xs then ∏ j, M j (pos j ys xs).1 (pos j ys xs).2 else 0

/-- A value of letters at positions is nonzero exactly when the condition holds and every letter is nonzero at its
positions. -/
theorem posVal_ne_zero_iff {cond : S → S → Prop} {pos : Fin m → S → S → Fin n × Fin n}
    {M : Fin m → Matrix (Fin n) (Fin n) K} {ys xs : S} :
    posVal cond pos M ys xs ≠ 0 ↔ cond ys xs ∧ ∀ j, M j (pos j ys xs).1 (pos j ys xs).2 ≠ 0 := by
  classical
  unfold posVal
  by_cases h : cond ys xs
  · rw [ite_eq_left h, Finset.prod_ne_zero_iff]
    simp only [Finset.mem_univ, true_implies]
    exact ⟨fun hj => ⟨h, hj⟩, fun hj => hj.2⟩
  · rw [ite_eq_right h]
    exact ⟨fun h0 => absurd rfl h0, fun hc => absurd hc.1 h⟩

end Values

/-! ## Letters read off from a block -/

section ReadOff

variable {S O I : Type} {n m : ℕ} {K : Type} [Field K] (κ : K →+* ℂ)

/-- **Letters read off from a block** (Lemma 17.27): a nonzero value of the letters at strand lists comes from a
nonzero entry with these strand lists (`ex`), and at a nonzero entry whose strand lists no other nonzero entry has, the
value of the letters is the entry (`val`). -/
structure ReadOff (cond : S → S → Prop) (pos : Fin m → S → S → Fin n × Fin n) (M : Fin m → Matrix (Fin n) (Fin n) K)
    (B : O → I → ℂ) (sO : O → S) (sI : I → S) : Prop where
  ex : ∀ ys xs, posVal cond pos M ys xs ≠ 0 → ∃ o i, B o i ≠ 0 ∧ sO o = ys ∧ sI i = xs
  val : ∀ o i, B o i ≠ 0 → (∀ o' i', B o' i' ≠ 0 → sO o' = sO o → sI i' = sI i → o' = o ∧ i' = i) →
    κ (posVal cond pos M (sO o) (sI i)) = B o i

variable {κ} {cond : S → S → Prop} {pos : Fin m → S → S → Fin n × Fin n} {M : Fin m → Matrix (Fin n) (Fin n) K}
  {B : O → I → ℂ} {sO : O → S} {sI : I → S}

/-- **A block is the value of letters read off from it**, at coordinates in sets `PO`, `PI` which contain those of the
nonzero entries (`hfitB`) and on which the strand lists determine the coordinates (`hinjO`, `hinjI`). -/
theorem block_eq_of_readOff (h : ReadOff κ cond pos M B sO sI) {PO : O → Prop} {PI : I → Prop}
    (hinjO : ∀ o o', PO o → PO o' → sO o = sO o' → o = o') (hinjI : ∀ i i', PI i → PI i' → sI i = sI i' → i = i')
    (hfitB : ∀ o i, B o i ≠ 0 → PO o ∧ PI i) (o : O) (i : I) (ho : PO o) (hi : PI i) :
    B o i = κ (posVal cond pos M (sO o) (sI i)) := by
  by_cases hne : B o i = 0
  · rw [hne]
    by_contra hv
    have h' : posVal cond pos M (sO o) (sI i) ≠ 0 := fun h0 => hv (by rw [h0, map_zero])
    obtain ⟨o', i', hne', hy, hx⟩ := h.ex _ _ h'
    have e1 := hinjO o' o (hfitB o' i' hne').1 ho hy
    have e2 := hinjI i' i (hfitB o' i' hne').2 hi hx
    rw [e1, e2] at hne'
    exact hne' hne
  · exact (h.val o i hne fun o' i' hne' hy hx =>
      ⟨hinjO o' o (hfitB o' i' hne').1 ho hy, hinjI i' i (hfitB o' i' hne').2 hi hx⟩).symm

/-- Letters equal to letters read off from a block are read off from it. -/
theorem ReadOff.of_eq {M' : Fin m → Matrix (Fin n) (Fin n) K} (h : M = M') (hr : ReadOff κ cond pos M' B sO sI) :
    ReadOff κ cond pos M B sO sI := by
  subst h
  exact hr

end ReadOff

/-! ## Nonzero entries keyed at a set of letters -/

section Keyed

variable {S O I : Type} {n m : ℕ}

/-- **The nonzero entries of a block are keyed at the letters `key`** (Section 17): their positions form a product
over the letters, every choice of positions of nonzero entries at the letters being the positions of a nonzero entry
(`supp`), and of two nonzero entries with the same positions at the keys, a nonzero entry with the positions of the
second has the value of the first (`keep`). -/
structure KeyedBy (key : Fin m → Prop) (pos : Fin m → S → S → Fin n × Fin n) (B : O → I → ℂ) (sO : O → S)
    (sI : I → S) : Prop where
  supp : ∀ P : Fin m → Fin n × Fin n, (∀ j, ∃ o i, B o i ≠ 0 ∧ pos j (sO o) (sI i) = P j) →
    ∃ o i, B o i ≠ 0 ∧ ∀ j, pos j (sO o) (sI i) = P j
  keep : ∀ o i o' i', B o i ≠ 0 → B o' i' ≠ 0 → (∀ j, key j → pos j (sO o) (sI i) = pos j (sO o') (sI i')) →
    ∃ o'' i'', B o'' i'' = B o i ∧ ∀ j, pos j (sO o'') (sI i'') = pos j (sO o') (sI i')

/-- **The dependence of a block on every key besides the carrier has rank one** (Section 17): for nonzero entries
`e₁, e₂` with the same positions at the keys other than `j`, and `e₃, e₄` likewise, where `e₁, e₃` and `e₂, e₄` have
the same positions at `j`, `B e₁ * B e₄ = B e₂ * B e₃`. -/
def KeysSep (key : Fin m → Prop) (c : Fin m) (pos : Fin m → S → S → Fin n × Fin n) (B : O → I → ℂ) (sO : O → S)
    (sI : I → S) : Prop :=
  ∀ j, key j → j ≠ c → ∀ o₁ i₁ o₂ i₂ o₃ i₃ o₄ i₄, B o₁ i₁ ≠ 0 → B o₂ i₂ ≠ 0 → B o₃ i₃ ≠ 0 → B o₄ i₄ ≠ 0 →
    (∀ k, key k → k ≠ j → pos k (sO o₁) (sI i₁) = pos k (sO o₂) (sI i₂) ∧
      pos k (sO o₃) (sI i₃) = pos k (sO o₄) (sI i₄)) →
    pos j (sO o₁) (sI i₁) = pos j (sO o₃) (sI i₃) → pos j (sO o₂) (sI i₂) = pos j (sO o₄) (sI i₄) →
    B o₁ i₁ * B o₄ i₄ = B o₂ i₂ * B o₃ i₃

variable {c : Fin m} {pos : Fin m → S → S → Fin n × Fin n} {B : O → I → ℂ} {sO : O → S} {sI : I → S}

/-- **Nonzero entries agreeing off the carrier are keyed at it.** -/
theorem keyedBy_of_const
    (hconst : ∀ o i o' i', B o i ≠ 0 → B o' i' ≠ 0 → ∀ j, j ≠ c → pos j (sO o) (sI i) = pos j (sO o') (sI i')) :
    KeyedBy (· = c) pos B sO sI where
  supp P hP := by
    obtain ⟨o, i, hne, hc⟩ := hP c
    refine ⟨o, i, hne, fun j => ?_⟩
    by_cases hj : j = c
    · subst hj
      exact hc
    · obtain ⟨o', i', hne', hj'⟩ := hP j
      rw [hconst o i o' i' hne hne' j hj, hj']
  keep o i o' i' hne hne' hk := ⟨o, i, rfl, fun j => by
    by_cases hj : j = c
    · exact hk j hj
    · exact hconst o i o' i' hne hne' j hj⟩

/-- With one key there is no key besides the carrier. -/
theorem keysSep_one : KeysSep (· = c) c pos B sO sI :=
  fun _ hj hjc => absurd hj hjc

end Keyed

/-! ## Letters read off by one key -/

section OneKey

variable {S O I : Type} {n m : ℕ} {K : Type} [Field K] (κ : K →+* ℂ)

/-- **The letters read off from a block by one key**: at the carrier `c` the coefficient letter, at every other letter
the support letter, each at its positions in the strand lists of the coordinates. -/
def keyLetters (pos : Fin m → S → S → Fin n × Fin n) (c : Fin m) (B : O → I → ℂ) (sO : O → S) (sI : I → S)
    (j : Fin m) : Matrix (Fin n) (Fin n) K :=
  if j = c then keyMat κ B (fun o i => (pos j (sO o) (sI i)).1) (fun o i => (pos j (sO o) (sI i)).2)
  else suppMat B (fun o i => (pos j (sO o) (sI i)).1) (fun o i => (pos j (sO o) (sI i)).2)

variable {cond : S → S → Prop} {pos : Fin m → S → S → Fin n × Fin n} {c : Fin m} {B : O → I → ℂ} {sO : O → S}
  {sI : I → S}

/-- **Nonzero letters read off by one key come from a nonzero entry** (Lemma 17.19): when every letter is nonzero at
given keys and the nonzero entries are keyed at the carrier, one nonzero entry has these keys at every letter. -/
theorem exists_of_keyLetters_ne (hkey : KeyedBy (· = c) pos B sO sI) {kR kC : Fin m → Fin n}
    (h : ∀ j, keyLetters κ pos c B sO sI j (kR j) (kC j) ≠ 0) :
    ∃ o i, B o i ≠ 0 ∧ ∀ j, pos j (sO o) (sI i) = (kR j, kC j) := by
  refine hkey.supp (fun j => (kR j, kC j)) fun j => ?_
  have hj := h j
  by_cases hjc : j = c
  · subst hjc
    rw [keyLetters, ite_eq_left rfl] at hj
    obtain ⟨o, i, hne, h1, h2⟩ := keyMat_ne_zero κ hj
    exact ⟨o, i, hne, Prod.ext h1 h2⟩
  · rw [keyLetters, ite_eq_right hjc] at hj
    obtain ⟨o, i, hne, h1, h2⟩ := suppMat_ne_zero hj
    exact ⟨o, i, hne, Prod.ext h1 h2⟩

/-- **A nonzero value of the letters of a block comes from a nonzero entry** (Lemma 17.19): when the condition and the
positions determine the strand lists (`hdet`), the nonzero entries satisfy the condition (`hpat`) and are keyed at the
carrier (`hkey`), strand lists with a nonzero value are those of a nonzero entry. -/
theorem exists_of_posVal_ne
    (hdet : ∀ ys xs ys' xs', cond ys xs → cond ys' xs' → (∀ j, pos j ys xs = pos j ys' xs') → ys = ys' ∧ xs = xs')
    (hpat : ∀ o i, B o i ≠ 0 → cond (sO o) (sI i)) (hkey : KeyedBy (· = c) pos B sO sI) {ys xs : S}
    (h : posVal cond pos (keyLetters κ pos c B sO sI) ys xs ≠ 0) :
    ∃ o i, B o i ≠ 0 ∧ sO o = ys ∧ sI i = xs := by
  obtain ⟨hc, hj⟩ := posVal_ne_zero_iff.1 h
  obtain ⟨o, i, hne, hall⟩ := exists_of_keyLetters_ne κ hkey hj
  obtain ⟨hy, hx⟩ := hdet _ _ _ _ (hpat o i hne) hc hall
  exact ⟨o, i, hne, hy, hx⟩

/-- **A nonzero value of letters equal to those read off by one key comes from a nonzero entry**, under the hypotheses
of `exists_of_posVal_ne`. -/
theorem exists_of_posVal_ne_of_eq {M : Fin m → Matrix (Fin n) (Fin n) K} (hM : M = keyLetters κ pos c B sO sI)
    (hdet : ∀ ys xs ys' xs', cond ys xs → cond ys' xs' → (∀ j, pos j ys xs = pos j ys' xs') → ys = ys' ∧ xs = xs')
    (hpat : ∀ o i, B o i ≠ 0 → cond (sO o) (sI i)) (hkey : KeyedBy (· = c) pos B sO sI) {ys xs : S}
    (h : posVal cond pos M ys xs ≠ 0) : ∃ o i, B o i ≠ 0 ∧ sO o = ys ∧ sI i = xs := by
  subst hM
  exact exists_of_posVal_ne κ hdet hpat hkey h

/-- **The value of the letters of a block at a nonzero entry** is the preimage of the entry, when no other nonzero entry
has its strand lists (`huniq`). -/
theorem posVal_keyLetters_of_ne
    (hdet : ∀ ys xs ys' xs', cond ys xs → cond ys' xs' → (∀ j, pos j ys xs = pos j ys' xs') → ys = ys' ∧ xs = xs')
    (hpat : ∀ o i, B o i ≠ 0 → cond (sO o) (sI i)) (hkey : KeyedBy (· = c) pos B sO sI) {o : O} {i : I}
    (hne : B o i ≠ 0) (huniq : ∀ o' i', B o' i' ≠ 0 → sO o' = sO o → sI i' = sI i → o' = o ∧ i' = i) :
    posVal cond pos (keyLetters κ pos c B sO sI) (sO o) (sI i) = preK κ (B o i) := by
  classical
  unfold posVal
  rw [ite_eq_left (hpat o i hne), Finset.prod_eq_single c]
  · rw [keyLetters, ite_eq_left rfl]
    refine keyMat_apply_of_ne κ hne fun o' i' hne' h1 h2 => ?_
    obtain ⟨o'', i'', hB, hall⟩ := hkey.keep o' i' o i hne' hne fun j hj => by
      obtain rfl : j = c := hj
      exact Prod.ext h1 h2
    have hne'' : B o'' i'' ≠ 0 := fun h0 => hne' (hB.symm.trans h0)
    obtain ⟨hy, hx⟩ := hdet _ _ _ _ (hpat o'' i'' hne'') (hpat o i hne) hall
    obtain ⟨rfl, rfl⟩ := huniq o'' i'' hne'' hy hx
    exact hB.symm
  · intro j _ hjc
    rw [keyLetters, ite_eq_right hjc]
    exact suppMat_apply_of_ne hne
  · intro h
    exact absurd (Finset.mem_univ c) h

/-- **The letters read off by one key are read off from the block** (Lemma 17.27), when the condition and the
positions determine the strand lists (`hdet`), the nonzero entries satisfy the condition (`hpat`) and are keyed at the
carrier (`hkey`), and every entry is the image of a field element (`hincl`). -/
theorem keyLetters_readOff
    (hdet : ∀ ys xs ys' xs', cond ys xs → cond ys' xs' → (∀ j, pos j ys xs = pos j ys' xs') → ys = ys' ∧ xs = xs')
    (hpat : ∀ o i, B o i ≠ 0 → cond (sO o) (sI i)) (hkey : KeyedBy (· = c) pos B sO sI)
    (hincl : ∀ o i, ∃ c', κ c' = B o i) : ReadOff κ cond pos (keyLetters κ pos c B sO sI) B sO sI where
  ex _ _ h := exists_of_posVal_ne κ hdet hpat hkey h
  val o i hne huniq := by rw [posVal_keyLetters_of_ne κ hdet hpat hkey hne huniq, κ_preK κ (hincl o i)]

end OneKey

/-! ## Letters read off by a set of keys -/

section KeySet

variable {S O I : Type} {n m : ℕ} {K : Type} [Field K] (κ : K →+* ℂ)

open Classical in
/-- **The slice of a block at a key `j`**: its entries whose positions at the keys other than `j` are those of the
reference `r`, zero elsewhere. -/
def keySlice (key : Fin m → Prop) (r : Fin m → Fin n × Fin n) (pos : Fin m → S → S → Fin n × Fin n) (B : O → I → ℂ)
    (sO : O → S) (sI : I → S) (j : Fin m) (o : O) (i : I) : ℂ :=
  if ∀ k, key k → k ≠ j → pos k (sO o) (sI i) = r k then B o i else 0

/-- **The coefficient at the reference**: the coefficient letter of the slice at the carrier, read at the reference
position of the carrier. -/
def keyRef (key : Fin m → Prop) (c : Fin m) (r : Fin m → Fin n × Fin n) (pos : Fin m → S → S → Fin n × Fin n)
    (B : O → I → ℂ) (sO : O → S) (sI : I → S) : K :=
  keyMat κ (keySlice key r pos B sO sI c) (fun o i => (pos c (sO o) (sI i)).1) (fun o i => (pos c (sO o) (sI i)).2)
    (r c).1 (r c).2

open Classical in
/-- **The letters read off from a block by a set of keys** (Section 17): at the carrier `c` the coefficient letter of
its slice, at another key the coefficient letter of its slice divided by the coefficient at the reference, at every
other letter the support letter. -/
def keySetLetters (key : Fin m → Prop) (c : Fin m) (r : Fin m → Fin n × Fin n) (pos : Fin m → S → S → Fin n × Fin n)
    (B : O → I → ℂ) (sO : O → S) (sI : I → S) (j : Fin m) : Matrix (Fin n) (Fin n) K :=
  if j = c then keyMat κ (keySlice key r pos B sO sI c) (fun o i => (pos c (sO o) (sI i)).1)
    (fun o i => (pos c (sO o) (sI i)).2)
  else if key j then (keyRef κ key c r pos B sO sI)⁻¹ • keyMat κ (keySlice key r pos B sO sI j)
    (fun o i => (pos j (sO o) (sI i)).1) (fun o i => (pos j (sO o) (sI i)).2)
  else suppMat B (fun o i => (pos j (sO o) (sI i)).1) (fun o i => (pos j (sO o) (sI i)).2)

variable {key : Fin m → Prop} {c : Fin m} {r : Fin m → Fin n × Fin n} {cond : S → S → Prop}
  {pos : Fin m → S → S → Fin n × Fin n} {B : O → I → ℂ} {sO : O → S} {sI : I → S}

/-- A slice is the block on the entries whose other keys sit at the reference. -/
theorem keySlice_eq {j : Fin m} {o : O} {i : I} (h : ∀ k, key k → k ≠ j → pos k (sO o) (sI i) = r k) :
    keySlice key r pos B sO sI j o i = B o i := by
  unfold keySlice
  exact ite_eq_left h

/-- A nonzero entry of a slice is a nonzero entry of the block whose other keys sit at the reference. -/
theorem keySlice_ne_zero {j : Fin m} {o : O} {i : I} (h : keySlice key r pos B sO sI j o i ≠ 0) :
    B o i ≠ 0 ∧ ∀ k, key k → k ≠ j → pos k (sO o) (sI i) = r k := by
  unfold keySlice at h
  by_cases hk : ∀ k, key k → k ≠ j → pos k (sO o) (sI i) = r k
  · rw [ite_eq_left hk] at h
    exact ⟨h, hk⟩
  · rw [ite_eq_right hk] at h
    exact absurd rfl h

/-- A nonzero letter read off by a set of keys sits at the positions of a nonzero entry. -/
theorem exists_of_keySetLetters_ne {j : Fin m} {μ ν : Fin n} (h : keySetLetters κ key c r pos B sO sI j μ ν ≠ 0) :
    ∃ o i, B o i ≠ 0 ∧ pos j (sO o) (sI i) = (μ, ν) := by
  unfold keySetLetters at h
  by_cases hjc : j = c
  · subst hjc
    rw [ite_eq_left rfl] at h
    obtain ⟨o, i, hne, h1, h2⟩ := keyMat_ne_zero κ h
    exact ⟨o, i, (keySlice_ne_zero hne).1, Prod.ext h1 h2⟩
  · rw [ite_eq_right hjc] at h
    by_cases hk : key j
    · rw [ite_eq_left hk, Matrix.smul_apply, smul_eq_mul] at h
      obtain ⟨o, i, hne, h1, h2⟩ := keyMat_ne_zero κ (right_ne_zero_of_mul h)
      exact ⟨o, i, (keySlice_ne_zero hne).1, Prod.ext h1 h2⟩
    · rw [ite_eq_right hk] at h
      obtain ⟨o, i, hne, h1, h2⟩ := suppMat_ne_zero h
      exact ⟨o, i, hne, Prod.ext h1 h2⟩

/-- **The coefficient letter of a slice at a product of positions of nonzero entries** is the image of a nonzero entry
of the slice with these positions at its key. -/
theorem exists_keySlice_coef (hkey : KeyedBy key pos B sO sI) (hincl : ∀ o i, ∃ c', κ c' = B o i) (j : Fin m)
    (Q : Fin m → Fin n × Fin n) (hQ : ∀ k, ∃ o i, B o i ≠ 0 ∧ pos k (sO o) (sI i) = Q k)
    (hQr : ∀ k, key k → k ≠ j → Q k = r k) {p : Fin n × Fin n} (hp : Q j = p) :
    ∃ o i, B o i ≠ 0 ∧ (∀ k, key k → k ≠ j → pos k (sO o) (sI i) = r k) ∧ pos j (sO o) (sI i) = p ∧
      κ (keyMat κ (keySlice key r pos B sO sI j) (fun o i => (pos j (sO o) (sI i)).1)
        (fun o i => (pos j (sO o) (sI i)).2) p.1 p.2) = B o i := by
  obtain ⟨u, v, hne, hpos⟩ := hkey.supp Q hQ
  have hsl : ∀ k, key k → k ≠ j → pos k (sO u) (sI v) = r k := fun k hk hkj => (hpos k).trans (hQr k hk hkj)
  have hne' : keySlice key r pos B sO sI j u v ≠ 0 := by
    rw [keySlice_eq hsl]
    exact hne
  obtain ⟨o, i, hne'', h1, h2, hval⟩ := exists_keyMat_eq κ (kR := fun o i => (pos j (sO o) (sI i)).1)
    (kC := fun o i => (pos j (sO o) (sI i)).2) hne'
  obtain ⟨hB, hk⟩ := keySlice_ne_zero hne''
  have hpj : pos j (sO u) (sI v) = p := (hpos j).trans hp
  refine ⟨o, i, hB, hk, (Prod.ext h1 h2).trans hpj, ?_⟩
  rw [← hpj, hval, keySlice_eq hk, κ_preK κ (hincl o i)]

/-- **Telescoping over the keys besides the carrier** (the rank-one condition `hsep`): when every key `j` of a set `T`
of keys besides the carrier has a factor `f j` which moves the reference entry `z` to a nonzero entry with the
positions of the entry `e` at `j`, the value at `e` is the value at a nonzero entry with the positions of `e` at the
keys off `T` and of the reference on `T`, times the factors of `T`. -/
theorem keys_telescope
    (hdet : ∀ ys xs ys' xs', cond ys xs → cond ys' xs' → (∀ j, pos j ys xs = pos j ys' xs') → ys = ys' ∧ xs = xs')
    (hpat : ∀ o i, B o i ≠ 0 → cond (sO o) (sI i)) (hkey : KeyedBy key pos B sO sI)
    (hsep : KeysSep key c pos B sO sI) (hr : ∀ j, key j → ∃ o i, B o i ≠ 0 ∧ pos j (sO o) (sI i) = r j)
    {o : O} {i : I} (hne : B o i ≠ 0) (huniq : ∀ o' i', B o' i' ≠ 0 → sO o' = sO o → sI i' = sI i → o' = o ∧ i' = i)
    {oz : O} {iz : I} (hz : B oz iz ≠ 0) (hzr : ∀ k, key k → pos k (sO oz) (sI iz) = r k) (f : Fin m → ℂ)
    (hf : ∀ j, key j → j ≠ c → ∃ o' i', B o' i' ≠ 0 ∧ (∀ k, key k → k ≠ j → pos k (sO o') (sI i') = r k) ∧
      pos j (sO o') (sI i') = pos j (sO o) (sI i) ∧ f j * B oz iz = B o' i')
    (T : Finset (Fin m)) (hT : ∀ j ∈ T, key j ∧ j ≠ c) :
    ∀ o' i', B o' i' ≠ 0 → (∀ k, key k → pos k (sO o') (sI i') = if k ∈ T then r k else pos k (sO o) (sI i)) →
      B o i = B o' i' * ∏ j ∈ T, f j := by
  classical
  revert hT
  induction T using Finset.induction_on with
  | empty =>
    intro _ o' i' hne' hk
    obtain ⟨o'', i'', hB, hall⟩ := hkey.keep o' i' o i hne' hne fun k hk' =>
      (hk k hk').trans (ite_eq_right (Finset.notMem_empty k))
    have hne'' : B o'' i'' ≠ 0 := fun h0 => hne' (hB.symm.trans h0)
    obtain ⟨hy, hx⟩ := hdet _ _ _ _ (hpat o'' i'' hne'') (hpat o i hne) hall
    obtain ⟨rfl, rfl⟩ := huniq o'' i'' hne'' hy hx
    rw [Finset.prod_empty, mul_one]
    exact hB
  | insert j T hjT ih =>
    intro hT o' i' hne' hk
    have hjk := hT j (Finset.mem_insert_self j T)
    have hT' : ∀ j ∈ T, key j ∧ j ≠ c := fun j' hj' => hT j' (Finset.mem_insert_of_mem hj')
    have hocc : ∀ k, ∃ o₀ i₀, B o₀ i₀ ≠ 0 ∧
        pos k (sO o₀) (sI i₀) = if key k ∧ k ∈ T then r k else pos k (sO o) (sI i) := by
      intro k
      by_cases h : key k ∧ k ∈ T
      · rw [ite_eq_left h]
        exact hr k h.1
      · rw [ite_eq_right h]
        exact ⟨o, i, hne, rfl⟩
    obtain ⟨o₁, i₁, hne₁, hpos₁⟩ := hkey.supp _ hocc
    have hk₁ : ∀ k, key k → pos k (sO o₁) (sI i₁) = if k ∈ T then r k else pos k (sO o) (sI i) := by
      intro k hkk
      rw [hpos₁ k]
      by_cases h : k ∈ T
      · rw [ite_eq_left ⟨hkk, h⟩, ite_eq_left h]
      · rw [ite_eq_right fun h' => h h'.2, ite_eq_right h]
    have h1 := ih hT' o₁ i₁ hne₁ hk₁
    obtain ⟨oy, iy, hney, hyr, hyj, hfj⟩ := hf j hjk.1 hjk.2
    have hA : ∀ k, key k → k ≠ j → pos k (sO o₁) (sI i₁) = pos k (sO o') (sI i') ∧
        pos k (sO oy) (sI iy) = pos k (sO oz) (sI iz) := by
      intro k hkk hkj
      refine ⟨?_, (hyr k hkk hkj).trans (hzr k hkk).symm⟩
      rw [hk₁ k hkk, hk k hkk]
      by_cases h : k ∈ T
      · rw [ite_eq_left h, ite_eq_left (Finset.mem_insert_of_mem h)]
      · rw [ite_eq_right h, ite_eq_right fun h' => h ((Finset.mem_insert.1 h').resolve_left hkj)]
    have hB1 : pos j (sO o₁) (sI i₁) = pos j (sO oy) (sI iy) := by
      rw [hk₁ j hjk.1, ite_eq_right hjT, hyj]
    have hB2 : pos j (sO o') (sI i') = pos j (sO oz) (sI iz) := by
      rw [hk j hjk.1, ite_eq_left (Finset.mem_insert_self j T), hzr j hjk.1]
    have hs := hsep j hjk.1 hjk.2 o₁ i₁ o' i' oy iy oz iz hne₁ hne' hney hz hA hB1 hB2
    have h2 : B o₁ i₁ = B o' i' * f j := mul_right_cancel₀ hz (by rw [hs, ← hfj, mul_assoc])
    rw [Finset.prod_insert hjT, h1, h2, mul_assoc]

/-- **The letters read off by a set of keys are read off from the block** (Section 17): when the condition and the
positions determine the strand lists (`hdet`), the nonzero entries satisfy the condition (`hpat`), are keyed at the
keys (`hkey`) with rank one at every key besides the carrier (`hsep`), the carrier is a key (`hc`), the reference
positions of the keys are positions of nonzero entries (`hr`) and every entry is the image of a field element
(`hincl`). -/
theorem keySetLetters_readOff
    (hdet : ∀ ys xs ys' xs', cond ys xs → cond ys' xs' → (∀ j, pos j ys xs = pos j ys' xs') → ys = ys' ∧ xs = xs')
    (hpat : ∀ o i, B o i ≠ 0 → cond (sO o) (sI i)) (hkey : KeyedBy key pos B sO sI)
    (hsep : KeysSep key c pos B sO sI) (hc : key c)
    (hr : ∀ j, key j → ∃ o i, B o i ≠ 0 ∧ pos j (sO o) (sI i) = r j) (hincl : ∀ o i, ∃ c', κ c' = B o i) :
    ReadOff κ cond pos (keySetLetters κ key c r pos B sO sI) B sO sI where
  ex ys xs h := by
    obtain ⟨hc', hj⟩ := posVal_ne_zero_iff.1 h
    obtain ⟨o, i, hne, hall⟩ := hkey.supp (fun j => pos j ys xs) fun j => exists_of_keySetLetters_ne κ (hj j)
    obtain ⟨hy, hx⟩ := hdet _ _ _ _ (hpat o i hne) hc' hall
    exact ⟨o, i, hne, hy, hx⟩
  val o i hne huniq := by
    classical
    have hQz : ∀ k, ∃ o' i', B o' i' ≠ 0 ∧
        pos k (sO o') (sI i') = if key k then r k else pos k (sO o) (sI i) := by
      intro k
      by_cases h : key k
      · rw [ite_eq_left h]
        exact hr k h
      · rw [ite_eq_right h]
        exact ⟨o, i, hne, rfl⟩
    obtain ⟨oz, iz, hz, hzr', hzc, hzv⟩ := exists_keySlice_coef κ hkey hincl c _ hQz
      (fun k hk _ => ite_eq_left hk) (p := r c) (ite_eq_left hc)
    have hzr : ∀ k, key k → pos k (sO oz) (sI iz) = r k := fun k hk => by
      by_cases hkc : k = c
      · rw [hkc]
        exact hzc
      · exact hzr' k hk hkc
    have href : κ (keyRef κ key c r pos B sO sI) = B oz iz := hzv
    have hQw : ∀ k, ∃ o' i', B o' i' ≠ 0 ∧
        pos k (sO o') (sI i') = if key k ∧ k ≠ c then r k else pos k (sO o) (sI i) := by
      intro k
      by_cases h : key k ∧ k ≠ c
      · rw [ite_eq_left h]
        exact hr k h.1
      · rw [ite_eq_right h]
        exact ⟨o, i, hne, rfl⟩
    obtain ⟨ow, iw, hw, hwr, hwc, hwv⟩ := exists_keySlice_coef κ hkey hincl c _ hQw
      (fun k hk hkc => ite_eq_left ⟨hk, hkc⟩) (p := pos c (sO o) (sI i)) (ite_eq_right fun h => h.2 rfl)
    obtain ⟨f, hfdef⟩ : ∃ f : Fin m → ℂ, ∀ j, f j = κ (keySetLetters κ key c r pos B sO sI j
        (pos j (sO o) (sI i)).1 (pos j (sO o) (sI i)).2) := ⟨_, fun _ => rfl⟩
    have hfc : f c = B ow iw := by
      rw [hfdef c, keySetLetters, ite_eq_left rfl]
      exact hwv
    have hfn : ∀ j, ¬ key j → f j = 1 := fun j hj => by
      have hjc : j ≠ c := fun h => hj (by rw [h]; exact hc)
      rw [hfdef j, keySetLetters, ite_eq_right hjc, ite_eq_right hj, suppMat_apply_of_ne hne, map_one]
    have hf : ∀ j, key j → j ≠ c → ∃ o' i', B o' i' ≠ 0 ∧ (∀ k, key k → k ≠ j → pos k (sO o') (sI i') = r k) ∧
        pos j (sO o') (sI i') = pos j (sO o) (sI i) ∧ f j * B oz iz = B o' i' := by
      intro j hj hjc
      have hQj : ∀ k, ∃ o' i', B o' i' ≠ 0 ∧
          pos k (sO o') (sI i') = if key k ∧ k ≠ j then r k else pos k (sO o) (sI i) := by
        intro k
        by_cases h : key k ∧ k ≠ j
        · rw [ite_eq_left h]
          exact hr k h.1
        · rw [ite_eq_right h]
          exact ⟨o, i, hne, rfl⟩
      obtain ⟨oy, iy, hy, hyr, hyj, hyv⟩ := exists_keySlice_coef κ hkey hincl j _ hQj
        (fun k hk hkj => ite_eq_left ⟨hk, hkj⟩) (p := pos j (sO o) (sI i)) (ite_eq_right fun h => h.2 rfl)
      refine ⟨oy, iy, hy, hyr, hyj, ?_⟩
      rw [hfdef j, keySetLetters, ite_eq_right hjc, ite_eq_left hj, Matrix.smul_apply, smul_eq_mul, map_mul,
        map_inv₀, href, hyv, mul_assoc, mul_comm (B oy iy), ← mul_assoc, inv_mul_cancel₀ hz, one_mul]
    have htel := keys_telescope hdet hpat hkey hsep hr hne huniq hz hzr f hf
      ((Finset.univ \ {c}).filter key) (fun j hj => by
        rw [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_singleton] at hj
        exact ⟨hj.2, hj.1.2⟩) ow iw hw (fun k hk => by
          by_cases hkc : k = c
          · rw [hkc, ite_eq_right fun h => (Finset.mem_sdiff.1 (Finset.mem_filter.1 h).1).2
              (Finset.mem_singleton_self c)]
            exact hwc
          · rw [ite_eq_left (Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨Finset.mem_univ k,
              fun h => hkc (Finset.mem_singleton.1 h)⟩, hk⟩)]
            exact hwr k hk hkc)
    have hprod : κ (posVal cond pos (keySetLetters κ key c r pos B sO sI) (sO o) (sI i)) = ∏ j, f j := by
      unfold posVal
      rw [ite_eq_left (hpat o i hne), map_prod]
      exact Finset.prod_congr rfl fun j _ => (hfdef j).symm
    rw [hprod, Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ c),
      ← Finset.prod_filter_mul_prod_filter_not (Finset.univ \ {c}) key,
      Finset.prod_eq_one fun j hj => hfn j (Finset.mem_filter.1 hj).2, mul_one, hfc]
    exact htel.symm

end KeySet

end SymPlGH.Evaluation.Ordinary.TypedRecord
