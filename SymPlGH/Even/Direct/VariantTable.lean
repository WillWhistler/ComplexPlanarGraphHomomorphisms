module

public import SymPlGH.Even.Direct.PassageTable

/-!
# The variant codes of a replay table

Lemmas 13.19 and 14.24: the output permutation and the local
primary index sit at the incoming end, with the dual index given by the outgoing end. The scalar recursion on `Blocks`
serves for the word equation of the variants: take `R = 𝒱`, `n = dim D` and any numbering `e : R × [n] ≃ [m]`, and the
block `h̃^x_((t,j),(r,i)) = [t = σ_x r] (h_r^x)_(j i)`.

For a finite type `R` of labels, a permutation `s x` of `R` for every letter and blocks `h r` of a code at every
label, the packed code reads the copy `r` at the input and the copy `s x r` at the output of the letter `x`, on the
numbering `e`. Its word block is the routed fold of the copies along the word (`packed_word`). It is a magic array
(`packed_magic`), with the mates on the dual letters when the dual letter has the inverse permutation
(`packed_mate`). The stored maps between two lifts of Lemma 13.25 compose, cross and bend (`store`, `split`,
`cross`, `bend`).

* `ReplayTable.VariantCodes`: the copies of one code of a replay table labelled by a finite type, with their passages
  through the letters and the permutation of the labels by every letter; `packedPass`, with its magic and mate laws.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.PackedCodes

open SymPlGH.Record.Direct

variable {R : Type}
section
variable {K : Type} [DecidableEq R] [CommRing K] {n m : ℕ}
variable (e : (R × Fin n) ≃ Fin m) (s : Letter → Equiv.Perm R) (h : R → Blocks K)

/-- The label at the end of a word read from the label `r` at its start. -/
def finish : Word → R → R
  | [], r => r
  | x :: w, r => finish w (s x r)

/-- **The routed fold** of the blocks along a word: each letter is read at the label reached so far. -/
def routed : Word → R → Fin n → Fin n → List ℕ → List ℕ → K
  | [], _, j, i, [], [] => if j = i then 1 else 0
  | x :: w, r, j, i, b :: v, a :: u =>
      ∑ k : Fin n, h r x k i b a * routed w (s x r) j k v u
  | _, _, _, _, _, _ => 0

/-- **The packed code** (for Lemma 14.13): `h̃^x_((t,j),(r,i)) = [t = s x r] (h r x)_(j i)` on the numbering
`e`. -/
def packed : Blocks K := fun x j i b a =>
  if hj : j < m then
    if hi : i < m then
      let p := e.symm ⟨j,hj⟩
      let q := e.symm ⟨i,hi⟩
      if p.1 = s x q.1 then h q.1 x p.2 q.2 b a else 0
    else 0
  else 0

/-- The entries of the packed table, in closed form. -/
theorem packed_entry (x : Letter) (t r : R) (j i : Fin n) (b a : ℕ) :
    packed e s h x (e (t,j)) (e (r,i)) b a =
      if t = s x r then h r x j i b a else 0 := by
  simp [packed]

end

/-- The relabelling of the copies by a permutation of the labels. -/
def relabel {I : Type} (a : Equiv.Perm R) : Equiv.Perm (R × I) :=
  Equiv.prodCongr a (Equiv.refl I)

variable {I : Type} (a b d u : Equiv.Perm R) (g l : Equiv.Perm (R × I))

/-- **The stored map between two lifts** (Lemma 13.25): `A_a⁻¹ g A_b`. -/
def store := (relabel a)⁻¹ * g * relabel b

/-- Stored maps compose at the shared lift. -/
theorem split : store a b g * store b d l = store a d (g * l) := by
  simp [store, mul_assoc]

/-- A common relabelling of both lifts and of the map leaves the stored map unchanged. -/
theorem cross : store (u * a) (u * b) (relabel u * g * (relabel u)⁻¹) =
    store a b g := by
  have mul (x : Equiv.Perm R) :
      relabel (I := I) (u * x) = relabel u * relabel x := rfl
  simp [store, mul, mul_assoc]

/-- The inverse of a stored map is stored with the lifts exchanged. -/
theorem bend : (store a b g)⁻¹ = store b a g⁻¹ := by
  simp [store, mul_assoc]

end SymPlGH.Record.Direct.PackedCodes

namespace SymPlGH.Record.Direct.PackedCodes

open SymPlGH.Record.Direct

variable {R K : Type} [DecidableEq R] [Field K] {n m : ℕ}
variable (e : (R × Fin n) ≃ Fin m) (s : Letter → Equiv.Perm R) (h : R → Blocks K)
variable (dim : ℕ → ℕ) (L : List ℕ)

omit [DecidableEq R] in
/-- Every index of the packed code is the number of a label and an index of the code. -/
theorem index_cases (i : ℕ) (hi : i < m) :
    ∃ (r : R) (a : Fin n), i = (e (r,a)).val :=
  ⟨(e.symm ⟨i,hi⟩).1, (e.symm ⟨i,hi⟩).2, by simp⟩

/-- **The mates of the packed code**: the dual letter has the inverse permutation and the mates of the blocks at
the matched labels. -/
theorem packed_mate
    (inv : ∀ x : Letter, x.1 ∈ L → s (x.1,!x.2) = (s x)⁻¹)
    (mate : ∀ (x : Letter), x.1 ∈ L → ∀ r j i a b,
      h (s x r) (x.1,!x.2) j i a b = h r x i j b a)
    (x : Letter) (hx : x.1 ∈ L) (j i a b : ℕ) :
    packed e s h (x.1,!x.2) j i a b = packed e s h x i j b a := by
  by_cases hj : j < m
  · by_cases hi : i < m
    · obtain ⟨r,k,rfl⟩ := index_cases e j hj
      obtain ⟨t,l,rfl⟩ := index_cases e i hi
      rw [packed_entry, packed_entry, inv x hx]
      by_cases ht : t = s x r
      · subst t
        simp [mate x hx]
      · have hn : r ≠ (s x)⁻¹ t := fun z => ht (by rw [z]; simp)
        rw [ite_eq_right hn, ite_eq_right ht]
    · simp [packed, hi, hj]
  · simp [packed, hj]

variable [Fintype R]
/-- **The packed code is a magic array** when the blocks at every label are. -/
theorem packed_magic [StarRing K] (H : ∀ r, MagicBlocks dim L n (h r)) :
    MagicBlocks dim L m (packed e s h) where
  idempotent x hx j i hj hi a b ha hb := by
    obtain ⟨r,k,rfl⟩ := index_cases e i hi
    obtain ⟨t,l,rfl⟩ := index_cases e j hj
    by_cases ht : t = s x r
    · simpa [packed_entry, ht] using (H r).idempotent x hx l k l.isLt k.isLt a b ha hb
    · simp [packed_entry, ht]
  selfAdjoint x hx j i a b := by
    simp only [packed]
    split_ifs <;> first | exact (H _).selfAdjoint x hx _ _ _ _ | exact star_zero _
  orthogonal x hx j k i hj hk hi hjk a b ha hb := by
    obtain ⟨r,p,rfl⟩ := index_cases e i hi
    obtain ⟨t,l,rfl⟩ := index_cases e j hj
    obtain ⟨u,q,rfl⟩ := index_cases e k hk
    by_cases ht : t = s x r
    · by_cases hu : u = s x r
      · subst u; subst t
        have hl : l.val ≠ q.val := fun z => hjk (by rw [Fin.ext z])
        simpa [packed_entry] using (H r).orthogonal x hx l q p l.isLt q.isLt p.isLt hl a b ha hb
      · simp [packed_entry, hu]
    · simp [packed_entry, ht]
  rowOrthogonal x hx j i k hj hi hk a b ha hb := by
    obtain ⟨t,l,rfl⟩ := index_cases e j hj
    obtain ⟨r,p,rfl⟩ := index_cases e i hi
    obtain ⟨u,q,rfl⟩ := index_cases e k hk
    by_cases ht : t = s x r
    · subst t
      by_cases hu : r = u
      · subst u
        simpa [packed_entry, ← Fin.ext_iff] using
          (H r).rowOrthogonal x hx l p q l.isLt p.isLt q.isLt a b ha hb
      · simp [packed_entry, ← Fin.ext_iff, hu]
    · simp [packed_entry, ht]
  column x hx i hi a b ha hb := by
    obtain ⟨r,p,rfl⟩ := index_cases e i hi
    rw [← e.sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single (s x r)]
    · simpa [packed_entry] using (H r).column x hx p p.isLt a b ha hb
    · intro t _ ht; simp [packed_entry, ht]
    · simp
  row x hx j hj a b ha hb := by
    obtain ⟨t,p,rfl⟩ := index_cases e j hj
    obtain ⟨r,rfl⟩ := (s x).surjective t
    rw [← e.sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single r]
    · simpa [packed_entry] using (H r).row x hx p p.isLt a b ha hb
    · intro u _ hu; simp [packed_entry, Ne.symm hu]
    · simp

/-- Two consecutive packed blocks route the label through both letters. -/
theorem packed_two (x y : Letter) (r t : R) (i j : Fin n) (b a d c : ℕ) :
    (∑ k : Fin m, packed e s h x k (e (r,i)) b a * packed e s h y (e (t,j)) k d c) =
    if t = s y (s x r) then
      ∑ k : Fin n, h r x k i b a * h (s x r) y j k d c else 0 := by
  rw [← e.sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single (s x r)]
  · by_cases ht : t = s y (s x r) <;> simp [packed_entry, ht]
  · intro u _ hu; simp [packed_entry, hu]
  · simp

end SymPlGH.Record.Direct.PackedCodes

namespace SymPlGH.Record.Direct

open SymPlGH.NativeOwner

/-- **The variant codes of a replay table** (for Lemma 14.13): the copies of the code `code` labelled by
a finite type, the passage of every copy through the old letters, and the permutation of the labels by every letter, the
dual letter permuting by the inverse; the passage of the copy `σ x r` through the dual letter is the mate of the passage
of the copy `r` through the letter. -/
structure ReplayTable.VariantCodes {K : Type} [Field K] [StarRing K] (T : ReplayTable K) where
  /-- The code whose copies are labelled. -/
  code : ℕ
  code_le : code ≤ T.codes
  /-- The labels of the copies. -/
  Label : Type
  [fintype : Fintype Label]
  [decEq : DecidableEq Label]
  /-- The permutation of the labels by a letter. -/
  perm : Letter → Equiv.Perm Label
  /-- The passage of each copy through the old letters. -/
  pass : Label → Blocks K
  /-- The size of the packed code. -/
  size : ℕ
  /-- The numbering of the packed code. -/
  index : Label × Fin (T.codeSize code) ≃ Fin size
  magic : ∀ r, MagicBlocks T.old.dim T.oldLetters (T.codeSize code) (pass r)
  dual : ∀ x : Letter, x.1 ∈ T.oldLetters → perm (x.1, !x.2) = (perm x)⁻¹
  mate : ∀ x : Letter, x.1 ∈ T.oldLetters → ∀ r j i a b, pass (perm x r) (x.1, !x.2) j i a b = pass r x i j b a

attribute [instance] ReplayTable.VariantCodes.fintype ReplayTable.VariantCodes.decEq

namespace ReplayTable.VariantCodes

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} (V : T.VariantCodes)

/-- **The packed code of the variants** (for Lemma 14.13). -/
abbrev packedPass : Blocks K := PackedCodes.packed V.index V.perm V.pass

end ReplayTable.VariantCodes

end SymPlGH.Record.Direct
