module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeLiftsAvail
public import SymPlGH.Evaluation.Odd.Record.BendingDensityRead
public import SymPlGH.Evaluation.Odd.Record.Lift.LiftSlotCovariance

@[expose] public section

attribute [local simp] Function.swap

/-!
# The central elements passing the letters of a set, their algebras, and the atom read by the character

Lemmas 15.16 and 15.17 (a cut passes a passage when the two actions agree on the range used; the commutative adjoint
algebra of central multiplications is a product of fields, its primitive idempotents are self-adjoint, and at the
reading member the character suffices), Theorem 15.1 (the root `h` and the character `ζ_α` with `ζ_α(h) = 1`).

`LetterCentralOn R laws ls z`: `z` is central and its left and right cuts agree on the identity of every letter of the
set `ls`, so the cut by `z` passes those letters; `LetterCentral R laws` is the case of all the letters. These elements
form a unital commutative subalgebra of the centre closed under the involution (`letterCentral_prod`,
`letterCentral_add`, `letterCentral_smul`, `letterCentral_unit`, `letterCentral_star`), permuted by the slot
automorphisms (`letterCentral_slot`: the slot twist of an opened map carries the two cuts by `z` to the two cuts by
`α_g z` and fixes the identities). The two cuts of such an element agree on the identity of every word of letters of
the set (`LetterCentralOn.ocut_oid_eq_rcut`) and on every bimodule map out of such a word
(`ocut_eq_rcut_of_letterCentralOn`), so the passage of such a word commutes with its left multiplication
(`slotComm_word_of_letterCentral`): the equality of the two cuts on a bimodule map is the passing on its range.

A `LetterAlgebra R laws ls` is a star algebra of such elements stable under a group of slot moves (an algebra of
central multiplications: `LetterAlgebra.letterCentralAlgebra`); its atoms (`LetterAlgebra.IsAtom`) are its minimal
nonzero self-adjoint idempotents. All of them form one, stable under every move (`letterAlgebra`), with the atoms
`IsLetterAtomOn R laws ls` (`IsLetterAtom R laws` for all the letters). The slot moves of the group permute the atoms
(`isLetterAtom_slot`), and distinct atoms are orthogonal (`letterAtom_orth`). Below an idempotent of the algebra read as
`1` by the character, exactly one atom is read as `1` (`exists_letterAtom_below`, `letterAtom_eq_of_reading`; at the
root `exists_letterAtom_root`): the components of the algebra are its atoms; the character is multiplicative on the
centre and sums to `1` over the components, so it reads one component as `1`; that component meets the idempotent,
which the character reads as `1`, so it lies below it. Below such an idempotent also exactly one atom of all the
central elements passing the letters is read as `1` (`exists_isLetterAtomOn_below`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation}

/-- **The central elements passing the letters of a set** (Lemma 15.16, central cuts): central, with equal left and
right cuts on the identity of every letter of the set. -/
def LetterCentralOn (R : RecordDatum L) (laws : R.Laws) (ls : Set (Fin R.letters)) (z : R.Reg → L.K) : Prop :=
  R.IsCentral z ∧ ∀ b ∈ ls, ocut R z (oid laws [b]) = rcut laws z (oid laws [b])

/-- **The central elements passing every letter.** -/
abbrev LetterCentral (R : RecordDatum L) (laws : R.Laws) : (R.Reg → L.K) → Prop := R.LetterCentralOn laws Set.univ

variable {R : RecordDatum L} {laws : R.Laws} {ls : Set (Fin R.letters)}

/-! ### The algebra -/

/-- **Closed under products**: a central cut passes from one end of a letter to the other through the two actions. -/
theorem letterCentral_prod {z z' : R.Reg → L.K} (hz : R.LetterCentralOn laws ls z)
    (hz' : R.LetterCentralOn laws ls z') : R.LetterCentralOn laws ls (R.prod z z') := by
  refine ⟨R.isCentral_prod laws hz.1 hz'.1, fun b hb => ?_⟩
  rw [← ocut_ocut laws, hz'.2 b hb, ← rcut_ocut laws hz.1, hz.2 b hb, rcut_rcut hz.1 hz'.1]

/-- Elements central on the letters of a set are closed under addition. -/
theorem letterCentral_add {z z' : R.Reg → L.K} (hz : R.LetterCentralOn laws ls z) (hz' : R.LetterCentralOn laws ls z') :
    R.LetterCentralOn laws ls (z + z') := by
  refine ⟨?_, fun b hb => by rw [ocut_add_cuts, rcut_add_cuts, hz.2 b hb, hz'.2 b hb]⟩
  have h1 := hz.1
  have h2 := hz'.1
  unfold RecordDatum.IsCentral at h1 h2 ⊢
  rw [leftMul_add, h1, h2]
  ext i a
  simp only [RecordDatum.rightMul, Matrix.of_apply, Matrix.add_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Elements central on the letters of a set are closed under scalar multiplication. -/
theorem letterCentral_smul (c : L.K) {z : R.Reg → L.K} (hz : R.LetterCentralOn laws ls z) :
    R.LetterCentralOn laws ls (c • z) :=
  ⟨R.isCentral_smul c hz.1, fun b hb => by rw [ocut_smul_left, rcut_smul_left, hz.2 b hb]⟩

/-- The unit is central on the letters of every set. -/
theorem letterCentral_unit : R.LetterCentralOn laws ls R.unit :=
  ⟨isCentral_unit laws, fun b _ => by rw [ocut_unit laws, rcut_unit_left (obimod_oid laws [b]).1]⟩

/-- **Closed under the involution**: the adjoint of the equality of the two cuts on the identity of a letter. -/
theorem letterCentral_star {z : R.Reg → L.K} (hz : R.LetterCentralOn laws ls z) :
    R.LetterCentralOn laws ls (R.star z) := by
  refine ⟨R.star_central laws hz.1, fun b hb => ?_⟩
  have h := congrArg (oadj laws) (hz.2 b hb)
  rw [oadj_ocut laws hz.1 _ (obimod_oid laws [b]).2.1, oadj_rcut hz.1 _ (obimod_oid laws [b]).2.2,
    oadj_oid (laws := laws)] at h
  exact h

/-! ### Passing the words -/

/-- **The two cuts agree on the identity of every word of letters of the set**: the identity of `a w` is the tensor
product of the identities, and the cut passes from the left of `a` to its right, then through `w`. -/
theorem LetterCentralOn.ocut_oid_eq_rcut {z : R.Reg → L.K} (hz : R.LetterCentralOn laws ls z) :
    ∀ {w : List (Fin R.letters)}, (∀ b ∈ w, b ∈ ls) → ocut R z (oid laws w) = rcut laws z (oid laws w)
  | [], _ => (rcut_eq_ocut_of_nil hz.1 (obimod_oid laws [])).symm
  | a :: w, hw => by
    have e : oid laws (a :: w) = otensor laws (oid laws [a]) (oid laws w) := (otensor_oid_oid laws [a] w).symm
    rw [e, ← otensor_ocut_left laws hz.1, hz.2 a (hw a List.mem_cons_self),
      otensor_rcut_left laws hz.1 _ _ (leftLinear_oid laws w),
      LetterCentralOn.ocut_oid_eq_rcut hz fun b hb => hw b (List.mem_cons_of_mem a hb), otensor_rcut_right]

/-- **The two cuts agree on every bimodule map out of a word of the set**: the cut moves through the identity of the
source. -/
theorem ocut_eq_rcut_of_letterCentralOn {z : R.Reg → L.K} (hz : R.LetterCentralOn laws ls z)
    {u v : List (Fin R.letters)} (hu : ∀ b ∈ u, b ∈ ls) (f : R.OMap u v) (hf : R.OBimod laws f) :
    ocut R z f = rcut laws z f := by
  rw [← ocomp_oid_right laws f, ← ocomp_ocut_right laws hz.1 f (oid laws u) hf.1 hf.2.1, hz.ocut_oid_eq_rcut hu,
    ocomp_rcut hz.1 f (oid laws u) hf.1 (obimod_oid laws u)]

/-- **The passage of a word commutes with the left multiplication by a central element passing its letters**
(Section 15): `c_w (L_z ⊗ 1) = (1 ⊗ L_z) c_w`. The two cuts agree on the identity of the word, and the equality of the
two cuts on a bimodule map is the passing of the cut on its range (`passesOn_of_ocut_eq_rcut`). -/
theorem slotComm_word_of_letterCentral {z : R.Reg → L.K} (hz : R.LetterCentralOn laws ls z) (w : List (Fin R.letters))
    (hw : ∀ b ∈ w, b ∈ ls) : R.SlotComm (wordPassage (R.refPassage laws) w) (R.leftMul z) := by
  have h := passesOn_of_ocut_eq_rcut (obimod_oid laws w) (hz.ocut_oid_eq_rcut hw)
  rw [atUnit_oid laws] at h
  unfold PassesOn at h
  simp only [Matrix.one_mul] at h
  set P := wordPassage (R.refPassage laws) w
  show P.c * (R.leftMul z ⊗ₖ (1 : Matrix (WordIdx R.letterDim w) (WordIdx R.letterDim w) L.K)) =
    ((1 : Matrix (WordIdx R.letterDim w) (WordIdx R.letterDim w) L.K) ⊗ₖ R.leftMul z) * P.c
  calc P.c * (R.leftMul z ⊗ₖ (1 : Matrix (WordIdx R.letterDim w) (WordIdx R.letterDim w) L.K))
        = P.c * ((R.leftMul z ⊗ₖ (1 : Matrix (WordIdx R.letterDim w) (WordIdx R.letterDim w) L.K)) *
            (P.cinv * P.c)) := by rw [P.cinv_c, Matrix.mul_one]
    _ = P.c * ((R.leftMul z ⊗ₖ (1 : Matrix (WordIdx R.letterDim w) (WordIdx R.letterDim w) L.K)) * P.cinv) *
          P.c := by simp only [Matrix.mul_assoc]
    _ = P.c * (P.cinv * ((1 : Matrix (WordIdx R.letterDim w) (WordIdx R.letterDim w) L.K) ⊗ₖ R.leftMul z)) *
          P.c := by rw [h]
    _ = ((1 : Matrix (WordIdx R.letterDim w) (WordIdx R.letterDim w) L.K) ⊗ₖ R.leftMul z) * P.c := by
          rw [← Matrix.mul_assoc, P.c_cinv, Matrix.one_mul]

/-! ### The slot automorphisms -/

/-- **The slot automorphisms permute the central elements passing the letters of a set** (Lemmas 15.16 and 15.17: slot
arrows
act on the available supports): the slot twist of an opened map carries the two cuts by `z` to the two cuts by `α_g z`
and fixes the identities of the letters. -/
theorem letterCentral_slot (g : R.Perms) {z : R.Reg → L.K} (hz : R.LetterCentralOn laws ls z) :
    R.LetterCentralOn laws ls (R.slotAction g *ᵥ z) := by
  refine ⟨PhaseMember.isCentral_slotAction laws g hz.1, fun b hb => ?_⟩
  have h := congrArg (otwist laws g) (hz.2 b hb)
  rwa [otwist_ocut laws g hz.1, otwist_rcut laws g hz.1, otwist_oid] at h

/-! ### Algebras of central elements passing the letters -/

/-- **A star algebra of central elements passing the letters of a set, stable under a group of slot moves**
(Section 15): elements closed under products, sums, scalars, the unit, the involution and the slot automorphisms
of the group, all central and passing the letters of the set. -/
structure LetterAlgebra (R : RecordDatum L) (laws : R.Laws) (ls : Set (Fin R.letters)) where
  /-- The elements of the algebra. -/
  mem : (R.Reg → L.K) → Prop
  /-- The slot moves under which the algebra is stable. -/
  slots : Subgroup R.Perms
  letterCentral : ∀ {z}, mem z → R.LetterCentralOn laws ls z
  prod_mem : ∀ {z z'}, mem z → mem z' → mem (R.prod z z')
  add_mem : ∀ {z z'}, mem z → mem z' → mem (z + z')
  smul_mem : ∀ (c : L.K) {z}, mem z → mem (c • z)
  unit_mem : mem R.unit
  star_mem : ∀ {z}, mem z → mem (R.star z)
  slot_mem : ∀ {g}, g ∈ slots → ∀ {z}, mem z → mem (R.slotAction g *ᵥ z)

namespace LetterAlgebra

variable (P : R.LetterAlgebra laws ls)

/-- **An atom of the algebra**: a nonzero self-adjoint idempotent of it with no smaller one below it in it. -/
def IsAtom (c : R.Reg → L.K) : Prop :=
  P.mem c ∧ R.star c = c ∧ R.prod c c = c ∧ c ≠ 0 ∧
    ∀ z, P.mem z → R.star z = z → R.prod z z = z → R.prod c z = z → z = 0 ∨ z = c

variable {P}

/-- The members of a letter algebra are closed under subtraction. -/
theorem sub_mem {z z' : R.Reg → L.K} (hz : P.mem z) (hz' : P.mem z') : P.mem (z - z') := by
  rw [sub_eq_add_neg, ← neg_one_smul L.K z']
  exact P.add_mem hz (P.smul_mem _ hz')

variable (P) in
/-- **The algebra as an algebra of central multiplications.** -/
def letterCentralAlgebra : Subalgebra L.K (Matrix R.Reg R.Reg L.K) where
  carrier := {M | ∃ z, P.mem z ∧ M = R.leftMul z}
  mul_mem' := by
    rintro _ _ ⟨z, hz, rfl⟩ ⟨z', hz', rfl⟩
    exact ⟨R.prod z z', P.prod_mem hz hz', leftMul_mul_leftMul laws z z'⟩
  add_mem' := by
    rintro _ _ ⟨z, hz, rfl⟩ ⟨z', hz', rfl⟩
    exact ⟨z + z', P.add_mem hz hz', (leftMul_add z z').symm⟩
  algebraMap_mem' c :=
    ⟨c • R.unit, P.smul_mem c P.unit_mem, by
      rw [leftMul_smul, leftMul_unit laws, Algebra.algebraMap_eq_smul_one]⟩

/-- Left multiplication by `z` lies in the letter central algebra exactly when `z` is a member. -/
theorem leftMul_mem_letterCentralAlgebra {z : R.Reg → L.K} : R.leftMul z ∈ P.letterCentralAlgebra ↔ P.mem z := by
  constructor
  · rintro ⟨z', hz', h⟩
    rwa [leftMul_injective laws h]
  · exact fun hz => ⟨z, hz, rfl⟩

/-- The letter central algebra lies in the algebra of central multiplications. -/
theorem letterCentralAlgebra_le : P.letterCentralAlgebra ≤ centralMul laws := by
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨z, (P.letterCentral hz).1, rfl⟩

/-- The letter central algebra is closed under adjoints. -/
theorem adj_mem_letterCentralAlgebra : ∀ M ∈ P.letterCentralAlgebra, R.adj M ∈ P.letterCentralAlgebra := by
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨R.star z, P.star_mem hz, adj_leftMul' laws z⟩

end LetterAlgebra

variable (R laws ls) in
/-- **The central elements passing the letters of a set**, an algebra stable under every slot move. -/
def letterAlgebra : R.LetterAlgebra laws ls where
  mem := R.LetterCentralOn laws ls
  slots := ⊤
  letterCentral hz := hz
  prod_mem := letterCentral_prod
  add_mem := letterCentral_add
  smul_mem := letterCentral_smul
  unit_mem := letterCentral_unit
  star_mem := letterCentral_star
  slot_mem {g} _ _ hz := letterCentral_slot g hz

/-- **An atom of the central elements passing the letters of a set**: a nonzero self-adjoint idempotent with no smaller
one below it among them. -/
abbrev IsLetterAtomOn (R : RecordDatum L) (laws : R.Laws) (ls : Set (Fin R.letters)) : (R.Reg → L.K) → Prop :=
  (R.letterAlgebra laws ls).IsAtom

/-! ### The slot automorphisms and the atoms -/

/-- **The slot automorphisms of the group permute the atoms**: `α_g` is a unitary algebra automorphism preserving the
algebra, with inverse `α_{g⁻¹}`. -/
theorem isLetterAtom_slot {P : R.LetterAlgebra laws ls} {g : R.Perms} (hg : g ∈ P.slots) {c : R.Reg → L.K}
    (hc : P.IsAtom c) : P.IsAtom (R.slotAction g *ᵥ c) := by
  obtain ⟨hc_l, hcs, hcc, hc0, hmin⟩ := hc
  have hinv : ∀ y, R.slotAction g⁻¹ *ᵥ (R.slotAction g *ᵥ y) = y := fun y => by
    rw [Matrix.mulVec_mulVec, R.slotAction_inv_mul laws g, Matrix.one_mulVec]
  have hinv' : ∀ y, R.slotAction g *ᵥ (R.slotAction g⁻¹ *ᵥ y) = y := fun y => by
    rw [Matrix.mulVec_mulVec, R.slotAction_mul_inv laws g, Matrix.one_mulVec]
  refine ⟨P.slot_mem hg hc_l, ?_, ?_, ?_, fun z hz hzs hzz hle => ?_⟩
  · rw [← R.slotAction_star laws, hcs]
  · rw [← R.slotAction_prod laws, hcc]
  · intro h0
    apply hc0
    rw [← hinv c, h0, Matrix.mulVec_zero]
  · have hz' : P.mem (R.slotAction g⁻¹ *ᵥ z) := P.slot_mem (P.slots.inv_mem hg) hz
    have hzs' : R.star (R.slotAction g⁻¹ *ᵥ z) = R.slotAction g⁻¹ *ᵥ z := by
      rw [← R.slotAction_star laws, hzs]
    have hzz' : R.prod (R.slotAction g⁻¹ *ᵥ z) (R.slotAction g⁻¹ *ᵥ z) = R.slotAction g⁻¹ *ᵥ z := by
      rw [← R.slotAction_prod laws, hzz]
    have hle' : R.prod c (R.slotAction g⁻¹ *ᵥ z) = R.slotAction g⁻¹ *ᵥ z := by
      have h := congrArg (R.slotAction g⁻¹ *ᵥ ·) hle
      rwa [R.slotAction_prod laws, hinv c] at h
    rcases hmin _ hz' hzs' hzz' hle' with h | h
    · left
      rw [← hinv' z, h, Matrix.mulVec_zero]
    · right
      rw [← hinv' z, h]

/-- The product of two atoms is a self-adjoint idempotent of the algebra, below the first. -/
theorem letterAtom_prod {P : R.LetterAlgebra laws ls} {x y : R.Reg → L.K} (hx : P.IsAtom x) (hy : P.IsAtom y) :
    P.mem (R.prod x y) ∧ R.star (R.prod x y) = R.prod x y ∧
      R.prod (R.prod x y) (R.prod x y) = R.prod x y ∧ R.prod x (R.prod x y) = R.prod x y := by
  have hyc : R.IsCentral y := (P.letterCentral hy.1).1
  refine ⟨P.prod_mem hx.1 hy.1, ?_, ?_, ?_⟩
  · rw [star_prod laws, hx.2.1, hy.2.1, prod_comm_of_central hyc]
  · rw [R.prod_assoc laws, ← R.prod_assoc laws y, prod_comm_of_central hyc x, R.prod_assoc laws x y y, hy.2.2.1,
      ← R.prod_assoc laws, hx.2.2.1]
  · rw [← R.prod_assoc laws, hx.2.2.1]

/-- **Distinct atoms are orthogonal**: their product is an idempotent below both, zero or equal to each. -/
theorem letterAtom_orth {P : R.LetterAlgebra laws ls} {c c' : R.Reg → L.K} (hc : P.IsAtom c) (hc' : P.IsAtom c') :
    c = c' ∨ R.prod c c' = 0 := by
  obtain ⟨hL, hs, hi, hle⟩ := letterAtom_prod hc hc'
  obtain ⟨hL', hs', hi', hle'⟩ := letterAtom_prod hc' hc
  have hcomm : R.prod c' c = R.prod c c' := prod_comm_of_central (P.letterCentral hc'.1).1 c
  rw [hcomm] at hL' hs' hi' hle'
  rcases hc.2.2.2.2 _ hL hs hi hle with h | h
  · exact Or.inr h
  · rcases hc'.2.2.2.2 _ hL' hs' hi' hle' with h' | h'
    · exact Or.inr h'
    · exact Or.inl (h.symm.trans h')

/-! ### The atom read by the character -/

omit laws in
/-- The character is additive over finite sums. -/
theorem reading_sum_finset {ι : Type} (s : Finset ι) (f : ι → R.Reg → L.K) :
    ∑ i, R.reading i * (∑ u ∈ s, f u) i = ∑ u ∈ s, ∑ i, R.reading i * f u i := by
  simp only [Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

variable (laws) in
/-- **The atom read as `1` by the character below an idempotent of the algebra read as `1`** (Lemma 15.17 and Theorem
15.1): for an idempotent `h` of the algebra with `ζ_α(h) = 1`, some atom `c` of the algebra has `ζ_α(c) = 1` and
`h c = c`. The components of the algebra are its atoms (a component is the unit of a field of the
algebra, so it absorbs or kills each idempotent); the character is multiplicative on the centre, so it reads each
component as `0` or `1`, and as the components sum to the unit it reads one of them as `1`; that component `c` has
`ζ_α(c h) = 1`, so `c h ≠ 0` and `c h = c`. -/
theorem exists_letterAtom_below (P : R.LetterAlgebra laws ls) {h : R.Reg → L.K} (hh : P.mem h)
    (hhh : R.prod h h = h) (hζh : ∑ i, R.reading i * h i = 1) :
    ∃ c, P.IsAtom c ∧ R.prod h c = c ∧ ∑ i, R.reading i * c i = 1 := by
  classical
  have hA : P.letterCentralAlgebra ≤ centralMul laws := LetterAlgebra.letterCentralAlgebra_le
  obtain ⟨S⟩ := exists_algebraComponents laws hA LetterAlgebra.adj_mem_letterCentralAlgebra
  have hsum : ∑ u, ∑ i, R.reading i * S.supp u i = 1 := by
    rw [← reading_sum_finset, S.sum_eq, laws.reading_unit]
  obtain ⟨u, -, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ)
    (f := fun u => ∑ i, R.reading i * S.supp u i) (by rw [hsum]; exact one_ne_zero)
  have hu1 : ∑ i, R.reading i * S.supp u i = 1 := by
    have e : (∑ i, R.reading i * S.supp u i) * (∑ i, R.reading i * S.supp u i) =
        (∑ i, R.reading i * S.supp u i) * 1 := by
      rw [← laws.reading_mul _ _ (S.central u) (S.central u), S.idem u, mul_one]
    exact mul_left_cancel₀ hu e
  have hc_l : P.mem (S.supp u) := LetterAlgebra.leftMul_mem_letterCentralAlgebra.1 (S.mem u)
  have habs : ∀ z, P.mem z → R.prod z z = z → R.prod (S.supp u) z = 0 ∨ R.prod (S.supp u) z = S.supp u := by
    intro z hz hzz
    have hLzz : R.leftMul z * R.leftMul z = R.leftMul z := by rw [leftMul_mul_leftMul laws, hzz]
    rcases S.mul_idem_eq_zero_or hA u (LetterAlgebra.leftMul_mem_letterCentralAlgebra.2 hz) hLzz with e | e
    · left
      exact leftMul_injective laws (by rw [← leftMul_mul_leftMul laws, e, leftMul_zero])
    · right
      exact leftMul_injective laws (by rw [← leftMul_mul_leftMul laws, e])
  refine ⟨S.supp u, ⟨hc_l, S.star_eq u, S.idem u, S.ne_zero u, fun z hz _ hzz hcz => ?_⟩, ?_, hu1⟩
  · rcases habs z hz hzz with e | e
    · left
      rw [← hcz, e]
    · right
      rw [← hcz, e]
  · have hhc : R.IsCentral h := (P.letterCentral hh).1
    rcases habs h hh hhh with e | e
    · exfalso
      have e1 : ∑ i, R.reading i * R.prod (S.supp u) h i = 1 := by
        rw [laws.reading_mul _ _ (P.letterCentral hc_l).1 hhc, hu1, hζh, one_mul]
      rw [e] at e1
      simp at e1
    · rw [prod_comm_of_central hhc, e]

variable (laws) in
/-- **The atom of the central elements passing the letters read as `1` below an idempotent of an algebra of them read
as `1`**: an atom of all of them, by `exists_letterAtom_below`; it is the only one read as `1`
(`letterAtom_eq_of_reading`). -/
theorem exists_isLetterAtomOn_below {P : R.LetterAlgebra laws ls} {c : R.Reg → L.K} (hc : P.mem c)
    (hcc : R.prod c c = c) (hζ : ∑ i, R.reading i * c i = 1) :
    ∃ c₁, R.IsLetterAtomOn laws ls c₁ ∧ R.prod c c₁ = c₁ ∧ ∑ i, R.reading i * c₁ i = 1 :=
  exists_letterAtom_below laws (R.letterAlgebra laws ls) (P.letterCentral hc) hcc hζ

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
