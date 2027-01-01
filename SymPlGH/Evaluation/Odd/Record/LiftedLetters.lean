module

public import SymPlGH.Evaluation.Odd.Record.Consistency
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedReindex

/-!
# The typed letters of an untyped alphabet and the twist laws

Lemmas 13.19 and 13.27, read in the labelled frame of Section 14, in its global
coordinates.

An untyped alphabet is carried by a record datum whose letters are typed (`LiftedLetters`): the untyped letter `a`
at the left lift `l` is the datum letter `lo l a`, of the dimension of `a`. An untyped word at a lift is a typed word
of the datum (`LiftedLetters.word`), with its coordinates identified letter by letter with those of the untyped word
(`LiftedLetters.wordEquiv`). The passage of an untyped letter at a lift is the passage of the datum through its typed
letter (`LiftedLetters.passage`), and the passage through an untyped word at a lift is the passage of the datum through
the typed word (`wordPassageAt_eq_reindex`). The reader of an untyped letter at a lift is the reader of its typed
letter (`LiftedLetters.liftedReader`).

The twist of the copies (`TwistLaws`) is a unitary representation `A` of the lifts on the regular summand by
automorphisms of its algebra that moves the slot action, `A_t α_g = α_(t g) A_t`. A node of twist `t` reads the
resolution through it (`twistedResolution`), and its list is `α_g A_t` (`storedList`); the lists compose in the
semidirect product (`storedList_mul`).

* `PassesAt`, `passesAt_wordPassageAt`, `RefPassage.cinv_passesAt`: a matrix on the reference that passes every
  letter from one lift to another with a fixed quotient passes every word.
* `TwistsLetters`, `passesAt_twistLetter`, `wordPassageAt_twist`: when the passage of every letter at the lift `d` is
  its passage at the lift `b` conjugated by `A (d⁻¹ b)`, the list `α_g A_t` with `t = d⁻¹ b` passes every word from
  `b` to `d`: `c_(w,d)^{-1} (1 ⊗ α_g A_t) c_(w,b) = α_g A_t ⊗ 1`.
* `TwistsReaders`: the reader of every letter at the lift `d` is its reader at the lift `b` conjugated by the twist of
  `d⁻¹ b`.
* `RecordDatum.trivialLetters`: the letters of the datum at the trivial lifts, of which the untyped constructions are
  the case.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

section Reindex

variable {𝕜 : Type} [CommRing 𝕜] {Λ : Type} [Fintype Λ] [DecidableEq Λ]

/-- Two passages with the same matrices are equal. -/
theorem RefPassage.ext_of {Y : Type} [Fintype Y] [DecidableEq Y] {P Q : RefPassage Λ Y 𝕜}
    (hc : P.c = Q.c) (hcinv : P.cinv = Q.cinv) : P = Q := by
  cases P
  cases Q
  simp only at hc hcinv
  subst hc hcinv
  rfl

/-- **Renumbering commutes with cabling.** -/
theorem RefPassage.reindex_cable {Y Y' V V' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']
    [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V'] (P : RefPassage Λ Y 𝕜) (Q : RefPassage Λ V 𝕜)
    (e : Y' ≃ Y) (f : V' ≃ V) :
    (P.reindex e).cable (Q.reindex f) = (P.cable Q).reindex (e.prodCongr f) := by
  refine RefPassage.ext_of ?_ ?_
  · ext ⟨⟨y, y'⟩, v⟩ ⟨u, ⟨z, z'⟩⟩
    simp only [RefPassage.cable_c_apply, RefPassage.reindex, Matrix.submatrix_apply, Prod.map,
      Equiv.prodCongr_apply, id_eq]
  · ext ⟨u, ⟨z, z'⟩⟩ ⟨⟨y, y'⟩, v⟩
    simp only [RefPassage.cable_cinv_apply, RefPassage.reindex, Matrix.submatrix_apply, Prod.map,
      Equiv.prodCongr_apply, id_eq]

end Reindex

variable {L : ExactFieldPresentation} (R : RecordDatum L)

/-- **The typed letters of an untyped alphabet in a record datum** (Section 14: the letters of the datum are the
pairs `(x, λ)`): the untyped letter `a` at the left lift `l` is the datum letter `lo l a`, of the
dimension of `a`, and the letters act on the lifts by `σ`. -/
structure LiftedLetters (n : ℕ) (H : Type) [Group H] where
  σ : Fin n → H
  dim : Fin n → ℕ
  lo : H → Fin n → Fin R.letters
  dim_lo : ∀ l a, R.letterDim (lo l a) = dim a

namespace LiftedLetters

open RecordDatum

variable {R} {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)

/-- **The typed word of an untyped word starting at a lift**: every letter at its own left lift. -/
def word : List (Fin n) → H → List (Fin R.letters)
  | [], _ => []
  | a :: w, l => T.lo l a :: word w (T.σ a * l)

/-- The coordinates of a typed letter are those of its untyped letter. -/
def letterEquiv (l : H) (a : Fin n) : Fin (R.letterDim (T.lo l a)) ≃ Fin (T.dim a) := finCongr (T.dim_lo l a)

/-- The coordinates of a typed word are those of its untyped word, letter by letter. -/
def wordEquiv : ∀ (w : List (Fin n)) (l : H), WordIdx R.letterDim (T.word w l) ≃ WordIdx T.dim w
  | [], _ => Equiv.refl _
  | a :: w, l => (T.letterEquiv l a).prodCongr (wordEquiv w (T.σ a * l))

/-- **The passage of an untyped letter at a lift**: the passage of the datum through its typed letter. -/
def passage (laws : R.Laws) (l : H) (a : Fin n) : RefPassage R.Reg (Fin (T.dim a)) L.K :=
  (R.refPassage laws (T.lo l a)).reindex (T.letterEquiv l a).symm

/-- **The passage through an untyped word at a lift is the passage of the datum through the typed word.** -/
theorem wordPassageAt_eq_reindex (laws : R.Laws) :
    ∀ (w : List (Fin n)) (l : H),
      wordPassageAt T.σ (T.passage laws) w l =
        (wordPassage (R.refPassage laws) (T.word w l)).reindex (T.wordEquiv w l).symm
  | [], _ => RefPassage.ext_of (by ext ⟨⟨⟩, a⟩ ⟨b, ⟨⟩⟩; rfl) (by ext ⟨a, ⟨⟩⟩ ⟨⟨⟩, b⟩; rfl)
  | a :: w, l => by
    change (T.passage laws l a).cable (wordPassageAt T.σ (T.passage laws) w (T.σ a * l)) =
      ((R.refPassage laws (T.lo l a)).cable (wordPassage (R.refPassage laws) (T.word w (T.σ a * l)))).reindex
        ((T.letterEquiv l a).prodCongr (T.wordEquiv w (T.σ a * l))).symm
    rw [wordPassageAt_eq_reindex laws w (T.σ a * l), passage, RefPassage.reindex_cable]
    rfl

/-- **The reader of an untyped letter at a lift**: the reader of its typed letter, when the typed letters of an
untyped letter have the same number of readers at every lift. -/
def liftedReader (readers : Fin n → ℕ) (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) (l : H) (a : Fin n)
    (i : Fin (readers a)) : Matrix (R.Reg × WordIdx T.dim [a]) (R.Reg × WordIdx T.dim [a]) L.K :=
  (R.wordReader (T.lo l a) (finCongr (hreaders l a).symm i)).submatrix (Prod.map id (T.wordEquiv [a] l).symm)
    (Prod.map id (T.wordEquiv [a] l).symm)

/-- **The readers of an untyped letter at a lift sum to the identity** (Lemma 15.17, the readers of
the typed letter). -/
theorem liftedReader_sum (laws : R.Laws) (readers : Fin n → ℕ)
    (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) (l : H) (a : Fin n) :
    ∑ i, T.liftedReader readers hreaders l a i = 1 := by
  have hsum : ∑ j, R.wordReader (T.lo l a) j = 1 := by
    have h := laws.reader_sum (T.lo l a)
    ext ⟨u, y, _⟩ ⟨u', y', _⟩
    have := congrFun (congrFun h (u, y)) (u', y')
    simp only [Matrix.sum_apply] at this
    simp [RecordDatum.wordReader, Matrix.sum_apply, this, Matrix.one_apply]
  have hre : ∑ i, R.wordReader (T.lo l a) (finCongr (hreaders l a).symm i) = 1 := by
    rw [← hsum]
    exact Fintype.sum_equiv (finCongr (hreaders l a).symm) _ _ fun _ => rfl
  unfold liftedReader
  rw [← submatrix_finset_sum, hre]
  exact Matrix.submatrix_one_equiv ((Equiv.refl R.Reg).prodCongr (T.wordEquiv [a] l).symm)

/-- **The typed word of a concatenation** is the concatenation of the typed words, the second at the lift after the
first. -/
theorem word_append : ∀ (u u' : List (Fin n)) (l : H), T.word (u ++ u') l = T.word u l ++ T.word u' (wordPerm T.σ u * l)
  | [], _, l => by simp [word]
  | a :: u, u', l => by
      change T.lo l a :: T.word (u ++ u') (T.σ a * l) =
        T.lo l a :: (T.word u (T.σ a * l) ++ T.word u' (wordPerm T.σ (a :: u) * l))
      rw [word_append u u' (T.σ a * l), wordPerm_cons, mul_assoc]

/-- The typed word of `u` at a lift has the length of `u`. -/
theorem length_word : ∀ (u : List (Fin n)) (l : H), (T.word u l).length = u.length
  | [], _ => rfl
  | a :: u, l => by
      change (T.word u (T.σ a * l)).length + 1 = u.length + 1
      rw [length_word u (T.σ a * l)]

end LiftedLetters

namespace RecordDatum

/-- **The letters of the datum at the trivial lifts**: every letter is its own typed letter. -/
@[reducible] def trivialLetters : LiftedLetters R R.letters Unit where
  σ := fun _ => 1
  dim := R.letterDim
  lo := fun _ a => a
  dim_lo := fun _ _ => rfl

variable {R}

/-- At the trivial lifts a typed word is the word itself. -/
theorem trivialLetters_word : ∀ (u : List (Fin R.letters)) (l : Unit), R.trivialLetters.word u l = u
  | [], _ => rfl
  | a :: u, l => by
      change a :: R.trivialLetters.word u _ = a :: u
      rw [trivialLetters_word u]

/-- At the trivial lifts the passage of a letter is its passage. -/
theorem trivialLetters_passage (laws : R.Laws) (l : Unit) (a : Fin R.letters) :
    R.trivialLetters.passage laws l a = R.refPassage laws a :=
  RefPassage.ext_of rfl rfl

/-- At the trivial lifts the passage through a word is its passage. -/
theorem trivialLetters_wordPassageAt (laws : R.Laws) (u : List (Fin R.letters)) (l : Unit) :
    wordPassageAt R.trivialLetters.σ (R.trivialLetters.passage laws) u l = wordPassage (R.refPassage laws) u := by
  have h : R.trivialLetters.passage laws = fun _ => R.refPassage laws := by
    funext l a
    exact R.trivialLetters_passage laws l a
  rw [h]
  exact wordPassageAt_const R.trivialLetters.σ (R.refPassage laws) u l

end RecordDatum

/-! ## Passing a matrix on the reference through a passage -/

section Passes

variable {𝕜 : Type} [CommRing 𝕜] {Λ : Type} [Fintype Λ] [DecidableEq Λ] {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **A matrix on the reference passes from one passage to another**: `c (X ⊗ 1) = (1 ⊗ X) c'`, at
`((y, v), (u, y'))`. -/
def PassesAt (c c' : Matrix (Y × Λ) (Λ × Y) 𝕜) (X : Matrix Λ Λ 𝕜) : Prop :=
  ∀ y v u y', ∑ s, c (y, v) (s, y') * X s u = ∑ s, X v s * c' (y, s) (u, y')

omit [DecidableEq Λ] in
/-- `X` passes at `(c, c')` exactly when `c (X ⊗ 1) = (1 ⊗ X) c'`. -/
theorem passesAt_iff (c c' : Matrix (Y × Λ) (Λ × Y) 𝕜) (X : Matrix Λ Λ 𝕜) :
    PassesAt c c' X ↔ c * (X ⊗ₖ (1 : Matrix Y Y 𝕜)) = ((1 : Matrix Y Y 𝕜) ⊗ₖ X) * c' := by
  have hL : ∀ y v u y', (c * (X ⊗ₖ (1 : Matrix Y Y 𝕜))) (y, v) (u, y') = ∑ s, c (y, v) (s, y') * X s u := by
    intro y v u y'
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_eq_single y']
    · simp [kroneckerMap_apply]
    · intro z _ hz
      simp [kroneckerMap_apply, hz]
    · simp
  have hR : ∀ y v u y', (((1 : Matrix Y Y 𝕜) ⊗ₖ X) * c') (y, v) (u, y') = ∑ s, X v s * c' (y, s) (u, y') := by
    intro y v u y'
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single y]
    · simp [kroneckerMap_apply]
    · intro z _ hz
      refine Finset.sum_eq_zero fun s _ => ?_
      simp [kroneckerMap_apply, Ne.symm hz]
    · simp
  constructor
  · intro h
    ext ⟨y, v⟩ ⟨u, y'⟩
    rw [hL, hR, h]
  · intro h y v u y'
    rw [← hL, ← hR, h]

/-- **Passing in the inverse form** (Section 14): a matrix that passes from `P'` to `P` satisfies
`c_P^{-1} (1 ⊗ X) c_P' = X ⊗ 1`. -/
theorem RefPassage.cinv_passesAt (P P' : RefPassage Λ Y 𝕜) (X : Matrix Λ Λ 𝕜) (h : PassesAt P.c P'.c X) :
    P.cinv * ((1 : Matrix Y Y 𝕜) ⊗ₖ X) * P'.c = X ⊗ₖ (1 : Matrix Y Y 𝕜) := by
  rw [Matrix.mul_assoc, ← (passesAt_iff _ _ _).mp h, ← Matrix.mul_assoc, P.cinv_c, Matrix.one_mul]

variable {n : ℕ} {dim : Fin n → ℕ} {H : Type} [Group H] (σ : Fin n → H)

/-- **A matrix that passes every letter from one lift to another with the quotient `t` passes every word** (the
passages of a word at two lifts have the same quotient at every letter: `(σ d)⁻¹ (σ b) = d⁻¹ b`). -/
theorem passesAt_wordPassageAt (P : H → ∀ a, RefPassage Λ (Fin (dim a)) 𝕜) (X : Matrix Λ Λ 𝕜) (t : H)
    (hP : ∀ (a : Fin n) (b d : H), d⁻¹ * b = t → PassesAt (P d a).c (P b a).c X) :
    ∀ (w : List (Fin n)) (b d : H), d⁻¹ * b = t →
      PassesAt (wordPassageAt σ P w d).c (wordPassageAt σ P w b).c X
  | [], _, _, _ => by
    intro y v u y'
    change ∑ s, (if v = s then (1 : 𝕜) else 0) * X s u = ∑ s, X v s * (if s = u then 1 else 0)
    simp
  | a :: w, b, d, h => by
    have hw := passesAt_wordPassageAt P X t hP w (σ a * b) (σ a * d) (by rw [_root_.mul_inv_rev, mul_assoc,
      inv_mul_cancel_left, h])
    have ha := hP a b d h
    rintro ⟨ya, yw⟩ v u ⟨za, zw⟩
    change ∑ s, ((P d a).cable (wordPassageAt σ P w (σ a * d))).c ((ya, yw), v) (s, (za, zw)) * X s u =
      ∑ s, X v s * ((P b a).cable (wordPassageAt σ P w (σ a * b))).c ((ya, yw), s) (u, (za, zw))
    simp only [RefPassage.cable_c_apply]
    calc ∑ s, (∑ t', (P d a).c (ya, t') (s, za) * (wordPassageAt σ P w (σ a * d)).c (yw, v) (t', zw)) * X s u
        = ∑ t', (wordPassageAt σ P w (σ a * d)).c (yw, v) (t', zw) * ∑ s, (P d a).c (ya, t') (s, za) * X s u := by
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t' _ => Finset.sum_congr rfl fun s _ => ?_
          ring
      _ = ∑ t', (wordPassageAt σ P w (σ a * d)).c (yw, v) (t', zw) * ∑ s, X t' s * (P b a).c (ya, s) (u, za) := by
          simp only [ha ya _ u za]
      _ = ∑ s, (∑ t', (wordPassageAt σ P w (σ a * d)).c (yw, v) (t', zw) * X t' s) * (P b a).c (ya, s) (u, za) := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t' _ => ?_
          ring
      _ = ∑ s, (∑ t', X v t' * (wordPassageAt σ P w (σ a * b)).c (yw, t') (s, zw)) * (P b a).c (ya, s) (u, za) := by
          simp only [hw yw v _ zw]
      _ = ∑ s, X v s * ∑ t', (P b a).c (ya, t') (u, za) * (wordPassageAt σ P w (σ a * b)).c (yw, s) (t', zw) := by
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t' _ => ?_
          ring

end Passes

/-! ## The twist laws and the twisted resolution -/

variable {H : Type} [Group H]

/-- **The twist laws** (Section 14): a unitary representation `A` of the lifts on the regular
summand by automorphisms of its algebra (the move of the copies preserves the frame product and the frame unit)
that moves the slot action by an action of the lifts on the slot permutations, `A_t α_g = α_(t g) A_t`. -/
structure TwistLaws (A : H → Matrix R.Reg R.Reg L.K) (act : H → R.Perms → R.Perms) : Prop where
  one : A 1 = 1
  mul : ∀ t u, A (t * u) = A t * A u
  adj_mul : ∀ t, R.adj (A t) * A t = 1
  slotAction : ∀ t g, A t * R.slotAction g = R.slotAction (act t g) * A t
  mul_hom : ∀ t, A t * R.mul = R.mul * (A t ⊗ₖ A t)
  unit_fix : ∀ t, A t *ᵥ R.unit = R.unit

/-- **The trivial twist**: the identity at every lift, the lifts acting trivially on the slot permutations. -/
theorem twistLaws_one : TwistLaws R (fun _ : H => (1 : Matrix R.Reg R.Reg L.K)) (fun _ g => g) where
  one := rfl
  mul := fun _ _ => (Matrix.mul_one 1).symm
  adj_mul := fun _ => by rw [R.adj_one_reg, Matrix.mul_one]
  slotAction := fun _ _ => by rw [Matrix.one_mul, Matrix.mul_one]
  mul_hom := fun _ => by rw [Matrix.one_kronecker_one, Matrix.one_mul, Matrix.mul_one]
  unit_fix := fun _ => Matrix.one_mulVec _

variable {R} {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms}

/-- Under twist laws, every twist matrix times its adjoint is the identity. -/
theorem TwistLaws.mul_adj (hA : TwistLaws R A act) (t : H) : A t * R.adj (A t) = 1 :=
  mul_eq_one_comm.mp (hA.adj_mul t)

/-- The adjoint of a twist is the twist of the inverse lift. -/
theorem TwistLaws.adj_eq (hA : TwistLaws R A act) (t : H) : R.adj (A t) = A t⁻¹ := by
  calc R.adj (A t) = R.adj (A t) * (A t * A t⁻¹) := by rw [← hA.mul, mul_inv_cancel, hA.one, Matrix.mul_one]
    _ = A t⁻¹ := by rw [← Matrix.mul_assoc, hA.adj_mul, Matrix.one_mul]

/-- The twist conjugates the slot action: `A_t^* α_g A_t = α_(t⁻¹ g)`. -/
theorem TwistLaws.adj_slotAction_mul (hA : TwistLaws R A act) (t : H) (g : R.Perms) :
    R.adj (A t) * R.slotAction g * A t = R.slotAction (act t⁻¹ g) := by
  rw [hA.adj_eq, hA.slotAction, Matrix.mul_assoc, ← hA.mul, inv_mul_cancel, hA.one, Matrix.mul_one]

variable (R) (A)

/-- **The twisted resolution** (Section 14): the resolution `Π_g` read through the twist `A_t` of
the second factor, `Π^t_g = (1 ⊗ A_t)^* Π_g (1 ⊗ A_t)`. -/
def twistedResolution (t : H) (g : R.Perms) : Matrix (R.Reg × R.Reg) (R.Reg × R.Reg) L.K :=
  R.adj ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ A t) * R.resolution g * ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ A t)

variable {R} {A}

/-- **The twisted resolution sums to the identity at every twist** (Lemma 13.27, `∑_g π_g^* π_g = 1`). -/
theorem twistedResolution_complete (laws : R.Laws) (hA : TwistLaws R A act) (t : H) :
    ∑ g, twistedResolution R A t g = 1 := by
  have hres : ∑ g, R.resolution g = 1 := laws.pi_complete
  unfold twistedResolution
  rw [← Finset.sum_mul, ← Finset.mul_sum, hres, Matrix.mul_one, R.adj_one_kronecker, ← mul_kronecker_mul,
    Matrix.one_mul, hA.adj_mul, Matrix.one_kronecker_one]

/-- **The list of a node** (Section 14): the slot permutation `g` after the twist `t`. -/
def storedList (R : RecordDatum L) (A : H → Matrix R.Reg R.Reg L.K) (g : R.Perms) (t : H) :
    Matrix R.Reg R.Reg L.K :=
  R.slotAction g * A t

/-- **The lists compose in the semidirect product** (Section 14):
`(α_g A_t)(α_g' A_t') = α_(g (t g')) A_(t t')`. -/
theorem storedList_mul (laws : R.Laws) (hA : TwistLaws R A act) (g g' : R.Perms) (t t' : H) :
    storedList R A g t * storedList R A g' t' = storedList R A (g * act t g') (t * t') :=
  R.slotAction_mul_twist_mul laws hA.mul hA.slotAction g g' t t'

/-! ## The twisted letters -/

variable {n : ℕ} (T : LiftedLetters R n H) (laws : R.Laws)

/-- The passage of a typed letter is the reindexed passage of its datum letter. -/
theorem LiftedLetters.passage_c_apply (l : H) (a : Fin n) (y : Fin (T.dim a)) (v u : R.Reg) (y' : Fin (T.dim a)) :
    (T.passage laws l a).c (y, v) (u, y') =
      R.passage (T.lo l a) ((T.letterEquiv l a).symm y, v) (u, (T.letterEquiv l a).symm y') := rfl

/-- **The slot action passes every typed letter at every lift** (rule 2 of Lemma 13.27). -/
theorem LiftedLetters.passesAt_slotAction (l : H) (a : Fin n) (g : R.Perms) :
    PassesAt (T.passage laws l a).c (T.passage laws l a).c (R.slotAction g) := by
  intro y v u y'
  simp only [LiftedLetters.passage_c_apply]
  exact laws.passage_slotAction (T.lo l a) g _ v u _

variable (A)

/-- **The typed letters are twisted by `A`** (Section 14): the passage of every letter at the lift `d` is its
passage at the lift `b` conjugated by the twist of `d⁻¹ b`. -/
def TwistsLetters : Prop :=
  ∀ (a : Fin n) (b d : H), (T.passage laws d a).c =
    ((1 : Matrix (Fin (T.dim a)) (Fin (T.dim a)) L.K) ⊗ₖ A (d⁻¹ * b)) * (T.passage laws b a).c *
      (R.adj (A (d⁻¹ * b)) ⊗ₖ (1 : Matrix (Fin (T.dim a)) (Fin (T.dim a)) L.K))

/-- **The readers of the typed letters are twisted by `A`** (Section 14 and Lemma 13.19): the reader of every
letter at the lift `d` is its reader at the lift `b` conjugated by the twist of `d⁻¹ b`. -/
def TwistsReaders (readers : Fin n → ℕ) (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) : Prop :=
  ∀ (a : Fin n) (b d : H) (i : Fin (readers a)),
    (A (d⁻¹ * b) ⊗ₖ (1 : Matrix (WordIdx T.dim [a]) (WordIdx T.dim [a]) L.K)) * T.liftedReader readers hreaders b a i =
      T.liftedReader readers hreaders d a i * (A (d⁻¹ * b) ⊗ₖ (1 : Matrix (WordIdx T.dim [a]) (WordIdx T.dim [a]) L.K))

/-- The letters of the datum at the trivial lifts are twisted by the trivial twist. -/
theorem twistsLetters_trivial (laws : R.Laws) :
    TwistsLetters (fun _ : Unit => (1 : Matrix R.Reg R.Reg L.K)) R.trivialLetters laws := fun a b d => by
  rw [R.adj_one_reg, Matrix.one_kronecker_one, Matrix.one_kronecker_one, Matrix.one_mul, Matrix.mul_one]

/-- The readers of the datum at the trivial lifts are twisted by the trivial twist. -/
theorem twistsReaders_trivial :
    TwistsReaders (fun _ : Unit => (1 : Matrix R.Reg R.Reg L.K)) R.trivialLetters R.readerCount (fun _ _ => rfl) :=
  fun a b d i => by
    rw [Matrix.one_kronecker_one, Matrix.one_mul, Matrix.mul_one]

variable {A} {T} {laws}

/-- **The list of a twist passes a twisted letter from `b` to `d`** (Section 14, one letter). -/
theorem passesAt_twistLetter (hT : TwistsLetters A T laws) (hA : TwistLaws R A act) (a : Fin n) (b d : H)
    (g : R.Perms) :
    PassesAt (T.passage laws d a).c (T.passage laws b a).c (storedList R A g (d⁻¹ * b)) := by
  rw [passesAt_iff]
  have hs := (passesAt_iff _ _ _).mp (T.passesAt_slotAction laws b a (act (d⁻¹ * b)⁻¹ g))
  have hconj : R.adj (A (d⁻¹ * b)) * storedList R A g (d⁻¹ * b) = R.slotAction (act (d⁻¹ * b)⁻¹ g) := by
    rw [storedList, ← Matrix.mul_assoc, hA.adj_slotAction_mul]
  have hback : A (d⁻¹ * b) * R.slotAction (act (d⁻¹ * b)⁻¹ g) = storedList R A g (d⁻¹ * b) := by
    rw [← hconj, ← Matrix.mul_assoc, hA.mul_adj, Matrix.one_mul]
  rw [hT a b d]
  calc ((1 : Matrix (Fin (T.dim a)) (Fin (T.dim a)) L.K) ⊗ₖ A (d⁻¹ * b)) * (T.passage laws b a).c *
        (R.adj (A (d⁻¹ * b)) ⊗ₖ (1 : Matrix (Fin (T.dim a)) (Fin (T.dim a)) L.K)) *
        (storedList R A g (d⁻¹ * b) ⊗ₖ (1 : Matrix (Fin (T.dim a)) (Fin (T.dim a)) L.K))
      = ((1 : Matrix (Fin (T.dim a)) (Fin (T.dim a)) L.K) ⊗ₖ A (d⁻¹ * b)) *
          ((T.passage laws b a).c *
            (R.slotAction (act (d⁻¹ * b)⁻¹ g) ⊗ₖ (1 : Matrix (Fin (T.dim a)) (Fin (T.dim a)) L.K))) := by
        rw [Matrix.mul_assoc _ _ (storedList R A g (d⁻¹ * b) ⊗ₖ _), ← mul_kronecker_mul, hconj, Matrix.one_mul,
          Matrix.mul_assoc]
    _ = ((1 : Matrix (Fin (T.dim a)) (Fin (T.dim a)) L.K) ⊗ₖ storedList R A g (d⁻¹ * b)) * (T.passage laws b a).c := by
        rw [hs, ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, hback]

/-- **The word identity of the twist** (Section 14): when the typed letters are twisted by `A`, the
list `α_g A_t` with `t = d⁻¹ b` passes every word from the lift `b` to the lift `d`,
`c_(w,d)^{-1} (1 ⊗ α_g A_t) c_(w,b) = α_g A_t ⊗ 1`. -/
theorem wordPassageAt_twist (hT : TwistsLetters A T laws) (hA : TwistLaws R A act) (w : List (Fin n)) (b d : H)
    (g : R.Perms) :
    (wordPassageAt T.σ (T.passage laws) w d).cinv *
        ((1 : Matrix (WordIdx T.dim w) (WordIdx T.dim w) L.K) ⊗ₖ storedList R A g (d⁻¹ * b)) *
        (wordPassageAt T.σ (T.passage laws) w b).c =
      storedList R A g (d⁻¹ * b) ⊗ₖ (1 : Matrix (WordIdx T.dim w) (WordIdx T.dim w) L.K) := by
  refine RefPassage.cinv_passesAt _ _ _ (passesAt_wordPassageAt T.σ (T.passage laws) _ (d⁻¹ * b) ?_ w b d rfl)
  intro a b' d' h
  rw [← h]
  exact passesAt_twistLetter hT hA a b' d' g

end SymPlGH.Evaluation.Odd.Record
