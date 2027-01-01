module

public import SymPlGH.Evaluation.Odd.Record.MoritaLinesLift

/-!
# Letter lines along unitary changes of the letter coordinates

Lemma 13.23 (the reader ranges as sums of matrix bimodules over the reference) and
Section 14 (one fixed number field containing every fixed constant).

Record data on the reference of `C` whose letters are those of `C` read in other coordinates (`withLetters`): the
same reference, sorts, slots, letters, duals and sorts of the letters, new letter spaces, passages and readers, and any
coupons, cups and caps on the new letter spaces. When every letter is moved by a unitary `W a`, the passages and the
readers conjugated by it (`(W a ⊗ 1) c (1 ⊗ (W a)ᴴ)` and `(1 ⊗ W a) Θ (1 ⊗ (W a)ᴴ)`), the matrix units of the
reference are those of `C` (`ReferenceUnits.toWithLetters`), the reference acts on the moved letters as on the letters
of `C` moved by `1 ⊗ W a` (`lam_withLetters_mul`, `rho_withLetters_mul`), and the letter lines of `C` moved by
`1 ⊗ W a` are letter lines of the new data (`LetterLines.moved`). The entries of the matrix units and of the moved lines
lie in every subring of `ℂ` containing those of the matrix units, of the lines of `C` and of the unitaries
(`moritaEntries_moved_mem`): the lines of a datum in moved coordinates need no numbers beyond those of the lines in the
first coordinates and of the change of coordinates.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.ComplexRecordData

open Matrix SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker Matrix

variable (C : ComplexRecordData)

/-- **The record datum `C` with its letters read in other coordinates**: the reference, sorts, slots, letters and duals
of `C`, the sorts `ls'` of the letters, the letter spaces `Fin (d' a)`, the passages `P'` and readers `Rd'`, and the
coupons, cups and caps given on the new letter spaces. -/
abbrev withLetters (d' : Fin C.letters → ℕ) (ls' : Fin C.letters → C.sorts)
    (P' : (a : Fin C.letters) → Matrix (Fin (d' a) × Fin C.rdim) (Fin C.rdim × Fin (d' a)) ℂ)
    (Rd' : (a : Fin C.letters) → Fin (C.slots (ls' a)) →
      Matrix (Fin C.rdim × Fin (d' a)) (Fin C.rdim × Fin (d' a)) ℂ)
    (cps : ℕ) (cin cout : Fin cps → List (Fin C.letters))
    (cp : (k : Fin cps) → Matrix (WordIdx d' (cout k)) (WordIdx d' (cin k)) ℂ)
    (cu : (a : Fin C.letters) → Matrix (WordIdx d' [a, C.dual a]) (WordIdx d' []) ℂ)
    (ca : (a : Fin C.letters) → Matrix (WordIdx d' []) (WordIdx d' [C.dual a, a]) ℂ) : ComplexRecordData where
  sorts := C.sorts
  slots := C.slots
  rdim := C.rdim
  mul := C.mul
  unit := C.unit
  slotAction := C.slotAction
  letters := C.letters
  letterDim := d'
  dual := C.dual
  letterSort := ls'
  passage := P'
  reader := Rd'
  coupons := cps
  couponIn := cin
  couponOut := cout
  coupon := cp
  cup := cu
  cap := ca
  root := C.root
  reading := C.reading

variable {C} {d' : Fin C.letters → ℕ} {ls' : Fin C.letters → C.sorts}
  {P' : (a : Fin C.letters) → Matrix (Fin (d' a) × Fin C.rdim) (Fin C.rdim × Fin (d' a)) ℂ}
  {Rd' : (a : Fin C.letters) → Fin (C.slots (ls' a)) →
    Matrix (Fin C.rdim × Fin (d' a)) (Fin C.rdim × Fin (d' a)) ℂ}
  {cps : ℕ} {cin cout : Fin cps → List (Fin C.letters)}
  {cp : (k : Fin cps) → Matrix (WordIdx d' (cout k)) (WordIdx d' (cin k)) ℂ}
  {cu : (a : Fin C.letters) → Matrix (WordIdx d' [a, C.dual a]) (WordIdx d' []) ℂ}
  {ca : (a : Fin C.letters) → Matrix (WordIdx d' []) (WordIdx d' [C.dual a, a]) ℂ}

/-- **The matrix units of the reference serve the datum with moved letters**: the reference is that of `C`. -/
abbrev ReferenceUnits.toWithLetters (U : C.ReferenceUnits) :
    (C.withLetters d' ls' P' Rd' cps cin cout cp cu ca).ReferenceUnits where
  blocks := U.blocks
  size := U.size
  size_pos := U.size_pos
  unit := U.unit
  unit_mul := U.unit_mul
  unit_star := U.unit_star
  unit_sum := U.unit_sum
  unit_inner := U.unit_inner
  expand := U.expand
  algebraic := U.algebraic

/-- Moving a rectangular matrix across the Hermitian product. -/
theorem cinner_mulVec_rect {X Y : Type} [Fintype X] [Fintype Y] (A : Matrix X Y ℂ) (v : Y → ℂ) (w : X → ℂ) :
    cinner (A *ᵥ v) w = cinner v (Aᴴ *ᵥ w) := by
  simp only [cinner, mulVec, dotProduct, conjTranspose_apply, map_sum, map_mul, Finset.mul_sum,
    Finset.sum_mul, Complex.star_def]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The entries of `(1 ⊗ V) A`. -/
theorem one_kron_mul_apply {G Y Y' Z : Type} [Fintype G] [DecidableEq G] [Fintype Y] (V : Matrix Y' Y ℂ)
    (A : Matrix (G × Y) Z ℂ) (g : G) (y' : Y') (z : Z) :
    (((1 : Matrix G G ℂ) ⊗ₖ V) * A) (g, y') z = ∑ y, V y' y * A (g, y) z := by
  simp only [Matrix.mul_apply, kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- The entries of `A (Vᴴ ⊗ 1)`. -/
theorem mul_conjTranspose_kron_one_apply {X G Y Y' : Type} [Fintype G] [DecidableEq G] [Fintype Y]
    (V : Matrix Y' Y ℂ) (A : Matrix X (Y × G) ℂ) (x : X) (y'' : Y') (b : G) :
    (A * (Vᴴ ⊗ₖ (1 : Matrix G G ℂ))) x (y'', b) = ∑ y, A x (y, b) * Star.star (V y'' y) := by
  simp only [Matrix.mul_apply, kroneckerMap_apply, Matrix.one_apply, conjTranspose_apply, Fintype.sum_prod_type, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The entries of `A (1 ⊗ Vᴴ)`. -/
theorem mul_one_kron_conjTranspose_apply {X G Y Y' : Type} [Fintype G] [DecidableEq G] [Fintype Y]
    (V : Matrix Y' Y ℂ) (A : Matrix X (G × Y) ℂ) (x : X) (h : G) (y'' : Y') :
    (A * ((1 : Matrix G G ℂ) ⊗ₖ Vᴴ)) x (h, y'') = ∑ y, A x (h, y) * Star.star (V y'' y) := by
  simp only [Matrix.mul_apply, kroneckerMap_apply, Matrix.one_apply, conjTranspose_apply, Fintype.sum_prod_type, ite_mul,
    one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

/-- The right action through an inverse passage conjugated by `1 ⊗ V` is the right action conjugated by `1 ⊗ V`. -/
theorem rightActM_conj {G Y Y' : Type} [Fintype G] [DecidableEq G] [Fintype Y] [DecidableEq Y] [Fintype Y']
    [DecidableEq Y'] (m : Matrix G (G × G) ℂ) (c' : Matrix (G × Y) (Y × G) ℂ) (V : Matrix Y' Y ℂ) (w : G → ℂ) :
    rightActM m (((1 : Matrix G G ℂ) ⊗ₖ V) * c' * (Vᴴ ⊗ₖ (1 : Matrix G G ℂ))) w =
      ((1 : Matrix G G ℂ) ⊗ₖ V) * rightActM m c' w * ((1 : Matrix G G ℂ) ⊗ₖ Vᴴ) := by
  ext ⟨g, y'⟩ ⟨h, y''⟩
  rw [mul_one_kron_conjTranspose_apply]
  simp only [rightActM, Matrix.of_apply, one_kron_mul_apply, mul_conjTranspose_kron_one_apply]
  simp only [Finset.mul_sum, Finset.sum_mul, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun x => (x.2.2.1, x.2.2.2, x.1, x.2.1), fun z => (z.2.2.1, z.2.2.2, z.1, z.2.1),
    fun _ => rfl, fun _ => rfl⟩ _ _ (fun _ => by simp only [Equiv.coe_fn_mk]; ring)

/-! ## Moving the letters by unitaries -/

section Moved

variable (W : ∀ a, Matrix (Fin (d' a)) (Fin (C.letterDim a)) ℂ)
  (iso : ∀ a, (W a)ᴴ * W a = 1) (coiso : ∀ a, W a * (W a)ᴴ = 1)
  (hP : ∀ a, P' a = (W a ⊗ₖ (1 : Matrix (Fin C.rdim) (Fin C.rdim) ℂ)) * C.passage a *
    ((1 : Matrix (Fin C.rdim) (Fin C.rdim) ℂ) ⊗ₖ (W a)ᴴ))
  (hls : ∀ a, ls' a = C.letterSort a)
  (hR : ∀ a i, Rd' a i = ((1 : Matrix (Fin C.rdim) (Fin C.rdim) ℂ) ⊗ₖ W a) *
    C.reader a (Fin.cast (congrArg C.slots (hls a)) i) * ((1 : Matrix (Fin C.rdim) (Fin C.rdim) ℂ) ⊗ₖ (W a)ᴴ))

include iso in
/-- For an isometry `W a`, `(1 ⊗ (W a)ᴴ)(1 ⊗ W a) = 1`. -/
theorem kron_conjTranspose_mul_kron (a : Fin C.letters) :
    ((1 : Matrix (Fin C.rdim) (Fin C.rdim) ℂ) ⊗ₖ (W a)ᴴ) * ((1 : Matrix (Fin C.rdim) (Fin C.rdim) ℂ) ⊗ₖ W a) = 1 := by
  rw [← mul_kronecker_mul, Matrix.one_mul, iso a, one_kronecker_one]

include coiso in
/-- For a coisometry `W a`, `(1 ⊗ W a)(1 ⊗ (W a)ᴴ) = 1`. -/
theorem kron_mul_kron_conjTranspose (a : Fin C.letters) :
    ((1 : Matrix (Fin C.rdim) (Fin C.rdim) ℂ) ⊗ₖ W a) * ((1 : Matrix (Fin C.rdim) (Fin C.rdim) ℂ) ⊗ₖ (W a)ᴴ) = 1 := by
  rw [← mul_kronecker_mul, Matrix.one_mul, coiso a, one_kronecker_one]

/-- **The reference acts on the left on the moved letters as on the letters of `C` moved by `1 ⊗ W`.** -/
theorem lam_withLetters_mul (a : Fin C.letters) (z : Fin C.rdim → ℂ) :
    (C.withLetters d' ls' P' Rd' cps cin cout cp cu ca).lam a z * ((1 : Matrix (Fin C.rdim) (Fin C.rdim) ℂ) ⊗ₖ W a) =
      ((1 : Matrix (Fin C.rdim) (Fin C.rdim) ℂ) ⊗ₖ W a) * C.lam a z := by
  change (C.leftMul z ⊗ₖ (1 : Matrix (Fin (d' a)) (Fin (d' a)) ℂ)) * (1 ⊗ₖ W a) =
    (1 ⊗ₖ W a) * (C.leftMul z ⊗ₖ (1 : Matrix (Fin (C.letterDim a)) (Fin (C.letterDim a)) ℂ))
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]

include iso hP in
/-- **The reference acts on the right on the moved letters as on the letters of `C` moved by `1 ⊗ W`**: the right
action reads the inverse passage, conjugated by `1 ⊗ W`. -/
theorem rho_withLetters_mul (a : Fin C.letters) (z : Fin C.rdim → ℂ) :
    (C.withLetters d' ls' P' Rd' cps cin cout cp cu ca).rho a z * ((1 : Matrix (Fin C.rdim) (Fin C.rdim) ℂ) ⊗ₖ W a) =
      ((1 : Matrix (Fin C.rdim) (Fin C.rdim) ℂ) ⊗ₖ W a) * C.rho a z := by
  have hc : (P' a)ᴴ = ((1 : Matrix (Fin C.rdim) (Fin C.rdim) ℂ) ⊗ₖ W a) * (C.passage a)ᴴ *
      ((W a)ᴴ ⊗ₖ (1 : Matrix (Fin C.rdim) (Fin C.rdim) ℂ)) := by
    rw [hP a, conjTranspose_mul, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_kronecker,
      conjTranspose_one, conjTranspose_conjTranspose, Matrix.mul_assoc]
  change rightActM C.mul (P' a)ᴴ z * _ = _ * rightActM C.mul (C.passage a)ᴴ z
  rw [hc, rightActM_conj, Matrix.mul_assoc _ ((1 : Matrix (Fin C.rdim) (Fin C.rdim) ℂ) ⊗ₖ (W a)ᴴ),
    kron_conjTranspose_mul_kron W iso a, Matrix.mul_one]

include iso in
/-- Applying `1 ⊗ W a` with `W a` an isometry preserves the inner product. -/
theorem cinner_kron_mulVec (a : Fin C.letters) (v v' : Fin C.rdim × Fin (C.letterDim a) → ℂ) :
    cinner (((1 : Matrix (Fin C.rdim) (Fin C.rdim) ℂ) ⊗ₖ W a) *ᵥ v)
      (((1 : Matrix (Fin C.rdim) (Fin C.rdim) ℂ) ⊗ₖ W a) *ᵥ v') = cinner v v' := by
  rw [cinner_mulVec_rect, mulVec_mulVec, conjTranspose_kronecker, conjTranspose_one,
    kron_conjTranspose_mul_kron W iso a, one_mulVec]

include iso hR in
/-- The conjugated reader applied after `1 ⊗ W a` is `1 ⊗ W a` applied after the original reader. -/
theorem reader_kron_mulVec (a : Fin C.letters) (i : Fin (C.slots (ls' a)))
    (v : Fin C.rdim × Fin (C.letterDim a) → ℂ) :
    Rd' a i *ᵥ (((1 : Matrix (Fin C.rdim) (Fin C.rdim) ℂ) ⊗ₖ W a) *ᵥ v) =
      ((1 : Matrix (Fin C.rdim) (Fin C.rdim) ℂ) ⊗ₖ W a) *ᵥ
        (C.reader a (Fin.cast (congrArg C.slots (hls a)) i) *ᵥ v) := by
  rw [hR, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc _ ((1 : Matrix (Fin C.rdim) (Fin C.rdim) ℂ) ⊗ₖ (W a)ᴴ),
    kron_conjTranspose_mul_kron W iso a, Matrix.mul_one]

include iso in
/-- For an isometry `W a`, `(1 ⊗ (W a)ᴴ)` undoes `(1 ⊗ W a)` on vectors. -/
theorem kron_conjTranspose_mulVec_kron (a : Fin C.letters) (v : Fin C.rdim × Fin (C.letterDim a) → ℂ) :
    ((1 : Matrix (Fin C.rdim) (Fin C.rdim) ℂ) ⊗ₖ (W a)ᴴ) *ᵥ (((1 : Matrix (Fin C.rdim) (Fin C.rdim) ℂ) ⊗ₖ W a) *ᵥ v) =
      v := by
  rw [mulVec_mulVec, kron_conjTranspose_mul_kron W iso a, one_mulVec]

include coiso in
/-- For a coisometry `W a`, `(1 ⊗ W a)` undoes `(1 ⊗ (W a)ᴴ)` on vectors. -/
theorem kron_mulVec_kron_conjTranspose (a : Fin C.letters) (v : Fin C.rdim × Fin (d' a) → ℂ) :
    ((1 : Matrix (Fin C.rdim) (Fin C.rdim) ℂ) ⊗ₖ W a) *ᵥ (((1 : Matrix (Fin C.rdim) (Fin C.rdim) ℂ) ⊗ₖ (W a)ᴴ) *ᵥ v) =
      v := by
  rw [mulVec_mulVec, kron_mul_kron_conjTranspose W coiso a, one_mulVec]

include iso coiso hP hR in
/-- **The letter lines in moved coordinates** (Lemma 13.23): the lines of `C` moved by `1 ⊗ W a` are letter lines of
the datum whose letters are moved by the unitaries `W a`, at the same matrix units. -/
def LetterLines.moved (U : C.ReferenceUnits) (M : C.LetterLines U) (alg : ∀ a p q, W a p q ∈ algebraicImage) :
    (C.withLetters d' ls' P' Rd' cps cin cout cp cu ca).LetterLines U.toWithLetters where
  mult a i := M.mult a (Fin.cast (congrArg C.slots (hls a)) i)
  line a i b c μ j k := ((1 : Matrix (Fin C.rdim) (Fin C.rdim) ℂ) ⊗ₖ W a) *ᵥ
    M.line a (Fin.cast (congrArg C.slots (hls a)) i) b c μ j k
  line_reader a i b c μ j k := by
    change Rd' a i *ᵥ _ = _
    rw [reader_kron_mulVec W iso hls hR, M.line_reader]
  line_left a i b c μ j k b' j' j'' := by
    change (C.withLetters d' ls' P' Rd' cps cin cout cp cu ca).lam a (U.unit b' j' j'') *ᵥ _ = _
    rw [mulVec_mulVec, lam_withLetters_mul W, ← mulVec_mulVec, M.line_left]
    split_ifs <;> simp
  line_right a i b c μ j k c' k' k'' := by
    change (C.withLetters d' ls' P' Rd' cps cin cout cp cu ca).rho a (U.unit c' k' k'') *ᵥ _ = _
    rw [mulVec_mulVec, rho_withLetters_mul W iso hP, ← mulVec_mulVec, M.line_right]
    split_ifs <;> simp
  line_orthonormal a i b c μ j k b' c' μ' j' k' := by
    rw [cinner_kron_mulVec W iso, M.line_orthonormal]
  reader_expand a i v := by
    have hv := kron_mulVec_kron_conjTranspose W coiso a v
    have key : ∀ (b c : Fin U.blocks) (μ : Fin (M.mult a (Fin.cast (congrArg C.slots (hls a)) i) b c))
        (j : Fin (U.size b)) (k : Fin (U.size c)),
        cinner (((1 : Matrix (Fin C.rdim) (Fin C.rdim) ℂ) ⊗ₖ W a) *ᵥ
            M.line a (Fin.cast (congrArg C.slots (hls a)) i) b c μ j k) v =
          cinner (M.line a (Fin.cast (congrArg C.slots (hls a)) i) b c μ j k)
            (((1 : Matrix (Fin C.rdim) (Fin C.rdim) ℂ) ⊗ₖ (W a)ᴴ) *ᵥ v) := by
      intro b c μ j k
      rw [cinner_mulVec_rect, conjTranspose_kronecker, conjTranspose_one]
    calc Rd' a i *ᵥ v
        = Rd' a i *ᵥ (((1 : Matrix (Fin C.rdim) (Fin C.rdim) ℂ) ⊗ₖ W a) *ᵥ
            (((1 : Matrix (Fin C.rdim) (Fin C.rdim) ℂ) ⊗ₖ (W a)ᴴ) *ᵥ v)) := by rw [hv]
      _ = ((1 : Matrix (Fin C.rdim) (Fin C.rdim) ℂ) ⊗ₖ W a) *ᵥ
            (C.reader a (Fin.cast (congrArg C.slots (hls a)) i) *ᵥ
              (((1 : Matrix (Fin C.rdim) (Fin C.rdim) ℂ) ⊗ₖ (W a)ᴴ) *ᵥ v)) :=
          reader_kron_mulVec W iso hls hR a i _
      _ = _ := by
          rw [M.reader_expand]
          simp only [mulVec_sum, mulVec_smul, key]
  line_corner a i b c v hR' hL hρ := by
    have hv := kron_mulVec_kron_conjTranspose W coiso a v
    have back := kron_conjTranspose_mulVec_kron W iso a
    set u := ((1 : Matrix (Fin C.rdim) (Fin C.rdim) ℂ) ⊗ₖ (W a)ᴴ) *ᵥ v with hu
    have hRu : C.reader a (Fin.cast (congrArg C.slots (hls a)) i) *ᵥ u = u := by
      have h1 : Rd' a i *ᵥ v = v := hR'
      rw [← hv, reader_kron_mulVec W iso hls hR] at h1
      have h2 := congrArg (fun x => ((1 : Matrix (Fin C.rdim) (Fin C.rdim) ℂ) ⊗ₖ (W a)ᴴ) *ᵥ x) h1
      simp only [back] at h2
      exact h2
    have hLu : C.lam a (U.unit b (U.first b) (U.first b)) *ᵥ u = u := by
      have h1 : (C.withLetters d' ls' P' Rd' cps cin cout cp cu ca).lam a (U.unit b (U.first b) (U.first b)) *ᵥ v =
          v := hL
      rw [← hv, mulVec_mulVec, lam_withLetters_mul W, ← mulVec_mulVec] at h1
      have h2 := congrArg (fun x => ((1 : Matrix (Fin C.rdim) (Fin C.rdim) ℂ) ⊗ₖ (W a)ᴴ) *ᵥ x) h1
      simp only [back] at h2
      exact h2
    have hρu : C.rho a (U.unit c (U.first c) (U.first c)) *ᵥ u = u := by
      have h1 : (C.withLetters d' ls' P' Rd' cps cin cout cp cu ca).rho a (U.unit c (U.first c) (U.first c)) *ᵥ v =
          v := hρ
      rw [← hv, mulVec_mulVec, rho_withLetters_mul W iso hP, ← mulVec_mulVec] at h1
      have h2 := congrArg (fun x => ((1 : Matrix (Fin C.rdim) (Fin C.rdim) ℂ) ⊗ₖ (W a)ᴴ) *ᵥ x) h1
      simp only [back] at h2
      exact h2
    have e := M.line_corner a (Fin.cast (congrArg C.slots (hls a)) i) b c u hRu hLu hρu
    have key : ∀ μ, cinner (((1 : Matrix (Fin C.rdim) (Fin C.rdim) ℂ) ⊗ₖ W a) *ᵥ
        M.line a (Fin.cast (congrArg C.slots (hls a)) i) b c μ (U.first b) (U.first c)) v =
          cinner (M.line a (Fin.cast (congrArg C.slots (hls a)) i) b c μ (U.first b) (U.first c)) u :=
      fun μ => by rw [cinner_mulVec_rect, conjTranspose_kronecker, conjTranspose_one]
    change v = ∑ μ, cinner (((1 : Matrix (Fin C.rdim) (Fin C.rdim) ℂ) ⊗ₖ W a) *ᵥ
      M.line a (Fin.cast (congrArg C.slots (hls a)) i) b c μ (U.first b) (U.first c)) v •
        (((1 : Matrix (Fin C.rdim) (Fin C.rdim) ℂ) ⊗ₖ W a) *ᵥ
          M.line a (Fin.cast (congrArg C.slots (hls a)) i) b c μ (U.first b) (U.first c))
    simp only [key]
    calc v = ((1 : Matrix (Fin C.rdim) (Fin C.rdim) ℂ) ⊗ₖ W a) *ᵥ u := hv.symm
      _ = _ := by
          conv_lhs => rw [e]
          simp only [mulVec_sum, mulVec_smul]
  algebraic a i b c μ j k p := by
    have hW : AlgMat ((1 : Matrix (Fin C.rdim) (Fin C.rdim) ℂ) ⊗ₖ W a) := fun x y => by
      rw [kroneckerMap_apply, Matrix.one_apply]
      split_ifs
      · rw [one_mul]; exact alg a _ _
      · rw [zero_mul]; exact Subring.zero_mem _
    exact algMat_mulVec hW (M.algebraic a _ b c μ j k) p

end Moved

/-! ## The entries of the moved lines -/

/-- **The entries of the matrix units and of the moved lines lie in every subring containing those of the matrix
units, of the lines of `C` and of the changes of coordinates** (for Lemma 14.32). -/
theorem moritaEntries_moved_mem (W : ∀ a, Matrix (Fin (d' a)) (Fin (C.letterDim a)) ℂ)
    (iso : ∀ a, (W a)ᴴ * W a = 1) (coiso : ∀ a, W a * (W a)ᴴ = 1)
    (hP : ∀ a, P' a = (W a ⊗ₖ (1 : Matrix (Fin C.rdim) (Fin C.rdim) ℂ)) * C.passage a *
      ((1 : Matrix (Fin C.rdim) (Fin C.rdim) ℂ) ⊗ₖ (W a)ᴴ))
    (hls : ∀ a, ls' a = C.letterSort a)
    (hR : ∀ a i, Rd' a i = ((1 : Matrix (Fin C.rdim) (Fin C.rdim) ℂ) ⊗ₖ W a) *
      C.reader a (Fin.cast (congrArg C.slots (hls a)) i) * ((1 : Matrix (Fin C.rdim) (Fin C.rdim) ℂ) ⊗ₖ (W a)ᴴ))
    (alg : ∀ a p q, W a p q ∈ algebraicImage) (U : C.ReferenceUnits) (M : C.LetterLines U) (S : Subring ℂ)
    (hM : ∀ z ∈ moritaEntries U M, z ∈ S) (hW : ∀ a p q, W a p q ∈ S) :
    ∀ z ∈ moritaEntries (U.toWithLetters (cps := cps) (cin := cin) (cout := cout) (cp := cp) (cu := cu) (ca := ca))
      (LetterLines.moved W iso coiso hP hls hR U M alg), z ∈ S := by
  intro z hz
  simp only [moritaEntries, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image,
    true_and] at hz
  rcases hz with ⟨b, j, k, p, rfl⟩ | ⟨a, i, b, c, μ, j, k, p, rfl⟩
  · exact hM _ (unit_mem_moritaEntries M b j k p)
  · change (((1 : Matrix (Fin C.rdim) (Fin C.rdim) ℂ) ⊗ₖ W a) *ᵥ
      M.line a (Fin.cast (congrArg C.slots (hls a)) i) b c μ j k) p ∈ S
    simp only [Matrix.mulVec, dotProduct]
    refine Subring.sum_mem _ fun x _ => Subring.mul_mem _ ?_ (hM _ (line_mem_moritaEntries M a _ b c μ j k x))
    rw [kroneckerMap_apply, Matrix.one_apply]
    split_ifs
    · rw [one_mul]; exact hW a _ _
    · rw [zero_mul]; exact Subring.zero_mem _

end SymPlGH.Evaluation.Odd.Record.ComplexRecordData
