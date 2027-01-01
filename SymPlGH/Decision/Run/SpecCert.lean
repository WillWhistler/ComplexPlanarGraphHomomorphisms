module

public import SymPlGH.Decision.Run.SpecCode
public import SymPlGH.Decision.Arithmetic.Torsion

/-!
# The certificate of the specialization and its test

Lemma 18.4 and Section 40 (exact arithmetic).

A certificate for a sheet code with `n` entries `z₀, …, z_{n-1}` is a
scaling `D > 0` with the lower coefficients `cs` of a monic integer
polynomial `f = monicOf cs`, and integer matrices `U`, `V` with a set `F` of
coordinates, all as lists. `valid c cert` tests, by the real solver on the
described numbers of the code:

* `f (D zᵢ) = f (D zᵢ⁻¹) = 0` for every `i` (with Cauchy's bound `M` on the
  roots of `f`, the bound data of `Arithmetic/Bound`);
* `U V = 1`;
* every relation `z^v = 1` in the box `[-H, H]ⁿ`, `H = (2 Mⁿ + 1)^d`, has
  `(V v)_F = 0`;
* `(z^{U e_k})^N = 1` for `k ∉ F`, with `N = torsionExp d`, `d = degBound`.

`valid_sound`: a valid certificate gives `U V = 1`, `(V v)_F = 0` for
**every** relation (the box relations generate all relations,
`mem_span_boxRelsC`) and torsion off `F`, the hypotheses of
`isRelC_spec_iff`. `exists_valid`: a valid certificate exists, from the Smith
normal form (`exists_cert`), the bound data (`exists_boundData`) and the
torsion exponent of the field of the described numbers
(`pow_torsionExp_eq_one`). Both hold when the described numbers exist and
the entries are well defined and nonzero, which `adm` tests.
-/

@[expose] public section

namespace SymPlGH.Decision.Run

open SymPlGH.Decision.RealTest SymPlGH.Decision.Arithmetic Matrix

namespace Spec

/-! ### Lists as vectors and matrices -/

/-- `∑_{i < n} f i` as a left fold. -/
def sumRange (n : ℕ) (f : ℕ → ℤ) : ℤ := (List.range n).foldl (fun acc i => acc + f i) 0

/-- The computed range sum is the finite sum. -/
theorem sumRange_eq (n : ℕ) (f : ℕ → ℤ) : sumRange n f = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
    simp only [sumRange, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at ih ⊢
    rw [ih, Finset.sum_range_succ]

/-- The entry `(i, k)` of a list matrix. -/
def mget (U : List (List ℤ)) (i k : ℕ) : ℤ := (U.getD i []).getD k 0

/-- A list as a vector. -/
def vec (n : ℕ) (v : List ℤ) : Fin n → ℤ := fun i => v.getD i 0

/-- A list matrix as a matrix. -/
def toMat (n : ℕ) (U : List (List ℤ)) : Matrix (Fin n) (Fin n) ℤ := fun i k => mget U i k

/-- A list of booleans as a set of coordinates. -/
def toF (n : ℕ) (F : List Bool) : Finset (Fin n) := Finset.univ.filter fun k => F.getD k false = true

/-- A matrix as a list matrix. -/
def ofMat {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ) : List (List ℤ) := List.ofFn fun i => List.ofFn (U i)

/-- A set of coordinates as a list. -/
def ofF {n : ℕ} (F : Finset (Fin n)) : List Bool := List.ofFn fun k => decide (k ∈ F)

/-- Reading the list of a matrix gives its entries. -/
theorem mget_ofMat {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ) (i k : Fin n) :
    mget (ofMat U) i k = U i k := by
  simp [mget, ofMat, List.getD_eq_getElem?_getD]

/-- Converting a matrix to a list and back gives the matrix. -/
theorem toMat_ofMat {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ) : toMat n (ofMat U) = U := by
  ext i k; exact mget_ofMat U i k

/-- Converting a finite set to a list and back gives the set. -/
theorem toF_ofF {n : ℕ} (F : Finset (Fin n)) : toF n (ofF F) = F := by
  ext k; simp [toF, ofF, List.getD_eq_getElem?_getD]

/-- Converting a vector to a list and back gives the vector. -/
theorem vec_ofFn {n : ℕ} (v : Fin n → ℤ) : vec n (List.ofFn v) = v := by
  ext i; simp [vec, List.getD_eq_getElem?_getD]

/-- `U V = 1`, tested on lists. -/
def mulOk (n : ℕ) (U V : List (List ℤ)) : Bool :=
  (List.range n).all fun i => (List.range n).all fun j =>
    decide (sumRange n (fun k => mget U i k * mget V k j) = if i = j then 1 else 0)

/-- The multiplication check holds exactly when the two matrices are inverse. -/
theorem mulOk_iff (n : ℕ) (U V : List (List ℤ)) :
    mulOk n U V = true ↔ toMat n U * toMat n V = 1 := by
  simp only [mulOk, List.all_eq_true, List.mem_range, decide_eq_true_eq, sumRange_eq]
  constructor
  · intro h
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [toMat]
    rw [Fin.sum_univ_eq_sum_range (fun k => mget U i k * mget V k j) n, h i i.isLt j j.isLt]
    simp [Fin.ext_iff]
  · intro h i hi j hj
    have := congrFun (congrFun h ⟨i, hi⟩) ⟨j, hj⟩
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    simp only [toMat] at this
    rw [Fin.sum_univ_eq_sum_range (fun k => mget U i k * mget V k j) n] at this
    rw [this]; simp [Fin.ext_iff]

/-- `(V v)_k = 0` for every `k ∈ F`, tested on lists. -/
def fZero (n : ℕ) (V : List (List ℤ)) (F : List Bool) (v : List ℤ) : Bool :=
  (List.range n).all fun k => !(F.getD k false) || decide (sumRange n (fun i => mget V k i * v.getD i 0) = 0)

/-- The zero check holds exactly when the selected coordinates of `V v` vanish. -/
theorem fZero_iff (n : ℕ) (V : List (List ℤ)) (F : List Bool) (v : List ℤ) :
    fZero n V F v = true ↔ ∀ k ∈ toF n F, (toMat n V *ᵥ vec n v) k = 0 := by
  simp only [fZero, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, sumRange_eq, toF, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h k hk
    rcases h k k.isLt with h1 | h1
    · rw [hk] at h1; cases h1
    · rw [← Fin.sum_univ_eq_sum_range (fun i => mget V k i * v.getD i 0)] at h1
      exact h1
  · intro h k hk
    by_cases hF : F.getD k false = true
    · right
      have := h ⟨k, hk⟩ hF
      rw [← Fin.sum_univ_eq_sum_range (fun i => mget V k i * v.getD i 0)]
      exact this
    · left; simpa using hF

/-! ### The box -/

/-- All integer lists of length `n` with entries in `[-H, H]`. -/
def boxList (H : ℕ) : ℕ → List (List ℤ)
  | 0 => [[]]
  | n + 1 => (boxList H n).flatMap fun v => (List.range (2 * H + 1)).map fun j : ℕ => ((j : ℤ) - (H : ℤ)) :: v

/-- A list lies in `boxList H n` exactly when it has length `n` and entries of absolute value at
    most `H`. -/
theorem mem_boxList (H : ℕ) : ∀ (n : ℕ) (v : List ℤ),
    v ∈ boxList H n ↔ v.length = n ∧ ∀ x ∈ v, |x| ≤ H
  | 0, v => by cases v <;> simp [boxList]
  | n + 1, v => by
    rw [boxList, List.mem_flatMap]
    constructor
    · rintro ⟨w, hw, hv⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hv
      rw [List.mem_range] at hj
      rw [mem_boxList H n] at hw
      refine ⟨by simp [hw.1], fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · rw [abs_le]; constructor <;> omega
      · exact hw.2 x hx
    · rintro ⟨hl, hb⟩
      cases v with
      | nil => simp at hl
      | cons x w =>
        have hx := abs_le.1 (hb x (by simp))
        refine ⟨w, (mem_boxList H n w).2 ⟨by simpa using hl, fun x hx => hb x (by simp [hx])⟩,
          List.mem_map.2 ⟨(x + H).toNat, List.mem_range.2 (by omega), ?_⟩⟩
        congr 1; omega

/-! ### The tested numbers -/

/-- `∏ᵢ zᵢ^{vᵢ}`. -/
def relN (c : SheetCode) (v : List ℤ) : NumC := NumC.prodRange c.size fun i => (c.z i, v.getD i 0)

/-- `z^{U e_k}`. -/
def colN (c : SheetCode) (U : List (List ℤ)) (k : ℕ) : NumC :=
  NumC.prodRange c.size fun i => (c.z i, mget U i k)

/-- The root bound `M = max(D, 1 + ∑ |csᵢ|)`. -/
def bound (D : ℕ) (cs : List ℤ) : ℕ := max D (cauchy cs)

/-- The box size `H = (2 Mⁿ + 1)^d`. -/
def boxH (c : SheetCode) (D : ℕ) (cs : List ℤ) : ℕ :=
  (2 * bound D cs ^ c.size + 1) ^ degBound c.vars

/-- The torsion exponent `N = torsionExp d`. -/
def tExp (c : SheetCode) : ℕ := torsionExp (degBound c.vars)

/-- `f (D zᵢ) = f (D zᵢ⁻¹) = 0` for all `i`. -/
def boundAtoms (c : SheetCode) (D : ℕ) (cs : List ℤ) : List Atom :=
  (List.range c.size).flatMap fun i =>
    zeroAtoms (NumC.horner (cs ++ [1]) (NumC.mul (NumC.ofInt D) (c.z i))).1 ++
      zeroAtoms (NumC.horner (cs ++ [1]) (NumC.mul (NumC.ofInt D) (NumC.inv (c.z i)))).1

/-- A conjunction of atoms at the described numbers. -/
def decideAt (ds : List Iso) (as : List Atom) : Bool := decideTokens (describeTokens ds (conjCode as))

/-- The decision of atoms at the described numbers passes exactly when all atoms hold at their
    values. -/
theorem decideAt_iff {ds : List Iso} {L : List ℝ} (hL : List.Forall₂ Describes ds L)
    (as : List Atom) : decideAt ds as = true ↔ ∀ a ∈ as, Atom.Holds (envOf L) a := by
  rw [decideAt, ← code_conjF, decide_described hL, holds_conjF]

/-- Certificates. -/
abbrev Cert : Type := (ℕ × List ℤ) × (List (List ℤ) × List (List ℤ) × List Bool)

/-- **The test of a certificate.** -/
def valid (c : SheetCode) (cert : Cert) : Bool :=
  decide (0 < cert.1.1) && decideAt c.vars (boundAtoms c cert.1.1 cert.1.2) &&
    mulOk c.size cert.2.1 cert.2.2.1 &&
    (boxList (boxH c cert.1.1 cert.1.2) c.size).all (fun v =>
      fZero c.size cert.2.2.1 cert.2.2.2 v || !decideAt c.vars (eqAtoms (relN c v) NumC.one)) &&
    (List.range c.size).all (fun k => cert.2.2.2.getD k false ||
      decideAt c.vars (eqAtoms (NumC.npow (colN c cert.2.1 k) (tExp c)) NumC.one))

/-! ### Admissible codes -/

/-- The entries are well defined and nonzero. -/
def admF (c : SheetCode) : RFormula :=
  (List.range c.size).foldl (fun φ i =>
    (φ.and (.not (conjF (zeroAtoms (c.z i).2)))).and (.not (conjF (zeroAtoms (c.z i).1)))) .tt

/-- The code of `admF`. -/
def admCode (c : SheetCode) : List Token :=
  (1, noAtom) :: (List.range c.size).flatMap fun i =>
    conjCode (zeroAtoms (c.z i).2) ++ [(5, noAtom), (3, noAtom)] ++
      conjCode (zeroAtoms (c.z i).1) ++ [(5, noAtom), (3, noAtom)]

/-- The code of the admissibility formula is the admissibility code. -/
theorem code_admF (c : SheetCode) : (admF c).code = admCode c := by
  have h : ∀ (l : List ℕ) (φ : RFormula), (l.foldl (fun φ i =>
      (φ.and (.not (conjF (zeroAtoms (c.z i).2)))).and (.not (conjF (zeroAtoms (c.z i).1)))) φ).code =
      φ.code ++ l.flatMap fun i =>
        conjCode (zeroAtoms (c.z i).2) ++ [(5, noAtom), (3, noAtom)] ++
          conjCode (zeroAtoms (c.z i).1) ++ [(5, noAtom), (3, noAtom)] := by
    intro l
    induction l with
    | nil => simp
    | cons i l ih =>
      intro φ
      rw [List.foldl_cons, ih]
      simp [RFormula.code, code_conjF]
  rw [admF, h]; rfl

/-- The admissibility formula holds exactly when all generators are defined and nonzero. -/
theorem holds_admF (c : SheetCode) (y : ℕ → ℝ) :
    (admF c).Holds y ↔ ∀ i < c.size, NumC.Good y (c.z i) ∧ NumC.val y (c.z i) ≠ 0 := by
  have h : ∀ (l : List ℕ) (φ : RFormula), (l.foldl (fun φ i =>
      (φ.and (.not (conjF (zeroAtoms (c.z i).2)))).and (.not (conjF (zeroAtoms (c.z i).1)))) φ).Holds y ↔
      φ.Holds y ∧ ∀ i ∈ l, NumC.Good y (c.z i) ∧ (c.z i).1.eval y ≠ 0 := by
    intro l
    induction l with
    | nil => simp
    | cons i l ih =>
      intro φ
      rw [List.foldl_cons, ih]
      simp only [RFormula.Holds, holds_conjF, holds_zeroAtoms, List.mem_cons, forall_eq_or_imp,
        NumC.Good]
      (first | (clear * -; tauto) | tauto)
  rw [admF, h]
  simp only [RFormula.Holds, true_and, List.mem_range]
  refine forall₂_congr fun i _ => and_congr_right fun hg => ?_
  rw [NumC.val, div_ne_zero_iff]
  exact ⟨fun h => ⟨h, hg⟩, fun h => h.1⟩

/-- The admissibility test. -/
def adm (c : SheetCode) : Bool := decideTokens (describeTokens c.vars (admCode c))

/-- A code is admissible exactly when its numbers are well defined and nonzero at the described
    values. -/
theorem adm_iff (c : SheetCode) : adm c = true ↔ ∃ L : List ℝ, List.Forall₂ Describes c.vars L ∧
    ∀ i < c.size, NumC.Good (envOf L) (c.z i) ∧ NumC.val (envOf L) (c.z i) ≠ 0 := by
  rw [adm, ← code_admF, decideTokens_describeTokens]
  simp only [holds_admF]

/-! ### Soundness and completeness -/

section Sem

variable {c : SheetCode} {L : List ℝ} (hL : List.Forall₂ Describes c.vars L)
  (hgood : ∀ i < c.size, NumC.Good (envOf L) (c.z i) ∧ NumC.val (envOf L) (c.z i) ≠ 0)

/-- The entries as complex numbers. -/
noncomputable def zval (c : SheetCode) (L : List ℝ) : Fin c.size → ℂ :=
  fun i => NumC.val (envOf L) (c.z i)

include hgood in
/-- Every number of an admissible code has nonzero value. -/
theorem zval_ne_zero (i : Fin c.size) : zval c L i ≠ 0 := (hgood i i.isLt).2

include hgood in
/-- The product of powers of the generators is defined and has the value of the power product. -/
theorem prodRange_z (f : ℕ → ℤ) :
    NumC.Good (envOf L) (NumC.prodRange c.size fun i => (c.z i, f i)) ∧
      NumC.val (envOf L) (NumC.prodRange c.size fun i => (c.z i, f i)) =
        pw (zval c L) (fun i => f i) := by
  refine ⟨NumC.good_prodRange _ _ _ fun i hi => hgood i hi, ?_⟩
  rw [NumC.val_prodRange, pw]
  exact (Fin.prod_univ_eq_prod_range (fun i => NumC.val (envOf L) (c.z i) ^ f i) c.size).symm

include hgood in
/-- The relation code of an exponent vector is defined and has the power product of the generators. -/
theorem relN_spec (v : List ℤ) : NumC.Good (envOf L) (relN c v) ∧
    NumC.val (envOf L) (relN c v) = pw (zval c L) (vec c.size v) :=
  prodRange_z hgood (fun i => v.getD i 0)

include hgood in
/-- The described column `colN c U k` is well defined with value the monomial of the `k`-th column
    of `U`. -/
theorem colN_spec (U : List (List ℤ)) (k : ℕ) : NumC.Good (envOf L) (colN c U k) ∧
    NumC.val (envOf L) (colN c U k) = pw (zval c L) (fun i => mget U i k) :=
  prodRange_z hgood (fun i => mget U i k)

/-- Every generator value lies in the field generated by the described numbers. -/
theorem zval_mem (i : Fin c.size) : zval c L i ∈ genField L := val_mem_genField L _

include hL hgood in
/-- **A valid certificate gives the hypotheses of `isRelC_spec_iff`.** -/
theorem valid_sound (cert : Cert) (h : valid c cert = true) :
    toMat c.size cert.2.1 * toMat c.size cert.2.2.1 = 1 ∧
      (∀ v, IsRelC (zval c L) v → ∀ k ∈ toF c.size cert.2.2.2,
        (toMat c.size cert.2.2.1 *ᵥ v) k = 0) ∧
      ∀ k ∉ toF c.size cert.2.2.2, IsOfFinOrder (pw (zval c L) (Arithmetic.col (toMat c.size cert.2.1) k)) := by
  obtain ⟨⟨D, cs⟩, U, V, F⟩ := cert
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨hD, hb⟩, hm⟩, hbox⟩, htor⟩ := h
  set y := envOf L
  set z := zval c L
  refine ⟨(mulOk_iff _ _ _).1 hm, ?_, ?_⟩
  · -- the bound data
    rw [decideAt_iff hL] at hb
    have hroot : ∀ i : Fin c.size, Polynomial.aeval ((D : ℂ) * z i) (monicOf cs) = 0 ∧
        Polynomial.aeval ((D : ℂ) * (z i)⁻¹) (monicOf cs) = 0 := by
      intro i
      have g := (hgood i i.isLt).1
      have g1 : NumC.Good y (NumC.mul (NumC.ofInt D) (c.z i)) := NumC.good_mul y (NumC.good_ofInt y _) g
      have g2 : NumC.Good y (NumC.mul (NumC.ofInt D) (NumC.inv (c.z i))) :=
        NumC.good_mul y (NumC.good_ofInt y _) (NumC.good_inv y (hgood i i.isLt).2)
      obtain ⟨gh1, vh1⟩ := val_horner_monic y g1 cs
      obtain ⟨gh2, vh2⟩ := val_horner_monic y g2 cs
      have a1 := (holds_zeroAtoms_val y gh1).1 fun t ht => hb t (List.mem_flatMap.2
        ⟨i, List.mem_range.2 i.isLt, List.mem_append_left _ ht⟩)
      have a2 := (holds_zeroAtoms_val y gh2).1 fun t ht => hb t (List.mem_flatMap.2
        ⟨i, List.mem_range.2 i.isLt, List.mem_append_right _ ht⟩)
      rw [vh1] at a1; rw [vh2] at a2
      simp only [NumC.val_mul, NumC.val_ofInt, NumC.val_inv, Int.cast_natCast] at a1 a2
      exact ⟨a1, a2⟩
    have hM : ∀ w : ℂ, Polynomial.aeval w (monicOf cs) = 0 → ‖w‖ ≤ (bound D cs : ℕ) := by
      intro w hw
      refine (cauchy_bound cs w hw).trans ?_
      exact_mod_cast le_max_right _ _
    have hspan := fun v (hv : IsRelC z v) => mem_span_boxRelsC hL z zval_mem
      (zval_ne_zero hgood) hD (le_max_left D (cauchy cs)) (monicOf_monic cs) hroot hM v hv
    intro v hv k hk
    let φ : (Fin c.size → ℤ) →ₗ[ℤ] ℤ := (LinearMap.proj k).comp (Matrix.mulVecLin (toMat c.size V))
    have hle : Submodule.span ℤ (boxRelsC z ((2 * bound D cs ^ c.size + 1) ^ degBound c.vars)) ≤
        LinearMap.ker φ := by
      refine Submodule.span_le.2 fun w hw => ?_
      obtain ⟨hwb, hwr⟩ := hw
      have hmem : List.ofFn w ∈ boxList (boxH c D cs) c.size :=
        (mem_boxList _ _ _).2 ⟨List.length_ofFn, fun x hx => by
          obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hx
          exact hwb i⟩
      rcases hbox _ hmem with h1 | h1
      · have := (fZero_iff _ _ _ _).1 h1 k hk
        rw [vec_ofFn] at this
        simpa [φ] using this
      · exfalso
        obtain ⟨g, hv'⟩ := relN_spec hgood (List.ofFn w)
        have := (holds_eqAtoms y g (NumC.good_one y)).2 (by
          rw [hv', NumC.val_one, vec_ofFn]; exact hwr)
        rw [← decideAt_iff hL] at this
        rw [this] at h1; cases h1
    have := hle (hspan v hv)
    simpa [φ] using this
  · intro k hk
    have hk' : F.getD k false = false := by
      simpa [toF] using hk
    rcases htor k (List.mem_range.2 k.isLt) with h1 | h1
    · rw [hk'] at h1; cases h1
    · rw [decideAt_iff hL] at h1
      obtain ⟨g, hv⟩ := colN_spec hgood U k
      have := (holds_eqAtoms y (NumC.good_npow y g _) (NumC.good_one y)).1 h1
      rw [NumC.val_npow, hv, NumC.val_one] at this
      exact isOfFinOrder_iff_pow_eq_one.2 ⟨tExp c, torsionExp_pos _, this⟩

include hL hgood in
/-- **A valid certificate exists.** -/
theorem exists_valid : ∃ cert : Cert, valid c cert = true := by
  classical
  set y := envOf L
  set z := zval c L
  have hz := zval_ne_zero hgood
  obtain ⟨U, V, F, hUV, hrel, htor⟩ := exists_cert z hz
  have halg : ∀ j, IsAlgebraic ℚ (Fin.append z (fun i => (z i)⁻¹) j) := by
    intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · rw [Fin.append_left]; exact isAlgebraic_of_mem_genField hL (zval_mem i)
    · rw [Fin.append_right]
      exact isAlgebraic_of_mem_genField hL ((genField L).inv_mem (zval_mem i))
  obtain ⟨D, hD, f, hf, hroot, -⟩ := exists_boundData _ halg
  let cs := (List.range f.natDegree).map f.coeff
  have hfcs : monicOf cs = f := monicOf_coeffs hf
  refine ⟨((D, cs), (ofMat U, ofMat V, ofF F)), ?_⟩
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true']
  refine ⟨⟨⟨⟨hD, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · rw [decideAt_iff hL]
    intro t ht
    obtain ⟨i, hi, ht⟩ := List.mem_flatMap.1 ht
    have hi' := List.mem_range.1 hi
    have g := (hgood i hi').1
    have g1 : NumC.Good y (NumC.mul (NumC.ofInt D) (c.z i)) := NumC.good_mul y (NumC.good_ofInt y _) g
    have g2 : NumC.Good y (NumC.mul (NumC.ofInt D) (NumC.inv (c.z i))) :=
      NumC.good_mul y (NumC.good_ofInt y _) (NumC.good_inv y (hgood i hi').2)
    obtain ⟨gh1, vh1⟩ := val_horner_monic y g1 cs
    obtain ⟨gh2, vh2⟩ := val_horner_monic y g2 cs
    rcases List.mem_append.1 ht with ht | ht
    · refine (holds_zeroAtoms_val y gh1).2 ?_ t ht
      rw [vh1, hfcs]
      simp only [NumC.val_mul, NumC.val_ofInt, Int.cast_natCast]
      have := hroot (Fin.castAdd c.size ⟨i, hi'⟩)
      rwa [Fin.append_left] at this
    · refine (holds_zeroAtoms_val y gh2).2 ?_ t ht
      rw [vh2, hfcs]
      simp only [NumC.val_mul, NumC.val_ofInt, NumC.val_inv, Int.cast_natCast]
      have := hroot (Fin.natAdd c.size ⟨i, hi'⟩)
      rwa [Fin.append_right] at this
  · rw [mulOk_iff, toMat_ofMat, toMat_ofMat]; exact hUV
  · intro v hv
    by_cases hr : decideAt c.vars (eqAtoms (relN c v) NumC.one) = true
    · left
      rw [fZero_iff, toMat_ofMat, toF_ofF]
      rw [decideAt_iff hL] at hr
      obtain ⟨g, hv'⟩ := relN_spec hgood v
      have := (holds_eqAtoms y g (NumC.good_one y)).1 hr
      rw [hv', NumC.val_one] at this
      exact hrel _ this
    · right; simpa using hr
  · intro k hk
    by_cases hF : (ofF F).getD k false = true
    · left; exact hF
    · right
      have hkF : (⟨k, List.mem_range.1 hk⟩ : Fin c.size) ∉ F := by
        intro h
        apply hF
        simp [ofF, List.getD_eq_getElem?_getD, List.mem_range.1 hk, h]
      rw [decideAt_iff hL]
      obtain ⟨g, hv⟩ := colN_spec hgood (ofMat U) k
      refine (holds_eqAtoms y (NumC.good_npow y g _) (NumC.good_one y)).2 ?_
      rw [NumC.val_npow, hv, NumC.val_one]
      have hcol : (fun i : Fin c.size => mget (ofMat U) i k) = Arithmetic.col U ⟨k, List.mem_range.1 hk⟩ := by
        funext i
        exact mget_ofMat U i ⟨k, List.mem_range.1 hk⟩
      rw [hcol]
      -- torsion in the field of the described numbers
      obtain ⟨fin, deg⟩ := finrank_genField_le hL
      have : NumberField (genField L) := { to_finiteDimensional := fin }
      have hmem : pw z (Arithmetic.col U ⟨k, List.mem_range.1 hk⟩) ∈ genField L :=
        (genField L).prod_mem fun i _ => zpow_mem (zval_mem i) _
      let g' : genField L := ⟨_, hmem⟩
      have ht : IsOfFinOrder g' := by
        obtain ⟨m, hm, hp⟩ := isOfFinOrder_iff_pow_eq_one.1 (htor _ hkF)
        exact isOfFinOrder_iff_pow_eq_one.2 ⟨m, hm, Subtype.ext (by simpa [g'] using hp)⟩
      have := pow_torsionExp_eq_one deg ht
      have := congrArg Subtype.val this
      simpa [g', tExp] using this

end Sem

end Spec

end SymPlGH.Decision.Run
