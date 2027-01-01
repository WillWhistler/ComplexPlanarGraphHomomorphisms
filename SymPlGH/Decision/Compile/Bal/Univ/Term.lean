module

public import SymPlGH.Decision.Compile.Bal.Univ.Encode
public import SymPlGH.Decision.Spaces.Termination
public import SymPlGH.Tensor.Symmetry.FixedTensorsProof
public import SymPlGH.Tensor.Symmetry.ComparisonProof
public import Mathlib.RingTheory.Polynomial.Basic

/-!
# The search for a spanning prefix terminates

Lemma 43.1, computing the list: the search stops after a number of steps bounded uniformly over the tuples.
Fix a dimension sequence; then every diagram yields a vector, polynomial in the real coordinates of all the
tuples, valued in the direct sum of the query spaces. Over the ring of complex polynomials in these
coordinates the vectors generate a finitely generated module, hence finitely many of the diagram vectors
already generate it. At every
specialization that subset spans all diagram values jointly, hence all compatible families; the largest
required segment over the finitely many sequences is taken.

All diagram expressions are enumerated by the token lists `tok j` (the decodings of the natural
numbers). For a dimension sequence `q` the values of the `j`-th expression at the readings whose
given maps are matrices of unknowns form a polynomial vector `fv q j` in the real coordinates
(`ovG` over the polynomial ring, the conjugation acting on coefficients). By
`Spaces.exists_uniform_prefix_finite` one prefix works for all sequences; specializing at real
coordinates gives the values at any readings (`ovG_map`). The joint criterion
(`Spaces.mem_jointSpan_iff`, with the proved fixed-tensor and comparison statements) puts every
compatible family in the span of the families of values of typed diagrams, and every typed diagram
is an expression (`Univ.exists_encD`). Hence some prefix of the enumeration is a spanning prefix
(`exists_prefixOK`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.Univ

open SymPlGH.Decision.Spaces SymPlGH.Decision.Compile OrderedCoordinateMatrix Finset
open scoped Matrix Kronecker

/-- The `j`-th token list. -/
def tok (j : ℕ) : List ℕ := ((Encodable.decode j : Option (List ℕ))).getD []

/-- The first `N` token lists. -/
def pre (N : ℕ) : List (List ℕ) := (List.range N).map tok

/-- Decoding the code of a token list gives it back. -/
theorem tok_encode (l : List ℕ) : tok (Encodable.encode l) = l := by simp [tok]

/-! ### Values over a ring -/

section Ring

variable {R : Type*} [CommRing R]

/-- The value of a token list between two words over a ring, `0` when it is not a well-typed
diagram between them. -/
def pvG (cj : R → R) (n : ℕ) (gs : GenL) (V : ℕ → ℕ → ℕ → R) (l : List ℕ) (X Y : Word Bool) :
    ℕ → ℕ → R :=
  match (decT l).bind (ovG cj n gs V) with
  | some (X', Y', F) => if X' = X ∧ Y' = Y then F else 0
  | none => 0

/-- A ring map commuting with the conjugations commutes with the presentation values. -/
theorem pvG_map {S : Type*} [CommRing S] (φ : R →+* S) {cj : R → R} {cj' : S → S}
    (hcj : ∀ a, φ (cj a) = cj' (φ a)) (n : ℕ) (gs : GenL) (V : ℕ → ℕ → ℕ → R) (l : List ℕ)
    (X Y : Word Bool) :
    pvG cj' n gs (fun k => gmap φ (V k)) l X Y = gmap φ (pvG cj n gs V l X Y) := by
  unfold pvG
  rcases decT l with _ | u
  · funext i j; simp [gmap]
  · simp only [Option.bind_some, ovG_map φ hcj n gs V u]
    rcases ovG cj n gs V u with _ | ⟨X', Y', F⟩
    · funext i j; simp [omap, gmap]
    · simp only [omap, Option.map_some]
      split_ifs
      · rfl
      · funext i j; simp [gmap]

end Ring

/-- The complex presentation values are the general presentation values with complex conjugation. -/
theorem pv_eq_pvG (n : ℕ) (gs : GenL) (V : ℕ → FM) (l : List ℕ) (X Y : Word Bool) :
    pv n gs V l X Y = pvG (star : ℂ → ℂ) n gs V l X Y := by
  unfold pv pvG
  rcases (decT l).bind (ov n gs V) with _ | ⟨X', Y', F⟩ <;> rfl

/-! ### Sizes -/

/-- The size of a word is monotone in the letter dimension. -/
theorem sz_mono {n p : ℕ} (h : n ≤ p) : ∀ W : Word Bool, sz n W ≤ sz p W
  | .empty => le_refl _
  | .letter _ => h
  | .tensor X Y => Nat.mul_le_mul (sz_mono h X) (sz_mono h Y)

variable (p k : ℕ) (gs : GenL) (X Y : Word Bool)

/-- A bound on all sizes in dimensions at most `p`. -/
def bnd : ℕ := sz p X + sz p Y + ∑ i ∈ range gs.length, (sz p (gtgt gs i) + sz p (gsrc gs i)) + 1

/-- For `n ≤ p`, the size of `X` is below the bound `bnd p gs X Y`. -/
theorem sz_le_bnd_X {n : ℕ} (h : n ≤ p) : sz n X < bnd p gs X Y := by
  have := sz_mono h X; unfold bnd; omega

/-- For `n ≤ p`, the size of `Y` is below the bound `bnd p gs X Y`. -/
theorem sz_le_bnd_Y {n : ℕ} (h : n ≤ p) : sz n Y < bnd p gs X Y := by
  have := sz_mono h Y; unfold bnd; omega

/-- For `n ≤ p`, the sizes of the source and target of every generator are below the bound `bnd p
    gs X Y`. -/
theorem sz_le_bnd_gen {n : ℕ} (h : n ≤ p) {i : ℕ} (hi : i < gs.length) :
    sz n (gtgt gs i) < bnd p gs X Y ∧ sz n (gsrc gs i) < bnd p gs X Y := by
  have h1 := sz_mono h (gtgt gs i)
  have h2 := sz_mono h (gsrc gs i)
  have h3 : sz p (gtgt gs i) + sz p (gsrc gs i) ≤ ∑ i ∈ range gs.length, (sz p (gtgt gs i) + sz p (gsrc gs i)) :=
    Finset.single_le_sum (f := fun i => sz p (gtgt gs i) + sz p (gsrc gs i)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 hi)
  unfold bnd; omega

/-! ### The polynomial vectors -/

/-- Dimension sequences: at most `k` dimensions, each at most `p`. -/
abbrev Seq := Σ a : Fin (k + 1), Fin a → Fin (p + 1)

/-- The real coordinates of the given maps at a dimension sequence. -/
abbrev Var (q : Seq p k) := Fin q.1 × Fin gs.length × Fin (bnd p gs X Y) × Fin (bnd p gs X Y) × Fin 2

/-- The coordinates of a family of matrices between `X` and `Y`. -/
abbrev Ent (q : Seq p k) := Fin q.1 × Fin (bnd p gs X Y) × Fin (bnd p gs X Y)

/-- The polynomial ring in the real coordinates. -/
abbrev PR (q : Seq p k) := MvPolynomial (Var p k gs X Y q) ℂ

/-- The conjugation of coefficients. -/
def cjP (q : Seq p k) : PR p k gs X Y q →+* PR p k gs X Y q := MvPolynomial.map (starRingEnd ℂ)

/-- The given maps of the reading `i` as matrices of unknowns. -/
def PT (q : Seq p k) (i : Fin q.1) (g r c : ℕ) : PR p k gs X Y q :=
  if h : g < gs.length ∧ r < bnd p gs X Y ∧ c < bnd p gs X Y then
    MvPolynomial.X (i, ⟨g, h.1⟩, ⟨r, h.2.1⟩, ⟨c, h.2.2⟩, 0) +
      MvPolynomial.C Complex.I * MvPolynomial.X (i, ⟨g, h.1⟩, ⟨r, h.2.1⟩, ⟨c, h.2.2⟩, 1)
  else 0

/-- **The polynomial vector of the `j`-th expression** at a dimension sequence. -/
def fv (q : Seq p k) (j : ℕ) : Ent p k gs X Y q → PR p k gs X Y q := fun e =>
  pvG (cjP p k gs X Y q) ((q.2 e.1 : ℕ)) gs
    (fun g => gval (q.2 e.1 : ℕ) (PT p k gs X Y q e.1) (gkind gs g) g) (tok j) X Y e.2.1 e.2.2

/-- There is a uniform length `N` such that every value functional on a prefix sequence lies in the
    span of the first `N` of them. -/
theorem exists_prefix_fv : ∃ N, ∀ (q : Seq p k) (φ : PR p k gs X Y q →+* ℂ) (j : ℕ),
    (fun e => φ (fv p k gs X Y q j e)) ∈
      Submodule.span ℂ ((fun j' e => φ (fv p k gs X Y q j' e)) '' Set.Iio N) :=
  exists_uniform_prefix_finite (S := ℂ) (PR p k gs X Y) (Ent p k gs X Y) (fv p k gs X Y)

/-! ### Specialization at a reading -/

variable {p k gs X Y}

/-- The real coordinates of flat tables. -/
def pt {q : Seq p k} (T : Fin q.1 → ℕ → FM) : Var p k gs X Y q → ℂ := fun v =>
  if v.2.2.2.2 = 0 then ((T v.1 v.2.1 v.2.2.1 v.2.2.2.1).re : ℂ) else ((T v.1 v.2.1 v.2.2.1 v.2.2.2.1).im : ℂ)

/-- Evaluating the conjugate polynomial at the real coordinates of the tables is conjugating the
    evaluation. -/
theorem eval_cjP {q : Seq p k} (T : Fin q.1 → ℕ → FM) (a : PR p k gs X Y q) :
    MvPolynomial.eval (pt T) (cjP p k gs X Y q a) = star (MvPolynomial.eval (pt T) a) := by
  unfold cjP
  rw [MvPolynomial.eval_map]
  show _ = starRingEnd ℂ _
  rw [MvPolynomial.eval₂_comp]
  congr 1
  funext v
  simp only [Function.comp_apply, pt]
  split_ifs <;> simp [Complex.conj_ofReal]

/-- Evaluating the polynomial table at the real coordinates of a boxed table gives the table. -/
theorem gmap_PT {q : Seq p k} (T : Fin q.1 → ℕ → FM) (i : Fin q.1) {g : ℕ} (hg : g < gs.length)
    (hb : Boxed (bnd p gs X Y) (bnd p gs X Y) (T i g)) :
    gmap (MvPolynomial.eval (pt T)) (PT p k gs X Y q i g) = T i g := by
  funext r c
  simp only [gmap, PT]
  by_cases h : r < bnd p gs X Y ∧ c < bnd p gs X Y
  · rw [dite_of ⟨hg, h⟩]
    simp only [map_add, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, pt]
    simp only [Fin.isValue, ite_true, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ite_false]
    rw [mul_comm]; exact Complex.re_add_im _
  · rw [dite_of_not (fun h' => h h'.2), map_zero]
    exact (hb r c h).symm

end SymPlGH.Decision.Compile.Bal.Univ
