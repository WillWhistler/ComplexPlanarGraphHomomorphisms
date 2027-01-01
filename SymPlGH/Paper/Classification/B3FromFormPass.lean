module

public import SymPlGH.Paper.NormalForm.HardnessConverse
public import SymPlGH.Paper.NormalForm.HardnessBipartiteConverse
public import SymPlGH.Paper.Choices.Producers

/-!
# The class tests of the purification, read off a given normal form

Section 25, the step "The chain from a given normal form", and the converse of
Lemma 25.6 (carrying the form through purification). Let `A` be a block over
the algebraic numbers with a normal form `F`, read in `ℂ` through an embedding
`ι`, and let `B` be a purification of the complex image of `A`, with the map
`J` back from `B` to `A` of Lemma 18.4.

* **The converse of Lemma 25.6** (`NormalForm.purifiedForm`): `B` has a normal
  form with the colours, bit vectors, indices, twin numbers and Hadamard
  factor of `F`, with positive rational magnitudes `r_k`, and with the phases
  `ζ_k θ_x` for `x = (s, a, k)`, where `ζ_k` is a root of unity that depends
  on the magnitude `ρ_k` alone; `r_k = r_l` exactly when `ρ_k = ρ_l`. The
  couplings of the new form are sent by `J` to those of `F`, the scalar to
  `λ ρ_{k₀}²` and `ζ_k r_k` to `ρ_k / ρ_{k₀}` for a first twin `k₀`.
* **The class tests** (`NormalForm.purifiedForm_m1Pass`): `B` passes the rank
  test and the profile law on both shores. The levels of the colours are
  `r_k²` times one constant, the classes are the pairs `(s, a)`, and the
  coefficient vector of a class is a root of unity times its profile in the
  new form; the class quotient is invertible.

No hypothesis on the complexity of the problem of `A` enters. For the block
of a presentation and the prime purification of the library this is the
passing class test that the chain of Theorem B (3) uses
(`m1Pass_primePurifiedExact_of_normalForm`, and
`m1Pass_primePurifiedCross_of_normalForm` for a bipartite block).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Structure SymPlGH.Structure.Grid
open SymPlGH.Assembly SymPlGH.Paper.Choices SymPlGH.Paper.Formula SymPlGH.Problem

/-! ### Nonbipartite blocks -/

namespace NormalForm

variable {q : ℕ} {A : Fin q → Fin q → Qbar} (F : NormalForm A) (ι : Qbar →+* ℂ)
  {B : Fin q → Fin q → ℂ} (h : IsPurification (fun x y => ι (A x y)) B)

include F in
theorem image_entry_ne_zero (x y : Fin q) : ι (A x y) ≠ 0 :=
  (map_ne_zero _).mpr (F.entry_ne_zero x y)

include F in
/-- The map `J` back from the purification to the complex image of the block. -/
def purifiedTransport : BackTransport B (fun x y => ι (A x y)) :=
  h.backTransport (F.image_entry_ne_zero ι)

/-- **The converse of Lemma 25.6**: the normal form of the purification, with
positive rational magnitudes. -/
@[reducible] def purifiedForm : NormalForm B :=
  (F.map ι ι.injective).positiveForm (T := F.purifiedTransport ι h)

theorem purifiedForm_bits : (F.purifiedForm ι h).bits = F.bits := rfl

theorem purifiedForm_order : (F.purifiedForm ι h).order = F.order := rfl

theorem purifiedForm_twins : (F.purifiedForm ι h).twins = F.twins := rfl

/-- The same colours: every colour of `B` has the bit vector, index and twin
number it has in `F`. -/
theorem purifiedForm_colour : (F.purifiedForm ι h).colour = F.colour := rfl

/-- The same Hadamard factor. -/
theorem purifiedForm_hadamard (a b : Fin F.order) :
    (F.purifiedForm ι h).hadamard a b = ι (F.hadamard a b) := rfl

/-- The magnitudes are positive rationals. -/
theorem purifiedForm_magnitude_pos (k : Fin F.twins) :
    ∃ r : ℚ, 0 < r ∧ (F.purifiedForm ι h).magnitude k = r :=
  ⟨_, (F.purifiedTransport ι h).positive _, rfl⟩

/-- Two twins have equal magnitudes in the new form exactly when they have
equal magnitudes in `F`. -/
theorem purifiedForm_magnitude_eq_iff (k k' : Fin F.twins) :
    (F.purifiedForm ι h).magnitude k = (F.purifiedForm ι h).magnitude k' ↔
      F.magnitude k = F.magnitude k' := by
  have e := (F.map ι ι.injective).posMagnitude_eq_iff (T := F.purifiedTransport ι h) k k'
  exact e.trans ⟨fun h' => ι.injective h', fun h' => by
    show ι (F.magnitude k) = ι (F.magnitude k')
    rw [h']⟩

/-- The phases are those of `F` times roots of unity `ζ_k` that depend on the
magnitude alone. -/
theorem purifiedForm_phase :
    ∃ ζ : Fin F.twins → ℂ, (∀ k, IsOfFinOrder (ζ k)) ∧
      (∀ k k', F.magnitude k = F.magnitude k' → ζ k = ζ k') ∧
      ∀ s a k, (F.purifiedForm ι h).phase s a k = ζ k * ι (F.phase s a k) := by
  refine ⟨(F.map ι ι.injective).posRoot (T := F.purifiedTransport ι h),
    (F.map ι ι.injective).posRoot_torsion (T := F.purifiedTransport ι h), fun k k' e => ?_,
    fun _ _ _ => rfl⟩
  exact (F.map ι ι.injective).posRoot_eq (T := F.purifiedTransport ι h) k k'
    ((F.purifiedForm_magnitude_eq_iff ι h k k').mpr e)

/-- `J` sends each coupling of the new form to the coupling of `F`. -/
theorem purifiedForm_coupling (j : Fin F.bits) :
    transport (F.purifiedTransport ι h).π (F.purifiedTransport ι h).γ
      ((F.purifiedForm ι h).coupling j) = ι (F.coupling j) :=
  ((F.map ι ι.injective).posCoupling_spec (T := F.purifiedTransport ι h) j).2

/-- `J` sends the scalar of the new form to `λ ρ_{k₀}²`. -/
theorem purifiedForm_scale :
    transport (F.purifiedTransport ι h).π (F.purifiedTransport ι h).γ
      (F.purifiedForm ι h).scale =
        ι (F.scale) * ι (F.magnitude (F.map ι ι.injective).firstTwin) ^ 2 :=
  ((F.map ι ι.injective).posScale_spec (T := F.purifiedTransport ι h)).2

/-- `J` sends `ζ_k r_k` to `ρ_k / ρ_{k₀}`. -/
theorem purifiedForm_weight (k : Fin F.twins) :
    transport (F.purifiedTransport ι h).π (F.purifiedTransport ι h).γ
      ((F.map ι ι.injective).posRoot (T := F.purifiedTransport ι h) k *
        (F.purifiedForm ι h).magnitude k) =
        ι (F.magnitude k) / ι (F.magnitude (F.map ι ι.injective).firstTwin) := by
  rw [show (F.map ι ι.injective).posRoot (T := F.purifiedTransport ι h) k *
      (F.purifiedForm ι h).magnitude k =
      (F.map ι ι.injective).posWeight (T := F.purifiedTransport ι h) k from
    ((F.map ι ι.injective).posWeight_eq (T := F.purifiedTransport ι h) k).symm]
  exact ((F.map ι ι.injective).posWeight_spec (T := F.purifiedTransport ι h) k).2

include F h in
/-- **The class tests from the normal form**: the purification passes the rank
test and the profile law on both shores. -/
theorem purifiedForm_m1Pass : M1Pass B := F.m1Pass_of_purification ι h

/-- **The converse of Lemma 25.6 over the algebraic numbers**: for a
purification that is the complex image of a table `A'` of algebraic numbers,
the normal form of the purification read back on `A'`. Its colours, bits,
indices, twin numbers and phases (up to the roots of unity of the
magnitudes) are those of `F`, and its magnitudes are positive rationals. -/
def purifiedPull {A' : Fin q → Fin q → Qbar} (h : IsPurification (fun x y => ι (A x y))
    (fun x y => ι (A' x y))) : NormalForm A' :=
  (F.purifiedForm ι h).pull (exists_preimage_of_isOfFinOrder ι) ι.injective

theorem purifiedPull_twins {A' : Fin q → Fin q → Qbar} (h : IsPurification (fun x y => ι (A x y))
    (fun x y => ι (A' x y))) : (F.purifiedPull ι h).twins = F.twins := rfl

theorem purifiedPull_colour {A' : Fin q → Fin q → Qbar} (h : IsPurification (fun x y => ι (A x y))
    (fun x y => ι (A' x y))) : (F.purifiedPull ι h).colour = F.colour := rfl

/-- The magnitudes of the form read back on `A'` are positive rationals. -/
theorem purifiedPull_magnitude_pos {A' : Fin q → Fin q → Qbar}
    (h : IsPurification (fun x y => ι (A x y)) (fun x y => ι (A' x y))) (k : Fin F.twins) :
    ∃ r : ℚ, 0 < r ∧ (F.purifiedPull ι h).magnitude k = r := by
  obtain ⟨r1, h1, e1⟩ := F.purifiedForm_magnitude_pos ι h k
  obtain ⟨r0, h0, e0⟩ := F.purifiedForm_magnitude_pos ι h (F.purifiedForm ι h).firstTwin
  refine ⟨r1 / r0, div_pos h1 h0, ι.injective ?_⟩
  have e := (F.purifiedForm ι h).map_pullMagnitude (exists_preimage_of_isOfFinOrder ι) k
  rw [map_ratCast]
  push_cast
  rw [← e1, ← e0]
  exact e

end NormalForm

/-! ### Bipartite blocks -/

namespace BipartiteNormalForm

variable {l r : ℕ} {A : Fin l → Fin r → Qbar} (F : BipartiteNormalForm A) (ι : Qbar →+* ℂ)
  {B : Fin l → Fin r → ℂ} (h : IsPurification (fun x y => ι (A x y)) B)

include F in
theorem image_entry_ne_zero (x : Fin l) (y : Fin r) : ι (A x y) ≠ 0 :=
  (map_ne_zero _).mpr (F.entry_ne_zero x y)

include F in
/-- The map `J` back from the purification to the complex image of the block. -/
def purifiedTransport : BackTransport B (fun x y => ι (A x y)) :=
  h.backTransport (F.image_entry_ne_zero ι)

/-- **The converse of Lemma 25.6**, bipartite blocks: the bipartite normal form
of the purification, with positive rational magnitudes on both sides. -/
@[reducible] def purifiedForm : BipartiteNormalForm B :=
  (F.map ι ι.injective).positiveForm (T := F.purifiedTransport ι h)

theorem purifiedForm_bits : (F.purifiedForm ι h).bits = F.bits := rfl

theorem purifiedForm_order : (F.purifiedForm ι h).order = F.order := rfl

theorem purifiedForm_rowTwins : (F.purifiedForm ι h).rowTwins = F.rowTwins := rfl

theorem purifiedForm_colTwins : (F.purifiedForm ι h).colTwins = F.colTwins := rfl

theorem purifiedForm_rowColour : (F.purifiedForm ι h).rowColour = F.rowColour := rfl

theorem purifiedForm_colColour : (F.purifiedForm ι h).colColour = F.colColour := rfl

theorem purifiedForm_hadamard (a b : Fin F.order) :
    (F.purifiedForm ι h).hadamard a b = ι (F.hadamard a b) := rfl

theorem purifiedForm_rowMagnitude_pos (k : Fin F.rowTwins) :
    ∃ q : ℚ, 0 < q ∧ (F.purifiedForm ι h).rowMagnitude k = q :=
  ⟨_, (F.purifiedTransport ι h).positive _, rfl⟩

theorem purifiedForm_colMagnitude_pos (k : Fin F.colTwins) :
    ∃ q : ℚ, 0 < q ∧ (F.purifiedForm ι h).colMagnitude k = q :=
  ⟨_, (F.purifiedTransport ι h).positive _, rfl⟩

theorem purifiedForm_rowMagnitude_eq_iff (k k' : Fin F.rowTwins) :
    (F.purifiedForm ι h).rowMagnitude k = (F.purifiedForm ι h).rowMagnitude k' ↔
      F.rowMagnitude k = F.rowMagnitude k' :=
  (sideMagnitude_eq_iff (T := F.purifiedTransport ι h) _ _ _
    (F.map ι ι.injective).rowMagnitude_reduced k k').trans
    ⟨fun h' => ι.injective h', fun h' => by
      show ι (F.rowMagnitude k) = ι (F.rowMagnitude k')
      rw [h']⟩

theorem purifiedForm_colMagnitude_eq_iff (k k' : Fin F.colTwins) :
    (F.purifiedForm ι h).colMagnitude k = (F.purifiedForm ι h).colMagnitude k' ↔
      F.colMagnitude k = F.colMagnitude k' :=
  (sideMagnitude_eq_iff (T := F.purifiedTransport ι h) _ _ _
    (F.map ι ι.injective).colMagnitude_reduced k k').trans
    ⟨fun h' => ι.injective h', fun h' => by
      show ι (F.colMagnitude k) = ι (F.colMagnitude k')
      rw [h']⟩

theorem purifiedForm_rowPhase :
    ∃ ζ : Fin F.rowTwins → ℂ, (∀ k, IsOfFinOrder (ζ k)) ∧
      (∀ k k', F.rowMagnitude k = F.rowMagnitude k' → ζ k = ζ k') ∧
      ∀ s a k, (F.purifiedForm ι h).rowPhase s a k = ζ k * ι (F.rowPhase s a k) := by
  refine ⟨sideRoot (T := F.purifiedTransport ι h) _ _ (F.map ι ι.injective).inJ_rowMagnitude,
    sideRoot_torsion _ _ _, fun k k' e => ?_, fun _ _ _ => rfl⟩
  exact sideRoot_eq _ _ _ (F.map ι ι.injective).rowMagnitude_reduced k k'
    ((F.purifiedForm_rowMagnitude_eq_iff ι h k k').mpr e)

theorem purifiedForm_colPhase :
    ∃ ζ : Fin F.colTwins → ℂ, (∀ k, IsOfFinOrder (ζ k)) ∧
      (∀ k k', F.colMagnitude k = F.colMagnitude k' → ζ k = ζ k') ∧
      ∀ s a k, (F.purifiedForm ι h).colPhase s a k = ζ k * ι (F.colPhase s a k) := by
  refine ⟨sideRoot (T := F.purifiedTransport ι h) _ _ (F.map ι ι.injective).inJ_colMagnitude,
    sideRoot_torsion _ _ _, fun k k' e => ?_, fun _ _ _ => rfl⟩
  exact sideRoot_eq _ _ _ (F.map ι ι.injective).colMagnitude_reduced k k'
    ((F.purifiedForm_colMagnitude_eq_iff ι h k k').mpr e)

/-- `J` sends each coupling of the new form to the coupling of `F`. -/
theorem purifiedForm_coupling (j : Fin F.bits) :
    transport (F.purifiedTransport ι h).π (F.purifiedTransport ι h).γ
      ((F.purifiedForm ι h).coupling j) = ι (F.coupling j) :=
  ((F.map ι ι.injective).inJ_coupling (T := F.purifiedTransport ι h) j).choose_spec.2

include F h in
/-- **The class tests from the normal form**, bipartite blocks: the
purification passes the rank test and the profile law on both shores. -/
theorem purifiedForm_m1Pass : M1Pass B := F.m1Pass_of_purification ι h

/-- **The converse of Lemma 25.6 over the algebraic numbers**, bipartite
blocks: the bipartite normal form of the purification read back on a table
`A'` of algebraic numbers whose complex image it is. -/
def purifiedPull {A' : Fin l → Fin r → Qbar} (h : IsPurification (fun x y => ι (A x y))
    (fun x y => ι (A' x y))) : BipartiteNormalForm A' :=
  (F.purifiedForm ι h).pull (exists_preimage_of_isOfFinOrder ι) ι.injective

theorem purifiedPull_rowColour {A' : Fin l → Fin r → Qbar}
    (h : IsPurification (fun x y => ι (A x y)) (fun x y => ι (A' x y))) :
    (F.purifiedPull ι h).rowColour = F.rowColour := rfl

theorem purifiedPull_colColour {A' : Fin l → Fin r → Qbar}
    (h : IsPurification (fun x y => ι (A x y)) (fun x y => ι (A' x y))) :
    (F.purifiedPull ι h).colColour = F.colColour := rfl

theorem purifiedPull_rowMagnitude_pos {A' : Fin l → Fin r → Qbar}
    (h : IsPurification (fun x y => ι (A x y)) (fun x y => ι (A' x y))) (k : Fin F.rowTwins) :
    ∃ q : ℚ, 0 < q ∧ (F.purifiedPull ι h).rowMagnitude k = q := by
  obtain ⟨r1, h1, e1⟩ := F.purifiedForm_rowMagnitude_pos ι h k
  obtain ⟨r0, h0, e0⟩ := F.purifiedForm_rowMagnitude_pos ι h (F.purifiedForm ι h).firstRowTwin
  refine ⟨r1 / r0, div_pos h1 h0, ι.injective ?_⟩
  have e := map_pre ((F.purifiedForm ι h).mem_range_rowMagnitude
    (exists_preimage_of_isOfFinOrder ι) k)
  rw [map_ratCast]
  push_cast
  rw [← e1, ← e0]
  exact e

theorem purifiedPull_colMagnitude_pos {A' : Fin l → Fin r → Qbar}
    (h : IsPurification (fun x y => ι (A x y)) (fun x y => ι (A' x y))) (k : Fin F.colTwins) :
    ∃ q : ℚ, 0 < q ∧ (F.purifiedPull ι h).colMagnitude k = q := by
  obtain ⟨r1, h1, e1⟩ := F.purifiedForm_colMagnitude_pos ι h k
  obtain ⟨r0, h0, e0⟩ := F.purifiedForm_colMagnitude_pos ι h (F.purifiedForm ι h).firstColTwin
  refine ⟨r1 / r0, div_pos h1 h0, ι.injective ?_⟩
  have e := map_pre ((F.purifiedForm ι h).mem_range_colMagnitude
    (exists_preimage_of_isOfFinOrder ι) k)
  rw [map_ratCast]
  push_cast
  rw [← e1, ← e0]
  exact e

end BipartiteNormalForm

/-! ### The prime purification of the chain -/

/-- **The class tests of the prime purification, from a normal form**
(nonbipartite blocks): for the block of a zero-free presentation in normal
form, the prime purification passes the class tests. -/
theorem m1Pass_primePurifiedExact_of_normalForm {q : ℕ} (P : Presentation q)
    (F : NormalForm P.denotation.table) (pure : P.field.K → ℂ)
    (hpure : IsPrimeGroupPurification
      (purificationPresentation P)
      (presentationComplexEmbedding (purificationPresentation P))
      (fun _ : Unit => 1) (binaryFamily P.interaction) pure)
    (zeroFree : ∀ i j, P.interaction.table i j ≠ 0) :
    (EdgeProblem.ordinary (primePurifiedExactPresentation P pure)).M1Pass :=
  F.purifiedForm_m1Pass SymPlGH.Bridge.qbarComplexEmbedding
    (isPurification_primePurifiedExact P pure hpure zeroFree)

/-- **The class tests of the prime purification, from a normal form**
(bipartite blocks): for a zero-free rectangular block in bipartite normal
form, the prime purification of its symmetric block, restricted to the
rectangular block, passes the class tests. -/
theorem m1Pass_primePurifiedCross_of_normalForm {l r : ℕ} (F : ExactFieldPresentation)
    (B : Fin l → Fin r → F.K) (Fb : BipartiteNormalForm fun x y => F.intoQbar (B x y))
    (zeroFree : ∀ i j, B i j ≠ 0)
    (pure : (SymPlGH.TwoSorted.unmarkedPresentation F B).symmetricBlockPresentation.field.K → ℂ)
    (hpure : IsPrimeGroupPurification
      (purificationPresentation (SymPlGH.TwoSorted.unmarkedPresentation F
        B).symmetricBlockPresentation)
      (presentationComplexEmbedding
        (purificationPresentation (SymPlGH.TwoSorted.unmarkedPresentation F
          B).symmetricBlockPresentation))
      (fun _ : Unit => 1)
      (binaryFamily (SymPlGH.TwoSorted.unmarkedPresentation F
        B).symmetricBlockPresentation.interaction)
      pure) :
    (EdgeProblem.sorted F (primePurifiedCrossPresentation
      (SymPlGH.TwoSorted.unmarkedPresentation F B) pure).block).M1Pass :=
  Fb.purifiedForm_m1Pass SymPlGH.Bridge.qbarComplexEmbedding
    (isPurification_primePurifiedCross F B zeroFree pure hpure)

/-- **The normal form of the prime purification, from a normal form**
(nonbipartite blocks), over the algebraic numbers, with positive rational
magnitudes (`primePurifiedExactForm_magnitude_pos`). -/
def primePurifiedExactForm {q : ℕ} (P : Presentation q)
    (F : NormalForm P.denotation.table) (pure : P.field.K → ℂ)
    (hpure : IsPrimeGroupPurification
      (purificationPresentation P)
      (presentationComplexEmbedding (purificationPresentation P))
      (fun _ : Unit => 1) (binaryFamily P.interaction) pure)
    (zeroFree : ∀ i j, P.interaction.table i j ≠ 0) :
    NormalForm (primePurifiedExactPresentation P pure).denotation.table :=
  F.purifiedPull SymPlGH.Bridge.qbarComplexEmbedding
    (A' := (primePurifiedExactPresentation P pure).denotation.table)
    (isPurification_primePurifiedExact P pure hpure zeroFree)

theorem primePurifiedExactForm_magnitude_pos {q : ℕ} (P : Presentation q)
    (F : NormalForm P.denotation.table) (pure : P.field.K → ℂ)
    (hpure : IsPrimeGroupPurification
      (purificationPresentation P)
      (presentationComplexEmbedding (purificationPresentation P))
      (fun _ : Unit => 1) (binaryFamily P.interaction) pure)
    (zeroFree : ∀ i j, P.interaction.table i j ≠ 0) :
    ∀ k, ∃ r : ℚ, 0 < r ∧
      (primePurifiedExactForm P F pure hpure zeroFree).magnitude k = r :=
  F.purifiedPull_magnitude_pos SymPlGH.Bridge.qbarComplexEmbedding
    (A' := (primePurifiedExactPresentation P pure).denotation.table)
    (isPurification_primePurifiedExact P pure hpure zeroFree)

/-- **The bipartite normal form of the prime purification, from a bipartite
normal form**, over the algebraic numbers, with positive rational magnitudes on
both sides. -/
def primePurifiedCrossForm {l r : ℕ} (F : ExactFieldPresentation)
    (B : Fin l → Fin r → F.K) (Fb : BipartiteNormalForm fun x y => F.intoQbar (B x y))
    (zeroFree : ∀ i j, B i j ≠ 0)
    (pure : (SymPlGH.TwoSorted.unmarkedPresentation F B).symmetricBlockPresentation.field.K → ℂ)
    (hpure : IsPrimeGroupPurification
      (purificationPresentation (SymPlGH.TwoSorted.unmarkedPresentation F
        B).symmetricBlockPresentation)
      (presentationComplexEmbedding
        (purificationPresentation (SymPlGH.TwoSorted.unmarkedPresentation F
          B).symmetricBlockPresentation))
      (fun _ : Unit => 1)
      (binaryFamily (SymPlGH.TwoSorted.unmarkedPresentation F
        B).symmetricBlockPresentation.interaction)
      pure) :
    BipartiteNormalForm fun x y => F.intoQbar ((primePurifiedCrossPresentation
      (SymPlGH.TwoSorted.unmarkedPresentation F B) pure).block x y) :=
  Fb.purifiedPull SymPlGH.Bridge.qbarComplexEmbedding
    (A' := fun x y => F.intoQbar ((primePurifiedCrossPresentation
      (SymPlGH.TwoSorted.unmarkedPresentation F B) pure).block x y))
    (isPurification_primePurifiedCross F B zeroFree pure hpure)

theorem primePurifiedCrossForm_magnitude_pos {l r : ℕ} (F : ExactFieldPresentation)
    (B : Fin l → Fin r → F.K) (Fb : BipartiteNormalForm fun x y => F.intoQbar (B x y))
    (zeroFree : ∀ i j, B i j ≠ 0)
    (pure : (SymPlGH.TwoSorted.unmarkedPresentation F B).symmetricBlockPresentation.field.K → ℂ)
    (hpure : IsPrimeGroupPurification
      (purificationPresentation (SymPlGH.TwoSorted.unmarkedPresentation F
        B).symmetricBlockPresentation)
      (presentationComplexEmbedding
        (purificationPresentation (SymPlGH.TwoSorted.unmarkedPresentation F
          B).symmetricBlockPresentation))
      (fun _ : Unit => 1)
      (binaryFamily (SymPlGH.TwoSorted.unmarkedPresentation F
        B).symmetricBlockPresentation.interaction)
      pure) :
    (∀ k, ∃ q : ℚ, 0 < q ∧ (primePurifiedCrossForm F B Fb zeroFree pure hpure).rowMagnitude k = q) ∧
      ∀ k, ∃ q : ℚ, 0 < q ∧ (primePurifiedCrossForm F B Fb zeroFree pure hpure).colMagnitude k = q :=
  ⟨Fb.purifiedPull_rowMagnitude_pos SymPlGH.Bridge.qbarComplexEmbedding
    (A' := fun x y => F.intoQbar ((primePurifiedCrossPresentation
      (SymPlGH.TwoSorted.unmarkedPresentation F B) pure).block x y))
    (isPurification_primePurifiedCross F B zeroFree pure hpure),
   Fb.purifiedPull_colMagnitude_pos SymPlGH.Bridge.qbarComplexEmbedding
    (A' := fun x y => F.intoQbar ((primePurifiedCrossPresentation
      (SymPlGH.TwoSorted.unmarkedPresentation F B) pure).block x y))
    (isPurification_primePurifiedCross F B zeroFree pure hpure)⟩


/-- **The chain's data from a given normal form** (nonbipartite blocks): the
prime purification passes the class tests and has a normal form with positive
rational magnitudes. -/
theorem m1Pass_of_normalForm {q : ℕ} (P : Presentation q) (hq : 0 < q)
    (zeroFree : ∀ i j, P.interaction.table i j ≠ 0) (pure : P.field.K → ℂ)
    (hpure : IsPrimeGroupPurification
      (purificationPresentation P)
      (presentationComplexEmbedding (purificationPresentation P))
      (fun _ : Unit => 1) (binaryFamily P.interaction) pure)
    (F : NormalForm P.denotation.table) :
    (EdgeProblem.ordinary (primePurifiedExactPresentation P pure)).M1Pass ∧
      ∃ F' : NormalForm (primePurifiedExactPresentation P pure).denotation.table,
        ∀ k, ∃ r : ℚ, 0 < r ∧ F'.magnitude k = r :=
  have _ := hq
  ⟨m1Pass_primePurifiedExact_of_normalForm P F pure hpure zeroFree,
    primePurifiedExactForm P F pure hpure zeroFree,
    primePurifiedExactForm_magnitude_pos P F pure hpure zeroFree⟩

/-- **The chain's data from a given bipartite normal form**: the prime
purification of the symmetric block, restricted to the rectangular block,
passes the class tests and has a bipartite normal form with positive rational
magnitudes on both sides. -/
theorem m1Pass_of_bipartiteNormalForm {l r : ℕ} (F : ExactFieldPresentation)
    (B : Fin l → Fin r → F.K) (hl : 0 < l) (hr : 0 < r) (zeroFree : ∀ i j, B i j ≠ 0)
    (pure : (SymPlGH.TwoSorted.unmarkedPresentation F B).symmetricBlockPresentation.field.K → ℂ)
    (hpure : IsPrimeGroupPurification
      (purificationPresentation (SymPlGH.TwoSorted.unmarkedPresentation F
        B).symmetricBlockPresentation)
      (presentationComplexEmbedding
        (purificationPresentation (SymPlGH.TwoSorted.unmarkedPresentation F
          B).symmetricBlockPresentation))
      (fun _ : Unit => 1)
      (binaryFamily (SymPlGH.TwoSorted.unmarkedPresentation F
        B).symmetricBlockPresentation.interaction)
      pure)
    (Fb : BipartiteNormalForm fun x y => F.intoQbar (B x y)) :
    (EdgeProblem.sorted F (primePurifiedCrossPresentation
      (SymPlGH.TwoSorted.unmarkedPresentation F B) pure).block).M1Pass ∧
      ∃ F' : BipartiteNormalForm fun x y => F.intoQbar ((primePurifiedCrossPresentation
          (SymPlGH.TwoSorted.unmarkedPresentation F B) pure).block x y),
        (∀ k, ∃ q : ℚ, 0 < q ∧ F'.rowMagnitude k = q) ∧
          ∀ k, ∃ q : ℚ, 0 < q ∧ F'.colMagnitude k = q :=
  have _ := hl
  have _ := hr
  ⟨m1Pass_primePurifiedCross_of_normalForm F B Fb zeroFree pure hpure,
    primePurifiedCrossForm F B Fb zeroFree pure hpure,
    primePurifiedCrossForm_magnitude_pos F B Fb zeroFree pure hpure⟩

end SymPlGH.Paper
