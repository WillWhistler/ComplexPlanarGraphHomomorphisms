module

public import SymPlGH.Paper.RealHadamard.CofacialPinsProgramTwin
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSizedBooleanCosetPrinter
public import SymPlGH.Algorithm.Pfaffian.BooleanParityBasisAffineBackSubstitution

/-!
# The sum over the label system by elimination and pair completion

After elimination, the solutions of the label system are parametrised without
multiplicity by the free columns, affinely: a parameter vector `x` gives the
labelling `s₀ + Λ x` with `Λ` additive and valued in the direction space. With
the pins on one face the phase has degree two on this family, and its sum is
`(-1)^φ(s₀)` times the pair-completion value of the phase table printed on the
coset of the elimination.
-/

@[expose] public section

namespace SymPlGH.Paper.RealHadamard

open PlanarCounting.Statement SymPlGH.Paper.Example SymPlGH.Problem.GraphMatrix
open SymPlGH.Algorithm.Pfaffian SymPlGH.Core SymPlGH.Complexity.Structured SymPlGH.Bridge
open SymPlGH.Bridge.FiniteNetworkCyclicSmith

/-! ## A quadratic sum over a family of directions -/

/-- **Quadratic sums over a family.** If the third differences of `φ` vanish at `s₀`
in directions from `W`, then for any family `g` in `W` the sum of `(-1)^φ` over
the points `s₀ + ∑ bᵢ gᵢ` is `(-1)^φ(s₀)` times the pair-completion value of the
polar table and the unary phases on `g`. -/
theorem sum_bitSign_family_eq_gaussianPair {M : Type} [AddCommGroup M] [Module (ZMod 2) M]
    {K : Type} [CommRing K] (ι : K) (hι : ι ^ 2 = -1)
    {W : Submodule (ZMod 2) M} {φ : M → ZMod 2} {s₀ : M}
    (h : ThirdDifferencesVanish φ s₀ W) {k : ℕ} (g : Fin k → W) :
    ∑ bits : Fin k → Bool, bitSign K (φ (s₀ + ((∑ i, boolToF2 (bits i) • g i : W) : M))) =
      bitSign K (φ s₀) * gaussianPairValue ι (booleanFullPhaseGaussianPair
        (booleanMatrixOfFn (polarMatrix φ s₀ fun i => (g i : M)),
          List.ofFn (phaseRow φ s₀ fun i => (g i : M)))) := by
  have hval := BooleanModFourQuadratic.gaussianPair_value_ofFn (phaseQuadratic h) ι hι
    g (polarMatrix φ s₀ fun i => (g i : M)) (phaseRow φ s₀ fun i => (g i : M))
    (fun i j => by exact boolToF2_decide _) (fun i => by
      show (((evenLift (φ (s₀ + (g i : M)) + φ s₀)).val : ℕ) : ZMod 4) = _
      exact ZMod.natCast_zmod_val _)
  rw [← hval]
  unfold BooleanModFourQuadratic.coordinateValue
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun bits _ => ?_
  change _ = _ * fourthPhase ι (evenLift (φ (s₀ + _) + φ s₀))
  rw [fourthPhase_evenLift ι hι, bitSign_add, ← mul_assoc, mul_comm (bitSign K (φ s₀)),
    mul_assoc, bitSign_mul_self, mul_one]

/-! ## Label words as lists -/

/-- The labelling read from a list word: bit `v` and bit `n + v`, `false` when
missing. -/
def labelOfList (n : ℕ) (w : List Bool) (v : Fin n) : ZMod 2 × ZMod 2 :=
  (boolToF2 (w.getD v false), boolToF2 (w.getD (n + v) false))

theorem labelOfWord_eq_labelOfList {n : ℕ} (a : Fin (2 * n) → Bool) :
    labelOfWord a = labelOfList n (List.ofFn a) := by
  funext v
  simp only [labelOfWord, labelOfList]
  rw [getD_ofFn_false a ⟨v, by omega⟩, getD_ofFn_false a ⟨n + v, by omega⟩]

theorem ofFn_getD_eq {w : List Bool} {m : ℕ} (hw : w.length = m) :
    List.ofFn (fun j : Fin m => w.getD j false) = w := by
  subst hw
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp

theorem getD_boolRowXorPadded (first second : List Bool) (index : ℕ)
    (hindex : index < first.length) :
    (boolRowXorPadded first second).getD index false =
      (first.getD index false ^^ second.getD index false) := by
  have hpadded : index < (boolRowXorPadded first second).length := by
    simpa [boolRowXorPadded] using hindex
  rw [List.getD_eq_getElem _ _ hpadded, List.getD_eq_getElem _ _ hindex]
  simp only [boolRowXorPadded, List.getElem_mapIdx, List.getD_eq_getElem?_getD]

theorem labelOfList_xorPadded {n : ℕ} {a : List Bool} (ha : a.length = 2 * n) (b : List Bool) :
    labelOfList n (boolRowXorPadded a b) = labelOfList n a + labelOfList n b := by
  funext v
  simp only [labelOfList, Pi.add_apply, Prod.mk_add_mk]
  rw [getD_boolRowXorPadded _ _ _ (by omega), getD_boolRowXorPadded _ _ _ (by omega),
    boolToF2_xor, boolToF2_xor]

theorem boolRowXor_eq_padded {a b : List Bool} (h : a.length = b.length) :
    boolRowXor a b = boolRowXorPadded a b := (boolRowXorPadded_eq_boolRowXor a b h).symm

theorem decide_boolToF2 (b : Bool) : decide (boolToF2 b = 1) = b := by cases b <;> rfl

theorem labelling_neg_eq {n : ℕ} (u : Fin n → ZMod 2 × ZMod 2) : -u = u := by
  funext v
  refine Prod.ext ?_ ?_ <;> simp only [Pi.neg_apply, Prod.fst_neg, Prod.snd_neg] <;>
    exact ZMod.neg_eq_self_mod_two _

theorem labelling_add_self {n : ℕ} (u : Fin n → ZMod 2 × ZMod 2) : u + u = 0 := by
  funext v
  refine Prod.ext ?_ ?_ <;>
    simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, Pi.zero_apply, Prod.fst_zero,
      Prod.snd_zero] <;> exact zmod_two_add_self' _

theorem boolRowXor_replicate_false_left' (f : List Bool) :
    boolRowXor (List.replicate f.length false) f = f := by
  induction f with
  | nil => rfl
  | cons b rest ih =>
    change (false ^^ b) :: boolRowXor (List.replicate rest.length false) rest = b :: rest
    rw [ih]
    cases b <;> rfl

section Coset

variable (source : PinnedGraphCode 64) (basis : BoolParityBasis)

/-- The free-column word of a parameter vector. -/
def freeWord (x : Fin (boolBasisFreeCount basis) → ZMod 2) : List Bool :=
  List.ofFn fun i => decide (x i = 1)

/-- The labelling at the coset point of a parameter vector. -/
def cosetPoint (x : Fin (boolBasisFreeCount basis) → ZMod 2) :
    Fin source.val.1.val.variableCount → ZMod 2 × ZMod 2 :=
  labelOfList source.val.1.val.variableCount (boolBasisBackSubstituteFree basis (freeWord basis x))

variable {source basis}
variable (hres : boolBasisAddRows (List.replicate (2 * source.val.1.val.variableCount) none)
    (labelRows source.val.1.val.variableCount (codeEdges source)
      (pinTable source.val.1.val.variableCount source.val.2)) = some basis)

include hres in
theorem basis_length : basis.length = 2 * source.val.1.val.variableCount := by
  have h := boolBasisAddRows_result_length _ _ (by
    simpa using length_of_mem_labelRows _ _ _) basis hres
  simpa using h

include hres in
theorem backSubstitute_length (free : List Bool) :
    (boolBasisBackSubstituteFree basis free).length = 2 * source.val.1.val.variableCount := by
  rw [boolBasisBackSubstituteFree_length, basis_length hres]

include hres in
theorem homogeneous_length (free : List Bool) :
    (boolBasisBackSubstituteFree (boolBasisHomogeneous basis) free).length =
      2 * source.val.1.val.variableCount := by
  rw [boolBasisBackSubstituteFree_length, boolBasisHomogeneous_length, basis_length hres]

theorem freeWord_length (x : Fin (boolBasisFreeCount basis) → ZMod 2) :
    (freeWord basis x).length = boolBasisFreeCount basis := by
  simp [freeWord]

theorem freeWord_add (x y : Fin (boolBasisFreeCount basis) → ZMod 2) :
    freeWord basis (x + y) = boolRowXor (freeWord basis x) (freeWord basis y) := by
  unfold freeWord boolRowXor
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_ofFn, List.getElem_zipWith, Pi.add_apply]
    rcases zmod_two_cases (x ⟨i, by simpa using h1⟩) with e1 | e1 <;>
      rcases zmod_two_cases (y ⟨i, by simpa using h1⟩) with e2 | e2 <;>
      simp [e1, e2, zmod_two_one_add_one]

end Coset

section Rows

variable {n : ℕ} {rows : List BoolParityRow}
variable (hwidth : ∀ row ∈ rows, row.1.length = 2 * n)

/-- The labelling at the coset point of a parameter vector. -/
def rowsCosetPoint (n : ℕ) (basis : BoolParityBasis) (x : Fin (boolBasisFreeCount basis) → ZMod 2) :
    Fin n → ZMod 2 × ZMod 2 :=
  labelOfList n (boolBasisBackSubstituteFree basis (freeWord basis x))

variable {basis : BoolParityBasis}
variable (hres : boolBasisAddRows (List.replicate (2 * n) none) rows = some basis)

include hwidth hres in
theorem rows_basis_length : basis.length = 2 * n := by
  have h := boolBasisAddRows_result_length _ _ hwidth basis hres
  simpa using h

include hwidth hres in
theorem rowsCosetPoint_add (x y : Fin (boolBasisFreeCount basis) → ZMod 2) :
    rowsCosetPoint n basis (x + y) + rowsCosetPoint n basis 0 =
      rowsCosetPoint n basis x + rowsCosetPoint n basis y := by
  have hlen : ∀ free, (boolBasisBackSubstituteFree basis free).length = 2 * n := fun free => by
    rw [boolBasisBackSubstituteFree_length, rows_basis_length hwidth hres]
  have hhom : ∀ free, (boolBasisBackSubstituteFree (boolBasisHomogeneous basis) free).length =
      2 * n :=
    fun free => by
      rw [boolBasisBackSubstituteFree_length, boolBasisHomogeneous_length,
          rows_basis_length hwidth hres]
  have hx := freeWord_length (basis := basis) x
  have hy := freeWord_length (basis := basis) y
  have haff := boolBasisBackSubstituteFree_affine basis (freeWord basis x) (freeWord basis y) hx hy
  have hzero : freeWord basis 0 = List.replicate (boolBasisFreeCount basis) false := by
    simp [freeWord]
  have haff0 := boolBasisBackSubstituteFree_affine basis (freeWord basis 0) (freeWord basis y)
    (freeWord_length _) hy
  have hxor0 : boolRowXor (freeWord basis 0) (freeWord basis y) = freeWord basis y := by
    rw [hzero, ← hy, boolRowXor_replicate_false_left']
  rw [hxor0] at haff0
  unfold rowsCosetPoint
  have e1 : labelOfList n (boolBasisBackSubstituteFree basis (freeWord basis (x + y))) =
      labelOfList n (boolBasisBackSubstituteFree basis (freeWord basis x)) +
        labelOfList n (boolBasisBackSubstituteFree (boolBasisHomogeneous basis)
            (freeWord basis y)) := by
    rw [freeWord_add, haff, boolRowXor_eq_padded (by rw [hlen, hhom]), labelOfList_xorPadded
        (hlen _)]
  have e2 : labelOfList n (boolBasisBackSubstituteFree basis (freeWord basis y)) =
      labelOfList n (boolBasisBackSubstituteFree basis (freeWord basis 0)) +
        labelOfList n (boolBasisBackSubstituteFree (boolBasisHomogeneous basis)
            (freeWord basis y)) := by
    rw [haff0, boolRowXor_eq_padded (by rw [hlen, hhom]), labelOfList_xorPadded (hlen _)]
  rw [e1, e2]
  abel

end Rows

section Coset

variable {source : PinnedGraphCode 64} {basis : BoolParityBasis}
variable (hres : boolBasisAddRows (List.replicate (2 * source.val.1.val.variableCount) none)
    (labelRows source.val.1.val.variableCount (codeEdges source)
      (pinTable source.val.1.val.variableCount source.val.2)) = some basis)

include hres in
/-- The coset points are additive up to the base point. -/
theorem cosetPoint_add (x y : Fin (boolBasisFreeCount basis) → ZMod 2) :
    cosetPoint source basis (x + y) + cosetPoint source basis 0 =
      cosetPoint source basis x + cosetPoint source basis y :=
  rowsCosetPoint_add (length_of_mem_labelRows _ _ _) hres x y

end Coset

section Sum

variable {source : PinnedGraphCode 64} {basis : BoolParityBasis}
variable (hnodup : (source.pins.map Prod.fst).Nodup)
variable (hres : boolBasisAddRows (List.replicate (2 * source.val.1.val.variableCount) none)
    (labelRows source.val.1.val.variableCount (codeEdges source)
      (pinTable source.val.1.val.variableCount source.val.2)) = some basis)

include hnodup hres in
/-- Every coset point lies in the solution space. -/
theorem cosetPoint_mem (x : Fin (boolBasisFreeCount basis) → ZMod 2) :
    cosetPoint source basis x ∈ solutionSet (codeGraph source.val.1) (pinnedSet source)
      (pinLabelBits twistDecode (pinColours source)) := by
  let free : Fin (boolBasisFreeCount basis) → Bool := fun i => decide (x i = 1)
  let e := boolBasisAddRowsFreeAssignmentEquiv _ _ (length_of_mem_labelRows _ _ _) basis hres
  have hlist := boolBasisAddRows_freeAssignmentEquiv_apply_list _ _
      (length_of_mem_labelRows _ _ _) basis hres free
  have hsat := (e free).property
  have hmem := (labelRows_satisfied_iff source hnodup (e free).val).mp hsat
  rw [labelOfWord_eq_labelOfList, hlist] at hmem
  exact hmem

/-- The directions of the coset: coset points relative to the base point. -/
def cosetDirection (source : PinnedGraphCode 64) (basis : BoolParityBasis) (hres : boolBasisAddRows
    (List.replicate (2 * source.val.1.val.variableCount) none)
    (labelRows source.val.1.val.variableCount (codeEdges source)
      (pinTable source.val.1.val.variableCount source.val.2)) = some basis) :
    (Fin (boolBasisFreeCount basis) → ZMod 2) →+
        (Fin source.val.1.val.variableCount → ZMod 2 × ZMod 2) where
  toFun x := cosetPoint source basis x + cosetPoint source basis 0
  map_zero' := labelling_add_self _
  map_add' x y := by
    have h := cosetPoint_add hres x y
    calc cosetPoint source basis (x + y) + cosetPoint source basis 0
        = cosetPoint source basis x + cosetPoint source basis y := h
      _ = (cosetPoint source basis x + cosetPoint source basis 0) +
          (cosetPoint source basis y + cosetPoint source basis 0) := by
        rw [add_add_add_comm, labelling_add_self, add_zero]

theorem cosetPoint_eq (x : Fin (boolBasisFreeCount basis) → ZMod 2) :
    cosetPoint source basis x = cosetPoint source basis 0 + cosetDirection source basis hres x := by
  change _ = cosetPoint source basis 0 + (cosetPoint source basis x + cosetPoint source basis 0)
  rw [add_comm (cosetPoint source basis x), ← add_assoc, labelling_add_self, zero_add]

include hnodup in
theorem cosetDirection_mem (x : Fin (boolBasisFreeCount basis) → ZMod 2) :
    cosetDirection source basis hres x ∈ directionSpace (codeGraph source.val.1)
        (pinnedSet source) := by
  have h := (mem_solutionSet_iff (cosetPoint_mem hnodup hres 0) _).mp (cosetPoint_mem hnodup hres x)
  rw [sub_eq_add_neg, labelling_neg_eq] at h
  exact h

theorem cosetDirection_smul (c : ZMod 2) (x : Fin (boolBasisFreeCount basis) → ZMod 2) :
    cosetDirection source basis hres (c • x) = c • cosetDirection source basis hres x := by
  rcases zmod_two_cases c with rfl | rfl
  · simp
  · simp

/-- The phase on the free parameters. -/
def cosetPhase (source : PinnedGraphCode 64) (basis : BoolParityBasis)
    (x : Fin (boolBasisFreeCount basis) → ZMod 2) : ZMod 2 :=
  pinPhase (codeGraph source.val.1) (pinnedSet source)
      (pinIndexBits twistDecode (pinColours source))
    (cosetPoint source basis x)

include hnodup hres in
/-- **With the pins on one face, the phase on the free parameters has degree two.** -/
theorem thirdDifferences_cosetPhase (hplane :
    (apexGraph (codeGraph source.val.1) (pinnedSet source)).IsPlane)
    {side : Fin source.val.1.val.variableCount → Bool}
        (hside : (codeGraph source.val.1).ProperSide side) :
    ThirdDifferencesVanish (cosetPhase source basis) 0 ⊤ := by
  have h := thirdDifferences_pinPhase hplane hside (pinLabelBits twistDecode (pinColours source))
    (pinIndexBits twistDecode (pinColours source)) (cosetPoint_mem hnodup hres 0)
  intro x _ y _ z _
  have hxyz := h _ (cosetDirection_mem hnodup hres x) _ (cosetDirection_mem hnodup hres y) _
    (cosetDirection_mem hnodup hres z)
  rw [← hxyz]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl
    fun c _ => ?_
  unfold cosetPhase
  rw [cosetPoint_eq hres, zero_add, map_add, map_add, cosetDirection_smul, cosetDirection_smul,
    cosetDirection_smul, ← add_assoc, ← add_assoc]

end Sum

/-! ## Label words and labellings -/

/-- Label words of length `2n` are the labellings of `n` vertices. -/
def labelWordEquiv (n : ℕ) : (Fin (2 * n) → Bool) ≃ (Fin n → ZMod 2 × ZMod 2) where
  toFun := labelOfWord
  invFun ℓ j := if h : j.val < n then decide ((ℓ ⟨j, h⟩).1 = 1)
    else decide ((ℓ ⟨j - n, by omega⟩).2 = 1)
  left_inv a := by
    funext j
    by_cases h : j.val < n
    · simp only [h, dite_true, labelOfWord]
      exact decide_boolToF2 _
    · simp only [h, dite_false, labelOfWord]
      exact (decide_boolToF2 _).trans (congrArg a (Fin.ext (by simp; omega)))
  right_inv ℓ := by
    funext v
    refine Prod.ext ?_ ?_
    · simp only [labelOfWord, v.isLt, dite_true, boolToF2_decide]
    · have h : ¬ (n + v.val < n) := by omega
      simp only [labelOfWord, h, dite_false, boolToF2_decide]
      congr 2
      ext
      simp

section Value

variable {source : PinnedGraphCode 64}
variable (hnodup : (source.pins.map Prod.fst).Nodup)

open Classical in
include hnodup in
/-- The solution sum as a sum over the solutions of the label system. -/
theorem solutionSum_eq_labelRows :
    solutionSum (codeGraph source.val.1) (pinnedSet source)
        (pinLabelBits twistDecode (pinColours source))
            (pinIndexBits twistDecode (pinColours source)) =
      ∑ a : Fin (2 * source.val.1.val.variableCount) → Bool,
        if ∀ row ∈ labelRows source.val.1.val.variableCount (codeEdges source)
            (pinTable source.val.1.val.variableCount source.val.2),
            BoolParityRow.Satisfied row (List.ofFn a)
        then bitSign ℤ (pinPhase (codeGraph source.val.1) (pinnedSet source)
          (pinIndexBits twistDecode (pinColours source)) (labelOfWord a)) else 0 := by
  unfold solutionSum
  refine (Fintype.sum_equiv (labelWordEquiv source.val.1.val.variableCount) _ _ fun a => ?_).symm
  have hiff := labelRows_satisfied_iff source hnodup a
  by_cases hA : ∀ row ∈ labelRows source.val.1.val.variableCount (codeEdges source)
      (pinTable source.val.1.val.variableCount source.val.2), BoolParityRow.Satisfied row
          (List.ofFn a)
  · rw [ite_eq_left hA]
    have hB := hiff.mp hA
    exact (ite_eq_left hB).symm
  · rw [ite_eq_right hA]
    exact (ite_eq_right fun hB => hA (hiff.mpr hB)).symm

variable {basis : BoolParityBasis}
variable (hres : boolBasisAddRows (List.replicate (2 * source.val.1.val.variableCount) none)
    (labelRows source.val.1.val.variableCount (codeEdges source)
      (pinTable source.val.1.val.variableCount source.val.2)) = some basis)

include hnodup hres in
/-- The solution sum as a sum over the free parameters. -/
theorem solutionSum_eq_free :
    solutionSum (codeGraph source.val.1) (pinnedSet source)
        (pinLabelBits twistDecode (pinColours source))
            (pinIndexBits twistDecode (pinColours source)) =
      ∑ bits : Fin (boolBasisFreeCount basis) → Bool,
        bitSign ℤ (cosetPhase source basis fun i => boolToF2 (bits i)) := by
  rw [solutionSum_eq_labelRows hnodup,
    boolBasisAddRows_sum_over_free _ _ (length_of_mem_labelRows _ _ _) basis hres]
  refine Finset.sum_congr rfl fun bits _ => ?_
  have hlist := boolBasisAddRows_freeAssignmentEquiv_apply_list _ _
      (length_of_mem_labelRows _ _ _) basis hres bits
  unfold cosetPhase cosetPoint
  rw [labelOfWord_eq_labelOfList, hlist]
  congr 3
  unfold freeWord
  exact congrArg (boolBasisBackSubstituteFree basis)
    (congrArg List.ofFn (funext fun i => (decide_boolToF2 (bits i)).symm))

end Value

end SymPlGH.Paper.RealHadamard
