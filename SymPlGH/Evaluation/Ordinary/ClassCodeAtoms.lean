module

public import SymPlGH.Evaluation.Ordinary.StructuralFiniteType
public import SymPlGH.Evaluation.Structural.FlatAtoms
public import SymPlGH.Problem.Ordinary.OrdinaryUniformAtomChart
public import SymPlGH.Problem.Ordinary.OrdinaryAnchoredIdentity

/-!
# The code of the class library: atoms and their adjacent readings

Theorem 17.5 and Lemma 17.15. The
class library of an ordinary sheet at unit scale holds the identity of the pair (two parallel
wires), so its anchored expectation family is nonempty, and finite raw type gives finitely many
rays at four ports; the uniform code model (`exists_uniformCodeModel`) then applies
(`exists_classCodeModel`). Its block projections are the atoms of the code: orthogonal
projections of one rank summing to the identity, the vacuum atom fixing `η`
(`codeAtomsOf`); the code is transpose-closed (`transpose_mem_code`), and the code projection
`P_K` is an orthogonal projection fixing the cup (`codeProjection_orth`, `codeProjection_cup`),
placed by the model (`codePlacement`).

The two adjacent readings of `E_D` (Theorem 17.5) are binaries of the library: merging two adjacent ports of a
four-port tensor by COPY (`merge_last`, `merge_pairs`, `merge_crossed`).
Pointwise products of binaries are actual (two parallel binaries merged at both ends, a digon:
`mul_binary`), so finite rays at two ports give finitely many rays of their pointwise powers
(`flatInput_codeAtomsOf`, `classFlatInput`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Evaluation.Parity SymPlGH.Assembly
open SymPlGH.Evaluation.Structural Matrix
open scoped BigOperators Matrix Kronecker

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

section Model

variable {C : Type} [Fintype C] [DecidableEq C] {Lib : OrderedTensorLibrary C ℂ}

/-- The identity of the pair is an anchored expectation of a library holding the wire with a
nonzero scale. -/
theorem expectationFamily_nonempty_of_wire (T : Matrix (Fin 1 → C) (Fin 1 → C) ℂ)
    (actual : Lib.Rectangular T) (s : ℂ) (live : s ≠ 0) (read : T = s • 1) :
    (PlacedAnchoredChannel.expectationFamily Lib (RingHom.id ℂ)).Nonempty :=
  ⟨1, PlacedAnchoredChannel.one_mem_expectationFamily
    (Lib.pairPlacement_one T actual s live (by ext i j; simp [read]))⟩

variable [Nonempty C] (S : PlacedUniformCodeModel Lib (RingHom.id ℂ))

/-- The vacuum atom: the unique atom fixing `η`. -/
def codeVacuum : Fin S.split.blockCount :=
  Classical.choose (S.existsUnique_uniformAtom).exists

/-- The all-ones vector lies in the vacuum code atom and is killed by the others. -/
theorem codeVacuum_spec (a : Fin S.split.blockCount) :
    S.split.codeAtom a *ᵥ (1 : C → ℂ) = if a = codeVacuum S then 1 else 0 :=
  Classical.choose_spec (S.existsUnique_uniformAtom).exists a

/-- **The atoms of the code** (Theorem 17.5) of a uniform code model. -/
def codeAtomsOf : CodeAtoms C where
  A := Fin S.split.blockCount
  vac := codeVacuum S
  P := S.split.codeAtom
  idem a := by rw [S.split.codeAtom_mul, ite_eq_left rfl]
  herm a := (S.split.codeAtom_hermitian a).eq
  orth h := by rw [S.split.codeAtom_mul, ite_eq_right h]
  total := S.split.codeAtom_sum
  d := S.split.size (codeVacuum S)
  d_pos := S.split.size_pos _
  rank a := by
    rw [S.split.codeAtom_trace, S.oneMultiplicity, mul_one, S.uniformSize a (codeVacuum S)]
  dim := by
    have t := congrArg Matrix.trace S.split.codeAtom_sum
    rw [Matrix.trace_sum, Matrix.trace_one] at t
    simp only [S.split.codeAtom_trace, S.oneMultiplicity, mul_one,
      fun a => S.uniformSize a (codeVacuum S), Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at t
    exact_mod_cast t
  unit := by
    have := codeVacuum_spec S (codeVacuum S)
    rw [ite_eq_left rfl] at this
    exact this

end Model

section Merge

variable {C : Type} [Fintype C] [DecidableEq C] {Lib : OrderedTensorLibrary C ℂ}
  (hcopy : (fun y : Fin 3 → C => if y 1 = y 0 ∧ y 2 = y 0 then (1 : ℂ) else 0) ∈ Lib.values 3)

include hcopy in
/-- **Merging the last two ports by COPY.** -/
theorem merge_last {m : ℕ} {f : (Fin (m + 2) → C) → ℂ} (hf : f ∈ Lib.values (m + 2)) :
    (fun q : Fin (m + 1) → C => f (Fin.append (fun i : Fin m => q (Fin.castAdd 1 i))
      (fun _ : Fin 2 => q (Fin.last m)))) ∈ Lib.values (m + 1) := by
  have h := Lib.joinSeam (a := m) (b := 2) (c := 1) hf hcopy
  convert h using 1
  funext q
  unfold boundarySeamContraction
  have last : (fun j : Fin 1 => q (Fin.natAdd m j.rev)) = fun _ => q (Fin.last m) := by
    funext j
    congr 1
    ext
    simp
  simp only [last]
  have cv : ∀ (w : C) (z : Fin 2 → C), (Fin.append (fun _ : Fin 1 => w) z : Fin (1 + 2) → C) 0 = w ∧
      (Fin.append (fun _ : Fin 1 => w) z : Fin (1 + 2) → C) 1 = z 0 ∧
      (Fin.append (fun _ : Fin 1 => w) z : Fin (1 + 2) → C) 2 = z 1 := fun w z => ⟨rfl, rfl, rfl⟩
  rw [Fintype.sum_eq_single (fun _ : Fin 2 => q (Fin.last m))]
  · simp only [(cv _ _).1, (cv _ _).2.1, (cv _ _).2.2, and_self, ite_true, mul_one]
  · intro z hz
    simp only [(cv _ _).1, (cv _ _).2.1, (cv _ _).2.2]
    have : ¬ (z 0 = q (Fin.last m) ∧ z 1 = q (Fin.last m)) := by
      rintro ⟨h1, h2⟩
      apply hz
      funext i
      fin_cases i
      · exact h1
      · exact h2
    rw [ite_eq_right_iff.mpr (fun h => absurd h this), mul_zero]

include hcopy in
/-- The reading closing the two inputs and the two outputs of a four-port tensor. -/
theorem merge_pairs {t : (Fin 4 → C) → ℂ} (ht : t ∈ Lib.values 4) :
    (fun r : Fin 2 → C => t ![r 1, r 1, r 0, r 0]) ∈ Lib.values 2 := by
  have u := merge_last hcopy (m := 2) ht
  have v := Lib.rotateBlocks (a := 2) (b := 1) u
  have w := merge_last hcopy (m := 1) v
  convert w using 1
  funext r
  congr 1
  funext i
  fin_cases i <;> rfl

include hcopy in
/-- The reading closing each input with the adjacent output of a four-port tensor. -/
theorem merge_crossed {t : (Fin 4 → C) → ℂ} (ht : t ∈ Lib.values 4) :
    (fun r : Fin 2 → C => t ![r 0, r 1, r 1, r 0]) ∈ Lib.values 2 := by
  have g := Lib.rotateBlocks (a := 1) (b := 3) ht
  have u := merge_last hcopy (m := 2) g
  have v := Lib.rotateBlocks (a := 2) (b := 1) u
  have w := merge_last hcopy (m := 1) v
  convert w using 1
  funext r
  congr 1
  funext i
  fin_cases i <;> rfl

include hcopy in
/-- **Pointwise products of binaries** are actual: two parallel binaries merged at both ends. -/
theorem mul_binary {g h : (Fin 2 → C) → ℂ} (hg : g ∈ Lib.values 2) (hh : h ∈ Lib.values 2) :
    (fun r => g r * h r) ∈ Lib.values 2 := by
  have P := Lib.joinSeam (a := 2) (b := 0) (c := 2) hg hh
  have Q := Lib.rotateBlocks (a := 1) (b := 3) P
  have u := merge_last hcopy (m := 2) Q
  have v := Lib.rotateBlocks (a := 2) (b := 1) u
  have w := merge_last hcopy (m := 1) v
  convert w using 1
  funext r
  simp only [boundarySeamContraction, Fintype.sum_unique]
  congr 1
  · congr 1
    funext i
    fin_cases i <;> rfl
  · congr 1
    funext i
    fin_cases i <;> rfl

include hcopy in
/-- The binary values of the class library are closed under positive powers. -/
theorem pow_binary {g : (Fin 2 → C) → ℂ} (hg : g ∈ Lib.values 2) (k : ℕ) :
    g ^ (k + 1) ∈ Lib.values 2 := by
  induction k with
  | zero => simpa using hg
  | succ k ih =>
    have := mul_binary hcopy ih hg
    convert this using 1
    funext r
    simp [pow_succ]

end Merge

section Flat

variable {C : Type} [Fintype C] [DecidableEq C] {Lib : OrderedTensorLibrary C ℂ}
  (hcopy : (fun y : Fin 3 → C => if y 1 = y 0 ∧ y 2 = y 0 then (1 : ℂ) else 0) ∈ Lib.values 3)
  (finite : (projectiveRay ℂ '' Lib.values 2).Finite)

include hcopy finite in
/-- A function on pairs read, up to a nonzero scalar, by an actual binary has finitely many rays
of pointwise powers. -/
theorem finitePointwiseRays_of_binary {g : C × C → ℂ} (e : (Fin 2 → C) → C × C)
    (he : Function.Surjective e) {φ : (Fin 2 → C) → ℂ} (hφ : φ ∈ Lib.values 2) {s : ℂ}
    (hs : s ≠ 0) (read : φ = fun r => s * g (e r)) : FinitePointwiseRays g := by
  unfold FinitePointwiseRays
  rw [show (fun k : ℕ => projectiveRay ℂ (g ^ (k + 1))) =
    projectiveRay ℂ ∘ (fun k : ℕ => g ^ (k + 1)) from rfl, Set.range_comp]
  refine SymPlGH.finite_projectiveRay_of_injective_linear_image ℂ (LinearMap.funLeft ℂ ℂ e)
    (LinearMap.funLeft_injective_of_surjective ℂ ℂ e he) _ (finite.subset ?_)
  rintro _ ⟨_, ⟨_, ⟨k, rfl⟩, rfl⟩, rfl⟩
  refine ⟨φ ^ (k + 1), pow_binary hcopy hφ k, ?_⟩
  have : φ ^ (k + 1) = s ^ (k + 1) • LinearMap.funLeft ℂ ℂ e (g ^ (k + 1)) := by
    funext r
    simp [read, LinearMap.funLeft, mul_pow]
  rw [this, SymPlGH.projectiveRay_smul_nonzero ℂ _ (pow_ne_zero _ hs)]

variable [Nonempty C] (S : PlacedUniformCodeModel Lib (RingHom.id ℂ))

/-- The common commutant projection in the atoms: `E_D((x, x'), (y, y')) =
Σ_a P_a(x, x') P̄_a(y, y') / d`. -/
theorem commutantChannel_apply (p q : C × C) :
    S.split.commutantChannel p q =
      ∑ a, S.split.codeAtom a p.1 p.2 * star (S.split.codeAtom a q.1 q.2) /
        (S.split.size (codeVacuum S) : ℂ) := by
  rw [← S.split.uniformAtomChart_projection (codeVacuum S) S.oneMultiplicity
    (fun a => S.uniformSize a (codeVacuum S))]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, SplitExpectationModel.uniformAtomChart,
    Matrix.smul_apply, SplitExpectationModel.atomColumnMatrix, Matrix.of_apply, smul_eq_mul,
    star_mul', star_inv₀, SplitExpectationModel.atomColumnLength, Complex.star_def,
    Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hpos : (0 : ℝ) ≤ (S.split.size (codeVacuum S) : ℝ) := Nat.cast_nonneg _
  have sq : ((Real.sqrt (S.split.size (codeVacuum S)) : ℂ)) * (Real.sqrt (S.split.size (codeVacuum S)))
      = (S.split.size (codeVacuum S) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hpos, Complex.ofReal_natCast]
  have ne : (Real.sqrt (S.split.size (codeVacuum S)) : ℂ) ≠ 0 :=
    S.split.atomColumnLength_ne_zero (codeVacuum S)
  rw [← sq]
  field_simp

include hcopy finite in
/-- **Finite type of the two adjacent readings of `E_D`** (for Lemma 17.16) in a library holding
COPY, with finitely many rays of binaries. -/
theorem flatInput_codeAtomsOf : (codeAtomsOf S).FlatInput := by
  obtain ⟨T, actual, s, hs, read⟩ := S.codePlacement
  have hs' : s ≠ 0 := hs
  have hT : ∀ y x, T y x = s * S.split.commutantChannel (y 0, y 1) (x 0, x 1) := by
    intro y x
    have := congrFun (congrFun read y) x
    simpa using this
  have ht : ordinaryRectangularTensor T ∈ Lib.values 4 := actual
  have tv : ∀ v : Fin 4 → C, ordinaryRectangularTensor T v =
      s * S.split.commutantChannel (v 2, v 3) (v 1, v 0) := by
    intro v
    exact hT _ _
  have diag : ∀ a (y : C), star (S.split.codeAtom a y y) = S.split.codeAtom a y y := by
    intro a y
    have := congrFun (congrFun (S.split.codeAtom_hermitian a).eq y) y
    simpa [Matrix.conjTranspose_apply] using this
  constructor
  · refine finitePointwiseRays_of_binary hcopy finite (fun r => (r 0, r 1))
      (fun p => ⟨![p.1, p.2], rfl⟩) (merge_pairs hcopy ht) hs' ?_
    funext r
    rw [tv, commutantChannel_apply]
    simp only [CodeAtoms.bm, codeAtomsOf]
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    show S.split.codeAtom a (r 0) (r 0) * star (S.split.codeAtom a (r 1) (r 1)) / _ = _
    rw [diag]
  · refine finitePointwiseRays_of_binary hcopy finite (fun r => (r 1, r 0))
      (fun p => ⟨![p.2, p.1], rfl⟩) (merge_crossed hcopy ht) hs' ?_
    funext r
    rw [tv, commutantChannel_apply]
    simp only [CodeAtoms.fm, codeAtomsOf]
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    show S.split.codeAtom a (r 1) (r 0) * star (S.split.codeAtom a (r 1) (r 0)) / _ = _
    rw [Complex.star_def, Complex.mul_conj]

/-- A matrix fixed by the code projection lies in the code. -/
theorem mem_code_of_fixed {X : Matrix C C ℂ}
    (h : S.split.commutantChannel *ᵥ ChannelProjection.entries X = ChannelProjection.entries X) :
    X ∈ (codeAtomsOf S).code := by
  have e : X = ∑ a, ((∑ q : C × C, star (S.split.codeAtom a q.1 q.2) * X q.1 q.2) /
      (S.split.size (codeVacuum S) : ℂ)) • S.split.codeAtom a := by
    ext i j
    have := congrFun h (i, j)
    simp only [Matrix.mulVec, dotProduct, commutantChannel_apply, ChannelProjection.entries] at this
    rw [← this, Matrix.sum_apply]
    simp only [Finset.sum_mul, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    ring
  rw [e]
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

/-- **The code is transpose-closed** (`D^t = D`, Theorem 17.5): the common expectation is
transpose-stable. -/
theorem transpose_mem_code (a : Fin S.split.blockCount) :
    (S.split.codeAtom a)ᵀ ∈ (codeAtomsOf S).code := by
  apply mem_code_of_fixed
  apply S.split.commutantChannel_fixes_of_commutes
  intro Y hY
  have herm := S.member.2.1
  -- the conjugate of a fixed matrix is fixed
  have conjFixed : S.expectation *ᵥ ChannelProjection.entries (Y.map (starRingEnd ℂ)) =
      ChannelProjection.entries (Y.map (starRingEnd ℂ)) := by
    funext p
    have := congrArg star (congrFun hY p)
    simp only [Matrix.mulVec, dotProduct, star_sum, star_mul', ChannelProjection.entries,
      Matrix.map_apply, starRingEnd_apply] at this ⊢
    rw [← this]
    refine Finset.sum_congr rfl fun q _ => ?_
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
    have h1 := congrFun (congrFun herm.eq q) p
    have h2 := congrFun (congrFun S.transpose q) p
    simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply] at h1 h2
    rw [h1, h2]
  have c := (S.split.codeAtom_commutes_of_expectationFixed _ conjFixed a).eq
  have hP := (S.split.codeAtom_hermitian a).eq
  have tr : (S.split.codeAtom a)ᵀ = (S.split.codeAtom a).map (starRingEnd ℂ) := by
    ext i j
    have := congrFun (congrFun hP j) i
    simp only [Matrix.conjTranspose_apply] at this
    simp [Matrix.transpose_apply, ← this]
  rw [tr]
  have c' := congrArg (fun M : Matrix C C ℂ => M.map (starRingEnd ℂ)) c
  simp only [Matrix.map_mul] at c'
  have yy : (Y.map (starRingEnd ℂ)).map (starRingEnd ℂ) = Y := by ext; simp
  rw [yy] at c'
  exact c'

end Flat

section Sheet

/-- An ordinary lift has a class. -/
instance orderNonempty {q : ℕ} {D : Fin q → Fin q → ℂ} (L : OrdinaryLift D) :
    Nonempty (Fin L.order) :=
  ⟨⟨0, L.order_pos⟩⟩

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y))

/-- **The uniform code model of the class library** (Theorems 13.6 and 17.5 on the core): finite
raw type gives finitely many rays at four ports, and the pair identity seeds the anchored
family. -/
theorem exists_classCodeModel (frt : OrdinaryFRT M) :
    Nonempty (PlacedUniformCodeModel (classLibrary L) (RingHom.id ℂ)) := by
  have fin4 := pullLibrary_finite (M.map ι) L.row_card L.rowSize_pos
    ((ordinaryFRT_map_iff M ι).mpr frt) 4
  let W := wirePlace (wire_mem L)
  refine OrderedTensorLibrary.exists_uniformCodeModel inferInstance fin4
    (expectationFamily_nonempty_of_wire W.table W.actual W.scale W.nonzero ?_)
  have := W.read
  ext i j
  have h := congrFun (congrFun this i) j
  simpa using h

/-- The atoms of the code of the class library are flat at finite raw type (Theorem 17.5). -/
theorem classFlatInput (frt : OrdinaryFRT M)
    (S : PlacedUniformCodeModel (classLibrary L) (RingHom.id ℂ)) :
    (codeAtomsOf S).FlatInput :=
  flatInput_codeAtomsOf (copy_mem L)
    (pullLibrary_finite (M.map ι) L.row_card L.rowSize_pos ((ordinaryFRT_map_iff M ι).mpr frt) 2) S

end Sheet

end SymPlGH.Evaluation.Ordinary
