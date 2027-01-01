module

public import SymPlGH.Hardness.Sorted.CyclesFrameClass

@[expose] public section

attribute [local simp] Function.swap

/-!
# Gadgets without conjugate mirrors and their frame

The gadgets of a palette `F` on the cube `𝔽₂ᵉ` for its planar `#CSP`: the
atoms of `F` and the equality, closed under scalars of the coefficient field
and under the plane operations (juxtaposition, contraction of two adjacent
legs, rotation). No conjugate mirror of an atom occurs, so these are the
gadgets of `Pl-#CSP(F)` itself (`GenPal`). The binaries of the closure of their
values form the frame `frameZero` (Section 21: the closure of the binary
gadget values), with its operations: the all-ones matrix, scalars, transpose,
the entrywise product, the matrix product, and Zariski closedness. With the
uniform half point and the positive tests it carries a tied binary frame
(`exists_frame_frameZero`).
-/

noncomputable section

namespace SymPlGH.Hardness.Sorted.Cycles.NoMirror

open SymPlGH.Hardness.Sorted.Cycles
open PlanarHom.Boolean (Cube)
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.IsingProbes SymPlGH.TwoSorted SymPlGH.Core SymPlGH MvPolynomial
open scoped ComplexConjugate Classical Matrix

variable {e : ℕ}

/-- **The gadgets of a palette**: its atoms and the equality, closed under
scalars from `S` and the plane operations; no conjugate mirror. -/

inductive GenPal (S : Subfield ℂ) (pal : ℕ → Set (Tensor e)) : ℕ → Tensor e → Prop
  | atom {n : ℕ} {f : Tensor e} : f ∈ pal n → GenPal S pal n f
  | equality : GenPal S pal 3 eq3
  | congr {n : ℕ} {f g : Tensor e} : GenPal S pal n f →
      (∀ l : List (Cube e), l.length = n → f l = g l) → GenPal S pal n g
  | smul {n : ℕ} {f : Tensor e} (c : ℂ) : c ∈ S → GenPal S pal n f →
      GenPal S pal n (fun l => c * f l)
  | juxt {m n : ℕ} {f g : Tensor e} : GenPal S pal m f → GenPal S pal n g →
      GenPal S pal (m + n) (fun l => f (l.take m) * g (l.drop m))
  | contract {m k : ℕ} {f : Tensor e} : GenPal S pal (m + 2 + k) f →
      GenPal S pal (m + k) (fun l => ∑ z : Cube e, f (l.take m ++ z :: z :: l.drop m))
  | rotate {n : ℕ} {f : Tensor e} : GenPal S pal n f →
      GenPal S pal n (fun l => f (l.rotate 1))

section Closure

variable (F : ExactFieldPresentation) (pal : ℕ → Set (Tensor e))

/-- The coordinate vectors of the gadgets of arity `n`. -/
def tiedFreeReps (n : ℕ) : Set (List (Cube e) → F.K) :=
  {c | ∃ f, GenPal (coeffField F) pal n f ∧ IsRep F n f c}

variable {F pal}

theorem closure_smul {n : ℕ} {c : List (Cube e) → F.K} (hc : c ∈ polynomialClosure (tiedFreeReps F pal n))
    (k : F.K) : (fun l => k * c l) ∈ polynomialClosure (tiedFreeReps F pal n) := by
  let P : List (Cube e) → MvPolynomial (List (Cube e)) F.K := fun l => C k * X l
  have hP : ∀ u, polynomialTupleMap P u = fun l => k * u l := fun u => by
    funext l
    simp [P, polynomialTupleMap]
  have himg : polynomialTupleMap P '' tiedFreeReps F pal n ⊆ tiedFreeReps F pal n := by
    rintro _ ⟨u, ⟨f, hf, hu⟩, rfl⟩
    refine ⟨fun l => F.complexEmbedding k * f l, .smul _ ⟨k, rfl⟩ hf, fun l => ⟨fun hl => ?_,
      fun hl => ?_⟩⟩
    · show F.complexEmbedding k * f l = F.complexEmbedding (polynomialTupleMap P u l)
      rw [hP, (hu l).1 hl, map_mul]
    · show polynomialTupleMap P u l = 0
      rw [hP]
      simp [(hu l).2 hl]
  have := polynomialTupleMap_closure_image P (tiedFreeReps F pal n) ⟨c, hc, rfl⟩
  rw [hP] at this
  exact polynomialClosure_mono himg this

theorem closure_rotate {n : ℕ} {c : List (Cube e) → F.K}
    (hc : c ∈ polynomialClosure (tiedFreeReps F pal n)) :
    (fun l => c (l.rotate 1)) ∈ polynomialClosure (tiedFreeReps F pal n) := by
  let P : List (Cube e) → MvPolynomial (List (Cube e)) F.K := fun l => X (l.rotate 1)
  have hP : ∀ u, polynomialTupleMap P u = fun l => u (l.rotate 1) := fun u => by
    funext l
    simp [P, polynomialTupleMap]
  have himg : polynomialTupleMap P '' tiedFreeReps F pal n ⊆ tiedFreeReps F pal n := by
    rintro _ ⟨u, ⟨f, hf, hu⟩, rfl⟩
    refine ⟨fun l => f (l.rotate 1), .rotate hf, fun l => ⟨fun hl => ?_, fun hl => ?_⟩⟩
    · rw [hP]
      exact (hu _).1 (by simpa using hl)
    · rw [hP]
      exact (hu _).2 (by simpa using hl)
  have := polynomialTupleMap_closure_image P (tiedFreeReps F pal n) ⟨c, hc, rfl⟩
  rw [hP] at this
  exact polynomialClosure_mono himg this

theorem closure_contract {m k : ℕ} {c : List (Cube e) → F.K}
    (hc : c ∈ polynomialClosure (tiedFreeReps F pal (m + 2 + k))) :
    (fun l => if l.length = m + k then ∑ z : Cube e, c (l.take m ++ z :: z :: l.drop m) else 0) ∈
      polynomialClosure (tiedFreeReps F pal (m + k)) := by
  let P : List (Cube e) → MvPolynomial (List (Cube e)) F.K := fun l =>
    if l.length = m + k then ∑ z : Cube e, X (l.take m ++ z :: z :: l.drop m) else 0
  have hP : ∀ u, polynomialTupleMap P u = fun l =>
      if l.length = m + k then ∑ z : Cube e, u (l.take m ++ z :: z :: l.drop m) else 0 := fun u => by
    funext l
    simp only [P, polynomialTupleMap]
    split_ifs <;> simp
  have himg : polynomialTupleMap P '' tiedFreeReps F pal (m + 2 + k) ⊆ tiedFreeReps F pal (m + k) := by
    rintro _ ⟨u, ⟨f, hf, hu⟩, rfl⟩
    refine ⟨fun l => ∑ z : Cube e, f (l.take m ++ z :: z :: l.drop m), .contract hf,
      fun l => ⟨fun hl => ?_, fun hl => ?_⟩⟩
    · rw [hP]
      simp only [hl, ↓reduceIte, map_sum]
      refine Finset.sum_congr rfl fun z _ => (hu _).1 ?_
      simp [hl]
      omega
    · rw [hP]
      simp [hl]
  have := polynomialTupleMap_closure_image P (tiedFreeReps F pal (m + 2 + k)) ⟨c, hc, rfl⟩
  rw [hP] at this
  exact polynomialClosure_mono himg this

theorem closure_juxt {m n : ℕ} {c d : List (Cube e) → F.K}
    (hc : c ∈ polynomialClosure (tiedFreeReps F pal m)) (hd : d ∈ polynomialClosure (tiedFreeReps F pal n)) :
    (fun l => if l.length = m + n then c (l.take m) * d (l.drop m) else 0) ∈
      polynomialClosure (tiedFreeReps F pal (m + n)) := by
  let op : (List (Cube e) → F.K) → (List (Cube e) → F.K) → List (Cube e) → F.K :=
    fun u v l => if l.length = m + n then u (l.take m) * v (l.drop m) else 0
  have hleft : ∀ v, ∃ P : List (Cube e) → MvPolynomial (List (Cube e)) F.K, ∀ u,
      op u v = polynomialTupleMap P u := fun v => by
    refine ⟨fun l => if l.length = m + n then C (v (l.drop m)) * X (l.take m) else 0, fun u => ?_⟩
    funext l
    by_cases hl : l.length = m + n
    · simp only [op, polynomialTupleMap, hl, ↓reduceIte, eval_mul, eval_C, eval_X]
      ring
    · simp only [op, polynomialTupleMap, hl, ↓reduceIte, map_zero]
  have hright : ∀ u, ∃ P : List (Cube e) → MvPolynomial (List (Cube e)) F.K, ∀ v,
      op u v = polynomialTupleMap P v := fun u => by
    refine ⟨fun l => if l.length = m + n then C (u (l.take m)) * X (l.drop m) else 0, fun v => ?_⟩
    funext l
    by_cases hl : l.length = m + n
    · simp only [op, polynomialTupleMap, hl, ↓reduceIte, eval_mul, eval_C, eval_X]
    · simp only [op, polynomialTupleMap, hl, ↓reduceIte, map_zero]
  have hact : ∀ u ∈ tiedFreeReps F pal m, ∀ v ∈ tiedFreeReps F pal n, op u v ∈ tiedFreeReps F pal (m + n) := by
    rintro u ⟨f, hf, hu⟩ v ⟨g, hg, hv⟩
    refine ⟨fun l => f (l.take m) * g (l.drop m), .juxt hf hg, fun l => ⟨fun hl => ?_,
      fun hl => by simp [op, hl]⟩⟩
    simp only [op, hl, ↓reduceIte, map_mul]
    rw [(hu _).1 (by simp [hl]), (hv _).1 (by simp [hl])]
  exact polynomialClosure_binop_mem op hleft hright hact hc hd

end Closure

section Induction

variable {F : ExactFieldPresentation} {pal : ℕ → Set (Tensor e)}

theorem rep_mem_closure_of_genPal {n : ℕ} {f : Tensor e} (hf : GenPal (coeffField F) pal n f)
    (hval : ∀ l : List (Cube e), l.length = n → f l ∈ coeffField F) :
    ∃ c ∈ polynomialClosure (tiedFreeReps F pal n), IsRep F n f c := by
  obtain ⟨c, hc⟩ := exists_isRep F hval
  exact ⟨c, subset_polynomialClosure _ ⟨f, hf, hc⟩, hc⟩


end Induction

section TiedFree

variable {S : Subfield ℂ} {pal : ℕ → Set (Tensor e)}

theorem GenPal.cast {n n' : ℕ} {f : Tensor e} (h : GenPal S pal n f) (hn : n = n') :
    GenPal S pal n' f :=
  hn ▸ h

/-- The constant unary. -/
theorem genPal_one : GenPal S pal 1 (fun _ => 1) := by
  refine .congr (GenPal.contract (m := 1) (k := 0) (.equality)) fun l hl => ?_
  match l, hl with
  | [x], _ =>
    simp only [List.take, List.drop, List.cons_append, List.nil_append, eq3, List.getD_cons_zero,
      List.getD_cons_succ]
    rw [Finset.sum_eq_single x]
    · simp
    · intro z _ hz
      simp [Ne.symm hz]
    · simp

/-- The constant binary. -/
theorem genPal_ones : GenPal S pal 2 (fun _ => 1) :=
  .congr (GenPal.juxt (genPal_one (S := S) (pal := pal)) genPal_one) fun _ _ => by simp

/-- The transpose of a binary. -/
theorem genPal_transpose {f : Tensor e} (hf : GenPal S pal 2 f) :
    GenPal S pal 2 (fun l => f [l.getD 1 cube0, l.getD 0 cube0]) := by
  refine .congr (.rotate hf) fun l hl => ?_
  match l, hl with
  | [x, y], _ => rfl

/-- Series composition of binaries. -/
theorem genPal_series {f g : Tensor e} (hf : GenPal S pal 2 f) (hg : GenPal S pal 2 g) :
    GenPal S pal 2 (fun l => ∑ z, f [l.getD 0 cube0, z] * g [z, l.getD 1 cube0]) := by
  refine .congr (GenPal.contract (m := 1) (k := 1) ((GenPal.juxt hf hg).cast (by norm_num)))
    fun l hl => ?_
  match l, hl with
  | [x, y], _ => rfl

/-- Parallel composition (entrywise product) of binaries. -/
theorem genPal_hadamard {f g : Tensor e} (hf : GenPal S pal 2 f) (hg : GenPal S pal 2 g) :
    GenPal S pal 2 (fun l => f [l.getD 0 cube0, l.getD 1 cube0] * g [l.getD 0 cube0, l.getD 1 cube0]) := by
  have T0 := GenPal.juxt (GenPal.juxt (GenPal.juxt (GenPal.equality (S := S) (pal := pal)) hg)
    GenPal.equality) (genPal_transpose hf)
  have c1 := GenPal.contract (m := 2) (k := 6) (T0.cast (by norm_num))
  have c2 := GenPal.contract (m := 2) (k := 4) (c1.cast (by norm_num))
  have c3 := GenPal.contract (m := 3) (k := 1) (c2.cast (by norm_num))
  have c4 := GenPal.contract (m := 0) (k := 2) ((GenPal.rotate c3).cast (by norm_num))
  refine .congr c4 fun l hl => ?_
  match l, hl with
  | [x, y], _ =>
    simp only [List.take, List.drop, List.cons_append, List.nil_append, List.rotate_cons_succ,
      List.rotate_zero, List.getD_cons_zero, List.getD_cons_succ, eq3]
    rw [Finset.sum_eq_single x (fun b _ hb => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero
      fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hb]) (by simp)]
    rw [Finset.sum_eq_single y (fun b _ hb => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero
      fun _ _ => by simp [Ne.symm hb]) (by simp)]
    rw [Finset.sum_eq_single y (fun b _ hb => Finset.sum_eq_zero fun _ _ => by simp [hb]) (by simp)]
    rw [Finset.sum_eq_single x (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp only [and_self, ↓reduceIte, one_mul, mul_one]
    ring

end TiedFree

section FrameZero

variable {F : ExactFieldPresentation} {pal : ℕ → Set (Tensor e)}


variable (F pal) in
/-- **The frame of the gadgets**: the tables whose
coordinates lie in the polynomial closure of the gadget binaries. -/
def frameZero : Set (CubeMatrix e F.K) := {A | binCoord A ∈ polynomialClosure (tiedFreeReps F pal 2)}

/-- A gadget binary with exact values is in the frame. -/
theorem mem_frameZero_of_genPal {f : Tensor e} (hf : GenPal (coeffField F) pal 2 f)
    {A : CubeMatrix e F.K} (hA : ∀ x y, f [x, y] = F.complexEmbedding (A x y)) :
    A ∈ frameZero F pal := by
  refine subset_polynomialClosure _ ⟨f, hf, fun l => ⟨fun hl => ?_, fun hl => by simp [binCoord, hl]⟩⟩
  match l, hl with
  | [x, y], _ => simp [binCoord, hA]

theorem binCoord_mem_repSet {A : CubeMatrix e F.K} (hA : binCoord A ∈ tiedFreeReps F pal 2) :
    ∃ f, GenPal (coeffField F) pal 2 f ∧ ∀ x y, f [x, y] = F.complexEmbedding (A x y) := by
  obtain ⟨f, hf, hc⟩ := hA
  exact ⟨f, hf, fun x y => by simpa [binCoord] using (hc [x, y]).1 rfl⟩

theorem frameZero_ones : (frameOnes : CubeMatrix e F.K) ∈ frameZero F pal :=
  mem_frameZero_of_genPal genPal_ones fun x y => by simp [frameOnes]

theorem frameZero_smul {A : CubeMatrix e F.K} (hA : A ∈ frameZero F pal) (k : F.K) :
    k • A ∈ frameZero F pal := by
  have := closure_smul hA k
  show binCoord (k • A) ∈ polynomialClosure (tiedFreeReps F pal 2)
  convert this using 1
  funext l
  by_cases hl : l.length = 2 <;> simp [binCoord, hl]

theorem frameZero_transpose {A : CubeMatrix e F.K} (hA : A ∈ frameZero F pal) :
    Aᵀ ∈ frameZero F pal := by
  have := closure_rotate hA
  show binCoord Aᵀ ∈ polynomialClosure (tiedFreeReps F pal 2)
  convert this using 1
  funext l
  by_cases hl : l.length = 2
  · match l, hl with
    | [x, y], _ => simp [binCoord]
  · simp [binCoord, hl]

theorem frameZero_hadamard {A B : CubeMatrix e F.K} (hA : A ∈ frameZero F pal)
    (hB : B ∈ frameZero F pal) : A ⊙ B ∈ frameZero F pal := by
  let op : (List (Cube e) → F.K) → (List (Cube e) → F.K) → List (Cube e) → F.K :=
    fun u v l => if l.length = 2 then u l * v l else 0
  have hleft : ∀ v, ∃ P : List (Cube e) → MvPolynomial (List (Cube e)) F.K, ∀ u,
      op u v = polynomialTupleMap P u := fun v => by
    refine ⟨fun l => if l.length = 2 then C (v l) * X l else 0, fun u => ?_⟩
    funext l
    by_cases hl : l.length = 2
    · simp only [op, polynomialTupleMap, hl, ↓reduceIte, eval_mul, eval_C, eval_X]
      ring
    · simp only [op, polynomialTupleMap, hl, ↓reduceIte, map_zero]
  have hright : ∀ u, ∃ P : List (Cube e) → MvPolynomial (List (Cube e)) F.K, ∀ v,
      op u v = polynomialTupleMap P v := fun u => by
    refine ⟨fun l => if l.length = 2 then C (u l) * X l else 0, fun v => ?_⟩
    funext l
    by_cases hl : l.length = 2
    · simp only [op, polynomialTupleMap, hl, ↓reduceIte, eval_mul, eval_C, eval_X]
    · simp only [op, polynomialTupleMap, hl, ↓reduceIte, map_zero]
  have hact : ∀ u ∈ tiedFreeReps F pal 2, ∀ v ∈ tiedFreeReps F pal 2, op u v ∈ tiedFreeReps F pal 2 := by
    rintro u ⟨f, hf, hu⟩ v ⟨g, hg, hv⟩
    refine ⟨_, genPal_hadamard hf hg, fun l => ⟨fun hl => ?_, fun hl => by simp [op, hl]⟩⟩
    match l, hl with
    | [x, y], _ =>
      simp only [op, List.length_cons, List.length_nil, ↓reduceIte, map_mul,
        List.getD_cons_zero, List.getD_cons_succ]
      rw [(hu _).1 rfl, (hv _).1 rfl]
  have := polynomialClosure_binop_mem op hleft hright hact hA hB
  show binCoord (A ⊙ B) ∈ polynomialClosure (tiedFreeReps F pal 2)
  convert this using 1
  funext l
  by_cases hl : l.length = 2 <;> simp [op, binCoord, hl]

theorem frameZero_mul {A B : CubeMatrix e F.K} (hA : A ∈ frameZero F pal)
    (hB : B ∈ frameZero F pal) : A * B ∈ frameZero F pal := by
  let op : (List (Cube e) → F.K) → (List (Cube e) → F.K) → List (Cube e) → F.K :=
    fun u v l => if l.length = 2 then
      ∑ z, u [l.getD 0 cube0, z] * v [z, l.getD 1 cube0] else 0
  have hleft : ∀ v, ∃ P : List (Cube e) → MvPolynomial (List (Cube e)) F.K, ∀ u,
      op u v = polynomialTupleMap P u := fun v => by
    refine ⟨fun l => if l.length = 2 then
      ∑ z, C (v [z, l.getD 1 cube0]) * X [l.getD 0 cube0, z] else 0, fun u => ?_⟩
    funext l
    by_cases hl : l.length = 2
    · simp only [op, polynomialTupleMap, hl, ↓reduceIte, map_sum, eval_mul, eval_C, eval_X]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    · simp only [op, polynomialTupleMap, hl, ↓reduceIte, map_zero]
  have hright : ∀ u, ∃ P : List (Cube e) → MvPolynomial (List (Cube e)) F.K, ∀ v,
      op u v = polynomialTupleMap P v := fun u => by
    refine ⟨fun l => if l.length = 2 then
      ∑ z, C (u [l.getD 0 cube0, z]) * X [z, l.getD 1 cube0] else 0, fun v => ?_⟩
    funext l
    by_cases hl : l.length = 2
    · simp only [op, polynomialTupleMap, hl, ↓reduceIte, map_sum, eval_mul, eval_C, eval_X]
    · simp only [op, polynomialTupleMap, hl, ↓reduceIte, map_zero]
  have hact : ∀ u ∈ tiedFreeReps F pal 2, ∀ v ∈ tiedFreeReps F pal 2, op u v ∈ tiedFreeReps F pal 2 := by
    rintro u ⟨f, hf, hu⟩ v ⟨g, hg, hv⟩
    refine ⟨_, genPal_series hf hg, fun l => ⟨fun hl => ?_, fun hl => by simp [op, hl]⟩⟩
    match l, hl with
    | [x, y], _ =>
      simp only [op, List.length_cons, List.length_nil, ↓reduceIte, map_sum, map_mul,
        List.getD_cons_zero, List.getD_cons_succ]
      exact Finset.sum_congr rfl fun z _ => by rw [(hu _).1 rfl, (hv _).1 rfl]
  have := polynomialClosure_binop_mem op hleft hright hact hA hB
  show binCoord (A * B) ∈ polynomialClosure (tiedFreeReps F pal 2)
  convert this using 1
  funext l
  by_cases hl : l.length = 2
  · match l, hl with
    | [x, y], _ => simp [op, binCoord, Matrix.mul_apply]
  · simp [op, binCoord, hl]

theorem frameZero_isClosed :
    @IsClosed _ (matrixFrameTopology (Cube e) F.K) (frameZero F pal) := by
  let P : List (Cube e) → MvPolynomial (Cube e × Cube e) F.K := fun l =>
    if l.length = 2 then X (l.getD 0 cube0, l.getD 1 cube0) else 0
  have hP : ∀ A : CubeMatrix e F.K, binCoord A = polynomialTupleMap P (matrixCoordinates A) := by
    intro A
    funext l
    by_cases hl : l.length = 2 <;> simp [P, binCoord, polynomialTupleMap, matrixCoordinates, hl]
  let : TopologicalSpace (List (Cube e) → F.K) := affinePolynomialTopology _ _
  let : TopologicalSpace (Cube e × Cube e → F.K) := affinePolynomialTopology _ _
  let : TopologicalSpace (CubeMatrix e F.K) := matrixFrameTopology _ _
  have hcont : Continuous (polynomialTupleMap P) := polynomialTupleMap_continuous P
  have hmc : Continuous (matrixCoordinates : CubeMatrix e F.K → Cube e × Cube e → F.K) :=
    continuous_induced_dom
  have hclosed : IsClosed (polynomialClosure (tiedFreeReps F pal 2)) :=
    (isClosed_affinePolynomialTopology_iff _).mpr (polynomialClosure_idempotent _)
  have h2 := (hclosed.preimage hcont).preimage hmc
  convert h2 using 1
  ext A
  simp only [frameZero, Set.mem_ofPred_eq, Set.mem_preimage, hP]

end FrameZero

section Frame

variable (F : ExactFieldPresentation) (pal : ℕ → Set (Tensor e))

local instance : CharZero F.K := F.charZero

/-- The uniform half point from a strict Ising point of the frame. -/
theorem uniformHalf_mem_frameZero (T : CubeMatrix e F.K) (member : T ∈ frameZero F pal)
    (r : Fin e → ℝ) (strict : ∀ i, 0 < r i ∧ r i < 1)
    (read : ∀ x y, F.complexEmbedding (T x y) = (PlanarHom.Boolean.tensor r x y : ℂ)) :
    uniformHalfIsingKernel F.K e ∈ matrixAllOnesComponent (frameZero F pal) frameZero_ones :=
  uniformHalf_mem_component_of_strictPoint F _ frameZero_ones frameZero_isClosed
    (fun _ a _ b => frameZero_hadamard a b) (fun _ a _ b => frameZero_mul a b)
    (fun _ a c => frameZero_smul a c) T member r strict read

/-- **The tied binary frame of the gadgets** from the uniform
half point and the positive tests. -/
theorem exists_frame_frameZero
    (half : uniformHalfIsingKernel F.K e ∈ matrixAllOnesComponent (frameZero F pal) frameZero_ones)
    (chart : ∀ Q : CubeMatrix e ℚ, (∀ x y, 0 < Q x y) → Qᵀ = Q →
      Q.map (Rat.castHom F.K) ∈ matrixAllOnesComponent (frameZero F pal) frameZero_ones →
      ∃ (σ : Fin e → ℝ) (c : ℝ), 0 < c ∧ (∀ i, 0 < σ i) ∧
        ∀ x y, (Q x y : ℝ) = c * PlanarHom.Boolean.tensor σ x y) :
    ∃ (m : ℕ) (grp : Fin e → Fin m) (frame : TiedBinaryFrame grp F.K),
      Function.Surjective grp ∧ frame.matrices = frameZero F pal :=
  exists_tiedBinaryFrame_of_positiveTests F _ frameZero_ones frameZero_isClosed
    (fun _ a _ b => frameZero_hadamard a b) (fun _ a _ b => frameZero_mul a b)
    (fun _ a => frameZero_transpose a) (fun _ a c => frameZero_smul a c) half chart

end Frame

end SymPlGH.Hardness.Sorted.Cycles.NoMirror
