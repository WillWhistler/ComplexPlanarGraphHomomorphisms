module

public import SymPlGH.Hardness.Sorted.CyclesMirrorFree
public import SymPlGH.Hardness.Sorted.FramePositiveTests
public import SymPlGH.Problem.Ordered.OrderedPortWalshPairing
public import SymPlGH.Core.AffinePolynomialBimap

@[expose] public section

attribute [local simp] Function.swap

/-!
# The class of a palette with the tied edges of its frame

Theorems 27.1 and 28.6: the class `R(F ∪ Y)` of a
palette `F` with the points `Y` of its frame. The palette takes values in
an exact field (read through its complex embedding, coefficient field
`S`). The tied-free members (`GenPal`) give the frame `frame₀`: the
polynomial closure of their binaries (`frameZero`). Every member of the
class with the tied edges lies, coordinate by coordinate, in the
polynomial closure of the tied-free members of its arity (induction on
mirror-free generation: the tied edges are frame points, the plane
operations are polynomial). So every binary of the class lies in
`frame₀`, and a tied binary frame on `frame₀` gives the absorption of
the class (`PlaneClass.ofFrame`).
-/

noncomputable section

namespace SymPlGH.Hardness.Sorted.Cycles

open PlanarHom.Boolean (Cube)
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.IsingProbes SymPlGH.TwoSorted SymPlGH.Core SymPlGH MvPolynomial
open scoped ComplexConjugate Classical Matrix

variable {e : ℕ}

/-- **Tied-free generation**: the palette atoms and their mirrors and the
equality, closed under the plane operations other than the mirror. -/
inductive GenPal (S : Subfield ℂ) (pal : ℕ → Set (Tensor e)) : ℕ → Tensor e → Prop
  | atom {n : ℕ} {f : Tensor e} : f ∈ pal n → GenPal S pal n f
  | atomMirror {n : ℕ} {f : Tensor e} : f ∈ pal n → GenPal S pal n (mirrorT f)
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

section Coordinates

variable (F : ExactFieldPresentation)

/-- The coefficient field: the image of the exact field. -/
abbrev coeffField : Subfield ℂ := F.complexEmbedding.fieldRange

/-- `c` is the exact coordinate vector of `f` at arity `n` (zero off the
arity). -/
def IsRep (n : ℕ) (f : Tensor e) (c : List (Cube e) → F.K) : Prop :=
  ∀ l : List (Cube e), (l.length = n → f l = F.complexEmbedding (c l)) ∧ (l.length ≠ n → c l = 0)

/-- A tensor with values in the coefficient field has a representative. -/
theorem exists_isRep {n : ℕ} {f : Tensor e}
    (h : ∀ l : List (Cube e), l.length = n → f l ∈ coeffField F) : ∃ c, IsRep F n f c := by
  refine ⟨fun l => if hl : l.length = n then (h l hl).choose else 0, fun l => ⟨fun hl => ?_,
    fun hl => by simp [hl]⟩⟩
  simp only [hl, ↓reduceDIte]
  exact (h l hl).choose_spec.symm

end Coordinates

section Closure

variable (F : ExactFieldPresentation) (pal : ℕ → Set (Tensor e))

/-- The coordinate vectors of the tied-free members of arity `n`. -/
def tiedFreeReps (n : ℕ) : Set (List (Cube e) → F.K) :=
  {c | ∃ f, GenPal (coeffField F) pal n f ∧ IsRep F n f c}

variable {F pal}

/-- The polynomial closure of the representatives is closed under scalar multiplication. -/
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

/-- The polynomial closure of the representatives is closed under rotation. -/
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

/-- The polynomial closure of the representatives is closed under contraction. -/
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

/-- The polynomial closure of the representatives is closed under juxtaposition. -/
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

variable {F : ExactFieldPresentation} {pal : ℕ → Set (Tensor e)} {G : Type} {grp : Fin e → G}

/-- A generated member with values in the coefficient field has a representative in the polynomial
    closure. -/
theorem rep_mem_closure_of_genPal {n : ℕ} {f : Tensor e} (hf : GenPal (coeffField F) pal n f)
    (hval : ∀ l : List (Cube e), l.length = n → f l ∈ coeffField F) :
    ∃ c ∈ polynomialClosure (tiedFreeReps F pal n), IsRep F n f c := by
  obtain ⟨c, hc⟩ := exists_isRep F hval
  exact ⟨c, subset_polynomialClosure _ ⟨f, hf, hc⟩, hc⟩

/-- **Every member of the class lies in the closure of the tied-free
members**, coordinate by coordinate, if the tied edges do. -/
theorem GenFree.exists_closure_rep (hS : ∀ z ∈ coeffField F, conj z ∈ coeffField F)
    (hpal : ∀ {n : ℕ} {f : Tensor e}, f ∈ pal n → ∀ l : List (Cube e), l.length = n →
      f l ∈ coeffField F)
    (htied : ∀ w : G → Bool → ℂ, (∀ g t, w g t ∈ coeffField F) →
      ∃ c ∈ polynomialClosure (tiedFreeReps F pal 2), IsRep F 2 (ofBinary (tiedEdge grp w)) c)
    {n : ℕ} {f : Tensor e} (h : GenFree grp (coeffField F) pal n f) :
    ∃ c ∈ polynomialClosure (tiedFreeReps F pal n), IsRep F n f c := by
  induction h with
  | atom h => exact rep_mem_closure_of_genPal (.atom h) (hpal h)
  | atomMirror h =>
    exact rep_mem_closure_of_genPal (.atomMirror h) fun l hl =>
      hS _ (hpal h _ (by simpa using hl))
  | equality =>
    refine rep_mem_closure_of_genPal .equality fun l _ => ?_
    unfold eq3
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  | tied w hw => exact htied w hw
  | congr _ h ih =>
    obtain ⟨c, hc, hrep⟩ := ih
    exact ⟨c, hc, fun l => ⟨fun hl => (h l hl).symm.trans ((hrep l).1 hl), (hrep l).2⟩⟩
  | smul c hc _ ih =>
    obtain ⟨k, rfl⟩ := hc
    obtain ⟨d, hd, hrep⟩ := ih
    refine ⟨fun l => k * d l, closure_smul hd k, fun l => ⟨fun hl => ?_, fun hl => ?_⟩⟩
    · beta_reduce
      rw [(hrep l).1 hl, map_mul]
    · simp [(hrep l).2 hl]
  | @juxt m n f g _ _ ihf ihg =>
    obtain ⟨c, hc, hf⟩ := ihf
    obtain ⟨d, hd, hg⟩ := ihg
    refine ⟨_, closure_juxt hc hd, fun l => ⟨fun hl => ?_, fun hl => by simp [hl]⟩⟩
    simp only [hl, ↓reduceIte, map_mul]
    rw [(hf _).1 (by simp [hl]), (hg _).1 (by simp [hl])]
  | @contract m k f _ ih =>
    obtain ⟨c, hc, hf⟩ := ih
    refine ⟨_, closure_contract hc, fun l => ⟨fun hl => ?_, fun hl => by simp [hl]⟩⟩
    simp only [hl, ↓reduceIte, map_sum]
    refine Finset.sum_congr rfl fun z _ => (hf _).1 ?_
    simp [hl]
    omega
  | rotate _ ih =>
    obtain ⟨c, hc, hf⟩ := ih
    exact ⟨_, closure_rotate hc, fun l => ⟨fun hl => (hf _).1 (by simpa using hl),
      fun hl => (hf _).2 (by simpa using hl)⟩⟩

end Induction

section TiedFree

variable {S : Subfield ℂ} {pal : ℕ → Set (Tensor e)}

/-- A generated member of arity `n` is one of any equal arity. -/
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

/-- The coordinates of a binary table, zero off arity two. -/
def binCoord {K : Type} [Zero K] (A : CubeMatrix e K) : List (Cube e) → K :=
  fun l => if l.length = 2 then A (l.getD 0 cube0) (l.getD 1 cube0) else 0

variable (F pal) in
/-- **The frame of the tied-free members**: the tables whose
coordinates lie in the polynomial closure of the tied-free binaries. -/
def frameZero : Set (CubeMatrix e F.K) := {A | binCoord A ∈ polynomialClosure (tiedFreeReps F pal 2)}

/-- The binary coordinates of a representative recover it. -/
theorem binCoord_of_rep {f : Tensor e} {c : List (Cube e) → F.K} (hc : IsRep F 2 f c) :
    binCoord (Matrix.of fun x y => c [x, y]) = c := by
  funext l
  by_cases hl : l.length = 2
  · match l, hl with
    | [x, y], _ => simp [binCoord]
  · simp [binCoord, hl, (hc l).2 hl]

/-- A tied-free binary with exact values is in the frame. -/
theorem mem_frameZero_of_genPal {f : Tensor e} (hf : GenPal (coeffField F) pal 2 f)
    {A : CubeMatrix e F.K} (hA : ∀ x y, f [x, y] = F.complexEmbedding (A x y)) :
    A ∈ frameZero F pal := by
  refine subset_polynomialClosure _ ⟨f, hf, fun l => ⟨fun hl => ?_, fun hl => by simp [binCoord, hl]⟩⟩
  match l, hl with
  | [x, y], _ => simp [binCoord, hA]

/-- A cube matrix whose coordinates are a tied-free representative of arity two is the complex
    embedding of a generated binary. -/
theorem binCoord_mem_repSet {A : CubeMatrix e F.K} (hA : binCoord A ∈ tiedFreeReps F pal 2) :
    ∃ f, GenPal (coeffField F) pal 2 f ∧ ∀ x y, f [x, y] = F.complexEmbedding (A x y) := by
  obtain ⟨f, hf, hc⟩ := hA
  exact ⟨f, hf, fun x y => by simpa [binCoord] using (hc [x, y]).1 rfl⟩

/-- The all-ones matrix lies in the frame zero set. -/
theorem frameZero_ones : (frameOnes : CubeMatrix e F.K) ∈ frameZero F pal :=
  mem_frameZero_of_genPal genPal_ones fun x y => by simp [frameOnes]

/-- The frame zero set is closed under scalar multiplication. -/
theorem frameZero_smul {A : CubeMatrix e F.K} (hA : A ∈ frameZero F pal) (k : F.K) :
    k • A ∈ frameZero F pal := by
  have := closure_smul hA k
  show binCoord (k • A) ∈ polynomialClosure (tiedFreeReps F pal 2)
  convert this using 1
  funext l
  by_cases hl : l.length = 2 <;> simp [binCoord, hl]

/-- The frame zero set is closed under transposition. -/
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

/-- The frame zero set is closed under entrywise products. -/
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

/-- The frame zero set is closed under matrix multiplication. -/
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

/-- The frame zero set is closed in the frame topology. -/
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

section OfFrame

variable {F : ExactFieldPresentation} {pal : ℕ → Set (Tensor e)} {m : ℕ} {grp : Fin e → Fin m}

local instance : CharZero F.K := F.charZero

/-- The complex embedding of a tied product diagonal matrix is tied product diagonal. -/
theorem isTiedProductDiagonal_map {A : CubeMatrix e F.K}
    (h : IsTiedProductDiagonal grp A) : IsTiedProductDiagonal grp (A.map F.complexEmbedding) := by
  obtain ⟨c, w, rfl⟩ := h
  refine ⟨F.complexEmbedding c, fun g t => F.complexEmbedding (w g t), ?_⟩
  rw [Matrix.diagonal_map (map_zero _)]
  congr 1
  funext x
  simp [map_prod]

/-- **The tied edges with exact weights are frame points.** -/
theorem tied_closure_rep (frame : TiedBinaryFrame grp F.K) (hframe : frame.matrices = frameZero F pal)
    (w : Fin m → Bool → ℂ) (hw : ∀ g t, w g t ∈ coeffField F) :
    ∃ c ∈ polynomialClosure (tiedFreeReps F pal 2), IsRep F 2 (ofBinary (tiedEdge grp w)) c := by
  choose w' hw' using hw
  let M : CubeMatrix e F.K := Matrix.of fun x y =>
    ∑ c : Cube e, (∏ i, w' (grp i) (c i)) * (booleanCharacter c x * booleanCharacter c y)
  have hM : M.map F.complexEmbedding = tiedEdge grp w := by
    ext x y
    simp only [M, Matrix.map_apply, Matrix.of_apply, map_sum, map_mul, map_prod, hw',
      booleanCharacter_map, tiedEdge, tiedWeight]
  have hFourier : IsTiedProductDiagonal grp (binaryFourier M) := by
    refine ⟨2 ^ e, w', ?_⟩
    apply Matrix.map_injective F.complexEmbedding.injective
    beta_reduce
    rw [← binaryFourier_map, hM, binaryFourier_tiedEdge, Matrix.diagonal_map (map_zero _)]
    congr 1
    funext a
    simp only [tiedWeight, map_mul, map_pow, map_prod, hw', map_ofNat]
  have hmem : M ∈ frameZero F pal := by
    rw [← hframe]
    exact matrixAllOnesComponent_subset _ _ ((frame.component M).mpr hFourier)
  refine ⟨binCoord M, hmem, fun l => ⟨fun hl => ?_, fun hl => by simp [binCoord, hl]⟩⟩
  match l, hl with
  | [x, y], _ =>
    simp only [binCoord, List.length_cons, List.length_nil, ↓reduceIte, ofBinary,
      List.getD_cons_zero, List.getD_cons_succ]
    rw [← hM]
    rfl

variable (F pal) in
/-- **The class of a palette with the tied edges of its frame**
(`R(F ∪ Y)` of Theorem 27.1): the plane class generated by the palette
with the tied edges of `grp` and coefficients in the exact field, for a
tied binary frame on the frame of its tied-free members. -/
def PlaneClass.ofFrame (hS : ∀ z ∈ coeffField F, conj z ∈ coeffField F)
    (hpal : ∀ {n : ℕ} {f : Tensor e}, f ∈ pal n → ∀ l : List (Cube e), l.length = n →
      f l ∈ coeffField F)
    (frame : TiedBinaryFrame grp F.K) (hframe : frame.matrices = frameZero F pal) :
    PlaneClass grp :=
  PlaneClass.generated grp (coeffField F) hS pal hpal
    (fun {f} hf bits live => by
      obtain ⟨c, hc, hrep⟩ := (hf.to_gen_free hS).exists_closure_rep hS hpal
        (tied_closure_rep frame hframe)
      let A : CubeMatrix e F.K := Matrix.of fun x y => c [x, y]
      have hA : A ∈ frame.matrices := by
        rw [hframe]
        show binCoord A ∈ polynomialClosure (tiedFreeReps F pal 2)
        rw [binCoord_of_rep hrep]
        exact hc
      have hbin : binaryOf f = A.map F.complexEmbedding := by
        ext x y
        exact (hrep [x, y]).1 rfl
      rw [hbin, binaryFourier_map] at live ⊢
      have live' : binaryFourier A (bits ∘ grp) (bits ∘ grp) ≠ 0 := fun h0 =>
        live (by simp only [Matrix.map_apply]; rw [show (fun i => bits (grp i)) = bits ∘ grp from rfl,
          h0, map_zero])
      exact isTiedProductDiagonal_map (frame.isTiedProductDiagonal_of_live_tied_entry A hA bits live'))
    (fun {f} hf htr => by
      obtain ⟨c, hc, hrep⟩ := (hf.to_gen_free hS).exists_closure_rep hS hpal
        (tied_closure_rep frame hframe)
      let A : CubeMatrix e F.K := Matrix.of fun x y => c [x, y]
      have hA : A ∈ frame.matrices := by
        rw [hframe]
        show binCoord A ∈ polynomialClosure (tiedFreeReps F pal 2)
        rw [binCoord_of_rep hrep]
        exact hc
      have hbin : binaryOf f = A.map F.complexEmbedding := by
        ext x y
        exact (hrep [x, y]).1 rfl
      rw [hbin] at htr ⊢
      rw [binaryFourier_map]
      have htr' : (binaryFourier A).trace ≠ 0 := by
        rw [binaryFourier_trace]
        intro h0
        apply htr
        rw [show (A.map F.complexEmbedding).trace = F.complexEmbedding A.trace from
          (AddMonoidHom.map_trace F.complexEmbedding A).symm, h0, map_zero]
      exact isTiedProductDiagonal_map (frame.isTiedProductDiagonal_of_trace_ne_zero A hA htr'))

end OfFrame

section Frame

variable (F : ExactFieldPresentation) (pal : ℕ → Set (Tensor e))

local instance : CharZero F.K := F.charZero

/-- The uniform half point from a strict Ising point of the tied-free
frame. -/
theorem uniformHalf_mem_frameZero (T : CubeMatrix e F.K) (member : T ∈ frameZero F pal)
    (r : Fin e → ℝ) (strict : ∀ i, 0 < r i ∧ r i < 1)
    (read : ∀ x y, F.complexEmbedding (T x y) = (PlanarHom.Boolean.tensor r x y : ℂ)) :
    uniformHalfIsingKernel F.K e ∈ matrixAllOnesComponent (frameZero F pal) frameZero_ones :=
  uniformHalf_mem_component_of_strictPoint F _ frameZero_ones frameZero_isClosed
    (fun _ a _ b => frameZero_hadamard a b) (fun _ a _ b => frameZero_mul a b)
    (fun _ a c => frameZero_smul a c) T member r strict read

/-- **The tied binary frame of the tied-free members** from the uniform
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

end SymPlGH.Hardness.Sorted.Cycles
