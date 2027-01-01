module

public import SymPlGH.Paper.Section17OneFieldPrinted
public import SymPlGH.Evaluation.Ordinary.Record.Flatten

/-!
# Lemma 17.29 (b): the arrays keep their slot form and their local form

Lemma 17.29 with clause (b) in full (`one_number_field_local_form`). The unknowns are the free entries of the local
forms of the arrays (the step "The local forms" of the proof of Lemma 17.27), together with the entries of the
arrays and of the operators of the labels (`LocalCoord`):

* the entries of the coupon matrices and of the tags (`TableCoord`);
* the entries of the fixed matrices of the moves of the slot form of every array (`ProgCoord`): every array is the
  kernel of a strand program on its slots whose moves are homogeneous (`RibbonForm`, `MoveHomog`, the hypotheses of
  `strandValueProgram_expr`, Lemma 17.27);
* on Clifford summands, the entries of the fixed matrices of the moves on the matrix slots and the entries of the
  residual matrices of the bit parts (`ResCoord`): the array is, summed over the twist, the kernel of a program on
  the matrix slots times its bit part, and the bit part has the local form (LF2), (LF3) (`localBitPart`): an entry is
  zero unless the bits and the twists satisfy the equations of the tensor, and otherwise it is the fixed factor, a
  power of `i`, times an entry of the residual matrix, read at the vectors of bit `0` with their twists and not at
  the bits.

The new arrays are given by an algebraic value of the unknowns. Each array is the composite of the same moves on the
same slots with new fixed matrices of the same degrees (`reprog`, with the same skeleta `moveSkel` and the same
degrees); the moves stay homogeneous, and the new coupon matrices are the kernels of the new programs. On Clifford
summands the bit part has the same equations of the bits, the same twists and the same fixed factors, with new
residual matrices, one at all values of the bits. Every polynomial identity with algebraic coefficients in the
unknowns and their conjugates is kept (the array of an adjoint is the conjugate transpose, the closed value of a map
of a wire by each of its two cups and its adjoint is the trace over the coordinate spaces), and with it (a), (c) and
(d). The given arrays are the arrays of one value of the unknowns (`localPoint`, `reprog_progEntries`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section17

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary.TypedRecord
open MvPolynomial Matrix
open scoped BigOperators

/-! ## Evaluation at a tuple and its conjugate -/

section Evc

variable {σ : Type} (u : σ → ℂ)

theorem evc_sub (P Q : MvPolynomial (σ ⊕ σ) ℂ) : evc u (P - Q) = evc u P - evc u Q := by
  simp [evc]

theorem evc_mul (P Q : MvPolynomial (σ ⊕ σ) ℂ) : evc u (P * Q) = evc u P * evc u Q := by
  simp [evc]

theorem evc_C (c : ℂ) : evc u (C c) = c := by
  simp [evc]

theorem evc_sum {ι : Type} (s : Finset ι) (P : ι → MvPolynomial (σ ⊕ σ) ℂ) :
    evc u (∑ i ∈ s, P i) = ∑ i ∈ s, evc u (P i) := by
  simp [evc, map_sum]

end Evc

/-! ## Moves with new fixed matrices -/

section Moves

variable {d : ℕ}

/-- **A move with a new fixed matrix**: the same kind on the same slot. -/
def moveWithMat {K K' : Type} : Move K d → Matrix (Fin d) (Fin d) K' → Move K' d
  | .mat i _, A => .mat i A
  | .cup i _, A => .cup i A
  | .cap i _, A => .cap i A
  | .cross i, _ => .cross i

/-- **The fixed matrix of a move** (zero for an exchange). -/
def moveFixedMat {K : Type} [Zero K] : Move K d → Matrix (Fin d) (Fin d) K
  | .mat _ A => A
  | .cup _ A => A
  | .cap _ A => A
  | .cross _ => 0

/-- **The skeleton of a move**: its kind and its slot, without its fixed matrix. -/
def moveSkel {K : Type} (m : Move K d) : Move Unit d := moveWithMat m fun _ _ => ()

/-- A move with the entries of its fixed matrix mapped. -/
def moveMapEntries {K K' : Type} [Zero K] (f : K → K') (m : Move K d) : Move K' d :=
  moveWithMat m ((moveFixedMat m).map f)

theorem moveWithMat_moveFixedMat {K : Type} [Zero K] (m : Move K d) : moveWithMat m (moveFixedMat m) = m := by
  cases m <;> rfl

theorem moveSkel_moveWithMat {K K' : Type} (m : Move K d) (A : Matrix (Fin d) (Fin d) K') :
    moveSkel (moveWithMat m A) = moveSkel m := by
  cases m <;> rfl

theorem moveMapEntries_moveWithMat {K₀ K K' : Type} [Zero K] (f : K → K') (m : Move K₀ d)
    (A : Matrix (Fin d) (Fin d) K) : moveMapEntries f (moveWithMat m A) = moveWithMat m (A.map f) := by
  cases m <;> rfl

variable [NeZero d] (par : Fin d → ZMod 2)

theorem bitSign_ringHom {K K' : Type} [CommRing K] [CommRing K'] (f : K →+* K') (a : ZMod 2) :
    f (bitSign a) = bitSign a := by
  unfold bitSign
  split_ifs <;> simp

theorem step_moveMapEntries {K K' : Type} [CommRing K] [CommRing K'] (f : K →+* K') (m : Move K d)
    (ψ : List (Fin d) → K) :
    Strand.step par (moveMapEntries f m) (fun w => f (ψ w)) = fun w => f (Strand.step par m ψ w) := by
  funext w
  cases m <;> simp only [moveMapEntries, moveWithMat, moveFixedMat, Strand.step, Matrix.map_apply] <;>
    split_ifs <;> simp [map_sum, map_mul, bitSign_ringHom]

theorem run_moveMapEntries {K K' : Type} [CommRing K] [CommRing K'] (f : K →+* K') :
    ∀ (P : List (Move K d)) (ψ : List (Fin d) → K),
      Strand.run par (P.map (moveMapEntries f)) (fun w => f (ψ w)) = fun w => f (Strand.run par P ψ w)
  | [], _ => rfl
  | m :: P, ψ => by
    change Strand.run par (P.map (moveMapEntries f)) (Strand.step par (moveMapEntries f m) fun w => f (ψ w)) =
      fun w => f (Strand.run par P (Strand.step par m ψ) w)
    rw [step_moveMapEntries]
    exact run_moveMapEntries f P _

/-- **The kernel of a program is a polynomial in the entries of its fixed matrices**: it commutes with ring maps. -/
theorem kern_moveMapEntries {K K' : Type} [CommRing K] [CommRing K'] (f : K →+* K') (P : List (Move K d))
    (y x : List (Fin d)) : Strand.kern par (P.map (moveMapEntries f)) y x = f (Strand.kern par P y x) := by
  have hδ : (Strand.delta x : List (Fin d) → K') = fun w => f (Strand.delta x w) := by
    funext w
    unfold Strand.delta
    split_ifs <;> simp
  unfold Strand.kern
  rw [hδ, run_moveMapEntries]

theorem moveInRange_of_skel {K K' : Type} [CommRing K] [CommRing K'] (m : Move K d) (m' : Move K' d)
    (h : moveSkel m = moveSkel m') (L : ℕ) : Strand.MoveInRange m L ↔ Strand.MoveInRange m' L := by
  cases m <;> cases m' <;> simp only [moveSkel, moveWithMat, Move.cross.injEq, reduceCtorEq] at h <;> first | (subst h; rfl) | (obtain ⟨rfl, -⟩ := h; rfl)

theorem widthAfter_of_skel {K K' : Type} [CommRing K] [CommRing K'] (m : Move K d) (m' : Move K' d)
    (h : moveSkel m = moveSkel m') (L : ℕ) : Strand.widthAfter m L = Strand.widthAfter m' L := by
  cases m <;> cases m' <;> simp only [moveSkel, moveWithMat, Move.cross.injEq, reduceCtorEq] at h <;> rfl

/-- **The range and the width of a program depend on its skeleta alone.** -/
theorem inRange_widthOut_of_skel {K K' : Type} [CommRing K] [CommRing K'] :
    ∀ (P : List (Move K d)) (Q : List (Move K' d)), P.map moveSkel = Q.map moveSkel → ∀ L,
      (Strand.InRange P L ↔ Strand.InRange Q L) ∧ Strand.widthOut P L = Strand.widthOut Q L
  | [], [], _, _ => ⟨Iff.rfl, rfl⟩
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | m :: P, m' :: Q, h, L => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨h₁, h₂⟩ := h
    have hw := widthAfter_of_skel m m' h₁ L
    obtain ⟨hi, ho⟩ := inRange_widthOut_of_skel P Q h₂ (Strand.widthAfter m L)
    refine ⟨?_, ?_⟩
    · change (Strand.MoveInRange m L ∧ Strand.InRange P (Strand.widthAfter m L)) ↔
        (Strand.MoveInRange m' L ∧ Strand.InRange Q (Strand.widthAfter m' L))
      rw [moveInRange_of_skel m m' h₁, hi, hw]
    · change Strand.widthOut P (Strand.widthAfter m L) = Strand.widthOut Q (Strand.widthAfter m' L)
      rw [ho, hw]

end Moves

/-! ## Programs with new fixed matrices -/

section Programs

variable {ι : Type} {d : ℕ}

/-- **The coordinates of the fixed matrices of programs**: a program, one of its moves and an entry `(y, x)`. -/
abbrev ProgCoord {K : Type} (prog : ι → List (Move K d × ZMod 2)) : Type :=
  Σ k : ι, Fin (prog k).length × Fin d × Fin d

/-- **The entries of the fixed matrices of programs.** -/
def progEntries {K : Type} [Zero K] (prog : ι → List (Move K d × ZMod 2)) : ProgCoord prog → K :=
  fun s => moveFixedMat ((prog s.1).get s.2.1).1 s.2.2.1 s.2.2.2

/-- **The programs with new fixed matrices**: the same moves on the same slots with the same degrees, the entries of
their fixed matrices read from `u`. -/
def reprog {K K' : Type} (prog : ι → List (Move K d × ZMod 2)) (u : ProgCoord prog → K') (k : ι) :
    List (Move K' d × ZMod 2) :=
  List.ofFn fun j : Fin (prog k).length =>
    (moveWithMat ((prog k).get j).1 (Matrix.of fun y x => u ⟨k, j, y, x⟩), ((prog k).get j).2)

/-- **The given programs are the programs of their own entries.** -/
theorem reprog_progEntries {K : Type} [Zero K] (prog : ι → List (Move K d × ZMod 2)) (k : ι) :
    reprog prog (progEntries prog) k = prog k := by
  apply List.ext_get (by simp [reprog])
  intro j h₁ h₂
  simp only [reprog, List.get_eq_getElem, List.getElem_ofFn, progEntries]
  refine Prod.ext ?_ rfl
  exact moveWithMat_moveFixedMat _

/-- **The same moves, slots and degrees.** -/
theorem reprog_skel {K K' : Type} (prog : ι → List (Move K d × ZMod 2)) (u : ProgCoord prog → K') (k : ι) :
    (reprog prog u k).map (fun μ => (moveSkel μ.1, μ.2)) = (prog k).map (fun μ => (moveSkel μ.1, μ.2)) := by
  apply List.ext_get (by simp [reprog])
  intro j h₁ h₂
  simp only [reprog, List.get_eq_getElem, List.getElem_map, List.getElem_ofFn, moveSkel_moveWithMat]

theorem reprog_map {K K' : Type} [Zero K'] (prog : ι → List (Move K d × ZMod 2)) (u : ProgCoord prog → K')
    {K'' : Type} (f : K' → K'') (k : ι) :
    (reprog prog u k).map (fun μ => (moveMapEntries f μ.1, μ.2)) = reprog prog (fun s => f (u s)) k := by
  simp only [reprog, List.map_ofFn]
  congr 1
  funext j
  simp only [Function.comp]
  rw [moveMapEntries_moveWithMat]
  rfl

theorem map_fst_reprog_skel {K K' : Type} (prog : ι → List (Move K d × ZMod 2)) (u : ProgCoord prog → K')
    (k : ι) : ((reprog prog u k).map Prod.fst).map moveSkel = ((prog k).map Prod.fst).map moveSkel := by
  have h := congrArg (List.map Prod.fst) (reprog_skel prog u k)
  simpa only [List.map_map, Function.comp_def] using h

variable [NeZero d] (par : Fin d → ZMod 2)

/-- **Homogeneous moves stay homogeneous, with the same degrees**, when every entry that was zero stays zero. -/
theorem moveHomog_reprog {K K' : Type} [CommRing K] [CommRing K'] (prog : ι → List (Move K d × ZMod 2))
    (hH : ∀ k, ∀ μ ∈ prog k, Strand.MoveHomog par μ) (u : ProgCoord prog → K')
    (hu : ∀ s, progEntries prog s = 0 → u s = 0) : ∀ k, ∀ μ ∈ reprog prog u k, Strand.MoveHomog par μ := by
  intro k μ hμ
  rw [reprog, List.mem_ofFn] at hμ
  obtain ⟨j, rfl⟩ := hμ
  have h₀ := hH k ((prog k).get j) (List.get_mem _ _)
  have key : ∀ y x, u ⟨k, j, y, x⟩ ≠ 0 → moveFixedMat ((prog k).get j).1 y x ≠ 0 := fun y x h h' => h (hu _ h')
  revert key h₀
  generalize (prog k).get j = μ₀
  obtain ⟨mv, s⟩ := μ₀
  intro h₀ key
  cases mv with
  | cross i => trivial
  | mat i A => exact fun x y hxy => h₀ x y (key y x hxy)
  | cup i A => exact fun x y hxy => h₀ x y (key y x hxy)
  | cap i A => exact fun x y hxy => h₀ x y (key y x hxy)

/-- **The kernel of a program with generic fixed matrices**, a polynomial with integer coefficients in the unknowns
`σ`, the entries placed by `ιP`. -/
def kernPoly {σ : Type} {K : Type} (prog : ι → List (Move K d × ZMod 2)) (ιP : ProgCoord prog → σ) (k : ι)
    (y x : List (Fin d)) : MvPolynomial (σ ⊕ σ) ℤ :=
  Strand.kern par ((reprog prog (fun s => (X (Sum.inl (ιP s)) : MvPolynomial (σ ⊕ σ) ℤ)) k).map Prod.fst) y x

theorem evc_kernPoly {σ : Type} {K : Type} (prog : ι → List (Move K d × ZMod 2)) (ιP : ProgCoord prog → σ)
    (u : σ → ℂ) (k : ι) (y x : List (Fin d)) :
    evc u (map (Int.castRingHom ℂ) (kernPoly par prog ιP k y x)) =
      Strand.kern par ((reprog prog (fun s => u (ιP s)) k).map Prod.fst) y x := by
  set φ : MvPolynomial (σ ⊕ σ) ℤ →+* ℂ := eval₂Hom (Int.castRingHom ℂ) (Sum.elim u fun s => starRingEnd ℂ (u s))
  have h₁ : evc u (map (Int.castRingHom ℂ) (kernPoly par prog ιP k y x)) = φ (kernPoly par prog ιP k y x) := by
    unfold evc
    rw [eval_map]
    rfl
  rw [h₁, kernPoly, ← kern_moveMapEntries par φ, List.map_map]
  have h₂ := congrArg (List.map Prod.fst)
    (reprog_map prog (fun s => (X (Sum.inl (ιP s)) : MvPolynomial (σ ⊕ σ) ℤ)) φ k)
  rw [List.map_map] at h₂
  have h₃ : (fun s => φ (X (Sum.inl (ιP s)))) = fun s => u (ιP s) := by
    funext s
    simp [φ]
  rw [h₃] at h₂
  rw [← h₂]
  rfl

end Programs

/-! ## The bit part of a local form -/

/-- **The bit part of a local form** ((LF2), (LF3) in the proof of Lemma 17.27): its entry between the bits and
residual indices `(d, y')` of the row and `(c, y)` of the column is zero unless they satisfy the equations `eqn` (the
linear equation of the bits of the tensor and the twists of the rules), and otherwise it is the fixed factor
`i ^ e` times the entry `R y' y` of the residual matrix, which is read at the residual indices (the vectors of bit `0`
with their twists) and not at the bits: one residual matrix at all values of the bits. -/
def localBitPart {Ω Ω' β β' : Type} (eqn : Ω' × β' → Ω × β → Bool) (fx : Ω' × β' → Ω × β → ZMod 4)
    (R : Matrix β' β ℂ) : Matrix (Ω' × β') (Ω × β) ℂ :=
  Matrix.of fun p q => if eqn p q then Complex.I ^ (fx p q).val * R p.2 q.2 else 0

theorem isAlgebraic_I_pow (k : ℕ) : IsAlgebraic ℚ (Complex.I ^ k) := by
  have hI : IsAlgebraic ℚ Complex.I := by
    refine ⟨Polynomial.X ^ 2 + 1, ?_, ?_⟩
    · intro h
      have := congrArg (Polynomial.eval 0) h
      simp at this
    · simp
  exact hI.pow k

/-! ## The unknowns -/

section Unknowns

variable {κ : Type} (β β' : κ → Type)

/-- **The coordinates of the residual matrices**: a Clifford array, a twist and an entry. -/
abbrev ResCoord : Type := Σ q : κ, Fin 2 × β' q × β q

variable {β β'}

/-- The residual matrices of a tuple of entries. -/
def resMat {K : Type} (u : ResCoord β β' → K) (q : κ) (τ : Fin 2) : Matrix (β' q) (β q) K :=
  Matrix.of fun y' y => u ⟨q, τ, y', y⟩

/-- The entries of residual matrices. -/
def resEntries {K : Type} (R : ∀ q, Fin 2 → Matrix (β' q) (β q) K) : ResCoord β β' → K :=
  fun s => R s.1 s.2.1 s.2.2.1 s.2.2.2

theorem resMat_resEntries {K : Type} (R : ∀ q, Fin 2 → Matrix (β' q) (β q) K) : resMat (resEntries R) = R := by
  funext q τ
  ext y' y
  rfl

variable (β β') {n : ℕ} (S : CouponSignature n) (d D : ℕ) {dQ : ℕ} (prog : Fin S.coupons → List (Move ℂ d × ZMod 2))
  (progQ : κ × Fin 2 → List (Move ℂ dQ × ZMod 2))

/-- **The unknowns of Lemma 17.29**: the entries of the arrays and of the operators of the labels, the entries of the
fixed matrices of the slot forms, those of the moves on the matrix slots of the Clifford arrays, and the entries of
the residual matrices. -/
abbrev LocalCoord : Type :=
  TableCoord S (fun _ => d) D ⊕ (ProgCoord prog ⊕ (ProgCoord progQ ⊕ ResCoord β β'))

variable {β β' S d D prog progQ}

/-- The entries of the arrays and of the operators of the labels. -/
def coordT {K : Type} (u : LocalCoord β β' S d D prog progQ → K) : TableCoord S (fun _ => d) D → K :=
  fun s => u (Sum.inl s)

/-- The entries of the fixed matrices of the slot forms. -/
def coordP {K : Type} (u : LocalCoord β β' S d D prog progQ → K) : ProgCoord prog → K :=
  fun s => u (Sum.inr (Sum.inl s))

/-- The entries of the fixed matrices on the matrix slots of the Clifford arrays. -/
def coordQ {K : Type} (u : LocalCoord β β' S d D prog progQ → K) : ProgCoord progQ → K :=
  fun s => u (Sum.inr (Sum.inr (Sum.inl s)))

/-- The entries of the residual matrices. -/
def coordR {K : Type} (u : LocalCoord β β' S d D prog progQ → K) : ResCoord β β' → K :=
  fun s => u (Sum.inr (Sum.inr (Sum.inr s)))

/-- **The given arrays as one value of the unknowns.** -/
def localPoint (matC : ∀ k, Matrix (WordIdx (fun _ : Fin n => d) (S.output k))
      (WordIdx (fun _ : Fin n => d) (S.input k)) ℂ)
    (tagC : ∀ _ : Fin n, Fin D → Matrix (Fin d) (Fin d) ℂ) (RC : ∀ q, Fin 2 → Matrix (β' q) (β q) ℂ) :
    LocalCoord β β' S d D prog progQ → ℂ :=
  Sum.elim (tableVec matC tagC) (Sum.elim (progEntries prog) (Sum.elim (progEntries progQ) (resEntries RC)))

end Unknowns

/-! ## Lemma 17.29 with clause (b) in full -/

section Main

variable {n : ℕ} {S : CouponSignature n} {d : ℕ} [NeZero d] (par : Fin d → ZMod 2) (D : ℕ)
  {κ : Type} [Fintype κ] [DecidableEq κ] {β β' : κ → Type} [∀ q, Fintype (β q)] [∀ q, DecidableEq (β q)]
  [∀ q, Fintype (β' q)] [∀ q, DecidableEq (β' q)]

/-- **Lemma 17.29 (one number field), with clause (b) in full.** Let the arrays (`matC`) and the operators of the
labels (`tagC`, summing to the identity) be complex; let every array have slot form, the kernel of a program `prog`
of homogeneous moves on its slots (Lemma 17.27); and let every Clifford array `cl q` have the local form on its
Clifford summands: summed over the twist, the kernel of a program `progQ` of homogeneous moves on its matrix slots
times its bit part, the bit part with the equations `eqn`, the fixed factors `i ^ fx` and the residual matrices `RC`
(`localBitPart`). Let the tables of the scheme be polynomials with algebraic coefficients in the unknowns
(`LocalCoord`) and their conjugates, each zero or with algebraic quotients at a pivot. Then there is an algebraic
value `w` of the unknowns with:

* every polynomial identity with algebraic coefficients in the unknowns and their conjugates kept, so that conjugate
  entries stay conjugate (the array of an adjoint is the conjugate transpose) and the closed value of a map of a wire
  by each of its two cups and its adjoint stays the trace;
* (a) the operators of the labels at each position sum to the identity, and each that is self-adjoint stays so;
* (b) every array keeps its slot form: the composite of the same moves on the same slots with new fixed matrices of
  the same degrees, homogeneous, the new array being the kernel of the new program; and on Clifford summands it keeps
  its local form: the same moves on the matrix slots, homogeneous, with new fixed matrices of the same degrees, and
  the bit part with the same equations of the bits, the same twists and the same fixed factors, with new residual
  matrices, one at all values of the bits;
* (c) every table of the scheme is a multiple of its old value, by a number that may be zero, and not zero for the
  tables of `keep`;
* (d) every relation `κ₁ · val(D) = κ₂`, for a closed diagram `D` and algebraic `κ₁`, `κ₂`, is kept at every face label
  of the outer face; every record with an algebraic value also keeps it. -/
theorem one_number_field_local_form
    (matC : ∀ k, Matrix (WordIdx (fun _ : Fin n => d) (S.output k)) (WordIdx (fun _ : Fin n => d) (S.input k)) ℂ)
    (tagC : ∀ _ : Fin n, Fin D → Matrix (Fin d) (Fin d) ℂ) (hC : ∀ a, ∑ i, tagC a i = 1)
    -- the slot form of every array
    (prog : Fin S.coupons → List (Move ℂ d × ZMod 2))
    (hR : Strand.RibbonForm par matC fun k => (prog k).map Prod.fst)
    (hH : ∀ k, ∀ μ ∈ prog k, Strand.MoveHomog par μ)
    -- the local form on Clifford summands
    (cl : κ → Fin S.coupons) {dQ : ℕ} [NeZero dQ] (parQ : Fin dQ → ZMod 2)
    (progQ : κ × Fin 2 → List (Move ℂ dQ × ZMod 2)) (hHQ : ∀ p, ∀ μ ∈ progQ p, Strand.MoveHomog parQ μ)
    {Ω Ω' : κ → Type}
    (ix : ∀ q, WordIdx (fun _ : Fin n => d) (S.input (cl q)) → List (Fin dQ) × (Ω q × β q))
    (iy : ∀ q, WordIdx (fun _ : Fin n => d) (S.output (cl q)) → List (Fin dQ) × (Ω' q × β' q))
    (eqn : ∀ q, Fin 2 → Ω' q × β' q → Ω q × β q → Bool) (fx : ∀ q, Fin 2 → Ω' q × β' q → Ω q × β q → ZMod 4)
    (RC : ∀ q, Fin 2 → Matrix (β' q) (β q) ℂ)
    (hQ : ∀ q y x, matC (cl q) y x = ∑ τ : Fin 2,
      Strand.kern parQ ((progQ (q, τ)).map Prod.fst) (iy q y).1 (ix q x).1 *
        localBitPart (eqn q τ) (fx q τ) (RC q τ) (iy q y).2 (ix q x).2)
    -- the tables of the scheme
    {Tab : Type} (ar dd : Tab → ℕ)
    (poly : ∀ τ, (Fin (ar τ) → Fin (dd τ)) →
      MvPolynomial (LocalCoord β β' S d D prog progQ ⊕ LocalCoord β β' S d D prog progQ) ℂ)
    (halg : ∀ τ t, AlgPoly (poly τ t)) (Sch : Tab → Prop)
    (hSch : ∀ τ, Sch τ → (∀ t, evc (localPoint matC tagC RC) (poly τ t) = 0) ∨
      ∃ r, evc (localPoint matC tagC RC) (poly τ r) ≠ 0 ∧
        ∀ s, IsAlgebraic ℚ (evc (localPoint matC tagC RC) (poly τ s) / evc (localPoint matC tagC RC) (poly τ r)))
    (keep : List Tab) (hkeep : ∀ τ ∈ keep, Sch τ ∧ ∃ t, evc (localPoint matC tagC RC) (poly τ t) ≠ 0) :
    ∃ w : LocalCoord β β' S d D prog progQ → ℂ, (∀ s, IsAlgebraic ℚ (w s)) ∧
      -- the identities with algebraic coefficients
      (∀ P : MvPolynomial (LocalCoord β β' S d D prog progQ ⊕ LocalCoord β β' S d D prog progQ) ℂ, AlgPoly P →
        evc (localPoint matC tagC RC) P = 0 → evc w P = 0) ∧
      (∀ s s', localPoint matC tagC RC s' = starRingEnd ℂ (localPoint matC tagC RC s) →
        w s' = starRingEnd ℂ (w s)) ∧
      -- (a)
      (∀ a, ∑ i, vecTag (coordT w) a i = 1) ∧
      (∀ a i, (tagC a i)ᴴ = tagC a i → (vecTag (coordT w) a i)ᴴ = vecTag (coordT w) a i) ∧
      -- (b) the slot form
      (∀ k, (reprog prog (coordP w) k).map (fun μ => (moveSkel μ.1, μ.2)) =
        (prog k).map (fun μ => (moveSkel μ.1, μ.2))) ∧
      (∀ k, ∀ μ ∈ reprog prog (coordP w) k, Strand.MoveHomog par μ) ∧
      Strand.RibbonForm par (vecMat (coordT w)) (fun k => (reprog prog (coordP w) k).map Prod.fst) ∧
      -- (b) the local form on Clifford summands
      (∀ p, (reprog progQ (coordQ w) p).map (fun μ => (moveSkel μ.1, μ.2)) =
        (progQ p).map (fun μ => (moveSkel μ.1, μ.2))) ∧
      (∀ p, ∀ μ ∈ reprog progQ (coordQ w) p, Strand.MoveHomog parQ μ) ∧
      (∀ q y x, vecMat (coordT w) (cl q) y x = ∑ τ : Fin 2,
        Strand.kern parQ ((reprog progQ (coordQ w) (q, τ)).map Prod.fst) (iy q y).1 (ix q x).1 *
          localBitPart (eqn q τ) (fx q τ) (resMat (coordR w) q τ) (iy q y).2 (ix q x).2) ∧
      -- (c)
      (∀ τ, Sch τ → ∃ μ : ℂ, (τ ∈ keep → μ ≠ 0) ∧
        ∀ t, evc w (poly τ t) = μ * evc (localPoint matC tagC RC) (poly τ t)) ∧
      -- (d)
      (∀ (e : Expr S [] []) (κ₁ κ₂ : ℂ), IsAlgebraic ℚ κ₁ → IsAlgebraic ℚ κ₂ →
        κ₁ * Expr.value (fun _ => d) matC e () () = κ₂ →
        κ₁ * Expr.value (fun _ => d) (vecMat (coordT w)) e () () = κ₂) ∧
      (∀ (e : Expr S [] []) (d' : ℕ) (t : Fin (tagCount e) → Fin d') (c : ℂ), IsAlgebraic ℚ c →
        recordTable (fun _ => d) D matC tagC e d' t = c →
        recordTable (fun _ => d) D (vecMat (coordT w)) (vecTag (coordT w)) e d' t = c) := by
  classical
  set z := localPoint (β := β) (β' := β') (prog := prog) (progQ := progQ) matC tagC RC with hz
  obtain ⟨w, walg, pres, hmul⟩ := exists_algebraic_keep z ar dd poly halg Sch hSch keep hkeep
  -- a relation `κ₁ Z = κ₂` with algebraic coefficients
  have rel : ∀ (Z : MvPolynomial (LocalCoord β β' S d D prog progQ ⊕ LocalCoord β β' S d D prog progQ) ℂ)
      (κ₁ κ₂ : ℂ), AlgPoly Z → IsAlgebraic ℚ κ₁ → IsAlgebraic ℚ κ₂ → κ₁ * evc z Z = κ₂ → κ₁ * evc w Z = κ₂ := by
    intro Z κ₁ κ₂ hZ h₁ h₂ h
    have hev : ∀ u : LocalCoord β β' S d D prog progQ → ℂ, evc u (C κ₁ * Z - C κ₂) = κ₁ * evc u Z - κ₂ :=
      fun u => by simp [evc]
    have key := pres (C κ₁ * Z - C κ₂) (algPoly_sub (algPoly_C_mul h₁ hZ) (algPoly_C h₂)) (by rw [hev, h, sub_self])
    rw [hev] at key
    exact sub_eq_zero.mp key
  have hX : ∀ (u : LocalCoord β β' S d D prog progQ → ℂ) (s : LocalCoord β β' S d D prog progQ),
      evc u (X (Sum.inl s)) = u s := fun u s => by simp [evc]
  -- entries that are zero stay zero
  have zeroE : ∀ s, z s = 0 → w s = 0 := by
    intro s h
    have := pres (X (Sum.inl s)) (algPoly_X _) (by rw [hX, h])
    rwa [hX] at this
  have conjE : ∀ s s', z s' = starRingEnd ℂ (z s) → w s' = starRingEnd ℂ (w s) := by
    intro s s' h
    have hev : ∀ u : LocalCoord β β' S d D prog progQ → ℂ, evc u (X (Sum.inl s') - X (Sum.inr s)) =
        u s' - starRingEnd ℂ (u s) := fun u => by simp [evc]
    have key := pres _ (algPoly_sub (algPoly_X _) (algPoly_X _)) (by rw [hev, h, sub_self])
    rw [hev] at key
    exact sub_eq_zero.mp key
  have hzT : coordT z = tableVec matC tagC := rfl
  have hzP : coordP z = progEntries prog := rfl
  have hzQ : coordQ z = progEntries progQ := rfl
  have hzR : coordR z = resEntries RC := rfl
  -- the identities of the tables keep their form
  have renT : ∀ (Z : MvPolynomial (TableCoord S (fun _ => d) D ⊕ TableCoord S (fun _ => d) D) ℂ) (κ₁ κ₂ : ℂ),
      AlgPoly Z → IsAlgebraic ℚ κ₁ → IsAlgebraic ℚ κ₂ → κ₁ * evc (coordT z) Z = κ₂ →
        κ₁ * evc (coordT w) Z = κ₂ := by
    intro Z κ₁ κ₂ hZ h₁ h₂ h
    have h' := rel (rename (Sum.map Sum.inl Sum.inl) Z) κ₁ κ₂
      (algPoly_rename (Sum.map_injective.mpr ⟨Sum.inl_injective, Sum.inl_injective⟩) hZ) h₁ h₂
      (by rw [evc_rename_inl]; exact h)
    rwa [evc_rename_inl] at h'
  refine ⟨w, walg, pres, conjE, fun a => ?_, fun a i h => ?_, reprog_skel prog (coordP w),
    moveHomog_reprog par prog hH (coordP w) (fun s h => zeroE _ h), ⟨fun k => ?_, fun k => ?_, fun k y x => ?_⟩,
    reprog_skel progQ (coordQ w), moveHomog_reprog parQ progQ hHQ (coordQ w) (fun s h => zeroE _ h),
    fun q y x => ?_, hmul, fun e κ₁ κ₂ h₁ h₂ h => ?_, fun e d' t c hc h => ?_⟩
  · -- (a) the operators of the labels resolve the identity
    ext j k
    have hev : ∀ u : TableCoord S (fun _ => d) D → ℂ,
        evc u (∑ t : Fin D, X (Sum.inl (.inr ⟨a, t, j, k⟩))) = ∑ t : Fin D, u (.inr ⟨a, t, j, k⟩) := fun u => by
      simp [evc]
    have hCa := congrFun (congrFun (hC a) j) k
    rw [Matrix.sum_apply, Matrix.one_apply] at hCa
    have h := renT (∑ t : Fin D, X (Sum.inl (.inr ⟨a, t, j, k⟩))) 1 (if j = k then 1 else 0)
      (algPoly_sum _ fun _ => algPoly_X _) isAlgebraic_one
      (by split_ifs <;> simp [isAlgebraic_one, isAlgebraic_zero]) (by
        rw [one_mul, hev, hzT]
        simpa [tableVec] using hCa)
    rw [one_mul, hev] at h
    rw [Matrix.sum_apply, Matrix.one_apply]
    simpa [vecTag, coordT] using h
  · -- (a) a self-adjoint operator of a label stays so
    ext j k
    have hjk := congrFun (congrFun h j) k
    rw [conjTranspose_apply] at hjk
    rw [conjTranspose_apply]
    have := conjE (Sum.inl (.inr ⟨a, i, k, j⟩)) (Sum.inl (.inr ⟨a, i, j, k⟩)) (by
      simp only [hz, localPoint, Sum.elim_inl, tableVec]
      exact hjk.symm)
    simp only [vecTag, coordT, Matrix.of_apply]
    rw [this]
    rfl
  · -- (b) the new programs act in range
    have h := (inRange_widthOut_of_skel _ _ (map_fst_reprog_skel prog (coordP w) k) (S.input k).length).1
    exact h.mpr (hR.inRange k)
  · -- (b) and have the widths of the words
    have h := (inRange_widthOut_of_skel _ _ (map_fst_reprog_skel prog (coordP w) k) (S.input k).length).2
    rw [h]
    exact hR.widthOut k
  · -- (b) every new array is the kernel of its new program
    let P := X (Sum.inl (Sum.inl (.inl ⟨k, y, x⟩))) - map (Int.castRingHom ℂ)
      (kernPoly par prog (fun s => (Sum.inr (Sum.inl s) : LocalCoord β β' S d D prog progQ)) k
        (Strand.toList _ y) (Strand.toList _ x))
    have hev : ∀ u : LocalCoord β β' S d D prog progQ → ℂ, evc u P = u (Sum.inl (.inl ⟨k, y, x⟩)) -
        Strand.kern par ((reprog prog (coordP u) k).map Prod.fst) (Strand.toList _ y) (Strand.toList _ x) := by
      intro u
      simp only [P, evc_sub, hX]
      rw [evc_kernPoly]
      rfl
    have key := pres P (algPoly_sub (algPoly_X _) (algPoly_map_int _)) (by
      rw [hev, hzP, reprog_progEntries]
      exact sub_eq_zero.mpr (hR.mat_eq k y x))
    rw [hev] at key
    exact sub_eq_zero.mp key
  · -- (b) the local form on Clifford summands
    let bitP : Fin 2 → MvPolynomial (LocalCoord β β' S d D prog progQ ⊕ LocalCoord β β' S d D prog progQ) ℂ :=
      fun τ => if eqn q τ (iy q y).2 (ix q x).2 then
        C (Complex.I ^ (fx q τ (iy q y).2 (ix q x).2).val) *
          (map (Int.castRingHom ℂ) (kernPoly parQ progQ
            (fun s => (Sum.inr (Sum.inr (Sum.inl s)) : LocalCoord β β' S d D prog progQ)) (q, τ)
            (iy q y).1 (ix q x).1) *
          X (Sum.inl (Sum.inr (Sum.inr (Sum.inr ⟨q, τ, (iy q y).2.2, (ix q x).2.2⟩)))))
      else 0
    let P := X (Sum.inl (Sum.inl (.inl ⟨cl q, y, x⟩))) - ∑ τ : Fin 2, bitP τ
    have hevb : ∀ (u : LocalCoord β β' S d D prog progQ → ℂ) (τ : Fin 2), evc u (bitP τ) =
        Strand.kern parQ ((reprog progQ (coordQ u) (q, τ)).map Prod.fst) (iy q y).1 (ix q x).1 *
          localBitPart (eqn q τ) (fx q τ) (resMat (coordR u) q τ) (iy q y).2 (ix q x).2 := by
      intro u τ
      simp only [bitP, localBitPart, Matrix.of_apply, resMat, coordR]
      split_ifs
      · simp only [evc_mul, evc_C, hX]
        rw [evc_kernPoly]
        unfold coordQ
        ring
      · simp [evc]
    have hev : ∀ u : LocalCoord β β' S d D prog progQ → ℂ, evc u P = u (Sum.inl (.inl ⟨cl q, y, x⟩)) -
        ∑ τ : Fin 2, Strand.kern parQ ((reprog progQ (coordQ u) (q, τ)).map Prod.fst) (iy q y).1 (ix q x).1 *
          localBitPart (eqn q τ) (fx q τ) (resMat (coordR u) q τ) (iy q y).2 (ix q x).2 := by
      intro u
      simp only [P, evc_sub, evc_sum, hX, hevb]
    have hb : ∀ τ, AlgPoly (bitP τ) := by
      intro τ
      simp only [bitP]
      split_ifs
      · exact algPoly_C_mul (isAlgebraic_I_pow _) (algPoly_mul_X (algPoly_map_int _) _)
      · exact fun _ => by simp [isAlgebraic_zero]
    have key := pres P (algPoly_sub (algPoly_X _) (algPoly_sum _ fun τ => hb τ)) (by
      rw [hev, hzQ, hzR, resMat_resEntries]
      simp only [reprog_progEntries]
      exact sub_eq_zero.mpr (hQ q y x))
    rw [hev] at key
    exact sub_eq_zero.mp key
  · -- (d) the relations of the values
    have hv := renT (valuePoly (fun _ => d) D e) κ₁ κ₂ (algPoly_map_int _) h₁ h₂ (by
      rw [valuePoly_eval, hzT, vecMat_tableVec]
      exact h)
    rwa [valuePoly_eval] at hv
  · -- (d) the records with algebraic values
    have hr := renT (recordPoly (fun _ => d) D e d' t) 1 c (recordPoly_alg _ D e d' t) isAlgebraic_one hc (by
      rw [one_mul, recordPoly_eval, hzT, vecMat_tableVec, vecTag_tableVec]
      exact h)
    rwa [one_mul, recordPoly_eval] at hr

end Main

end SymPlGH.Paper.Section17
