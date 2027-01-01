module

public import SymPlGH.Evaluation.Odd.Record.PinnedPlanar
public import SymPlGH.Evaluation.Odd.Record.PhysicalFrameRays

/-!
# Finitely many rays of the physical opened maps between two words

Lemma 13.28 (with any number of occurrences one gets a single actual tensor at the boundary of the frame and
the remaining free legs, followed by a fixed linear reading; at a fixed arity the signatures are
finitely many. Finite unions of fixed linear images of finitely many rays have finite type again, and each code has one
extra leg per possible point, since repeated uses of one point copy exactly), Lemmas 13.19, 15.17 and 15.19.

* `opened_reading`: an opened map with free code legs realized physically is zero or a multiple of the fixed
  reading (`PhysicalFrame.openedReading`) of one palette diagram from the source, opened with blocks of no legs, to
  the target with a top block of at most as many legs: the legs of the output block are reduced by the top wiring.
* `rays_finite_opinHolds`: the opened maps physical at fixed leg values between two words lie on finitely many
  complex rays. A pinned map is the value at the identity tuple of the map with one leg for every leg value (at most
  `q` legs), and the palette diagrams between two physical words lie on finitely many rays.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix Shape SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word RecordDatum
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker BigOperators

variable {L : ExactFieldPresentation} {R : RecordDatum L} {q : ℕ}

local notation "⟦" s "⟧" => Idx R.Reg R.letterDim s

namespace PhysicalFrame

variable (PF : PhysicalFrame R q)

/-- The attachment of the source of an opened map: blocks of no legs at the two references. -/
abbrev openedAttach (u : List (Fin R.letters)) : PF.Attach (.prod (.prod .ref .ref) (.word u)) :=
  ((⟨0, PF.top Fin.elim0⟩, ⟨0, PF.top Fin.elim0⟩), ())

/-- The attachment of the target of an opened map with a top block of legs of sorts `τ'` at its reference. -/
abbrev topAttach {n' : ℕ} (τ' : Fin n' → PF.LegSort) (v : List (Fin R.letters)) :
    PF.Attach (.prod .ref (.word v)) :=
  (⟨n', PF.top τ'⟩, ())

/-- The attachment of the target of an opened map with a block `β` at its reference. -/
abbrev blockAttach {p : ℕ} (β : PF.Block p) (v : List (Fin R.letters)) : PF.Attach (.prod .ref (.word v)) :=
  (⟨p, β⟩, ())

/-- The typed legs of the source attachment (there are none). -/
def openedNil (u : List (Fin R.letters)) : PF.Typed (Attach.sorts PF (PF.openedAttach u)) :=
  ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩

/-- The typed legs of the top block read from leg values at the positions `pos`. -/
def topLegs {n n' : ℕ} (τ' : Fin n' → PF.LegSort) (v : List (Fin R.letters)) (pos : Fin n' → Fin n)
    (w : Fin n → Fin q) (h : ∀ j, w (pos j) ∈ PF.legSet (PF.blockSort (PF.top τ') j)) :
    PF.Typed (Attach.sorts PF (PF.topAttach τ' v)) :=
  (TypedLegs.appendEquiv PF.legSet (PF.blockSort (PF.top τ')) Fin.elim0).symm
    (⟨fun j => w (pos j), h⟩, TypedLegs.nil PF.legSet Fin.elim0)

/-- **The fixed reading of an opened map at the top** (Lemma 17.24): the opening of the target with a top block of legs
of sorts `τ'` reading the legs `pos`, against the opening of the source with blocks of no legs; zero at leg values off
the sorts. -/
def openedReading {n n' : ℕ} (u v : List (Fin R.letters)) (τ' : Fin n' → PF.LegSort) (pos : Fin n' → Fin n) :
    Mat PF.B.dim (PF.physWord _ (PF.openedAttach u)) (PF.physWord _ (PF.topAttach τ' v)) →ₗ[ℂ]
      ((Fin n → Fin q) → Matrix ⟦.prod .ref (.word v)⟧ ⟦.prod (.prod .ref .ref) (.word u)⟧ ℂ) where
  toFun N w := if h : ∀ j, w (pos j) ∈ PF.legSet (PF.blockSort (PF.top τ') j) then
      Matrix.of fun y x => (PF.opening _ (PF.topAttach τ' v) * N * (PF.opening _ (PF.openedAttach u))ᴴ)
        (y, PF.topLegs τ' v pos w h) (x, PF.openedNil u)
    else 0
  map_add' N N' := by
    funext w
    simp only [Pi.add_apply]
    split_ifs
    · ext y x
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, Matrix.of_apply]
    · simp
  map_smul' c N := by
    funext w
    simp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs
    · ext y x
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    · simp

end PhysicalFrame

open PhysicalFrame

variable {PF : PhysicalFrame R q}

/-- Reindexing the rows of `M` commutes with multiplying by `N` on the right. -/
theorem submatrix_rows_mul {α β γ δ : Type} [Fintype β] (M : Matrix α β ℂ) (N : Matrix β γ ℂ) (r : δ → α) :
    M.submatrix r id * N = (M * N).submatrix r id := by
  ext i j
  simp [Matrix.mul_apply]

/-- The tensor product of a top wiring with the identity of the letters, between the physical words of the target. -/
abbrev topTensor {p n' : ℕ} (v : List (Fin R.letters)) (β : PF.Block p) (τ' : Fin n' → PF.LegSort)
    (W : Diagram PF.B.Gen (PF.blockWord β) (PF.blockWord (PF.top τ'))) :
    Diagram PF.B.Gen (PF.physWord _ (PF.blockAttach β v)) (PF.physWord _ (PF.topAttach τ' v)) :=
  .tensor W (.id (PF.lettersWord v))

/-- **The top wiring of the output block, tensored with the identity of the letters, is rooted**: it maps the range
of the opening of the target into the range of the opening of the top block. -/
theorem opening_topAttach_rooted {p n' : ℕ} (v : List (Fin R.letters)) (β : PF.Block p) (τ' : Fin n' → PF.LegSort)
    (W : Diagram PF.B.Gen (PF.blockWord β) (PF.blockWord (PF.top τ')))
    (hW : PF.blockOpen (PF.top τ') * PF.B.read' W * ((PF.blockOpen β)ᴴ * PF.blockOpen β) =
      PF.blockOpen (PF.top τ') * PF.B.read' W) :
    PF.opening _ (PF.topAttach τ' v) * PF.B.read' (topTensor v β τ' W) *
        ((PF.opening _ (PF.blockAttach β v))ᴴ * PF.opening _ (PF.blockAttach β v)) =
      PF.opening _ (PF.topAttach τ' v) * PF.B.read' (topTensor v β τ' W) := by
  have hv := PF.opening_coiso (.word v) ()
  change (PF.blockOpen (PF.top τ') ⊗ₖ PF.opening (.word v) ()).submatrix (PF.splitRows (s := .ref) (t := .word v)
        ⟨n', PF.top τ'⟩ ()) id *
      (PF.B.read' W ⊗ₖ (1 : Matrix (Index PF.B.dim (PF.physWord (.word v) ()))
        (Index PF.B.dim (PF.physWord (.word v) ())) ℂ)) *
      (((PF.blockOpen β ⊗ₖ PF.opening (.word v) ()).submatrix (PF.splitRows (s := .ref) (t := .word v)
        ⟨p, β⟩ ()) id)ᴴ *
        (PF.blockOpen β ⊗ₖ PF.opening (.word v) ()).submatrix (PF.splitRows (s := .ref) (t := .word v)
          ⟨p, β⟩ ()) id) =
    (PF.blockOpen (PF.top τ') ⊗ₖ PF.opening (.word v) ()).submatrix (PF.splitRows (s := .ref) (t := .word v)
        ⟨n', PF.top τ'⟩ ()) id *
      (PF.B.read' W ⊗ₖ (1 : Matrix (Index PF.B.dim (PF.physWord (.word v) ()))
        (Index PF.B.dim (PF.physWord (.word v) ())) ℂ))
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id,
    Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, submatrix_rows_mul, submatrix_rows_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hW, Matrix.mul_one, ← Matrix.mul_assoc
    (PF.opening (.word v) ()), hv, Matrix.one_mul]

/-- The typed legs of no legs. -/
instance typedLegsNilUnique {S : Type} (legSet : S → Finset (Fin q)) :
    Unique (TypedLegs legSet (Fin.elim0 : Fin 0 → S)) where
  default := TypedLegs.nil legSet Fin.elim0
  uniq _ := Subtype.ext (funext fun i => Fin.elim0 i)

/-- **The entries of the top wiring between the openings of the target**: the top wiring of the block between the
openings of the blocks, and the identity on the letters. -/
theorem opening_topTensor_apply {p n' : ℕ} (v : List (Fin R.letters)) (β : PF.Block p) (τ' : Fin n' → PF.LegSort)
    (W : Diagram PF.B.Gen (PF.blockWord β) (PF.blockWord (PF.top τ')))
    (y : ⟦.prod .ref (.word v)⟧ × PF.Typed (Attach.sorts PF (PF.topAttach τ' v)))
    (r : ⟦.prod .ref (.word v)⟧ × PF.Typed (Attach.sorts PF (PF.blockAttach β v))) :
    (PF.opening _ (PF.topAttach τ' v) * PF.B.read' (topTensor v β τ' W) *
        (PF.opening _ (PF.blockAttach β v))ᴴ) y r =
      (PF.blockOpen (PF.top τ') * PF.B.read' W * (PF.blockOpen β)ᴴ) (y.1.1, y.2.left) (r.1.1, r.2.left) *
        (if y.1.2 = r.1.2 then 1 else 0) := by
  obtain ⟨⟨i, yv⟩, z⟩ := y
  obtain ⟨⟨i', yv'⟩, z'⟩ := r
  have hv := PF.opening_coiso (.word v) ()
  have e : PF.opening _ (PF.topAttach τ' v) * PF.B.read' (topTensor v β τ' W) *
      (PF.opening _ (PF.blockAttach β v))ᴴ =
      ((PF.blockOpen (PF.top τ') * PF.B.read' W * (PF.blockOpen β)ᴴ) ⊗ₖ
        (1 : Matrix (WordIdx R.letterDim v × PF.Typed (Fin.elim0 : Fin 0 → PF.LegSort))
          (WordIdx R.letterDim v × PF.Typed (Fin.elim0 : Fin 0 → PF.LegSort)) ℂ)).submatrix
        (PF.splitRows (s := .ref) (t := .word v) ⟨n', PF.top τ'⟩ ())
        (PF.splitRows (s := .ref) (t := .word v) ⟨p, β⟩ ()) := by
    change (PF.blockOpen (PF.top τ') ⊗ₖ PF.opening (.word v) ()).submatrix (PF.splitRows (s := .ref) (t := .word v)
          ⟨n', PF.top τ'⟩ ()) id *
        (PF.B.read' W ⊗ₖ (1 : Matrix (Index PF.B.dim (PF.physWord (.word v) ()))
          (Index PF.B.dim (PF.physWord (.word v) ())) ℂ)) *
        ((PF.blockOpen β ⊗ₖ PF.opening (.word v) ()).submatrix (PF.splitRows (s := .ref) (t := .word v)
          ⟨p, β⟩ ()) id)ᴴ = _
    rw [Matrix.conjTranspose_submatrix, submatrix_rows_mul, Matrix.conjTranspose_kronecker,
      ← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, hv]
  rw [e]
  change ((PF.blockOpen (PF.top τ') * PF.B.read' W * (PF.blockOpen β)ᴴ) ⊗ₖ
      (1 : Matrix (WordIdx R.letterDim v × PF.Typed (Fin.elim0 : Fin 0 → PF.LegSort))
        (WordIdx R.letterDim v × PF.Typed (Fin.elim0 : Fin 0 → PF.LegSort)) ℂ))
      ((i, z.left), (yv, z.right)) ((i', z'.left), (yv', z'.right)) = _
  rw [Matrix.kroneckerMap_apply, Matrix.one_apply]
  have hr : z.right = z'.right := Subsingleton.elim _ _
  by_cases hy : yv = yv'
  · simp [hy, hr]
  · simp [hy]

/-- A function on `Fin (m + k)` with `k = 0` reads its first part. -/
theorem append_of_zero {α : Type} {m k : ℕ} (hk : k = 0) (f : Fin m → α) (g : Fin k → α) (i : Fin (m + k)) :
    Fin.append f g i = f (Fin.cast (by omega) i) := by
  subst hk
  have hi : i = Fin.castAdd 0 (Fin.cast (Nat.add_zero m) i) := Fin.ext rfl
  conv_lhs => rw [hi]
  rw [Fin.append_left]

/-- The left part of the inverse append equivalence of typed legs is the first component. -/
theorem appendEquiv_symm_left {S : Type} {legSet : S → Finset (Fin q)} {k l : ℕ} (τ : Fin k → S)
    (τ' : Fin l → S) (x : TypedLegs legSet τ × TypedLegs legSet τ') :
    ((TypedLegs.appendEquiv legSet τ τ').symm x).left = x.1 :=
  congrArg Prod.fst ((TypedLegs.appendEquiv legSet τ τ').apply_symm_apply x)

/-- A sum over the typed legs of the block of the target is a sum over the typed legs of the block. -/
theorem sum_typed_blockAttach {p : ℕ} (β : PF.Block p) (v : List (Fin R.letters)) {M : Type} [AddCommMonoid M]
    (F : PF.Typed (Attach.sorts PF (PF.blockAttach β v)) → M) :
    ∑ z, F z = ∑ zl : PF.Typed (PF.blockSort β),
      F ((TypedLegs.appendEquiv PF.legSet (PF.blockSort β) Fin.elim0).symm (zl, default)) := by
  rw [← (TypedLegs.appendEquiv PF.legSet (PF.blockSort β) Fin.elim0).symm.sum_comp, Fintype.sum_prod_type]
  simp

variable {laws : R.Laws} {CL : RecordCodeLegs R laws q}

/-- **An opened map with free code legs realized physically is zero or a multiple of the fixed reading at the top
of one palette diagram** (Lemma 17.24): from the source opened with blocks of no legs to the target with a top block of
at most as many legs as the map, the legs of the output block reduced by the top wiring. -/
theorem opened_reading (C : PhysicalClosure PF laws CL) (top : TopWiring PF) {X : LegGens R q}
    (hX : PhysicalGens PF X) {n : ℕ} {u v : List (Fin R.letters)} {T : (Fin n → Fin q) → R.OMap u v}
    (h : PlanarHolds R laws CL X (s := .prod (.prod .ref .ref) (.word u)) (t := .prod .ref (.word v)) T) :
    (fun w => (T w).map L.complexEmbedding) = 0 ∨
      ∃ (n' : ℕ) (τ' : Fin n' → PF.LegSort) (pos : Fin n' → Fin n)
        (G : Diagram PF.B.Gen (PF.physWord _ (PF.openedAttach u)) (PF.physWord _ (PF.topAttach τ' v))) (c : ℂ),
        n' ≤ n ∧ (fun w => (T w).map L.complexEmbedding) = c • PF.openedReading u v τ' pos (PF.B.read' G) := by
  obtain ⟨⟨⟨p, β⟩, ⟨⟩⟩, P, τ, e, ρ, T', F, c, hc, hsort, hoff, hread, -, hT⟩ :=
    physHolds_of_planarHolds C hX h (PF.openedAttach u)
  have hP : P + Attach.legs PF (PF.openedAttach u) = P := rfl
  let ρβ : LegReduction p n := ⟨ρ.vars, fun j => ρ.read (Fin.cast hP (e j))⟩
  let T'' : (Fin p → Fin q) → Matrix ⟦.prod .ref (.word v)⟧ ⟦.prod (.prod .ref .ref) (.word u)⟧ ℂ :=
    fun y => T' (fun k => y (e.symm (Fin.castAdd 0 k)))
  have hred : ∀ w, ρ.apply T' w = ρβ.apply T'' w := by
    intro w
    unfold LegReduction.apply
    refine Finset.sum_congr rfl fun v' _ => ?_
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
    funext k
    have hk : e (e.symm (Fin.castAdd 0 k)) = Fin.castAdd 0 k := e.apply_symm_apply _
    simp only [ρβ]
    rw [hk]
    rfl
  have hoff'' : ∀ y : Fin p → Fin q, (¬ ∀ j, y j ∈ PF.legSet (PF.blockSort β j)) → T'' y = 0 := by
    intro y hy
    apply hoff
    intro hall
    apply hy
    intro j
    have h1 := hall (Fin.cast hP (e j))
    have h2 : (fun k => y (e.symm (Fin.castAdd 0 k))) (Fin.cast hP (e j)) = y j := by
      simp only
      congr 1
      exact (Equiv.symm_apply_eq e).mpr (Fin.ext rfl)
    have h3 : PF.blockSort β j = τ (Fin.cast hP (e j)) := by
      have := hsort j
      change Fin.append (PF.blockSort β) Fin.elim0 j = Fin.append τ (Attach.sorts PF (PF.openedAttach u)) (e j)
        at this
      rw [append_of_zero rfl (PF.blockSort β) Fin.elim0 j,
        append_of_zero (k := Attach.legs PF (PF.openedAttach u)) rfl τ (Attach.sorts PF (PF.openedAttach u)) (e j)]
        at this
      exact this
    rw [h3, ← h2]
    exact h1
  have hentry : ∀ (y : ⟦.prod .ref (.word v)⟧)
      (z : PF.Typed (Attach.sorts PF (PF.blockAttach β v)))
      (x : ⟦.prod (.prod .ref .ref) (.word u)⟧),
      (PF.opening _ (PF.blockAttach β v) * PF.B.read' F * (PF.opening _ (PF.openedAttach u))ᴴ)
        (y, z) (x, PF.openedNil u) = c * T'' z.left.1 y x := by
    intro y z x
    have := congrFun (congrFun hread (y, z)) (x, PF.openedNil u)
    rw [Matrix.smul_apply, smul_eq_mul] at this
    refine this.trans ?_
    simp only [PhysicalFrame.withSpectators, Matrix.of_apply]
    split_ifs with hh
    · rfl
    · exact absurd (funext fun i => Fin.elim0 i) hh
  have hV : ∀ w y x, L.complexEmbedding (T w y x) = (ρβ.apply T'' w) y x := by
    intro w y x
    have := congrArg (fun M : Matrix ⟦.prod .ref (.word v)⟧ ⟦.prod (.prod .ref .ref) (.word u)⟧ ℂ => M y x)
      (congrFun hT w)
    simp only [Matrix.map_apply] at this
    rw [this, hred]
  have happly : ∀ w y x, (ρβ.apply T'' w) y x = ∑ zl : PF.Typed (PF.blockSort β), ρβ.count w zl.1 * T'' zl.1 y x := by
    intro w y x
    rw [LegReduction.apply_eq_typed ρβ T'' hoff'' w, Matrix.sum_apply]
    simp only [Matrix.smul_apply, smul_eq_mul]
  by_cases hs : ρβ.Sorted (PF.blockSort β)
  · obtain ⟨n', τ', pos, W, c', hinj, hz, hcount, hrW⟩ := top p n β ρβ hs
    right
    refine ⟨n', τ', pos, .comp F (topTensor v β τ' W), c' * c⁻¹, ?_, ?_⟩
    · simpa using Fintype.card_le_of_injective pos hinj
    have hW : PF.blockOpen (PF.top τ') * PF.B.read' W * ((PF.blockOpen β)ᴴ * PF.blockOpen β) =
        PF.blockOpen (PF.top τ') * PF.B.read' W := by
      have := congrArg (PF.blockOpen (PF.top τ') * ·) hrW
      simp only [← Matrix.mul_assoc, PF.blockOpen_coiso, Matrix.one_mul] at this
      simpa only [Matrix.mul_assoc] using this
    have hAB : PF.opening _ (PF.topAttach τ' v) * PF.B.read' (topTensor v β τ' W) *
        (PF.opening _ (PF.blockAttach β v))ᴴ *
        (PF.opening _ (PF.blockAttach β v) * PF.B.read' F * (PF.opening _ (PF.openedAttach u))ᴴ) =
        PF.opening _ (PF.topAttach τ' v) * PF.B.read' (.comp F (topTensor v β τ' W)) *
          (PF.opening _ (PF.openedAttach u))ᴴ := by
      calc _ = PF.opening _ (PF.topAttach τ' v) * PF.B.read' (topTensor v β τ' W) *
            ((PF.opening _ (PF.blockAttach β v))ᴴ * PF.opening _ (PF.blockAttach β v)) *
            PF.B.read' F * (PF.opening _ (PF.openedAttach u))ᴴ := by simp only [Matrix.mul_assoc]
        _ = PF.opening _ (PF.topAttach τ' v) * PF.B.read' (topTensor v β τ' W) * PF.B.read' F *
            (PF.opening _ (PF.openedAttach u))ᴴ := by rw [opening_topAttach_rooted v β τ' W hW]
        _ = _ := by
          rw [Matrix.mul_assoc (PF.opening _ (PF.topAttach τ' v)) (PF.B.read' (topTensor v β τ' W))]
          rfl
    funext w
    simp only [Pi.smul_apply, PhysicalFrame.openedReading, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs with hw
    · ext ⟨i, yv⟩ x
      have hleft : (PF.topLegs τ' v pos w hw).left = ⟨fun j => w (pos j), hw⟩ := by
        unfold PhysicalFrame.topLegs
        exact congrArg Prod.fst ((TypedLegs.appendEquiv PF.legSet _ _).apply_symm_apply _)
      rw [Matrix.map_apply, hV, Matrix.smul_apply, Matrix.of_apply, ← hAB, smul_eq_mul, Matrix.mul_apply, happly]
      have hA1 := opening_topTensor_apply v β τ' W ((i, yv), PF.topLegs τ' v pos w hw)
      simp only [hA1, hentry, hleft]
      rw [Fintype.sum_prod_type]
      simp only [sum_typed_blockAttach β v, appendEquiv_symm_left]
      rw [Fintype.sum_prod_type]
      simp only [mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [Finset.sum_comm]
      have hc' : ∀ (i' : R.Reg) (zl : PF.Typed (PF.blockSort β)),
          (if i = i' then ρβ.count w zl.1 else 0) =
            c' * (PF.blockOpen (PF.top τ') * PF.B.read' W * (PF.blockOpen β)ᴴ) (i, ⟨fun j => w (pos j), hw⟩) (i', zl) :=
        fun i' zl => hcount w hw i i' zl
      calc ∑ zl : PF.Typed (PF.blockSort β), ρβ.count w zl.1 * T'' zl.1 (i, yv) x
          = ∑ zl : PF.Typed (PF.blockSort β), ∑ i' : R.Reg,
              (if i = i' then ρβ.count w zl.1 else 0) * T'' zl.1 (i', yv) x := by
            refine Finset.sum_congr rfl fun zl _ => ?_
            rw [Finset.sum_eq_single i (fun b _ hb => by simp [Ne.symm hb]) (fun h => absurd (Finset.mem_univ i) h)]
            simp
        _ = c' * c⁻¹ * ∑ zl : PF.Typed (PF.blockSort β), ∑ i' : R.Reg,
              (PF.blockOpen (PF.top τ') * PF.B.read' W * (PF.blockOpen β)ᴴ) (i, ⟨fun j => w (pos j), hw⟩) (i', zl) *
                (c * T'' zl.1 (i', yv) x) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun zl _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i' _ => ?_
            rw [hc' i' zl]
            field_simp
    · ext y x
      rw [Matrix.map_apply, hV, happly]
      have : ∀ zl : PF.Typed (PF.blockSort β), ρβ.count w zl.1 = 0 := fun zl => hz w zl hw
      simp [this]
  · left
    funext w
    ext y x
    have : ∀ zl : PF.Typed (PF.blockSort β), ρβ.count w zl.1 = 0 :=
      LegReduction.count_eq_zero_of_not_sorted PF.legSet_disjoint hs w
    rw [Pi.zero_apply, Matrix.zero_apply, Matrix.map_apply, hV, happly]
    simp [this]

/-- **The opened maps physical at fixed leg values between two words lie on finitely many complex
rays** (Lemmas 13.19, 15.17 and 17.24): a pinned map is the value at the identity tuple of the map
with one leg for each leg value
(`PlanarHolds.reindex`), hence zero or a multiple of one of finitely many fixed readings at the top (`opened_reading`,
at most `q` legs) of a palette diagram between two physical words, and these lie on finitely many rays. -/
theorem rays_finite_opinHolds (C : PhysicalClosure PF laws CL) (top : TopWiring PF)
    (finite : ∀ (s t : Shape R.letters) (a : PF.Attach s) (b : PF.Attach t),
      (projectiveRay ℂ '' Set.range (PF.B.read' : Diagram PF.B.Gen (PF.physWord s a) (PF.physWord t b) → _)).Finite)
    {X : LegGens R q} (hX : PhysicalGens PF X) (u v : List (Fin R.letters)) :
    (projectiveRay ℂ '' (cplx '' {f : R.OMap u v | OPinHolds CL X f})).Finite := by
  classical
  let I := Σ n' : Fin (q + 1), (Fin n' → PF.LegSort) × (Fin n' → Fin q)
  let idq : Fin q → Fin q := fun i => i
  let Lk : (k : I) → Mat PF.B.dim (PF.physWord _ (PF.openedAttach u)) (PF.physWord _ (PF.topAttach k.2.1 v)) →ₗ[ℂ]
      R.OMapC u v := fun k => (LinearMap.proj idq).comp (PF.openedReading u v k.2.1 k.2.2)
  let U : I → Set (Submodule ℂ (R.OMapC u v)) := fun k =>
    Submodule.map (Lk k) '' (projectiveRay ℂ '' Set.range
      (PF.B.read' : Diagram PF.B.Gen (PF.physWord _ (PF.openedAttach u)) (PF.physWord _ (PF.topAttach k.2.1 v)) → _))
  have hU : ({⊥} ∪ ⋃ k, U k).Finite :=
    (Set.finite_singleton _).union (Set.finite_iUnion fun k =>
      (finite _ _ (PF.openedAttach u) (PF.topAttach k.2.1 v)).image _)
  refine hU.subset ?_
  rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
  rcases hf with rfl | ⟨c, m, T, x, hT, rfl⟩
  · left
    change projectiveRay ℂ ((0 : R.OMap u v).map L.complexEmbedding) = ⊥
    rw [Matrix.map_zero _ (map_zero _), projectiveRay_zero]
  have hT₁ : PlanarHolds R laws CL X (s := .prod (.prod .ref .ref) (.word u)) (t := .prod .ref (.word v))
      (fun w : Fin q → Fin q => T (w ∘ x)) := PlanarHolds.reindex T x hT
  have hcx : cplx (c • T x) =
      L.complexEmbedding c • (fun w : Fin q → Fin q => (T (w ∘ x)).map L.complexEmbedding) idq := by
    ext i j
    simp only [idq, cplx, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
    rfl
  rcases opened_reading C top hX hT₁ with h0 | ⟨n', τ', pos, G, c', hn', hG⟩
  · left
    change projectiveRay ℂ (cplx (c • T x)) = ⊥
    rw [hcx, h0, Pi.zero_apply, smul_zero, projectiveRay_zero]
  · change projectiveRay ℂ (cplx (c • T x)) ∈ _
    rw [hcx, hG]
    by_cases hc : L.complexEmbedding c * c' = 0
    · left
      rw [Pi.smul_apply, smul_smul, hc, zero_smul, projectiveRay_zero]
      rfl
    · right
      refine Set.mem_iUnion.mpr ⟨⟨⟨n', Nat.lt_succ_of_le hn'⟩, τ', pos⟩, ?_⟩
      refine ⟨projectiveRay ℂ (PF.B.read' G), ⟨_, ⟨G, rfl⟩, rfl⟩, ?_⟩
      rw [projectiveRay_map, Pi.smul_apply, smul_smul, projectiveRay_smul_nonzero ℂ _ hc]
      rfl

end SymPlGH.Evaluation.Odd.Record
