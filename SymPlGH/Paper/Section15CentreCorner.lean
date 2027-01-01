module

public import SymPlGH.Paper.Section15CentreWireRelations
public import SymPlGH.Paper.Section15NumberedLetters
public import SymPlGH.Paper.Section15CornerBelow

@[expose] public section

attribute [local simp] Function.swap

/-!
# The corner of the numbered centre-refined reference (Lemma 15.17(b), step 15.p.4)

The refined cut is opened at a corner of the centre-refined reference that passes the two fine strands, lies under
the image of the corner of the fine cut and under the numbering projection, and is minimal among the projections
passing the strands.

* `conj_intertwines'`, `frobRight_numbered`, `openedRight_numbered`: the left multiplications, the right
  multiplications and the opened right actions of a reference read in numbered coordinates are those of the
  reference, conjugated by the numbering;
* `PassingProj.numbered`: a projection passing a family of letters passes the numbered letters once conjugated;
* `CentreCornerRelations W`: the equality elements are central and pass the strands, the image of the corner of the
  fine cut passes the strands, and under the trace it is independent of the equality elements;
* `CentreCornerRelations.numbering_mul_chainCorner_ne_zero`: the numbering projection does not vanish under the
  image of the old corner;
* `CentreCornerRelations.exists_corner`: **the corner of the numbered centre-refined reference**: a corner `V'` of
  positive dimension, passing the numbered strand letters, under the numbered image of the old corner and the
  numbered numbering projection, minimal among the projections passing the strand letters.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Fine SymPlGH.Decision.Spaces.Pair
  SymPlGH.Even.Record
open scoped Kronecker ComplexOrder

section Conj

variable {X X₂ : Type} [Fintype X] [DecidableEq X] [Fintype X₂] [DecidableEq X₂]
  (ι : Matrix X X₂ ℂ) (hι : ι * ιᴴ = 1) (m : Matrix X (X × X) ℂ)

include hι in
/-- **Conjugating by a coisometry keeps the left multiplications**: if `T m = m (T ⊗ 1)` then
`(ιᴴ T ι) m₂ = m₂ ((ιᴴ T ι) ⊗ 1)` for `m₂ = ιᴴ m (ι ⊗ ι)`. -/
theorem conj_intertwines' {T : Matrix X X ℂ} (hT : T * m = m * (T ⊗ₖ (1 : Matrix X X ℂ))) :
    ιᴴ * T * ι * (ιᴴ * m * (ι ⊗ₖ ι)) = ιᴴ * m * (ι ⊗ₖ ι) * ((ιᴴ * T * ι) ⊗ₖ (1 : Matrix X₂ X₂ ℂ)) := by
  calc ιᴴ * T * ι * (ιᴴ * m * (ι ⊗ₖ ι)) = ιᴴ * T * (ι * ιᴴ) * m * (ι ⊗ₖ ι) := by simp only [Matrix.mul_assoc]
    _ = ιᴴ * (T * m) * (ι ⊗ₖ ι) := by rw [hι, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = ιᴴ * m * ((T ⊗ₖ (1 : Matrix X X ℂ)) * (ι ⊗ₖ ι)) := by rw [hT]; simp only [Matrix.mul_assoc]
    _ = ιᴴ * m * ((ι ⊗ₖ ι) * ((ιᴴ * T * ι) ⊗ₖ (1 : Matrix X₂ X₂ ℂ))) := by
        rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
          ← Matrix.mul_assoc, ← Matrix.mul_assoc, hι, Matrix.one_mul]
    _ = _ := by simp only [Matrix.mul_assoc]

include hι in
/-- **Right multiplications read through a coisometry.** -/
theorem frobRight_numbered (b : Matrix X Unit ℂ) :
    frobRight (ιᴴ * m * (ι ⊗ₖ ι)) (ιᴴ * b) = ιᴴ * frobRight m b * ι := by
  rw [frobRight_eq_mul_insertRightUnit, frobRight_eq_mul_insertRightUnit, Matrix.mul_assoc,
    CodeFamily.kron_self_mul_insertRightUnit, ← Matrix.mul_assoc ι, hι, Matrix.one_mul]
  simp only [Matrix.mul_assoc]

end Conj

section Numbered

variable {X : Type} [Fintype X] [DecidableEq X] {k' : ℕ} {ι : Matrix X (Fin k') ℂ}
  (iso : ιᴴ * ι = 1) (iso' : ι * ιᴴ = 1) {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
  {Y : Type} [Fintype Y] [DecidableEq Y]

include iso iso' in
/-- **The opened right action of the numbered reference** on a numbered passage is the conjugated one. -/
theorem openedRight_numbered (c : Matrix (Y × X) (X × Y) ℂ) (T : Matrix X X ℂ) :
    openedRight (numberedMul ι m) (numberedUnit ι η) (numberedPass ι c) (ιᴴ * T * ι) =
      (ιᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * openedRight m η c T * (ι ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  unfold openedRight
  have hb : ιᴴ * T * ι * numberedUnit ι η = ιᴴ * (T * η) := by
    unfold numberedUnit
    rw [Matrix.mul_assoc (ιᴴ * T) ι, ← Matrix.mul_assoc ι, iso', Matrix.one_mul, Matrix.mul_assoc]
  rw [hb, numberedMul, frobRight_numbered ι iso' m, numberedPass_adjoint, wireConj_eq, numberedPass]
  have e1 : ((1 : Matrix Y Y ℂ) ⊗ₖ ι) * ((1 : Matrix Y Y ℂ) ⊗ₖ (ιᴴ * frobRight m (T * η) * ι)) *
      ((1 : Matrix Y Y ℂ) ⊗ₖ ιᴴ) = (1 : Matrix Y Y ℂ) ⊗ₖ frobRight m (T * η) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, iso', Matrix.one_mul, Matrix.mul_assoc, iso', Matrix.mul_one]
  calc (ιᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * cᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ ι) *
        ((1 : Matrix Y Y ℂ) ⊗ₖ (ιᴴ * frobRight m (T * η) * ι)) * (((1 : Matrix Y Y ℂ) ⊗ₖ ιᴴ) * c *
          (ι ⊗ₖ (1 : Matrix Y Y ℂ)))
      = (ιᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * cᴴ * (((1 : Matrix Y Y ℂ) ⊗ₖ ι) *
          ((1 : Matrix Y Y ℂ) ⊗ₖ (ιᴴ * frobRight m (T * η) * ι)) * ((1 : Matrix Y Y ℂ) ⊗ₖ ιᴴ)) * c *
            (ι ⊗ₖ (1 : Matrix Y Y ℂ)) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [e1]; simp only [Matrix.mul_assoc]

include iso iso' in
/-- A projection passing a letter passes the numbered letter once conjugated. -/
theorem passesCarrier_numbered {c : Matrix (Y × X) (X × Y) ℂ} {p : Matrix X X ℂ} (h : PassesCarrier m η c p) :
    PassesCarrier (numberedMul ι m) (numberedUnit ι η) (numberedPass ι c) (ιᴴ * p * ι) := by
  unfold PassesCarrier at h ⊢
  rw [openedRight_numbered iso iso', h, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one]

variable {laws : SpecialDaggerFrobeniusMatrix m η 1}
  {J : Type} {Yj : J → Type} [∀ j, Fintype (Yj j)] [∀ j, DecidableEq (Yj j)] {c : ∀ j, Matrix (Yj j × X) (X × Yj j) ℂ}

include iso iso' in
theorem numbered_mem_regularAlg {T : Matrix X X ℂ} (hT : T ∈ regularAlg m laws) :
    ιᴴ * T * ι ∈ regularAlg (numberedMul ι m) (numberedMul_laws iso iso' laws) :=
  conj_intertwines' ι iso' m hT

include iso iso' in
theorem regularAlg_of_numbered {T : Matrix (Fin k') (Fin k') ℂ}
    (hT : T ∈ regularAlg (numberedMul ι m) (numberedMul_laws iso iso' laws)) : ι * T * ιᴴ ∈ regularAlg m laws := by
  have hm : ιᴴᴴ * numberedMul ι m * (ιᴴ ⊗ₖ ιᴴ) = m := by
    unfold numberedMul
    rw [conjTranspose_conjTranspose]
    calc ι * (ιᴴ * m * (ι ⊗ₖ ι)) * (ιᴴ ⊗ₖ ιᴴ) = (ι * ιᴴ) * m * ((ι ⊗ₖ ι) * (ιᴴ ⊗ₖ ιᴴ)) := by
          simp only [Matrix.mul_assoc]
      _ = m := by rw [← Matrix.mul_kronecker_mul, iso', one_kronecker_one, Matrix.one_mul, Matrix.mul_one]
  have h := conj_intertwines' ιᴴ (by rw [conjTranspose_conjTranspose, iso]) (numberedMul ι m) hT
  rw [hm, conjTranspose_conjTranspose] at h
  exact h

include iso iso' in
/-- **A passing projection of the reference is a passing projection of the numbered reference**, for the numbered
letters, once conjugated by the numbering. -/
theorem PassingProj.numbered {p : Matrix X X ℂ} (hp : PassingProj m η laws c p) :
    PassingProj (numberedMul ι m) (numberedUnit ι η) (numberedMul_laws iso iso' laws)
      (fun j => numberedPass ι (c j)) (ιᴴ * p * ι) where
  mem := numbered_mem_regularAlg iso iso' hp.mem
  idem := by
    calc ιᴴ * p * ι * (ιᴴ * p * ι) = ιᴴ * p * (ι * ιᴴ) * p * ι := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [iso', Matrix.mul_one, Matrix.mul_assoc ιᴴ p p, hp.idem]
  adj := by rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hp.adj, Matrix.mul_assoc]
  central T hT := by
    have hS := regularAlg_of_numbered (laws := laws) iso iso' hT
    have hT' : T = ιᴴ * (ι * T * ιᴴ) * ι := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, iso, Matrix.one_mul, Matrix.mul_assoc, iso, Matrix.mul_one]
    obtain ⟨S, hSm, rfl⟩ : ∃ S ∈ regularAlg m laws, T = ιᴴ * S * ι := ⟨_, hS, hT'⟩
    have hc := hp.central S hSm
    calc ιᴴ * p * ι * (ιᴴ * S * ι) = ιᴴ * p * (ι * ιᴴ) * S * ι := by simp only [Matrix.mul_assoc]
      _ = ιᴴ * (p * S) * ι := by rw [iso', Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = ιᴴ * (S * p) * ι := by rw [hc]
      _ = ιᴴ * S * (ι * ιᴴ) * p * ι := by rw [iso', Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = ιᴴ * S * ι * (ιᴴ * p * ι) := by simp only [Matrix.mul_assoc]
  pass j := passesCarrier_numbered iso iso' (hp.pass j)

end Numbered

/-! ### The relations of the corner at the tower -/

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}
  {d : FineCodeData X CR CL} {c : SymPlGH.Evaluation.Odd.Fine.FineCut d} (W : FineCentreWire c)

/-- The image of the corner of the fine cut in the centre-refined reference, as a left multiplication. -/
abbrev chainCorner : Matrix W.centreRef.X W.centreRef.X ℂ :=
  frobeniusLeftAction W.centreRef.m
    (W.centreRef.chain.K * (show Matrix W.towerData.X₀ Unit ℂ from c.V * c.Vᴴ * c.R.unitCol))

/-- **The relations of the corner at the tower**: the equality elements are central and pass the strands, the image
of the corner of the fine cut passes the strands, and under the trace it is independent of the equality
elements. -/
structure CentreCornerRelations where
  equal_central : ∀ i j, ∀ T ∈ regularAlg W.centreRef.m W.centreRef.laws,
    frobeniusLeftAction W.centreRef.m (W.equalElt i j) * T = T * frobeniusLeftAction W.centreRef.m (W.equalElt i j)
  equal_pass : ∀ i j (p : Bool), PassesCarrier W.centreRef.m W.centreRef.η (W.centreRef.c (some p))
    (frobeniusLeftAction W.centreRef.m (W.equalElt i j))
  chainCorner_passing : PassingProj W.centreRef.m W.centreRef.η W.centreRef.laws (fun p : Bool => W.centreRef.c (some p))
    (chainCorner W)
  chainCorner_trace : ∀ y ∈ Algebra.adjoin ℂ {x | ∃ a b, x = towerEqual W a b},
    ((chainCorner W ⊗ₖ (1 : Matrix W.host.Y W.host.Y ℂ)) * y).trace =
      ((chainCorner W).trace / (Fintype.card W.centreRef.X : ℂ)) * y.trace

section PassingGeneric

variable {Xg : Type} [Fintype Xg] [DecidableEq Xg] {m : Matrix Xg (Xg × Xg) ℂ} {η : Matrix Xg Unit ℂ}
  {laws : SpecialDaggerFrobeniusMatrix m η 1}
  {J : Type} {Yj : J → Type} [∀ j, Fintype (Yj j)] [∀ j, DecidableEq (Yj j)] {cj : ∀ j, Matrix (Yj j × Xg) (Xg × Yj j) ℂ}

/-- **The complement of a passing projection passes.** -/
theorem PassingProj.one_sub (cu : ∀ j, (cj j)ᴴ * cj j = 1) {e : Matrix Xg Xg ℂ} (he : PassingProj m η laws cj e) :
    PassingProj m η laws cj (1 - e) where
  mem := Subalgebra.sub_mem _ (Subalgebra.one_mem _) he.mem
  idem := by rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, he.idem, Matrix.one_mul, Matrix.mul_one,
    Matrix.one_mul]; abel
  adj := by rw [conjTranspose_sub, conjTranspose_one, he.adj]
  central T hT := by rw [Matrix.sub_mul, Matrix.mul_sub, he.central T hT, Matrix.one_mul, Matrix.mul_one]
  pass j := by
    unfold PassesCarrier
    have h1 := openedRight_add (m := m) (η := η) (cj j) (1 - e) e
    rw [sub_add_cancel, openedRight_one laws (cu j), he.pass j] at h1
    rw [eq_sub_of_add_eq h1.symm]
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.sub_apply, Matrix.one_apply, Prod.mk.injEq]
    split_ifs <;> simp_all

/-- **A product of passing projections in a list passes.** -/
theorem PassingProj.list_prod (cu' : ∀ j, cj j * (cj j)ᴴ = 1) (l : List (Matrix Xg Xg ℂ))
    (hl : ∀ e ∈ l, PassingProj m η laws cj e) (cu : ∀ j, (cj j)ᴴ * cj j = 1) :
    PassingProj m η laws cj l.prod := by
  induction l with
  | nil => exact passingProj_one cu
  | cons e l ih =>
    rw [List.prod_cons]
    exact (hl e (List.mem_cons_self ..)).mul cu' (ih fun e' he' => hl e' (List.mem_cons_of_mem _ he'))

end PassingGeneric

/-- Kronecker product with the identity of a nonempty type is injective. -/
theorem kron_one_injective {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Nonempty β]
    {A B : Matrix α α ℂ} (h : A ⊗ₖ (1 : Matrix β β ℂ) = B ⊗ₖ (1 : Matrix β β ℂ)) : A = B := by
  ext i j
  obtain ⟨b⟩ := ‹Nonempty β›
  have := congrFun (congrFun h (i, b)) (j, b)
  simpa [Matrix.kroneckerMap_apply] using this

namespace CentreCornerRelations

variable {W}

section
variable [Nonempty W.host.Y] (Rl : CentreWireRelations W) (Kr : CentreCornerRelations W)
include Rl Kr

/-- The left multiplications by the equality elements are passing projections of the tower. -/
theorem equal_passing (i j : Fin W.z) :
    PassingProj W.centreRef.m W.centreRef.η W.centreRef.laws (fun p : Bool => W.centreRef.c (some p))
      (frobeniusLeftAction W.centreRef.m (W.equalElt i j)) where
  mem := frobeniusLeftAction_intertwines W.centreRef.m _ W.centreRef.laws.assoc
  idem := by
    apply kron_one_injective (β := W.host.Y)
    have h := Rl.e_idem i j
    rw [Rl.eL_eq, towerEqual, ← Matrix.mul_kronecker_mul, Matrix.one_mul] at h
    exact h
  adj := by
    apply kron_one_injective (β := W.host.Y)
    have h := Rl.e_adj i j
    rw [Rl.eL_eq, towerEqual, conjTranspose_kronecker, conjTranspose_one] at h
    exact h
  central T hT := Kr.equal_central i j T hT
  pass p := Kr.equal_pass i j p

/-- **The numbering projection of the tower is a passing projection.** -/
theorem numbering_passing :
    PassingProj W.centreRef.m W.centreRef.η W.centreRef.laws (fun p : Bool => W.centreRef.c (some p))
      W.numbering := by
  rw [FineCentreWire.numbering_eq]
  refine PassingProj.list_prod (fun p => W.centreRef.cu' (some p)) _ ?_ (fun p => W.centreRef.cu (some p))
  intro e he
  obtain ⟨ij, -, rfl⟩ := List.mem_map.mp he
  exact PassingProj.one_sub (fun p => W.centreRef.cu (some p)) (equal_passing Rl Kr ij.1 ij.2)

omit Rl Kr in
/-- A self-adjoint idempotent matrix with zero trace is zero. -/
theorem _root_.SymPlGH.Paper.Section15.proj_eq_zero_of_trace {α : Type} [Fintype α] [DecidableEq α]
    {P : Matrix α α ℂ} (hP : P * P = P) (hA : Pᴴ = P) (h0 : P.trace = 0) : P = 0 := by
  rw [← Matrix.trace_conjTranspose_mul_self_eq_zero_iff, hA, hP]
  exact h0

end

section Corner
variable [Nonempty W.host.Y] [Nonempty W.centreRef.X] (Rl : CentreWireRelations W) (Kr : CentreCornerRelations W)
include Rl Kr

/-- The numbering projection beside the host lies in the algebra of the equality elements. -/
theorem numberingMat_mem_adjoin :
    Rl.numberingMat ∈ Algebra.adjoin ℂ {x | ∃ a b, x = towerEqual W a b} := by
  have h := Rl.val_mem_of_subHA (Rl.toNumbering.numbering_memH le_rfl)
  have e : {x | ∃ a b : Fin W.z, x = Rl.eL a b} = {x | ∃ a b, x = towerEqual W a b} := by
    ext x; simp only [Set.mem_ofPred_eq, Rl.eL_eq]
  rw [e] at h
  exact h

/-- The trace of the numbering projection beside the host is not zero. -/
theorem trace_numberingMat_ne_zero : Rl.numberingMat.trace ≠ 0 := by
  have h := Rl.toNumbering.trace_numbering (k := W.z) le_rfl
  have h1 : Rl.toNumbering.τ 1 = (Fintype.card (W.centreRef.X × W.host.Y) : ℂ) := by
    change (1 : Matrix (W.centreRef.X × W.host.Y) (W.centreRef.X × W.host.Y) ℂ).trace = _
    rw [Matrix.trace_one]
  change Rl.toNumbering.τ (Rl.toNumbering.numbering W.z) ≠ 0
  rw [h, h1]
  refine mul_ne_zero ?_ (by exact_mod_cast Fintype.card_ne_zero)
  rw [Finset.prod_ne_zero_iff]
  intro j hj hzero
  have hr : (W.z : ℂ) ≠ 0 := by exact_mod_cast W.z_pos.ne'
  have hj' : (j : ℂ) = W.z := by
    field_simp at hzero
    linear_combination -hzero
  have : j = W.z := by exact_mod_cast hj'
  have := Finset.mem_range.mp hj
  omega

omit Rl in
/-- **The image of the corner of the fine cut is not zero.** -/
theorem chainCorner_ne_zero : chainCorner W ≠ 0 := by
  intro h0
  set a : Matrix W.towerData.X₀ Unit ℂ := c.V * c.Vᴴ * c.R.unitCol with ha
  have hKa : W.centreRef.chain.K * a = 0 := by
    have e := leftAction_unit W.centreRef.laws (W.centreRef.chain.K * a)
    rw [← e]
    change chainCorner W * W.centreRef.η = 0
    rw [h0, Matrix.zero_mul]
  have ha0 : a = 0 := by
    have e : W.centreRef.chain.Kᴴ * (W.centreRef.chain.K * a) = W.centreRef.chain.c • a := by
      rw [← Matrix.mul_assoc, W.centreRef.chain.iso, Matrix.smul_mul, Matrix.one_mul]
    rw [hKa, Matrix.mul_zero] at e
    exact (smul_eq_zero.mp e.symm).resolve_left W.centreRef.chain.c_ne
  have hV0 : c.V * c.Vᴴ = 0 := by
    have e := IntertwinesRightProduct.eq_leftAction c.R.specialDaggerFrobenius.leftUnit (Matrix.mul_one _) c.hp
    change c.V * c.Vᴴ = frobeniusLeftAction (fineRefMul c) a at e
    rw [e, ha0]
    show frobeniusLeftAction (fineRefMul c) (0 : Matrix (Fin c.k) Unit ℂ) = 0
    unfold frobeniusLeftAction insertLeftUnit
    rw [Matrix.zero_kronecker]
    simp
  have hr : 0 < c.r := by
    have := c.hk
    rwa [cornerRefFrobenius_k (laws := c.R.specialDaggerFrobenius) (hp := c.hp)] at this
  have e1 : c.Vᴴ * (c.V * c.Vᴴ) * c.V = 1 := by
    rw [← Matrix.mul_assoc, c.hV.iso, Matrix.one_mul, c.hV.iso]
  rw [hV0, Matrix.mul_zero, Matrix.zero_mul] at e1
  have := congrFun (congrFun e1 ⟨0, hr⟩) ⟨0, hr⟩
  simp at this

/-- **The numbering projection does not vanish under the image of the old corner.** -/
theorem numbering_mul_chainCorner_ne_zero : W.numbering * chainCorner W ≠ 0 := by
  intro h0
  have hcomm : chainCorner W * W.numbering = W.numbering * chainCorner W :=
    ((numbering_passing Rl Kr).central _ Kr.chainCorner_passing.mem).symm
  have ht := Kr.chainCorner_trace _ (numberingMat_mem_adjoin Rl Kr)
  rw [← CentreWireRelations.numbering_kron Rl, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hcomm, h0,
    Matrix.zero_kronecker, Matrix.trace_zero, CentreWireRelations.numbering_kron Rl] at ht
  have hρ : (chainCorner W).trace ≠ 0 := fun h =>
    chainCorner_ne_zero Kr (proj_eq_zero_of_trace Kr.chainCorner_passing.idem Kr.chainCorner_passing.adj h)
  have hX : (Fintype.card W.centreRef.X : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  exact mul_ne_zero (div_ne_zero hρ hX) (trace_numberingMat_ne_zero Rl Kr) ht.symm

/-- **The corner of the numbered centre-refined reference** (Lemma 15.17(b), step 15.p.4): a corner `V'` of the
centre-refined reference in numbered coordinates, of positive dimension, under the image of the corner of the fine
cut and under the numbering projection, whose projection passes the two numbered strand letters and is minimal
among the projections passing them. -/
theorem exists_corner :
    ∃ (r' : ℕ) (V' : Matrix (Fin W.refDim) (Fin r') ℂ) (hV' : CornerData (regularAlg W.refMul W.centreChain.laws) V')
      (_ : V' * V'ᴴ ∈ regularAlg W.refMul W.centreChain.laws),
      0 < (cornerRefFrobenius hV').k ∧
      V' * V'ᴴ * (W.refNumberingᴴ * chainCorner W * W.refNumbering) = V' * V'ᴴ ∧
      V' * V'ᴴ * (W.refNumberingᴴ * W.numbering * W.refNumbering) = V' * V'ᴴ ∧
      PassingProj W.refMul W.refUnit W.centreChain.laws
        (fun p : Bool => numberedPass W.refNumbering (W.centreRef.c (some p))) (V' * V'ᴴ) ∧
      ∀ z, PassingProj W.refMul W.refUnit W.centreChain.laws
        (fun p : Bool => numberedPass W.refNumbering (W.centreRef.c (some p))) z →
        z * (V' * V'ᴴ) = V' * V'ᴴ ∨ z * (V' * V'ᴴ) = 0 := by
  have iso := finNumbering_iso (X := W.centreRef.X)
  have iso' := finNumbering_iso' (X := W.centreRef.X)
  have h1 := PassingProj.numbered iso iso' Kr.chainCorner_passing
  have h2 := PassingProj.numbered iso iso' (numbering_passing Rl Kr)
  refine exists_cornerBelow_two (fun p => numberedPass_unitary' iso iso' (W.centreRef.cu' (some p))) h1 h2 ?_
  intro h0
  apply numbering_mul_chainCorner_ne_zero Rl Kr
  have hcomm : chainCorner W * W.numbering = W.numbering * chainCorner W :=
    ((numbering_passing Rl Kr).central _ Kr.chainCorner_passing.mem).symm
  have e : W.refNumbering * (W.refNumberingᴴ * chainCorner W * W.refNumbering *
      (W.refNumberingᴴ * W.numbering * W.refNumbering)) * W.refNumberingᴴ = chainCorner W * W.numbering := by
    calc W.refNumbering * (W.refNumberingᴴ * chainCorner W * W.refNumbering *
          (W.refNumberingᴴ * W.numbering * W.refNumbering)) * W.refNumberingᴴ
        = (W.refNumbering * W.refNumberingᴴ) * chainCorner W * (W.refNumbering * W.refNumberingᴴ) * W.numbering *
          (W.refNumbering * W.refNumberingᴴ) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [iso', Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]
  rw [← hcomm, ← e, h0, Matrix.mul_zero, Matrix.zero_mul]

end Corner

end CentreCornerRelations

end SymPlGH.Paper.Section15
