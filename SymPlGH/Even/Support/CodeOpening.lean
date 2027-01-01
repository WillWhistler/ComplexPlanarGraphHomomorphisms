module

public import SymPlGH.Even.Support.CodePoint
public import SymPlGH.Even.Support.LocalOpening
public import SymPlGH.Even.Record.ActionReaderCoaction
public import SymPlGH.Core.Physical.PhysicalRegularFrobenius
public import SymPlGH.Core.Physical.PhysicalRegularProductSupport
public import SymPlGH.Core.Physical.PhysicalRegularCoringRightActions
public import SymPlGH.Core.Physical.PhysicalRegularOrderedOpeningPassage
public import SymPlGH.Core.SuccessivePassageUnitarity

/-!
# The opening of letters read by a code

Lemma 13.19 (set `F(Y) = K_a ⊗ Y` with left multiplication and right action
`r_Y = (m_a ⊗ I)(I ⊗ c_Y⁻¹)`; a reader which is a natural dagger action of a code splits a strand into
orthogonal bimodule projections `Θ_i` summing to the identity), Theorem 42.2 (the **left atom
action** `λ_X(a)x=P_a x` gives the decomposition `F(X)=⊕_{i=1}^r X_i`, and the right action `ρ_X(x⊗e_a)=xP_a` gives
the same projections after passage).

On the regular frame `K` of a placed code, read in the orthonormal chart of the regular range:

* the left multiplications `L(k)` (`PlacedCode.leftK`) span the subspace `PlacedCode.leftSpan`;
* the right multiplications `R(h_(i,x))` by the images of the points `x` of the code at the slots `i`
  (`PlacedCode.rightK`) are, for each point, Hermitian orthogonal projections resolving the identity over the slots,
  and commute with every left multiplication (associativity).

`CodeLetters` collects, for letters `M_b`, the passages of the code through the letters (unitary magic arrays,
natural for the exchange of the code), with the native passage of the code word of the frame, and a reader of each
letter by the code: an orthogonal resolution `λ_b(x)` of the identity indexed by the points of the code, natural for
the passage (`PassReaderNatural`), whose action `Q M_b → M_b` is native.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Even.Support

open SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Decision.Spaces.Pair SymPlGH.Even.Record Matrix NativeObject
  Equiv
open scoped Matrix Kronecker BigOperators

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

/-- An operator on the second factor passes a unit inserted on the first factor. -/
theorem one_kron_mul_insertLeftUnit {X : Type} [Fintype X] [DecidableEq X] (M : Matrix X X ℂ)
    (a : Matrix X Unit ℂ) : ((1 : Matrix X X ℂ) ⊗ₖ M) * insertLeftUnit a = insertLeftUnit a * M := by
  ext ⟨x, y⟩ z
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [insertLeftUnit, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, id]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  ring

namespace PlacedCode

variable (Q : PlacedCode R)

/-- The tuple coordinates of the slots. -/
abbrev Tup := CodeWordIndex Q.C (Q.slots + 2)

/-- The product, regular unit and projection form a special dagger Frobenius structure. -/
theorem frobenius : SpecialDaggerFrobeniusMatrix Q.prod Q.regularUnit Q.proj :=
  physicalRegularProduct_specialDaggerFrobenius Q.S.exchange Q.square Q.braid Q.self Q.fix Q.natural Q.flip

/-- The projection absorbs the product on the left. -/
theorem proj_prod : Q.proj * Q.prod = Q.prod := by
  change Q.proj * (Q.proj * (physicalCableCopy (n := Q.slots) Q.S.exchange Q.square Q.braid)ᴴ) =
    Q.proj * (physicalCableCopy (n := Q.slots) Q.S.exchange Q.square Q.braid)ᴴ
  rw [← Matrix.mul_assoc, Q.proj_idem]

/-- The product absorbs the projections on the right. -/
theorem prod_proj : Q.prod * (Q.proj ⊗ₖ Q.proj) = Q.prod :=
  physicalRegularProduct_supported Q.S.exchange Q.square Q.braid Q.self Q.fix Q.natural

/-- The left multiplication by a vector of the tuple space. -/
abbrev leftMul (a : Matrix Q.Tup Unit ℂ) : Matrix Q.Tup Q.Tup ℂ := Q.prod * insertLeftUnit a

/-- **The left multiplication by an element of the frame** in the chart of the regular range. -/
def leftK (k : Matrix Q.regularFrame.X Unit ℂ) : Matrix Q.regularFrame.X Q.regularFrame.X ℂ :=
  (Q.frameIncl)ᴴ * Q.leftMul (Q.frameIncl * k) * Q.frameIncl

/-- **The left multiplications of the frame.** -/
def leftSpan : Submodule ℂ (Matrix Q.regularFrame.X Q.regularFrame.X ℂ) :=
  Submodule.span ℂ (Set.range Q.leftK)

/-- The left point maps lie in the left span. -/
theorem leftK_mem_leftSpan (k : Matrix Q.regularFrame.X Unit ℂ) : Q.leftK k ∈ Q.leftSpan :=
  Submodule.subset_span ⟨k, rfl⟩

/-- **The image of the point `x` of the code at the slot `i`**, `h_(i,x) = γ_i(e_x)`. -/
abbrev slotPt (x : Q.C) (i : Fin (Q.slots + 2)) : Matrix Q.Tup Unit ℂ :=
  physicalRegularSlotPoint (n := Q.slots) Q.S.exchange Q.square Q.braid Q.self Q.fix Q.natural
    (oneWireBasisPoint (fun _ => x)) i

/-- The right multiplication by the image of the point `x` at the slot `i`. -/
abbrev rightPt (x : Q.C) (i : Fin (Q.slots + 2)) : Matrix Q.Tup Q.Tup ℂ := Q.prod * insertRightUnit (Q.slotPt x i)

/-- The left multiplication by the image of the point `x` at the slot `i`. -/
abbrev leftPt (x : Q.C) (i : Fin (Q.slots + 2)) : Matrix Q.Tup Q.Tup ℂ := Q.prod * insertLeftUnit (Q.slotPt x i)

/-- For one point, the right multiplications by its images at the slots are Hermitian orthogonal projections
resolving the regular projection Lemma 13.19. -/
theorem rightPt_readers (x : Q.C) :
    (∀ i, (Q.rightPt x i)ᴴ = Q.rightPt x i) ∧
      (∀ i j, Q.rightPt x i * Q.rightPt x j = if i = j then Q.rightPt x i else 0) ∧
      ∑ i, Q.rightPt x i = Q.proj :=
  physicalRegularPoint_readers Q.S.exchange Q.square Q.braid Q.self Q.fix Q.natural Q.flip Q.full
    (oneWireBasisPoint (fun _ => x)) (oneWireBasisPoint_copyPoint _)

/-- The projection absorbs the right point map on the left. -/
theorem proj_rightPt (x : Q.C) (i : Fin (Q.slots + 2)) : Q.proj * Q.rightPt x i = Q.rightPt x i := by
  unfold rightPt
  rw [← Matrix.mul_assoc, Q.proj_prod]

/-- The projection absorbs the right point map on the right. -/
theorem rightPt_proj (x : Q.C) (i : Fin (Q.slots + 2)) : Q.rightPt x i * Q.proj = Q.rightPt x i := by
  have h := congrArg Matrix.conjTranspose (Q.proj_rightPt x i)
  rwa [Matrix.conjTranspose_mul, (Q.rightPt_readers x).1 i, Q.proj_herm] at h

/-- **The right multiplication by the image of a point at a slot** in the chart of the regular range. -/
def rightK (x : Q.C) (i : Fin (Q.slots + 2)) : Matrix Q.regularFrame.X Q.regularFrame.X ℂ :=
  (Q.frameIncl)ᴴ * Q.rightPt x i * Q.frameIncl

/-- The right point maps are hermitian. -/
theorem rightK_herm (x : Q.C) (i : Fin (Q.slots + 2)) : (Q.rightK x i)ᴴ = Q.rightK x i := by
  unfold rightK
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    (Q.rightPt_readers x).1 i]
  simp only [Matrix.mul_assoc]

/-- The right point maps at one point are orthogonal idempotents. -/
theorem rightK_mul (x : Q.C) (i j : Fin (Q.slots + 2)) :
    Q.rightK x i * Q.rightK x j = if i = j then Q.rightK x i else 0 := by
  unfold rightK
  have e : (Q.frameIncl)ᴴ * Q.rightPt x i * Q.frameIncl * ((Q.frameIncl)ᴴ * Q.rightPt x j * Q.frameIncl) =
      (Q.frameIncl)ᴴ * (Q.rightPt x i * Q.rightPt x j) * Q.frameIncl := by
    calc _ = (Q.frameIncl)ᴴ * Q.rightPt x i * (Q.frameIncl * (Q.frameIncl)ᴴ) * Q.rightPt x j * Q.frameIncl := by
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [Q.frameIncl_range, Matrix.mul_assoc _ Q.proj, Q.proj_rightPt]; simp only [Matrix.mul_assoc]
  rw [e, (Q.rightPt_readers x).2.1 i j]
  split_ifs
  · rfl
  · rw [Matrix.mul_zero, Matrix.zero_mul]

/-- The right point maps at one point sum to one. -/
theorem rightK_sum (x : Q.C) : ∑ i, Q.rightK x i = 1 := by
  unfold rightK
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, (Q.rightPt_readers x).2.2, ← Q.frameIncl_range, ← Matrix.mul_assoc,
    Q.frameIncl_iso, Matrix.one_mul, Q.frameIncl_iso]

/-- **The right multiplications by the point images commute with the left multiplications** (associativity). -/
theorem rightK_leftK (x : Q.C) (i : Fin (Q.slots + 2)) (k : Matrix Q.regularFrame.X Unit ℂ) :
    Q.rightK x i * Q.leftK k = Q.leftK k * Q.rightK x i := by
  have lin := regularLeftLinear_rightMultiplication Q.prod (Q.slotPt x i) Q.frobenius.assoc
  have hc : Q.rightPt x i * Q.leftMul (Q.frameIncl * k) = Q.leftMul (Q.frameIncl * k) * Q.rightPt x i := by
    unfold leftMul
    rw [← Matrix.mul_assoc, ← lin]
    change Q.prod * ((1 : Matrix Q.Tup Q.Tup ℂ) ⊗ₖ Q.rightPt x i) * insertLeftUnit (Q.frameIncl * k) =
      Q.prod * insertLeftUnit (Q.frameIncl * k) * Q.rightPt x i
    rw [Matrix.mul_assoc, Matrix.mul_assoc, one_kron_mul_insertLeftUnit]
  unfold rightK leftK
  calc (Q.frameIncl)ᴴ * Q.rightPt x i * Q.frameIncl * ((Q.frameIncl)ᴴ * Q.leftMul (Q.frameIncl * k) * Q.frameIncl)
      = (Q.frameIncl)ᴴ * (Q.rightPt x i * Q.proj) * Q.leftMul (Q.frameIncl * k) * Q.frameIncl := by
        rw [← Q.frameIncl_range]; simp only [Matrix.mul_assoc]
    _ = (Q.frameIncl)ᴴ * (Q.leftMul (Q.frameIncl * k) * Q.rightPt x i) * Q.frameIncl := by
        rw [Q.rightPt_proj, Matrix.mul_assoc _ (Q.rightPt x i), hc]
    _ = (Q.frameIncl)ᴴ * Q.leftMul (Q.frameIncl * k) * (Q.proj * Q.rightPt x i) * Q.frameIncl := by
        rw [Q.proj_rightPt]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [← Q.frameIncl_range]; simp only [Matrix.mul_assoc]

/-- The right point maps commute with the left span. -/
theorem rightK_comm_leftSpan (x : Q.C) (i : Fin (Q.slots + 2)) {ℓ : Matrix Q.regularFrame.X Q.regularFrame.X ℂ}
    (hℓ : ℓ ∈ Q.leftSpan) : Q.rightK x i * ℓ = ℓ * Q.rightK x i := by
  refine Submodule.span_induction (p := fun ℓ _ => Q.rightK x i * ℓ = ℓ * Q.rightK x i) ?_ ?_ ?_ ?_ hℓ
  · rintro _ ⟨k, rfl⟩; exact Q.rightK_leftK x i k
  · rw [Matrix.mul_zero, Matrix.zero_mul]
  · intro a b _ _ ha hb; rw [Matrix.mul_add, Matrix.add_mul, ha, hb]
  · intro c a _ ha; rw [Matrix.mul_smul, Matrix.smul_mul, ha]

/-- The frame inclusion is a native map. -/
theorem frameIncl_mem : Q.frameIncl ∈ Q.regularFrame.Hom (Q.codeObj (Q.slots + 2)) :=
  ofRange_incl_mem (Y := Q.codeObj (Q.slots + 2)) (ι := isoMat Q.proj) (iso := Q.frameIncl_iso)
    (proj := by rw [(isoMat_spec Q.proj_herm Q.proj_idem).2]; exact Q.regularProjection_mem)

/-- The adjoint frame inclusion is a native map. -/
theorem frameProj_mem : (Q.frameIncl)ᴴ ∈ (Q.codeObj (Q.slots + 2)).Hom Q.regularFrame :=
  ofRange_proj_mem (Y := Q.codeObj (Q.slots + 2)) (ι := isoMat Q.proj) (iso := Q.frameIncl_iso)
    (proj := by rw [(isoMat_spec Q.proj_herm Q.proj_idem).2]; exact Q.regularProjection_mem)

/-- The projection absorbs the frame inclusion. -/
theorem proj_frameIncl : Q.proj * Q.frameIncl = Q.frameIncl := by
  rw [← Q.frameIncl_range, Matrix.mul_assoc, Q.frameIncl_iso, Matrix.mul_one]

/-- The adjoint frame inclusion absorbs the projection. -/
theorem frameInclAdj_proj : (Q.frameIncl)ᴴ * Q.proj = (Q.frameIncl)ᴴ := by
  have h := congrArg Matrix.conjTranspose (Q.proj_frameIncl)
  rwa [Matrix.conjTranspose_mul, Q.proj_herm] at h

/-- The product absorbs the projection on its left factor. -/
theorem prod_proj_left : Q.prod * (Q.proj ⊗ₖ (1 : Matrix Q.Tup Q.Tup ℂ)) = Q.prod := by
  calc Q.prod * (Q.proj ⊗ₖ (1 : Matrix Q.Tup Q.Tup ℂ)) =
      Q.prod * (Q.proj ⊗ₖ Q.proj) * (Q.proj ⊗ₖ (1 : Matrix Q.Tup Q.Tup ℂ)) := by rw [Q.prod_proj]
    _ = Q.prod * (Q.proj ⊗ₖ Q.proj) := by
        rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Q.proj_idem, Matrix.mul_one]
    _ = Q.prod := Q.prod_proj

/-- The left multiplication only reads the regular part of its factor. -/
theorem leftMul_proj (a : Matrix Q.Tup Unit ℂ) : Q.leftMul (Q.proj * a) = Q.leftMul a := by
  unfold leftMul
  have e : insertLeftUnit (Q.proj * a) = (Q.proj ⊗ₖ (1 : Matrix Q.Tup Q.Tup ℂ)) * insertLeftUnit a := by
    unfold insertLeftUnit
    ext ⟨x, y⟩ z
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.mul_apply, id, Matrix.one_apply]
    simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    by_cases h : y = z <;> simp [h]
  rw [e, ← Matrix.mul_assoc, Q.prod_proj_left]

/-- The left multiplication by a basis tuple, in the chart of the regular range. -/
theorem leftK_basis (u : Matrix Q.Tup Unit ℂ) :
    Q.leftK ((Q.frameIncl)ᴴ * u) = (Q.frameIncl)ᴴ * Q.leftMul u * Q.frameIncl := by
  show (Q.frameIncl)ᴴ * Q.leftMul (Q.frameIncl * ((Q.frameIncl)ᴴ * u)) * Q.frameIncl = _
  rw [← Matrix.mul_assoc Q.frameIncl, Q.frameIncl_range, Q.leftMul_proj]

end PlacedCode

/-- **The action of a reader**: the map `Q M → M`, `e_x ⊗ y ↦ λ(x) y`. -/
def readerAction {C Y : Type} (ρ : C → Matrix Y Y ℂ) : Matrix Y (CodeWordIndex C 1 × Y) ℂ :=
  Matrix.of fun y' p => ρ (p.1 0) y' p.2

/-- **The passages of a code through letters, with readers** (Lemma 13.19); Lemma 13.23: for
every letter a unitary magic passage of the code, natural for its exchange, whose passage of the whole code word of
the frame is native, and a reader of the letter by the code natural for the passage, with native action. -/
structure CodeLetters (Q : PlacedCode R) {β : Type} (M : β → NativeObject R) where
  pass : ∀ b, Matrix ((M b).X × Q.C) (Q.C × (M b).X) ℂ
  blocks : ∀ b, CheckerboardBlockProjections (pass b)
  exchange : ∀ b, MatrixPassNatural (orderedCablePassage (pass b) 2) (orderedCablePassage (pass b) 2) Q.S.exchange
  cable_mem : ∀ b, orderedCablePassage (pass b) (Q.slots + 2) ∈
    ((Q.codeObj (Q.slots + 2)).tensor (M b)).Hom ((M b).tensor (Q.codeObj (Q.slots + 2)))
  /-- The reader of the letter: the action of the point `x` of the code. -/
  reader : ∀ b, Q.C → Matrix (M b).X (M b).X ℂ
  reader_herm : ∀ b x, (reader b x)ᴴ = reader b x
  reader_orth : ∀ b x x', reader b x * reader b x' = if x = x' then reader b x else 0
  reader_sum : ∀ b, ∑ x, reader b x = 1
  /-- The reader is natural for the passage of the code (`Reader.natural` for the code alone). -/
  reader_natural : ∀ b, PassReaderNatural (pass b) Q.S.exchangePassage (reader b)
  /-- The action of the reader is native. -/
  action_mem : ∀ b, readerAction (reader b) ∈ ((Q.codeObj 1).tensor (M b)).Hom (M b)

namespace CodeLetters

variable {Q : PlacedCode R} {β : Type} {M : β → NativeObject R} (L : CodeLetters Q M)

/-- The pass of a letter is an isometry. -/
theorem source (b : β) : (L.pass b)ᴴ * L.pass b = 1 := (L.blocks b).unitary.1

/-- The pass of a letter is a coisometry. -/
theorem target (b : β) : L.pass b * (L.pass b)ᴴ = 1 := (L.blocks b).unitary.2

/-- The pass of a letter is natural for the interleaved copy. -/
theorem copy (b : β) : MatrixPassNatural (orderedCablePassage (L.pass b) 1) (orderedCablePassage (L.pass b) 2)
    (interleavedCableCopy (C := Q.C) 1) :=
  (L.blocks b).ordered_copy_squares.1

/-- The passage of the whole code word of the frame through the letter. -/
abbrev cable (b : β) : Matrix ((M b).X × Q.Tup) (Q.Tup × (M b).X) ℂ := orderedCablePassage (L.pass b) (Q.slots + 2)

/-- The cable of a letter is unitary. -/
theorem cable_unitary (b : β) : (L.cable b)ᴴ * L.cable b = 1 ∧ L.cable b * (L.cable b)ᴴ = 1 :=
  orderedCablePassage_unitary (L.pass b) (L.source b) (L.target b) (Q.slots + 2)

/-- The passage preserves the regular range. -/
theorem cable_support (b : β) : MatrixPassNatural (L.cable b) (L.cable b) Q.proj :=
  physicalDistinctTupleProjection_generatorPassNatural Q.S.exchange Q.square Q.braid Q.self Q.fix Q.natural
    (L.pass b) (L.copy b)
    ((L.copy b).adjoint (orderedCablePassage_unitary (L.pass b) (L.source b) (L.target b) 1).2
      (orderedCablePassage_unitary (L.pass b) (L.source b) (L.target b) 2).1) (L.exchange b)

/-- The passage is natural for the cable COPY. -/
theorem cable_copy (b : β) : MatrixPassNatural (L.cable b) (successiveCablePassage (L.cable b) (L.cable b))
    (physicalCableCopy (n := Q.slots) Q.S.exchange Q.square Q.braid) :=
  physicalCableCopy_orderedPassNatural Q.S.exchange Q.square Q.braid (L.pass b) (L.copy b)
    (fun i => (L.exchange b).localize_adjacent_wire_ports (L.pass b) Q.S.exchange i)

end CodeLetters

end SymPlGH.Even.Support
