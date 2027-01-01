module

public import SymPlGH.Even.Direct.Route.RouteNames
public import SymPlGH.Even.Direct.CodeAtomAlgebraic
public import SymPlGH.Core.AlgebraicMatrixEntries
public import SymPlGH.Core.SubfieldMatrixEntries

@[expose] public section

attribute [local simp] Function.swap

/-!
# The carriers and readers of the names of the route datum are algebraic

Theorem 14.1 (the letter coordinates of the table), Lemma 13.23 and Sections 14 and 15.

The datum of the route lives over an exact field, so the carriers and the readers of its names have algebraic entries.
A name is a carrier moved to the coordinates of its letter by `V = Jᴴ K`, with `J` the coordinates of the letter,
algebraic by the table (`letterJ_algebraic`), and `K` the chart of the packet of its key.

* A current, a pad or a field current: `K = pin K'`, `K'` the carried atom chart of a representative of the current,
  which need not be algebraic. The compression `V (K'ᴴ A K') Vᴴ` is `Jᴴ (pin A pinᴴ) J` (`compress_conj`). The passages
  are such compressions of the probe cables of the codes (`NativeProbePlacement.matrixPassage_algebraic`), and the
  diagonal units of the atom reader are compressions of the left actions of the atoms (`carriedAtomProbeChart_atom`).
* The carrier `W` of a tag: the chart is the phased class chart, algebraic, and its passages are code passages read
  with algebraic charts (`CodeLetterRead.operator_algebraic`).
* The rails and the host: the probe passages in their own coordinates.

* `keyNameCarriers_algebraic`, `railLNameCarriers_algebraic`, `railRNameCarriers_algebraic`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted
  SymPlGH.TwoSorted.MarkedRectangularOperator FieldReaderCycle
open SymPlGH.FieldEntries (algebraicSubfield mem_algebraicSubfield starClosed_algebraicSubfield)
open scoped Matrix Kronecker

/-! ## Probe passages -/

namespace SymPlGH.TwoSorted.NativeProbePlacement

variable {l r b : ℕ} {P : Presentation l r} {R : ResiduePalette P} {I D : Type} [Fintype I] [DecidableEq I]
  [Fintype D] [DecidableEq D] {colour : I ↪ (Fin l ⊕ Fin r)} {side : Bool} {probe : Fin b → Bool}
  {J : Matrix (Fin b → Fin l ⊕ Fin r) D ℂ}

/-- **The passage of a probe placement with an algebraic chart is algebraic** (Section 15): it is read off the placement
through the pins of the strand, whose table lies in the field. -/
theorem passage_algebraic (A : NativeProbePlacement R colour P.field.complexEmbedding side probe J)
    (algJ : ∀ y z, IsAlgebraic ℚ (J y z)) : ∀ i j, IsAlgebraic ℚ (A.passage i j) := by
  have hS := physicalPinChart_isometry (singleHostNumbering colour)
  set c := P.field.complexEmbedding A.placementScale
  have hc : c ≠ 0 := (map_ne_zero _).mpr A.placementLive
  have e : A.passage = c⁻¹ • ((orderedProductChart (physicalPinChart (singleHostNumbering colour)) J)ᴴ *
      A.placement.table.map P.field.complexEmbedding *
        orderedProductChart J (physicalPinChart (singleHostNumbering colour))) := by
    rw [A.placementRead, Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hc, one_smul,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, orderedProductChart_isometry _ J hS A.chartIso, Matrix.one_mul,
      Matrix.mul_assoc, orderedProductChart_isometry J _ A.chartIso hS, Matrix.mul_one]
  have algS : ∀ y z, IsAlgebraic ℚ (physicalPinChart (singleHostNumbering colour) y z) := fun y z => by
    unfold physicalPinChart
    rw [Matrix.of_apply]
    exact AlgEntries.indicator _
  have algSJ : ∀ y z, IsAlgebraic ℚ
      (orderedProductChart (physicalPinChart (singleHostNumbering colour)) J y z) :=
    AlgEntries.submatrix (AlgEntries.kronecker algS algJ) _ _
  have algJS : ∀ y z, IsAlgebraic ℚ
      (orderedProductChart J (physicalPinChart (singleHostNumbering colour)) y z) :=
    AlgEntries.submatrix (AlgEntries.kronecker algJ algS) _ _
  have algT : ∀ y z, IsAlgebraic ℚ (A.placement.table.map P.field.complexEmbedding y z) :=
    fun y z => P.field.isAlgebraic_complexEmbedding _
  intro i j
  rw [e, Matrix.smul_apply, smul_eq_mul]
  exact (P.field.isAlgebraic_complexEmbedding _).inv.mul
    (AlgEntries.mul (AlgEntries.mul (AlgEntries.conjTranspose algSJ) algT) algJS i j)

/-- **The matrix passage of a probe placement with an algebraic chart is algebraic**: its entries are sums of
products of entries of the passage. -/
theorem matrixPassage_algebraic (A : NativeProbePlacement R colour P.field.complexEmbedding side probe J)
    (algJ : ∀ y z, IsAlgebraic ℚ (J y z)) : ∀ i j, IsAlgebraic ℚ (A.matrixPassage i j) := by
  have h := A.passage_algebraic algJ
  rintro ⟨⟨u, v⟩, j⟩ ⟨i, ⟨a, b'⟩⟩
  rw [NativeProbePlacement.matrixPassage, mixedProbePassage_apply]
  exact AlgEntries.sum _ _ fun k _ => (h (u, k) (i, a)).mul (h (b', k) (j, v))

end SymPlGH.TwoSorted.NativeProbePlacement

namespace SymPlGH.Record.Direct

/-! ## Compressions and units -/

/-- **A compression moved along a factored change of coordinates** (Theorem 14.1): if `V = Jᴴ (pin K')` with `pin` an
isometry and `J` an isometry onto the range of `pin K'`, then `V (K'ᴴ A K') Vᴴ = Jᴴ (pin A pinᴴ) J`. -/
theorem compress_conj {X Y Z N : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype N] [DecidableEq X]
    [DecidableEq N] (pin : Matrix Z X ℂ) (K' : Matrix X Y ℂ) (Jl : Matrix Z N ℂ) (A : Matrix X X ℂ)
    (hpin : pinᴴ * pin = 1) (hJ : Jlᴴ * Jl = 1) (hr : Jl * Jlᴴ = (pin * K') * (pin * K')ᴴ) :
    (Jlᴴ * (pin * K')) * (K'ᴴ * A * K') * (Jlᴴ * (pin * K'))ᴴ = Jlᴴ * (pin * A * pinᴴ) * Jl := by
  have e1 : K'ᴴ * A * K' = (pin * K')ᴴ * (pin * A * pinᴴ) * (pin * K') := by
    rw [Matrix.conjTranspose_mul pin K']
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc pinᴴ pin, hpin, Matrix.one_mul, ← Matrix.mul_assoc pinᴴ pin, hpin, Matrix.one_mul]
  rw [e1, Matrix.conjTranspose_mul Jlᴴ (pin * K'), Matrix.conjTranspose_conjTranspose]
  calc (Jlᴴ * (pin * K')) * ((pin * K')ᴴ * (pin * A * pinᴴ) * (pin * K')) * ((pin * K')ᴴ * Jl)
      = Jlᴴ * ((pin * K') * (pin * K')ᴴ) * (pin * A * pinᴴ) * ((pin * K') * (pin * K')ᴴ) * Jl := by
        simp only [Matrix.mul_assoc]
    _ = (Jlᴴ * Jl) * Jlᴴ * (pin * A * pinᴴ) * Jl * (Jlᴴ * Jl) := by
        rw [← hr]
        simp only [Matrix.mul_assoc]
    _ = Jlᴴ * (pin * A * pinᴴ) * Jl := by rw [hJ, Matrix.one_mul, Matrix.mul_one]

/-- A diagonal unit moved by a unitary: `U e_h e_hᵀ Uᴴ` has the entries `U_(i h) conj(U_(j h))`. -/
theorem unitaryConj_unit {Y Y' : Type} [Fintype Y] [DecidableEq Y] (U : Matrix Y' Y ℂ) (h : Y) (i j : Y') :
    unitaryConj U (Matrix.of fun a b : Y => if a = h ∧ b = h then (1 : ℂ) else 0) i j = U i h * star (U j h) := by
  have inner : ∀ b, (∑ a, U i a * (if a = h ∧ b = h then (1 : ℂ) else 0)) = if b = h then U i h else 0 := by
    intro b
    by_cases hb : b = h
    · subst hb
      simp
    · simp [hb]
  simp only [unitaryConj, Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply, inner, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The conjugate unitary moves a diagonal unit to the conjugate of its move. -/
theorem unitaryConj_map_star_unit {Y Y' : Type} [Fintype Y] [DecidableEq Y] (U : Matrix Y' Y ℂ) (h : Y) (i j : Y') :
    unitaryConj (U.map star) (Matrix.of fun a b : Y => if a = h ∧ b = h then (1 : ℂ) else 0) i j =
      star (unitaryConj U (Matrix.of fun a b : Y => if a = h ∧ b = h then (1 : ℂ) else 0) i j) := by
  rw [unitaryConj_unit, unitaryConj_unit, Matrix.map_apply, Matrix.map_apply, star_mul', star_star]

/-- The square root of a natural number is algebraic. -/
theorem balancedCopyScale_algebraic (w : ℕ) : IsAlgebraic ℚ (balancedCopyScale w) := by
  refine ⟨Polynomial.X ^ 2 - Polynomial.C ((w : ℕ) : ℚ), ?_, ?_⟩
  · intro h
    have := congrArg Polynomial.natDegree h
    rw [Polynomial.natDegree_X_pow_sub_C] at this
    simp at this
  · simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, eq_ratCast, Rat.cast_natCast]
    rw [balancedCopyScale, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    simp

/-- The phased class chart with algebraic phases is algebraic. -/
theorem phasedClassChart_algebraic {X Cl : Type} [DecidableEq Cl] (label : X → Cl) (width : ℕ) (phase : X → ℂ)
    (h : ∀ x, IsAlgebraic ℚ (phase x)) : ∀ x c, IsAlgebraic ℚ (phasedClassChart label width phase x c) := by
  intro x c
  unfold phasedClassChart
  rw [Matrix.of_apply]
  split_ifs
  · exact (balancedCopyScale_algebraic width).inv.mul (h x)
  · exact isAlgebraic_zero

/-- A pin chart has the entries `0` and `1`. -/
theorem physicalPinChart_algebraic {B X : Type} [DecidableEq B] (f : X ↪ B) :
    ∀ y x, IsAlgebraic ℚ (physicalPinChart f y x) := fun y x => by
  unfold physicalPinChart
  rw [Matrix.of_apply]
  exact AlgEntries.indicator _

/-- **A code passage read with algebraic charts is algebraic** (for Lemma 14.32): its entries are
the compressions of the
placed crossing by the two charts, divided by the field scale. -/
theorem CodeLetterRead.operator_algebraic {l r n b : ℕ} {P : Presentation l r} {R : ResiduePalette P} {X D : Type}
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D] {u : Fin n → Bool} {p : Fin n → R.PortCurrent}
    {chart : Matrix (Fin n → Fin l ⊕ Fin r) X ℂ} {codeWord : Fin b → Bool} {codeCurrent : Fin b → R.PortCurrent}
    {J : Matrix (Fin b → Fin l ⊕ Fin r) D ℂ}
    (W : CodeLetterRead R P.field.complexEmbedding u p chart codeWord codeCurrent J) (chartIso : chartᴴ * chart = 1)
    (codeIso : Jᴴ * J = 1) (algChart : ∀ y a, IsAlgebraic ℚ (chart y a)) (algJ : ∀ y a, IsAlgebraic ℚ (J y a)) :
    ∀ i j, IsAlgebraic ℚ (W.operator i j) := by
  rintro ⟨a, j⟩ ⟨i, c⟩
  rw [W.operator_apply chartIso codeIso]
  exact (P.field.isAlgebraic_complexEmbedding _).inv.mul
    (AlgEntries.sum _ _ fun y _ => AlgEntries.sum _ _ fun y' _ => AlgEntries.sum _ _ fun z' _ =>
      AlgEntries.sum _ _ fun z _ => ((((AlgEntries.star (algChart y a)).mul (AlgEntries.star (algJ y' j))).mul
        (P.field.isAlgebraic_complexEmbedding _)).mul (algJ z' i)).mul (algChart z c))

/-! ## Names from carriers -/

section Generic

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {Y : Type} [Fintype Y] [DecidableEq Y]
  (S : Subfield ℂ)

/-- A matrix whose passage blocks lie in `S` has its entries in `S`. -/
theorem pass_mem_of_blocks {Dc : Type} {M : Matrix (Y × Dc) (Dc × Y) ℂ}
    (h : ∀ a b y y', passageBlock M a b y y' ∈ S) : ∀ i j, M i j ∈ S := by
  rintro ⟨y, a⟩ ⟨b, y'⟩
  exact h a b y y'

/-- **A name from a carrier has its entries in a subfield** when the carrier and its two readers moved to the letter
coordinates have: the mate orientation carries the transposed blocks (`conj_mate_block`). -/
theorem ofCarrier_mem {n : ℕ} (P : F.Carrier Y) (U : Matrix (Fin n) Y ℂ) (iso : Uᴴ * U = 1)
    (coiso : U * Uᴴ = 1) (s : σ) (ρ : F.Reader P s) (ρ' : F.Reader (CodeFamily.Carrier.mate P) s)
    (line line' : Prop) (facts : line → ReaderLineFacts P s ρ)
    (facts' : line' → ReaderLineFacts (CodeFamily.Carrier.mate P) s ρ')
    (law : CupLawRaw ρ.proj (passageBlock (P.pass s)) ρ'.proj)
    (law' : CupLawRaw ρ'.proj (passageBlock ((CodeFamily.Carrier.mate P).pass s)) ρ.proj)
    (hpass : ∀ t a b y y', unitaryConj U (passageBlock (P.pass t) a b) y y' ∈ S)
    (hρ : ∀ x y y', unitaryConj U (ρ.proj x) y y' ∈ S)
    (hρ' : ∀ x y y', unitaryConj (U.map star) (ρ'.proj x) y y' ∈ S) :
    (∀ o t i j, ((NameCarriers.ofCarrier P U iso coiso s ρ ρ' line line' facts facts' law
      law').carrier o).pass t i j ∈ S) ∧
    (∀ o x i j, ((NameCarriers.ofCarrier P U iso coiso s ρ ρ' line line' facts facts' law
      law').reader o).proj x i j ∈ S) := by
  refine ⟨fun o t => ?_, fun o x i j => ?_⟩
  · cases o
    · refine pass_mem_of_blocks S fun a b y y' => ?_
      change passageBlock ((P.conj U iso coiso).pass t) a b y y' ∈ S
      rw [CodeFamily.Carrier.conj_block]
      exact hpass t a b y y'
    · refine pass_mem_of_blocks S fun a b y y' => ?_
      change passageBlock (((CodeFamily.Carrier.mate P).conj (U.map star) (map_star_iso iso)
        (map_star_coiso coiso)).pass t) a b y y' ∈ S
      rw [conj_mate_block P U iso coiso, Matrix.transpose_apply, CodeFamily.Carrier.conj_block]
      exact hpass t b a y' y
  · cases o
    · exact hρ x i j
    · exact hρ' x i j

/-- The constant reader has the entries `0` and `1`. -/
theorem constReader_proj_mem (P : F.Carrier Y) (s : σ) (p : F.X s) (flips : F.PointFlips s p) (x : F.X s) :
    ∀ a b, (P.constReader s p flips).proj x a b ∈ S := by
  intro a b
  rw [CodeFamily.Carrier.constReader_proj]
  split_ifs
  · exact SymPlGH.FieldEntries.one a b
  · rw [Matrix.zero_apply]
    exact S.zero_mem

end Generic

/-! ## The atoms on a current -/

section Atoms

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {I : Type} [Fintype I] [DecidableEq I]
  [Nonempty I] {side : Bool} {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  {C : NativeUniformCodeModel R side colour embed} (Bk : NativeBankShoreData C)

/-- **The atoms act on a current by its atom permutation** (Section 14): left multiplication by the atom
`P_(σ g)` on the carried atom chart of a current is the diagonal unit at `g`, since `W P_g Wᴴ = P_(σ g)`. -/
theorem carriedAtomProbeChart_atom (x : Bk.Label) (g : Fin C.split.blockCount) :
    (C.split.codeAtom (bankAtomPerm Bk x g) ⊗ₖ (1 : Matrix I I ℂ)) *
        C.carriedAtomProbeChart x.selected.representative Bk.root =
      C.carriedAtomProbeChart x.selected.representative Bk.root *
        Matrix.of fun a b : Fin C.split.blockCount => if a = g ∧ b = g then (1 : ℂ) else 0 := by
  have hW : C.split.codeAtom (bankAtomPerm Bk x g) * x.selected.representative =
      x.selected.representative * C.split.codeAtom g := by
    rw [← bankAtomPerm_spec Bk x g, Matrix.mul_assoc, Matrix.mul_assoc, x.selected.iso, Matrix.mul_one]
  have hB : (C.split.codeAtom g ⊗ₖ (1 : Matrix I I ℂ)) * C.codeAtomProbeChart Bk.root =
      C.codeAtomProbeChart Bk.root *
        Matrix.of fun a b : Fin C.split.blockCount => if a = g ∧ b = g then (1 : ℂ) else 0 := by
    ext ⟨i, j⟩ a
    have hmul := congrFun (congrFun (C.split.codeAtom_mul g a) i) j
    have lhs : ((C.split.codeAtom g ⊗ₖ (1 : Matrix I I ℂ)) * C.codeAtomProbeChart Bk.root) (i, j) a =
        (C.codeAtomLength Bk.root)⁻¹ * (C.split.codeAtom g * C.split.codeAtom a) i j := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_eq_single j]
      · rw [Matrix.kroneckerMap_apply, Matrix.one_apply_eq]
        change C.split.codeAtom g i k * 1 * ((C.codeAtomLength Bk.root)⁻¹ * C.split.codeAtom a k j) = _
        ring
      · intro l _ hl
        rw [Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hl), mul_zero, zero_mul]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    have rhs : (C.codeAtomProbeChart Bk.root * Matrix.of fun a b : Fin C.split.blockCount =>
        if a = g ∧ b = g then (1 : ℂ) else 0) (i, j) a =
          if a = g then C.codeAtomProbeChart Bk.root (i, j) g else 0 := by
      rw [Matrix.mul_apply, Finset.sum_eq_single g]
      · by_cases hag : a = g
        · subst hag
          simp only [Matrix.of_apply, and_self, ite_true, mul_one]
        · simp only [Matrix.of_apply, hag, and_false, ite_false, mul_zero]
      · intro b _ hb
        simp only [Matrix.of_apply, hb, false_and, ite_false, mul_zero]
      · intro hg
        exact absurd (Finset.mem_univ g) hg
    rw [lhs, rhs, hmul]
    by_cases hga : g = a
    · subst hga
      simp only [ite_true]
      rfl
    · simp only [hga, Ne.symm hga, ite_false, Matrix.zero_apply, mul_zero]
  have hK : C.carriedAtomProbeChart x.selected.representative Bk.root =
      (x.selected.representative ⊗ₖ (1 : Matrix I I ℂ)) * C.codeAtomProbeChart Bk.root := rfl
  rw [hK, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hW, Matrix.mul_kronecker_mul, Matrix.mul_assoc, hB,
    Matrix.mul_assoc]

end Atoms

/-! ## The kinds of names -/

section Bank

variable {l r : ℕ} {P₀ : Presentation l r} {R₀ : ResiduePalette P₀} (D : FramedProductData P₀ R₀)
  {σ : Type} [Fintype σ] [DecidableEq σ] (E : ExchangeFamily D.residuePalette σ)
  (M : MarkedMirrorPlacement D.residuePalette)
  (edge : ∀ i j, D.presentation.field.complexEmbedding (D.presentation.block i j ^ (M.period - 1)) =
    star (D.presentation.field.complexEmbedding (D.presentation.block i j)))
  (left : ∀ i a, D.presentation.field.complexEmbedding (D.presentation.leftFields.get (M.leftLabel i) a) =
    star (D.presentation.field.complexEmbedding (D.presentation.leftFields.get i a)))
  (right : ∀ i a, D.presentation.field.complexEmbedding (D.presentation.rightFields.get (M.rightLabel i) a) =
    star (D.presentation.field.complexEmbedding (D.presentation.rightFields.get i a)))
  (conjK : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ z, D.presentation.field.complexEmbedding (conjK z) = star (D.presentation.field.complexEmbedding z))
  (finite : ∀ m (word : Fin m → Bool), (ResidueBoundaryGadget.rays D.residuePalette word).Finite)
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {side : Bool} {colour : I ↪ (Fin l ⊕ Fin r)}

/-- **A current or a pad of a bank has its entries in a conjugation-closed subfield** (Lemma 13.23) once it is moved
to coordinates `V = Jᴴ K` with `J` in the subfield and `K` its physical carried atom chart, when the probe passages and
the atoms are: the passages and the diagonal units of its readers are compressions (`compress_conj`) of operators with
entries in the subfield, and the carried atom chart drops out. -/
theorem bankNameCarriers_mem (S : Subfield ℂ) (hS : SymPlGH.FieldEntries.StarClosed S)
    {C : NativeUniformCodeModel D.residuePalette side colour D.presentation.field.complexEmbedding}
    (Bk : NativeBankShoreData C)
    (U : ∀ s, NativeProbePlacement D.residuePalette colour D.presentation.field.complexEmbedding side (E.word s)
      (E.chart s))
    (hU : ∀ s i j, (U s).matrixPassage i j ∈ S) (hatom : ∀ a i j, C.split.codeAtom a i j ∈ S) {n : ℕ}
    (x : Bk.Label) (s : σ) (ψ : Fin C.split.blockCount ≃ E.X s) (pt : E.X s)
    (vacuum : ∀ a, passageBlock (U s).passage pt a = C.split.codeAtom (ψ.symm a))
    (flips : (exchangeCodes D E M edge left right conjK keep finite).PointFlips s pt)
    (Jl : Matrix (Fin 2 → Fin l ⊕ Fin r) (Fin n) ℂ) (hJl : ∀ y i, Jl y i ∈ S)
    (isoJl : Jlᴴ * Jl = 1)
    (rangeJl : Jl * Jlᴴ = C.physicalCarriedAtomChart x.selected.representative Bk.root *
      (C.physicalCarriedAtomChart x.selected.representative Bk.root)ᴴ)
    (V : Matrix (Fin n) (Fin C.split.blockCount) ℂ)
    (hV : V = Jlᴴ * C.physicalCarriedAtomChart x.selected.representative Bk.root)
    (iso : Vᴴ * V = 1) (coiso : V * Vᴴ = 1) :
    (∀ o t i j, ((bankNameCarriers D E M edge left right conjK keep finite Bk U x s ψ pt vacuum flips
      V iso coiso).carrier o).pass t i j ∈ S) ∧
    (∀ o y i j, ((bankNameCarriers D E M edge left right conjK keep finite Bk U x s ψ pt vacuum flips
      V iso coiso).reader o).proj y i j ∈ S) := by
  set pin := physicalPinChart (physicalChannelNumbering colour)
  set K' := C.carriedAtomProbeChart x.selected.representative Bk.root
  have hK : C.physicalCarriedAtomChart x.selected.representative Bk.root = pin * K' := rfl
  have hpin : pinᴴ * pin = 1 := physicalPinChart_isometry _
  have hr : Jl * Jlᴴ = (pin * K') * (pin * K')ᴴ := by
    rw [← hK]
    exact rangeJl
  have memPin : ∀ y z, pin y z ∈ S := fun y z => by
    change physicalPinChart (physicalChannelNumbering colour) y z ∈ S
    unfold physicalPinChart
    rw [Matrix.of_apply]
    exact SymPlGH.FieldEntries.indicator _
  have compress : ∀ A : Matrix (I × I) (I × I) ℂ, (∀ i j, A i j ∈ S) →
      ∀ i j, unitaryConj V (K'ᴴ * A * K') i j ∈ S := by
    intro A hA
    rw [unitaryConj, hV, hK, compress_conj pin K' Jl A hpin isoJl hr]
    exact SymPlGH.FieldEntries.mul (SymPlGH.FieldEntries.mul (SymPlGH.FieldEntries.conjTranspose hS hJl)
      (SymPlGH.FieldEntries.mul (SymPlGH.FieldEntries.mul memPin hA)
        (SymPlGH.FieldEntries.conjTranspose hS memPin))) hJl
  have unit : ∀ g : Fin C.split.blockCount, (Matrix.of fun a b : Fin C.split.blockCount =>
      if a = g ∧ b = g then (1 : ℂ) else 0) =
        K'ᴴ * (C.split.codeAtom (bankAtomPerm Bk x g) ⊗ₖ (1 : Matrix I I ℂ)) * K' := by
    intro g
    rw [Matrix.mul_assoc, carriedAtomProbeChart_atom Bk x g, ← Matrix.mul_assoc,
      C.carriedAtomProbeChart_isometry _ x.selected.iso x.selected.coiso Bk.root, Matrix.one_mul]
  have memUnit : ∀ g : Fin C.split.blockCount, ∀ i j, unitaryConj V (Matrix.of fun a b :
      Fin C.split.blockCount => if a = g ∧ b = g then (1 : ℂ) else 0) i j ∈ S := by
    intro g
    rw [unit g]
    exact compress _ (SymPlGH.FieldEntries.kronecker (hatom _) SymPlGH.FieldEntries.one)
  unfold bankNameCarriers
  refine ofCarrier_mem S _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_
  · intro t a b y y'
    show unitaryConj V (K'ᴴ * passageBlock (U t).matrixPassage a b * K') y y' ∈ S
    exact compress _ (fun i j => hU t (i, a) (b, j)) y y'
  · intro y i j
    exact memUnit (bankAtomEquiv Bk x ψ y) i j
  · intro y i j
    change unitaryConj (V.map star) (Matrix.of fun a b : Fin C.split.blockCount =>
      if a = ψ.symm y ∧ b = ψ.symm y then (1 : ℂ) else 0) i j ∈ S
    rw [unitaryConj_map_star_unit]
    exact hS _ (memUnit (ψ.symm y) i j)

/-- **A physical rail has its entries in a conjugation-closed subfield** (Lemma 14.37) in
coordinates in the subfield, when
its probe passages have: its passages are the probe passages and its readers the blocks at a point and the constant
reader. -/
theorem railNameCarriers_mem (S : Subfield ℂ) (hS : SymPlGH.FieldEntries.StarClosed S)
    (control : CheckerboardEncoderControl D.residuePalette side colour D.presentation.field.complexEmbedding)
    (U : ∀ s, NativeProbePlacement D.residuePalette colour D.presentation.field.complexEmbedding side (E.word s)
      (E.chart s))
    (hU : ∀ s i j, (U s).passage i j ∈ S) {n : ℕ} (s : σ) (p : E.X s)
    (flips : (exchangeCodes D E M edge left right conjK keep finite).PointFlips s p)
    (V : Matrix (Fin n) I ℂ) (hV : ∀ i j, V i j ∈ S) (iso : Vᴴ * V = 1) (coiso : V * Vᴴ = 1) :
    (∀ o t i j, ((railNameCarriers D E M edge left right conjK keep finite control U s p flips V iso
      coiso).carrier o).pass t i j ∈ S) ∧
    (∀ o x i j, ((railNameCarriers D E M edge left right conjK keep finite control U s p flips V iso
      coiso).reader o).proj x i j ∈ S) := by
  have conjMem : ∀ W : Matrix (Fin n) I ℂ, (∀ i j, W i j ∈ S) → ∀ A : Matrix I I ℂ,
      (∀ i j, A i j ∈ S) → ∀ i j, unitaryConj W A i j ∈ S :=
    fun W hW A hA => SymPlGH.FieldEntries.mul (SymPlGH.FieldEntries.mul hW hA)
      (SymPlGH.FieldEntries.conjTranspose hS hW)
  have memStar : ∀ i j, V.map star i j ∈ S := fun i j => hS _ (hV i j)
  unfold railNameCarriers
  refine ofCarrier_mem S _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_
  · intro t a b y y'
    exact conjMem V hV _ (fun i j => hU t (i, a) (b, j)) y y'
  · intro x i j
    exact conjMem V hV _ (fun i' j' => hU s (i', p) (x, j')) i j
  · intro x i j
    exact conjMem _ memStar _ (constReader_proj_mem S _ _ _ _ x) i j

end Bank

/-! ## The names of the route datum -/

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  (D : FramedProductData P₀ R₀)
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData T)
  (C : D.RightEntranceCarriers DR.control period phasePeriod)
  (ex : ∀ s t : EntranceCode, NativeProbeExchange D.residuePalette D.presentation.field.complexEmbedding
      (entranceCodeWord s) (entranceCodeWord t) (entranceCodeChart D DL DR C s) (entranceCodeChart D DL DR C t))
  (opposite : ∀ s t, (ex t s).exchange = (ex s t).exchangeᴴ)
  (fixes : ∀ s, (ex s s).exchange * copyMatrix (EntranceCodeType D (L := L) (T := T) DR s) =
    copyMatrix (EntranceCodeType D (L := L) (T := T) DR s))
  (probes : ∀ c, Nonempty (NativeProbePlacement D.residuePalette (FieldReaderCycle.rightCarryColour q q)
    D.presentation.field.complexEmbedding true (entranceCodeWord c) (entranceCodeChart D DL DR C c)))
  (M : MarkedMirrorPlacement D.residuePalette)
  (edge : ∀ i j, D.presentation.field.complexEmbedding (D.presentation.block i j ^ (M.period - 1)) =
    star (D.presentation.field.complexEmbedding (D.presentation.block i j)))
  (left : ∀ i a, D.presentation.field.complexEmbedding (D.presentation.leftFields.get (M.leftLabel i) a) =
    star (D.presentation.field.complexEmbedding (D.presentation.leftFields.get i a)))
  (right : ∀ i a, D.presentation.field.complexEmbedding (D.presentation.rightFields.get (M.rightLabel i) a) =
    star (D.presentation.field.complexEmbedding (D.presentation.rightFields.get i a)))
  (conjK : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ z, D.presentation.field.complexEmbedding (conjK z) = star (D.presentation.field.complexEmbedding z))
  (finite : ∀ m (word : Fin m → Bool), (ResidueBoundaryGadget.rays D.residuePalette word).Finite)
  [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (fixed : ∀ n ≤ q, ∃ root : D.presentation.field.K, D.presentation.field.complexEmbedding root =
    balancedCopyScale n)

/-- The charts of the local codes are algebraic: they are the charts of the entrance codes. -/
theorem localChart_algebraic :
    ∀ s y z, IsAlgebraic ℚ ((variantFamily D DL DR C ex opposite fixes probes (V := ClassVariant D DL DR C)).chart s
      y z) :=
  fun s y z => entranceCodeChart_algebraic D DL DR C (LocalCode.forget s) y z

omit [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)] in
/-- **The chart of the packet of a tag is algebraic** (Theorem 14.1): the pins times the phased
class chart, whose phases
are entries of the field of the datum. -/
theorem carrierCutChart_algebraic (tag : RightCarryLabel period phasePeriod) :
    ∀ y a, IsAlgebraic ℚ ((C.packetAt DL.control tag).val.cut.chart y a) := by
  rw [carrierCut_chart D DL DR C tag]
  exact AlgEntries.mul (physicalPinChart_algebraic _)
    (phasedClassChart_algebraic _ _ _ fun x => (D.presentation.field.isAlgebraic_complexEmbedding _).pow _)

omit [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)] in
/-- **The passages of the codes through the carrier `W` of a tag are algebraic** (for Lemma 14.32):
code passages read with
the chart of the packet and the charts of the codes, all algebraic. -/
theorem carrierPassOperator_algebraic (tag : RightCarryLabel period phasePeriod) :
    ∀ c i j, IsAlgebraic ℚ ((Classical.choose (carrierPass_letterReads D DL DR C tag) c).operator i j) :=
  fun c => CodeLetterRead.operator_algebraic _ (C.packetAt DL.control tag).val.cut.isometry
    (entranceCodeChart_isometry D DL DR C c) (carrierCutChart_algebraic D DL DR C tag)
    (entranceCodeChart_algebraic D DL DR C c)

/-- **The carrier `W` of a tag has its entries in a conjugation-closed subfield** (Lemma 13.23) in coordinates in the
subfield, when its code passages have: its passages are those code passages, and its readers are diagonal units. -/
theorem localCarrierNameCarriers_mem (S : Subfield ℂ) (hS : SymPlGH.FieldEntries.StarClosed S)
    (tag : RightCarryLabel period phasePeriod)
    (hW : ∀ c i j, (Classical.choose (carrierPass_letterReads D DL DR C tag) c).operator i j ∈ S)
    (anchorR : ∀ (t : EntranceCode) (d : EntranceCodeType D (L := L) (T := T) DR t),
      (ex .right t).exchange *ᵥ
          (Pi.single ((DR.root : EntranceCodeType D (L := L) (T := T) DR .right), d) 1 :
            EntranceCodeType D (L := L) (T := T) DR .right × EntranceCodeType D (L := L) (T := T) DR t → ℂ) =
        Pi.single (d, (DR.root : EntranceCodeType D (L := L) (T := T) DR .right)) 1)
    (anchorL : ∀ (t : EntranceCode) (d : EntranceCodeType D (L := L) (T := T) DR t),
      (ex .left t).exchange *ᵥ
          (Pi.single ((DL.root : EntranceCodeType D (L := L) (T := T) DR .left), d) 1 :
            EntranceCodeType D (L := L) (T := T) DR .left × EntranceCodeType D (L := L) (T := T) DR t → ℂ) =
        Pi.single (d, (DL.root : EntranceCodeType D (L := L) (T := T) DR .left)) 1)
    (U : ∀ c, NativeProbePlacement D.residuePalette (FieldReaderCycle.rightCarryColour q q)
      D.presentation.field.complexEmbedding true (entranceCodeWord c) (entranceCodeChart D DL DR C c))
    (colR : ∀ (t : EntranceCode) (a : EntranceCodeType D (L := L) (T := T) DR t),
      (ex t .right).exchange *ᵥ (Pi.single (a, (DR.root : EntranceCodeType D (L := L) (T := T) DR .right)) 1 :
        EntranceCodeType D (L := L) (T := T) DR t × EntranceCodeType D (L := L) (T := T) DR .right → ℂ) =
      Pi.single ((DR.root : EntranceCodeType D (L := L) (T := T) DR .right), a) 1)
    (colL : ∀ (t : EntranceCode) (a : EntranceCodeType D (L := L) (T := T) DR t),
      (ex t .left).exchange *ᵥ (Pi.single (a, (DL.root : EntranceCodeType D (L := L) (T := T) DR .left)) 1 :
        EntranceCodeType D (L := L) (T := T) DR t × EntranceCodeType D (L := L) (T := T) DR .left → ℂ) =
      Pi.single ((DL.root : EntranceCodeType D (L := L) (T := T) DR .left), a) 1)
    (v : ClassVariant D DL DR C) {n : ℕ} (V : Matrix (Fin n) (carrierFine D DR) ℂ)
    (hV : ∀ i j, V i j ∈ S) (iso : Vᴴ * V = 1) (coiso : V * Vᴴ = 1) :
    (∀ o t i j, ((localCarrierNameCarriers D DL DR C ex opposite fixes probes M edge left right conjK
      keep finite tag anchorR anchorL U colR colL v V iso coiso).carrier o).pass t i j ∈ S) ∧
    (∀ o x i j, ((localCarrierNameCarriers D DL DR C ex opposite fixes probes M edge left right conjK
      keep finite tag anchorR anchorL U colR colL v V iso coiso).reader o).proj x i j ∈ S) := by
  have conjMem : ∀ W : Matrix (Fin n) (carrierFine D DR) ℂ, (∀ i j, W i j ∈ S) →
      ∀ A : Matrix (carrierFine D DR) (carrierFine D DR) ℂ, (∀ i j, A i j ∈ S) →
        ∀ i j, unitaryConj W A i j ∈ S :=
    fun W hW A hA => SymPlGH.FieldEntries.mul (SymPlGH.FieldEntries.mul hW hA)
      (SymPlGH.FieldEntries.conjTranspose hS hW)
  have memStar : ∀ i j, V.map star i j ∈ S := fun i j => hS _ (hV i j)
  unfold localCarrierNameCarriers
  refine ofCarrier_mem S _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_
  · intro t a b y y'
    exact conjMem V hV _ (fun i j => hW (LocalCode.forget t) (i, a) (b, j)) y y'
  · intro x i j
    refine conjMem V hV _ (fun a b => ?_) i j
    exact SymPlGH.FieldEntries.indicator _
  · intro x i j
    refine conjMem _ memStar _ (fun a b => ?_) i j
    exact SymPlGH.FieldEntries.indicator _

variable {D DL DR C ex opposite fixes probes M edge left right conjK keep finite fixed}
  (E : EvenTableLetters D DL DR C)

/-! ### The coordinates of the letters -/

/-- The coordinates of the letter of a key, numbered by the letter. -/
def letterJ (k : EntranceTableKey D period phasePeriod DL DR) :
    Matrix (Fin (entranceTableSegment D DL DR C k).arity → Fin q ⊕ Fin q) (Fin (E.dim (tableLetterIndex D DL DR k)))
      ℂ :=
  (E.J k).submatrix id (letterCoordEquiv E k)

/-- **The coordinates of the letters are algebraic** (Theorem 14.1): they are read from the table field. -/
theorem letterJ_algebraic (k : EntranceTableKey D period phasePeriod DL DR) :
    ∀ y i, IsAlgebraic ℚ (letterJ E k y i) := by
  intro y i
  have h := E.read k (E.eX k (letterCoordEquiv E k i)) y
  rw [Equiv.symm_apply_apply] at h
  change IsAlgebraic ℚ (E.J k y (letterCoordEquiv E k i))
  rw [← h]
  exact E.K.isAlgebraic_complexEmbedding _

/-- The letter coordinates of a key are an isometry. -/
theorem letterJ_iso (k : EntranceTableKey D period phasePeriod DL DR) : (letterJ E k)ᴴ * letterJ E k = 1 := by
  have h : (letterJ E k)ᴴ * letterJ E k =
      ((E.J k)ᴴ * E.J k).submatrix (letterCoordEquiv E k) (letterCoordEquiv E k) := by
    ext i j
    simp only [letterJ, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id]
  rw [h, E.iso k, Matrix.submatrix_one_equiv]

/-- The letter coordinates of a key span the range of its segment chart. -/
theorem letterJ_range (k : EntranceTableKey D period phasePeriod DL DR) :
    letterJ E k * (letterJ E k)ᴴ =
      (entranceTableSegment D DL DR C k).packet.cut.chart * (entranceTableSegment D DL DR C k).packet.cut.chartᴴ := by
  have h : letterJ E k * (letterJ E k)ᴴ = E.J k * (E.J k)ᴴ := by
    ext y z
    simp only [letterJ, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id]
    exact (letterCoordEquiv E k).sum_comp (fun a => E.J k y a * star (E.J k z a))
  rw [h, E.range k]

/-- The letter change of a key is the letter coordinates against the segment chart. -/
theorem letterChange_eq_letterJ (k : EntranceTableKey D period phasePeriod DL DR) :
    letterChange E k = (letterJ E k)ᴴ * (entranceTableSegment D DL DR C k).packet.cut.chart := by
  ext i j
  simp only [letterChange, letterJ, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id]

/-- The range of the coordinates of a letter, through an identification of the chart of its packet. -/
theorem letterJ_range_of_chart (k : EntranceTableKey D period phasePeriod DL DR)
    {K : Matrix (Fin (entranceTableSegment D DL DR C k).arity → Fin q ⊕ Fin q)
      (entranceTableSegment D DL DR C k).Index ℂ}
    (hK : (entranceTableSegment D DL DR C k).packet.cut.chart = K) : letterJ E k * (letterJ E k)ᴴ = K * Kᴴ := by
  rw [letterJ_range, hK]

/-- The change of coordinates of a letter, through an identification of the chart of its packet. -/
theorem letterChange_eq_of_chart (k : EntranceTableKey D period phasePeriod DL DR)
    {K : Matrix (Fin (entranceTableSegment D DL DR C k).arity → Fin q ⊕ Fin q)
      (entranceTableSegment D DL DR C k).Index ℂ}
    (hK : (entranceTableSegment D DL DR C k).packet.cut.chart = K) : letterChange E k = (letterJ E k)ᴴ * K := by
  rw [letterChange_eq_letterJ, hK]

/-! ### The names -/

variable (colR : ∀ (t : EntranceCode) (a : EntranceCodeType D (L := L) (T := T) DR t),
      (ex t .right).exchange *ᵥ (Pi.single (a, (DR.root : EntranceCodeType D (L := L) (T := T) DR .right)) 1 :
        EntranceCodeType D (L := L) (T := T) DR t × EntranceCodeType D (L := L) (T := T) DR .right → ℂ) =
      Pi.single ((DR.root : EntranceCodeType D (L := L) (T := T) DR .right), a) 1)
  (colL : ∀ (t : EntranceCode) (a : EntranceCodeType D (L := L) (T := T) DR t),
      (ex t .left).exchange *ᵥ (Pi.single (a, (DL.root : EntranceCodeType D (L := L) (T := T) DR .left)) 1 :
        EntranceCodeType D (L := L) (T := T) DR t × EntranceCodeType D (L := L) (T := T) DR .left → ℂ) =
      Pi.single ((DL.root : EntranceCodeType D (L := L) (T := T) DR .left), a) 1)

variable (D DL DR C ex opposite fixes probes M edge left right conjK keep finite fixed) in
/-- A current of `Bank_L` in coordinates `Jᴴ K` with `J` in a conjugation-closed subfield has its entries there, when
the probe passages through `A_L` and the atoms of `Q_L` have. -/
theorem bankLNameCarriers_mem (S : Subfield ℂ) (hS : SymPlGH.FieldEntries.StarClosed S)
    (hU : ∀ s i j, (localProbeL D DL DR C ex opposite fixes probes fixed s).matrixPassage i j ∈ S)
    (hatom : ∀ a i j, L.split.codeAtom a i j ∈ S) (x : DL.Label) (k : EntranceTableKey D period phasePeriod DL DR)
    (Jl : Matrix (Fin 2 → Fin q ⊕ Fin q) (Fin (E.dim (tableLetterIndex D DL DR k))) ℂ)
    (hJl : ∀ y i, Jl y i ∈ S) (isoJl : Jlᴴ * Jl = 1)
    (rangeJl : Jl * Jlᴴ = L.physicalCarriedAtomChart x.selected.representative DL.root *
      (L.physicalCarriedAtomChart x.selected.representative DL.root)ᴴ)
    (V : Matrix (Fin (E.dim (tableLetterIndex D DL DR k))) (Fin L.split.blockCount) ℂ)
    (hV : V = Jlᴴ * L.physicalCarriedAtomChart x.selected.representative DL.root) (iso : Vᴴ * V = 1)
    (coiso : V * Vᴴ = 1) :
    (∀ o t i j, ((bankLNameCarriers D DL DR C ex opposite fixes probes M edge left right conjK keep
      finite fixed E colL x k V iso coiso).carrier o).pass t i j ∈ S) ∧
    (∀ o y i j, ((bankLNameCarriers D DL DR C ex opposite fixes probes M edge left right conjK keep
      finite fixed E colL x k V iso coiso).reader o).proj y i j ∈ S) :=
  bankNameCarriers_mem D (variantFamily D DL DR C ex opposite fixes probes (V := ClassVariant D DL DR C)) M edge
    left right conjK keep finite S hS DL (localProbeL D DL DR C ex opposite fixes probes fixed) hU hatom x (.inr false)
    (Equiv.refl _) DL.root (localProbeL_vacuum D DL DR C ex opposite fixes probes fixed)
    (localFlipsL D DL DR C ex opposite fixes probes M edge left right conjK keep finite colL) Jl hJl isoJl rangeJl
    V hV iso coiso

variable (D DL DR C ex opposite fixes probes M edge left right conjK keep finite fixed) in
/-- A current of `Bank_R` in coordinates `Jᴴ K` with `J` in a conjugation-closed subfield has its entries there, when
the probe passages through `A_R` and the atoms of `Q_R` have. -/
theorem bankRNameCarriers_mem (S : Subfield ℂ) (hS : SymPlGH.FieldEntries.StarClosed S)
    (hU : ∀ s i j, (localProbeR D DL DR C ex opposite fixes probes fixed s).matrixPassage i j ∈ S)
    (hatom : ∀ a i j, T.split.codeAtom a i j ∈ S) (y : DR.Label) (k : EntranceTableKey D period phasePeriod DL DR)
    (Jl : Matrix (Fin 2 → Fin q ⊕ Fin q) (Fin (E.dim (tableLetterIndex D DL DR k))) ℂ)
    (hJl : ∀ y i, Jl y i ∈ S) (isoJl : Jlᴴ * Jl = 1)
    (rangeJl : Jl * Jlᴴ = T.physicalCarriedAtomChart y.selected.representative DR.root *
      (T.physicalCarriedAtomChart y.selected.representative DR.root)ᴴ)
    (V : Matrix (Fin (E.dim (tableLetterIndex D DL DR k))) (Fin T.split.blockCount) ℂ)
    (hV : V = Jlᴴ * T.physicalCarriedAtomChart y.selected.representative DR.root) (iso : Vᴴ * V = 1)
    (coiso : V * Vᴴ = 1) :
    (∀ o t i j, ((bankRNameCarriers D DL DR C ex opposite fixes probes M edge left right conjK keep
      finite fixed E colR y k V iso coiso).carrier o).pass t i j ∈ S) ∧
    (∀ o z i j, ((bankRNameCarriers D DL DR C ex opposite fixes probes M edge left right conjK keep
      finite fixed E colR y k V iso coiso).reader o).proj z i j ∈ S) :=
  bankNameCarriers_mem D (variantFamily D DL DR C ex opposite fixes probes (V := ClassVariant D DL DR C)) M edge
    left right conjK keep finite S hS DR (localProbeR D DL DR C ex opposite fixes probes fixed) hU hatom y (.inr true)
    (Equiv.refl _) DR.root (localProbeR_vacuum D DL DR C ex opposite fixes probes fixed)
    (localFlipsR D DL DR C ex opposite fixes probes M edge left right conjK keep finite colR) Jl hJl isoJl rangeJl
    V hV iso coiso

variable (D DL DR C ex opposite fixes probes M edge left right conjK keep finite fixed) in
/-- **The carriers and readers of the name of every key have their entries in a conjugation-closed subfield**
(Lemma 13.23 and Theorem 14.1) when the letter coordinates of the key, the probe passages and atoms
of the pointed codes,
and the code passages through the carriers `W` and the charts of their packets have. -/
theorem keyNameCarriers_mem (S : Subfield ℂ) (hS : SymPlGH.FieldEntries.StarClosed S)
    (k : EntranceTableKey D period phasePeriod DL DR) (hJ : ∀ y i, letterJ E k y i ∈ S)
    (hL : ∀ s i j, (localProbeL D DL DR C ex opposite fixes probes fixed s).matrixPassage i j ∈ S)
    (hLa : ∀ a i j, L.split.codeAtom a i j ∈ S)
    (hR : ∀ s i j, (localProbeR D DL DR C ex opposite fixes probes fixed s).matrixPassage i j ∈ S)
    (hRa : ∀ a i j, T.split.codeAtom a i j ∈ S)
    (hW : ∀ tag c i j, (Classical.choose (carrierPass_letterReads D DL DR C tag) c).operator i j ∈ S)
    (hWc : ∀ tag y a, (C.packetAt DL.control tag).val.cut.chart y a ∈ S) :
    (∀ o s i j, ((keyNameCarriers D DL DR C ex opposite fixes probes M edge left right conjK keep finite
      fixed E colR colL k).carrier o).pass s i j ∈ S) ∧
    (∀ o x i j, ((keyNameCarriers D DL DR C ex opposite fixes probes M edge left right conjK keep finite
      fixed E colR colL k).reader o).proj x i j ∈ S) := by
  rcases k with ((tag | x | y) | ⟨b, a, c⟩ | (⟨x, u⟩ | ⟨y, u⟩))
  · refine localCarrierNameCarriers_mem D DL DR C ex opposite fixes probes M edge left right conjK keep finite
      S hS tag (hW tag) _ _ _ colR colL _ _ ?_ _ _
    rw [letterChange_eq_letterJ]
    exact SymPlGH.FieldEntries.mul (SymPlGH.FieldEntries.conjTranspose hS hJ) (hWc tag)
  · exact bankLNameCarriers_mem D DL DR C ex opposite fixes probes M edge left right conjK keep finite fixed E
      colL S hS hL hLa x (.inl (.inr (.inl x))) (letterJ E (.inl (.inr (.inl x)))) hJ
      (letterJ_iso E (.inl (.inr (.inl x))))
      (letterJ_range_of_chart E (.inl (.inr (.inl x))) (DL.labelPacketCut_chart x)) _
      (letterChange_eq_of_chart E (.inl (.inr (.inl x))) (DL.labelPacketCut_chart x)) _ _
  · exact bankRNameCarriers_mem D DL DR C ex opposite fixes probes M edge left right conjK keep finite fixed E
      colR S hS hR hRa y (.inl (.inr (.inr y))) (letterJ E (.inl (.inr (.inr y)))) hJ
      (letterJ_iso E (.inl (.inr (.inr y))))
      (letterJ_range_of_chart E (.inl (.inr (.inr y))) (DR.labelPacketCut_chart y)) _
      (letterChange_eq_of_chart E (.inl (.inr (.inr y))) (DR.labelPacketCut_chart y)) _ _
  · cases b
    · exact bankLNameCarriers_mem D DL DR C ex opposite fixes probes M edge left right conjK keep finite fixed
        E colL S hS hL hLa DL.identityBankLabel (.inr (.inl (false, a, c))) (letterJ E (.inr (.inl (false, a, c)))) hJ
        (letterJ_iso E (.inr (.inl (false, a, c))))
        (letterJ_range_of_chart E (.inr (.inl (false, a, c))) (DL.labelPacketCut_chart DL.identityBankLabel)) _
        (letterChange_eq_of_chart E (.inr (.inl (false, a, c))) (DL.labelPacketCut_chart DL.identityBankLabel)) _ _
    · exact bankRNameCarriers_mem D DL DR C ex opposite fixes probes M edge left right conjK keep finite fixed
        E colR S hS hR hRa DR.identityBankLabel (.inr (.inl (true, a, c))) (letterJ E (.inr (.inl (true, a, c)))) hJ
        (letterJ_iso E (.inr (.inl (true, a, c))))
        (letterJ_range_of_chart E (.inr (.inl (true, a, c)))
          (congrArg NativePacketCut.chart (DR.rightIdentitySourcePath_cut DL.control (C.source DL.control) a c))) _
        (letterChange_eq_of_chart E (.inr (.inl (true, a, c)))
          (congrArg NativePacketCut.chart (DR.rightIdentitySourcePath_cut DL.control (C.source DL.control) a c))) _ _
  · exact bankLNameCarriers_mem D DL DR C ex opposite fixes probes M edge left right conjK keep finite fixed E
      colL S hS hL hLa x (.inr (.inr (.inl (x, u)))) (letterJ E (.inr (.inr (.inl (x, u))))) hJ
      (letterJ_iso E (.inr (.inr (.inl (x, u)))))
      (letterJ_range_of_chart E (.inr (.inr (.inl (x, u)))) (DL.labelPacketCut_chart x)) _
      (letterChange_eq_of_chart E (.inr (.inr (.inl (x, u)))) (DL.labelPacketCut_chart x)) _ _
  · exact bankRNameCarriers_mem D DL DR C ex opposite fixes probes M edge left right conjK keep finite fixed E
      colR S hS hR hRa y (.inr (.inr (.inr (y, u)))) (letterJ E (.inr (.inr (.inr (y, u))))) hJ
      (letterJ_iso E (.inr (.inr (.inr (y, u)))))
      (letterJ_range_of_chart E (.inr (.inr (.inr (y, u)))) (DR.labelPacketCut_chart y)) _
      (letterChange_eq_of_chart E (.inr (.inr (.inr (y, u)))) (DR.labelPacketCut_chart y)) _ _

variable (D DL DR C ex opposite fixes probes M edge left right conjK keep finite fixed) in
/-- **The rail `A_L` and the host have their entries in a conjugation-closed subfield** (for
Lemma 14.32) when the probe passages
through `A_L` have. -/
theorem railLNameCarriers_mem (S : Subfield ℂ) (hS : SymPlGH.FieldEntries.StarClosed S)
    (hU : ∀ s i j, (localProbeL D DL DR C ex opposite fixes probes fixed s).passage i j ∈ S) {n : ℕ} (h : n = q) :
    (∀ o s i j, ((railLNameCarriers D DL DR C ex opposite fixes probes M edge left right conjK keep
      finite fixed colL h).carrier o).pass s i j ∈ S) ∧
    (∀ o x i j, ((railLNameCarriers D DL DR C ex opposite fixes probes M edge left right conjK keep
      finite fixed colL h).reader o).proj x i j ∈ S) :=
  railNameCarriers_mem D (variantFamily D DL DR C ex opposite fixes probes (V := ClassVariant D DL DR C)) M edge
    left right conjK keep finite S hS DL.control (localProbeL D DL DR C ex opposite fixes probes fixed) hU (.inr false)
    DL.root (localFlipsL D DL DR C ex opposite fixes probes M edge left right conjK keep finite colL) (physicalChange h)
    (SymPlGH.FieldEntries.submatrix SymPlGH.FieldEntries.one _ _) (physicalChange_iso h) (physicalChange_coiso h)

variable (D DL DR C ex opposite fixes probes M edge left right conjK keep finite fixed) in
/-- **The rail `A_R` has its entries in a conjugation-closed subfield** (for Lemma 14.32) when the
probe passages through `A_R`
have. -/
theorem railRNameCarriers_mem (S : Subfield ℂ) (hS : SymPlGH.FieldEntries.StarClosed S)
    (hU : ∀ s i j, (localProbeR D DL DR C ex opposite fixes probes fixed s).passage i j ∈ S) {n : ℕ} (h : n = q) :
    (∀ o s i j, ((railRNameCarriers D DL DR C ex opposite fixes probes M edge left right conjK keep
      finite fixed colR h).carrier o).pass s i j ∈ S) ∧
    (∀ o x i j, ((railRNameCarriers D DL DR C ex opposite fixes probes M edge left right conjK keep
      finite fixed colR h).reader o).proj x i j ∈ S) :=
  railNameCarriers_mem D (variantFamily D DL DR C ex opposite fixes probes (V := ClassVariant D DL DR C)) M edge
    left right conjK keep finite S hS DR.control (localProbeR D DL DR C ex opposite fixes probes fixed) hU (.inr true)
    DR.root (localFlipsR D DL DR C ex opposite fixes probes M edge left right conjK keep finite colR) (physicalChange h)
    (SymPlGH.FieldEntries.submatrix SymPlGH.FieldEntries.one _ _) (physicalChange_iso h) (physicalChange_coiso h)

end Route

end SymPlGH.Record.Direct
