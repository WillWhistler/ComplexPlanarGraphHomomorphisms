module

public import SymPlGH.Problem.Marked.MarkedCheckerboardEncoder
public import SymPlGH.Problem.Native.NativeCodeHostCup
public import SymPlGH.Problem.Native.NativeSaturatedReader
public import SymPlGH.Literature.CodeDiagramNativeProduct

/-!
# The native normalized code product

Three copies of the placed code projection restrict the ordinary
matrix product on both input pairs and its output pair. The original
matrix entries give the COPY table after the common atom length is
accounted for at the same physical slots.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeUniformCodeModel

open SymPlGH Matrix SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.ChannelProjection (entries)
open scoped Matrix Classical Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {I : Type}
  [Fintype I] [DecidableEq I] {side : Bool} {colour : I ↪ (Fin l ⊕ Fin r)}
  {embed : P.field.K →+* ℂ} (C : NativeUniformCodeModel R side colour embed)

local notation "Colour" => Fin l ⊕ Fin r
local notation "Atom" => Fin C.split.blockCount
local notation "pins" => physicalChannelNumbering colour
local notation "pairPins" => physicalMatrixProductPins colour
local notation "K" => physicalPinChart pins
local notation "K₂" => physicalPinChart pairPins
local notation "U" => MarkedRectangularOperator.neutralChannelWord side

private def numberedCopy {A : Type} (S : CodeDiagramSeed A) : Matrix A (A × A) ℂ :=
  S.mul.submatrix (Equiv.funUnique (Fin 1) A).symm (CodeDiagramSeed.codePairEquiv A)

private theorem numberedCopy_apply {A : Type} [Fintype A] [DecidableEq A]
    (S : CodeDiagramSeed A) (copyRead : CodeDiagramWord.CopyRead S) (x a b : A) :
    numberedCopy S x (a, b) = if a = x ∧ b = x then 1 else 0 := by
  let e := (Equiv.funUnique (Fin 1) A).symm
  change S.mul (e x) (Fin.append (e a) (e b)) = _
  rw [copyRead]
  simp only [e.injective.eq_iff]

private theorem hostProduct_atomChart (anchor : Atom) (S : CodeDiagramSeed Atom)
    (copyRead : CodeDiagramWord.CopyRead S) :
    let B := C.codeAtomProbeChart anchor
    (matrixHostProductMatrix : Matrix (I × I) ((I × I) × (I × I)) ℂ) * (B ⊗ₖ B) =
      (C.codeAtomLength anchor)⁻¹ • (B * numberedCopy S) := by
  let B := C.codeAtomProbeChart anchor
  let α := C.codeAtomLength anchor
  let A := C.split.codeAtom
  let M : Matrix (I × I) ((I × I) × (I × I)) ℂ := matrixHostProductMatrix
  ext p ⟨a, b⟩
  have column : (B ⊗ₖ B).col (a, b) = matrixHostPairEntries (α⁻¹ • A a) (α⁻¹ • A b) := by
    funext q
    rfl
  have value := congrFun (matrixHostProductMatrix_mulVec (α⁻¹ • A a) (α⁻¹ • A b)) p
  rw [← column] at value
  change (M * (B ⊗ₖ B)) p (a, b) =
    entries ((α⁻¹ • A a) * (α⁻¹ • A b)) p at value
  have copied : (B * numberedCopy S) p (a, b) = if a = b then B p a else 0 := by
    rw [Matrix.mul_apply]
    simp only [numberedCopy_apply S copyRead, mul_ite, mul_zero, mul_one]
    by_cases same : a = b
    · subst b
      simp
    · have off (i : Atom) : ¬(a = i ∧ b = i) := fun h => same (h.1.trans h.2.symm)
      simp [same, off]
  change (M * (B ⊗ₖ B)) p (a, b) = α⁻¹ * (B * numberedCopy S) p (a, b)
  rw [value, copied, Matrix.smul_mul, Matrix.mul_smul, smul_smul, C.split.codeAtom_mul]
  by_cases same : a = b
  · rw [ite_eq_left same, ite_eq_left same]
    change (α⁻¹ * α⁻¹) * A a p.1 p.2 = α⁻¹ * (α⁻¹ * A a p.1 p.2)
    exact mul_assoc _ _ _
  · simp only [ite_eq_right same, smul_zero, mul_zero, entries, Matrix.zero_apply]

omit C [Fintype I] [DecidableEq I] in
private theorem pairPinChart : K₂ = (K ⊗ₖ K).submatrix (Fin.appendEquiv 2 2).symm id := by
  ext x p
  let e := Fin.appendEquiv (α := Colour) 2 2
  obtain ⟨⟨u, v⟩, rfl⟩ := e.surjective x
  change (if e (u, v) = e (pins p.1, pins p.2) then (1 : ℂ) else 0) = (K ⊗ₖ K) (e.symm (e (u, v))) p
  rw [Equiv.symm_apply_apply, Matrix.kronecker_apply]
  simp only [physicalPinChart, Matrix.of_apply, e.injective.eq_iff, Prod.mk.injEq]
  by_cases first : u = pins p.1 <;> by_cases second : v = pins p.2 <;> simp [first, second]

omit C [DecidableEq I] in
private theorem pairInclusion_read {A : Type} (B : Matrix (I × I) A ℂ) :
    codePairInclusion (K * B) 2 = (K₂ * (B ⊗ₖ B)).submatrix id (CodeDiagramSeed.codePairEquiv A).symm := by
  let e := Fin.appendEquiv (α := Colour) 2 2
  have actual : K₂ * (B ⊗ₖ B) = ((K * B) ⊗ₖ (K * B)).submatrix e.symm id := by
    rw [pairPinChart (colour := colour), Matrix.mul_kronecker_mul]
    exact Matrix.submatrix_mul_equiv (K ⊗ₖ K) (B ⊗ₖ B) e.symm (Equiv.refl ((I × I) × (I × I))) id
  rw [actual, ← codePairInclusion_concatenate (K * B) 1 1, codePairInclusion_one]
  rfl

private theorem codeProduct_numbered_sandwich (anchor : Atom) (S : CodeDiagramSeed Atom) :
    let B := C.codeAtomProbeChart anchor
    let J := C.physicalCodeAtomProbeChart anchor
    K * (B * numberedCopy S * (B ⊗ₖ B)ᴴ) * K₂ᴴ =
      codePairInclusion J 1 * S.mul * (codePairInclusion J 2)ᴴ := by
  let B := C.codeAtomProbeChart anchor
  let J := C.physicalCodeAtomProbeChart anchor
  let J₂ := K₂ * (B ⊗ₖ B)
  let e := Equiv.funUnique (Fin 1) Atom
  let t := CodeDiagramSeed.codePairEquiv Atom
  have one : codePairInclusion J 1 = J.submatrix id e := codePairInclusion_one J
  have two : codePairInclusion J 2 = J₂.submatrix id t.symm := pairInclusion_read (colour := colour) B
  have full : (numberedCopy S).submatrix e t.symm = S.mul := by
    ext x y
    change S.mul (e.symm (e x)) (t (t.symm y)) = S.mul x y
    rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  have middle : (J * numberedCopy S).submatrix (Equiv.refl _) t.symm = codePairInclusion J 1 * S.mul := by
    rw [one, ← full]
    exact (Matrix.submatrix_mul_equiv _ _ (Equiv.refl _) e t.symm).symm
  calc
    _ = ((J * numberedCopy S) * J₂ᴴ).submatrix (Equiv.refl _) (Equiv.refl _) := by
      change K * (B * numberedCopy S * (B ⊗ₖ B)ᴴ) * K₂ᴴ =
        (K * B * numberedCopy S) * (K₂ * (B ⊗ₖ B))ᴴ
      rw [Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    _ = (J * numberedCopy S).submatrix (Equiv.refl _) t.symm * J₂ᴴ.submatrix t.symm (Equiv.refl _) :=
      (Matrix.submatrix_mul_equiv _ _ (Equiv.refl _) t.symm (Equiv.refl _)).symm
    _ = _ := by rw [middle, two, Matrix.conjTranspose_submatrix]; rfl

/-- The actual wire, middle cap and three placed projectors give the
normalized multiplication of the literal code at the original cut. -/
theorem exists_nativeCodePairProduct_withScale (anchor : Atom) (S : CodeDiagramSeed Atom)
    (copyRead : CodeDiagramWord.CopyRead S) (complete : ∀ x, shoreSide x = side → x ∈ Set.range colour)
    (wire : UniformNeutralMarkedOperator R side 1 1) (s : P.field.K) (sLive : s ≠ 0)
    (identity : ∀ i j : I, wire.table (fun _ => colour i) (fun _ => colour j) = if i = j then s else 0) :
    ∃ G : SupportedNeutralOperator (R := R) (side := side) embed
      (codePairInclusion (C.physicalCodeAtomProbeChart anchor) 2)
      (codePairInclusion (C.physicalCodeAtomProbeChart anchor) 1) S.mul,
      ∃ price : P.field.K, price ≠ 0 ∧ G.scale = embed price * (C.codeAtomLength anchor)⁻¹ := by
  obtain ⟨G, t, tLive, read⟩ := C.codePlacement
  let B := C.codeAtomProbeChart anchor
  let Q := C.split.commutantChannel
  let α := C.codeAtomLength anchor
  let H := placedSaturatedRightReader wire G G
  let scale := t * s^3 * (t * t)
  let J := C.physicalCodeAtomProbeChart anchor
  let M : Matrix (I × I) ((I × I) × (I × I)) ℂ := matrixHostProductMatrix
  have αLive : α ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by exact_mod_cast C.split.size_pos anchor)).ne'
  have live : scale ≠ 0 := mul_ne_zero (mul_ne_zero tLive (pow_ne_zero _ sLive)) (mul_ne_zero tLive tLive)
  have word : U = fun _ => side := by funext i; fin_cases i <;> rfl
  have pairWord : Fin.append U U = fun _ => side := by funext i; fin_cases i <;> rfl
  let placed : UniformNeutralMarkedOperator R side 4 2 := H.castWordsAndCurrents pairWord word rfl rfl
  have numbered := placedSaturatedRightReader_table colour embed wire G G complete s t t Q Q identity read read
  have table : H.table.map embed = embed scale • (K * (Q * M * (Q ⊗ₖ Q)) * K₂ᴴ) :=
    H.table_map_numberedSupport pairPins pins
      (physicalMatrixProductPins_complete colour complete) (physicalChannelNumbering_complete colour complete)
      embed _ scale numbered
  have projection : B * Bᴴ = Q := C.codeAtomProbeChart_projection anchor
  have pairProjection : Q ⊗ₖ Q = (B ⊗ₖ B) * (B ⊗ₖ B)ᴴ := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, projection]
  have output : Q * B = B := by
    rw [← projection, Matrix.mul_assoc, C.codeAtomProbeChart_isometry anchor, Matrix.mul_one]
  have selected : Q * M * (Q ⊗ₖ Q) =
      α⁻¹ • (B * numberedCopy S * (B ⊗ₖ B)ᴴ) := by
    calc
      _ = Q * (M * (B ⊗ₖ B)) * (B ⊗ₖ B)ᴴ := by
        rw [pairProjection]
        simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [C.hostProduct_atomChart anchor S copyRead, Matrix.mul_smul, ← Matrix.mul_assoc Q B,
          output, Matrix.smul_mul]
  refine ⟨⟨placed, embed scale * α⁻¹, mul_ne_zero ((map_ne_zero embed).mpr live) (inv_ne_zero αLive), ?_⟩,scale,live,rfl⟩
  change placed.table.map embed = (embed scale * α⁻¹) •
    (codePairInclusion J 1 * S.mul * (codePairInclusion J 2)ᴴ)
  dsimp only [placed]
  rw [table_castWordsAndCurrents, table, selected, Matrix.mul_smul, Matrix.smul_mul,
    smul_smul, C.codeProduct_numbered_sandwich anchor S]

/-- The same normalized product as a supported operator. -/
theorem exists_nativeCodePairProduct (anchor : Atom) (S : CodeDiagramSeed Atom)
    (copyRead : CodeDiagramWord.CopyRead S) (complete : ∀ x, shoreSide x = side → x ∈ Set.range colour)
    (wire : UniformNeutralMarkedOperator R side 1 1) (s : P.field.K) (sLive : s ≠ 0)
    (identity : ∀ i j : I, wire.table (fun _ => colour i) (fun _ => colour j) = if i = j then s else 0) :
    Nonempty (SupportedNeutralOperator (R := R) (side := side) embed
      (codePairInclusion (C.physicalCodeAtomProbeChart anchor) 2)
      (codePairInclusion (C.physicalCodeAtomProbeChart anchor) 1) S.mul) := by
  obtain ⟨G,_,_,_⟩ := C.exists_nativeCodePairProduct_withScale anchor S copyRead complete wire s sLive identity
  exact ⟨G⟩

/-- The original paid product gives the true COPY on its
original ordered chart. If the fixed atom length is in the
coefficient field, its inverse is a single fixed field price. -/
theorem exists_paidOriginalCodeCopy (anchor : Atom) (S : CodeDiagramSeed Atom)
    (copyRead : CodeDiagramWord.CopyRead S)
    (control : CheckerboardEncoderControl R side colour embed)
    (root : P.field.K) (rootRead : embed root = C.codeAtomLength anchor) :
    ∃ H : MarkedRectangularOperator R U (Fin.append U U) 0 0,
      ∃ price : P.field.K, price ≠ 0 ∧ H.table.map embed = embed price •
        (orderedProductChart (C.physicalCodeAtomProbeChart anchor) (C.physicalCodeAtomProbeChart anchor) *
          (SymPlGH.CopyPartition.coordinateCopy (C := Atom)) * (C.physicalCodeAtomProbeChart anchor)ᴴ) := by
  obtain ⟨G,c,live,pay⟩ := C.exists_nativeCodePairProduct_withScale anchor S copyRead control.complete
    control.wire control.wireScale control.wireScale.ne_zero control.readWire
  let J := C.physicalCodeAtomProbeChart anchor
  let B := C.codeAtomProbeChart anchor
  let Δ := SymPlGH.CopyPartition.coordinateCopy (C := Atom)
  have e : numberedCopy S = Δᴴ := by
    ext x ⟨a,b⟩
    rw [numberedCopy_apply S copyRead]
    by_cases h : a = x ∧ b = x <;>
      simp [Δ,SymPlGH.CopyPartition.coordinateCopy,h]
  have prod : codePairInclusion J 1 * S.mul * (codePairInclusion J 2)ᴴ =
      J * Δᴴ * (orderedProductChart J J)ᴴ := by
    rw [← C.codeProduct_numbered_sandwich anchor S,e]
    change K * (B * Δᴴ * (B ⊗ₖ B)ᴴ) * K₂ᴴ = (K * B) * Δᴴ * (orderedProductChart (K * B) (K * B))ᴴ
    have chart : orderedProductChart (K * B) (K * B) = K₂ * (B ⊗ₖ B) := by
      change ((K * B) ⊗ₖ (K * B)).submatrix (Fin.appendEquiv 2 2).symm id = _
      rw [pairPinChart (colour := colour),Matrix.mul_kronecker_mul]
      exact (Matrix.submatrix_mul_equiv (K ⊗ₖ K) (B ⊗ₖ B) (Fin.appendEquiv 2 2).symm
        (Equiv.refl ((I × I) × (I × I))) id).symm
    first | rw [chart,Matrix.conjTranspose_mul] | (rw [chart]; dsimp only; rw [Matrix.conjTranspose_mul])
    simp only [Matrix.mul_assoc]
  have word : (fun _ : Fin 2 => side) = U := by funext i; fin_cases i <;> rfl
  have pair : (fun _ : Fin 4 => side) = Fin.append U U := by funext i; fin_cases i <;> rfl
  let H := (G.placed.adjoint control.mirror).castWordsAndCurrents word pair rfl rfl
  have aLive : C.codeAtomLength anchor ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by exact_mod_cast C.split.size_pos anchor)).ne'
  have rootLive : root ≠ 0 := (map_ne_zero embed).mp (rootRead.symm ▸ aLive)
  let price := control.conjugate (c / root)
  have priceLive : price ≠ 0 := (map_ne_zero control.conjugate).mpr (div_ne_zero live rootLive)
  have fieldPay : G.scale = embed (c / root) := by
    rw [pay,map_div₀,rootRead,div_eq_mul_inv]
  refine ⟨H,price,priceLive,?_⟩
  dsimp only [H]
  have read := G.read
  change G.placed.table.map embed = G.scale • (codePairInclusion J 1 * S.mul * (codePairInclusion J 2)ᴴ) at read
  rw [prod,fieldPay] at read
  rw [table_castWordsAndCurrents, G.placed.table_map_adjoint control.mirror embed control.edge control.left control.right,
    read,Matrix.conjTranspose_smul, ← control.compatible]
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
  rfl

end SymPlGH.TwoSorted.NativeUniformCodeModel
