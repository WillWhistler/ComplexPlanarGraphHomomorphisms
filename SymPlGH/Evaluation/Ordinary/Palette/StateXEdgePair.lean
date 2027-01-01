module

public import SymPlGH.Evaluation.Ordinary.Palette.StateAExchange
public import SymPlGH.Evaluation.Ordinary.Palette.StateXSource

/-!
# The edge of an odd strand as a product on its pair

Theorem 17.23 (`T* vec(U) = R* Ω_A`, by Lemma 17.7). In class coordinates the
edge of an odd strand is `U = S / s`.

* On `X` the chart `j` intertwines `U` with `Ũ = s m(R* Ω_A ⊗ ·)`, left multiplication by the host state in the host
  product `m = (μ ⊗ μ)(1 ⊗ R* ⊗ 1)` of the pair (`edgeTilde_oddIso`, `oddIso_edgeTilde`, `edgeTilde_eq_hostMul'`).
* On the dual the chart intertwines `U` with right multiplication by the cup `Ω_A = μ* η` in the mirror product
  `(μ ⊗ μ)(1 ⊗ R ⊗ 1)` (`edgeDualTilde_oddDualIso`, `oddDualIso_edgeDualTilde`, `edgeDualTilde_eq_hostMulR`): its
  entries are `s R((a, d), (b, d)) = S(a, d) S̄(a, b) S(b, d) / s`.

In the palette these multiplications are diagrams of the product, the unit and the crossing of the strand
(`edgePairDiag`, `stateExp_edgePairDiag_true`, `stateExp_edgePairDiag_false`), and the edge passes the read
projections into and back from the pair as `s` times them (`edge_pairOpen_route`, `pairClose_edge_route`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Frames
open scoped BigOperators Matrix Kronecker

section Host

variable {n : ℕ} (D : TriangleData n) (φ : Fin n → ℂ)

/-- The edge tilde intertwines the odd strand embedding with the scaled host matrix. -/
theorem edgeTilde_oddIso : edgeTilde D * oddIso D φ = oddIso D φ * (D.scale⁻¹ • D.H) := by
  ext ⟨o₁, o₂⟩ C
  odd_simp [edgeTilde, oddIso, Matrix.smul_apply, smul_eq_mul]
  linear_combination (star (D.H o₁ o₂) * (D.scale⁻¹ * D.H o₁ C) * φ o₂) * D.entry_unit C o₂

/-- The adjoint odd strand embedding intertwines the edge tilde with the scaled host matrix. -/
theorem oddIso_edgeTilde : (oddIso D φ)ᴴ * edgeTilde D = (D.scale⁻¹ • D.H) * (oddIso D φ)ᴴ := by
  ext C ⟨a, b⟩
  odd_simp [edgeTilde, oddIso, Matrix.smul_apply, smul_eq_mul]
  simp only [star_star]
  linear_combination (star (φ b) * D.H a b * (D.scale⁻¹ * D.H C a)) * D.entry_unit C b

/-- The dual edge tilde intertwines the dual odd embedding with the scaled host matrix. -/
theorem edgeDualTilde_oddDualIso : edgeDualTilde D * oddDualIso D φ = oddDualIso D φ * (D.scale⁻¹ • D.H) := by
  ext ⟨o₁, o₂⟩ C
  odd_simp [edgeDualTilde, edgeTilde, oddDualIso, Matrix.smul_apply, smul_eq_mul]
  linear_combination (D.H o₂ o₁ * star (φ o₁) * D.scale⁻¹ * D.H C o₂) * D.entry_unit C o₁ +
    (D.H o₂ o₁ * star (φ o₁) * D.scale⁻¹) * D.symmetric C o₂

/-- The adjoint dual odd embedding intertwines the dual edge tilde with the scaled host matrix. -/
theorem oddDualIso_edgeDualTilde :
    (oddDualIso D φ)ᴴ * edgeDualTilde D = (D.scale⁻¹ • D.H) * (oddDualIso D φ)ᴴ := by
  ext C ⟨a, b⟩
  odd_simp [edgeDualTilde, edgeTilde, oddDualIso, Matrix.smul_apply, smul_eq_mul]
  simp only [star_star]
  linear_combination (φ a * star (D.H b a) * D.scale⁻¹ * D.H b C) * D.entry_unit C a +
    (star (D.H b a) * φ a * D.scale⁻¹) * D.symmetric b C

/-- **The mirror host product of the even pair**, `(μ ⊗ μ)(1 ⊗ R ⊗ 1)`: `(a, b) (c, d) ↦ R((a, d), (b, c)) (a, d)`. -/
def hostMulR : Matrix (Fin n × Fin n) ((Fin n × Fin n) × (Fin n × Fin n)) ℂ :=
  fun o q => if o.1 = q.1.1 ∧ o.2 = q.2.2 then fourCycle D (q.1.1, q.2.2) (q.1.2, q.2.1) else 0

/-- **The edge on the reversed pair is right multiplication by the cup** `Ω_A` in the mirror host product. -/
theorem edgeDualTilde_eq_hostMulR :
    edgeDualTilde D = D.scale • (hostMulR D * (((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) ⊗ₖ classDiag (n := n)) *
      (ofEquiv (Equiv.prodUnique (Fin n × Fin n) Unit))ᴴ)) := by
  ext ⟨o₁, o₂⟩ ⟨p₁, p₂⟩
  simp only [edgeDualTilde, edgeTilde, hostMulR, classDiag, fourCycle, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, ofEquiv_adj, ofEquiv_apply,
    Fintype.sum_prod_type]
  simp only [Equiv.prodUnique_symm_apply, Prod.mk.injEq, ite_and, ite_mul, mul_ite, zero_mul, mul_zero, mul_one,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero,
    PUnit.default_eq_unit, Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_smul]
  by_cases h : o₁ = p₁
  · subst h
    simp only [ite_true]
    rw [D.diagonal_one o₂, star_one, mul_one, D.symmetric o₁ o₂, D.symmetric o₁ p₂, ← D.scale_sq]
    have hs := D.scale_ne_zero
    field_simp
  · simp [h, Ne.symm h]

/-- The host unit column is the adjoint four-cycle applied to the class diagonal. -/
theorem hostUnitCol_eq : hostUnitCol D = (fourCycle D)ᴴ * classDiag (n := n) := by
  ext x u
  read_simp [hostUnitCol, hostUnitState, classDiag]

/-- The host product as the products of the two strands around the adjoint crossing of the middle strands. -/
theorem hostMul_eq : hostMul D =
    ((classCopy (n := n))ᴴ ⊗ₖ (classCopy (n := n))ᴴ) *
        (ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n × Fin n)))ᴴ *
        ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n))) *
        ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ ((fourCycle D)ᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))) *
        ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n)))ᴴ) *
        ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n × Fin n)) := by
  ext ⟨o₁, o₂⟩ ⟨⟨p, q⟩, ⟨a, b⟩⟩
  read_simp [hostMul, ofEquiv_adj, classCopy]
  split_ifs <;> simp_all

/-- The mirror host product as the products of the two strands around the crossing of the middle strands. -/
theorem hostMulR_eq : hostMulR D =
    ((classCopy (n := n))ᴴ ⊗ₖ (classCopy (n := n))ᴴ) *
        (ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n × Fin n)))ᴴ *
        ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n))) *
        ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (fourCycle D ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))) *
        ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n)))ᴴ) *
        ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n × Fin n)) := by
  ext ⟨o₁, o₂⟩ ⟨⟨p, q⟩, ⟨a, b⟩⟩
  read_simp [hostMulR, ofEquiv_adj, classCopy]
  split_ifs <;> simp_all

/-- The host multiplication through the class copy. -/
theorem hostMul_eq' : hostMul D =
    ((classCopy (n := n))ᴴ ⊗ₖ (classCopy (n := n))ᴴ) *
      ((ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n × Fin n)))ᴴ *
        ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n))) *
        ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ ((fourCycle D)ᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))) *
        ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n)))ᴴ) *
        ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n × Fin n))) := by
  rw [hostMul_eq]
  simp only [Matrix.mul_assoc]

/-- The right host multiplication through the class copy. -/
theorem hostMulR_eq' : hostMulR D =
    ((classCopy (n := n))ᴴ ⊗ₖ (classCopy (n := n))ᴴ) *
      ((ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n × Fin n)))ᴴ *
        ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n))) *
        ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (fourCycle D ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))) *
        ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n)))ᴴ) *
        ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n × Fin n))) := by
  rw [hostMulR_eq]
  simp only [Matrix.mul_assoc]

/-- **The edge on `X` is left multiplication by the host state `R* Ω_A`** in the host product, as a product of
matrices. -/
theorem edgeTilde_eq_hostMul' : edgeTilde D = D.scale • (hostMul D *
    ((hostUnitCol D ⊗ₖ (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)) *
      (ofEquiv (Equiv.uniqueProd (Fin n × Fin n) Unit))ᴴ)) := by
  rw [edgeTilde_eq_hostMul]
  ext ⟨o₁, o₂⟩ ⟨a, b⟩
  have hU : ∀ x : Fin n × Fin n, ((Equiv.uniqueProd (Fin n × Fin n) Unit).symm x).2 = x := fun _ => rfl
  read_simp [hostUnitCol, ofEquiv_adj, Matrix.smul_apply, smul_eq_mul, hU]

end Host

end SymPlGH.Evaluation.Ordinary

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Frames
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter CompiledRole LineLetter)
open scoped Matrix Kronecker

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))

/-- **The cup of the strand**, `Ω_A = μ* η`, as a diagram of the palette. -/
def cupStrandDiag : Diagram (statePalette P words).Gen .empty (.tensor αA αA) :=
  .comp (.gen (unitAGen P words)) (.adjoint (.gen (mulAGen P words)))

/-- **The host state** `R* Ω_A` (Lemma 17.7) as a diagram of the palette. -/
def hostUnitDiag : Diagram (statePalette P words).Gen .empty (.tensor αA αA) :=
  .comp (cupStrandDiag P words) (.adjoint (.gen (crossAAGen P words)))

/-- **The host product of the even pair through a crossing** `c`: `(μ ⊗ μ)(1 ⊗ c ⊗ 1)`. -/
def pairMulDiag (c : Diagram (statePalette P words).Gen (.tensor αA αA) (.tensor αA αA)) :
    Diagram (statePalette P words).Gen (.tensor (.tensor αA αA) (.tensor αA αA)) (.tensor αA αA) :=
  .comp (GeneratedReading.routeDiag αA αA c) (.tensor (.gen (mulAGen P words)) (.gen (mulAGen P words)))

/-- **The edge of an odd strand as a product on its pair**: on `X` left multiplication by `R* Ω_A` in
`(μ ⊗ μ)(1 ⊗ R* ⊗ 1)`, on the dual right multiplication by `Ω_A` in `(μ ⊗ μ)(1 ⊗ R ⊗ 1)`, each up to the scale. -/
def edgePairDiag : Bool → Diagram (statePalette P words).Gen (.tensor αA αA) (.tensor αA αA)
  | true => .comp (.adjoint (.unitL (.tensor αA αA)))
      (.comp (.tensor (hostUnitDiag P words) (.id (.tensor αA αA)))
        (pairMulDiag P words (.adjoint (.gen (crossAAGen P words)))))
  | false => .comp (.adjoint (.unitR (.tensor αA αA)))
      (.comp (.tensor (.id (.tensor αA αA)) (cupStrandDiag P words))
        (pairMulDiag P words (.gen (crossAAGen P words))))

/-! ## The expansions of the pieces -/

/-- A fourfold Kronecker product of identities is the identity. -/
theorem one_kron_one₄ {a b c e : Type} [Fintype a] [Fintype b] [Fintype c] [Fintype e] [DecidableEq a]
    [DecidableEq b] [DecidableEq c] [DecidableEq e] [DecidableEq (a × b)] [DecidableEq (c × e)]
    [DecidableEq ((a × b) × (c × e))] :
    ((1 : Matrix a a ℂ) ⊗ₖ (1 : Matrix b b ℂ)) ⊗ₖ ((1 : Matrix c c ℂ) ⊗ₖ (1 : Matrix e e ℂ)) = 1 := by
  ext ⟨⟨i, j⟩, k, l⟩ ⟨⟨i', j'⟩, k', l'⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

/-- A matrix times an identity factor is itself. -/
theorem mul_eq_self_of {α β : Type} [Fintype β] [DecidableEq β] (A : Matrix α β ℂ) (S : Matrix β β ℂ) (h : S = 1) :
    A * S = A := by
  rw [h, Matrix.mul_one]

/-- A matrix sandwiched between identity factors is itself. -/
theorem sandwich_eq_self {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (S₁ : Matrix α α ℂ)
    (A : Matrix α β ℂ) (S₂ : Matrix β β ℂ) (h₁ : S₁ = 1) (h₂ : S₂ = 1) : S₁ * A * S₂ = A := by
  rw [h₁, h₂, Matrix.one_mul, Matrix.mul_one]

/-- The state expansion of the associator on three strand letters. -/
theorem stateExp_assoc_A3 :
    stateExp P words ((statePalette P words).read' (.assoc αA αA αA)) =
      ofEquiv (Equiv.prodAssoc (Fin L.order) (Fin L.order) (Fin L.order)) := by
  rw [stateExp_read'_assoc, stateRange_even]
  exact mul_eq_self_of _ _ one_kron_one₃

/-- The state expansion of the associator on four strand letters. -/
theorem stateExp_assoc_A4 :
    stateExp P words ((statePalette P words).read' (.assoc αA αA (.tensor αA αA))) =
      ofEquiv (Equiv.prodAssoc (Fin L.order) (Fin L.order) (Fin L.order × Fin L.order)) := by
  rw [stateExp_read'_assoc, stateRange_tensor, stateRange_even]
  exact mul_eq_self_of _ _ one_kron_one₄

/-- The state expansion of the identity of the strand is the identity. -/
theorem stateExp_id_A : stateExp P words ((statePalette P words).read' (.id αA)) =
    (1 : Matrix (Fin L.order) (Fin L.order) ℂ) := by
  rw [stateExp_read'_id, stateRange_even]
  rfl

/-- The state expansion of the identity of two strand letters is the identity. -/
theorem stateExp_id_AA : stateExp P words ((statePalette P words).read' (.id (.tensor αA αA))) =
    (1 : Matrix (Fin L.order × Fin L.order) (Fin L.order × Fin L.order) ℂ) := by
  rw [stateExp_read'_id, stateRange_tensor, stateRange_even]
  spread_one

/-- The state expansion of the strand multiplication is the class copy formula. -/
theorem stateExp_gen_mulA : stateExp P words ((statePalette P words).read' (.gen (mulAGen P words))) =
    (classCopy (n := L.order))ᴴ := by
  rw [stateExp_read'_gen, stateRange_tensor, stateRange_even, mulAGen_val]
  exact sandwich_eq_self _ _ _ (by spread_one) (by spread_one)

/-- The state expansion of the strand crossing is the four-cycle. -/
theorem stateExp_gen_crossAA : stateExp P words ((statePalette P words).read' (.gen (crossAAGen P words))) =
    fourCycle P.tri := by
  rw [stateExp_read'_gen, stateRange_tensor, stateRange_even, crossAAGen_val]
  exact sandwich_eq_self _ _ _ (by spread_one) (by spread_one)

/-- The state expansion of the left unitor of two strand letters. -/
theorem stateExp_unitL_AA : stateExp P words ((statePalette P words).read' (.unitL (.tensor αA αA))) =
    ofEquiv (Equiv.uniqueProd (Fin L.order × Fin L.order) Unit) := by
  rw [stateExp_read'_unitL, stateRange_tensor, stateRange_even]
  exact mul_eq_self_of _ _ (by spread_one)

/-- The state expansion of the right unitor of two strand letters. -/
theorem stateExp_unitR_AA : stateExp P words ((statePalette P words).read' (.unitR (.tensor αA αA))) =
    ofEquiv (Equiv.prodUnique (Fin L.order × Fin L.order) Unit) := by
  rw [stateExp_read'_unitR, stateRange_tensor, stateRange_even]
  exact mul_eq_self_of _ _ one_kron_one₃

/-- With the identity factors `T = 1` and `V = 1`, the host form of the strand cup is the class
    diagonal. -/
theorem cupStrand_host {n : ℕ} (S₁ S₂ : Matrix (Fin n) (Fin n) ℂ) (T : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)
    (V : Matrix Unit Unit ℂ) (h₁ : S₁ = 1) (h₂ : S₂ = 1) (hT : T = 1) (hV : V = 1) :
    (S₁ * (classCopy (n := n))ᴴ * T)ᴴ * (S₂ * unitMatrix (n := n) * V) = classDiag (n := n) := by
  subst h₁ h₂ hT hV
  rw [Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, conjTranspose_conjTranspose]
  exact classCopy_mul_unitMatrix

/-- The state expansion of the strand cup diagram. -/
theorem stateExp_cupStrandDiag : stateExp P words ((statePalette P words).read' (cupStrandDiag P words)) =
    classDiag (n := L.order) := by
  simp only [cupStrandDiag, stateExp_read'_comp, stateExp_read'_adjoint, stateExp_read'_gen, stateRange_tensor,
    stateRange_even, stateRange_empty, mulAGen_val, unitAGen_val]
  exact cupStrand_host _ _ _ _ (by spread_one) (by spread_one) (by spread_one) (by spread_one)

/-- The state expansion of the host unit diagram is the host unit column. -/
theorem stateExp_hostUnitDiag : stateExp P words ((statePalette P words).read' (hostUnitDiag P words)) =
    hostUnitCol P.tri := by
  simp only [hostUnitDiag, stateExp_read'_comp, stateExp_read'_adjoint, stateExp_cupStrandDiag,
    stateExp_gen_crossAA]
  exact (hostUnitCol_eq P.tri).symm

/-- The state expansion of the pair multiplication diagram with the adjoint crossing. -/
theorem stateExp_pairMulDiag_adjoint :
    stateExp P words ((statePalette P words).read' (pairMulDiag P words (.adjoint (.gen (crossAAGen P words))))) =
      hostMul P.tri := by
  simp only [pairMulDiag, GeneratedReading.routeDiag, stateExp_read'_comp, stateExp_read'_tensor,
    stateExp_read'_adjoint, stateExp_assoc_A3, stateExp_assoc_A4, stateExp_id_A, stateExp_gen_mulA,
    stateExp_gen_crossAA]
  exact (hostMul_eq' P.tri).symm

/-- The state expansion of the pair multiplication diagram with the crossing. -/
theorem stateExp_pairMulDiag :
    stateExp P words ((statePalette P words).read' (pairMulDiag P words (.gen (crossAAGen P words)))) =
      hostMulR P.tri := by
  simp only [pairMulDiag, GeneratedReading.routeDiag, stateExp_read'_comp, stateExp_read'_tensor,
    stateExp_read'_adjoint, stateExp_assoc_A3, stateExp_assoc_A4, stateExp_id_A, stateExp_gen_mulA,
    stateExp_gen_crossAA]
  exact (hostMulR_eq' P.tri).symm

/-- **The edge on `X` is left multiplication by `R* Ω_A` on the pair**, up to the scale (`edgeTilde_eq_hostMul`). -/
theorem stateExp_edgePairDiag_true :
    stateExp P words ((statePalette P words).read' (edgePairDiag P words true)) = P.tri.scale⁻¹ • edgeTilde P.tri := by
  simp only [edgePairDiag, stateExp_read'_comp, stateExp_read'_tensor, stateExp_read'_adjoint,
    stateExp_hostUnitDiag, stateExp_id_AA, stateExp_unitL_AA, stateExp_pairMulDiag_adjoint]
  rw [edgeTilde_eq_hostMul' P.tri, smul_smul, inv_mul_cancel₀ P.tri.scale_ne_zero, one_smul]
  exact Matrix.mul_assoc _ _ _

/-- **The edge on the dual is right multiplication by `Ω_A` in the mirror product**, up to the scale. -/
theorem stateExp_edgePairDiag_false :
    stateExp P words ((statePalette P words).read' (edgePairDiag P words false)) =
      P.tri.scale⁻¹ • edgeDualTilde P.tri := by
  simp only [edgePairDiag, stateExp_read'_comp, stateExp_read'_tensor, stateExp_read'_adjoint,
    stateExp_cupStrandDiag, stateExp_id_AA, stateExp_unitR_AA, stateExp_pairMulDiag]
  rw [edgeDualTilde_eq_hostMulR, smul_smul, inv_mul_cancel₀ P.tri.scale_ne_zero, one_smul]
  exact Matrix.mul_assoc _ _ _

/-! ## The edge through the read projection of the pair -/

/-- The state expansion is homogeneous. -/
theorem stateExp_smul {X Y : Word (PLetter L.period)} (c : ℂ) (f : Mat (statePalette P words).dim X Y) :
    stateExp P words (c • f) = c • stateExp P words f := by
  unfold stateExp
  rw [Matrix.mul_smul, Matrix.smul_mul]

/-- The host form of opening the edge. -/
theorem edgeOpen_host {n : ℕ} (J : Matrix (Fin n × Fin n) (Fin n) ℂ) (hJ : Jᴴ * J = 1) (V : Matrix (Fin n) (Fin n) ℂ)
    (E : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) (hE : E * J = J * V) (s : ℂ) (hs : s ≠ 0)
    (S S' T T' : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) (hS : S = 1) (hS' : S' = 1)
    (hT : T = 1) (hT' : T' = 1) :
    S * (J * Jᴴ) * T * (J * V * Jᴴ) = s • ((s⁻¹ • E) * (S' * (J * Jᴴ) * T')) := by
  subst hS hS' hT hT'
  rw [Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hs, one_smul]
  simp only [Matrix.one_mul, Matrix.mul_one]
  calc J * Jᴴ * (J * V * Jᴴ) = J * (Jᴴ * J) * V * Jᴴ := by simp only [Matrix.mul_assoc]
    _ = J * V * Jᴴ := by rw [hJ, Matrix.mul_one]
    _ = E * J * Jᴴ := by rw [hE]
    _ = E * (J * Jᴴ) := Matrix.mul_assoc _ _ _

/-- The host form of closing the edge. -/
theorem closeEdge_host {n : ℕ} (J : Matrix (Fin n × Fin n) (Fin n) ℂ) (hJ : Jᴴ * J = 1) (V : Matrix (Fin n) (Fin n) ℂ)
    (E : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) (hE : Jᴴ * E = V * Jᴴ) (s : ℂ) (hs : s ≠ 0)
    (S S' T T' : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) (hS : S = 1) (hS' : S' = 1)
    (hT : T = 1) (hT' : T' = 1) :
    J * V * Jᴴ * (T * (J * Jᴴ) * S) = s • ((T' * (J * Jᴴ) * S') * (s⁻¹ • E)) := by
  subst hS hS' hT hT'
  rw [Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hs, one_smul]
  simp only [Matrix.one_mul, Matrix.mul_one]
  calc J * V * Jᴴ * (J * Jᴴ) = J * V * (Jᴴ * J) * Jᴴ := by simp only [Matrix.mul_assoc]
    _ = J * (V * Jᴴ) := by rw [hJ, Matrix.mul_one, Matrix.mul_assoc]
    _ = J * (Jᴴ * E) := by rw [hE]
    _ = J * Jᴴ * E := (Matrix.mul_assoc _ _ _).symm

/-- **The edge of an odd strand through the read projection into its pair** (Theorem 17.23: `j` intertwines
`U` with the product on the pair): `U ≫ P_X = P_X ≫ s Ũ`. -/
theorem edge_pairOpen_route (o : Bool) :
    (statePalette P words).read' (.comp (edgeDiagS P words o) (.gen (pairOpenG P words o))) =
      P.tri.scale • (statePalette P words).read' (.comp (.gen (pairOpenG P words o)) (edgePairDiag P words o)) := by
  apply stateExp_injective
  rw [stateExp_smul]
  simp only [stateExp_read'_comp, stateExp_read'_gen, stateExp_edgeDiagS, stateRange_tensor, stateRange_even,
    stateRange_odd, pairOpenG_val']
  cases o
  · rw [stateExp_edgePairDiag_false]
    exact edgeOpen_host (oddChartOf P false) (oddChartOf_iso P false) (sourceMat P.tri) (edgeDualTilde P.tri)
      (edgeDualTilde_oddDualIso P.tri P.φ₀) P.tri.scale P.tri.scale_ne_zero _ _ _ _ (by spread_one) (by spread_one)
      rfl rfl
  · rw [stateExp_edgePairDiag_true]
    exact edgeOpen_host (oddChartOf P true) (oddChartOf_iso P true) (sourceMat P.tri) (edgeTilde P.tri)
      (edgeTilde_oddIso P.tri P.φ₀) P.tri.scale P.tri.scale_ne_zero _ _ _ _ (by spread_one) (by spread_one) rfl rfl

/-- **The edge of an odd strand through the read projection back from its pair**: `P_X ≫ U = s Ũ ≫ P_X`. -/
theorem pairClose_edge_route (o : Bool) :
    (statePalette P words).read' (.comp (.gen (pairCloseG P words o)) (edgeDiagS P words o)) =
      P.tri.scale • (statePalette P words).read' (.comp (edgePairDiag P words o) (.gen (pairCloseG P words o))) := by
  apply stateExp_injective
  rw [stateExp_smul]
  simp only [stateExp_read'_comp, stateExp_read'_gen, stateExp_edgeDiagS, stateRange_tensor, stateRange_even,
    stateRange_odd, pairCloseG_val']
  cases o
  · rw [stateExp_edgePairDiag_false]
    exact closeEdge_host (oddChartOf P false) (oddChartOf_iso P false) (sourceMat P.tri) (edgeDualTilde P.tri)
      (oddDualIso_edgeDualTilde P.tri P.φ₀) P.tri.scale P.tri.scale_ne_zero _ _ _ _ (by spread_one) (by spread_one)
      rfl rfl
  · rw [stateExp_edgePairDiag_true]
    exact closeEdge_host (oddChartOf P true) (oddChartOf_iso P true) (sourceMat P.tri) (edgeTilde P.tri)
      (oddIso_edgeTilde P.tri P.φ₀) P.tri.scale P.tri.scale_ne_zero _ _ _ _ (by spread_one) (by spread_one) rfl rfl

end SymPlGH.Evaluation.Ordinary.Palette
