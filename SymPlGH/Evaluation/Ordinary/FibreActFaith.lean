module

public import SymPlGH.Evaluation.Ordinary.FermionPairOddGen
public import SymPlGH.Evaluation.Ordinary.FermionPairNeutralAlg
public import SymPlGH.Evaluation.Ordinary.EdgeOddGen

/-!
# Faithfulness of an action through the cup of a module

See Lemma 17.20.

Let `act : N ⊗ Y → Y` be an action in a regular fibre and `ω : 𝟙 → Y ⊗ Y'` a cup, and let the curried action
`cup = (act ⊗ 1) α⁻¹ (1 ⊗ ω) ρ⁻¹ : N → Y ⊗ Y'` be an isometry up to a nonzero scalar. In the fibre the cup of a
vector `w` of `N` at a label `a` is the left multiplication by `w` applied to the components of the cup of `Y`, so it
vanishes when the left multiplication by `w` vanishes on every `Y(a, c)`; then `w` vanishes
(`eq_zero_of_leftMulMat_eq_zero`). A unital associative action absorbs the read projection on its input
(`leftMulMat_mul_map_unit`), so the left multiplication vanishes as soon as it vanishes on the range of the read
projection (`eq_zero_of_leftMulMat_mul_eq_zero`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix
open scoped Kronecker
open RegularFermionFibre (relTensorVec_sum_left relTensorVec_sum_right relTensorVec_smul_left relTensorVec_smul_right
  relTensorVec_zero_left relTensorVec_zero_right ofEquiv_unitary)

/-- **A vector on the pairs of coordinates through the middle labels is a combination of joined unit vectors.** -/
theorem eq_sum_relTensorVec_single {Lab : Type} [Fintype Lab] [DecidableEq Lab] {I₁ I₂ : Lab → Type}
    [∀ c, Fintype (I₁ c)] [∀ c, Fintype (I₂ c)] [∀ c, DecidableEq (I₁ c)] [∀ c, DecidableEq (I₂ c)]
    (s : (Σ c, I₁ c × I₂ c) → ℂ) :
    s = ∑ c, ∑ i, ∑ j, s ⟨c, (i, j)⟩ • relTensorVec c (Pi.single i 1) (Pi.single j 1) := by
  funext ⟨c', i', j'⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, relTensorVec]
  rw [Finset.sum_eq_single c']
  · simp [Pi.single_apply]
  · intro c _ hc
    simp [Ne.symm hc]
  · simp

namespace RegularFibre

variable {L : Type} {F : Alphabet L} {Lab : Type} [Fintype Lab] [DecidableEq Lab] (R : RegularFibre F Lab)

/-- The fibre of a map of the palette with an isometric matrix is isometric. -/
theorem map_adjoint_mul_map {X Y : Word L} (f : F.homSpan X Y) (hf : f.1ᴴ * f.1 = 1) (a b : Lab) :
    R.map ⟨f.1ᴴ, F.adjoint_mem f.2⟩ a b * R.map f a b = 1 := by
  rw [← R.map_comp]
  exact (congrArg (fun g => R.map g a b) (Subtype.ext hf : (⟨_, _⟩ : F.homSpan X X) = ⟨1, F.one_mem X⟩)).trans
    (R.map_one X a b)

variable {N Y : Word L}

/-- **The unit acts through a unital action as the read projection.** -/
theorem leftMul_act_unitVec (act : F.homSpan (.tensor N Y) Y) (η : F.homSpan .empty N) (Pr : F.homSpan Y Y)
    (hηP : act.1 * (η.1 ⊗ₖ (1 : Mat F.dim Y Y)) = Pr.1 * ofEquiv (Equiv.uniqueProd (Index F.dim Y) Unit))
    (a c : Lab) (v : R.Idx Y a c → ℂ) : R.leftMul act (R.unitVec η a) c v = R.map Pr a c *ᵥ v := by
  simp only [leftMul, unitVec]
  have h1 := R.j_natural η ⟨1, F.one_mem Y⟩ a c a (Pi.single (R.unitPt a) 1) v
  rw [R.map_one, one_mulVec] at h1
  rw [← h1, mulVec_mulVec, ← R.map_comp]
  set lY : F.homSpan (.tensor .empty Y) Y :=
    ⟨ofEquiv (Equiv.uniqueProd (Index F.dim Y) Unit), F.read_mem (.unitL Y)⟩
  have e : (⟨act.1 * (η.1 ⊗ₖ (1 : Mat F.dim Y Y)), F.comp_mem (F.tensor_mem η.2 (F.one_mem Y)) act.2⟩ :
      F.homSpan (.tensor .empty Y) Y) = ⟨Pr.1 * lY.1, F.comp_mem lY.2 Pr.2⟩ := Subtype.ext hηP
  rw [e, R.map_comp lY Pr, ← mulVec_mulVec, R.J_unitL Y a c v]

/-- **A unital associative action absorbs the read projection on its input.** -/
theorem leftMulMat_mul_map_unit (μ : F.homSpan (.tensor N N) N) (η : F.homSpan .empty N)
    (hηR : μ.1 * ((1 : Mat F.dim N N) ⊗ₖ η.1) = ofEquiv (Equiv.prodUnique (Index F.dim N) Unit))
    (act : F.homSpan (.tensor N Y) Y)
    (hact : act.1 * (μ.1 ⊗ₖ (1 : Mat F.dim Y Y)) =
      act.1 * ((1 : Mat F.dim N N) ⊗ₖ act.1) *
        ofEquiv (Equiv.prodAssoc (Index F.dim N) (Index F.dim N) (Index F.dim Y)))
    (Pr : F.homSpan Y Y)
    (hηP : act.1 * (η.1 ⊗ₖ (1 : Mat F.dim Y Y)) = Pr.1 * ofEquiv (Equiv.uniqueProd (Index F.dim Y) Unit))
    {a : Lab} (w : R.Idx N a a → ℂ) (c : Lab) :
    R.leftMulMat act w c * R.map Pr a c = R.leftMulMat act w c := by
  refine Matrix.ext_of_mulVec_single fun j => ?_
  rw [← mulVec_mulVec, R.leftMulMat_mulVec, R.leftMulMat_mulVec, ← R.leftMul_act_unitVec act η Pr hηP,
    R.leftMul_act_assoc μ act hact, R.leftMul_unitVec_right μ η hηR]


/-- **The unit acts through a unital right action as the read projection.** -/
theorem rightMul_act_unitVec (ν : F.homSpan (.tensor Y N) Y) (η : F.homSpan .empty N) (Pr : F.homSpan Y Y)
    (hηP : ν.1 * ((1 : Mat F.dim Y Y) ⊗ₖ η.1) = Pr.1 * ofEquiv (Equiv.prodUnique (Index F.dim Y) Unit))
    (a c : Lab) (v : R.Idx Y a c → ℂ) : R.rightMul ν (R.unitVec η c) a v = R.map Pr a c *ᵥ v := by
  simp only [rightMul, unitVec]
  have h1 := R.j_natural ⟨1, F.one_mem Y⟩ η a c c v (Pi.single (R.unitPt c) 1)
  rw [R.map_one, one_mulVec] at h1
  rw [← h1, mulVec_mulVec, ← R.map_comp]
  set rY : F.homSpan (.tensor Y .empty) Y :=
    ⟨ofEquiv (Equiv.prodUnique (Index F.dim Y) Unit), F.read_mem (.unitR Y)⟩
  have e : (⟨ν.1 * ((1 : Mat F.dim Y Y) ⊗ₖ η.1), F.comp_mem (F.tensor_mem (F.one_mem Y) η.2) ν.2⟩ :
      F.homSpan (.tensor Y .empty) Y) = ⟨Pr.1 * rY.1, F.comp_mem rY.2 Pr.2⟩ := Subtype.ext hηP
  rw [e, R.map_comp rY Pr, ← mulVec_mulVec, R.J_unitR Y a c v]

/-- **A unital associative right action absorbs the read projection on its input.** -/
theorem rightMulMat_mul_map_unit (μ : F.homSpan (.tensor N N) N) (η : F.homSpan .empty N)
    (hηL : μ.1 * (η.1 ⊗ₖ (1 : Mat F.dim N N)) = ofEquiv (Equiv.uniqueProd (Index F.dim N) Unit))
    (ν : F.homSpan (.tensor Y N) Y)
    (hν : ν.1 * ((1 : Mat F.dim Y Y) ⊗ₖ μ.1) =
      ν.1 * (ν.1 ⊗ₖ (1 : Mat F.dim N N)) * (ofEquiv (Equiv.prodAssoc (Index F.dim Y) (Index F.dim N) (Index F.dim N)))ᴴ)
    (Pr : F.homSpan Y Y)
    (hηP : ν.1 * ((1 : Mat F.dim Y Y) ⊗ₖ η.1) = Pr.1 * ofEquiv (Equiv.prodUnique (Index F.dim Y) Unit))
    {c : Lab} (w : R.Idx N c c → ℂ) (a : Lab) :
    R.rightMulMat ν w a * R.map Pr a c = R.rightMulMat ν w a := by
  refine Matrix.ext_of_mulVec_single fun j => ?_
  rw [← mulVec_mulVec, R.rightMulMat_mulVec, R.rightMulMat_mulVec, ← R.rightMul_act_unitVec ν η Pr hηP,
    R.rightMul_act_assoc μ ν hν,
    show R.unitVec η c = R.map η c c *ᵥ Pi.single (R.unitPt c) 1 from rfl, R.leftMul_unit μ η hηL]

variable {Y' : Word L}

/-- **A left multiplication vanishing on every row is zero** when the curried action is an isometry up to a nonzero
scalar Lemma 17.20. -/
theorem eq_zero_of_leftMulMat_eq_zero (act : F.homSpan (.tensor N Y) Y) (ω : F.homSpan .empty (.tensor Y Y'))
    (cup : F.homSpan N (.tensor Y Y'))
    (hcup : cup.1 = (act.1 ⊗ₖ (1 : Mat F.dim Y' Y')) *
      (ofEquiv (Equiv.prodAssoc (Index F.dim N) (Index F.dim Y) (Index F.dim Y')))ᴴ *
      ((1 : Mat F.dim N N) ⊗ₖ ω.1) * (ofEquiv (Equiv.prodUnique (Index F.dim N) Unit))ᴴ)
    {κ : ℂ} (hκ : κ ≠ 0) (hiso : cup.1ᴴ * cup.1 = κ • (1 : Mat F.dim N N))
    {a : Lab} (w : R.Idx N a a → ℂ) (hw : ∀ c, R.leftMulMat act w c = 0) : w = 0 := by
  set A1 : F.homSpan (.tensor (.tensor N Y) Y') (.tensor Y Y') := ⟨act.1 ⊗ₖ (1 : Mat F.dim Y' Y'),
    F.tensor_mem act.2 (F.one_mem Y')⟩
  set α : F.homSpan (.tensor (.tensor N Y) Y') (.tensor N (.tensor Y Y')) :=
    ⟨ofEquiv (Equiv.prodAssoc (Index F.dim N) (Index F.dim Y) (Index F.dim Y')), F.read_mem (.assoc N Y Y')⟩
  set αi : F.homSpan (.tensor N (.tensor Y Y')) (.tensor (.tensor N Y) Y') := ⟨α.1ᴴ, F.adjoint_mem α.2⟩
  set B : F.homSpan (.tensor N .empty) (.tensor N (.tensor Y Y')) := ⟨(1 : Mat F.dim N N) ⊗ₖ ω.1,
    F.tensor_mem (F.one_mem N) ω.2⟩
  set ρ : F.homSpan (.tensor N .empty) N := ⟨ofEquiv (Equiv.prodUnique (Index F.dim N) Unit), F.read_mem (.unitR N)⟩
  set ρi : F.homSpan N (.tensor N .empty) := ⟨ρ.1ᴴ, F.adjoint_mem ρ.2⟩
  have hmap : R.map cup a a = R.map A1 a a * R.map αi a a * R.map B a a * R.map ρi a a := by
    have e : cup = ⟨_, F.comp_mem ρi.2 (F.comp_mem B.2 (F.comp_mem αi.2 A1.2))⟩ := Subtype.ext hcup
    rw [e, R.map_comp ρi ⟨_, F.comp_mem B.2 (F.comp_mem αi.2 A1.2)⟩,
      R.map_comp B ⟨_, F.comp_mem αi.2 A1.2⟩, R.map_comp αi A1]
  -- the right unitor
  have hρ : R.map ρi a a *ᵥ w = R.J N .empty a a *ᵥ relTensorVec a w (Pi.single (R.unitPt a) 1) := by
    have hu := R.J_unitR N a a w
    calc R.map ρi a a *ᵥ w = R.map ρi a a *ᵥ (R.map ρ a a *ᵥ
          (R.J N .empty a a *ᵥ relTensorVec a w (Pi.single (R.unitPt a) 1))) := by rw [hu]
      _ = _ := by rw [mulVec_mulVec, R.map_adjoint_mul_map ρ (ofEquiv_unitary _).1, one_mulVec]
  -- the cup beside `w`
  have hB : R.map B a a *ᵥ (R.J N .empty a a *ᵥ relTensorVec a w (Pi.single (R.unitPt a) 1)) =
      R.J N (.tensor Y Y') a a *ᵥ relTensorVec a w (R.map ω a a *ᵥ Pi.single (R.unitPt a) 1) := by
    have h := R.j_natural ⟨1, F.one_mem N⟩ ω a a a w (Pi.single (R.unitPt a) 1)
    rw [R.map_one, one_mulVec] at h
    exact h
  -- the action on joined unit vectors
  have hterm : ∀ (c : Lab) (y : R.Idx Y a c → ℂ) (y' : R.Idx Y' c a → ℂ),
      R.map A1 a a *ᵥ (R.map αi a a *ᵥ (R.J N (.tensor Y Y') a a *ᵥ
        relTensorVec a w (R.J Y Y' a a *ᵥ relTensorVec c y y'))) = 0 := by
    intro c y y'
    have hα := R.J_assoc N Y Y' a a c a w y y'
    have h1 : R.map αi a a *ᵥ (R.J N (.tensor Y Y') a a *ᵥ relTensorVec a w (R.J Y Y' a a *ᵥ relTensorVec c y y')) =
        R.J (.tensor N Y) Y' a a *ᵥ relTensorVec c (R.J N Y a c *ᵥ relTensorVec a w y) y' := by
      rw [← hα, mulVec_mulVec, R.map_adjoint_mul_map α (ofEquiv_unitary _).1, one_mulVec]
    have h2 := R.j_natural act ⟨1, F.one_mem Y'⟩ a a c (R.J N Y a c *ᵥ relTensorVec a w y) y'
    rw [R.map_one, one_mulVec] at h2
    have h3 : R.map act a c *ᵥ (R.J N Y a c *ᵥ relTensorVec a w y) = 0 := by
      change R.leftMul act w c y = 0
      rw [← R.leftMulMat_mulVec, hw c, zero_mulVec]
    rw [h1]
    refine h2.trans ?_
    rw [h3, relTensorVec_zero_left, mulVec_zero]
  -- the cup of `w` vanishes
  have hcw : R.map cup a a *ᵥ w = 0 := by
    rw [hmap, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hρ, hB]
    set t := R.map ω a a *ᵥ Pi.single (R.unitPt a) 1
    have ht : t = R.J Y Y' a a *ᵥ ((R.J Y Y' a a)ᴴ *ᵥ t) := by
      rw [mulVec_mulVec, (R.j_unitary Y Y' a a).2, one_mulVec]
    rw [ht, eq_sum_relTensorVec_single ((R.J Y Y' a a)ᴴ *ᵥ t)]
    simp only [mulVec_sum, mulVec_smul, relTensorVec_sum_right, relTensorVec_smul_right, hterm, smul_zero,
      Finset.sum_const_zero]
  -- the isometry
  have hk : (R.map cup a a)ᴴ * R.map cup a a = κ • (1 : Matrix (R.Idx N a a) (R.Idx N a a) ℂ) := by
    rw [← R.map_adjoint, ← R.map_comp]
    have e : (⟨cup.1ᴴ * cup.1, F.comp_mem cup.2 (F.adjoint_mem cup.2)⟩ : F.homSpan N N) =
        κ • ⟨1, F.one_mem N⟩ := Subtype.ext hiso
    rw [e, R.map_smul, R.map_one]
  have : κ • w = 0 := by
    have e : (κ • (1 : Matrix (R.Idx N a a) (R.Idx N a a) ℂ)) *ᵥ w = κ • w := by
      rw [Matrix.smul_mulVec, one_mulVec]
    rw [← e, ← hk, ← mulVec_mulVec, hcw, mulVec_zero]
  exact (smul_eq_zero.mp this).resolve_left hκ

/-- **A left multiplication vanishing on the range of the read projection of every row is zero** for a unital
associative action whose curried action is an isometry up to a nonzero scalar. -/
theorem eq_zero_of_leftMulMat_mul_eq_zero (μ : F.homSpan (.tensor N N) N) (η : F.homSpan .empty N)
    (hηR : μ.1 * ((1 : Mat F.dim N N) ⊗ₖ η.1) = ofEquiv (Equiv.prodUnique (Index F.dim N) Unit))
    (act : F.homSpan (.tensor N Y) Y)
    (hact : act.1 * (μ.1 ⊗ₖ (1 : Mat F.dim Y Y)) =
      act.1 * ((1 : Mat F.dim N N) ⊗ₖ act.1) *
        ofEquiv (Equiv.prodAssoc (Index F.dim N) (Index F.dim N) (Index F.dim Y)))
    (Pr : F.homSpan Y Y)
    (hηP : act.1 * (η.1 ⊗ₖ (1 : Mat F.dim Y Y)) = Pr.1 * ofEquiv (Equiv.uniqueProd (Index F.dim Y) Unit))
    (ω : F.homSpan .empty (.tensor Y Y')) (cup : F.homSpan N (.tensor Y Y'))
    (hcup : cup.1 = (act.1 ⊗ₖ (1 : Mat F.dim Y' Y')) *
      (ofEquiv (Equiv.prodAssoc (Index F.dim N) (Index F.dim Y) (Index F.dim Y')))ᴴ *
      ((1 : Mat F.dim N N) ⊗ₖ ω.1) * (ofEquiv (Equiv.prodUnique (Index F.dim N) Unit))ᴴ)
    {κ : ℂ} (hκ : κ ≠ 0) (hiso : cup.1ᴴ * cup.1 = κ • (1 : Mat F.dim N N))
    {a : Lab} (w : R.Idx N a a → ℂ) (hw : ∀ c, R.leftMulMat act w c * R.map Pr a c = 0) : w = 0 :=
  R.eq_zero_of_leftMulMat_eq_zero act ω cup hcup hκ hiso w fun c => by
    rw [← R.leftMulMat_mul_map_unit μ η hηR act hact Pr hηP w c]
    exact hw c

/-- **A right multiplication vanishing on every column is zero** when the curried right action is an isometry up to a
nonzero scalar Lemma 17.20. -/
theorem eq_zero_of_rightMulMat_eq_zero (ν : F.homSpan (.tensor Y N) Y) (ω : F.homSpan .empty (.tensor Y' Y))
    (cup : F.homSpan N (.tensor Y' Y))
    (hcup : cup.1 = ((1 : Mat F.dim Y' Y') ⊗ₖ ν.1) *
      ofEquiv (Equiv.prodAssoc (Index F.dim Y') (Index F.dim Y) (Index F.dim N)) *
      (ω.1 ⊗ₖ (1 : Mat F.dim N N)) * (ofEquiv (Equiv.uniqueProd (Index F.dim N) Unit))ᴴ)
    {κ : ℂ} (hκ : κ ≠ 0) (hiso : cup.1ᴴ * cup.1 = κ • (1 : Mat F.dim N N))
    {c : Lab} (w : R.Idx N c c → ℂ) (hw : ∀ a, R.rightMulMat ν w a = 0) : w = 0 := by
  set A1 : F.homSpan (.tensor Y' (.tensor Y N)) (.tensor Y' Y) := ⟨(1 : Mat F.dim Y' Y') ⊗ₖ ν.1,
    F.tensor_mem (F.one_mem Y') ν.2⟩
  set α : F.homSpan (.tensor (.tensor Y' Y) N) (.tensor Y' (.tensor Y N)) :=
    ⟨ofEquiv (Equiv.prodAssoc (Index F.dim Y') (Index F.dim Y) (Index F.dim N)), F.read_mem (.assoc Y' Y N)⟩
  set B : F.homSpan (.tensor .empty N) (.tensor (.tensor Y' Y) N) := ⟨ω.1 ⊗ₖ (1 : Mat F.dim N N),
    F.tensor_mem ω.2 (F.one_mem N)⟩
  set lN : F.homSpan (.tensor .empty N) N := ⟨ofEquiv (Equiv.uniqueProd (Index F.dim N) Unit), F.read_mem (.unitL N)⟩
  set li : F.homSpan N (.tensor .empty N) := ⟨lN.1ᴴ, F.adjoint_mem lN.2⟩
  have hmap : R.map cup c c = R.map A1 c c * R.map α c c * R.map B c c * R.map li c c := by
    have e : cup = ⟨_, F.comp_mem li.2 (F.comp_mem B.2 (F.comp_mem α.2 A1.2))⟩ := Subtype.ext hcup
    rw [e, R.map_comp li ⟨_, F.comp_mem B.2 (F.comp_mem α.2 A1.2)⟩,
      R.map_comp B ⟨_, F.comp_mem α.2 A1.2⟩, R.map_comp α A1]
  have hl : R.map li c c *ᵥ w = R.J .empty N c c *ᵥ relTensorVec c (Pi.single (R.unitPt c) 1) w := by
    have hu := R.J_unitL N c c w
    calc R.map li c c *ᵥ w = R.map li c c *ᵥ (R.map lN c c *ᵥ
          (R.J .empty N c c *ᵥ relTensorVec c (Pi.single (R.unitPt c) 1) w)) := by rw [hu]
      _ = _ := by rw [mulVec_mulVec, R.map_adjoint_mul_map lN (ofEquiv_unitary _).1, one_mulVec]
  have hB : R.map B c c *ᵥ (R.J .empty N c c *ᵥ relTensorVec c (Pi.single (R.unitPt c) 1) w) =
      R.J (.tensor Y' Y) N c c *ᵥ relTensorVec c (R.map ω c c *ᵥ Pi.single (R.unitPt c) 1) w := by
    have h := R.j_natural ω ⟨1, F.one_mem N⟩ c c c (Pi.single (R.unitPt c) 1) w
    rw [R.map_one, one_mulVec] at h
    exact h
  have hterm : ∀ (m : Lab) (y' : R.Idx Y' c m → ℂ) (y : R.Idx Y m c → ℂ),
      R.map A1 c c *ᵥ (R.map α c c *ᵥ (R.J (.tensor Y' Y) N c c *ᵥ
        relTensorVec c (R.J Y' Y c c *ᵥ relTensorVec m y' y) w)) = 0 := by
    intro m y' y
    rw [R.J_assoc Y' Y N c m c c y' y w]
    have h2 := R.j_natural ⟨1, F.one_mem Y'⟩ ν c c m y' (R.J Y N m c *ᵥ relTensorVec c y w)
    rw [R.map_one, one_mulVec] at h2
    have h3 : R.map ν m c *ᵥ (R.J Y N m c *ᵥ relTensorVec c y w) = 0 := by
      change R.rightMul ν w m y = 0
      rw [← R.rightMulMat_mulVec, hw m, zero_mulVec]
    refine h2.trans ?_
    rw [h3, relTensorVec_zero_right, mulVec_zero]
  have hcw : R.map cup c c *ᵥ w = 0 := by
    rw [hmap, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hl, hB]
    set t := R.map ω c c *ᵥ Pi.single (R.unitPt c) 1
    have ht : t = R.J Y' Y c c *ᵥ ((R.J Y' Y c c)ᴴ *ᵥ t) := by
      rw [mulVec_mulVec, (R.j_unitary Y' Y c c).2, one_mulVec]
    rw [ht, eq_sum_relTensorVec_single ((R.J Y' Y c c)ᴴ *ᵥ t)]
    simp only [mulVec_sum, mulVec_smul, relTensorVec_sum_left, relTensorVec_smul_left, hterm, smul_zero,
      Finset.sum_const_zero]
  have hk : (R.map cup c c)ᴴ * R.map cup c c = κ • (1 : Matrix (R.Idx N c c) (R.Idx N c c) ℂ) := by
    rw [← R.map_adjoint, ← R.map_comp]
    have e : (⟨cup.1ᴴ * cup.1, F.comp_mem cup.2 (F.adjoint_mem cup.2)⟩ : F.homSpan N N) =
        κ • ⟨1, F.one_mem N⟩ := Subtype.ext hiso
    rw [e, R.map_smul, R.map_one]
  have : κ • w = 0 := by
    have e : (κ • (1 : Matrix (R.Idx N c c) (R.Idx N c c) ℂ)) *ᵥ w = κ • w := by
      rw [Matrix.smul_mulVec, one_mulVec]
    rw [← e, ← hk, ← mulVec_mulVec, hcw, mulVec_zero]
  exact (smul_eq_zero.mp this).resolve_left hκ

/-- **A right multiplication vanishing on the range of the read projection of every column is zero** for a unital
associative right action whose curried action is an isometry up to a nonzero scalar. -/
theorem eq_zero_of_rightMulMat_mul_eq_zero (μ : F.homSpan (.tensor N N) N) (η : F.homSpan .empty N)
    (hηL : μ.1 * (η.1 ⊗ₖ (1 : Mat F.dim N N)) = ofEquiv (Equiv.uniqueProd (Index F.dim N) Unit))
    (ν : F.homSpan (.tensor Y N) Y)
    (hν : ν.1 * ((1 : Mat F.dim Y Y) ⊗ₖ μ.1) =
      ν.1 * (ν.1 ⊗ₖ (1 : Mat F.dim N N)) * (ofEquiv (Equiv.prodAssoc (Index F.dim Y) (Index F.dim N) (Index F.dim N)))ᴴ)
    (Pr : F.homSpan Y Y)
    (hηP : ν.1 * ((1 : Mat F.dim Y Y) ⊗ₖ η.1) = Pr.1 * ofEquiv (Equiv.prodUnique (Index F.dim Y) Unit))
    (ω : F.homSpan .empty (.tensor Y' Y)) (cup : F.homSpan N (.tensor Y' Y))
    (hcup : cup.1 = ((1 : Mat F.dim Y' Y') ⊗ₖ ν.1) *
      ofEquiv (Equiv.prodAssoc (Index F.dim Y') (Index F.dim Y) (Index F.dim N)) *
      (ω.1 ⊗ₖ (1 : Mat F.dim N N)) * (ofEquiv (Equiv.uniqueProd (Index F.dim N) Unit))ᴴ)
    {κ : ℂ} (hκ : κ ≠ 0) (hiso : cup.1ᴴ * cup.1 = κ • (1 : Mat F.dim N N))
    {c : Lab} (w : R.Idx N c c → ℂ) (hw : ∀ a, R.rightMulMat ν w a * R.map Pr a c = 0) : w = 0 :=
  R.eq_zero_of_rightMulMat_eq_zero ν ω cup hcup hκ hiso w fun a => by
    rw [← R.rightMulMat_mul_map_unit μ η hηL ν hν Pr hηP w a]
    exact hw a

end RegularFibre

end SymPlGH.Evaluation.Ordinary
