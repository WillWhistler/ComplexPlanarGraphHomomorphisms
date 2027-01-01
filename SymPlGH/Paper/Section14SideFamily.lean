module

public import SymPlGH.Paper.Section14BothLegsPrinted
public import SymPlGH.Paper.Section14StepsDecompositions
public import SymPlGH.Paper.Section14StepsCrossingSide
public import SymPlGH.Paper.Section14StepsOwnColour
public import SymPlGH.Evaluation.Odd.Codes.FrobCoordinates
public import SymPlGH.Paper.Section15StepsJoinedFamily

/-!
# The family of the algebra of a side, with its displacement wires as carriers

The algebra `𝒜` of a side, with the basis `e_g = E_g / √d`, passes a wire `X` that its colour passes by the
restriction of `T^X` (the paragraph `The passages of 𝒜_s through the factors'): `restrictedPassage A h`. Its passage
through itself is `S = restrictedPassage A (passM 𝒜)`, the colour passing `𝒜` by its own passage.

When `T^X` keeps `𝒜 ⊗ X` (`T^X (ι ⊗ 1) = (1 ⊗ ι) P`, Corollary 13.8(a)):

* `isSidePassage_of_restricts`: the passage is the restriction in the basis of the labels;
* `restricts_magic`: it is a magic unitary;
* `restricts_braid`: the passages of `𝒜` through `𝒜` and through `X` satisfy the braid relation (Lemma 14.42 for
  the algebra of a side, with Lemma 14.27).

For the self-passage `S`, whatever `T^𝒜` does (`selfPass_unitFlip`, `selfPass_fixesCopy`, and, when `𝒜` is closed
under conjugation, `selfPass_selfAdjoint`): the blocks fix or kill `𝟙`, `S` fixes the copying tensor, and `S` is
self-adjoint.

`sideFamily`: the family of the single code `𝒜` with the self-passage `S`; `dispCarrier`: a wire passed by `𝒜`
as a carrier of the family.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsSideFamily

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Paper.StepsDisplacement
  SymPlGH.Paper.StepsBothLegs SymPlGH.Paper.StepsDisplacementFrame SymPlGH.Paper.StepsTransport
  SymPlGH.Paper.StepsFromRight SymPlGH.Paper.StepsDecompositions SymPlGH.Paper.StepsBothLegsPrinted
open scoped Kronecker ComplexConjugate

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {r d : ℕ} [NeZero r] (A : SideAlgebra ι r d)

/-- The family of one code with the labels of `𝒜`, crossing literally: a frame for the basis of the labels. -/
abbrev labFam (r : ℕ) : CodeFamily Unit := SymPlGH.Evaluation.Odd.Codes.literalCodeFamily (fun _ : Unit => Fin r)

theorem eLab_lab (a : Fin r) :
    eLab A (labFam r) () (Equiv.refl (Fin r)) a = basis (algWire A) a := rfl

/-- **A family of matrices is determined by its expansion in the labels.** -/
theorem expand_inj {Y : Type} [Fintype Y] [DecidableEq Y] (G G' : Fin r → Matrix Y Y ℂ)
    (h : ∀ x' z', ∑ b, basis (algWire A) b x' z' • G b = ∑ b, basis (algWire A) b x' z' • G' b) : G = G' := by
  have ext : ∀ (G : Fin r → Matrix Y Y ℂ) (b : Fin r), ∑ x', ∑ z', conj (basis (algWire A) b x' z') •
      ∑ c, basis (algWire A) c x' z' • G c = G b := by
    intro G b
    have o : ∀ a a' : Fin r, ∑ x, ∑ z, conj (basis (algWire A) a' x z) * basis (algWire A) a x z =
        if a = a' then 1 else 0 := eLab_orth (A := A) (labFam r) () (Equiv.refl (Fin r))
    calc ∑ x', ∑ z', conj (basis (algWire A) b x' z') • ∑ c, basis (algWire A) c x' z' • G c
        = ∑ x', ∑ z', ∑ c, (conj (basis (algWire A) b x' z') * basis (algWire A) c x' z') • G c := by
          simp only [Finset.smul_sum, smul_smul]
      _ = ∑ c, (∑ x', ∑ z', conj (basis (algWire A) b x' z') * basis (algWire A) c x' z') • G c := by
          rw [Finset.sum_congr rfl fun x' _ => Finset.sum_comm, Finset.sum_comm]
          simp only [Finset.sum_smul]
      _ = G b := by
          simp only [o, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  funext b
  rw [← ext G b, ← ext G' b]
  simp only [h]

variable {X : Type} [Fintype X] [DecidableEq X]

/-- **The restriction in the basis of the labels**: if `T^X (ι ⊗ 1) = (1 ⊗ ι) P`, then
`T_{e_a}(x', z') = ∑_b e_b(x', z') P_{ba}`. -/
theorem carry_of_restricts (pass : Matrix (X × ι) (ι × X) ℂ) (P : Matrix (X × Fin r) (Fin r × X) ℂ)
    (hP : bothLegs pass * (dispBasis (algWire A) ⊗ₖ (1 : Matrix X X ℂ)) =
      ((1 : Matrix X X ℂ) ⊗ₖ dispBasis (algWire A)) * P) (a : Fin r) (x' z' : ι) :
    carry pass (basis (algWire A) a) x' z' = ∑ b, basis (algWire A) b x' z' • passageBlock P b a := by
  ext u v
  have e := congrFun (congrFun hP (u, (x', z'))) (a, v)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, dispBasis,
    Matrix.of_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] at e
  rw [Finset.sum_eq_single u (fun x _ hx => by simp [Ne.symm hx]) (by simp)] at e
  simp only [ite_true, one_mul] at e
  simp only [carry, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [passageBlock] at e ⊢
  rw [← e]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
  rw [bothLegs_apply, mul_comm]

/-- **The passage of `𝒜` is the restriction**, in the basis of the labels (`IsSidePassage`). -/
theorem isSidePassage_of_restricts (pass : Matrix (X × ι) (ι × X) ℂ) (P : Matrix (X × Fin r) (Fin r × X) ℂ)
    (hP : bothLegs pass * (dispBasis (algWire A) ⊗ₖ (1 : Matrix X X ℂ)) =
      ((1 : Matrix X X ℂ) ⊗ₖ dispBasis (algWire A)) * P) :
    IsSidePassage A (labFam r) () (Equiv.refl (Fin r)) pass P :=
  fun a x' z' => carry_of_restricts A pass P hP a x' z'


omit [Nonempty ι] in
/-- A square passage that is a coisometry is unitary. -/
theorem iso_of_coiso {G : Type} [Fintype G] [DecidableEq G] (P : Matrix (X × G) (G × X) ℂ) (h : P * Pᴴ = 1) :
    Pᴴ * P = 1 := by
  let e := Equiv.prodComm X G
  have hQ : P.submatrix id e * (Pᴴ.submatrix e id) = 1 := by
    rw [← Matrix.submatrix_mul _ _ _ _ _ e.bijective, h, Matrix.submatrix_id_id]
  have hQ' := mul_eq_one_comm.mp hQ
  rw [← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id] at hQ'
  have := congrArg (fun M => M.submatrix e.symm e.symm) hQ'
  simpa [Matrix.submatrix_submatrix] using this

omit [Nonempty ι] [DecidableEq X] in
/-- `T_Z(z', x')^* = T_{Z^*}(x', z')` for a passage with Hermitian blocks. -/
theorem carry_adjoint (pass : Matrix (X × ι) (ι × X) ℂ) (herm : ∀ z x, (passageBlock pass z x)ᴴ = passageBlock pass z x)
    (Z : Matrix ι ι ℂ) (x' z' : ι) : (carry pass Z z' x')ᴴ = carry pass Zᴴ x' z' := by
  simp only [carry, conjTranspose_sum, conjTranspose_smul, conjTranspose_mul, herm, conjTranspose_apply]
  rw [Finset.sum_comm]

omit [Nonempty ι] in
theorem basis_conj (b : Fin r) (x z : ι) : conj (basis (algWire A) b x z) = basis (algWire A) b z x := by
  simp only [basis, algWire, Matrix.one_mul, Matrix.smul_apply, smul_eq_mul, map_mul, map_inv₀, conj_sqd, E_conj]

omit [Nonempty ι] in
theorem basis_adjoint (b : Fin r) : (basis (algWire A) b)ᴴ = basis (algWire A) b := by
  ext x z; rw [conjTranspose_apply]; exact basis_conj A b z x

omit [Nonempty ι] in
theorem basis_mul (b c : Fin r) :
    basis (algWire A) b * basis (algWire A) c = if b = c then (sqd d)⁻¹ • basis (algWire A) b else 0 := by
  simp only [basis, algWire, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, A.orth]
  split_ifs <;> simp

variable {A} in
/-- **The restricted passage is a magic unitary**: its blocks are orthogonal projections with sum `1` in every row
and column. -/
theorem restricts_magic {pass : Matrix (X × ι) (ι × X) ℂ} (blocks : CheckerboardBlockProjections pass)
    {P : Matrix (X × Fin r) (Fin r × X) ℂ}
    (hP : bothLegs pass * (dispBasis (algWire A) ⊗ₖ (1 : Matrix X X ℂ)) =
      ((1 : Matrix X X ℂ) ⊗ₖ dispBasis (algWire A)) * P) (hu : P * Pᴴ = 1) :
    CheckerboardBlockProjections P := by
  have hc := carry_of_restricts A pass P hP
  have herm : ∀ z x, (passageBlock pass z x)ᴴ = passageBlock pass z x := fun z x => (blocks.hermitian z x).eq
  refine checkerboardBlockProjections_of_unitary_blocks P (iso_of_coiso P hu) hu (fun b a => ?_) (fun b a => ?_)
  · -- Hermitian blocks
    have key := expand_inj A (fun b => passageBlock P b a) (fun b => (passageBlock P b a)ᴴ) (fun x' z' => by
      have e := carry_adjoint pass herm (basis (algWire A) a) x' z'
      rw [basis_adjoint, hc, hc, conjTranspose_sum] at e
      rw [← e]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [conjTranspose_smul, ← basis_conj A c z' x']
      rfl)
    exact (congrFun key b).symm
  · -- idempotent blocks
    have hs : sqd d ≠ 0 := StepsBaseVector.sqd_ne_zero A (Classical.arbitrary ι)
    have key := expand_inj A (fun b => (sqd d)⁻¹ • (passageBlock P b a * passageBlock P b a))
      (fun b => (sqd d)⁻¹ • passageBlock P b a) (fun x' z' => by
      have e := carry_mul blocks (basis (algWire A) a) (basis (algWire A) a) x' z'
      rw [basis_mul, if_pos rfl] at e
      have lhs : carry pass ((sqd d)⁻¹ • basis (algWire A) a) x' z' =
          (sqd d)⁻¹ • carry pass (basis (algWire A) a) x' z' := by
        simp only [carry, Matrix.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]
      rw [lhs, hc] at e
      have expand : ∑ x'', carry pass (basis (algWire A) a) x' x'' * carry pass (basis (algWire A) a) x'' z' =
          ∑ c, ((sqd d)⁻¹ * basis (algWire A) c x' z') • (passageBlock P c a * passageBlock P c a) := by
        simp only [hc]
        calc ∑ x'', (∑ c, basis (algWire A) c x' x'' • passageBlock P c a) *
              (∑ c', basis (algWire A) c' x'' z' • passageBlock P c' a)
            = ∑ x'', ∑ c, ∑ c', (basis (algWire A) c x' x'' * basis (algWire A) c' x'' z') •
                (passageBlock P c a * passageBlock P c' a) := by
              refine Finset.sum_congr rfl fun x'' _ => ?_
              rw [Finset.sum_mul_sum]
              simp only [smul_mul_smul_comm]
          _ = ∑ c, ∑ c', (∑ x'', basis (algWire A) c x' x'' * basis (algWire A) c' x'' z') •
                (passageBlock P c a * passageBlock P c' a) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun c _ => ?_
              rw [Finset.sum_comm]
              simp only [Finset.sum_smul]
          _ = _ := by
              refine Finset.sum_congr rfl fun c _ => ?_
              simp only [← Matrix.mul_apply, basis_mul]
              rw [Finset.sum_eq_single c (fun c' _ hc' => by rw [if_neg (Ne.symm hc'), Matrix.zero_apply, zero_smul])
                (by simp)]
              rw [if_pos rfl, Matrix.smul_apply, smul_eq_mul]
      rw [← e] at expand
      simp only [Finset.smul_sum, smul_smul]
      calc _ = ∑ c, ((sqd d)⁻¹ * basis (algWire A) c x' z') • (passageBlock P c a * passageBlock P c a) :=
            Finset.sum_congr rfl fun c _ => by rw [mul_comm]
        _ = _ := by
            rw [← expand]
            simp only [Finset.smul_sum, smul_smul]
            exact Finset.sum_congr rfl fun c _ => by rw [mul_comm])
    have := congrFun key b
    have h2 := congrArg (fun M => sqd d • M) this
    simp only [smul_smul, mul_inv_cancel₀ hs, one_smul] at h2
    exact h2



variable {A} in
/-- **The braid relation of the passages of `𝒜` through itself and through `X`** (Lemma 14.42 for the algebra of
a side, with Lemma 14.27): when `T^𝒜` and `T^X` keep `𝒜 ⊗ 𝒜` and `𝒜 ⊗ X`, the restricted passages `S` and `P`
satisfy the half-braid `S, P, P`. -/
theorem restricts_braid {pass : Matrix (X × ι) (ι × X) ℂ} (blocks : CheckerboardBlockProjections pass)
    {P : Matrix (X × Fin r) (Fin r × X) ℂ}
    (hP : bothLegs pass * (dispBasis (algWire A) ⊗ₖ (1 : Matrix X X ℂ)) =
      ((1 : Matrix X X ℂ) ⊗ₖ dispBasis (algWire A)) * P) (hu : P * Pᴴ = 1)
    {S : Matrix (Fin r × Fin r) (Fin r × Fin r) ℂ}
    (hS : bothLegs (passM (algWire A)) * (dispBasis (algWire A) ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ)) =
      ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ dispBasis (algWire A)) * S) :
    ProbeHalfBraid S P P := by
  have hL : StepsChannelBridge.PassageBlocks (passageBlock pass) :=
    ⟨fun z x => (blocks.hermitian z x).eq, fun z x => (blocks.idempotent z x).eq, blocks.rowSum, blocks.columnSum⟩
  have cr := (crossing_algebra hL hP hu).1
  have hsp := isSidePassage_of_restricts A (passM (algWire A)) S hS
  have hxp := isSidePassage_of_restricts A pass P hP
  have str1 := isSidePassage_string (labFam r) () (Equiv.refl (Fin r)) hsp hxp
  have str2 := isSidePassage_string (labFam r) () (Equiv.refl (Fin r)) hxp hsp
  have key : ∀ a b, passageBlock (successiveCarrierPassage S P) b a * Pᴴ =
      Pᴴ * passageBlock (successiveCarrierPassage P S) b a :=
    side_passes_of_colour (labFam r) () (Equiv.refl (Fin r)) str2 str1 (f := Pᴴ) (fun x' x => cr x' x)
  have hu' := iso_of_coiso P hu
  refine Section15Steps.probeHalfBraid_of_blocks S P P fun a b => ?_
  calc passageBlock (successiveCarrierPassage P S) a b * P
      = P * (Pᴴ * passageBlock (successiveCarrierPassage P S) a b) * P := by
        rw [← Matrix.mul_assoc P, hu, Matrix.one_mul]
    _ = P * (passageBlock (successiveCarrierPassage S P) a b * Pᴴ) * P := by rw [key b a]
    _ = P * passageBlock (successiveCarrierPassage S P) a b := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, hu', Matrix.mul_one]


/-! ### The entries of the algebra and of its own passage -/

section Entries

omit [Nonempty ι]

theorem E_diag (g : Fin r) (x : ι) : A.E g x x = (r : ℂ)⁻¹ := by
  rw [A.E_eq, if_pos rfl, mul_comm, A.v_abs]

theorem E_zero_of_part (g : Fin r) {x z : ι} (h : A.part x ≠ A.part z) : A.E g x z = 0 := by
  rw [A.E_eq, if_neg h]

theorem E_mulVec_one (k : Fin r) :
    A.E k *ᵥ (fun _ => (1 : ℂ)) = if k = 0 then (fun _ => (1 : ℂ)) else (0 : ι → ℂ) := by
  have h0 : A.E 0 *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1 := by
    funext x
    simp only [mulVec, dotProduct, mul_one, A.E_zero]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hc : (Finset.univ.filter fun z => A.part x = A.part z).card = r := by
      rw [show (Finset.univ.filter fun z => A.part x = A.part z) =
        Finset.univ.filter fun z => A.part z = A.part x from by ext z; simp [eq_comm]]
      exact A.part_card _
    rw [hc]
    field_simp [NeZero.ne r]
  calc A.E k *ᵥ (fun _ => (1 : ℂ)) = (A.E k * A.E 0) *ᵥ (fun _ => (1 : ℂ)) := by
        rw [← Matrix.mulVec_mulVec, h0]
    _ = _ := by
        rw [A.orth]
        split_ifs with h
        · subst h; exact h0
        · simp

theorem E_E (a : Fin r) (x z z' : ι) :
    A.E a x z * A.E a z z' = if A.part z = A.part z' then (r : ℂ)⁻¹ * A.E a x z' else 0 := by
  simp only [A.E_eq]
  by_cases h1 : A.part x = A.part z <;> by_cases h2 : A.part z = A.part z'
  · have h3 := h1.trans h2
    simp only [h1, h2, h3, if_true]
    rw [← A.v_abs a z]; ring
  · simp [h2]
  · have h3 : ¬ A.part x = A.part z' := fun e => h1 (e.trans h2.symm)
    simp [h1, h2, h3]
  · simp [h2]

theorem sum_E_E_E (a k : Fin r) (x z' : ι) :
    ∑ z, A.E a x z * A.E a z z' * A.E k z' z = (r : ℂ)⁻¹ * A.E a x z' * (if k = 0 then 1 else 0) := by
  have step : ∀ z, A.E a x z * A.E a z z' * A.E k z' z = (r : ℂ)⁻¹ * A.E a x z' * A.E k z' z := fun z => by
    rw [E_E]
    split_ifs with h
    · rfl
    · rw [E_zero_of_part A k (fun e => h e.symm), zero_mul, mul_zero]
  simp only [step, ← Finset.mul_sum]
  have := congrFun (E_mulVec_one A k) z'
  simp only [mulVec, dotProduct, mul_one] at this
  rw [this]
  split_ifs <;> simp

theorem E_mul_E_zero (g : Fin r) (p q : ι) : A.E g p q * A.E 0 q p = (r : ℂ)⁻¹ * A.E g p q := by
  rw [A.E_zero]
  split_ifs with h
  · ring
  · rw [E_zero_of_part A g (fun e => h e.symm)]; simp

theorem basis_one_apply (a : Fin r) (x z : ι) : basis (algWire A) a x z = (sqd d)⁻¹ * A.E a x z := by
  simp [basis, algWire]

theorem sum_E_apply (x z : ι) : ∑ k, A.E k x z = if x = z then 1 else 0 := by
  have := congrFun (congrFun A.sum_one x) z
  rw [Matrix.sum_apply] at this
  rw [this, Matrix.one_apply]

end Entries

theorem pass_one (z x : ι) (g k : Fin r) : StepsDisplacement.pass (algWire A) z x g k = r * (A.E g z x * A.E k x z) := by
  have hd : d ≠ 0 := d_ne_zero A
  have hs := sqd_sq (d := d)
  simp only [StepsDisplacement.pass, Matrix.of_apply, basis_one_apply, map_mul, map_inv₀, conj_sqd, E_conj]
  rw [card_eq A]
  push_cast
  calc (r * d : ℂ) * ((sqd d)⁻¹ * A.E g z x) * ((sqd d)⁻¹ * A.E k x z)
      = (r * d : ℂ) * (sqd d * sqd d)⁻¹ * (A.E g z x * A.E k x z) := by rw [mul_inv]; ring
    _ = _ := by rw [hs]; field_simp

omit [Nonempty ι] in
/-- The colour passing both legs, applied to the basis of `𝒜` on the first factor. -/
theorem bothLegs_iota_apply (pass : Matrix (X × ι) (ι × X) ℂ) (u v : X) (x' z' : ι) (a : Fin r) :
    (bothLegs pass * (dispBasis (algWire A) ⊗ₖ (1 : Matrix X X ℂ))) (u, (x', z')) (a, v) =
      carry pass (basis (algWire A) a) x' z' u v := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, dispBasis,
    Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [carry, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
  rw [bothLegs_apply, mul_comm]

omit [Nonempty ι] in
/-- **The blocks of the restricted passage**: `P_{oa} = ∑_{x', z'} conj e_o(x', z') T_{e_a}(x', z')`. -/
theorem block_restricted (pass : Matrix (X × ι) (ι × X) ℂ) (o a : Fin r) :
    passageBlock (restrictedPassage A pass) o a =
      ∑ x', ∑ z', conj (basis (algWire A) o x' z') • carry pass (basis (algWire A) a) x' z' := by
  ext y y'
  simp only [passageBlock, restrictedPassage, Matrix.mul_assoc]
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [kroneckerMap_apply, Matrix.one_apply, conjTranspose_apply, ite_mul, one_mul, zero_mul,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single y (fun w _ hw => by simp [Ne.symm hw]) (by simp)]
  simp only [ite_true]
  refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun z' _ => ?_
  rw [bothLegs_iota_apply]
  rfl


/-! ### The self-passage of the algebra -/

/-- **The self-passage `S` of `𝒜`**: the restriction of `T^𝒜`, the colour passing `𝒜` by its own passage. -/
abbrev selfPass : Matrix (Fin r × Fin r) (Fin r × Fin r) ℂ := restrictedPassage A (passM (algWire A))

theorem basis_orth (a a' : Fin r) :
    ∑ x, ∑ z, conj (basis (algWire A) a' x z) * basis (algWire A) a x z = if a = a' then 1 else 0 :=
  eLab_orth (A := A) (labFam r) () (Equiv.refl (Fin r)) a a'

theorem carry_one_apply (Z : Matrix ι ι ℂ) (x' z' : ι) (y y' : Fin r) :
    carry (passM (algWire A)) Z x' z' y y' = ∑ x, ∑ z, Z x z *
      ∑ k, (r * (A.E y x' x * A.E k x x')) * (r * (A.E k z' z * A.E y' z z')) := by
  simp only [carry, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, passageBlock_passM,
    pass_one]

theorem pass_one_mulVec (z x : ι) :
    StepsDisplacement.pass (algWire A) z x *ᵥ (fun _ => (1 : ℂ)) = fun _ => if z = x then 1 else 0 := by
  funext g
  simp only [mulVec, dotProduct, mul_one, pass_one, ← Finset.mul_sum, sum_E_apply]
  split_ifs with h1 h2 h2
  · subst h1; rw [E_diag]; field_simp [NeZero.ne r]
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · simp

theorem carry_one_mulVec (Z : Matrix ι ι ℂ) (x' z' : ι) :
    carry (passM (algWire A)) Z x' z' *ᵥ (fun _ => (1 : ℂ)) = fun _ => Z x' z' := by
  have h : ∀ x z, (passageBlock (passM (algWire A)) x' x * passageBlock (passM (algWire A)) z' z) *ᵥ
      (fun _ => (1 : ℂ)) = fun _ => if x' = x ∧ z' = z then 1 else 0 := by
    intro x z
    rw [← Matrix.mulVec_mulVec, passageBlock_passM, passageBlock_passM, pass_one_mulVec]
    by_cases hz : z' = z
    · simp only [hz, if_true, and_true]; exact pass_one_mulVec A x' x
    · simp only [hz, if_false, and_false]
      funext g; simp [mulVec, dotProduct]
  funext u
  simp only [carry, Matrix.sum_mulVec, Matrix.smul_mulVec, h, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single x' (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
  rw [Finset.sum_eq_single z' (fun z _ hz => by simp [Ne.symm hz]) (by simp)]
  simp

/-- **The blocks of `S` fix or kill the vector `𝟙`.** -/
theorem selfPass_unitFlip (a b : Fin r) :
    passageBlock (selfPass A) a b *ᵥ (fun _ => (1 : ℂ)) = if a = b then (fun _ => (1 : ℂ)) else (0 : Fin r → ℂ) := by
  rw [block_restricted]
  simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, carry_one_mulVec]
  funext u
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basis_orth A b a]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rfl

theorem carry_one_copy (a : Fin r) (x' z' : ι) (y : Fin r) :
    carry (passM (algWire A)) (basis (algWire A) a) x' z' y a =
      if y = a then basis (algWire A) a x' z' else 0 := by
  have hr : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
  rw [carry_one_apply]
  simp only [basis_one_apply]
  calc ∑ x, ∑ z, (sqd d)⁻¹ * A.E a x z * ∑ k, (r * (A.E y x' x * A.E k x x')) * (r * (A.E k z' z * A.E a z z'))
      = ∑ x, ∑ k, ((sqd d)⁻¹ * r * r) * (A.E y x' x * A.E k x x') *
          ∑ z, A.E a x z * A.E a z z' * A.E k z' z := by
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun z _ => ?_
        ring
    _ = ∑ x, ((sqd d)⁻¹ * r * r) * (A.E y x' x * A.E 0 x x') * ((r : ℂ)⁻¹ * A.E a x z') := by
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [sum_E_E_E, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_ite_eq']
        simp
    _ = (sqd d)⁻¹ * (A.E y * A.E a) x' z' := by
        rw [Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [E_mul_E_zero]
        field_simp
    _ = _ := by
        rw [A.orth]
        split_ifs with h
        · subst h; simp
        · simp

/-- **`S` fixes the copying tensor.** -/
theorem selfPass_fixesCopy : selfPass A * copyMatrix (Fin r) = copyMatrix (Fin r) := by
  ext ⟨y, o⟩ a
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [copyMatrix, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single a (fun i _ hi => by simp [hi]) (by simp)]
  rw [Finset.sum_eq_single a (fun i _ hi => by simp [hi]) (by simp)]
  simp only [and_self, if_true]
  have e : selfPass A (y, o) (a, a) = passageBlock (selfPass A) o a y a := rfl
  rw [e, block_restricted]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, carry_one_copy, mul_ite, mul_zero]
  by_cases hy : y = a
  · simp only [hy, if_true, true_and]
    rw [basis_orth]
    by_cases h : a = o
    · simp [h]
    · simp [h, Ne.symm h]
  · simp [hy]


/-- The entries of `S`: `S_{oa}(y, y') = c ∑ E_o(z', x') E_a(x, z) E_y(x', x) E_{y'}(z, z') ∑_k E_k(x, x') E_k(z', z)`. -/
theorem selfPass_entry (o a y y' : Fin r) :
    passageBlock (selfPass A) o a y y' = ((sqd d)⁻¹ * (sqd d)⁻¹ * (r * r)) *
      ∑ x', ∑ z', ∑ x, ∑ z, (A.E o z' x' * A.E a x z * A.E y x' x * A.E y' z z') *
        ∑ k, A.E k x x' * A.E k z' z := by
  rw [block_restricted]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, carry_one_apply, basis_one_apply, map_mul,
    map_inv₀, conj_sqd, E_conj, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun z' _ => Finset.sum_congr rfl fun x _ =>
    Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun k _ => ?_
  ring

theorem sum4_swap {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] (f : α → β → γ → α → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ e, f a b c e = ∑ e, ∑ b, ∑ c, ∑ a, f a b c e := by
  calc ∑ a, ∑ b, ∑ c, ∑ e, f a b c e = ∑ b, ∑ a, ∑ c, ∑ e, f a b c e := Finset.sum_comm
    _ = ∑ b, ∑ c, ∑ a, ∑ e, f a b c e := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ b, ∑ c, ∑ e, ∑ a, f a b c e :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ b, ∑ e, ∑ c, ∑ a, f a b c e := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ e, ∑ b, ∑ c, ∑ a, f a b c e := Finset.sum_comm

section Conj

variable {A} (hconj : ∀ g, ∃ h, (A.E g).map star = A.E h)
include hconj

/-- The conjugation of the minimal projections. -/
def conjPerm (g : Fin r) : Fin r := Classical.choose (hconj g)

theorem conjPerm_spec (g : Fin r) : (A.E g).map star = A.E (conjPerm hconj g) :=
  Classical.choose_spec (hconj g)

theorem E_injective : Function.Injective A.E := by
  intro g g' h
  by_contra hne
  have e := A.orth g g'
  rw [if_neg hne, ← h, A.orth, if_pos rfl] at e
  have := congrFun (congrFun e (Classical.arbitrary ι)) (Classical.arbitrary ι)
  rw [E_diag, Matrix.zero_apply] at this
  exact inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne r)) this

theorem conjPerm_bijective : Function.Bijective (conjPerm hconj) := by
  refine Finite.injective_iff_bijective.mp fun g g' h => E_injective hconj ?_
  have e : (A.E g).map star = (A.E g').map star := by rw [conjPerm_spec hconj, conjPerm_spec hconj, h]
  ext i j
  have := congrArg star (congrFun (congrFun e i) j)
  simpa using this

/-- **The kernel of `S` is real**: within one part, `∑_k E_k(z, x) E_k(x', z') = ∑_k E_k(x, x') E_k(z', z)`. -/
theorem kernel_conj (x x' z z' : ι) (h1 : A.part x = A.part z) (h2 : A.part x' = A.part x)
    (h3 : A.part z = A.part z') :
    ∑ k, A.E k z x * A.E k x' z' = ∑ k, A.E k x x' * A.E k z' z := by
  have e1 : ∀ k, A.E k z x * A.E k x' z' = A.E (conjPerm hconj k) x z * A.E (conjPerm hconj k) z' x' :=
    fun k => by
      rw [← conjPerm_spec hconj]
      simp only [Matrix.map_apply]
      rw [show star (A.E k x z) = conj (A.E k x z) from rfl, show star (A.E k z' x') = conj (A.E k z' x') from rfl,
        E_conj, E_conj]
  simp only [e1]
  rw [(conjPerm_bijective hconj).sum_comp (fun k => A.E k x z * A.E k z' x')]
  refine Finset.sum_congr rfl fun k _ => ?_
  have p1 : A.part x = A.part x' := h2.symm
  have p3 : A.part z' = A.part x' := h3.symm.trans (h1.symm.trans h2.symm)
  have p4 : A.part z' = A.part z := h3.symm
  simp only [A.E_eq, if_pos h1, if_pos p3, if_pos p1, if_pos p4]
  ring

/-- **`S` is self-adjoint** when `𝒜` is closed under conjugation. -/
theorem selfPass_selfAdjoint : (selfPass A)ᴴ = selfPass A := by
  ext ⟨y, o⟩ ⟨a, y'⟩
  rw [conjTranspose_apply]
  have l : selfPass A (a, y') (y, o) = passageBlock (selfPass A) y' y a o := rfl
  have r' : selfPass A (y, o) (a, y') = passageBlock (selfPass A) o a y y' := rfl
  rw [l, r', selfPass_entry, selfPass_entry]
  have hc : star ((sqd d)⁻¹ * (sqd d)⁻¹ * ((r : ℂ) * r)) = (sqd d)⁻¹ * (sqd d)⁻¹ * (r * r) := by
    simp only [star_mul', star_inv₀, star_natCast]
    rw [show star (sqd d) = sqd d from conj_sqd]
  rw [star_mul', hc]
  congr 1
  simp only [star_sum]
  rw [sum4_swap (fun (x' : ι) (z' : ι) (x : ι) (z : ι) => star (A.E y' z' x' * A.E y x z * A.E a x' x *
    A.E o z z' * ∑ k, A.E k x x' * A.E k z' z))]
  refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun z' _ => Finset.sum_congr rfl fun x _ =>
    Finset.sum_congr rfl fun z _ => ?_
  simp only [star_mul', star_sum, Complex.star_def, E_conj]
  by_cases hp : A.part x = A.part z ∧ A.part x' = A.part x ∧ A.part z = A.part z'
  · obtain ⟨h1, h2, h3⟩ := hp
    rw [kernel_conj hconj x x' z z' h1 h2 h3]
    ring
  · have hF : A.E o z' x' * A.E a x z * A.E y x' x * A.E y' z z' = 0 := by
      by_cases h1 : A.part x = A.part z
      · by_cases h2 : A.part x' = A.part x
        · have h3 : ¬ A.part z = A.part z' := fun h3 => hp ⟨h1, h2, h3⟩
          rw [E_zero_of_part A y' h3]; ring
        · rw [E_zero_of_part A y h2]; ring
      · rw [E_zero_of_part A a h1]; ring
    rw [hF, zero_mul]
    rw [show A.E y' z z' * A.E y x' x * A.E a x z * A.E o z' x' =
      A.E o z' x' * A.E a x z * A.E y x' x * A.E y' z z' by ring, hF, zero_mul]

end Conj


/-! ### The family of `𝒜` and its carriers -/

/-- **The laws of the self-passage at hand**: `T^𝒜` keeps `𝒜 ⊗ 𝒜` (Corollary 13.8(a)), the restriction is a
coisometry, and `𝒜` is closed under conjugation. -/
structure SideLaws : Prop where
  restricts : bothLegs (passM (algWire A)) * (dispBasis (algWire A) ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ)) =
    ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ dispBasis (algWire A)) * selfPass A
  coiso : selfPass A * (selfPass A)ᴴ = 1
  closedConj : ∀ g, ∃ h, (A.E g).map star = A.E h

/-- **The laws of a wire passed by `𝒜`**: the colour passes it by a magic unitary `h`, and `T^X` keeps `𝒜 ⊗ X`
with a coisometric restriction. -/
structure WireLaws (pass : Matrix (X × ι) (ι × X) ℂ) : Prop where
  blocks : CheckerboardBlockProjections pass
  restricts : bothLegs pass * (dispBasis (algWire A) ⊗ₖ (1 : Matrix X X ℂ)) =
    ((1 : Matrix X X ℂ) ⊗ₖ dispBasis (algWire A)) * restrictedPassage A pass
  coiso : restrictedPassage A pass * (restrictedPassage A pass)ᴴ = 1

/-- **The family of the algebra of a side**: the one code `𝒜`, with the labels `Fin r` and the self-passage
`S`. -/
def sideFamily (L : SideLaws A) : CodeFamily Unit where
  X := fun _ => Fin r
  cross := fun _ _ => selfPass A
  unitary := fun _ _ => ⟨iso_of_coiso _ L.coiso, L.coiso⟩
  magic := fun _ _ => restricts_magic (StepsOwnColour.passM_blocks (algWire A)) L.restricts L.coiso
  unitFlip := fun _ _ => selfPass_unitFlip A
  opposite := fun _ _ => (selfPass_selfAdjoint L.closedConj).symm
  braid := fun _ _ _ => restricts_braid (StepsOwnColour.passM_blocks (algWire A)) L.restricts L.coiso L.restricts
  fixesCopy := fun _ => selfPass_fixesCopy A

theorem sideFamily_cross (L : SideLaws A) : (sideFamily A L).cross () () = selfPass A := rfl

/-- **A wire passed by `𝒜` as a carrier of the family**, with the restricted passage. -/
def wireCarrier (L : SideLaws A) (pass : Matrix (X × ι) (ι × X) ℂ) (W : WireLaws A pass) :
    (sideFamily A L).Carrier X where
  pass := fun _ => restrictedPassage A pass
  unitary := fun _ => ⟨iso_of_coiso _ W.coiso, W.coiso⟩
  magic := fun _ => restricts_magic W.blocks W.restricts W.coiso
  braid := fun _ _ => restricts_braid W.blocks W.restricts W.coiso L.restricts

theorem wireCarrier_pass (L : SideLaws A) (pass : Matrix (X × ι) (ι × X) ℂ) (W : WireLaws A pass) :
    (wireCarrier A L pass W).pass () = restrictedPassage A pass := rfl

/-- **The passages of the numbering are the restrictions**: the self-passage of `𝒜`. -/
theorem sideFamily_isSidePassage (L : SideLaws A) :
    IsSidePassage A (sideFamily A L) () (Equiv.refl (Fin r))
      (sidePassA A (sideFamily A L) () (Equiv.refl (Fin r))) ((sideFamily A L).cross () ()) :=
  isSidePassage_of_restricts A (passM (algWire A)) (selfPass A) L.restricts

/-- **The passages of the numbering are the restrictions**: the passage of `𝒜` through a carrier. -/
theorem wireCarrier_isSidePassage (L : SideLaws A) (pass : Matrix (X × ι) (ι × X) ℂ) (W : WireLaws A pass) :
    IsSidePassage A (sideFamily A L) () (Equiv.refl (Fin r)) pass ((wireCarrier A L pass W).pass ()) :=
  isSidePassage_of_restricts A pass _ W.restricts

end SymPlGH.Paper.StepsSideFamily
