module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.LoopGauge

/-!
# The passage of one code letter and scalar multiples of readings

See Lemmas 17.26 and 17.27 (the passages of the code
legs). A literal passage of the word `κ ⊗ 1` past a word,
read through the right unitor of the code letter, is a literal passage of the code letter past the word
(`passage_of_passageK_one`), so the literal passages of every power of the code follow from it
(`passageK_exists`). The weights of a multiple of a cup scale by the squared modulus of the scalar
(`loopWeight_smul`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.CodeLegs

open Matrix SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Ordinary
  SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker BigOperators

variable {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {D : ℕ} (C : CodeFibre Φ D)

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

/-- The right unitor of the code letter, on the word `κ ⊗ 1`. -/
abbrev unitRK : Mat F.dim (kWord (ι := ι) 1) codeLetter :=
  ofEquiv (Equiv.prodUnique (Index F.dim (codeLetter : Word (Option ι))) Unit)

/-- The inverse right unitor of the code letter, on the word `κ ⊗ 1`. -/
abbrev unitRKInv : Mat F.dim codeLetter (kWord (ι := ι) 1) :=
  ofEquiv (Equiv.prodUnique (Index F.dim (codeLetter : Word (Option ι))) Unit).symm

/-- The passage of the code letter read off a passage of `κ ⊗ 1` through the right unitor of the code letter. -/
def passOne {W : Word (Option ι)} (M : Mat F.dim (.tensor (kWord 1) W) (.tensor W (kWord 1))) :
    Mat F.dim (.tensor codeLetter W) (.tensor W codeLetter) :=
  ((1 : Mat F.dim W W) ⊗ₖ (unitRK (F := F))) * (M * ((unitRKInv (F := F)) ⊗ₖ (1 : Mat F.dim W W)))

/-- The passage of one code letter is real when the passage map is. -/
theorem passOne_real {W : Word (Option ι)} {M : Mat F.dim (.tensor (kWord 1) W) (.tensor W (kWord 1))}
    (hM : RReal M) : RReal (passOne M) :=
  (((((RReal.of_diagram (F := F) (.adjoint (.unitR codeLetter))).congr (ofEquiv_adj _)).kron
    (RReal.one W)).comp hM)).comp ((RReal.one W).kron (RReal.of_diagram (F := F) (.unitR codeLetter)))

/-- **A literal passage of `κ ⊗ 1` past a word gives a literal passage of the code letter.** -/
theorem passage_of_passageK_one {W : Word (Option ι)} {M : Mat F.dim (.tensor (kWord 1) W) (.tensor W (kWord 1))}
    (hM : RReal M) (h : PassageK C 1 M hM.mem) : Passage C (passOne M) (passOne_real hM).mem := by
  intro a c i η
  have hρi : (unitRKInv (F := F)) ∈ F.homSpan codeLetter (kWord 1) := mem_unitR_symm codeLetter
  have hρ : (unitRK (F := F)) ∈ F.homSpan (kWord 1) codeLetter := F.read_mem (.unitR codeLetter)
  have hK1 : (unitRKInv (F := F)) ⊗ₖ (1 : Mat F.dim W W) ∈ F.homSpan (.tensor codeLetter W) (.tensor (kWord 1) W) :=
    F.tensor_mem hρi (F.one_mem W)
  have hK2 : (1 : Mat F.dim W W) ⊗ₖ (unitRK (F := F)) ∈ F.homSpan (.tensor W (kWord 1)) (.tensor W codeLetter) :=
    F.tensor_mem (F.one_mem W) hρ
  have hMK := F.comp_mem hK1 hM.mem
  have hu : Φ.map ⟨_, hρi⟩ a a *ᵥ C.pv a i = ptW C (kWord 1) a (i, ()) := unitR_symm_mulVec codeLetter a a (C.pv a i)
  have hu2 : Φ.map ⟨_, hρ⟩ c c *ᵥ ptW C (kWord 1) c (i, ()) = C.pv c i := Φ.J_unitR codeLetter c c (C.pv c i)
  have e1 : Φ.map ⟨_, hK1⟩ a c *ᵥ (Φ.J codeLetter W a c *ᵥ relTensorVec (I₁ := fun m => Φ.Idx codeLetter a m)
      (I₂ := fun m => Φ.Idx W m c) a (C.pv a i) η) = Φ.J (kWord 1) W a c *ᵥ
      relTensorVec (I₁ := fun m => Φ.Idx (kWord 1) a m) (I₂ := fun m => Φ.Idx W m c) a
        (ptW C (kWord 1) a (i, ())) η := by
    have e := Φ.j_natural ⟨_, hρi⟩ ⟨1, F.one_mem W⟩ a c a (C.pv a i) η
    rw [hu, Φ.map_one, Matrix.one_mulVec] at e
    exact e
  have e2 : Φ.map ⟨_, hK2⟩ a c *ᵥ (Φ.J W (kWord 1) a c *ᵥ relTensorVec (I₁ := fun m => Φ.Idx W a m)
      (I₂ := fun m => Φ.Idx (kWord 1) m c) c η (ptW C (kWord 1) c (i, ()))) = Φ.J W codeLetter a c *ᵥ
      relTensorVec (I₁ := fun m => Φ.Idx W a m) (I₂ := fun m => Φ.Idx codeLetter m c) c η (C.pv c i) := by
    have e := Φ.j_natural ⟨1, F.one_mem W⟩ ⟨_, hρ⟩ a c c η (ptW C (kWord 1) c (i, ()))
    rw [hu2, Φ.map_one, Matrix.one_mulVec] at e
    exact e
  have hmap : Φ.map ⟨passOne M, (passOne_real hM).mem⟩ a c *ᵥ (Φ.J codeLetter W a c *ᵥ
      relTensorVec (I₁ := fun m => Φ.Idx codeLetter a m) (I₂ := fun m => Φ.Idx W m c) a (C.pv a i) η) =
      Φ.map ⟨_, hK2⟩ a c *ᵥ (Φ.map ⟨M, hM.mem⟩ a c *ᵥ (Φ.map ⟨_, hK1⟩ a c *ᵥ (Φ.J codeLetter W a c *ᵥ
        relTensorVec (I₁ := fun m => Φ.Idx codeLetter a m) (I₂ := fun m => Φ.Idx W m c) a (C.pv a i) η))) := by
    rw [← map_mul_mulVec hK1 hM.mem hMK, ← map_mul_mulVec hMK hK2]
    rfl
  rw [hmap, e1, h a c (i, ()) η, e2]

/-- The cup vector of a multiple of a cup is the multiple of its cup vector. -/
theorem cupVecL_smul {Ab A : Word (Option ι)} (s : ℂ) (ω : Mat F.dim .empty (.tensor Ab A)) (hω : ω ∈ F.homSpan _ _)
    (x : J₀) : cupVecL Φ (s • ω) (Submodule.smul_mem _ s hω) x = s • cupVecL Φ ω hω x := by
  unfold cupVecL
  have e : Φ.map ⟨s • ω, Submodule.smul_mem _ s hω⟩ x x = s • Φ.map ⟨ω, hω⟩ x x := Φ.map_smul s ⟨ω, hω⟩ x x
  rw [e, Matrix.smul_mulVec, Matrix.mulVec_smul]

/-- **The weights of a multiple of a cup are the weights times the squared modulus of the scalar.** -/
theorem loopWeight_smul {Ab A : Word (Option ι)} (s : ℂ) (ω : Mat F.dim .empty (.tensor Ab A))
    (hω : ω ∈ F.homSpan _ _) (x b : J₀) :
    loopWeight Φ (s • ω) (Submodule.smul_mem _ s hω) x b = (star s * s) * loopWeight Φ ω hω x b := by
  unfold loopWeight
  rw [cupVecL_smul s ω hω x, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, star_mul']
  ring

/-- A literal passage stays literal along an equality of maps. -/
theorem PassageK.congr {W : Word (Option ι)} {m : ℕ} {M M' : Mat F.dim (.tensor (kWord m) W) (.tensor W (kWord m))}
    {hM : M ∈ F.homSpan _ _} (h : PassageK C m M hM) (e : M = M') (hM' : M' ∈ F.homSpan _ _) :
    PassageK C m M' hM' := by
  subst e
  exact h

/-- **The loop average of a multiple of a cup**, with the weight times the squared modulus of the scalar. -/
theorem loopAvg_smul {Ab A : Word (Option ι)} (κ : ℂ) {ω : Mat F.dim .empty (.tensor Ab A)} (hω : ω ∈ F.homSpan _ _)
    (x₀ : J₀) {Y : Type} (y : J₀ → Y) {qw : ℂ}
    (h : ∀ f : Y → ℂ, ∑ b, loopWeight Φ ω hω x₀ b * f (y b) = qw * ((Fintype.card J₀ : ℂ)⁻¹ * ∑ x, f (y x))) :
    ∀ f : Y → ℂ, ∑ b, loopWeight Φ (κ • ω) (Submodule.smul_mem _ κ hω) x₀ b * f (y b) =
      (star κ * κ * qw) * ((Fintype.card J₀ : ℂ)⁻¹ * ∑ x, f (y x)) := by
  intro f
  have e : ∀ b, loopWeight Φ (κ • ω) (Submodule.smul_mem _ κ hω) x₀ b * f (y b) =
      (star κ * κ) * (loopWeight Φ ω hω x₀ b * f (y b)) := fun b => by
    rw [loopWeight_smul, mul_assoc]
  rw [Finset.sum_congr rfl fun b _ => e b, ← Finset.mul_sum, h f]
  ring

/-- **The loop average of a cup from that of a nonzero multiple.** -/
theorem loopAvg_unsmul {Ab A : Word (Option ι)} {κ : ℂ} (hκ : κ ≠ 0) {ω : Mat F.dim .empty (.tensor Ab A)}
    (hω : ω ∈ F.homSpan _ _) (x₀ : J₀) {Y : Type} (y : J₀ → Y) {q : ℂ}
    (h : ∀ f : Y → ℂ, ∑ b, loopWeight Φ (κ • ω) (Submodule.smul_mem _ κ hω) x₀ b * f (y b) =
      q * ((Fintype.card J₀ : ℂ)⁻¹ * ∑ x, f (y x))) :
    ∀ f : Y → ℂ, ∑ b, loopWeight Φ ω hω x₀ b * f (y b) =
      ((star κ * κ)⁻¹ * q) * ((Fintype.card J₀ : ℂ)⁻¹ * ∑ x, f (y x)) := by
  intro f
  have hk : star κ * κ ≠ 0 := mul_ne_zero (star_ne_zero.mpr hκ) hκ
  have e₀ : ∀ b, loopWeight Φ (κ • ω) (Submodule.smul_mem _ κ hω) x₀ b * f (y b) =
      (star κ * κ) * (loopWeight Φ ω hω x₀ b * f (y b)) := fun b => by
    rw [loopWeight_smul, mul_assoc]
  have e := h f
  rw [Finset.sum_congr rfl fun b _ => e₀ b, ← Finset.mul_sum] at e
  rw [mul_assoc ((star κ * κ)⁻¹), ← e, ← mul_assoc, inv_mul_cancel₀ hk, one_mul]

end SymPlGH.Evaluation.Ordinary.TypedRecord.CodeLegs
