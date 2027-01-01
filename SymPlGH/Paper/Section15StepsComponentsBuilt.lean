module

public import SymPlGH.Paper.Section15StepsComponentsBuiltLaws
public import SymPlGH.Paper.Section15StepsGrades
public import SymPlGH.Evaluation.Odd.Fine.FineNatural

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 15.27(v): the closures of the maps built from `μ`, `μ^*`, the `Π_γ` and the passages

The setting of Lemma 15.27: the fine wires `F_L`, `F_R` of a support pair with their maximal codes
(`FineCodeData`), the algebra of numberings `N` of the family of the label wires of `𝒜_L` and `𝒜_R`
(`famAlg R`, Lemma 13.28), adjoined to strings of fine wires.

* `FineObj`: the strings of fine wires, built from single letters by tensor products; each is a
  carrier of the family (`FineObj.carrier`, the label wires pass it letter by letter) and is passed
  by every fine wire `F_w`, letter by letter (`FineObj.pass`).
* `FreeBuilt`: the maps of strings built from the product `μ` of a fine wire, its adjoint `μ^*`, the
  passages of the fine classes and their inverses, by composition, sums, scalars, tensor products and
  the associator.
* `BuiltMap`: the maps of `N ⊗ (string)` built from `1 ⊗ g` for `g` as above and the numbered parts
  `Π_γ` of the first letter of a string, by composition, sums and scalars.
* `built_commutes`, `built_carried`: every built map commutes with both actions of `N`, and every
  fine wire is carried across it.
* `built_closure_scalar`: **Lemma 15.27(v)**: on each component `o` of the unit, the closure of a
  built map `T` of `N ⊗ F_p` is a scalar `a`: `cl(T) o = a o` and `tr(T l(o)) = a τ(o)`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Paper.StepsNumberedAlgebra SymPlGH.Paper.StepsFamilyNumbering
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-- **A string of fine wires**: a single letter `F_b`, or the tensor product of two strings. -/
inductive FineObj : Type
  | letter (b : Bool)
  | tensor (O O' : FineObj)

namespace FineObj

variable {q : ℕ} (S T : Finset (Fin q))

/-- The coordinates of a string of fine wires. -/
def Ty : FineObj → Type
  | letter b => FineProbeLabel S T b
  | tensor O O' => Ty O × Ty O'

instance instFintypeTy : ∀ O : FineObj, Fintype (Ty S T O)
  | letter b => inferInstanceAs (Fintype (FineProbeLabel S T b))
  | tensor O O' => @instFintypeProd _ _ (instFintypeTy O) (instFintypeTy O')

instance instDecEqTy : ∀ O : FineObj, DecidableEq (Ty S T O)
  | letter b => inferInstanceAs (DecidableEq (FineProbeLabel S T b))
  | tensor O O' => @instDecidableEqProd _ _ (instDecEqTy O) (instDecEqTy O')

end FineObj

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {Xp : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T}
  (d : FineCodeData Xp CR CL)

local notation "Ty" => FineObj.Ty S T

/-- **A string of fine wires is a carrier of the family**: the label wires pass it letter by
letter. -/
def FineObj.carrier : (O : FineObj) → d.codeFamily.Carrier (Ty O)
  | .letter b => d.strandCarrier b
  | .tensor O O' => (FineObj.carrier O).tensor (FineObj.carrier O')

/-- **The passage of a string through the fine wire `F_w`**, letter by letter. -/
def FineObj.pass (w : Bool) : (O : FineObj) → Matrix (FineProbeLabel S T w × Ty O) (Ty O × FineProbeLabel S T w) ℂ
  | .letter b => finePass d b w
  | .tensor O O' => successiveCablePassage (FineObj.pass w O) (FineObj.pass w O')

theorem FineObj.pass_unitary (w : Bool) :
    ∀ O : FineObj, (O.pass d w)ᴴ * O.pass d w = 1 ∧ O.pass d w * (O.pass d w)ᴴ = 1
  | .letter b => ((fine_passages d).1 b w).2.1 |> fun h => ⟨h, ((fine_passages d).1 b w).2.2.1⟩
  | .tensor O O' => successiveCablePassage_unitary _ _ (FineObj.pass_unitary w O).1
      (FineObj.pass_unitary w O).2 (FineObj.pass_unitary w O').1 (FineObj.pass_unitary w O').2

/-- **The maps of strings built from `μ`, `μ^*` and the passages of the fine classes**, with their
inverses, by composition, sums, scalars, tensor products and the associator. -/
inductive FreeBuilt : (O₁ O₂ : FineObj) → Matrix (Ty O₂) (Ty O₁) ℂ → Prop
  | mul (b : Bool) : FreeBuilt (.tensor (.letter b) (.letter b)) (.letter b)
      (coordinateCopy (C := FineProbeLabel S T b))ᴴ
  | comul (b : Bool) : FreeBuilt (.letter b) (.tensor (.letter b) (.letter b))
      (coordinateCopy (C := FineProbeLabel S T b))
  | pass (i j : Bool) : FreeBuilt (.tensor (.letter i) (.letter j)) (.tensor (.letter j) (.letter i))
      (finePass d i j)
  | passInv (i j : Bool) : FreeBuilt (.tensor (.letter j) (.letter i)) (.tensor (.letter i) (.letter j))
      (finePass d i j)ᴴ
  | assoc (O₁ O₂ O₃ : FineObj) : FreeBuilt (.tensor O₁ (.tensor O₂ O₃)) (.tensor (.tensor O₁ O₂) O₃)
      (Evaluation.Frames.CodeFamily.Carrier.assocMat (Ty O₁) (Ty O₂) (Ty O₃))
  | assocInv (O₁ O₂ O₃ : FineObj) : FreeBuilt (.tensor (.tensor O₁ O₂) O₃) (.tensor O₁ (.tensor O₂ O₃))
      (Evaluation.Frames.CodeFamily.Carrier.assocMat (Ty O₁) (Ty O₂) (Ty O₃))ᴴ
  | id (O : FineObj) : FreeBuilt O O 1
  | comp {O₁ O₂ O₃ : FineObj} {g : Matrix (Ty O₂) (Ty O₁) ℂ} {h : Matrix (Ty O₃) (Ty O₂) ℂ} :
      FreeBuilt O₁ O₂ g → FreeBuilt O₂ O₃ h → FreeBuilt O₁ O₃ (h * g)
  | add {O₁ O₂ : FineObj} {g h : Matrix (Ty O₂) (Ty O₁) ℂ} :
      FreeBuilt O₁ O₂ g → FreeBuilt O₁ O₂ h → FreeBuilt O₁ O₂ (g + h)
  | smul {O₁ O₂ : FineObj} (a : ℂ) {g : Matrix (Ty O₂) (Ty O₁) ℂ} :
      FreeBuilt O₁ O₂ g → FreeBuilt O₁ O₂ (a • g)
  | kron {O₁ O₂ O₃ O₄ : FineObj} {g : Matrix (Ty O₂) (Ty O₁) ℂ} {h : Matrix (Ty O₄) (Ty O₃) ℂ} :
      FreeBuilt O₁ O₂ g → FreeBuilt O₃ O₄ h → FreeBuilt (.tensor O₁ O₃) (.tensor O₂ O₄) (g ⊗ₖ h)

/-- **The built maps of strings are natural for the passages of the label wires.** -/
theorem FreeBuilt.hom {O₁ O₂ : FineObj} {g : Matrix (Ty O₂) (Ty O₁) ℂ} (hg : FreeBuilt d O₁ O₂ g) :
    CodeFamily.Carrier.Hom (O₁.carrier d) (O₂.carrier d) g := by
  induction hg with
  | mul b => exact d.strand_hom_copy b
  | comul b =>
      have h := (d.strand_hom_copy b).adjoint
      rwa [Matrix.conjTranspose_conjTranspose] at h
  | pass i j => exact d.exch_hom i j
  | passInv i j => exact (d.exch_hom i j).adjoint
  | assoc O₁ O₂ O₃ => exact CodeFamily.Carrier.Hom.assoc _ _ _
  | assocInv O₁ O₂ O₃ => exact (CodeFamily.Carrier.Hom.assoc _ _ _).adjoint
  | id O => exact CodeFamily.Carrier.Hom.id _
  | comp _ _ h₁ h₂ => exact h₁.comp h₂
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | smul a _ h => exact h.smul a
  | kron _ _ h₁ h₂ => exact h₁.kron h₂

/-- **The built maps of strings commute with the passages of the fine wires.** -/
theorem FreeBuilt.natural {O₁ O₂ : FineObj} {g : Matrix (Ty O₂) (Ty O₁) ℂ} (hg : FreeBuilt d O₁ O₂ g)
    (w : Bool) : MatrixPassNatural (O₁.pass d w) (O₂.pass d w) g := by
  induction hg with
  | mul b => exact ((fine_passages d).1 b w).2.2.2.1
  | comul b =>
      have h := natural_adjoint ((fine_passages d).1 b w).2.2.2.1
        ((FineObj.tensor (.letter b) (.letter b)).pass_unitary d w).1
        ((FineObj.tensor (.letter b) (.letter b)).pass_unitary d w).2
        ((FineObj.letter b).pass_unitary d w).1
      rwa [Matrix.conjTranspose_conjTranspose] at h
  | pass i j =>
      exact (matrixPassNatural_iff_block _ _ _).2 fun v u => ((fine_passages d).2.1 i j w u.1 v.2 u.2 v.1).symm
  | passInv i j =>
      exact natural_adjoint ((matrixPassNatural_iff_block _ _ _).2 fun v u =>
        ((fine_passages d).2.1 i j w u.1 v.2 u.2 v.1).symm)
        ((FineObj.tensor (.letter i) (.letter j)).pass_unitary d w).1
        ((FineObj.tensor (.letter i) (.letter j)).pass_unitary d w).2
        ((FineObj.tensor (.letter j) (.letter i)).pass_unitary d w).1
  | assoc O₁ O₂ O₃ => exact natural_assoc _ _ _
  | assocInv O₁ O₂ O₃ =>
      exact natural_adjoint (natural_assoc _ _ _)
        ((FineObj.tensor O₁ (.tensor O₂ O₃)).pass_unitary d w).1
        ((FineObj.tensor O₁ (.tensor O₂ O₃)).pass_unitary d w).2
        ((FineObj.tensor (.tensor O₁ O₂) O₃).pass_unitary d w).1
  | id O => exact MatrixPassNatural.one _
  | comp _ _ h₁ h₂ => exact h₂.mul h₁
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | smul a _ h => exact h.smul a
  | kron _ _ h₁ h₂ => exact natural_kron h₁ h₂

/-! ### The numbered parts of the first letter of a string -/

/-- **A reader is a natural decomposition**: `θ(e_x ⊗ y) = ρ_x y` commutes with the passages of every
label wire of the family. -/
theorem reader_hom {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {Y : Type} [Fintype Y]
    [DecidableEq Y] {P : F.Carrier Y} {s : σ} (ρ : F.Reader P s) :
    CodeFamily.Carrier.Hom ((F.lineCarrier s).tensor P) P (Matrix.of fun y (p : F.X s × Y) => ρ.proj p.1 y p.2) := by
  intro t a c
  rw [CodeFamily.Carrier.tensor_pass, passageBlock_successiveCarrierPassage]
  ext y ⟨x, y'⟩
  have h := congrFun (congrFun (ρ.natural t a c x) y) y'
  simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fintype.sum_prod_type,
    kroneckerMap_apply, Matrix.of_apply, CodeFamily.lineCarrier_pass] at h ⊢
  rw [h]
  simp only [Finset.mul_sum, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun p => (p.2.1, p.2.2, p.1), fun q => (q.2.2, q.1, q.2.1),
    fun _ => rfl, fun _ => rfl⟩ _ _ (fun _ => by simp only [Equiv.coe_fn_mk]; ring)

/-- The decomposition of the letter `F_b` by the label wire of `𝒜_b`: `θ(e_x ⊗ y) = P_x y`. -/
def readerTheta (b : Bool) : Matrix (Ty (.letter b)) (d.codeFamily.X b × Ty (.letter b)) ℂ :=
  Matrix.of fun y p => (d.strandReader b).proj p.1 y p.2

/-- The decomposition of a string `F_b ⊗ O` by the label wire of `𝒜_b` on its first letter:
`θ(e_x ⊗ y ⊗ o) = P_x y ⊗ o`. -/
def firstTheta (b : Bool) (O : FineObj) :
    Matrix (Ty (.tensor (.letter b) O)) (d.codeFamily.X b × Ty (.tensor (.letter b) O)) ℂ :=
  (readerTheta d b ⊗ₖ (1 : Matrix (Ty O) (Ty O) ℂ)) *
    Evaluation.Frames.CodeFamily.Carrier.assocMat (d.codeFamily.X b) (Ty (.letter b)) (Ty O)

theorem readerTheta_hom (b : Bool) :
    CodeFamily.Carrier.Hom ((d.codeFamily.lineCarrier b).tensor ((FineObj.letter b).carrier d))
      ((FineObj.letter b).carrier d) (readerTheta d b) :=
  reader_hom (d.strandReader b)

theorem firstTheta_hom (b : Bool) (O : FineObj) :
    CodeFamily.Carrier.Hom ((d.codeFamily.lineCarrier b).tensor ((FineObj.tensor (.letter b) O).carrier d))
      ((FineObj.tensor (.letter b) O).carrier d) (firstTheta d b O) :=
  (CodeFamily.Carrier.Hom.assoc _ _ _).comp ((readerTheta_hom d b).kron (CodeFamily.Carrier.Hom.id _))

theorem decQ_readerTheta (b : Bool) (x : d.codeFamily.X b) :
    NumWires.decQ (readerTheta d b) x = fineLabel d b x := by
  ext y y'; rfl

theorem decQ_firstTheta (b : Bool) (O : FineObj) (x : d.codeFamily.X b) :
    NumWires.decQ (firstTheta d b O) x = fineLabel d b x ⊗ₖ (1 : Matrix (Ty O) (Ty O) ℂ) := by
  ext ⟨y, o⟩ ⟨y', o'⟩
  show ((readerTheta d b ⊗ₖ (1 : Matrix (Ty O) (Ty O) ℂ)) *
    Evaluation.Frames.CodeFamily.Carrier.assocMat (d.codeFamily.X b) (Ty (.letter b)) (Ty O)) (y, o) (x, (y', o')) = _
  rw [Evaluation.Frames.CodeFamily.Carrier.mul_assocMat_apply]
  simp only [kroneckerMap_apply]
  rfl

/-! ### The maps built from `μ`, `μ^*`, the `Π_γ` and the passages -/

variable {n : ℕ} {sort : Fin (n + 2) → Bool} {k : ℕ} (R : d.codeFamily.SlotResolution sort k)
  (full : ∀ s, d.codeFamily.slotCount sort s = Fintype.card (d.codeFamily.X s))

/-- **The maps of `N ⊗ (string)` built from `μ`, `μ^*`, the numbered parts `Π_γ` and the passages of
the fine classes**: the maps `1 ⊗ g` for `g` built from `μ`, `μ^*` and the passages, and the numbered
parts `Π_γ` of the first letter of a string (the part on which the label of that letter has the number
`γ`), closed under composition, sums and scalars. -/
inductive BuiltMap : (O₁ O₂ : FineObj) → Matrix (Fin k × Ty O₂) (Fin k × Ty O₁) ℂ → Prop
  | free {O₁ O₂ : FineObj} {g : Matrix (Ty O₂) (Ty O₁) ℂ} :
      FreeBuilt d O₁ O₂ g → BuiltMap O₁ O₂ ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ g)
  | part (b : Bool) (j : Fin (d.codeFamily.slotCount sort b)) :
      BuiltMap (.letter b) (.letter b) ((famWires R full).Theta (readerTheta d b) j)
  | partFirst (b : Bool) (j : Fin (d.codeFamily.slotCount sort b)) (O : FineObj) :
      BuiltMap (.tensor (.letter b) O) (.tensor (.letter b) O) ((famWires R full).Theta (firstTheta d b O) j)
  | comp {O₁ O₂ O₃ : FineObj} {T : Matrix (Fin k × Ty O₂) (Fin k × Ty O₁) ℂ}
      {U : Matrix (Fin k × Ty O₃) (Fin k × Ty O₂) ℂ} :
      BuiltMap O₁ O₂ T → BuiltMap O₂ O₃ U → BuiltMap O₁ O₃ (U * T)
  | add {O₁ O₂ : FineObj} {T T' : Matrix (Fin k × Ty O₂) (Fin k × Ty O₁) ℂ} :
      BuiltMap O₁ O₂ T → BuiltMap O₁ O₂ T' → BuiltMap O₁ O₂ (T + T')
  | smul {O₁ O₂ : FineObj} (a : ℂ) {T : Matrix (Fin k × Ty O₂) (Fin k × Ty O₁) ℂ} :
      BuiltMap O₁ O₂ T → BuiltMap O₁ O₂ (a • T)

/-- **Every built map commutes with both actions of `N`.** -/
theorem built_commutes {O₁ O₂ : FineObj} {T : Matrix (Fin k × Ty O₂) (Fin k × Ty O₁) ℂ}
    (hT : BuiltMap d R full O₁ O₂ T) :
    (famAlg R).Commutes (d.codeFamily.compPass (O₁.carrier d) sort R.ι)
      (d.codeFamily.compPass (O₂.carrier d) sort R.ι) T := by
  induction hT with
  | free hg =>
      refine ⟨⟨?_, ?_⟩, fun w _ => fam_carrierMap R _ _ _ (hg.hom d) w⟩
      · rw [show (famAlg R).O = 1 from rfl, Matrix.one_kronecker_one, Matrix.one_mul]
      · rw [show (famAlg R).O = 1 from rfl, Matrix.one_kronecker_one, Matrix.mul_one]
  | part b j => exact fam_Theta_commutes R full b _ _ (readerTheta_hom d b) j
  | partFirst b j O => exact fam_Theta_commutes R full b _ _ (firstTheta_hom d b O) j
  | comp _ _ h₁ h₂ => exact commutes_comp h₂ h₁
  | add _ _ h₁ h₂ => exact commutes_add h₁ h₂
  | smul a _ h => exact commutes_smul a h

/-- **Every fine wire is carried across a built map**: the passage of `N ⊗ (string)` through `F_w`,
the string letter by letter and then `N`, carries the map across. -/
theorem built_carried {O₁ O₂ : FineObj} {T : Matrix (Fin k × Ty O₂) (Fin k × Ty O₁) ℂ}
    (hT : BuiltMap d R full O₁ O₂ T) (w : Bool) :
    Carried (famPass R full (d.strandCarrier w)).Pn (O₁.pass d w) (O₂.pass d w) T := by
  induction hT with
  | free hg => exact carried_idTensor _ _ _ _ (hg.natural d w)
  | part b j =>
      refine carried_Theta (famPass R full (d.strandCarrier w)) b _ j _ ((d.strandCarrier w).magic b)
        fun a => ?_
      simp only [decQ_readerTheta]
      exact finePass_passing d b w a
  | partFirst b j O =>
      refine carried_Theta (famPass R full (d.strandCarrier w)) b _ j _ ((d.strandCarrier w).magic b)
        fun a => ?_
      simp only [decQ_firstTheta]
      exact succ_keeps_label (finePass d b w) (O.pass d w) (fineLabel d b)
        (fun y a => (passageBlock (d.pass b w) y a)ᴴ) (fun a => finePass_passing d b w a) a
  | comp _ _ h₁ h₂ => exact carried_comp _ _ _ _ h₂ h₁
  | add _ _ h₁ h₂ => exact carried_add _ _ _ h₁ h₂
  | smul a _ h => exact carried_smul _ _ _ a h

/-! ### The cup of a fine wire -/

theorem ofFn_prod_ite {N : ℕ} {C : Fin N → Type} [∀ i, DecidableEq (C i)] (a c : ∀ i, C i) :
    (List.ofFn fun i => if a i = c i then (1 : Matrix Unit Unit ℂ) else 0).prod =
      if a = c then 1 else 0 := by
  by_cases h : a = c
  · subst h
    rw [if_pos rfl]
    refine List.prod_eq_one fun x hx => ?_
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    simp
  · rw [if_neg h]
    obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    exact List.prod_eq_zero (List.mem_ofFn.2 ⟨i, by simp [hi]⟩)

/-- The passage of the list wire through the unit carrier is the identity. -/
theorem passageBlock_compPass_unitC (l' l : Fin k) :
    passageBlock (d.codeFamily.compPass (CodeFamily.Carrier.unitC d.codeFamily) sort R.ι) l' l =
      if l' = l then 1 else 0 := by
  rw [CodeFamily.passageBlock_compPass]
  have hb : ∀ A C : d.codeFamily.Tup sort,
      passageBlock (d.codeFamily.framePassage (CodeFamily.Carrier.unitC d.codeFamily) sort) A C =
        if A = C then 1 else 0 := by
    intro A C
    rw [Evaluation.Odd.Opened.passageBlock_cablePass, Evaluation.Odd.Opened.cableBlocks]
    simp only [CodeFamily.Carrier.unitC_block]
    exact ofFn_prod_ite A C
  have e : ∑ x, star (R.ι x l') * R.ι x l = if l' = l then 1 else 0 := by
    have := congrFun (congrFun R.iso l') l
    simpa only [Matrix.mul_apply, Matrix.one_apply, Matrix.conjTranspose_apply] using this
  simp only [hb, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← Finset.sum_smul, e]
  split_ifs <;> simp

/-- **The passage of `N` through `F_p ⊗ F_p` carries the cup `Ω = μ^* 𝟙` of `F_p` and its adjoint
across**: the cup is built from `μ^*` and the unit, which the label wires pass. -/
theorem strand_cupPassesNum (p : Bool) :
    CupPassesNum (famAlg R) (famPass R full (d.strandCarrier p)).Pn := by
  set P := d.strandCarrier p
  set Ω : Matrix (FineProbeLabel S T p × FineProbeLabel S T p) Unit ℂ :=
    coordinateCopy (C := FineProbeLabel S T p) * onesCol (FineProbeLabel S T p) with hΩ
  have hcopy : CodeFamily.Carrier.Hom P (P.tensor P) (coordinateCopy (C := FineProbeLabel S T p)) := by
    have h := (d.strand_hom_copy p).adjoint
    rwa [Matrix.conjTranspose_conjTranspose] at h
  have hom : CodeFamily.Carrier.Hom (CodeFamily.Carrier.unitC d.codeFamily) (P.tensor P) Ω :=
    (d.strand_hom_unit p).comp hcopy
  have Ωapp : ∀ y y', Ω (y, y') () = if y = y' then 1 else 0 := by
    intro y y'
    simp only [hΩ, Matrix.mul_apply, coordinateCopy, onesCol, Matrix.of_apply, mul_one, Prod.mk.injEq]
    by_cases h : y = y'
    · subst h; simp
    · simp [h, Ne.symm h]
  have blk : ∀ l' l, passageBlock (d.codeFamily.compPass (P.tensor P) sort R.ι) l' l =
      ∑ h, passageBlock (d.codeFamily.compPass P sort R.ι) h l ⊗ₖ
        passageBlock (d.codeFamily.compPass P sort R.ι) l' h := by
    intro l' l
    rw [CodeFamily.compPass_tensor R, passageBlock_successiveCarrierPassage]
  set Pn := d.codeFamily.compPass P sort R.ι with hPn
  have E1 : ∀ l' l y₁ y₂, ∑ y, ∑ h, Pn (y₁, h) (l, y) * Pn (y₂, l') (h, y) =
      if l' = l ∧ y₁ = y₂ then 1 else 0 := by
    intro l' l y₁ y₂
    have e := congrFun (congrFun (CodeFamily.Carrier.Hom.compPass R hom l' l) (y₁, y₂)) ()
    rw [blk, passageBlock_compPass_unitC d R] at e
    simp only [Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type, kroneckerMap_apply, Ωapp,
      passageBlock, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at e
    rw [e]
    by_cases h : l' = l
    · subst h; by_cases h' : y₁ = y₂ <;> simp [h']
    · simp [h]
  have E2 : ∀ l' l y₁ y₂, ∑ y, ∑ h, Pn (y, h) (l, y₁) * Pn (y, l') (h, y₂) =
      if l' = l ∧ y₁ = y₂ then 1 else 0 := by
    intro l' l y₁ y₂
    have e := congrFun (congrFun (CodeFamily.Carrier.Hom.compPass R hom.adjoint l' l) ()) (y₁, y₂)
    rw [blk, passageBlock_compPass_unitC d R] at e
    simp only [Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type, kroneckerMap_apply,
      Matrix.conjTranspose_apply, Ωapp, passageBlock, apply_ite star, star_one, star_zero, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at e
    rw [← e]
    by_cases h : l' = l
    · subst h; by_cases h' : y₁ = y₂ <;> simp [Ωapp, h', eq_comm]
    · simp [h]
  have O1 : (famAlg R).O = 1 := rfl
  refine ⟨fun t b y₁ y₂ => ?_, fun t b y₁ y₂ => ?_⟩
  · change ∑ y, ∑ h, Pnᴴ (t, y₁) (y, h) * Pnᴴ (h, y₂) (y, b) = _
    simp only [Matrix.conjTranspose_apply, O1, Matrix.one_apply]
    rw [show (∑ y, ∑ h, star (Pn (y, h) (t, y₁)) * star (Pn (y, b) (h, y₂))) =
      star (∑ y, ∑ h, Pn (y, h) (t, y₁) * Pn (y, b) (h, y₂)) by simp [star_sum, mul_comm], E2]
    by_cases h : b = t
    · subst h; by_cases h' : y₁ = y₂ <;> simp [h']
    · simp [h, Ne.symm h]
  · change ∑ y, ∑ h, Pnᴴ (t, y) (y₁, h) * Pnᴴ (h, y) (y₂, b) = _
    simp only [Matrix.conjTranspose_apply, O1, Matrix.one_apply]
    rw [show (∑ y, ∑ h, star (Pn (y₁, h) (t, y)) * star (Pn (y₂, b) (h, y))) =
      star (∑ y, ∑ h, Pn (y₁, h) (t, y) * Pn (y₂, b) (h, y)) by simp [star_sum, mul_comm], E1]
    by_cases h : b = t
    · subst h; by_cases h' : y₁ = y₂ <;> simp [h']
    · simp [h, Ne.symm h]

/-- **The passages of the fine classes have checkerboard blocks**: they are unitary, natural for
the product of the passing wire, and carry `𝟙` across. -/
theorem finePass_checkerboard (p w : Bool) : CheckerboardBlockProjections (finePass d p w) := by
  obtain ⟨-, iso, coiso, copy, -, units⟩ := (fine_passages d).1 p w
  refine checkerboardBlockProjections_of_copyNatural _ iso coiso copy fun a => ?_
  ext u b
  simp only [Matrix.sum_apply, passageBlock, Matrix.one_apply]
  exact units.first u a b

/-! ### Lemma 15.27(v) -/

/-- The passages of the list wire through the two fine wires, which define the components of the
unit. -/
abbrev fineListPass (w : Bool) := famPass R full (d.strandCarrier w)

/-- **Lemma 15.27(v)**: let `T` be a map of `N ⊗ F_p` built from `μ`, `μ^*`, the numbered parts
`Π_γ` and the passages of the fine classes. On each component `o` of the unit (for the simple summands
`Sm` of `N`), the closure of `T` is a scalar `a`: `cl(T) o = a o`, and `tr(T l(o)) = a τ(o)`, `τ` the
trace of `N`. -/
theorem built_closure_scalar (p : Bool) {T : Matrix (Fin k × Ty (.letter p)) (Fin k × Ty (.letter p)) ℂ}
    (hT : BuiltMap d R full (.letter p) (.letter p) T) (Sm : Summands (famAlg R)) {o : Fin k → ℂ}
    (ho : IsComponent (famAlg R) (fineListPass d R full) Sm o) :
    ∃ a : ℂ, (famAlg R).mul (clo T *ᵥ (famAlg R).u) o = a • o ∧
      (T * (famAlg R).lact o).trace = a * (leftMulM (famAlg R).m o).trace :=
  closure_scalar (famAlg R) (fineListPass d R full) Sm (famPass R full (d.strandCarrier p))
    (strand_cupPassesNum d R full p) T (built_commutes d R full hT) (fun w => finePass d p w)
    (fun w => dualPass (finePass d p w)) (fun w => built_carried d R full hT w)
    (fun w => cupCarried_of_checkerboard (finePass_checkerboard d p w) ((fine_passages d).1 p w).2.2.1) ho

/-- **Lemma 15.27(v), with the components**: the algebra of numberings has simple summands; the
components of the unit are central projections with the sum `1`, the minimal ones among the central
elements `z` with `l(z) = r(z)` on `N ⊗ F_L` and `N ⊗ F_R`; and on each component the closure of every
map of `N ⊗ F_p` built from `μ`, `μ^*`, the `Π_γ` and the passages is a scalar. -/
theorem built_closures (p : Bool) :
    ∃ Sm : Summands (famAlg R),
      ((∀ o, IsComponent (famAlg R) (fineListPass d R full) Sm o → IsCentralProjNum (famAlg R) o ∧ o ≠ 0) ∧
        (∀ o o', IsComponent (famAlg R) (fineListPass d R full) Sm o →
          IsComponent (famAlg R) (fineListPass d R full) Sm o' → o ≠ o' → (famAlg R).mul o o' = 0) ∧
        ∑ o ∈ Finset.univ.image (componentUnit (famAlg R) (fineListPass d R full) Sm), o = numOne (famAlg R) ∧
        (∀ o, IsComponent (famAlg R) (fineListPass d R full) Sm o ↔
          IsMinimalBalanced (famAlg R) (fineListPass d R full) o)) ∧
      ∀ T : Matrix (Fin k × Ty (.letter p)) (Fin k × Ty (.letter p)) ℂ,
        BuiltMap d R full (.letter p) (.letter p) T →
        ∀ o, IsComponent (famAlg R) (fineListPass d R full) Sm o →
          ∃ a : ℂ, (famAlg R).mul (clo T *ᵥ (famAlg R).u) o = a • o ∧
            (T * (famAlg R).lact o).trace = a * (leftMulM (famAlg R).m o).trace := by
  obtain ⟨Sm⟩ := exists_summands (famAlg R) (famAlg_frobenius R)
  obtain ⟨h1, h2, h3, h4, -⟩ := components (famAlg R) (fineListPass d R full) Sm
  exact ⟨Sm, ⟨h1, h2, h3, h4⟩, fun T hT o ho => built_closure_scalar d R full p hT Sm ho⟩

end SymPlGH.Paper.Section15Steps
