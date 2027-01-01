module

public import SymPlGH.Paper.Section15StepsComponentsBuilt
public import SymPlGH.Evaluation.Odd.Record.PinCable

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 15.27(v): numbered parts at every letter of a string

`Section15StepsComponentsBuilt` takes the numbered parts `Π_γ` on the first letter of a string. Here
they are taken on a letter `F_b` at any place of a string `O_l ⊗ F_b ⊗ O_r`: the label of `F_b` is read
after the label wire has passed the strings `O_l` on its left (`leftTheta`), as the numbering is
adjoined on the left of the string.

* `succ_keeps_label_left`: the label kept by a passage through a string with a left part, from the
  label kept by the right part and the braid of the passages.
* `FineObj.pass_hom`: the passage of a string through a fine wire is a natural map of carriers.
* `BuiltMapAt`: the maps built from `μ`, `μ^*`, the numbered parts of every letter of a string and the
  passages of the fine classes; it contains `BuiltMap` (`BuiltMap.at`).
* `builtAt_closure_scalar`, `builtAt_closures`: **Lemma 15.27(v)** for these maps.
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

section Generic

variable {Z U Yl Y : Type} [Fintype Z] [DecidableEq Z] [Fintype U] [DecidableEq U] [Fintype Yl]
  [DecidableEq Yl] [Fintype Y] [DecidableEq Y]

/-- **The label kept by a passage through a string with a left part**: let the passage `cY` of `Y`
through `Z` carry `Q_a` to `∑_x B_{xa} ⊗ Q_x`, and let the passage `cl` of `Yl` through `Z` braid
with the blocks `G` of the label through `Yl` and `B` of the label through `Z`. Then the successive
passage of `Yl ⊗ Y` carries `∑_{a'} G_{a'a} ⊗ Q_{a'}` to `∑_y B_{ya} ⊗ ∑_{a'} G_{a'y} ⊗ Q_{a'}`. -/
theorem succ_keeps_label_left (cl : Matrix (Z × Yl) (Yl × Z) ℂ) (cY : Matrix (Z × Y) (Y × Z) ℂ)
    (G : U → U → Matrix Yl Yl ℂ) (Q : U → Matrix Y Y ℂ) (B : U → U → Matrix Z Z ℂ)
    (hY : ∀ a, cY * (Q a ⊗ₖ (1 : Matrix Z Z ℂ)) = (∑ x, B x a ⊗ₖ Q x) * cY)
    (braid : ∀ x a, (∑ h, B h a ⊗ₖ G x h) * cl = cl * ∑ h, G h a ⊗ₖ B x h) (a : U) :
    successiveCablePassage cl cY * ((∑ a', G a' a ⊗ₖ Q a') ⊗ₖ (1 : Matrix Z Z ℂ)) =
      (∑ y, B y a ⊗ₖ ∑ a', G a' y ⊗ₖ Q a') * successiveCablePassage cl cY := by
  have HY : ∀ a' z₁ y y' z', ∑ y₁, cY (z₁, y) (y₁, z') * Q a' y₁ y' =
      ∑ x, ∑ z₂, ∑ y₂, B x a' z₁ z₂ * Q x y y₂ * cY (z₂, y₂) (y', z') := by
    intro a' z₁ y y' z'
    have e := congrFun (congrFun (hY a') (z₁, y)) (y', z')
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
      Matrix.sum_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.sum_mul] at e
    rw [e]
    simp only [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv ⟨fun p => (p.2.2, p.1, p.2.1), fun q => (q.2.1, q.2.2, q.1),
      fun _ => rfl, fun _ => rfl⟩ _ _ (fun _ => rfl)
  have HB : ∀ x z o o' z₂, ∑ a', ∑ z₁, ∑ o₁, cl (z, o) (o₁, z₁) * G a' a o₁ o' * B x a' z₁ z₂ =
      ∑ h, ∑ z₃, ∑ o₃, B h a z z₃ * G x h o o₃ * cl (z₃, o₃) (o', z₂) := by
    intro x z o o' z₂
    have e := congrFun (congrFun (braid x a) (z, o)) (o', z₂)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.sum_apply,
      Finset.sum_mul, Finset.mul_sum] at e
    rw [show (∑ a', ∑ z₁, ∑ o₁, cl (z, o) (o₁, z₁) * G a' a o₁ o' * B x a' z₁ z₂) =
        ∑ o₁, ∑ z₁, ∑ a', cl (z, o) (o₁, z₁) * (G a' a o₁ o' * B x a' z₁ z₂) from by
          simp only [← Fintype.sum_prod_type']
          exact Fintype.sum_equiv ⟨fun p => (p.2.2, p.2.1, p.1), fun q => (q.2.2, q.2.1, q.1),
            fun _ => rfl, fun _ => rfl⟩ _ _ (fun _ => by simp only [Equiv.coe_fn_mk]; ring), ← e]
    simp only [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv ⟨fun p => (p.2.2, p.1, p.2.1), fun q => (q.2.1, q.2.2, q.1),
      fun _ => rfl, fun _ => rfl⟩ _ _ (fun _ => rfl)
  ext ⟨z, o, y⟩ ⟨⟨o', y'⟩, z'⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    Matrix.sum_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    successiveCablePassage, passageBlock]
  calc ∑ o₁, ∑ y₁, (∑ z₁, cl (z, o) (o₁, z₁) * cY (z₁, y) (y₁, z')) * ∑ a', G a' a o₁ o' * Q a' y₁ y'
      = ∑ a', ∑ z₁, (∑ o₁, cl (z, o) (o₁, z₁) * G a' a o₁ o') *
          ∑ y₁, cY (z₁, y) (y₁, z') * Q a' y₁ y' := by
        simp only [Finset.mul_sum, Finset.sum_mul, ← Fintype.sum_prod_type']
        exact Fintype.sum_equiv ⟨fun p => (p.2.2.1, p.2.2.2, p.2.1, p.1),
          fun q => (q.2.2.2, q.2.2.1, q.1, q.2.1), fun _ => rfl, fun _ => rfl⟩ _ _
          (fun _ => by simp only [Equiv.coe_fn_mk]; ring)
    _ = ∑ a', ∑ z₁, (∑ o₁, cl (z, o) (o₁, z₁) * G a' a o₁ o') *
          ∑ x, ∑ z₂, ∑ y₂, B x a' z₁ z₂ * Q x y y₂ * cY (z₂, y₂) (y', z') := by simp only [HY]
    _ = ∑ x, ∑ z₂, ∑ y₂, Q x y y₂ * cY (z₂, y₂) (y', z') *
          ∑ a', ∑ z₁, ∑ o₁, cl (z, o) (o₁, z₁) * G a' a o₁ o' * B x a' z₁ z₂ := by
        simp only [Finset.mul_sum, Finset.sum_mul, ← Fintype.sum_prod_type']
        exact Fintype.sum_equiv ⟨fun p => (p.2.2.1.1, p.2.2.1.2.1, p.2.2.1.2.2, p.1, p.2.1, p.2.2.2),
          fun q => (q.2.2.2.1, q.2.2.2.2.1, (q.1, q.2.1, q.2.2.1), q.2.2.2.2.2), fun _ => rfl, fun _ => rfl⟩ _ _
          (fun _ => by simp only [Equiv.coe_fn_mk]; ring)
    _ = ∑ x, ∑ z₂, ∑ y₂, Q x y y₂ * cY (z₂, y₂) (y', z') *
          ∑ h, ∑ z₃, ∑ o₃, B h a z z₃ * G x h o o₃ * cl (z₃, o₃) (o', z₂) := by simp only [HB]
    _ = _ := by
        simp only [Finset.mul_sum, Finset.sum_mul, ← Fintype.sum_prod_type']
        exact Fintype.sum_equiv ⟨fun p => (p.2.2.2.2.1, p.2.2.2.2.2, p.2.2.1, p.2.1, p.2.2.2.1, p.1),
          fun q => (q.2.2.2.2.2, q.2.2.2.1, q.2.2.1, q.2.2.2.2.1, q.1, q.2.1), fun _ => rfl, fun _ => rfl⟩ _ _
          (fun _ => by simp only [Equiv.coe_fn_mk]; ring)

open Evaluation.Frames.CodeFamily.Carrier in
theorem mul_assocMat_adj_apply {A B C V : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] (M : Matrix V (A × (B × C)) ℂ) (v : V) (x : A) (y : B) (z : C) :
    (M * (assocMat A B C)ᴴ) v ((x, y), z) = M v (x, (y, z)) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (x, (y, z))]
  · simp [assocMat]
  · rintro ⟨x', ⟨y', z'⟩⟩ _ h
    simp only [conjTranspose_apply, assocMat, of_apply]
    split_ifs with hh
    · obtain ⟨rfl, rfl, rfl⟩ := hh
      exact absurd rfl h
    · simp
  · simp

open Evaluation.Frames.CodeFamily.Carrier in
/-- **The successive passage as a composite**: `Yl ⊗ Y` passes `Z` by `Y` passing first and then
`Yl`, with the associators. -/
theorem successiveCablePassage_eq_comp {Yl Y : Type} [Fintype Yl] [DecidableEq Yl] [Fintype Y]
    [DecidableEq Y] (c₁ : Matrix (Z × Yl) (Yl × Z) ℂ) (c₂ : Matrix (Z × Y) (Y × Z) ℂ) :
    successiveCablePassage c₁ c₂ =
      (assocMat Z Yl Y)ᴴ * ((c₁ ⊗ₖ (1 : Matrix Y Y ℂ)) * (assocMat Yl Z Y *
        (((1 : Matrix Yl Yl ℂ) ⊗ₖ c₂) * (assocMat Yl Y Z)ᴴ))) := by
  ext ⟨z, u, s⟩ ⟨⟨v, t⟩, z'⟩
  rw [SymPlGH.Evaluation.Odd.Fine.FineCodeData.assocMat_adj_mul_apply', Matrix.mul_apply, Fintype.sum_prod_type,
    Fintype.sum_prod_type]
  simp only [assocMat_mul_apply, mul_assocMat_adj_apply, kroneckerMap_apply, Matrix.one_apply,
    successiveCablePassage, passageBlock, ite_mul, one_mul, zero_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Fintype.sum_prod_type,
    Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [Matrix.mul_apply]
  rfl

end Generic

/-! ### The label of a letter read through the strings on its left -/

section Left

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {Yl Y : Type} [Fintype Yl]
  [DecidableEq Yl] [Fintype Y] [DecidableEq Y]

open Evaluation.Frames.CodeFamily.Carrier in
/-- **The decomposition read through a left string**: for a decomposition `θ` of `Y` by the label
wire `L_s` and a carrier `Yl`, the decomposition of `Yl ⊗ Y` in which the label first passes `Yl`
and then reads `Y` by `θ`. -/
def leftTheta (Pl : F.Carrier Yl) (s : σ) (θ : Matrix Y (F.X s × Y) ℂ) : Matrix (Yl × Y) (F.X s × (Yl × Y)) ℂ :=
  ((1 : Matrix Yl Yl ℂ) ⊗ₖ θ) * ((assocMat Yl (F.X s) Y)ᴴ *
    ((Pl.pass s ⊗ₖ (1 : Matrix Y Y ℂ)) * assocMat (F.X s) Yl Y))

theorem leftTheta_hom {P : F.Carrier Y} (Pl : F.Carrier Yl) (s : σ) {θ : Matrix Y (F.X s × Y) ℂ}
    (hθ : CodeFamily.Carrier.Hom ((F.lineCarrier s).tensor P) P θ) :
    CodeFamily.Carrier.Hom ((F.lineCarrier s).tensor (Pl.tensor P)) (Pl.tensor P) (leftTheta Pl s θ) := by
  unfold leftTheta
  have h1 := CodeFamily.Carrier.Hom.assoc (F.lineCarrier s) Pl P
  have h2 := (Evaluation.Odd.Record.linePass_hom Pl s).kron (CodeFamily.Carrier.Hom.id P)
  have h3 := (CodeFamily.Carrier.Hom.assoc Pl (F.lineCarrier s) P).adjoint
  have h4 := (CodeFamily.Carrier.Hom.id Pl).kron hθ
  have h7 := (h1.comp (h2.comp h3)).comp h4
  simpa only [Matrix.mul_assoc] using h7

open Evaluation.Frames.CodeFamily.Carrier in
theorem decQ_leftTheta (Pl : F.Carrier Yl) (s : σ) (θ : Matrix Y (F.X s × Y) ℂ) (a : F.X s) :
    NumWires.decQ (leftTheta Pl s θ) a =
      ∑ a', passageBlock (Pl.pass s) a' a ⊗ₖ NumWires.decQ θ a' := by
  ext ⟨o, y⟩ ⟨o', y'⟩
  show (((1 : Matrix Yl Yl ℂ) ⊗ₖ θ) * ((assocMat Yl (F.X s) Y)ᴴ *
    ((Pl.pass s ⊗ₖ (1 : Matrix Y Y ℂ)) * assocMat (F.X s) Yl Y))) (o, y) (a, (o', y')) = _
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [SymPlGH.Evaluation.Odd.Fine.FineCodeData.assocMat_adj_mul_apply', mul_assocMat_apply,
    kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Matrix.sum_apply, NumWires.decQ, Matrix.of_apply,
    passageBlock]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end Left

/-! ### The fine strings -/

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {Xp : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T}
  (d : FineCodeData Xp CR CL)

local notation "Ty" => FineObj.Ty S T

/-- **The passage of a string through a fine wire is natural for the label wires.** -/
theorem FineObj.pass_hom (w : Bool) : ∀ O : FineObj,
    CodeFamily.Carrier.Hom ((O.carrier d).tensor (d.strandCarrier w))
      ((d.strandCarrier w).tensor (O.carrier d)) (O.pass d w)
  | .letter b => d.exch_hom b w
  | .tensor O₁ O₂ => by
      change CodeFamily.Carrier.Hom (((O₁.carrier d).tensor (O₂.carrier d)).tensor (d.strandCarrier w))
        ((d.strandCarrier w).tensor ((O₁.carrier d).tensor (O₂.carrier d)))
        (successiveCablePassage (O₁.pass d w) (O₂.pass d w))
      rw [successiveCablePassage_eq_comp]
      exact (((((CodeFamily.Carrier.Hom.assoc _ _ _).adjoint.comp
        ((CodeFamily.Carrier.Hom.id _).kron (FineObj.pass_hom w O₂))).comp
        (CodeFamily.Carrier.Hom.assoc _ _ _)).comp
        ((FineObj.pass_hom w O₁).kron (CodeFamily.Carrier.Hom.id _))).comp
        (CodeFamily.Carrier.Hom.assoc _ _ _).adjoint)

theorem readerTheta_keeps (b w : Bool) (a : d.codeFamily.X b) :
    (FineObj.letter b).pass d w * (NumWires.decQ (readerTheta d b) a ⊗ₖ (1 : Matrix (FineProbeLabel S T w) (FineProbeLabel S T w) ℂ)) =
      (∑ y : d.codeFamily.X b, (passageBlock (d.pass b w) y a)ᴴ ⊗ₖ NumWires.decQ (readerTheta d b) y) * (FineObj.letter b).pass d w := by
  simp only [decQ_readerTheta]
  exact finePass_passing d b w a

theorem firstTheta_keeps (b w : Bool) (O : FineObj) (a : d.codeFamily.X b) :
    (FineObj.tensor (.letter b) O).pass d w *
        (NumWires.decQ (firstTheta d b O) a ⊗ₖ (1 : Matrix (FineProbeLabel S T w) (FineProbeLabel S T w) ℂ)) =
      (∑ y : d.codeFamily.X b, (passageBlock (d.pass b w) y a)ᴴ ⊗ₖ NumWires.decQ (firstTheta d b O) y) *
        (FineObj.tensor (.letter b) O).pass d w := by
  have h := succ_keeps_label (finePass d b w) (O.pass d w) (fineLabel d b)
    (fun y a => (passageBlock (d.pass b w) y a)ᴴ) (fun a => finePass_passing d b w a) a
  have e : ∀ y, NumWires.decQ (firstTheta d b O) y = fineLabel d b y ⊗ₖ (1 : Matrix (Ty O) (Ty O) ℂ) :=
    decQ_firstTheta d b O
  rw [e a]
  refine h.trans ?_
  congr 1
  exact Finset.sum_congr rfl fun y _ => by rw [e y]; rfl

/-- **The label read through a left string is kept by the passage through a fine wire.** -/
theorem leftTheta_keeps (b w : Bool) (Ol Y : FineObj) (θ : Matrix (Ty Y) (d.codeFamily.X b × Ty Y) ℂ)
    (hY : ∀ a, Y.pass d w * (NumWires.decQ θ a ⊗ₖ (1 : Matrix (FineProbeLabel S T w) (FineProbeLabel S T w) ℂ)) =
      (∑ y : d.codeFamily.X b, (passageBlock (d.pass b w) y a)ᴴ ⊗ₖ NumWires.decQ θ y) * Y.pass d w)
    (a : d.codeFamily.X b) :
    successiveCablePassage (Ol.pass d w) (Y.pass d w) * (NumWires.decQ (leftTheta (Ol.carrier d) b θ) a ⊗ₖ
        (1 : Matrix (FineProbeLabel S T w) (FineProbeLabel S T w) ℂ)) =
      (∑ y : d.codeFamily.X b, (passageBlock (d.pass b w) y a)ᴴ ⊗ₖ NumWires.decQ (leftTheta (Ol.carrier d) b θ) y) *
        successiveCablePassage (Ol.pass d w) (Y.pass d w) := by
  have hB : ∀ y a : d.codeFamily.X b, (passageBlock (d.pass b w) y a)ᴴ = passageBlock (d.pass b w) y a :=
    fun y a => (((d.strandCarrier w).magic b).hermitian y a).eq
  simp only [hB] at hY ⊢
  simp only [decQ_leftTheta (Ol.carrier d) b θ]
  have braid : ∀ x a : d.codeFamily.X b,
      (∑ h, passageBlock (d.pass b w) h a ⊗ₖ passageBlock ((Ol.carrier d).pass b) x h) *
      Ol.pass d w = Ol.pass d w * ∑ h, passageBlock ((Ol.carrier d).pass b) h a ⊗ₖ
        passageBlock (d.pass b w) x h := by
    intro x a
    have e := FineObj.pass_hom d w Ol b x a
    simp only [CodeFamily.Carrier.tensor_pass, passageBlock_successiveCarrierPassage] at e
    exact e
  have key := succ_keeps_label_left (U := d.codeFamily.X b) (Ol.pass d w) (Y.pass d w)
    (fun x y => passageBlock ((Ol.carrier d).pass b) x y) (NumWires.decQ θ)
    (fun (y a : d.codeFamily.X b) => passageBlock (d.pass b w) y a) hY braid a
  exact key

/-! ### The maps built with the numbered parts of every letter -/

variable {n : ℕ} {sort : Fin (n + 2) → Bool} {k : ℕ} (R : d.codeFamily.SlotResolution sort k)
  (full : ∀ s, d.codeFamily.slotCount sort s = Fintype.card (d.codeFamily.X s))

/-- **The maps of `N ⊗ (string)` built from `μ`, `μ^*`, the numbered parts `Π_γ` of every letter
and the passages of the fine classes**: as `BuiltMap`, with the numbered part of a letter `F_b` placed
after any string `O_l` (the label of `F_b` read after it has passed `O_l`), alone or followed by a
string `O_r`. -/
inductive BuiltMapAt : (O₁ O₂ : FineObj) → Matrix (Fin k × Ty O₂) (Fin k × Ty O₁) ℂ → Prop
  | free {O₁ O₂ : FineObj} {g : Matrix (Ty O₂) (Ty O₁) ℂ} :
      FreeBuilt d O₁ O₂ g → BuiltMapAt O₁ O₂ ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ g)
  | part (b : Bool) (j : Fin (d.codeFamily.slotCount sort b)) :
      BuiltMapAt (.letter b) (.letter b) ((famWires R full).Theta (readerTheta d b) j)
  | partFirst (b : Bool) (j : Fin (d.codeFamily.slotCount sort b)) (O : FineObj) :
      BuiltMapAt (.tensor (.letter b) O) (.tensor (.letter b) O) ((famWires R full).Theta (firstTheta d b O) j)
  | partAt (Ol : FineObj) (b : Bool) (j : Fin (d.codeFamily.slotCount sort b)) :
      BuiltMapAt (.tensor Ol (.letter b)) (.tensor Ol (.letter b))
        ((famWires R full).Theta (leftTheta (Ol.carrier d) b (readerTheta d b)) j)
  | partAtFirst (Ol : FineObj) (b : Bool) (j : Fin (d.codeFamily.slotCount sort b)) (O : FineObj) :
      BuiltMapAt (.tensor Ol (.tensor (.letter b) O)) (.tensor Ol (.tensor (.letter b) O))
        ((famWires R full).Theta (leftTheta (Ol.carrier d) b (firstTheta d b O)) j)
  | comp {O₁ O₂ O₃ : FineObj} {T : Matrix (Fin k × Ty O₂) (Fin k × Ty O₁) ℂ}
      {U : Matrix (Fin k × Ty O₃) (Fin k × Ty O₂) ℂ} :
      BuiltMapAt O₁ O₂ T → BuiltMapAt O₂ O₃ U → BuiltMapAt O₁ O₃ (U * T)
  | add {O₁ O₂ : FineObj} {T T' : Matrix (Fin k × Ty O₂) (Fin k × Ty O₁) ℂ} :
      BuiltMapAt O₁ O₂ T → BuiltMapAt O₁ O₂ T' → BuiltMapAt O₁ O₂ (T + T')
  | smul {O₁ O₂ : FineObj} (a : ℂ) {T : Matrix (Fin k × Ty O₂) (Fin k × Ty O₁) ℂ} :
      BuiltMapAt O₁ O₂ T → BuiltMapAt O₁ O₂ (a • T)

/-- The maps built with the numbered parts of first letters are among them. -/
theorem BuiltMap.at {O₁ O₂ : FineObj} {T : Matrix (Fin k × Ty O₂) (Fin k × Ty O₁) ℂ}
    (hT : BuiltMap d R full O₁ O₂ T) : BuiltMapAt d R full O₁ O₂ T := by
  induction hT with
  | free hg => exact .free hg
  | part b j => exact .part b j
  | partFirst b j O => exact .partFirst b j O
  | comp _ _ h₁ h₂ => exact .comp h₁ h₂
  | add _ _ h₁ h₂ => exact .add h₁ h₂
  | smul a _ h => exact .smul a h

/-- **Every such map commutes with both actions of `N`.** -/
theorem builtAt_commutes {O₁ O₂ : FineObj} {T : Matrix (Fin k × Ty O₂) (Fin k × Ty O₁) ℂ}
    (hT : BuiltMapAt d R full O₁ O₂ T) :
    (famAlg R).Commutes (d.codeFamily.compPass (O₁.carrier d) sort R.ι)
      (d.codeFamily.compPass (O₂.carrier d) sort R.ι) T := by
  induction hT with
  | free hg => exact built_commutes d R full (.free hg)
  | part b j => exact built_commutes d R full (.part b j)
  | partFirst b j O => exact built_commutes d R full (.partFirst b j O)
  | partAt Ol b j =>
      exact fam_Theta_commutes R full b _ _ (leftTheta_hom (Ol.carrier d) b (readerTheta_hom d b)) j
  | partAtFirst Ol b j O =>
      exact fam_Theta_commutes R full b _ _ (leftTheta_hom (Ol.carrier d) b (firstTheta_hom d b O)) j
  | comp _ _ h₁ h₂ => exact commutes_comp h₂ h₁
  | add _ _ h₁ h₂ => exact commutes_add h₁ h₂
  | smul a _ h => exact commutes_smul a h

/-- **Every fine wire is carried across such a map.** -/
theorem builtAt_carried {O₁ O₂ : FineObj} {T : Matrix (Fin k × Ty O₂) (Fin k × Ty O₁) ℂ}
    (hT : BuiltMapAt d R full O₁ O₂ T) (w : Bool) :
    Carried (famPass R full (d.strandCarrier w)).Pn (O₁.pass d w) (O₂.pass d w) T := by
  induction hT with
  | free hg => exact built_carried d R full (.free hg) w
  | part b j => exact built_carried d R full (.part b j) w
  | partFirst b j O => exact built_carried d R full (.partFirst b j O) w
  | partAt Ol b j =>
      exact carried_Theta (famPass R full (d.strandCarrier w)) b _ j _ ((d.strandCarrier w).magic b)
        (leftTheta_keeps d b w Ol (.letter b) _ (readerTheta_keeps d b w))
  | partAtFirst Ol b j O =>
      exact carried_Theta (famPass R full (d.strandCarrier w)) b _ j _ ((d.strandCarrier w).magic b)
        (leftTheta_keeps d b w Ol (.tensor (.letter b) O) _ (firstTheta_keeps d b w O))
  | comp _ _ h₁ h₂ => exact carried_comp _ _ _ _ h₂ h₁
  | add _ _ h₁ h₂ => exact carried_add _ _ _ h₁ h₂
  | smul a _ h => exact carried_smul _ _ _ a h

/-- **Lemma 15.27(v)**: let `T` be a map of `N ⊗ F_p` built from `μ`, `μ^*`, the numbered parts
`Π_γ` of the letters of the strings and the passages of the fine classes. On each component `o` of
the unit the closure of `T` is a scalar `a`: `cl(T) o = a o`, and `tr(T l(o)) = a τ(o)`. -/
theorem builtAt_closure_scalar (p : Bool) {T : Matrix (Fin k × Ty (.letter p)) (Fin k × Ty (.letter p)) ℂ}
    (hT : BuiltMapAt d R full (.letter p) (.letter p) T) (Sm : Summands (famAlg R)) {o : Fin k → ℂ}
    (ho : IsComponent (famAlg R) (fineListPass d R full) Sm o) :
    ∃ a : ℂ, (famAlg R).mul (clo T *ᵥ (famAlg R).u) o = a • o ∧
      (T * (famAlg R).lact o).trace = a * (leftMulM (famAlg R).m o).trace :=
  closure_scalar (famAlg R) (fineListPass d R full) Sm (famPass R full (d.strandCarrier p))
    (strand_cupPassesNum d R full p) T (builtAt_commutes d R full hT) (fun w => finePass d p w)
    (fun w => dualPass (finePass d p w)) (fun w => builtAt_carried d R full hT w)
    (fun w => cupCarried_of_checkerboard (finePass_checkerboard d p w) ((fine_passages d).1 p w).2.2.1) ho

/-- **Lemma 15.27(v), with the components**: the algebra of numberings has simple summands; the
components of the unit are central projections with the sum `1`, the minimal ones among the central
elements `z` with `l(z) = r(z)` on `N ⊗ F_L` and `N ⊗ F_R`; and on each component the closure of every
map of `N ⊗ F_p` built from `μ`, `μ^*`, the numbered parts `Π_γ` and the passages is a scalar. -/
theorem builtAt_closures (p : Bool) :
    ∃ Sm : Summands (famAlg R),
      ((∀ o, IsComponent (famAlg R) (fineListPass d R full) Sm o → IsCentralProjNum (famAlg R) o ∧ o ≠ 0) ∧
        (∀ o o', IsComponent (famAlg R) (fineListPass d R full) Sm o →
          IsComponent (famAlg R) (fineListPass d R full) Sm o' → o ≠ o' → (famAlg R).mul o o' = 0) ∧
        ∑ o ∈ Finset.univ.image (componentUnit (famAlg R) (fineListPass d R full) Sm), o = numOne (famAlg R) ∧
        (∀ o, IsComponent (famAlg R) (fineListPass d R full) Sm o ↔
          IsMinimalBalanced (famAlg R) (fineListPass d R full) o)) ∧
      ∀ T : Matrix (Fin k × Ty (.letter p)) (Fin k × Ty (.letter p)) ℂ,
        BuiltMapAt d R full (.letter p) (.letter p) T →
        ∀ o, IsComponent (famAlg R) (fineListPass d R full) Sm o →
          ∃ a : ℂ, (famAlg R).mul (clo T *ᵥ (famAlg R).u) o = a • o ∧
            (T * (famAlg R).lact o).trace = a * (leftMulM (famAlg R).m o).trace := by
  obtain ⟨Sm⟩ := exists_summands (famAlg R) (famAlg_frobenius R)
  obtain ⟨h1, h2, h3, h4, -⟩ := components (famAlg R) (fineListPass d R full) Sm
  exact ⟨Sm, ⟨h1, h2, h3, h4⟩, fun T hT o ho => builtAt_closure_scalar d R full p hT Sm ho⟩

end SymPlGH.Paper.Section15Steps
