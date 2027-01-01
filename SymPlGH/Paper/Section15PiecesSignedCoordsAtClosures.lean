module

public import SymPlGH.Paper.Section15PiecesSignedCoordsAtCalc

/-!
# Closures are traces, from the letters

Theorem 13.32(a)(ii) read in matrices, for the calculus `Cc` of the words of a generating wire cut by `e`, with the
conjugates of its letters (`Duals`). The cups of a letter `a`, read on the full ranges of its word and of the word of
its conjugate, are a conjugate pair (`letterRb`, `letterR`, `letter_zag`, `letter_zig`). If the closures of the maps
of a letter by its cups from the right and from the left preserve the matrix trace, and the closures of the first
letter of every word from the left do (`LetterClosures`), the cups are carried to standard cups up to a unitary
(`ω.positiveBends`), the closure of the first letter of a word is read as the partial trace over its coordinates
(`trace_Phi_lcl`), and so **`tr f = tr e · tr ω(f)`** for every map `f` of a word (`trace_eq_Phi`): the trace field of
the signed coordinates (`ncSignedCoordsL`).

Paper: Theorem 13.32(a)(ii); the proof of Lemma 15.72, *closures are traces*.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymPlGH.Paper.Section15Steps.SignedCoordsAt

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Odd.Codes Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Sharp
  SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Symmetric SymPlGH.Tensor.Symmetry OrderedCoordinateMatrix
open SymPlGH.Paper.Section15Steps.NumberedCalculus
open SymPlGH.Evaluation.Odd.Detectors.Retracts (wordRange)
open scoped Matrix Kronecker ComplexOrder

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal CompactOpening.karoubi_monoidal_preadditive
  CompactOpening.karoubi_monoidal_linear IdempotentCompletion.symmetric

variable {Cc : NCalc} (K : LetterPassages Cc) (hK : K.NaturalGen) (Q : Duals Cc)

local notation "LR" => listRealization Cc
local notation "ZZ" => K.centralLetters hK
local notation "dd" => DaggerKaroubi.monoidalDagger (centralDagger (K.centralLetters hK))

/-- The value of the product of two maps of the words on the concatenations is their balanced tensor. -/
theorem tens_val {U V U' V' : List Cc.D.ι} {f : Matrix (wordSpace Cc.D V) (wordSpace Cc.D U) ℂ}
    {g : Matrix (wordSpace Cc.D V') (wordSpace Cc.D U') ℂ} (hf : f ∈ mors Cc U V) (hg : g ∈ mors Cc U' V') :
    ((LR).tens (homOf hf) (homOf hg)).1 = bTens Cc.D f g := by
  have hb := isMor_props (IsMor.bTens hf hg)
  show (eqToHom _ ≫ (homOf hf ⊗ₘ homOf hg) ≫ eqToHom _).1 = _
  rw [Obj.ncomp_val, Obj.ncomp_val, Obj.tensorHom_val]
  change idw Cc.D (V ++ V') * bTens Cc.D f g * idw Cc.D (U ++ U') = _
  rw [hb.2.1, hb.2.2]

theorem rho_obj (X : Obj Cc) : ∃ h : X ⊗ 𝟙_ (Obj Cc) = X, (ρ_ X).hom = eqToHom h := ⟨_, Obj.rightUnitor_hom X⟩

/-- The inverse identification for the empty word on the right of a letter is the inverse right unitor. -/
theorem cTinv_single_nil (a : Cc.D.ι) :
    (LR).cTinv ZZ [a] [] = (ρ_ (wordRange ZZ (treeOf [a]))).inv := by
  have h := (LR).cT_single_nil ZZ (rho_obj (Cc := Cc)) a
  have h2 := (LR).cT_cTinv ZZ [a] []
  erw [h] at h2
  calc (LR).cTinv ZZ [a] [] = (ρ_ _).inv ≫ ((ρ_ _).hom ≫ (LR).cTinv ZZ [a] []) := by
        rw [Iso.inv_hom_id_assoc]
    _ = _ := by erw [h2, Category.comp_id]; rfl

/-- The inverse identification for the empty word on the left is the inverse left unitor. -/
theorem cTinv_nil_left (U : List Cc.D.ι) :
    (LR).cTinv ZZ [] U = (λ_ (wordRange ZZ (treeOf U))).inv := by
  have h := (LR).cT_nil_left ZZ U
  have h2 := (LR).cT_cTinv ZZ [] U
  erw [h] at h2
  calc (LR).cTinv ZZ [] U = (λ_ _).inv ≫ ((λ_ _).hom ≫ (LR).cTinv ZZ [] U) := by
        rw [Iso.inv_hom_id_assoc]
    _ = _ := by erw [h2, Category.comp_id]; rfl

/-! ### The cups of a letter on the full ranges -/

/-- The cup of a letter, as a map of the words. -/
def lcoev (a : Cc.D.ι) : (LR).obj [] ⟶ (LR).obj ([a] ++ [Q.conj a]) := Q.coevH a

/-- The cap of a letter, as a map of the words. -/
def lev (a : Cc.D.ι) : (LR).obj ([Q.conj a] ++ [a]) ⟶ (LR).obj [] := Q.evH a

/-- The unit as the full range of the empty word. -/
def unitW : 𝟙_ (CentralRanges ZZ) ⟶ wordRange ZZ (treeOf []) := 𝟙 _

/-- The full range of the empty word as the unit. -/
def unitW' : wordRange ZZ (treeOf []) ⟶ 𝟙_ (CentralRanges ZZ) := 𝟙 _

theorem unitW_adjoint : (dd).adjoint (unitW K hK) = unitW' K hK := (dd).adjoint_id _

/-- The cup of a letter from the right, `𝟙 → a ⊗ ā`, on the full ranges. -/
def letterRb (a : Cc.D.ι) :
    𝟙_ (CentralRanges ZZ) ⟶ wordRange ZZ (treeOf [a]) ⊗ wordRange ZZ (treeOf [Q.conj a]) :=
  unitW K hK ≫ (LR).lift ZZ (lcoev Q a) ≫ (LR).cTinv ZZ [a] [Q.conj a]

/-- The cup of a letter from the left, `𝟙 → ā ⊗ a`: the adjoint of the cap. -/
def letterR (a : Cc.D.ι) :
    𝟙_ (CentralRanges ZZ) ⟶ wordRange ZZ (treeOf [Q.conj a]) ⊗ wordRange ZZ (treeOf [a]) :=
  unitW K hK ≫ (LR).lift ZZ ((Obj.ncMonoidalDagger Cc).adjoint (lev Q a)) ≫
    (LR).cTinv ZZ [Q.conj a] [a]

theorem letterR_adjoint (a : Cc.D.ι) :
    (dd).adjoint (letterR K hK Q a) =
      (LR).cT ZZ [Q.conj a] [a] ≫ (LR).lift ZZ (lev Q a) ≫ unitW' K hK := by
  unfold letterR
  rw [(dd).adjoint_comp, (dd).adjoint_comp, unitW_adjoint, ← ListRealization.lift_adjoint,
    (Obj.ncMonoidalDagger Cc).adjoint_adjoint, ← ListRealization.adjoint_cT, (dd).adjoint_adjoint, Category.assoc]

theorem letterRb_adjoint (a : Cc.D.ι) :
    (dd).adjoint (letterRb K hK Q a) =
      (LR).cT ZZ [a] [Q.conj a] ≫ (LR).lift ZZ ((Obj.ncMonoidalDagger Cc).adjoint (lcoev Q a)) ≫ unitW' K hK := by
  unfold letterRb
  rw [(dd).adjoint_comp, (dd).adjoint_comp, unitW_adjoint, ← ListRealization.lift_adjoint,
    ← ListRealization.adjoint_cT, (dd).adjoint_adjoint, Category.assoc]


/-! ### The two snakes on the full ranges -/

theorem tens_coev_ev (a : Cc.D.ι) :
    (LR).tens (lcoev Q a) (𝟙 ((LR).obj [a])) ≫ (LR).tens (U := [a]) (V := [a]) (𝟙 ((LR).obj [a])) (lev Q a) =
      𝟙 ((LR).obj ([] ++ [a])) := by
  apply Subtype.ext
  rw [Obj.ncomp_val]
  erw [tens_val (Q.coev_mor a) (IsMor.idw [a]), tens_val (IsMor.idw [a]) (Q.ev_mor a)]
  exact Q.zag a

theorem tens_evAdj_coevAdj (a : Cc.D.ι) :
    (LR).tens ((Obj.ncMonoidalDagger Cc).adjoint (lev Q a)) (𝟙 ((LR).obj [Q.conj a])) ≫
      (LR).tens (U := [Q.conj a]) (V := [Q.conj a]) (𝟙 ((LR).obj [Q.conj a]))
        ((Obj.ncMonoidalDagger Cc).adjoint (lcoev Q a)) = 𝟙 ((LR).obj ([] ++ [Q.conj a])) := by
  apply Subtype.ext
  rw [Obj.ncomp_val]
  erw [tens_val (IsMor.adj (Q.ev_mor a)) (IsMor.idw [Q.conj a]),
    tens_val (IsMor.idw [Q.conj a]) (IsMor.adj (Q.coev_mor a))]
  have h := congrArg Matrix.conjTranspose (Q.zig a)
  rw [Matrix.conjTranspose_mul, tens_adj (bimod_idw _) (isMor_props (Q.coev_mor a)).1.1,
    tens_adj (isMor_props (Q.ev_mor a)).1 (bimod_idw _).1, idw_herm] at h
  exact h


/-- The identifications are associative, read with the inverse on the right. -/
theorem assoc_cT' (a : Cc.D.ι) (B B' : List Cc.D.ι) :
    (α_ (wordRange ZZ (treeOf [a])) (wordRange ZZ (treeOf B)) (wordRange ZZ (treeOf B'))).hom ≫
        (wordRange ZZ (treeOf [a]) ◁ (LR).cT ZZ B B') =
      ((LR).cT ZZ [a] B ▷ wordRange ZZ (treeOf B')) ≫ (LR).cT ZZ ([a] ++ B) B' ≫ (LR).cTinv ZZ [a] (B ++ B') := by
  rw [← Category.assoc, ← (LR).assoc_cT ZZ a B B', Category.assoc, Category.assoc, ListRealization.cT_cTinv,
    Category.comp_id]

theorem whiskerLeft_cTinv (W : List Cc.D.ι) {U V : List Cc.D.ι} (f : (LR).obj U ⟶ (LR).obj V) :
    (LR).cTinv ZZ W U ≫ (wordRange ZZ (treeOf W) ◁ (LR).lift ZZ f) =
      (LR).lift ZZ ((LR).tens (𝟙 ((LR).obj W)) f) ≫ (LR).cTinv ZZ W V := by
  have h := (LR).whiskerLeft_cT ZZ W f
  calc (LR).cTinv ZZ W U ≫ (wordRange ZZ (treeOf W) ◁ (LR).lift ZZ f)
      = (LR).cTinv ZZ W U ≫ ((wordRange ZZ (treeOf W) ◁ (LR).lift ZZ f) ≫ (LR).cT ZZ W V) ≫
          (LR).cTinv ZZ W V := by rw [Category.assoc, ListRealization.cT_cTinv, Category.comp_id]
    _ = _ := by
        rw [h]
        simp only [← Category.assoc]
        rw [ListRealization.cTinv_cT, Category.id_comp]

theorem unit_cT_left (U : List Cc.D.ι) :
    (λ_ (wordRange ZZ (treeOf U))).inv ≫ (unitW K hK ▷ wordRange ZZ (treeOf U)) ≫ (LR).cT ZZ [] U = 𝟙 _ := by
  rw [show unitW K hK = 𝟙 _ from rfl]
  erw [MonoidalCategory.id_whiskerRight, Category.id_comp, (LR).cT_nil_left ZZ U]
  exact Iso.inv_hom_id _

theorem cTinv_unit_right (a : Cc.D.ι) :
    (LR).cTinv ZZ [a] [] ≫ (wordRange ZZ (treeOf [a]) ◁ unitW' K hK) ≫ (ρ_ (wordRange ZZ (treeOf [a]))).hom =
      𝟙 _ := by
  rw [show unitW' K hK = 𝟙 _ from rfl]
  erw [MonoidalCategory.whiskerLeft_id, Category.id_comp, cTinv_single_nil]
  exact Iso.inv_hom_id _

/-- **The snake on a letter**, on the full ranges. -/
theorem letter_zag (a : Cc.D.ι) :
    (λ_ (wordRange ZZ (treeOf [a]))).inv ≫ (letterRb K hK Q a ▷ wordRange ZZ (treeOf [a])) ≫
      (α_ (wordRange ZZ (treeOf [a])) (wordRange ZZ (treeOf [Q.conj a])) (wordRange ZZ (treeOf [a]))).hom ≫
        (wordRange ZZ (treeOf [a]) ◁ (dd).adjoint (letterR K hK Q a)) ≫ (ρ_ (wordRange ZZ (treeOf [a]))).hom =
      𝟙 _ := by
  rw [letterR_adjoint]
  unfold letterRb
  simp only [MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← Category.assoc (α_ _ _ _).hom, assoc_cT', Category.assoc, Category.assoc,
    ← Category.assoc ((LR).cTinv ZZ [a] [Q.conj a] ▷ _), ← MonoidalCategory.comp_whiskerRight,
    ListRealization.cTinv_cT, MonoidalCategory.id_whiskerRight, Category.id_comp,
    ← Category.assoc ((LR).cTinv ZZ [a] ([Q.conj a] ++ [a])), whiskerLeft_cTinv]
  rw [← Category.assoc ((LR).lift ZZ (lcoev Q a) ▷ _), (LR).whiskerRight_cT ZZ (lcoev Q a) [a]]
  simp only [Category.assoc]
  rw [reassoc_of% (unit_cT_left K hK [a]), cTinv_unit_right K hK a, Category.comp_id,
    ← ListRealization.lift_comp]
  have e := tens_coev_ev Q a
  rw [e]
  exact (LR).lift_id ZZ [a]


/-- **The snake on the conjugate of a letter**, on the full ranges. -/
theorem letter_zig (a : Cc.D.ι) :
    (λ_ (wordRange ZZ (treeOf [Q.conj a]))).inv ≫ (letterR K hK Q a ▷ wordRange ZZ (treeOf [Q.conj a])) ≫
      (α_ (wordRange ZZ (treeOf [Q.conj a])) (wordRange ZZ (treeOf [a])) (wordRange ZZ (treeOf [Q.conj a]))).hom ≫
        (wordRange ZZ (treeOf [Q.conj a]) ◁ (dd).adjoint (letterRb K hK Q a)) ≫
          (ρ_ (wordRange ZZ (treeOf [Q.conj a]))).hom = 𝟙 _ := by
  rw [letterRb_adjoint]
  unfold letterR
  simp only [MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← Category.assoc (α_ _ _ _).hom, assoc_cT', Category.assoc, Category.assoc,
    ← Category.assoc ((LR).cTinv ZZ [Q.conj a] [a] ▷ _), ← MonoidalCategory.comp_whiskerRight,
    ListRealization.cTinv_cT, MonoidalCategory.id_whiskerRight, Category.id_comp,
    ← Category.assoc ((LR).cTinv ZZ [Q.conj a] ([a] ++ [Q.conj a])), whiskerLeft_cTinv]
  rw [← Category.assoc ((LR).lift ZZ ((Obj.ncMonoidalDagger Cc).adjoint (lev Q a)) ▷ _),
    (LR).whiskerRight_cT ZZ ((Obj.ncMonoidalDagger Cc).adjoint (lev Q a)) [Q.conj a]]
  simp only [Category.assoc]
  rw [reassoc_of% (unit_cT_left K hK [Q.conj a]), cTinv_unit_right K hK (Q.conj a), Category.comp_id,
    ← ListRealization.lift_comp]
  have e := tens_evAdj_coevAdj Q a
  rw [e]
  exact (LR).lift_id ZZ [Q.conj a]

end SymPlGH.Paper.Section15Steps.SignedCoordsAt
