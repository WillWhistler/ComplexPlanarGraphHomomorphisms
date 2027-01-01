module

public import SymPlGH.Paper.Section13StepsNumberedAlgebra
public import SymPlGH.Evaluation.Odd.Fine.OpenedBimodule
public import SymPlGH.Evaluation.Frames.SlotPassageBlocks
public import SymPlGH.Evaluation.Frames.SlotCablePassage
public import SymPlGH.Evaluation.Frames.CompressTensor
public import SymPlGH.Evaluation.Frames.CarrierHom

/-!
# A family of label wires with a numbering adjoined (Lemma 13.29)

Let `F` be a family of label wires (`CodeFamily σ`), with passages as in Lemma 13.17, and let the
slots of the list wire be listed by `sort : Fin (n + 2) → σ`, the wire `L_s` having as many numbers
as labels (`full`). The algebra of numberings `N` of the family is the regular range of the frame on
`sort`; in orthonormal coordinates `ι` of it (a `SlotResolution`) its product is
`F.compMulOf sort R.ι`, its unit `R.ιᴴ 1`, and the label numbered `j` of the wire `L_s` is the
compressed slot image `F.compSlotImage sort R ⟨s, x⟩ (F.slotAt sort s j)`. The list wire passes a
carrier `Y` of the family one factor after the other, and the passage restricted to `N` is
`F.compPass P sort R.ι`.

* `famAlg`, `famWires`: the algebra of numberings of the family and its label wires, with the laws
  of `NumAlg` and `NumWires` (what is said of `N` in Section 13.7, read for the family).
* `famPass`: the passage of the list wire through a carrier, with the laws of `ListPass`
  (Lemma 13.19(a,b) for the family).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsFamilyNumbering

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Paper.StepsNumberedAlgebra SymPlGH.Paper.StepsNumbering
open scoped Matrix Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k)

/-- `rightMulM` as a product with the inserted column. -/
theorem rightMulM_eq_insert' {G : Type} [Fintype G] [DecidableEq G] (mm : Matrix G (G × G) ℂ)
    (w : Matrix G Unit ℂ) : rightMulM mm (fun t => w t ()) = mm * insertRightUnit w := by
  ext a b
  simp only [rightMulM, Matrix.of_apply, Matrix.mul_apply, insertRightUnit, submatrix_apply, id,
    kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, ite_mul, mul_ite, mul_zero,
    one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **The algebra of numberings of the family**, in the orthonormal coordinates `ι`. -/
def famAlg : NumAlg (Fin k) where
  m := F.compMulOf sort R.ι
  u := R.ιᴴ *ᵥ F.frameUnit sort
  O := 1
  O_idem := Matrix.one_mul 1
  O_adj := Matrix.conjTranspose_one
  assoc := R.compMulOf_assoc
  unit_left := fun i b => by
    have h := R.compMulOf_unit_mul i b
    simp only [Matrix.one_apply]
    rw [← h]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  unit_right := fun i a => by
    have h := R.compMulOf_mul_unit i a
    simp only [Matrix.one_apply]
    rw [← h]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  out := Matrix.one_mul _
  left := by rw [Matrix.one_kronecker_one, Matrix.mul_one]
  right := by rw [Matrix.one_kronecker_one, Matrix.mul_one]

local notation "J" => F.sectorMat sort

/-- The label of the wire `L_s` numbered `j`, at the basis vector `e_x`: the compressed slot image. -/
def famγ (s : σ) (j : Fin (F.slotCount sort s)) (x : F.X s) : Fin k → ℂ :=
  fun t => F.compSlotImage sort R ⟨s, x⟩ (F.slotAt sort s j) t ()

theorem famγ_col (s : σ) (j : Fin (F.slotCount sort s)) (x : F.X s) :
    (Matrix.of fun t (_ : Unit) => famγ R s j x t) = F.compSlotImage sort R ⟨s, x⟩ (F.slotAt sort s j) := by
  ext t u; rfl

local notation "Mr" => physicalRegularProduct (n := n) F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_fix
  F.fR_natural

/-- The right multiplication by a fused slot point is self-adjoint. -/
theorem fused_rightMulM_herm (c : F.Pt) (i : Fin (n + 2)) :
    (rightMulM Mr (fun t => F.fusedSlotPoint c i t ()))ᴴ = rightMulM Mr (fun t => F.fusedSlotPoint c i t ()) :=
  NumberedWires.rightImage_hermitian F.fused () n c i

/-- The right multiplication by a compressed slot image is self-adjoint: it is the compression of the
right multiplication by the fused slot point, which is self-adjoint. -/
theorem famγ_herm (s : σ) (j : Fin (F.slotCount sort s)) (x : F.X s) :
    (rightMulM (F.compMulOf sort R.ι) (famγ R s j x))ᴴ = rightMulM (F.compMulOf sort R.ι) (famγ R s j x) := by
  have e : rightMulM (F.compMulOf sort R.ι) (famγ R s j x) =
      (J * R.ι)ᴴ * rightMulM Mr (fun t => F.fusedSlotPoint ⟨s, x⟩ (F.slotAt sort s j) t ()) * (J * R.ι) := by
    rw [show famγ R s j x = fun t => F.compSlotImage sort R ⟨s, x⟩ (F.slotAt sort s j) t () from rfl,
      rightMulM_eq_insert', rightMulM_eq_insert']
    unfold CodeFamily.compSlotImage
    rw [R.compMulOf_insertRightUnit (F.fusedSlotPoint_supported _ _), Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [e]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, fused_rightMulM_herm,
    Matrix.mul_assoc]

theorem famγ_mul (s : σ) (i j : Fin (F.slotCount sort s)) (x x' : F.X s) :
    (famAlg R).mul (famγ R s i x) (famγ R s j x') =
      fun t => (F.compMulOf sort R.ι * columnTensor (F.compSlotImage sort R ⟨s, x⟩ (F.slotAt sort s i))
        (F.compSlotImage sort R ⟨s, x'⟩ (F.slotAt sort s j))) t () := by
  funext t
  simp only [NumAlg.mul, famAlg, famγ, Matrix.mul_apply, Fintype.sum_prod_type, columnTensor_apply]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **The label wires of the family in its algebra of numberings**: the wire `L_s` with its labels
`F.X s` and its numbers `Fin (F.slotCount sort s)`. -/
def famWires (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) :
    NumWires (famAlg R) σ F.X (fun s => Fin (F.slotCount sort s)) where
  γ := famγ R
  inN := fun _ _ _ => by simp [NumAlg.InNum, famAlg]
  herm := fun s j x => famγ_herm R s j x
  mul_same := fun s j x x' => by
    rw [famγ_mul, R.compSlotImage_mul_slot]
    by_cases h : x = x'
    · subst h; simp only [ite_true]; rfl
    · have : (⟨s, x⟩ : F.Pt) ≠ ⟨s, x'⟩ := fun e => h (eq_of_heq (Sigma.mk.inj e).2)
      simp only [h, this, ite_false]; rfl
  mul_point := fun s i j x => by
    rw [famγ_mul, R.compSlotImage_mul_point (F.card_pt_of_full sort full)]
    by_cases h : i = j
    · subst h; simp only [ite_true]; rfl
    · have : F.slotAt sort s i ≠ F.slotAt sort s j := fun e => h (CodeFamily.slotAt_injective s e)
      simp only [h, this, ite_false]; rfl
  sum_x := fun s j => by
    funext t
    have e := congrFun (congrFun (R.sum_compSlotImage_sort (CodeFamily.sort_slotAt s j)) t) ()
    simp only [Matrix.sum_apply, Matrix.of_apply] at e
    simpa only [famγ, famAlg, Finset.sum_apply] using e
  sum_j := fun s x => by
    funext t
    have e := congrFun (congrFun (R.sum_compSlotImage_point (F.card_pt_of_full sort full) ⟨s, x⟩) t) ()
    simp only [Matrix.sum_apply, Matrix.of_apply] at e
    rw [← Fintype.sum_equiv (slotSigma sort).symm _ _ (fun _ => rfl), Fintype.sum_sigma,
      Finset.sum_eq_single s] at e
    · simpa only [famγ, famAlg, Finset.sum_apply, CodeFamily.slotAt] using e
    · intro t' _ ht'
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [R.compSlotImage_eq_zero (by rw [slotSigma_symm_sort sort ⟨t', j⟩]; exact fun h => ht' h.symm)]
      rfl
    · simp

theorem col_famγ (s : σ) (j : Fin (F.slotCount sort s)) (x : F.X s) :
    col (famγ R s j x) = F.compSlotImage sort R ⟨s, x⟩ (F.slotAt sort s j) := by
  ext t u; rfl

/-- **Lemma 13.19(a,b) for the family**: the passage of the list wire through a carrier `P`, one
factor after the other, restricted to the algebra of numberings, is unitary, carries the unit across,
respects the product, and carries the label numbered `j` of each wire across as the wire is passed. -/
def famPass (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) {Y : Type} [Fintype Y]
    [DecidableEq Y] (P : F.Carrier Y) :
    ListPass (famAlg R) (famWires R full) id (fun _ => Equiv.refl _) (fun _ j => j) Y where
  p := fun s => P.pass s
  Pn := F.compPass P sort R.ι
  proj := by simp [famAlg]
  reg := by simp [famAlg]
  iso := by rw [(R.compPass_unitary' P).1]; simp [famAlg]
  coiso := by rw [(R.compPass_unitary' P).2]; simp [famAlg]
  unit := fun y' v y => F.compPass_unit P sort R.ι R.iso (R.comm P) y' v y
  mul := R.compPass_mul' P
  slide := fun s j x e => by
    simp only [famWires, col_famγ, Equiv.refl_apply, id]
    exact CodeFamily.SlotResolution.compPass_compSlotImage_code F P R s x (F.slotAt sort s j) e

theorem Gam_famWires (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) (s : σ)
    (j : Fin (F.slotCount sort s)) :
    (famWires R full).Gam s j = SymPlGH.Even.Record.compSlotCols R s (F.slotAt sort s j) := by
  ext t x
  rw [SymPlGH.Even.Record.compSlotCols_apply]
  rfl

/-- **Lemma 13.20 for the family, the equation**: `γ^{(s)}_j(v) η' = ∑_k η'_k γ^{(s)}_j(v_k)`, where
`v ⊗ η' ↦ ∑_k η'_k ⊗ v_k` is the inverse of the passage of the list wire through the wire `L_s`. -/
theorem fam_selfEq (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) (s : σ)
    (j : Fin (F.slotCount sort s)) :
    (famAlg R).m * ((famWires R full).Gam s j ⊗ₖ (famAlg R).O) =
      (famAlg R).m * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (famWires R full).Gam s j) *
        (F.compPass (F.lineCarrier s) sort R.ι)ᴴ := by
  set Γ := SymPlGH.Even.Record.compSlotCols R s (F.slotAt sort s j)
  have hΓ := Gam_famWires R full s j
  have h := R.compSlotCols_pass_frame s (F.slotAt sort s j)
  have hcD : (F.compPass (F.lineCarrier s) sort R.ι)ᴴ =
      (R.ιᴴ ⊗ₖ (1 : Matrix (F.X s) (F.X s) ℂ)) * CodeFamily.linePassOf (F := F) (sort := sort) s *
        ((1 : Matrix (F.X s) (F.X s) ℂ) ⊗ₖ R.ι) := by
    simp only [CodeFamily.compPass, CodeFamily.linePassOf, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  rw [hΓ, hcD]
  have l : (F.compMulOf sort R.ι) * (Γ ⊗ₖ R.ιᴴ) * ((1 : Matrix (F.X s) (F.X s) ℂ) ⊗ₖ R.ι) =
      F.compMulOf sort R.ι * (Γ ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, R.iso]
  have r : F.compMulOf sort R.ι * (R.ιᴴ ⊗ₖ Γ) =
      F.compMulOf sort R.ι * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ Γ) *
        (R.ιᴴ ⊗ₖ (1 : Matrix (F.X s) (F.X s) ℂ)) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  change F.compMulOf sort R.ι * (Γ ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) = _
  rw [← l, h, r]
  simp only [Matrix.mul_assoc]
  rfl

/-- **Lemma 13.20 for the family**: `β^{(s)}_j` carries the right action of `N` on `N ⊗ L_s` (through
the passage of the list wire through `L_s`) to the right multiplication. -/
theorem fam_beta_rightAction (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) (s : σ)
    (j : Fin (F.slotCount sort s)) (w : Fin k → ℂ) (hw : (famAlg R).InNum w) :
    (famWires R full).beta s j * (famAlg R).ract (F.compPass (F.lineCarrier s) sort R.ι) w =
      rightMulM (famAlg R).m w * (famWires R full).beta s j :=
  (famWires R full).beta_rightAction s j _ (fam_selfEq R full s j) w hw

/-- **Lemma 13.20 for the family, the maps `β^*`**: each `β^{(s)*}_j` commutes with both actions. -/
theorem fam_beta_adjoint_actions (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) (s : σ)
    (j : Fin (F.slotCount sort s)) (w : Fin k → ℂ) (hw : (famAlg R).InNum w) :
    (famAlg R).lact w * ((famWires R full).beta s j)ᴴ =
        ((famWires R full).beta s j)ᴴ * leftMulM (famAlg R).m w ∧
      (famAlg R).ract (F.compPass (F.lineCarrier s) sort R.ι) w * ((famWires R full).beta s j)ᴴ =
        ((famWires R full).beta s j)ᴴ * rightMulM (famAlg R).m w :=
  (famWires R full).beta_adjoint_actions s j _ (fam_selfEq R full s) w hw

/-- **Lemma 13.19(d) for the family**: a map of carriers that commutes with the passages of every
wire of the family commutes, tensored with the identity of `N`, with both actions. -/
theorem fam_carrierMap {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']
    (P : F.Carrier Y) (Q : F.Carrier Y') (f : Matrix Y' Y ℂ) (hf : CodeFamily.Carrier.Hom P Q f)
    (w : Fin k → ℂ) :
    ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ f) * (famAlg R).lact w =
        (famAlg R).lact w * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ f) ∧
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ f) * (famAlg R).ract (F.compPass P sort R.ι) w =
        (famAlg R).ract (F.compPass Q sort R.ι) w * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ f) := by
  have blocks : F.compPass Q sort R.ι * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ f) =
      (f ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * F.compPass P sort R.ι :=
    (matrixCarrierNaturality_iff_block _ _ _).2 fun l' l => CodeFamily.Carrier.Hom.compPass R hf l' l
  have inv := matrixCarrierNaturality_inverse _ _ f blocks (R.compPass_unitary' P).2
    (R.compPass_unitary' Q).1
  exact (famAlg R).kron_commutes _ _ f inv.symm w

/-- **Lemma 13.29(b), a pair of wires of the family**: passing `L_s` through `L_t` exchanges the
numbered wires, `β^{(t,s)}_{j'j} (1 ⊗ P_{st}) = β^{(s,t)}_{jj'}`. -/
theorem fam_beta₂_exchange (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) (s t : σ)
    (j : Fin (F.slotCount sort s)) (j' : Fin (F.slotCount sort t)) :
    (famWires R full).beta₂ t s j' j * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ F.cross s t) =
      (famWires R full).beta₂ s t j j' := by
  have h := (famWires R full).beta₂_exchange s t j j' _ (F.cross t s) (fam_selfEq R full s j)
    (famPass R full (F.lineCarrier s)).iso ((famPass R full (F.lineCarrier s)).slide_mat t j')
    (F.unitary t s).2
  rwa [F.opposite s t, Matrix.conjTranspose_conjTranspose] at h

/-! ### Lemma 13.21 for the family: words of numbered wires of any of the wires -/

variable (F sort) in
/-- A label leg taken at a numbered wire: a wire `s` of the family and a number `j` of it. -/
abbrev Leg : Type := Σ s : σ, Fin (F.slotCount sort s)

variable (F sort) in
/-- The label legs of a word: its first leg `x`, followed by the legs of `r` (the last leg first). -/
def WordT (x : Leg F sort) : List (Leg F sort) → Type
  | [] => F.X x.1
  | y :: r => WordT x r × F.X y.1

instance instFintypeWordT (x : Leg F sort) : (r : List (Leg F sort)) → Fintype (WordT F sort x r)
  | [] => inferInstanceAs (Fintype (F.X x.1))
  | y :: r => @instFintypeProd _ _ (instFintypeWordT x r) _

instance instDecEqWordT (x : Leg F sort) : (r : List (Leg F sort)) → DecidableEq (WordT F sort x r)
  | [] => inferInstanceAs (DecidableEq (F.X x.1))
  | y :: r => @instDecidableEqProd _ _ (instDecEqWordT x r) _

variable (F sort) in
/-- The label legs of a word as a carrier of the family: the lines of the wires of the legs. -/
def WordC (x : Leg F sort) : (r : List (Leg F sort)) → F.Carrier (WordT F sort x r)
  | [] => F.lineCarrier x.1
  | y :: r => (WordC x r).tensor (F.lineCarrier y.1)

/-- **`β_J^*` for a word `J`** of numbered wires of the family: `N → N ⊗ L_{s_1} ⊗ ⋯ ⊗ L_{s_k}`,
`η ↦ ∑ η γ_{J_k}(e_{a_k}) ⋯ γ_{J_1}(e_{a_1}) ⊗ e_{a_1} ⊗ ⋯ ⊗ e_{a_k}`. -/
def wordBetaAdj (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) (x : Leg F sort) :
    (r : List (Leg F sort)) → Matrix (Fin k × WordT F sort x r) (Fin k) ℂ
  | [] => ((famWires R full).beta x.1 x.2)ᴴ
  | y :: r => (famWires R full).consAdj (wordBetaAdj full x r) y.1 y.2

/-- **`β_J` for a word `J`**: `η ⊗ v_1 ⊗ ⋯ ⊗ v_k ↦ η γ_{J_1}(v_1) ⋯ γ_{J_k}(v_k)`. -/
def wordBeta (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) (x : Leg F sort) :
    (r : List (Leg F sort)) → Matrix (Fin k) (Fin k × WordT F sort x r) ℂ
  | [] => (famWires R full).beta x.1 x.2
  | y :: r => (famWires R full).cons (wordBeta full x r) y.1 y.2

theorem pv_wordC (x : Leg F sort) (y : Leg F sort) (r : List (Leg F sort)) (a a' : WordT F sort x r)
    (x' x'' : F.X y.1) (w : Fin k → ℂ) :
    listPv (F.compPass ((WordC F sort x r).tensor (F.lineCarrier y.1)) sort R.ι) (a, x') (a', x'') w =
      listPv (F.compPass (WordC F sort x r) sort R.ι) a a' (listPv (F.compPass (F.lineCarrier y.1) sort R.ι) x' x'' w) := by
  rw [CodeFamily.compPass_tensor R, NumWires.pv_successive]

theorem wordBetaAdj_props (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) (x : Leg F sort) :
    ∀ r : List (Leg F sort),
    (∀ a, (famAlg R).O * colBlock (wordBetaAdj R full x r) a = colBlock (wordBetaAdj R full x r) a) ∧
      (∀ a, colBlock (wordBetaAdj R full x r) a * (famAlg R).O = colBlock (wordBetaAdj R full x r) a) ∧
      (∀ a w, colBlock (wordBetaAdj R full x r) a * leftMulM (famAlg R).m w =
        leftMulM (famAlg R).m w * colBlock (wordBetaAdj R full x r) a) ∧
      (∀ a v, (famAlg R).InNum v → ∑ a', rightMulM (famAlg R).m
          (listPv (F.compPass (WordC F sort x r) sort R.ι) a a' v) * colBlock (wordBetaAdj R full x r) a' =
        colBlock (wordBetaAdj R full x r) a * rightMulM (famAlg R).m v)
  | [] => (famWires R full).betaAdj_props x.1 x.2 _ (fam_selfEq R full x.1)
  | y :: r => by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := wordBetaAdj_props full x r
    exact (famWires R full).consAdj_props _ y.1 y.2 _ _ _ (fam_selfEq R full y.1) h₁ h₂ h₃ h₄
      (fun _ _ _ => by simp [NumAlg.InNum, famAlg])
      (fun a a' x' x'' w _ => pv_wordC R x y r a a' x' x'' w)

theorem wordBeta_props (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) (x : Leg F sort) :
    ∀ r : List (Leg F sort),
    (∀ a w, rowBlock (wordBeta R full x r) a * leftMulM (famAlg R).m w =
        leftMulM (famAlg R).m w * rowBlock (wordBeta R full x r) a) ∧
      (∀ a v, (famAlg R).InNum v → ∑ a', rowBlock (wordBeta R full x r) a' * rightMulM (famAlg R).m
          (listPv (F.compPass (WordC F sort x r) sort R.ι) a' a v) =
        rightMulM (famAlg R).m v * rowBlock (wordBeta R full x r) a)
  | [] => (famWires R full).beta_props x.1 x.2 _ (fam_selfEq R full x.1 x.2)
  | y :: r => by
    obtain ⟨h₁, h₂⟩ := wordBeta_props full x r
    exact (famWires R full).cons_props _ y.1 y.2 _ _ _ (fam_selfEq R full y.1 y.2) h₁ h₂
      (fun _ _ _ => by simp [NumAlg.InNum, famAlg])
      (fun a a' x' x'' w _ => pv_wordC R x y r a' a x' x'' w)

/-- **Lemma 13.21(a) for the family**: for a word `J` of numbered wires of any of the wires of the
family, `β_J` and its adjoint commute with both actions of `N`, the right action on
`N ⊗ L_{s_1} ⊗ ⋯ ⊗ L_{s_k}` being taken through the passage of the list wire through the legs. -/
theorem fam_wordBeta_actions (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) (x : Leg F sort)
    (r : List (Leg F sort)) (w : Fin k → ℂ) (hw : (famAlg R).InNum w) :
    (wordBeta R full x r * (famAlg R).lact w = leftMulM (famAlg R).m w * wordBeta R full x r ∧
      wordBeta R full x r * (famAlg R).ract (F.compPass (WordC F sort x r) sort R.ι) w =
        rightMulM (famAlg R).m w * wordBeta R full x r) ∧
    ((famAlg R).lact w * wordBetaAdj R full x r = wordBetaAdj R full x r * leftMulM (famAlg R).m w ∧
      (famAlg R).ract (F.compPass (WordC F sort x r) sort R.ι) w * wordBetaAdj R full x r =
        wordBetaAdj R full x r * rightMulM (famAlg R).m w) :=
  ⟨rowBlocks_commute _ _ _ (wordBeta_props R full x r).1 (wordBeta_props R full x r).2 w hw,
    colBlocks_commute _ _ _ (wordBetaAdj_props R full x r).2.2.1 (wordBetaAdj_props R full x r).2.2.2 w hw⟩

/-- **Lemma 13.21(b) for the family**: for a map of carriers `t : L_{s_1} ⊗ ⋯ ⊗ L_{s_k} ⊗ X → Y` that
commutes with the passages of every wire of the family, the map `t_J = (1 ⊗ t)(β_J^* ⊗ 1)` with the
numbered wires of the word `J` at its label legs commutes with both actions of `N`. -/
theorem fam_numMap_commutes (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) (x : Leg F sort)
    (r : List (Leg F sort)) {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (P : F.Carrier X) (Q : F.Carrier Y) (t : Matrix Y (WordT F sort x r × X) ℂ)
    (ht : CodeFamily.Carrier.Hom ((WordC F sort x r).tensor P) Q t) :
    (famAlg R).Commutes (F.compPass P sort R.ι) (F.compPass Q sort R.ι)
      (numMap (wordBetaAdj R full x r) t) := by
  have blocks : F.compPass Q sort R.ι * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ t) =
      (t ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * F.compPass ((WordC F sort x r).tensor P) sort R.ι :=
    (matrixCarrierNaturality_iff_block _ _ _).2 fun l' l => CodeFamily.Carrier.Hom.compPass R ht l' l
  have inv := matrixCarrierNaturality_inverse _ _ t blocks
    (R.compPass_unitary' ((WordC F sort x r).tensor P)).2 (R.compPass_unitary' Q).1
  obtain ⟨h₁, h₂, h₃, h₄⟩ := wordBetaAdj_props R full x r
  exact StepsNumberedAlgebra.numMap_commutes (famAlg R) _ t _ _ _ _ h₁ h₂ h₃ h₄
    (fun _ _ _ => by simp [NumAlg.InNum, famAlg])
    (fun a a' x' x'' w _ => by rw [CodeFamily.compPass_tensor R, NumWires.pv_successive])
    inv.symm

/-! ### Numbered parts and Lemma 13.23 for the family -/

/-- **Numbered parts for the family**: for a decomposition `θ` of a carrier `Y` by the wire `L_s`
(the `Q_a = θ(e_a ⊗ ·)` projections with sum `1`), the `Θ_j` are projections, pairwise orthogonal,
with sum `1`. -/
theorem fam_Theta_parts (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) (s : σ) {Y : Type}
    [Fintype Y] [DecidableEq Y] (θ : Matrix Y (F.X s × Y) ℂ)
    (herm : ∀ a, (NumWires.decQ θ a).IsHermitian)
    (idem : ∀ a, NumWires.decQ θ a * NumWires.decQ θ a = NumWires.decQ θ a)
    (sum : ∑ a, NumWires.decQ θ a = 1) :
    (∀ j, (famAlg R).IsMap ((famWires R full).Theta θ j)) ∧
      (∀ j, ((famWires R full).Theta θ j)ᴴ = (famWires R full).Theta θ j) ∧
      (∀ j j', (famWires R full).Theta θ j * (famWires R full).Theta θ j' =
        if j = j' then (famWires R full).Theta θ j else 0) ∧
      ∑ j, (famWires R full).Theta θ j = (famAlg R).O ⊗ₖ (1 : Matrix Y Y ℂ) :=
  (famWires R full).Theta_parts θ herm idem sum

/-- **The numbered parts commute with both actions**, for a decomposition `θ` that commutes with
the passages of every wire of the family. -/
theorem fam_Theta_commutes (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) (s : σ) {Y : Type}
    [Fintype Y] [DecidableEq Y] (P : F.Carrier Y) (θ : Matrix Y (F.X s × Y) ℂ)
    (hθ : CodeFamily.Carrier.Hom ((F.lineCarrier s).tensor P) P θ) (j : Fin (F.slotCount sort s)) :
    (famAlg R).Commutes (F.compPass P sort R.ι) (F.compPass P sort R.ι) ((famWires R full).Theta θ j) := by
  have blocks : F.compPass P sort R.ι * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ θ) =
      (θ ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * F.compPass ((F.lineCarrier s).tensor P) sort R.ι :=
    (matrixCarrierNaturality_iff_block _ _ _).2 fun l' l => CodeFamily.Carrier.Hom.compPass R hθ l' l
  have inv := matrixCarrierNaturality_inverse _ _ θ blocks
    (R.compPass_unitary' ((F.lineCarrier s).tensor P)).2 (R.compPass_unitary' P).1
  exact (famWires R full).Theta_commutes θ j _ _ _ (fam_selfEq R full s)
    (fun _ _ _ => by simp [NumAlg.InNum, famAlg])
    (fun a a' y' y w _ => by rw [CodeFamily.compPass_tensor R, NumWires.pv_successive])
    inv.symm

/-- **A criterion for a carried decomposition, for the family (Lemma 13.22)**: let `θ` decompose a
carrier `Y` by the wire `L_s`, commuting with the passages of every wire, and let `θ' : Y ⊗ L_s → Y`
commute with the passages of `L_s`, with `Q'_a = θ'(· ⊗ e_a)` projections of sum `1` and
`θ = θ' P_{L_s Y}`. Then the decomposition is carried by the projections `Q'_a`, with
`h'_{ja} = γ^{(s)}_j(e_a)`. -/
theorem fam_criterion (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) (s : σ) {Y : Type}
    [Fintype Y] [DecidableEq Y] (P : F.Carrier Y) (θ : Matrix Y (F.X s × Y) ℂ)
    (hθ : CodeFamily.Carrier.Hom ((F.lineCarrier s).tensor P) P θ) (θ' : Matrix Y (Y × F.X s) ℂ)
    (passes' : ∀ a b, passageBlock (P.pass s) a b * θ' =
      θ' * passageBlock (successiveCarrierPassage (P.pass s) (F.cross s s)) a b)
    (herm' : ∀ a, (Matrix.of fun y y' => θ' y (y', a)).IsHermitian)
    (idem' : ∀ a, (Matrix.of fun y y' => θ' y (y', a)) * (Matrix.of fun y y' => θ' y (y', a)) =
      Matrix.of fun y y' => θ' y (y', a))
    (sum' : ∑ a, (Matrix.of fun y y' => θ' y (y', a)) = 1)
    (hθθ' : θ = θ' * P.pass s) :
    (famWires R full).IsCarried (F.compPass P sort R.ι) θ (fun a => Matrix.of fun y y' => θ' y (y', a)) ∧
      ∀ j, F.compPass P sort R.ι * (famWires R full).Theta θ j * (F.compPass P sort R.ι)ᴴ =
        ∑ a, (Matrix.of fun y y' => θ' y (y', a)) ⊗ₖ
          (leftMulM (famAlg R).m ((famWires R full).γ s j a) * (famAlg R).O) :=
  (famWires R full).criterion (famPass R full P) s θ (fam_Theta_commutes R full s P θ hθ) (P.magic s)
    (F.cross s s) (F.fixesCopy s) θ' passes' herm' idem' sum' hθθ'

end SymPlGH.Paper.StepsFamilyNumbering
