module

public import SymPlGH.Paper.Section15PiecesSignedCoordsAtClosures
public import SymPlGH.Paper.Section15PiecesSignedCoordsAtTransfer

/-!
# Closures are traces, from the closures of the letters

Theorem 13.32(a)(ii) read in matrices, for the calculus `Cc` of the words of a generating wire cut by `e`, with the
conjugates of its letters (`Duals`) and scalar closed diagrams (`ClosedScalars`). Suppose that the closures of the
maps of the letters preserve the matrix trace: the closure from the left of the first letter of every word, and the
closures of the maps of one letter from the left and from the right (`LetterClosures`). Then:

* the cups of every letter give every map of the letter the same closed value on the two sides
  (`letter_spherical`), so that they are carried to standard cups up to a unitary (`exists_letterCup`, from
  `ω.positiveBends`): `ω(R_a) = J (w ⊗ 1)·cup`, and in the coordinates of the letters the cup of `a` is
  `(W_ā ⊗ W_a)·cup' w`, with partial Gram the identity (`levAdj_gram`);
* the closure of the first letter of a word is read as the partial trace over its coordinates
  (`trace_Phi_lcl`), and by induction on the words **`tr f = tr e · tr ω(f)`** for every map `f` of a word
  (`trace_eq_Phi`);
* the signed coordinates of the calculus at the cut with this trace field (`ncSignedCoordsL`), and their transfer
  through the isometries of the generation (`GenIsometries.transferCoordsL`).

Paper: Theorem 13.32(a)(ii); Lemma 15.44(iii); the proof of Lemma 15.72, *closures are traces*.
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

/-! ### Partial traces of matrices -/

section Matrices

/-- **A partial trace by a cup of partial Gram one is the trace**: if `Σ_x v̄(x,y) v(x,y') = δ_{yy'}`, then
`tr (A B C) = tr F` where `C = v ⊗ 1_T`, `A = C^*` and `B = 1 ⊗ F` (the identity read through an injection). -/
theorem trace_ptr {Sb Sa T Sbu : Type} [Fintype Sb] [DecidableEq Sb] [Fintype Sa] [DecidableEq Sa] [Fintype T]
    [DecidableEq T] [DecidableEq Sbu] (ι : Sb → Sbu) (hι : Function.Injective ι) (v : Sb → Sa → ℂ) (hv : ∀ y y', ∑ x, star (v x y) * v x y' = if y = y' then 1 else 0)
    (F : Matrix (Sa × T) (Sa × T) ℂ) (A : Matrix T (Sb × (Sa × T)) ℂ) (B : Matrix (Sb × (Sa × T)) (Sb × (Sa × T)) ℂ)
    (C : Matrix (Sb × (Sa × T)) T ℂ)
    (hA : ∀ t x y t', A t (x, (y, t')) = star (v x y) * (1 : Matrix T T ℂ) t t')
    (hB : ∀ x y t x' y' t', B (x, (y, t)) (x', (y', t')) = (1 : Matrix Sbu Sbu ℂ) (ι x) (ι x') * F (y, t) (y', t'))
    (hC : ∀ x y t' t, C (x, (y, t')) t = v x y * (1 : Matrix T T ℂ) t' t) :
    Matrix.trace (A * B * C) = Matrix.trace F := by
  have hAB : ∀ t x' y' t2, (A * B) t (x', (y', t2)) = ∑ y, star (v x' y) * F (y, t) (y', t2) := by
    intro t x' y' t2
    rw [Matrix.mul_apply]
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x']
    · refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_eq_single t]
      · rw [hA, hB]
        simp only [Matrix.one_apply_eq, mul_one, one_mul]
      · intro b _ hb
        rw [hA, Matrix.one_apply_ne (Ne.symm hb), mul_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro b _ hb
      refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun t1 _ => ?_
      rw [hB, Matrix.one_apply_ne (hι.ne hb), zero_mul, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hT : ∀ t, (A * B * C) t t = ∑ x', ∑ y', (∑ y, star (v x' y) * F (y, t) (y', t)) * v x' y' := by
    intro t
    rw [Matrix.mul_apply]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun y' _ => ?_
    rw [Finset.sum_eq_single t]
    · rw [hAB, hC, Matrix.one_apply_eq, mul_one]
    · intro b _ hb
      rw [hC, Matrix.one_apply_ne hb, mul_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hT2 : ∀ t, (A * B * C) t t = ∑ y, F (y, t) (y, t) := by
    intro t
    rw [hT]
    calc ∑ x', ∑ y', (∑ y, star (v x' y) * F (y, t) (y', t)) * v x' y'
        = ∑ x', ∑ y', ∑ y, star (v x' y) * F (y, t) (y', t) * v x' y' := by simp only [Finset.sum_mul]
      _ = ∑ x', ∑ y, ∑ y', star (v x' y) * F (y, t) (y', t) * v x' y' :=
          Finset.sum_congr rfl fun x' _ => Finset.sum_comm
      _ = ∑ y, ∑ x', ∑ y', star (v x' y) * F (y, t) (y', t) * v x' y' := Finset.sum_comm
      _ = ∑ y, ∑ y', ∑ x', star (v x' y) * F (y, t) (y', t) * v x' y' :=
          Finset.sum_congr rfl fun y _ => Finset.sum_comm
      _ = ∑ y, ∑ y', F (y, t) (y', t) * ∑ x', star (v x' y) * v x' y' := by
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun x' _ => by ring
      _ = ∑ y, F (y, t) (y, t) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          simp only [hv, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [Matrix.trace, Matrix.diag, hT2, Fintype.sum_prod_type]
  exact Finset.sum_comm

/-- **The cup of a unitary in unitary coordinates has partial Gram one.** -/
theorem cup_partial_gram {Sb Sa : Type} [Fintype Sb] [DecidableEq Sb] [Fintype Sa] [DecidableEq Sa] {m n : ℕ}
    (A : Matrix Sb (Fin m) ℂ) (B : Matrix Sa (Fin n) ℂ) (w : Matrix (Fin m) (Fin n) ℂ) (hA : Aᴴ * A = 1)
    (hB : B * Bᴴ = 1) (hw : wᴴ * w = 1) (y y' : Sa) :
    ∑ x, star (((A ⊗ₖ B) * ordinaryCup' w) (x, y) 0) * ((A ⊗ₖ B) * ordinaryCup' w) (x, y') 0 =
      if y = y' then 1 else 0 := by
  have hM : ∀ x z, ((A ⊗ₖ B) * ordinaryCup' w) (x, z) 0 = (A * w * Bᵀ) x z := by
    intro x z
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, ordinaryCup',
      Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  have hG : (A * w * Bᵀ)ᴴ * (A * w * Bᵀ) = 1 := by
    have e : (A * w * Bᵀ)ᴴ * (A * w * Bᵀ) = (Bᵀ)ᴴ * (wᴴ * (Aᴴ * A) * w) * Bᵀ := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [e, hA, Matrix.mul_one, hw, Matrix.mul_one]
    ext i j
    have := congrFun (congrFun hB j) i
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply, Matrix.one_apply] at this ⊢
    calc ∑ k, star (B i k) * B j k = ∑ k, B j k * star (B i k) := Finset.sum_congr rfl fun k _ => mul_comm _ _
      _ = _ := by
          rw [this]
          by_cases h : i = j
          · simp [h]
          · simp [h, Ne.symm h]
  have := congrFun (congrFun hG y) y'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at this
  simp only [hM]
  exact this

/-- A cup read through a unitary identification and a point. -/
theorem mul_cup_unit_apply {R N M O U : Type} [Fintype N] [Fintype M] [DecidableEq M] [Fintype O]
    (Kr : Matrix R M ℂ) (Km : Matrix N M ℂ) (hk : Kmᴴ * Km = 1) (c : Matrix M (Fin 1) ℂ) (E : Matrix (Fin 1) O ℂ)
    (Nn : Matrix O U ℂ) (u : U) (hEN : ∀ k, (E * Nn) k u = 1) (r : R) :
    (Kr * Kmᴴ * (Km * c * E) * Nn) r u = (Kr * c) r 0 := by
  have e : Kr * Kmᴴ * (Km * c * E) * Nn = Kr * (Kmᴴ * Km) * c * (E * Nn) := by simp only [Matrix.mul_assoc]
  rw [e, hk, Matrix.mul_one, Matrix.mul_apply, Fin.sum_univ_one, hEN, mul_one]

/-- The permutation matrix onto a point, followed by a column of ones. -/
theorem ofEquiv_unit_mul_apply {O U : Type} [Fintype O] (e : O ≃ Fin 1) (Nn : Matrix O U ℂ) (u : U)
    (h : ∀ j, Nn j u = 1) (k : Fin 1) : (ofEquiv e * Nn) k u = 1 := by
  rw [Matrix.mul_apply]
  have h1 : ∀ j, ofEquiv e k j = 1 := fun j => by
    rw [ofEquiv_apply]
    split_ifs with h
    · rfl
    · exact absurd (Subsingleton.elim _ _) h
  simp only [h1, h, one_mul]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_congr e, Fintype.card_fin, one_smul]

/-- A Kronecker product read on the second factor through a map of indices. -/
theorem kron_mul_apply_of {Sb Sa P : Type} {m n : ℕ} (A : Matrix Sb (Fin m) ℂ) (B' : Matrix P (Fin n) ℂ)
    (B : Matrix Sa (Fin n) ℂ) (ι : Sa → P) (hB : ∀ y i, B' (ι y) i = B y i) (c : Matrix (Fin m × Fin n) (Fin 1) ℂ)
    (x : Sb) (y : Sa) : ((A ⊗ₖ B') * c) (x, ι y) 0 = ((A ⊗ₖ B) * c) (x, y) 0 := by
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, hB]

end Matrices

variable {Cc : NCalc} (K : LetterPassages Cc) (hK : K.NaturalGen) (Q : Duals Cc)

local notation "LR" => listRealization Cc
local notation "ZZ" => K.centralLetters hK
local notation "dd" => DaggerKaroubi.monoidalDagger (centralDagger (K.centralLetters hK))

/-! ### The closures of the letters -/

/-- The closure from the left of the first letter of a map `f` of a word `a W`, in matrices:
`(ev_a ⊗ 1_W)(1_ā ⊗ f)(ev_a^* ⊗ 1_W)`. -/
def lclM (a : Cc.D.ι) (W : List Cc.D.ι) (f : Matrix (wordSpace Cc.D ([a] ++ W)) (wordSpace Cc.D ([a] ++ W)) ℂ) :
    Matrix (wordSpace Cc.D W) (wordSpace Cc.D W) ℂ :=
  @HMul.hMul (Matrix (wordSpace Cc.D W) (wordSpace Cc.D ([Q.conj a] ++ ([a] ++ W))) ℂ)
    (Matrix (wordSpace Cc.D ([Q.conj a] ++ ([a] ++ W))) (wordSpace Cc.D W) ℂ)
    (Matrix (wordSpace Cc.D W) (wordSpace Cc.D W) ℂ) _
    (@HMul.hMul (Matrix (wordSpace Cc.D W) (wordSpace Cc.D ([Q.conj a] ++ ([a] ++ W))) ℂ)
      (Matrix (wordSpace Cc.D ([Q.conj a] ++ ([a] ++ W))) (wordSpace Cc.D ([Q.conj a] ++ ([a] ++ W))) ℂ)
      (Matrix (wordSpace Cc.D W) (wordSpace Cc.D ([Q.conj a] ++ ([a] ++ W))) ℂ) _
      (bTens Cc.D (U := [Q.conj a, a]) (V := []) (U' := W) (V' := W) (Q.ev a) (idw Cc.D W))
      (bTens Cc.D (U := [Q.conj a]) (V := [Q.conj a]) (U' := [a] ++ W) (V' := [a] ++ W) (idw Cc.D [Q.conj a]) f))
    (bTens Cc.D (U := []) (V := [Q.conj a, a]) (U' := W) (V' := W) (Q.ev a)ᴴ (idw Cc.D W))

/-- The closure from the left of a map `f` of a letter, in matrices: `ev_a (1_ā ⊗ f) ev_a^*`. -/
def lcl1M (a : Cc.D.ι) (f : Matrix (wordSpace Cc.D [a]) (wordSpace Cc.D [a]) ℂ) :
    Matrix (wordSpace Cc.D []) (wordSpace Cc.D []) ℂ :=
  @HMul.hMul (Matrix (wordSpace Cc.D []) (wordSpace Cc.D ([Q.conj a] ++ [a])) ℂ)
    (Matrix (wordSpace Cc.D ([Q.conj a] ++ [a])) (wordSpace Cc.D []) ℂ)
    (Matrix (wordSpace Cc.D []) (wordSpace Cc.D []) ℂ) _
    (@HMul.hMul (Matrix (wordSpace Cc.D []) (wordSpace Cc.D ([Q.conj a] ++ [a])) ℂ)
      (Matrix (wordSpace Cc.D ([Q.conj a] ++ [a])) (wordSpace Cc.D ([Q.conj a] ++ [a])) ℂ)
      (Matrix (wordSpace Cc.D []) (wordSpace Cc.D ([Q.conj a] ++ [a])) ℂ) _
      (Q.ev a) (bTens Cc.D (U := [Q.conj a]) (V := [Q.conj a]) (U' := [a]) (V' := [a]) (idw Cc.D [Q.conj a]) f))
    (Q.ev a)ᴴ

/-- The closure from the right of a map `f` of a letter, in matrices: `coev_a^* (f ⊗ 1_ā) coev_a`. -/
def rcl1M (a : Cc.D.ι) (f : Matrix (wordSpace Cc.D [a]) (wordSpace Cc.D [a]) ℂ) :
    Matrix (wordSpace Cc.D []) (wordSpace Cc.D []) ℂ :=
  @HMul.hMul (Matrix (wordSpace Cc.D []) (wordSpace Cc.D ([a] ++ [Q.conj a])) ℂ)
    (Matrix (wordSpace Cc.D ([a] ++ [Q.conj a])) (wordSpace Cc.D []) ℂ)
    (Matrix (wordSpace Cc.D []) (wordSpace Cc.D []) ℂ) _
    (@HMul.hMul (Matrix (wordSpace Cc.D []) (wordSpace Cc.D ([a] ++ [Q.conj a])) ℂ)
      (Matrix (wordSpace Cc.D ([a] ++ [Q.conj a])) (wordSpace Cc.D ([a] ++ [Q.conj a])) ℂ)
      (Matrix (wordSpace Cc.D []) (wordSpace Cc.D ([a] ++ [Q.conj a])) ℂ) _
      (Q.coev a)ᴴ (bTens Cc.D (U := [a]) (V := [a]) (U' := [Q.conj a]) (V' := [Q.conj a]) f (idw Cc.D [Q.conj a])))
    (Q.coev a)

/-- **The closures of the letters preserve the trace** (at the printed family, *closures are traces*, read at the
letters): for every letter `a`, the closure from the left of the first letter of a map `f` of every word `a W`,
`(ev_a ⊗ 1_W)(1_ā ⊗ f)(ev_a^* ⊗ 1_W)`, has the trace of `f`, and so do the closures `ev_a (1_ā ⊗ f) ev_a^*` and
`coev_a^* (f ⊗ 1_ā) coev_a` of a map `f` of the letter. -/
structure LetterClosures : Prop where
  left : ∀ (a : Cc.D.ι) (W : List Cc.D.ι) (f : Matrix (wordSpace Cc.D ([a] ++ W)) (wordSpace Cc.D ([a] ++ W)) ℂ),
    IsMor Cc f → Matrix.trace (lclM Q a W f) = Matrix.trace f
  left1 : ∀ (a : Cc.D.ι) (f : Matrix (wordSpace Cc.D [a]) (wordSpace Cc.D [a]) ℂ), IsMor Cc f →
    Matrix.trace (lcl1M Q a f) = Matrix.trace f
  right : ∀ (a : Cc.D.ι) (f : Matrix (wordSpace Cc.D [a]) (wordSpace Cc.D [a]) ℂ), IsMor Cc f →
    Matrix.trace (rcl1M Q a f) = Matrix.trace f

/-- The value of the balanced tensor of two maps of the words. -/
theorem tens_valH {U V U' V' : List Cc.D.ι} (F : (LR).obj U ⟶ (LR).obj V) (G : (LR).obj U' ⟶ (LR).obj V') :
    ((LR).tens F G).1 = bTens Cc.D F.1 G.1 :=
  tens_val F.2 G.2

/-- The identifications are natural for right whiskering, read with the inverse. -/
theorem whiskerRight_cTinv {U V : List Cc.D.ι} (f : (LR).obj U ⟶ (LR).obj V) (W : List Cc.D.ι) :
    (LR).cTinv ZZ U W ≫ ((LR).lift ZZ f ▷ wordRange ZZ (treeOf W)) =
      (LR).lift ZZ ((LR).tens f (𝟙 ((LR).obj W))) ≫ (LR).cTinv ZZ V W := by
  have h := (LR).whiskerRight_cT ZZ f W
  calc (LR).cTinv ZZ U W ≫ ((LR).lift ZZ f ▷ wordRange ZZ (treeOf W))
      = (LR).cTinv ZZ U W ≫ (((LR).lift ZZ f ▷ wordRange ZZ (treeOf W)) ≫ (LR).cT ZZ V W) ≫
          (LR).cTinv ZZ V W := by rw [Category.assoc, ListRealization.cT_cTinv, Category.comp_id]
    _ = _ := by
        rw [h]
        simp only [← Category.assoc]
        rw [ListRealization.cTinv_cT, Category.id_comp]

/-- **A closed diagram on the full range of the empty word is a scalar**, with the trace of the map. -/
theorem closed_lift (hcl : ClosedScalars Cc) (φ : (LR).obj [] ⟶ (LR).obj []) :
    ∃ c : ℂ, unitW K hK ≫ (LR).lift ZZ φ ≫ unitW' K hK = c • 𝟙 _ ∧
      Matrix.trace φ.1 = c * Matrix.trace (ecut Cc.D) := by
  obtain ⟨c, hc⟩ := hcl φ.1 φ.2
  have hφ : φ = c • 𝟙 _ := Subtype.ext hc
  refine ⟨c, ?_, ?_⟩
  · rw [hφ, ← ListRealization.liftL_apply, map_smul, ListRealization.liftL_apply, ListRealization.lift_id,
      Linear.smul_comp, Linear.comp_smul]
    congr 1
    show (𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ : 𝟙_ (CentralRanges ZZ) ⟶ 𝟙_ (CentralRanges ZZ)) = 𝟙 _
    rw [Category.id_comp, Category.id_comp]
  · have h : Matrix.trace (c • idw Cc.D ([] : List Cc.D.ι)) = c * Matrix.trace (ecut Cc.D) := by
      rw [Matrix.trace_smul, trace_ecut_eq, smul_eq_mul]
    exact (congrArg Matrix.trace hc).trans h

/-- **The cups of a letter are spherical**: every map of the full range of a letter has the same closed value by
the two cups. -/
theorem letter_spherical (hcl : ClosedScalars Cc) (he : Cc.D.e ≠ 0) (LC : LetterClosures Q) (a : Cc.D.ι)
    (g : wordRange ZZ (treeOf [a]) ⟶ wordRange ZZ (treeOf [a])) :
    letterR K hK Q a ≫ (wordRange ZZ (treeOf [Q.conj a]) ◁ g) ≫ (dd).adjoint (letterR K hK Q a) =
      letterRb K hK Q a ≫ (g ▷ wordRange ZZ (treeOf [Q.conj a])) ≫ (dd).adjoint (letterRb K hK Q a) := by
  obtain ⟨f, rfl⟩ := exists_lift_eq K hK g
  have eL : letterR K hK Q a ≫ (wordRange ZZ (treeOf [Q.conj a]) ◁ (LR).lift ZZ f) ≫
      (dd).adjoint (letterR K hK Q a) =
        unitW K hK ≫ (LR).lift ZZ ((Obj.ncMonoidalDagger Cc).adjoint (lev Q a) ≫
          (LR).tens (𝟙 ((LR).obj [Q.conj a])) f ≫ lev Q a) ≫ unitW' K hK := by
    rw [letterR_adjoint]
    unfold letterR
    simp only [Category.assoc]
    rw [reassoc_of% (whiskerLeft_cTinv K hK [Q.conj a] f), reassoc_of% ((LR).cTinv_cT ZZ [Q.conj a] [a]),
      ListRealization.lift_comp, ListRealization.lift_comp]
    simp only [Category.assoc]
  have eR : letterRb K hK Q a ≫ ((LR).lift ZZ f ▷ wordRange ZZ (treeOf [Q.conj a])) ≫
      (dd).adjoint (letterRb K hK Q a) =
        unitW K hK ≫ (LR).lift ZZ (lcoev Q a ≫ (LR).tens f (𝟙 ((LR).obj [Q.conj a])) ≫
          (Obj.ncMonoidalDagger Cc).adjoint (lcoev Q a)) ≫ unitW' K hK := by
    rw [letterRb_adjoint]
    unfold letterRb
    simp only [Category.assoc]
    rw [reassoc_of% (whiskerRight_cTinv K hK f [Q.conj a]), reassoc_of% ((LR).cTinv_cT ZZ [a] [Q.conj a]),
      ListRealization.lift_comp, ListRealization.lift_comp]
    simp only [Category.assoc]
  obtain ⟨c1, h1, t1⟩ := closed_lift K hK hcl ((Obj.ncMonoidalDagger Cc).adjoint (lev Q a) ≫
    (LR).tens (𝟙 ((LR).obj [Q.conj a])) f ≫ lev Q a)
  obtain ⟨c2, h2, t2⟩ := closed_lift K hK hcl (lcoev Q a ≫ (LR).tens f (𝟙 ((LR).obj [Q.conj a])) ≫
    (Obj.ncMonoidalDagger Cc).adjoint (lcoev Q a))
  have v1 : Matrix.trace ((Obj.ncMonoidalDagger Cc).adjoint (lev Q a) ≫
      (LR).tens (𝟙 ((LR).obj [Q.conj a])) f ≫ lev Q a).1 = Matrix.trace f.1 := by
    rw [Obj.ncomp_val, Obj.ncomp_val, tens_valH]
    exact LC.left1 a f.1 f.2
  have v2 : Matrix.trace (lcoev Q a ≫ (LR).tens f (𝟙 ((LR).obj [Q.conj a])) ≫
      (Obj.ncMonoidalDagger Cc).adjoint (lcoev Q a)).1 = Matrix.trace f.1 := by
    rw [Obj.ncomp_val, Obj.ncomp_val, tens_valH]
    exact LC.right a f.1 f.2
  have hc : c1 = c2 := mul_right_cancel₀ (trace_ecut_ne_zero he) (t1.symm.trans (v1.trans (v2.symm.trans t2)))
  rw [eL, eR, h1, h2, hc]

variable (ω : UnitarySuperFibre (CentralRanges (K.centralLetters hK))
  (DaggerKaroubi.monoidalDagger (centralDagger (K.centralLetters hK))))

/-- **The cups of a letter are the standard cups up to a unitary** (the positive bends of the fibre). -/
theorem exists_letterCup (hcl : ClosedScalars Cc) (he : Cc.D.e ≠ 0) (LC : LetterClosures Q) (a : Cc.D.ι) :
    ∃ w : Matrix (Fin (ListRealization.nn ω [Q.conj a])) (Fin (ListRealization.nn ω [a])) ℂ,
      wᴴ * w = 1 ∧ w * wᴴ = 1 ∧
        ω.map (letterR K hK Q a) = ω.J (wordRange ZZ (treeOf [Q.conj a])) (wordRange ZZ (treeOf [a])) *
          ordinaryCup' w * ofEquiv (finCongr ω.unit_dim) := by
  obtain ⟨w, h1, h2, -, h4⟩ := ω.positiveBends _ _ (letterR K hK Q a) (letterRb K hK Q a) (letter_zag K hK Q a)
    (letter_zig K hK Q a) (letter_spherical K hK Q hcl he LC a)
  exact ⟨w, h1, h2, h4⟩

/-- The reading of the adjoint of the cap of a letter, from the reading of its cup. -/
theorem psi_levAdj (a : Cc.D.ι)
    {w : Matrix (Fin (ListRealization.nn ω [Q.conj a])) (Fin (ListRealization.nn ω [a])) ℂ}
    (hw : ω.map (letterR K hK Q a) = ω.J (wordRange ZZ (treeOf [Q.conj a])) (wordRange ZZ (treeOf [a])) *
      ordinaryCup' w * ofEquiv (finCongr ω.unit_dim)) :
    (LR).psi ω ((Obj.ncMonoidalDagger Cc).adjoint (lev Q a)) =
      (LR).Kmat ω [Q.conj a] [a] * ordinaryCup' w * ofEquiv (finCongr (ListRealization.nn_nil ω)) := by
  have h0 : letterR K hK Q a = (LR).lift ZZ ((Obj.ncMonoidalDagger Cc).adjoint (lev Q a)) ≫
      (LR).cTinv ZZ [Q.conj a] [a] := by
    unfold letterR unitW
    exact Category.id_comp _
  have hw' : ω.map ((LR).lift ZZ ((Obj.ncMonoidalDagger Cc).adjoint (lev Q a)) ≫ (LR).cTinv ZZ [Q.conj a] [a]) =
      ω.J (wordRange ZZ (treeOf [Q.conj a])) (wordRange ZZ (treeOf [a])) * ordinaryCup' w *
        ofEquiv (finCongr (ListRealization.nn_nil ω)) := by
    rw [h0] at hw
    exact hw
  rw [ω.map_comp] at hw'
  calc (LR).psi ω ((Obj.ncMonoidalDagger Cc).adjoint (lev Q a))
      = ω.map ((LR).cT ZZ [Q.conj a] [a]) * (ω.map ((LR).cTinv ZZ [Q.conj a] [a]) *
          ω.map ((LR).lift ZZ ((Obj.ncMonoidalDagger Cc).adjoint (lev Q a)))) := by
        rw [← Matrix.mul_assoc, ← ω.map_comp, ListRealization.cTinv_cT, ω.map_id, Matrix.one_mul]
        rfl
    _ = _ := by
        rw [hw']
        unfold ListRealization.Kmat
        simp only [Matrix.mul_assoc]

/-- **The cup of a letter in the coordinates of the letters** is `(W_ā ⊗ W_a)·cup' w`. -/
theorem Phi_levAdj_apply (a : Cc.D.ι)
    {w : Matrix (Fin (ListRealization.nn ω [Q.conj a])) (Fin (ListRealization.nn ω [a])) ℂ}
    (hw : ω.map (letterR K hK Q a) = ω.J (wordRange ZZ (treeOf [Q.conj a])) (wordRange ZZ (treeOf [a])) *
      ordinaryCup' w * ofEquiv (finCongr ω.unit_dim))
    (x : letterS K hK ω (Q.conj a)) (y : letterS K hK ω a) :
    (LR).Phi ω (wordCoords K hK ω) (scLetterW K hK ω) ((Obj.ncMonoidalDagger Cc).adjoint (lev Q a))
        (x, (y, ())) () =
      ((scLetterW K hK ω (Q.conj a) ⊗ₖ scLetterW K hK ω a) * ordinaryCup' w) (x, y) 0 := by
  rw [Phi_eq, psi_levAdj K hK Q ω a hw]
  have k := ((LR).Kmat_unitary ω [Q.conj a] [a]).1
  have hs : ∀ (y : letterS K hK ω a) i, scWordW K hK ω [a] (y, ()) i = scLetterW K hK ω a y i := by
    intro y i
    rw [scWordW, ListRealization.Wword_single _ _ _ (rho_obj (Cc := Cc))]
    rfl
  refine (mul_cup_unit_apply (scLetterW K hK ω (Q.conj a) ⊗ₖ scWordW K hK ω [a]) ((LR).Kmat ω [Q.conj a] [a]) k
    (ordinaryCup' w) (ofEquiv (finCongr (ListRealization.nn_nil ω))) (scWordW K hK ω [])ᴴ ()
    (ofEquiv_unit_mul_apply _ _ _
      (fun j => (congrArg star (rfl : scWordW K hK ω [] () j = 1)).trans (star_one ℂ))) (x, (y, ()))).trans ?_
  exact kron_mul_apply_of _ _ _ (fun y => (y, ())) hs (ordinaryCup' w) x y

/-- **The cup of a letter has partial Gram one** in the coordinates of the letters. -/
theorem levAdj_gram (a : Cc.D.ι)
    {w : Matrix (Fin (ListRealization.nn ω [Q.conj a])) (Fin (ListRealization.nn ω [a])) ℂ} (hwu : wᴴ * w = 1)
    (hw : ω.map (letterR K hK Q a) = ω.J (wordRange ZZ (treeOf [Q.conj a])) (wordRange ZZ (treeOf [a])) *
      ordinaryCup' w * ofEquiv (finCongr ω.unit_dim)) (y y' : letterS K hK ω a) :
    ∑ x : letterS K hK ω (Q.conj a),
        star ((LR).Phi ω (wordCoords K hK ω) (scLetterW K hK ω) ((Obj.ncMonoidalDagger Cc).adjoint (lev Q a))
          (x, (y, ())) ()) *
        (LR).Phi ω (wordCoords K hK ω) (scLetterW K hK ω) ((Obj.ncMonoidalDagger Cc).adjoint (lev Q a))
          (x, (y', ())) () = if y = y' then 1 else 0 := by
  simp only [Phi_levAdj_apply K hK Q ω a hw]
  exact cup_partial_gram _ _ w (scLetterW_unitary K hK ω (Q.conj a)).1 (scLetterW_unitary K hK ω a).2 hwu y y'

/-! ### The closure of the first letter of a word -/

/-- **The closure from the left of the first letter** of a map of a word: `(ev_a ⊗ 1_W)(1_ā ⊗ f)(ev_a^* ⊗ 1_W)`. -/
def lclH (a : Cc.D.ι) (W : List Cc.D.ι) (f : (LR).obj ([a] ++ W) ⟶ (LR).obj ([a] ++ W)) :
    (LR).obj W ⟶ (LR).obj W :=
  (LR).tens (U := []) (V := [Q.conj a, a]) (U' := W) (V' := W) ((Obj.ncMonoidalDagger Cc).adjoint (lev Q a))
      (𝟙 ((LR).obj W)) ≫
    (LR).tens (U := [Q.conj a]) (V := [Q.conj a]) (U' := [a] ++ W) (V' := [a] ++ W) (𝟙 ((LR).obj [Q.conj a])) f ≫
    (LR).tens (U := [Q.conj a, a]) (V := []) (U' := W) (V' := W) (lev Q a) (𝟙 ((LR).obj W))

theorem lclH_trace (LC : LetterClosures Q) (a : Cc.D.ι) (W : List Cc.D.ι)
    (f : (LR).obj ([a] ++ W) ⟶ (LR).obj ([a] ++ W)) : Matrix.trace (lclH Q a W f).1 = Matrix.trace f.1 := by
  unfold lclH
  rw [Obj.ncomp_val, Obj.ncomp_val, tens_valH, tens_valH, tens_valH]
  exact LC.left a W f.1 f.2

/-- **The closure of the first letter is the partial trace over its coordinates**: `tr ω(lcl f) = tr ω(f)`. -/
theorem trace_Phi_lcl (hcl : ClosedScalars Cc) (he : Cc.D.e ≠ 0) (LC : LetterClosures Q) (a : Cc.D.ι)
    (W : List Cc.D.ι) (f : (LR).obj ([a] ++ W) ⟶ (LR).obj ([a] ++ W)) :
    Matrix.trace ((LR).Phi ω (wordCoords K hK ω) (scLetterW K hK ω) (lclH Q a W f)) =
      Matrix.trace ((LR).Phi ω (wordCoords K hK ω) (scLetterW K hK ω) f) := by
  obtain ⟨w, hwu, -, hw⟩ := exists_letterCup K hK Q ω hcl he LC a
  have hWa := scLetterW_unitary K hK ω
  have hlev : (LR).Phi ω (wordCoords K hK ω) (scLetterW K hK ω) (lev Q a) =
      ((LR).Phi ω (wordCoords K hK ω) (scLetterW K hK ω) ((Obj.ncMonoidalDagger Cc).adjoint (lev Q a)))ᴴ := by
    rw [← ListRealization.Phi_adjoint, (Obj.ncMonoidalDagger Cc).adjoint_adjoint]
  unfold lclH
  rw [ListRealization.Phi_comp _ _ _ hWa, ListRealization.Phi_comp _ _ _ hWa]
  refine trace_ptr (Sb := letterS K hK ω (Q.conj a)) (Sa := letterS K hK ω a) (T := wordOf (letterS K hK ω) W)
    (Sbu := wordOf (letterS K hK ω) [Q.conj a]) (fun x => (x, ()))
    (fun x x' e => congrArg Prod.fst e) (fun x y => (LR).Phi ω (wordCoords K hK ω) (scLetterW K hK ω) ((Obj.ncMonoidalDagger Cc).adjoint (lev Q a))
      (x, (y, ())) ()) (levAdj_gram K hK Q ω a hwu hw)
    ((LR).Phi ω (wordCoords K hK ω) (scLetterW K hK ω) f) _ _ _ ?_ ?_ ?_
  · intro t x y t'
    unfold ListRealization.tens
    rw [ListRealization.Phi_tensor, ListRealization.Phi_id _ _ _ hWa, hlev]
    rfl
  · intro x y t x' y' t'
    unfold ListRealization.tens
    rw [ListRealization.Phi_tensor, ListRealization.Phi_id _ _ _ hWa]
    rfl

  · intro x y t' t
    unfold ListRealization.tens
    rw [ListRealization.Phi_tensor, ListRealization.Phi_id _ _ _ hWa]
    rfl

/-! ### Closures are traces -/

/-- **The closure of a map of a word is the trace of its coordinate reading** (Theorem 13.32(a)(ii)):
`tr f = tr e · tr ω(f)`, by induction on the word, closing its letters one by one from the left. -/
theorem trace_eq_Phi (hcl : ClosedScalars Cc) (he : Cc.D.e ≠ 0) (LC : LetterClosures Q) (U : List Cc.D.ι) :
    ∀ f : (LR).obj U ⟶ (LR).obj U, Matrix.trace f.1 =
      Matrix.trace (ecut Cc.D) * Matrix.trace ((LR).Phi ω (wordCoords K hK ω) (scLetterW K hK ω) f) := by
  have hWa := scLetterW_unitary K hK ω
  induction U with
  | nil =>
    intro f
    obtain ⟨c, hc⟩ := hcl f.1 f.2
    have hf : f = c • 𝟙 _ := Subtype.ext hc
    have h : Matrix.trace (c • idw Cc.D ([] : List Cc.D.ι)) = c * Matrix.trace (ecut Cc.D) := by
      rw [Matrix.trace_smul, trace_ecut_eq, smul_eq_mul]
    refine ((congrArg Matrix.trace hc).trans h).trans ?_
    rw [hf, ← ListRealization.PhiL_apply, map_smul, ListRealization.PhiL_apply,
      ListRealization.Phi_id _ _ _ hWa, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
    have : Fintype.card (wordOf (letterS K hK ω) ([] : List Cc.D.ι)) = 1 := rfl
    rw [this, Nat.cast_one, mul_one, mul_comm]
  | cons a W ih =>
    intro f
    rw [← lclH_trace Q LC a W f, ih (lclH Q a W f), trace_Phi_lcl K hK Q ω hcl he LC a W f]

/-- The trace field of the signed coordinates, from the closures of the letters. -/
theorem omega_traceL (hcl : ClosedScalars Cc) (he : Cc.D.e ≠ 0) (LC : LetterClosures Q) {U : List Cc.D.ι}
    (f : Matrix (wordSpace Cc.D U) (wordSpace Cc.D U) ℂ) (hf : f ∈ mors Cc U U) :
    Matrix.trace f = Matrix.trace (ecut Cc.D) * Matrix.trace (omegaL K hK ω U U f) := by
  rw [omegaL_apply K hK ω hf]
  exact trace_eq_Phi K hK Q ω hcl he LC U (homOf hf)

/-- **Signed coordinates of the calculus of the words at the cut** (Theorem 13.32(a)), with the trace field from the
closures of the letters: the coordinates of a word are the products of the coordinates of its letters, in which the
parities of the letters are diagonal; the reading of a map of the calculus is its fibre in these coordinates. -/
def ncSignedCoordsL (hcl : ClosedScalars Cc) (he : Cc.D.e ≠ 0) (LC : LetterClosures Q) :
    CutSignedCoords (ncCalc K hK) where
  S U := wordOf (letterS K hK ω) U
  par U := wordPar K hK ω U
  split U V := (wordCoords K hK ω).appendEquiv U V
  par_split U V s := wordPar_append K hK ω U V s
  split_assoc := wordAppend_assoc K hK ω
  split_unitL := wordAppend_unitL K hK ω
  split_unitR := wordAppend_unitR K hK ω
  ω U V := omegaL K hK ω U V
  faithful f hf h0 := omega_faithful K hK ω f hf h0
  even f hf := omega_even K hK ω f hf
  comp f g hf hg := omega_comp K hK ω f g hf hg
  id U := omega_id K hK ω U
  adj f hf := omega_adj K hK ω f hf
  prod f g hf hg := omega_prod K hK ω f g hf hg
  cross U V := omega_cross K hK ω U V
  cutTrace_ne := trace_ecut_ne_zero he
  trace f hf := omega_traceL K hK Q ω hcl he LC f hf

/-- The coordinates of the empty word are a point. -/
theorem ncSignedCoordsL_S_nil (hcl : ClosedScalars Cc) (he : Cc.D.e ≠ 0) (LC : LetterClosures Q) :
    (ncSignedCoordsL K hK Q ω hcl he LC).S [] = Unit := rfl

/-! ### Transfer through the isometries of the generation -/

section Gen

universe u

variable {Λ : Type u} {Lf : List Λ → Type} [∀ W, Fintype (Lf W)] [∀ W, DecidableEq (Lf W)]
  {pm : ∀ {U U' V V' : List Λ}, Matrix (Lf U') (Lf U) ℂ → Matrix (Lf V') (Lf V) ℂ →
    Matrix (Lf (U' ++ V')) (Lf (U ++ V)) ℂ} {KB : CutCalc (wordListFrame Lf pm)}
  {K hK} (G : GenIsometries K hK KB)

theorem GenIsometries.omB_traceL (hcl : ClosedScalars Cc) (he : Cc.D.e ≠ 0) (LC : LetterClosures Q) {W : List Λ}
    (f : Matrix (Lf W) (Lf W) ℂ) (hf : f ∈ KB.maps W W) :
    Matrix.trace f = KB.cutTrace * Matrix.trace (G.omB ω W W f) := by
  have h1 : Matrix.trace f = Matrix.trace (G.E W * f * (G.E W)ᴴ) := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, G.iso, (G.absorb f hf).1]
  have h2 : Matrix.trace (omegaL K hK ω (flatW G.t W) (flatW G.t W) (G.E W * f * (G.E W)ᴴ)) =
      Matrix.trace (G.omB ω W W f) := by
    rw [G.omB_apply, Matrix.trace_mul_comm, ← Matrix.mul_assoc, G.Vk_proj, G.QP_mul_omega ω hf]
  rw [h1, omega_traceL K hK Q ω hcl he LC _ (G.mem f hf), h2, G.cutTrace]

/-- **Signed coordinates of `KB` read through the generation isometries** (the proof of Lemma 15.72, *the calculus
of the lifts*), with the trace field from the closures of the letters: the coordinates of a word are the products of
the coordinates of the ranges of its letters, and the reading of a map is `V_{W'}^* ω(E_{W'} f E_W^*) V_W`. -/
def GenIsometries.transferCoordsL (hcl : ClosedScalars Cc) (he : Cc.D.e ≠ 0) (LC : LetterClosures Q) :
    CutSignedCoords KB where
  S W := bigWord (G.SB ω) W
  par W := G.bigPar ω W
  split W W' := bigAppend (G.SB ω) W W'
  par_split W W' s := G.bigPar_append ω W W' s
  split_assoc := bigAppend_assoc (G.SB ω)
  split_unitL := bigAppend_unitL (G.SB ω)
  split_unitR := bigAppend_unitR (G.SB ω)
  ω W W' := G.omB ω W W'
  faithful f hf h0 := G.omB_faithful ω f hf h0
  even f hf := G.omB_even ω f hf
  comp f g hf hg := G.omB_comp ω f g hf hg
  id W := G.omB_id ω W
  adj f hf := G.omB_adj ω f hf
  prod f g hf hg := G.omB_prod ω f g hf hg
  cross W W' := G.omB_cross ω W W'
  cutTrace_ne := by rw [G.cutTrace]; exact trace_ecut_ne_zero he
  trace f hf := G.omB_traceL Q ω hcl he LC f hf

/-- **The splittings of the coordinates are associative** on a word of three equal letters. -/
theorem GenIsometries.transferCoordsL_split_assoc (hcl : ClosedScalars Cc) (he : Cc.D.e ≠ 0) (LC : LetterClosures Q)
    (B : Λ) (s : (G.transferCoordsL Q ω hcl he LC).S (([B] ++ [B]) ++ [B])) :
    (((G.transferCoordsL Q ω hcl he LC).split [B] ([B] ++ [B]) s).1,
        (G.transferCoordsL Q ω hcl he LC).split [B] [B]
          ((G.transferCoordsL Q ω hcl he LC).split [B] ([B] ++ [B]) s).2) =
      (((G.transferCoordsL Q ω hcl he LC).split [B] [B]
          ((G.transferCoordsL Q ω hcl he LC).split ([B] ++ [B]) [B] s).1).1,
        (((G.transferCoordsL Q ω hcl he LC).split [B] [B]
          ((G.transferCoordsL Q ω hcl he LC).split ([B] ++ [B]) [B] s).1).2,
          ((G.transferCoordsL Q ω hcl he LC).split ([B] ++ [B]) [B] s).2)) := rfl

/-- The splitting with the empty word on the left. -/
theorem GenIsometries.transferCoordsL_split_nil_left (hcl : ClosedScalars Cc) (he : Cc.D.e ≠ 0)
    (LC : LetterClosures Q) (W : List Λ) (s : (G.transferCoordsL Q ω hcl he LC).S ([] ++ W)) :
    ((G.transferCoordsL Q ω hcl he LC).split [] W s).2 = s := rfl

/-- The splitting with the empty word on the right of a letter. -/
theorem GenIsometries.transferCoordsL_split_nil_right (hcl : ClosedScalars Cc) (he : Cc.D.e ≠ 0)
    (LC : LetterClosures Q) (B : Λ) (s : (G.transferCoordsL Q ω hcl he LC).S ([B] ++ [])) :
    ((G.transferCoordsL Q ω hcl he LC).split [B] [] s).1 = s := rfl

/-- The coordinates of the empty word are a point. -/
theorem GenIsometries.transferCoordsL_S_nil (hcl : ClosedScalars Cc) (he : Cc.D.e ≠ 0) (LC : LetterClosures Q) :
    (G.transferCoordsL Q ω hcl he LC).S [] = Unit := rfl

end Gen

end SymPlGH.Paper.Section15Steps.SignedCoordsAt
