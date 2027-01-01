module

public import SymPlGH.Decision.Compile.Bal.OddCol.FlatTab
public import SymPlGH.Decision.Compile.Bal.BalCat
public import SymPlGH.Decision.Compile.Bal.BalSharp
public import SymPlGH.Evaluation.Odd.Record.LineBends

@[expose] public section

attribute [local simp] Function.swap

/-!
# Flat columns of vectors of the balanced word category

Section 43. A vector of the iterated balanced product of a word of the balanced word category of
numbered letters (`BalData`) has a flat column: its Kronecker coordinates in the letters of the word, numbered
row-major (`flatX`). Flat columns are fixed by the flat projections of their words, readings act on them as the maps
do (`read_flatX`), and the flat column of the balanced class `v ⋆ w` of two vectors is the balanced Kronecker
encoding of their flat columns (`flatX_balanced`).

* `colE`: the flat column of a vector on numbered coordinates;
* `mat_tensorHom_balancedVec`: a tensor product of maps of bimodules acts factorwise on balanced classes.
-/

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory Matrix
open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Diagram SymPlGH.Decision.Spaces
open SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat
open SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

/-! ### Flat columns -/

section Col

variable {β γ : Type*} [Fintype β] [Fintype γ] [DecidableEq β] [DecidableEq γ]

/-- **The flat column of a vector** on numbered coordinates. -/
def colE {n : ℕ} (e : β ≃ Fin n) (v : β → ℂ) : FM := fun i j =>
  if h : i < n ∧ j = 0 then v (e.symm ⟨i, h.1⟩) else 0

/-- The column of a vector is boxed to size `n × 1`. -/
theorem boxed_colE {n : ℕ} (e : β ≃ Fin n) (v : β → ℂ) : Boxed n 1 (colE e v) := fun i j h => by
  simp only [colE]
  split_ifs with h'
  · exact absurd ⟨h'.1, by omega⟩ h
  · rfl

/-- Inside its box, the flat column of `v` at `i` is the entry of `v` at the coordinate numbered
    `i`. -/
theorem colE_apply {n : ℕ} (e : β ≃ Fin n) (v : β → ℂ) {i : ℕ} (hi : i < n) :
    colE e v i 0 = v (e.symm ⟨i, hi⟩) := by
  simp [colE, hi]

/-- Taking columns of vectors is additive. -/
theorem colE_add {n : ℕ} (e : β ≃ Fin n) (v w : β → ℂ) : colE e (v + w) = colE e v + colE e w := by
  funext i j
  simp only [colE, Pi.add_apply]
  split_ifs <;> simp

/-- Taking columns of vectors commutes with scalars. -/
theorem colE_smul {n : ℕ} (e : β ≃ Fin n) (a : ℂ) (v : β → ℂ) : colE e (a • v) = a • colE e v := by
  funext i j
  simp only [colE, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

/-- The column of the zero vector is zero. -/
theorem colE_zero {n : ℕ} (e : β ≃ Fin n) : colE e (0 : β → ℂ) = 0 := by
  funext i j
  simp [colE]

/-- Taking columns of vectors commutes with finite sums. -/
theorem colE_sum {ι : Type*} (s : Finset ι) {n : ℕ} (e : β ≃ Fin n) (v : ι → β → ℂ) :
    colE e (∑ t ∈ s, v t) = ∑ t ∈ s, colE e (v t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [colE_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, colE_add, ih]

/-- A flat matrix of a matrix on numbered coordinates acts on flat columns as the matrix on vectors. -/
theorem fmul_matE_colE {r n : ℕ} (eY : γ ≃ Fin r) (eX : β ≃ Fin n) (M : Matrix γ β ℂ) (v : β → ℂ) :
    fmul r n 1 (matE eY eX M) (colE eX v) = colE eY (M *ᵥ v) := by
  refine Boxed.ext (boxed_fmul _ _ _ _ _) (boxed_colE _ _) fun i hi j hj => ?_
  obtain rfl : j = 0 := by omega
  rw [colE_apply _ _ hi, fmul, ite_eq_left ⟨hi, hj⟩, Matrix.mulVec, dotProduct, sum_e eX]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.1 hk
  rw [dite_eq_left hk', matE_apply _ _ _ _ _ hi hk', colE_apply _ _ hk']

/-- **Kronecker products of flat columns** for a row-major numbering of the pairs. -/
theorem fkron_colE {β' : Type*} [Fintype β'] [DecidableEq β'] {r r' R : ℕ} (e : β ≃ Fin r) (e' : β' ≃ Fin r')
    (E : β × β' ≃ Fin R) (hE : ∀ y y', (E (y, y') : ℕ) = e' y' + r' * e y) (hR : R = r * r') (v : β → ℂ)
    (w : β' → ℂ) : fkron r 1 r' 1 (colE e v) (colE e' w) = colE E (fun p => v p.1 * w p.2) := by
  subst hR
  refine Boxed.ext (boxed_fkron _ _ _ _ _ _) (boxed_colE _ _) fun i hi j hj => ?_
  obtain rfl : j = 0 := by omega
  have hr' : 0 < r' := Nat.pos_of_ne_zero fun h => by simp [h] at hi
  rw [colE_apply _ _ hi, fkron, ite_eq_left ⟨hi, hj⟩, Nat.zero_div, Nat.zero_mod,
    colE_apply _ _ (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hi)), colE_apply _ _ (Nat.mod_lt _ hr')]
  have k : E.symm ⟨i, hi⟩ = (e.symm ⟨i / r', Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hi)⟩,
      e'.symm ⟨i % r', Nat.mod_lt _ hr'⟩) := by
    rw [Equiv.symm_apply_eq]
    apply Fin.ext
    rw [hE]
    simp only [Equiv.apply_symm_apply]
    exact (Nat.mod_add_div i r').symm
  rw [k]

end Col

/-! ### Balanced classes -/

section Balanced

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- **A tensor product of maps of bimodules acts factorwise on balanced classes**: `(f ⊗ g)[v ⊗ w] = [f v ⊗ g w]`. -/
theorem mat_tensorHom_balancedVec {M M' N N' : BimCat F} (f : M ⟶ M') (g : N ⟶ N') (v : M.bim.ι → ℂ)
    (w : N.bim.ι → ℂ) : mat (f ⊗ₘ g) *ᵥ balancedVec v w = balancedVec (mat f *ᵥ v) (mat g *ᵥ w) := by
  show ((bc M' N').Eᴴ * (mat f ⊗ₖ mat g) * (bc M N).E) *ᵥ ((bc M N).Eᴴ *ᵥ fun p => v p.1 * w p.2) =
    (bc M' N').Eᴴ *ᵥ fun p => (mat f *ᵥ v) p.1 * (mat g *ᵥ w) p.2
  have h1 : (bc M' N').Eᴴ * (mat f ⊗ₖ mat g) * (bc M N).E * (bc M N).Eᴴ = (bc M' N').Eᴴ * (mat f ⊗ₖ mat g) := by
    rw [Matrix.mul_assoc ((bc M' N').Eᴴ * (mat f ⊗ₖ mat g)) (bc M N).E (bc M N).Eᴴ, (bc M N).range,
      Matrix.mul_assoc, ← RefBimodule.balancing_tensor_comm F.toSeparability f g, ← Matrix.mul_assoc,
      (bc M' N').adj_balancing]
  rw [Matrix.mulVec_mulVec, h1, ← Matrix.mulVec_mulVec, kronecker_mulVec_prod]

end Balanced

/-! ### Flat columns of the balanced word category -/

section Flat

variable (Db : BalData)

/-- **The flat column of a vector** of the iterated balanced product of a word: its Kronecker coordinates in the
letters, numbered row-major. -/
def flatX (X : BalObj Db.A) (v : X.bo.bim.ι → ℂ) : FM := colE (Db.bnum X.word) (BalObj.bQ X *ᵥ v)

/-- The flat vector of a vector on a balanced object is boxed at the size of the object by one. -/
theorem boxed_flatX (X : BalObj Db.A) (v : X.bo.bim.ι → ℂ) :
    Boxed (Db.flatCat.osz X) 1 (flatX Db X v) := boxed_colE _ _

/-- **Readings act on flat columns as the maps act on vectors.** -/
theorem read_flatX {X Y : BalObj Db.A} (f : X ⟶ Y) (v : X.bo.bim.ι → ℂ) :
    fmul (Db.flatCat.osz Y) (Db.flatCat.osz X) 1 (Db.flatCat.read f) (flatX Db X v) =
      flatX Db Y (mat (BalObj.hom f) *ᵥ v) := by
  show fmul (szL Db.dimU (wflatU Y.word)) (szL Db.dimU (wflatU X.word)) 1
    (matE (Db.bnum Y.word) (Db.bnum X.word) (BalObj.bflat f)) (colE (Db.bnum X.word) (BalObj.bQ X *ᵥ v)) = _
  rw [fmul_matE_colE]
  unfold flatX BalObj.bflat
  congr 1
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, BalObj.bQ_iso, Matrix.mul_one,
    ← Matrix.mulVec_mulVec]

/-- **Flat columns are fixed by the flat projections of their words.** -/
theorem fProgram_flatX (X : BalObj Db.A) (v : X.bo.bim.ι → ℂ) :
    fmul (Db.flatCat.osz X) (Db.flatCat.osz X) 1 (Db.flatCat.fP (Db.flatCat.ol X)) (flatX Db X v) =
      flatX Db X v := by
  have h := read_flatX Db (𝟙 X) v
  rw [Db.flatCat.read_id] at h
  rw [h]
  show flatX Db X (mat (𝟙 X.bo) *ᵥ v) = _
  rw [mat_id, Matrix.one_mulVec]

/-- The flat vector commutes with scalar multiplication. -/
theorem flatX_smul (X : BalObj Db.A) (a : ℂ) (v : X.bo.bim.ι → ℂ) :
    flatX Db X (a • v) = a • flatX Db X v := by
  unfold flatX
  rw [Matrix.mulVec_smul, colE_smul]

/-- The flat vector commutes with finite sums. -/
theorem flatX_sum {ι : Type*} (s : Finset ι) (X : BalObj Db.A) (v : ι → X.bo.bim.ι → ℂ) :
    flatX Db X (∑ t ∈ s, v t) = ∑ t ∈ s, flatX Db X (v t) := by
  unfold flatX
  rw [Matrix.mulVec_sum, colE_sum]

/-- **The flat column of a balanced class is the balanced Kronecker encoding of the flat columns** (Section 43:
`a ⋆ b = P_{XY} (a ⊗ b)`). -/
theorem flatX_balanced (X Y : BalObj Db.A) (v : X.bo.bim.ι → ℂ) (w : Y.bo.bim.ι → ℂ) :
    flatX Db (X ⊗ Y) (balancedVec v w) = tensorEnc Db.flatCat X Y 1 1 (flatX Db X v) (flatX Db Y w) := by
  unfold tensorEnc
  have hk := fkron_colE (Db.bnum X.word) (Db.bnum Y.word) (Db.bnum (X.word.tensor Y.word))
    (fun _ _ => rfl) (szL_append _ _) (BalObj.bQ X *ᵥ v) (BalObj.bQ Y *ᵥ w)
  have hP : Db.flatCat.fP (Db.flatCat.ol (X ⊗ Y)) = matE (Db.bnum (X.word.tensor Y.word))
      (Db.bnum (X.word.tensor Y.word)) (BalObj.bP Db.A (X.word.tensor Y.word)) := (Db.matE_bP _).symm
  unfold flatX at *
  rw [hP]
  change _ = fmul (szL Db.dimU (wflatU (X.word.tensor Y.word))) (szL Db.dimU (wflatU (X.word.tensor Y.word)))
    1 _ (fkron (szL Db.dimU (wflatU X.word)) 1 (szL Db.dimU (wflatU Y.word)) 1 _ _)
  rw [hk, fmul_matE_colE]
  congr 1
  rw [← BalObj.bQ_range, ← Matrix.mulVec_mulVec]
  congr 1
  show (bc X.bo Y.bo).Eᴴ *ᵥ _ = ((BalObj.bQ X ⊗ₖ BalObj.bQ Y) * (bc X.bo Y.bo).E)ᴴ *ᵥ _
  rw [conjTranspose_mul, conjTranspose_kronecker, ← Matrix.mulVec_mulVec, kronecker_mulVec_prod,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, BalObj.bQ_iso, BalObj.bQ_iso, Matrix.one_mulVec,
    Matrix.one_mulVec]

/-- **The flat column of the unit of the reference** is the flat unit `η̂`. -/
theorem flatX_unit : flatX Db (𝟙_ (BalObj Db.A)) (unitVec Db.F) = etaV Db.F := by
  have hs : szL Db.dimU (wflatU .empty) = Db.F.k := by simp [szL]
  have hQ : BalObj.bQ (𝟙_ (BalObj Db.A)) *ᵥ unitVec Db.F = unitVec Db.F := by
    show (1 : Matrix (Fin Db.F.k) (Fin Db.F.k) ℂ) *ᵥ unitVec Db.F = unitVec Db.F
    exact Matrix.one_mulVec _
  funext i j
  unfold flatX colE etaV
  rw [hQ]
  by_cases h : i < Db.F.k ∧ j = 0
  · rw [dite_eq_left ⟨hs ▸ h.1, h.2⟩, dite_eq_left h]
    rfl
  · rw [dite_eq_right (fun h' => h ⟨hs ▸ h'.1, h'.2⟩), dite_eq_right h]

end Flat

/-! ### Carrier words in balanced data -/

section Carriers

universe u v

variable (Db : BalData) {Cw : Type u} [Category.{v} Cw] [MonoidalCategory Cw] [Preadditive Cw] [Linear ℂ Cw]
  [MonoidalPreadditive Cw] [MonoidalLinear ℂ Cw] {dw : MonoidalDagger Cw} {act : ActualClass dw}
  (D : ChainData dw act) (Gw : BimFunctor dw Db.F)

/-- The unit of the empty realized word. -/
def wordUnit : (Gw.obj (D.wordObj [])).bim.ι → ℂ := mat Gw.ε.hom *ᵥ unitVec Db.F

/-- **The carriers among the letters of balanced data** (Theorem 44.2, the carriers `V`, `Vᵛ`): the
letters `gC b` of the
data, unitarily identified with the realized letters of a chain datum. -/
structure CarrierLetters where
  /-- The letters of the carriers. -/
  gC : Bool → ℕ
  /-- The identifications with the realized letters. -/
  ι : ∀ b, Db.A (gC b) ≅ Gw.obj (D.letter b)
  ι_unitary : ∀ b, adj (ι b).hom = (ι b).inv

namespace CarrierLetters

variable {Db D Gw} (L : CarrierLetters Db D Gw)

/-- The codes of the letters of a carrier word. -/
def codes (T : List Bool) : List ℕ := T.map fun b => L.gC b + 1

/-- **The object of a carrier word** in the balanced word category: the right-nested word of its codes. -/
abbrev bw (T : List Bool) : BalObj Db.A := ⟨canonW (L.codes T)⟩

/-- **The identification of a realized carrier word with the iterated balanced product of its letters**: the
tensorators of the realization, the identifications of the letters and the right unitor of the last letter. -/
def tau : ∀ T : List Bool, Gw.obj (D.wordObj T) ≅ (L.bw T).bo
  | [] => Gw.ε.symm
  | [b] => (Gw.μ (D.letter b) (D.wordObj [])).symm ≪≫ tensorIso (L.ι b).symm Gw.ε.symm ≪≫ ρ_ (Db.A (L.gC b))
  | b :: b' :: T => (Gw.μ (D.letter b) (D.wordObj (b' :: T))).symm ≪≫ tensorIso (L.ι b).symm (tau (b' :: T))

/-- The adjoint of the inverse of the identification `ι b` is the identification itself. -/
theorem adj_ι_inv (b : Bool) : adj (L.ι b).inv = (L.ι b).hom := by
  rw [← L.ι_unitary, adj_adj_host]

/-- **The identifications of the carrier words are unitary.** -/
theorem tau_unitary : ∀ T : List Bool, adj (L.tau T).hom = (L.tau T).inv
  | [] => by
    show adj Gw.ε.inv = Gw.ε.hom
    rw [← Gw.ε_unitary, adj_adj_host]
  | [b] => by
    have h3 : adj (Gw.μ (D.letter b) (𝟙_ Cw)).inv = (Gw.μ (D.letter b) (𝟙_ Cw)).hom := by
      rw [← Gw.μ_unitary, adj_adj_host]
    have h2 : adj Gw.ε.inv = Gw.ε.hom := by rw [← Gw.ε_unitary, adj_adj_host]
    have hρ : adj (ρ_ (Db.A (L.gC b))).hom = (ρ_ (Db.A (L.gC b))).inv := rfl
    show adj ((Gw.μ _ _).inv ≫ ((L.ι b).inv ⊗ₘ Gw.ε.inv) ≫ (ρ_ (Db.A (L.gC b))).hom) =
      ((ρ_ (Db.A (L.gC b))).inv ≫ ((L.ι b).hom ⊗ₘ Gw.ε.hom)) ≫ (Gw.μ _ _).hom
    rw [adj_comp_bim', adj_comp_bim', adj_tensorHom_bim, L.adj_ι_inv, h2, h3, hρ]
  | b :: b' :: T => by
    have h3 : adj (Gw.μ (D.letter b) (D.wordObj (b' :: T))).inv = (Gw.μ (D.letter b) (D.wordObj (b' :: T))).hom := by
      rw [← Gw.μ_unitary, adj_adj_host]
    show adj ((Gw.μ _ _).inv ≫ ((L.ι b).inv ⊗ₘ (L.tau (b' :: T)).hom)) =
      ((L.ι b).hom ⊗ₘ (L.tau (b' :: T)).inv) ≫ (Gw.μ _ _).hom
    rw [adj_comp_bim', adj_tensorHom_bim, L.adj_ι_inv, tau_unitary (b' :: T), h3]

/-- The letter list of the balanced word of `T` is the opened code list of `T`. -/
theorem ol_bw (T : List Bool) : Db.flatCat.ol (L.bw T) = olc (L.codes T) := by
  show wflatU (canonW (L.codes T)) = olc (L.codes T)
  by_cases h : L.codes T = []
  · rw [h]; rfl
  · rw [wflatU_canonW _ h, olc, ite_eq_right h]

/-- The size of the balanced word of `T` is the size of the opened code list of `T`. -/
theorem osz_bw (T : List Bool) : Db.flatCat.osz (L.bw T) = szL Db.dimU (olc (L.codes T)) := by
  rw [FlatCat.osz, L.ol_bw]; rfl

/-- **The flat column of a vector of a realized carrier word**: its Kronecker coordinates in the letters of the
word, through the identification `tau`. -/
def flat (T : List Bool) (v : (Gw.obj (D.wordObj T)).bim.ι → ℂ) : FM := flatX Db (L.bw T) (mat (L.tau T).hom *ᵥ v)

/-- The flat column of a letter: the coordinates of its identification. -/
def letterFlat (b : Bool) (v : (Gw.obj (D.letter b)).bim.ι → ℂ) : FM :=
  flatX Db ⟨.letter (L.gC b)⟩ (mat (L.ι b).inv *ᵥ v)

/-- The flat vector on the word `T` is boxed at the size of its opened code list by one. -/
theorem boxed_flat (T : List Bool) (v : (Gw.obj (D.wordObj T)).bim.ι → ℂ) :
    Boxed (szL Db.dimU (olc (L.codes T))) 1 (L.flat T v) := by
  rw [← L.osz_bw]; exact boxed_flatX _ _ _

/-- The balancing projection fixes every flat vector on a word. -/
theorem fProgram_flat (T : List Bool) (v : (Gw.obj (D.wordObj T)).bim.ι → ℂ) :
    fmul (szL Db.dimU (olc (L.codes T))) (szL Db.dimU (olc (L.codes T))) 1 (Db.fP (olc (L.codes T)))
      (L.flat T v) = L.flat T v := by
  have h := fProgram_flatX Db (L.bw T) (mat (L.tau T).hom *ᵥ v)
  rw [L.osz_bw, L.ol_bw] at h
  exact h

/-- The flat vector on a word commutes with scalar multiplication. -/
theorem flat_smul (T : List Bool) (a : ℂ) (v : (Gw.obj (D.wordObj T)).bim.ι → ℂ) :
    L.flat T (a • v) = a • L.flat T v := by
  unfold flat; rw [Matrix.mulVec_smul, flatX_smul]

/-- The flat vector on a word commutes with finite sums. -/
theorem flat_sum {ι' : Type*} (s : Finset ι') (T : List Bool) (v : ι' → (Gw.obj (D.wordObj T)).bim.ι → ℂ) :
    L.flat T (∑ t ∈ s, v t) = ∑ t ∈ s, L.flat T (v t) := by
  unfold flat; rw [Matrix.mulVec_sum, flatX_sum]

/-- The flat vector of zero is zero. -/
theorem flat_zero (T : List Bool) : L.flat T 0 = 0 := by
  have h := L.flat_smul T 0 0
  rwa [zero_smul, zero_smul] at h

/-- The comparison of the empty word undoes the unit of the realization on vectors. -/
theorem tau_nil_mulVec (x : (𝟙_ (BimCat Db.F)).bim.ι → ℂ) : mat (L.tau []).hom *ᵥ (mat Gw.ε.hom *ᵥ x) = x := by
  show mat Gw.ε.inv *ᵥ (mat Gw.ε.hom *ᵥ x) = x
  rw [Matrix.mulVec_mulVec, ← mat_comp, Iso.hom_inv_id, mat_id, Matrix.one_mulVec]

/-- The comparison of a one-letter word sends the balanced vector with the unit to the identified
    letter vector. -/
theorem tau_single_mulVec (b : Bool) (u : (Gw.obj (D.letter b)).bim.ι → ℂ) :
    mat (L.tau [b]).hom *ᵥ (mat (Gw.μ (D.letter b) (D.wordObj [])).hom *ᵥ balancedVec u (wordUnit Db D Gw)) =
      mat (L.ι b).inv *ᵥ u := by
  have hρ : ∀ x : (Db.A (L.gC b)).bim.ι → ℂ, mat (ρ_ (Db.A (L.gC b))).hom *ᵥ balancedVec x (unitVec Db.F) = x := by
    intro x
    have h : mat (ρ_ (Db.A (L.gC b))).inv *ᵥ x = balancedVec x (unitVec Db.F) := mat_rightUnitor_inv_mulVec _ x
    rw [← h, Matrix.mulVec_mulVec, ← mat_comp, Iso.inv_hom_id, mat_id, Matrix.one_mulVec]
  have hε : mat Gw.ε.inv *ᵥ (mat Gw.ε.hom *ᵥ unitVec Db.F) = unitVec Db.F := by
    rw [Matrix.mulVec_mulVec, ← mat_comp, Iso.hom_inv_id, mat_id, Matrix.one_mulVec]
  show mat ((Gw.μ (D.letter b) (𝟙_ Cw)).inv ≫ ((L.ι b).inv ⊗ₘ Gw.ε.inv) ≫ (ρ_ (Db.A (L.gC b))).hom) *ᵥ
    (mat (Gw.μ (D.letter b) (𝟙_ Cw)).hom *ᵥ balancedVec u (mat Gw.ε.hom *ᵥ unitVec Db.F)) = _
  rw [Matrix.mulVec_mulVec, ← mat_comp, Iso.hom_inv_id_assoc, mat_comp, ← Matrix.mulVec_mulVec,
    mat_tensorHom_balancedVec, hε, hρ]

/-- The comparison of a longer word sends a balanced vector to the balanced vector of the
    identified letter vector and the compared rest. -/
theorem tau_cons_mulVec (b b' : Bool) (T : List Bool) (u : (Gw.obj (D.letter b)).bim.ι → ℂ)
    (w : (Gw.obj (D.wordObj (b' :: T))).bim.ι → ℂ) :
    mat (L.tau (b :: b' :: T)).hom *ᵥ (mat (Gw.μ (D.letter b) (D.wordObj (b' :: T))).hom *ᵥ balancedVec u w) =
      balancedVec (mat (L.ι b).inv *ᵥ u) (mat (L.tau (b' :: T)).hom *ᵥ w) := by
  show mat ((Gw.μ (D.letter b) (D.wordObj (b' :: T))).inv ≫ ((L.ι b).inv ⊗ₘ (L.tau (b' :: T)).hom)) *ᵥ
    (mat (Gw.μ (D.letter b) (D.wordObj (b' :: T))).hom *ᵥ balancedVec u w) = _
  rw [Matrix.mulVec_mulVec, ← mat_comp, Iso.hom_inv_id_assoc, mat_tensorHom_balancedVec]

/-- **The flat column of the unit** of the empty carrier word is the flat unit `η̂`. -/
theorem flat_nil_unit : L.flat [] (wordUnit Db D Gw) = etaV Db.F := by
  unfold flat wordUnit
  rw [L.tau_nil_mulVec]
  exact flatX_unit Db

/-- **The flat column of a balanced class on a carrier word of at least two letters** is the balanced product of
the flat columns of the first letter and of the rest. -/
theorem flat_cons (b b' : Bool) (T : List Bool) (u : (Gw.obj (D.letter b)).bim.ι → ℂ)
    (w : (Gw.obj (D.wordObj (b' :: T))).bim.ι → ℂ) :
    L.flat (b :: b' :: T) (mat (Gw.μ (D.letter b) (D.wordObj (b' :: T))).hom *ᵥ balancedVec u w) =
      starOn Db.flatCat [L.gC b + 1] (L.codes (b' :: T)) 1 1 (L.letterFlat b u) (L.flat (b' :: T) w) := by
  unfold flat
  rw [L.tau_cons_mulVec]
  have h := flatX_balanced Db ⟨.letter (L.gC b)⟩ (L.bw (b' :: T)) (mat (L.ι b).inv *ᵥ u)
    (mat (L.tau (b' :: T)).hom *ᵥ w)
  rw [tensorEnc_eq_starOn, L.ol_bw, olc, ite_eq_right (by simp [codes])] at h
  exact h

/-- **The flat column of a balanced class with the unit on a carrier letter** is the flat column of the letter. -/
theorem flat_single (b : Bool) (u : (Gw.obj (D.letter b)).bim.ι → ℂ) :
    L.flat [b] (mat (Gw.μ (D.letter b) (D.wordObj [])).hom *ᵥ balancedVec u (wordUnit Db D Gw)) =
      L.letterFlat b u := by
  unfold flat letterFlat
  rw [L.tau_single_mulVec]
  rfl

/-- **The map of the balanced word category of a map of carrier words**: the realized map through the
identifications. -/
def wordHom {T T' : List Bool} (f : D.wordObj T ⟶ D.wordObj T') : L.bw T ⟶ L.bw T' :=
  ((L.tau T).inv ≫ Gw.map f ≫ (L.tau T').hom : (L.bw T).bo ⟶ (L.bw T').bo)

/-- **The flat reading of a map of carrier words**. -/
def readMap {T T' : List Bool} (f : D.wordObj T ⟶ D.wordObj T') : FM := Db.flatCat.read (L.wordHom f)

/-- The flat matrix of a map between words is boxed at the sizes of their opened code lists. -/
theorem boxed_readMap {T T' : List Bool} (f : D.wordObj T ⟶ D.wordObj T') :
    Boxed (szL Db.dimU (olc (L.codes T'))) (szL Db.dimU (olc (L.codes T))) (L.readMap f) := by
  have h := Db.flatCat.boxed (L.wordHom f)
  rw [L.ol_bw, L.ol_bw] at h
  exact h

/-- **The flat reading of a map acts on flat columns as the realized map on vectors.** -/
theorem readMap_flat {T T' : List Bool} (f : D.wordObj T ⟶ D.wordObj T') (v : (Gw.obj (D.wordObj T)).bim.ι → ℂ) :
    fmul (szL Db.dimU (olc (L.codes T'))) (szL Db.dimU (olc (L.codes T))) 1 (L.readMap f) (L.flat T v) =
      L.flat T' (mat (Gw.map f) *ᵥ v) := by
  have h := read_flatX Db (L.wordHom f) (mat (L.tau T).hom *ᵥ v)
  simp only [L.osz_bw] at h
  refine h.trans ?_
  unfold flat
  congr 1
  change mat ((L.tau T).inv ≫ Gw.map f ≫ (L.tau T').hom) *ᵥ (mat (L.tau T).hom *ᵥ v) = _
  rw [Matrix.mulVec_mulVec v (mat ((L.tau T).inv ≫ Gw.map f ≫ (L.tau T').hom)), ← mat_comp,
    Iso.hom_inv_id_assoc, mat_comp, ← Matrix.mulVec_mulVec]

end CarrierLetters

end Carriers

end SymPlGH.Decision.Compile.Bal.OddCol
