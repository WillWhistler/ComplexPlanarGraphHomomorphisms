module

public import SymPlGH.Paper.Section14StepsPermutedPassage

/-!
# A family whose wires are permuted: the diagrams of the sets (Lemma 14.26(i))

The diagrams of the sets `X_1, …, X_m` of a family of label wires (Lemma 13.17) are built from the
products `μ_s` (the adjoints of the copying tensors) and the vectors `1` of the wires, their adjoints,
the exchanges of two factors of any kinds and the coherent exchanges of several factors (products of
exchanges), by composition and juxtaposition (`FamDiagram`). On the points `Σ s, X s` of the fused
code a diagram has two readings: `Φ` (`read`), in which the exchange is the passage of one wire
through another, and the reading in the sets (`setRead`), in which it is the exchange of two factors.
`D.relabelKinds π` reads every factor of the kind `s` as one of the kind `π(s)`.

* `Intertw`: `c' (M ⊗ 1) = (1 ⊗ M') c`, two matrices carried through two passages.
* `cable_read` (the displayed equation of the proof of Lemma 14.26(i)): the factors of a string
  passing `Y` one after the other carry `Φ(D)` to `Φ(D')`, `D'` the diagram `D` read from `π κ`.
* `listCable_read` (**Lemma 14.26(i)**): for a string of factors of the sorts `w` and a reorder `τ` of
  its slots with `w ∘ τ = π ∘ w` (the blocks of the wires `L_{π(s)}` brought into the order of the
  string), `P (Φ(D) ⊗ 1) = (1 ⊗ Φ(D^σ)) P` with `D^σ = ϖ D' ϖ⁻¹` (`sigmaConj`).
* `setRead_sigmaConj`: in the sets, `D^σ` is `D` with the basis vectors permuted by
  `u ↦ u^σ` (relabelKinds each point by `π`, then reorder the slots by `τ`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsPermuted

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Opened Equiv
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-! ### Two matrices carried through two passages -/

section Intertw

variable {Y U V U' V' S T : Type} [Fintype Y] [DecidableEq Y] [Fintype U] [DecidableEq U] [Fintype V]
  [DecidableEq V] [Fintype U'] [DecidableEq U'] [Fintype V'] [DecidableEq V'] [Fintype S] [DecidableEq S]
  [Fintype T] [DecidableEq T]

/-- **`M` before a passage is `M'` after it**: `c' (M ⊗ 1) = (1 ⊗ M') c`. -/
def Intertw (c : Matrix (Y × U) (U × Y) ℂ) (c' : Matrix (Y × V) (V × Y) ℂ) (M M' : Matrix V U ℂ) : Prop :=
  c' * (M ⊗ₖ (1 : Matrix Y Y ℂ)) = ((1 : Matrix Y Y ℂ) ⊗ₖ M') * c

theorem intertw_iff_block (c : Matrix (Y × U) (U × Y) ℂ) (c' : Matrix (Y × V) (V × Y) ℂ) (M M' : Matrix V U ℂ) :
    Intertw c c' M M' ↔ ∀ v u, ∑ w, M w u • passageBlock c' v w = ∑ w, M' v w • passageBlock c w u := by
  have l : ∀ y v u z, (c' * (M ⊗ₖ (1 : Matrix Y Y ℂ))) (y, v) (u, z) =
      (∑ w, M w u • passageBlock c' v w) y z := by
    intro y v u z
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_eq_single z]
    · simp [passageBlock, mul_comm]
    · intro z' _ hz; simp [Matrix.one_apply, hz]
    · simp
  have r : ∀ y v u z, (((1 : Matrix Y Y ℂ) ⊗ₖ M') * c) (y, v) (u, z) =
      (∑ w, M' v w • passageBlock c w u) y z := by
    intro y v u z
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single y, Matrix.sum_apply]
    · simp [passageBlock]
    · intro y' _ hy; simp [Matrix.one_apply, Ne.symm hy]
    · simp
  constructor
  · intro h v u
    ext y z
    rw [← l, ← r, h]
  · intro h
    ext ⟨y, v⟩ ⟨u, z⟩
    rw [l, r, h]

theorem Intertw.one (c : Matrix (Y × U) (U × Y) ℂ) : Intertw c c 1 1 := by
  unfold Intertw
  rw [Matrix.one_kronecker_one, Matrix.one_kronecker_one, Matrix.mul_one, Matrix.one_mul]

theorem Intertw.mul {c : Matrix (Y × U) (U × Y) ℂ} {d : Matrix (Y × V) (V × Y) ℂ}
    {e : Matrix (Y × T) (T × Y) ℂ} {M M' : Matrix T V ℂ} {N N' : Matrix V U ℂ}
    (first : Intertw d e M M') (second : Intertw c d N N') : Intertw c e (M * N) (M' * N') := by
  unfold Intertw at *
  rw [← Matrix.mul_one (1 : Matrix Y Y ℂ), Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul]
  rw [← Matrix.mul_assoc, first, Matrix.mul_assoc, second, ← Matrix.mul_assoc]

theorem Intertw.adjoint {c : Matrix (Y × U) (U × Y) ℂ} {c' : Matrix (Y × V) (V × Y) ℂ} {M M' : Matrix V U ℂ}
    (h : Intertw c c' M M') (hc : c * cᴴ = 1) (hc' : c'ᴴ * c' = 1) : Intertw c' c Mᴴ M'ᴴ := by
  have reflected : (Mᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * c'ᴴ = cᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ M'ᴴ) := by
    unfold Intertw at h
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
      using congrArg Matrix.conjTranspose h
  unfold Intertw
  calc c * (Mᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) = c * ((Mᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * c'ᴴ) * c' := by
        rw [Matrix.mul_assoc c, Matrix.mul_assoc (Mᴴ ⊗ₖ _), hc', Matrix.mul_one]
    _ = _ := by rw [reflected, ← Matrix.mul_assoc c, hc, Matrix.one_mul]

theorem Intertw.kronecker {cL : Matrix (Y × U) (U × Y) ℂ} {cL' : Matrix (Y × V) (V × Y) ℂ}
    {cR : Matrix (Y × S) (S × Y) ℂ} {cR' : Matrix (Y × T) (T × Y) ℂ}
    {M M' : Matrix V U ℂ} {N N' : Matrix T S ℂ}
    (left : Intertw cL cL' M M') (right : Intertw cR cR' N N') :
    Intertw (successiveCablePassage cL cR) (successiveCablePassage cL' cR') (M ⊗ₖ N) (M' ⊗ₖ N') := by
  rw [intertw_iff_block] at left right ⊢
  rintro ⟨v, t⟩ ⟨u, s⟩
  change (∑ w : V × T, (M w.1 u * N w.2 s) • (passageBlock cL' v w.1 * passageBlock cR' t w.2)) =
    ∑ w : U × S, (M' v w.1 * N' t w.2) • (passageBlock cL w.1 u * passageBlock cR w.2 s)
  rw [scalar_block_product (fun w : V => M w u) (fun w : T => N w s)
      (passageBlock cL' v) (passageBlock cR' t),
    scalar_block_product (fun w : U => M' v w) (fun w : S => N' t w)
      (fun w => passageBlock cL w u) (fun w => passageBlock cR w s),
    left v u, right t s]

theorem Intertw.reindex {c : Matrix (Y × U) (U × Y) ℂ} {c' : Matrix (Y × V) (V × Y) ℂ} {M M' : Matrix V U ℂ}
    (h : Intertw c c' M M') (a : U' ≃ U) (b : V' ≃ V) :
    Intertw (reindexMatrixPassage a c) (reindexMatrixPassage b c') (M.submatrix b a) (M'.submatrix b a) := by
  rw [intertw_iff_block] at h ⊢
  intro v u
  change (∑ k : V', M (b k) (a u) • passageBlock c' (b v) (b k)) =
    ∑ k : U', M' (b v) (a k) • passageBlock c (a k) (a u)
  calc _ = ∑ k : V, M k (a u) • passageBlock c' (b v) k := Fintype.sum_equiv b _ _ (fun _ => rfl)
    _ = ∑ k : U, M' (b v) k • passageBlock c k (a u) := h (b v) (a u)
    _ = _ := (Fintype.sum_equiv a _ _ (fun _ => rfl)).symm

variable {C : Type} [Fintype C] [DecidableEq C]

theorem Intertw.horizontal {a b c d : ℕ} (P : Matrix (Y × C) (C × Y) ℂ)
    {M M' : Matrix (Fin b → C) (Fin a → C) ℂ} {N N' : Matrix (Fin d → C) (Fin c → C) ℂ}
    (left : Intertw (orderedCablePassage P a) (orderedCablePassage P b) M M')
    (right : Intertw (orderedCablePassage P c) (orderedCablePassage P d) N N') :
    Intertw (orderedCablePassage P (a + c)) (orderedCablePassage P (b + d))
      (horizontalCableMatrix M N) (horizontalCableMatrix M' N') := by
  rw [orderedCablePassage_append P a c, orderedCablePassage_append P b d]
  exact (Intertw.kronecker left right).reindex (Fin.appendEquiv a c).symm (Fin.appendEquiv b d).symm

end Intertw

/-! ### The diagrams of the sets of a family -/

/-- **The diagrams of the sets of a family** of label wires indexed by `σ`, with `a` inputs and `b`
outputs: the products `μ_s` and the vectors `1_s` of the wires, the exchange of two factors, the coherent
exchange of several factors, composition, juxtaposition and adjoints (so the copying tensors are the
adjoints of the products). -/
inductive FamDiagram (σ : Type) : ℕ → ℕ → Type
  | identity (n : ℕ) : FamDiagram σ n n
  | mul (s : σ) : FamDiagram σ 2 1
  | unit (s : σ) : FamDiagram σ 0 1
  | exchange : FamDiagram σ 2 2
  | perm {m : ℕ} (τ : Perm (Fin (m + 2))) : FamDiagram σ (m + 2) (m + 2)
  | comp {a b c : ℕ} : FamDiagram σ a b → FamDiagram σ b c → FamDiagram σ a c
  | tensor {a b c d : ℕ} : FamDiagram σ a b → FamDiagram σ c d → FamDiagram σ (a + c) (b + d)
  | adjoint {a b : ℕ} : FamDiagram σ a b → FamDiagram σ b a

variable {σ : Type} [Fintype σ] [DecidableEq σ]

namespace FamDiagram

/-- **`D'`**: the diagram `D` with every factor of the kind `s` read as one of the kind `π(s)`. -/
def relabelKinds (π : σ → σ) : {a b : ℕ} → FamDiagram σ a b → FamDiagram σ a b
  | _, _, .identity n => .identity n
  | _, _, .mul s => .mul (π s)
  | _, _, .unit s => .unit (π s)
  | _, _, .exchange => .exchange
  | _, _, .perm τ => .perm τ
  | _, _, .comp f g => .comp (relabelKinds π f) (relabelKinds π g)
  | _, _, .tensor f g => .tensor (relabelKinds π f) (relabelKinds π g)
  | _, _, .adjoint f => .adjoint (relabelKinds π f)

/-- **`D^σ = ϖ D' ϖ⁻¹`**: the diagram `D` read from `π κ`, between the reorders `ϖ` of its two strings. -/
def sigmaConj (π : σ → σ) {m m' : ℕ} (τ : Perm (Fin (m + 2))) (τ' : Perm (Fin (m' + 2)))
    (D : FamDiagram σ (m + 2) (m' + 2)) : FamDiagram σ (m + 2) (m' + 2) :=
  .comp (.perm τ⁻¹) (.comp (relabelKinds π D) (.perm τ'))

end FamDiagram

variable (F : CodeFamily σ)

/-- The vector `1` of one factor, on the points of all the wires. -/
def onesOne : Matrix (Fin 1 → F.Pt) (Fin 0 → F.Pt) ℂ := Matrix.of fun _ _ => 1

/-- **The product `μ_s` of the wire `L_s`**, on the points of all the wires. -/
def sortMul (s : σ) : Matrix (Fin 1 → F.Pt) (Fin 2 → F.Pt) ℂ :=
  F.sortProjection (fun _ : Fin 1 => s) * (interleavedCableCopy (C := F.Pt) 1)ᴴ

/-- **The vector `1_s` of the wire `L_s`**, on the points of all the wires. -/
def sortUnit (s : σ) : Matrix (Fin 1 → F.Pt) (Fin 0 → F.Pt) ℂ :=
  F.sortProjection (fun _ : Fin 1 => s) * onesOne F

/-- **`Φ`**: a diagram of the sets, read with the passages of the wires through one another. -/
def famRead : {a b : ℕ} → FamDiagram σ a b → Matrix (Fin b → F.Pt) (Fin a → F.Pt) ℂ
  | _, _, .identity _ => 1
  | _, _, .mul s => sortMul F s
  | _, _, .unit s => sortUnit F s
  | _, _, .exchange => F.fR
  | _, _, .perm τ => F.fρ _ τ
  | _, _, .comp f g => famRead g * famRead f
  | _, _, .tensor f g => horizontalCableMatrix (famRead f) (famRead g)
  | _, _, .adjoint f => (famRead f)ᴴ

/-- The permutation of the factors of a string: `e_v ↦ e_{v ∘ τ⁻¹}`. -/
def slotPermMat {k : ℕ} (τ : Perm (Fin k)) : Matrix (Fin k → F.Pt) (Fin k → F.Pt) ℂ :=
  Matrix.of fun w v => if w = fun i => v (τ⁻¹ i) then 1 else 0

/-- **The reading in the sets**: the exchanges are exchanges of factors. -/
def setRead : {a b : ℕ} → FamDiagram σ a b → Matrix (Fin b → F.Pt) (Fin a → F.Pt) ℂ
  | _, _, .identity _ => 1
  | _, _, .mul s => sortMul F s
  | _, _, .unit s => sortUnit F s
  | _, _, .exchange => slotPermMat F (Equiv.swap (0 : Fin 2) 1)
  | _, _, .perm τ => slotPermMat F τ
  | _, _, .comp f g => setRead g * setRead f
  | _, _, .tensor f g => horizontalCableMatrix (setRead f) (setRead g)
  | _, _, .adjoint f => (setRead f)ᴴ

/-! ### The factors pass `Y` one after the other -/

variable {F} {π : Equiv.Perm σ} {Y : Type} [Fintype Y] [DecidableEq Y] (K : PermPasses F π Y)

namespace PermPasses

theorem cableW_unitary (k : ℕ) :
    (orderedCablePassage K.fpass k)ᴴ * orderedCablePassage K.fpass k = 1 ∧
      orderedCablePassage K.fpass k * (orderedCablePassage K.fpass k)ᴴ = 1 :=
  orderedCablePassage_unitary _ K.fpass_magic.unitary.1 K.fpass_magic.unitary.2 k

/-- The cable of any width moves the sectors by `π`. -/
theorem cableW_sector (k : ℕ) (w : Fin k → σ) :
    Intertw (orderedCablePassage K.fpass k) (orderedCablePassage K.fpass k) (F.sortProjection w)
      (F.sortProjection (fun i => π (w i))) := by
  unfold Intertw
  ext ⟨y, v⟩ ⟨u, z⟩
  simp only [Matrix.mul_apply, kronecker_apply, Matrix.one_apply, sortProjection, diagonal_apply,
    Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases h : orderedCablePassage K.fpass k (y, v) (u, z) = 0
  · simp [h]
  · have hs := K.cableBlocks_ne_zero v u y z h
    have e : (∀ i, (u i).1 = w i) ↔ (∀ i, (v i).1 = π (w i)) := by
      constructor
      · intro hw i; rw [hs i, hw]
      · intro hv i; have := hv i; rw [hs i] at this; exact π.injective this
    simp only [e]
    split_ifs <;> simp

theorem cable_onesOne :
    Intertw (orderedCablePassage K.fpass 0) (orderedCablePassage K.fpass 1) (onesOne F) (onesOne F) := by
  rw [intertw_iff_block]
  intro v u
  have hrow := cableBlocks_rowSum (fun _ : Fin 1 => K.fpass) (fun _ a => K.fpass_magic.rowSum a) v
  have hu : ∀ w : Fin 0 → F.Pt, w = u := fun w => funext fun i => i.elim0
  have h0 : passageBlock (orderedCablePassage K.fpass 0) u u = 1 := by
    ext y z; simp [passageBlock, orderedCablePassage, Matrix.one_apply]
  simp only [onesOne, Matrix.of_apply, one_smul]
  rw [Finset.sum_eq_single (s := (Finset.univ : Finset (Fin 0 → F.Pt))) u (fun w _ hw => absurd (hu w) hw)
    (fun h => absurd (Finset.mem_univ u) h), h0]
  exact hrow

theorem cable_sortMul (s : σ) :
    Intertw (orderedCablePassage K.fpass 2) (orderedCablePassage K.fpass 1) (sortMul F s) (sortMul F (π s)) :=
  Intertw.mul (K.cableW_sector 1 (fun _ => s)) K.fpass_magic.ordered_copy_squares.2

theorem cable_sortUnit (s : σ) :
    Intertw (orderedCablePassage K.fpass 0) (orderedCablePassage K.fpass 1) (sortUnit F s) (sortUnit F (π s)) :=
  Intertw.mul (K.cableW_sector 1 (fun _ => s)) K.cable_onesOne

/-- **The displayed equation of the proof of Lemma 14.26(i)**: the factors of a string passing `Y` one
after the other, each by its `f_s`, carry `Φ(D)` to `Φ(D')`, `D'` the diagram `D` read from `π κ`. -/
theorem cable_read : ∀ {a b : ℕ} (D : FamDiagram σ a b),
    Intertw (orderedCablePassage K.fpass a) (orderedCablePassage K.fpass b) (famRead F D)
      (famRead F (D.relabelKinds π))
  | _, _, .identity n => Intertw.one _
  | _, _, .mul s => K.cable_sortMul s
  | _, _, .unit s => K.cable_sortUnit s
  | _, _, .exchange => K.fpass_braid.ordered_exchange_square
  | _, _, .perm τ => K.cable_exchange _ τ
  | _, _, .comp f g => Intertw.mul (cable_read g) (cable_read f)
  | _, _, .tensor f g => Intertw.horizontal K.fpass (cable_read f) (cable_read g)
  | _, _, .adjoint f => Intertw.adjoint (cable_read f) (K.cableW_unitary _).2 (K.cableW_unitary _).1

/-- **Lemma 14.26(i)**: let a string of factors pass `Y` one after the other and its blocks be brought
back into order by the reorders `ϖ = ρ_τ`, `ρ_{τ'}` of its two strings. Then
`P (Φ(D) ⊗ 1) = (1 ⊗ Φ(D^σ)) P` for every diagram `D` between the strings. -/
theorem listCable_read {m m' : ℕ} (τ : Perm (Fin (m + 2))) (τ' : Perm (Fin (m' + 2)))
    (D : FamDiagram σ (m + 2) (m' + 2)) :
    (((1 : Matrix Y Y ℂ) ⊗ₖ F.fρ m' τ') * K.cable m') * (famRead F D ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ famRead F (D.sigmaConj π τ τ')) * (((1 : Matrix Y Y ℂ) ⊗ₖ F.fρ m τ) * K.cable m) := by
  have h : K.cable m' * (famRead F D ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ famRead F (D.relabelKinds π)) * K.cable m := K.cable_read D
  have hρ : F.fρ m τ⁻¹ * F.fρ m τ = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  simp only [FamDiagram.sigmaConj, famRead]
  rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul,
    ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_assoc _ (F.fρ m τ⁻¹), hρ,
    Matrix.mul_one]

/-- **Lemma 14.26(i) for the list wire**: with the reorder `τ` of the slots of the list wire (the blocks
of the wires `L_{π(s)}` brought into the order of the list wire), `P_{ΛY} (Φ(D) ⊗ 1) = (1 ⊗ Φ(D^σ)) P_{ΛY}`
for every diagram `D` between tensor powers of the list wire, here a diagram from the list wire to
itself. -/
theorem listCable_famRead {n : ℕ} (sort : Fin (n + 2) → σ) (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s))
    (eX : ∀ s, F.X s ≃ F.X (π s)) (D : FamDiagram σ (n + 2) (n + 2)) :
    K.listCable n (tau sort full eX) * (famRead F D ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ famRead F (D.sigmaConj π (tau sort full eX) (tau sort full eX))) *
        K.listCable n (tau sort full eX) :=
  K.listCable_read _ _ D

end PermPasses

/-! ### `D^σ` in the sets -/

section Sets

variable (eX : ∀ s, F.X s ≃ F.X (π s))

/-- **The permutation acts on the points**: the label `a` of `L_s` is the label `eX s a` of `L_{π(s)}`. -/
def ptPerm : F.Pt ≃ F.Pt := Equiv.sigmaCongr π eX

theorem ptPerm_fst (c : F.Pt) : (ptPerm eX c).1 = π c.1 := rfl

theorem ptPerm_symm_fst (c : F.Pt) : ((ptPerm eX).symm c).1 = π⁻¹ c.1 := by
  have h := congrArg Sigma.fst ((ptPerm eX).apply_symm_apply c)
  rw [ptPerm_fst] at h
  rw [← h]
  simp

/-- The points of a string read back through the permutation of the points. -/
def backEquiv (k : ℕ) : (Fin k → F.Pt) ≃ (Fin k → F.Pt) :=
  Equiv.arrowCongr (Equiv.refl (Fin k)) (ptPerm eX).symm

/-- The points of a string read back through the permutation of the points. -/
def back (k : ℕ) (w : Fin k → F.Pt) : Fin k → F.Pt := backEquiv eX k w

theorem back_apply (k : ℕ) (w : Fin k → F.Pt) (i : Fin k) : back eX k w i = (ptPerm eX).symm (w i) := rfl

theorem back_injective (k : ℕ) : Function.Injective (back eX k) := by
  intro w v h
  funext i
  have := congrFun h i
  rw [back_apply, back_apply] at this
  exact (ptPerm eX).symm.injective this

theorem back_append {a c : ℕ} (x : Fin a → F.Pt) (y : Fin c → F.Pt) :
    back eX (a + c) (Fin.append x y) = Fin.append (back eX a x) (back eX c y) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [back_apply]

theorem horizontal_submatrix_back {a b c d : ℕ} (M : Matrix (Fin b → F.Pt) (Fin a → F.Pt) ℂ)
    (N : Matrix (Fin d → F.Pt) (Fin c → F.Pt) ℂ) :
    horizontalCableMatrix (M.submatrix (back eX b) (back eX a)) (N.submatrix (back eX d) (back eX c)) =
      (horizontalCableMatrix M N).submatrix (back eX (b + d)) (back eX (a + c)) := by
  ext w v
  obtain ⟨⟨w₁, w₂⟩, rfl⟩ := (Fin.appendEquiv b d).surjective w
  obtain ⟨⟨v₁, v₂⟩, rfl⟩ := (Fin.appendEquiv a c).surjective v
  have hw : back eX (b + d) (Fin.appendEquiv b d (w₁, w₂)) = Fin.appendEquiv b d (back eX b w₁, back eX d w₂) :=
    back_append eX w₁ w₂
  have hv : back eX (a + c) (Fin.appendEquiv a c (v₁, v₂)) = Fin.appendEquiv a c (back eX a v₁, back eX c v₂) :=
    back_append eX v₁ v₂
  simp only [horizontalCableMatrix, Matrix.submatrix_apply, hw, hv, Equiv.symm_apply_apply, kronecker_apply]

theorem sortMul_back (s : σ) :
    sortMul F (π s) = (sortMul F s).submatrix (back eX 1) (back eX 2) := by
  ext w v
  simp only [sortMul, Matrix.submatrix_apply, Matrix.mul_apply, sortProjection, diagonal_apply,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, conjTranspose_apply,
    interleavedCableCopy_apply]
  have hrow : ∀ x : Fin 1 → F.Pt, (back eX 2 v = Core.interleavedCableCopyRow 1 (back eX 1 x)) ↔
      (v = Core.interleavedCableCopyRow 1 x) := by
    intro x
    constructor
    · intro h; funext i; have := congrFun h i
      simp only [back_apply, Core.interleavedCableCopyRow] at this ⊢
      exact (ptPerm eX).symm.injective this
    · intro h; subst h; rfl
  have hs : (∀ i, ((back eX 1 w) i).1 = s) ↔ (∀ i, (w i).1 = π s) := by
    simp only [back_apply, ptPerm_symm_fst]
    constructor
    · intro h i; have := h i; rw [← this]; simp
    · intro h i; rw [h i]; simp
  simp only [hrow w, hs]

theorem sortUnit_back (s : σ) :
    sortUnit F (π s) = (sortUnit F s).submatrix (back eX 1) (back eX 0) := by
  ext w v
  simp only [sortUnit, onesOne, Matrix.submatrix_apply, Matrix.mul_apply, sortProjection, diagonal_apply,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Matrix.of_apply]
  have hs : (∀ i, ((back eX 1 w) i).1 = s) ↔ (∀ i, (w i).1 = π s) := by
    simp only [back_apply, ptPerm_symm_fst]
    constructor
    · intro h i; have := h i; rw [← this]; simp
    · intro h i; rw [h i]; simp
  simp only [hs]

theorem slotPermMat_back {k : ℕ} (τ : Perm (Fin k)) :
    slotPermMat F τ = (slotPermMat F τ).submatrix (back eX k) (back eX k) := by
  ext w v
  simp only [slotPermMat, Matrix.submatrix_apply, Matrix.of_apply]
  congr 1
  apply propext
  constructor
  · intro h; subst h; rfl
  · intro h; funext i; have := congrFun h i
    rw [back_apply, back_apply] at this
    exact (ptPerm eX).symm.injective this

/-- **`D'` in the sets**: relabelling the kinds by `π` permutes the basis vectors by the permutation of the
points. -/
theorem setRead_relabel : ∀ {a b : ℕ} (D : FamDiagram σ a b),
    setRead F (D.relabelKinds π) = (setRead F D).submatrix (back eX b) (back eX a)
  | _, _, .identity n => by
    ext w v
    simp only [FamDiagram.relabelKinds, setRead, Matrix.submatrix_apply, Matrix.one_apply]
    exact if_congr ⟨fun h => h ▸ rfl, fun h => back_injective eX n h⟩ rfl rfl
  | _, _, .mul s => sortMul_back eX s
  | _, _, .unit s => sortUnit_back eX s
  | _, _, .exchange => slotPermMat_back eX _
  | _, _, .perm τ => slotPermMat_back eX τ
  | _, _, .comp f g => by
    simp only [FamDiagram.relabelKinds, setRead]
    rw [setRead_relabel f, setRead_relabel g]
    exact Matrix.submatrix_mul_equiv _ _ _ (backEquiv eX _) _
  | _, _, .tensor f g => by
    simp only [FamDiagram.relabelKinds, setRead]
    rw [setRead_relabel f, setRead_relabel g, horizontal_submatrix_back]
  | _, _, .adjoint f => by
    simp only [FamDiagram.relabelKinds, setRead]
    rw [setRead_relabel f, Matrix.conjTranspose_submatrix]

/-- **The permutation acts on the lists**: `u ↦ u^σ`, every point relabelled by the permutation of the
points and the slots reordered by `τ`. -/
def sigmaList {k : ℕ} (τ : Perm (Fin k)) (u : Fin k → F.Pt) : Fin k → F.Pt := fun i => ptPerm eX (u (τ⁻¹ i))

theorem slotPermMat_mul_apply {k : ℕ} {β : Type} (τ : Perm (Fin k)) (X : Matrix (Fin k → F.Pt) β ℂ)
    (W : Fin k → F.Pt) (y : β) : (slotPermMat F τ * X) W y = X (fun i => W (τ i)) y := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (fun i => W (τ i))]
  · have : W = fun i => (fun i => W (τ i)) (τ⁻¹ i) := by funext i; simp
    simp only [slotPermMat, Matrix.of_apply]
    rw [if_pos this, one_mul]
  · intro x _ hx
    simp only [slotPermMat, Matrix.of_apply]
    rw [if_neg, zero_mul]
    intro h; apply hx; funext i; rw [h]; simp
  · simp

theorem mul_permMat_inv_apply {k : ℕ} {α : Type} (τ : Perm (Fin k)) (X : Matrix α (Fin k → F.Pt) ℂ)
    (x : α) (V : Fin k → F.Pt) : (X * slotPermMat F τ⁻¹) x V = X x (fun i => V (τ i)) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (fun i => V (τ i))]
  · simp [slotPermMat]
  · intro y _ hy
    simp only [slotPermMat, Matrix.of_apply]
    rw [if_neg, mul_zero]
    simpa using hy
  · simp

/-- **`D^σ` in the sets**: `D^σ e_{u^σ} = (D e_u)^σ`, the entries of `D^σ` at `(w^σ, u^σ)` are those of `D`
at `(w, u)`. -/
theorem setRead_sigmaConj {m m' : ℕ} (τ : Perm (Fin (m + 2))) (τ' : Perm (Fin (m' + 2)))
    (D : FamDiagram σ (m + 2) (m' + 2)) (w : Fin (m' + 2) → F.Pt) (u : Fin (m + 2) → F.Pt) :
    setRead F (D.sigmaConj π τ τ') (sigmaList eX τ' w) (sigmaList eX τ u) = setRead F D w u := by
  simp only [FamDiagram.sigmaConj, setRead, setRead_relabel eX]
  rw [mul_permMat_inv_apply, slotPermMat_mul_apply, Matrix.submatrix_apply]
  congr 1
  · funext i; simp [back_apply, sigmaList]
  · funext i; simp [back_apply, sigmaList]

end Sets

end SymPlGH.Paper.StepsPermuted
