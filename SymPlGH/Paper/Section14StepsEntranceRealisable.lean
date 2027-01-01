module

public import SymPlGH.Paper.Section14StepsEntranceClassWires
public import SymPlGH.Problem.CurrentCodeMapBankAssociator
public import SymPlGH.Evaluation.Odd.Record.PaletteMates

/-!
# Realisable vectors on juxtaposed charged wires, and the box `e` (Section 14.4, Lemma 14.19)

Operations on realisable maps between charged wires (`RealisableC`) and on realisable vectors
(`RealisableVector`): the identity, composition, juxtaposition (`prodC`), the reassociation, the dual of a
juxtaposition and the double dual; a realisable map carries a realisable vector to a realisable vector;
juxtaposed realisable vectors, nonzero multiples, conjugates on the dual wire and the cups are realisable.

* `realisable_edgeBox` : the box `e = ∑_J (e^{(-1)}_J ⊗ β_L)^∨ ⊗ (e^{(-1)}_J ⊗ β_R)` on `𝕮'^∨ 𝕮` is realisable:
  the cup of `𝕎` between the base vectors, `conj β_L` on `𝕹_L^∨` and `β_R` on `𝕹_R`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsEntranceBoxes

open Matrix SymPlGH.Paper.StepsWireSystem SymPlGH.Paper.StepsFiveWire SymPlGH.Paper.StepsSquareRange
  SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Kronecker

variable {l r₀ : ℕ} {P : Presentation l r₀} {Rp : ResiduePalette P} {D : FramedProductData P Rp}
  {X Y Z U : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
  [Fintype U] [DecidableEq U]

section Maps

theorem realisableC_id (F : ChargedWire D X) : RealisableC F F 1 := F.unit

theorem RealisableC.comp {F : ChargedWire D X} {G : ChargedWire D Y} {H : ChargedWire D Z} {A : Matrix Y X ℂ}
    {B : Matrix Z Y ℂ} (hA : RealisableC F G A) (hB : RealisableC G H B) : RealisableC F H (B * A) :=
  D.residuePalette.currentCodeMapBank_series (by convert G.iso) hA hB

theorem RealisableC.prod {F : ChargedWire D X} {F' : ChargedWire D Y} {G : ChargedWire D Z}
    {G' : ChargedWire D U} {A : Matrix Y X ℂ} {B : Matrix U Z ℂ} (hA : RealisableC F F' A)
    (hB : RealisableC G G' B) : RealisableC (prodC F G) (prodC F' G') (A ⊗ₖ B) :=
  D.residuePalette.currentCodeMapBank_parallel hA hB

/-- The reindexing matrix of an equivalence: `(perm e) *ᵥ v = v ∘ e`. -/
def perm {A B : Type} [DecidableEq B] (e : A ≃ B) : Matrix A B ℂ := (1 : Matrix B B ℂ).submatrix e id

theorem perm_mulVec {A B : Type} [Fintype B] [DecidableEq B] (e : A ≃ B) (v : B → ℂ) :
    perm e *ᵥ v = v ∘ e := by
  funext a
  simp [perm, mulVec, dotProduct, Matrix.one_apply]

/-- Reassociating to the right is realisable. -/
theorem realisableC_assocR (F : ChargedWire D X) (G : ChargedWire D Y) (H : ChargedWire D Z) :
    RealisableC (prodC (prodC F G) H) (prodC F (prodC G H)) (perm (Equiv.prodAssoc X Y Z).symm) :=
  D.residuePalette.currentCodeMapBank_assocOutputRight (prodC (prodC F G) H).unit

/-- Reassociating to the left is realisable. -/
theorem realisableC_assocL (F : ChargedWire D X) (G : ChargedWire D Y) (H : ChargedWire D Z) :
    RealisableC (prodC F (prodC G H)) (prodC (prodC F G) H) (perm (Equiv.prodAssoc X Y Z)) :=
  D.residuePalette.currentCodeMapBank_assocOutputLeft (prodC F (prodC G H)).unit

/-- The swap of the two factors, as a map from `Y × X` to `X × Y`. -/
def swapMat (X Y : Type) [DecidableEq X] [DecidableEq Y] : Matrix (X × Y) (Y × X) ℂ :=
  (1 : Matrix (X × Y) (X × Y) ℂ).submatrix id (Equiv.prodComm Y X)

/-- The juxtaposed duals in the opposite order map to the dual of a juxtaposition. -/
theorem realisableC_dualProd (F : ChargedWire D X) (G : ChargedWire D Y) :
    RealisableC (prodC G.dual F.dual) (prodC F G).dual (swapMat X Y) :=
  D.residuePalette.currentCodeMapBank_recastCuts (prodC F G).dual.unit (Nat.add_comm G.len F.len) rfl
    (rev_append F.word G.word) rfl (negRev_append F.cur G.cur) rfl (Equiv.prodComm Y X) (Equiv.refl _)
    (reverseDualProbeChart_orderedProductChart F.chart G.chart) (by ext; rfl)

theorem swapMat_mulVec (v : Y × X → ℂ) (p : X × Y) : (swapMat X Y *ᵥ v) p = v (p.2, p.1) := by
  rw [mulVec, dotProduct, Fintype.sum_eq_single (p.2, p.1)]
  · simp [swapMat, Matrix.one_apply, Prod.swap]
  · intro q hq
    simp only [swapMat, Matrix.submatrix_apply, Matrix.one_apply, id]
    rw [if_neg, zero_mul]
    intro h
    apply hq
    rw [h]
    rfl

theorem dualDual_word (F : ChargedWire D X) : F.dual.dual.word = F.word :=
  funext fun i => congrArg F.word (Fin.rev_rev i)

theorem dualDual_cur (F : ChargedWire D X) : F.dual.dual.cur = F.cur :=
  funext fun i => by
    show - - F.cur _ = _
    rw [neg_neg]
    exact congrArg F.cur (Fin.rev_rev i)

/-- The double dual maps to the wire. -/
theorem realisableC_dualDual (F : ChargedWire D X) : RealisableC F.dual.dual F 1 := by
  have h := D.residuePalette.currentCodeMapBank_recastCuts F.unit rfl rfl (u' := F.dual.dual.word)
    (v' := F.word) (p' := F.dual.dual.cur) (q' := F.cur)
    (by rw [dualDual_word]; rfl) rfl (by rw [dualDual_cur]; rfl) rfl
    (Equiv.refl X) (Equiv.refl X)
    (A' := F.dual.dual.chart) (B' := F.chart) (by
      change F.chart.submatrix _ _ = reverseDualProbeChart (reverseDualProbeChart F.chart)
      rw [reverseDualProbeChart_reverseDualProbeChart]
      rfl) (by ext; rfl)
  show (1 : Matrix X X ℂ) ∈ _
  convert h using 1
  ext a b
  simp [Matrix.one_apply]

theorem kron_one_mulVec (A : Matrix X Y ℂ) (v : Y × Z → ℂ) (p : X × Z) :
    ((A ⊗ₖ (1 : Matrix Z Z ℂ)) *ᵥ v) p = ∑ q, A p.1 q * v (q, p.2) := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, mul_ite,
    mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- The dual of a juxtaposition maps to the juxtaposed duals in the opposite order. -/
theorem realisableC_prodDual (F : ChargedWire D X) (G : ChargedWire D Y) :
    RealisableC (prodC F G).dual (prodC G.dual F.dual)
      ((1 : Matrix (X × Y) (X × Y) ℂ).submatrix (Equiv.prodComm Y X) id) :=
  D.residuePalette.currentCodeMapBank_recastCuts (prodC F G).dual.unit rfl (Nat.add_comm G.len F.len)
    rfl (rev_append F.word G.word) rfl (negRev_append F.cur G.cur) (Equiv.refl _) (Equiv.prodComm Y X)
    (by ext; rfl) (reverseDualProbeChart_orderedProductChart F.chart G.chart)

theorem prodDual_mulVec (v : X × Y → ℂ) (p : Y × X) :
    ((1 : Matrix (X × Y) (X × Y) ℂ).submatrix (Equiv.prodComm Y X) id *ᵥ v) p = v (p.2, p.1) := by
  rw [mulVec, dotProduct, Fintype.sum_eq_single (p.2, p.1)]
  · simp [Matrix.one_apply, Prod.swap]
  · intro q hq
    simp only [Matrix.submatrix_apply, Matrix.one_apply, id]
    rw [if_neg, zero_mul]
    intro h
    apply hq
    rw [← h]
    rfl

theorem perm_refl {A : Type} [DecidableEq A] : perm (Equiv.refl A) = 1 := by
  ext a b
  rfl

theorem perm_mul {A B E : Type} [Fintype A] [DecidableEq A] [DecidableEq B] (e₁ : A ≃ B) (e₂ : E ≃ A) :
    perm e₂ * perm e₁ = perm (e₂.trans e₁) := by
  ext c b
  simp only [perm, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply, id, Equiv.trans_apply]
  rw [Fintype.sum_eq_single (e₂ c) (fun a ha => by simp [Ne.symm ha])]
  simp only [if_true, one_mul]
  congr

theorem perm_kron {A B A' B' : Type} [DecidableEq B] [DecidableEq B'] (e : A ≃ B) (e' : A' ≃ B') :
    perm e ⊗ₖ perm e' = perm (e.prodCongr e') := by
  ext ⟨a, a'⟩ ⟨b, b'⟩
  simp only [perm, kroneckerMap_apply, Matrix.submatrix_apply, Matrix.one_apply, id, Equiv.prodCongr_apply,
    Prod.map, Prod.mk.injEq]
  split_ifs <;> simp_all

theorem perm_kron_mulVec {A B E F : Type} [Fintype B] [DecidableEq B] [Fintype F] (e : A ≃ B)
    (M : Matrix E F ℂ) (w : B × F → ℂ) (p : A × E) :
    ((perm e ⊗ₖ M) *ᵥ w) p = (M *ᵥ fun y => w (e p.1, y)) p.2 := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, perm, Matrix.submatrix_apply,
    Matrix.one_apply, id, ite_mul, one_mul, zero_mul]
  rw [Fintype.sum_eq_single (e p.1) (fun x hx => by simp [Ne.symm hx])]
  simp

theorem swap_kron_mulVec (v : (Y × X) × Z → ℂ) (p : (X × Y) × Z) :
    ((swapMat X Y ⊗ₖ (1 : Matrix Z Z ℂ)) *ᵥ v) p = v ((p.1.2, p.1.1), p.2) := by
  rw [kron_one_mulVec]
  exact swapMat_mulVec (fun q => v (q, p.2)) p.1

end Maps

section Vectors

theorem vec_map {F : ChargedWire D X} {G : ChargedWire D Y} {T : Matrix Y X ℂ}
    (hT : RealisableC F G T) {v : X → ℂ} (hv : RealisableVector F v) : RealisableVector G (T *ᵥ v) := by
  obtain ⟨c, hc, h⟩ := hv
  refine ⟨c, hc, ?_⟩
  have h' := D.residuePalette.currentCodeMapBank_series (by convert F.iso) h hT
  convert h' using 1
  ext μ u
  simp only [Matrix.of_apply, mulVec, dotProduct, Matrix.mul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun ν _ => by ring

theorem realisableVector_smul {F : ChargedWire D X} {v : X → ℂ} (hv : RealisableVector F v) (a : ℂ) (ha : a ≠ 0) :
    RealisableVector F (a • v) := by
  obtain ⟨c, hc, h⟩ := hv
  refine ⟨c * a⁻¹, mul_ne_zero hc (inv_ne_zero ha), ?_⟩
  convert h using 2
  ext μ u
  simp only [Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
  field_simp

theorem vec_prod {F : ChargedWire D X} {G : ChargedWire D Y} {v : X → ℂ} {w : Y → ℂ}
    (hv : RealisableVector F v) (hw : RealisableVector G w) :
    RealisableVector (prodC F G) (fun p => v p.1 * w p.2) := by
  obtain ⟨c, hc, h⟩ := hv
  obtain ⟨d, hd, k⟩ := hw
  refine ⟨c * d, mul_ne_zero hc hd, ?_⟩
  have h1 := D.residuePalette.currentCodeMapBank_parallel h k
  have h2 := D.residuePalette.currentCodeMapBank_recastCuts h1 (show 0 = 0 + 0 from rfl) rfl
    (u' := (Fin.elim0 : Fin 0 → Bool)) (v' := (prodC F G).word) (p' := Fin.elim0) (q' := (prodC F G).cur)
    (funext fun i => i.elim0) rfl (funext fun i => i.elim0) rfl
    (Equiv.prodPUnit Unit).symm (Equiv.refl (X × Y)) (A' := emptyPacketChart) (B' := (prodC F G).chart)
    (by ext p u; simp [orderedProductChart, emptyPacketChart]) rfl
  convert h2 using 1
  ext μ u
  simp [kroneckerMap_apply]
  ring

theorem vec_conj {side : Bool} {colour : Fin r₀ ↪ Fin l ⊕ Fin r₀}
    (lc : CheckerboardEncoderControl D.residuePalette side colour D.presentation.field.complexEmbedding)
    {F : ChargedWire D X} {v : X → ℂ} (hv : RealisableVector F v) : RealisableVector F.dual (star v) := by
  obtain ⟨c, hc, h⟩ := hv
  refine ⟨star c, star_ne_zero.mpr hc, ?_⟩
  have h1 := ResiduePalette.currentCodeMapBank_dualTranspose D.residuePalette
    (D.residuePalette.currentCodeMapBank_adjoint lc.mirror lc.edge lc.left lc.right lc.conjugate lc.compatible h)
  have h2 := D.residuePalette.currentCodeMapBank_recastCuts h1 rfl rfl
    (u' := (Fin.elim0 : Fin 0 → Bool)) (v' := F.dual.word) (p' := Fin.elim0) (q' := F.dual.cur)
    (funext fun i => i.elim0) rfl (funext fun i => i.elim0) rfl (Equiv.refl Unit) (Equiv.refl X)
    (A' := emptyPacketChart) (B' := F.dual.chart) (by ext p u; simp [reverseDualProbeChart, emptyPacketChart]) rfl
  convert h2 using 1
  ext μ u
  simp [conjTranspose_apply]

/-- The cup of `X ⊗ X^∨`. -/
theorem realisableVector_cupS [Nonempty X] (F : ChargedWire D X) :
    RealisableVector (prodC F F.dual) (fun p => if p.1 = p.2 then 1 else 0) := by
  refine ⟨1, one_ne_zero, ?_⟩
  have h := F.cupS_holds
  have e : (Matrix.of fun (μ : X × X) (_ : Unit) => (1 : ℂ) * (if μ.1 = μ.2 then 1 else 0)) =
      SymPlGH.CopyPartition.coordinateCupColumn := by
    ext ⟨a, b⟩ u
    simp [SymPlGH.CopyPartition.coordinateCupColumn]
  rw [e]
  exact h

/-- The cup of `X^∨ ⊗ X`. -/
theorem realisableVector_cupR [Nonempty X] (F : ChargedWire D X) :
    RealisableVector (prodC F.dual F) (fun p => if p.1 = p.2 then 1 else 0) := by
  have h := vec_map (RealisableC.prod (realisableC_id F.dual) (realisableC_dualDual F))
    (realisableVector_cupS F.dual)
  convert h using 1
  funext p
  simp [mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply]

end Vectors

section Strings

variable {ι : Type} [Fintype ι] [DecidableEq ι] {C : Matrix ι ι ℂ} (S : WireSystem C) (Fr : S.Framing D)
  (t : S.T × Bool)

/-- The frame of the string of `n + 1` copies of `t`. -/
abbrev repFrame (n : ℕ) : ChargedWire D (S.wire (List.replicate (n + 1) t)).X :=
  Fr.stringFrame (List.replicate (n + 1) t) (List.cons_ne_nil _ _)

/-- Splitting off the last wire: the string of `n + 2` copies as that of `n + 1` copies and one more. -/
def unsnoc : ∀ n : ℕ, (S.wire (List.replicate (n + 2) t)).X ≃ (S.wire (List.replicate (n + 1) t)).X × (S.wt t).X
  | 0 => Equiv.refl ((S.wt t).X × (S.wt t).X)
  | n + 1 => ((Equiv.refl (S.wt t).X).prodCongr (unsnoc n)).trans
      (Equiv.prodAssoc (S.wt t).X (S.wire (List.replicate (n + 1) t)).X (S.wt t).X).symm

theorem unsnoc_symm : ∀ (n : ℕ) (ν : (S.wire (List.replicate (n + 1) t)).X) (μ : (S.wt t).X),
    (unsnoc S t n).symm (ν, μ) = snoc S t (n + 1) ν μ
  | 0, ν, μ => rfl
  | n + 1, ν, μ => by
    change ((ν.1, (unsnoc S t n).symm (ν.2, μ)) : (S.wt t).X × (S.wire (List.replicate (n + 2) t)).X) =
      (ν.1, snoc S t (n + 1) ν.2 μ)
    rw [unsnoc_symm n ν.2 μ]

theorem nonempty_rep [Nonempty (S.wt t).X] : ∀ n : ℕ, Nonempty (S.wire (List.replicate (n + 1) t)).X
  | 0 => inferInstanceAs (Nonempty (S.wt t).X)
  | n + 1 => ⟨((Classical.arbitrary (S.wt t).X, Classical.choice (nonempty_rep n)) :
      (S.wt t).X × (S.wire (List.replicate (n + 1) t)).X)⟩

/-- The reassociation that splits off the last wire is realisable. -/
theorem realisableC_unsnoc : ∀ n : ℕ,
    RealisableC (prodC (repFrame S Fr t n) (Fr.frameOf t)) (repFrame S Fr t (n + 1)) (perm (unsnoc S t n))
  | 0 => by
    have h := realisableC_id (prodC (Fr.frameOf t) (Fr.frameOf t))
    rw [← perm_refl] at h
    exact h
  | n + 1 => by
    have h := RealisableC.comp (realisableC_assocR (Fr.frameOf t) (repFrame S Fr t n) (Fr.frameOf t))
      (RealisableC.prod (realisableC_id (Fr.frameOf t)) (realisableC_unsnoc n))
    rw [← perm_refl, perm_kron, perm_mul] at h
    exact h

/-- **The cups `s_j`, `j ≥ 2`, are realisable**: the cup of the string `𝕐_{j-1} 𝕐_1` read on
`𝕐_j 𝕐_1^∨ 𝕐_{j-1}^∨`. -/
theorem realisable_splitCup [Nonempty (S.wt t).X] (n m : ℕ) (e : m = n + 1) (pf : List.replicate m t ≠ []) :
    RealisableVector (prodC (Fr.stringFrame (List.replicate (n + 2) t) (List.cons_ne_nil _ _))
      (prodC (Fr.stringFrame (List.replicate 1 t) (List.cons_ne_nil _ _)).dual
        (Fr.stringFrame (List.replicate m t) pf).dual))
      (fun p => @ite ℂ (p.1 = snoc S t (n + 1) (recast S t e p.2.2) p.2.1) (Classical.propDecidable _) 1 0) := by
  subst e
  haveI := nonempty_rep S t n
  have c := realisableVector_cupS (prodC (repFrame S Fr t n) (Fr.frameOf t))
  have v := vec_map (RealisableC.prod (realisableC_unsnoc S Fr t n)
    (realisableC_prodDual (repFrame S Fr t n) (Fr.frameOf t))) c
  refine Eq.mpr (congrArg (RealisableVector (prodC (repFrame S Fr t (n + 1))
    (prodC (Fr.frameOf t).dual (repFrame S Fr t n).dual))) ?_) v
  funext p
  obtain ⟨ξ, μ, ν⟩ := p
  change @ite ℂ (ξ = snoc S t (n + 1) ν μ) (Classical.propDecidable _) 1 0 =
    ((perm (unsnoc S t n) ⊗ₖ (1 : Matrix ((S.wire (List.replicate (n + 1) t)).X × (S.wt t).X)
      ((S.wire (List.replicate (n + 1) t)).X × (S.wt t).X) ℂ).submatrix
        (Equiv.prodComm (S.wt t).X (S.wire (List.replicate (n + 1) t)).X) id) *ᵥ
      fun p => if p.1 = p.2 then 1 else 0) (ξ, ((μ : (S.wt t).X), ν))
  rw [perm_kron_mulVec, prodDual_mulVec]
  have key : ∀ (ξ : (S.wire (List.replicate (n + 2) t)).X) (μ : (S.wt t).X)
      (ν : (S.wire (List.replicate (n + 1) t)).X), (ξ = snoc S t (n + 1) ν μ) ↔ (unsnoc S t n ξ = (ν, μ)) :=
    fun ξ μ ν => by rw [← unsnoc_symm, Equiv.apply_eq_iff_eq_symm_apply]
  have := key ξ μ ν
  by_cases h : unsnoc S t n ξ = (ν, μ)
  · rw [if_pos (this.mpr h)]; simp [h]; rfl
  · rw [if_neg (fun h' => h (this.mp h'))]; simp; exact h

end Strings

section Edge

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Cl : Type} [Fintype Cl] [DecidableEq Cl] [Nonempty Cl]
  {C : Matrix ι ι ℂ} (Q : SquareClasses C Cl) {NL NR : WireType ι}

/-- **The box `e` is realisable**: on `𝕮'^∨ 𝕮`, framed by `(F_𝕎 F_L)^∨ (F_𝕎 F_R)`, the vector
`∑_J (e^{(-1)}_J ⊗ β_L)^∨ ⊗ (e^{(-1)}_J ⊗ β_R)` is the cup of `𝕎` between the base vectors. -/
theorem realisable_edgeBox {side : Bool} {colour : Fin r₀ ↪ Fin l ⊕ Fin r₀}
    (lc : CheckerboardEncoderControl D.residuePalette side colour D.presentation.field.complexEmbedding)
    (FW : ChargedWire D Cl) (FL : ChargedWire D NL.X) (FR : ChargedWire D NR.X) (βL : NL.X → ℂ)
    (βR : NR.X → ℂ) (hL : RealisableVector FL βL) (hR : RealisableVector FR βR) :
    RealisableVector (prodC (prodC FW FL).dual (prodC FW FR))
      (fun p => ∑ J, coframeR Q βL J p.1 * edgeVecL Q βR J p.2) := by
  have a := vec_conj lc hL
  have v1 := vec_map (realisableC_assocR FW.dual FW FR) (vec_prod (realisableVector_cupR FW) hR)
  have v2 := vec_map (realisableC_assocL FL.dual FW.dual (prodC FW FR)) (vec_prod a v1)
  have v3 := vec_map (RealisableC.prod (realisableC_dualProd FW FL) (realisableC_id (prodC FW FR))) v2
  convert v3 using 1
  funext p
  obtain ⟨⟨J', b'⟩, ⟨J, b⟩⟩ := p
  rw [swap_kron_mulVec]
  simp only [perm_mulVec, Function.comp_apply, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply,
    coframeR, frameR, edgeVecL, Pi.star_apply, star_mul']
  rw [Fintype.sum_eq_single J' (fun K hK => by simp [Pi.single_apply, Ne.symm hK])]
  by_cases h : J' = J
  · subst h; simp
  · simp [Pi.single_apply, h, Ne.symm h]

end Edge

end SymPlGH.Paper.StepsEntranceBoxes
