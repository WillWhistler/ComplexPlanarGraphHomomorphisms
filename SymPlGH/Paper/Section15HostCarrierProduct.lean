module

public import SymPlGH.Paper.Section15HostStrandKeep
public import SymPlGH.Evaluation.Odd.Fine.HostOpening
public import SymPlGH.Evaluation.Odd.Fine.FineLabelOpening

@[expose] public section

attribute [local simp] Function.swap

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Chains SymPlGH.TwoSorted
open scoped Kronecker

attribute [local instance] StrandComponent.positionGroup

/-! ### Natural maps of the slot tuples -/

section Frame

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ) {N : ℕ} (w : Fin N → σ)

/-- The frame passage through a code line is natural for the frame product. -/
theorem frameMul_passNatural_line (s : σ) :
    MatrixPassNatural
      (successiveCablePassage (F.framePassage (F.lineCarrier s) w) (F.framePassage (F.lineCarrier s) w))
      (F.framePassage (F.lineCarrier s) w) (F.frameMul w) := by
  rw [matrixPassNatural_iff_block]
  intro a u
  obtain ⟨x, y⟩ := u
  have h := CodeFamily.frameMul_cable F (fun t => F.cross t s) (fun t => F.magic t s)
    (fun t t' => F.braid t t' s) w a x y
  rw [Fintype.sum_prod_type]
  simpa only [passageBlock_successiveCablePassage, Odd.Opened.passageBlock_cablePass,
    CodeFamily.lineCarrier_pass] using h

/-- **The frame product of the slot tuples is natural for the codes.** -/
theorem frameMul_hom :
    CodeFamily.Carrier.Hom ((tupCarrier F w).tensor (tupCarrier F w)) (tupCarrier F w) (F.frameMul w) := by
  refine CodeFamily.Carrier.hom_of_pass fun s => ?_
  have hu : F.framePassage (F.lineCarrier s) w * (F.framePassage (F.lineCarrier s) w)ᴴ = 1 ∧
      (F.framePassage (F.lineCarrier s) w)ᴴ * F.framePassage (F.lineCarrier s) w = 1 :=
    CodeFamily.cablePass_unitary (fun i => F.cross (w i) s) (fun i => F.magic (w i) s)
  have hS := successiveCablePassage_unitary (F.framePassage (F.lineCarrier s) w)
    (F.framePassage (F.lineCarrier s) w) hu.2 hu.1 hu.2 hu.1
  have hN := frameMul_passNatural_line F w s
  unfold MatrixPassNatural at hN
  have e1 : (tupCarrier F w).pass s = (F.framePassage (F.lineCarrier s) w)ᴴ := rfl
  have e2 : ((tupCarrier F w).tensor (tupCarrier F w)).pass s =
      (successiveCablePassage (F.framePassage (F.lineCarrier s) w) (F.framePassage (F.lineCarrier s) w))ᴴ := by
    rw [CodeFamily.Carrier.tensor_pass, e1, successiveCarrierPassage, conjTranspose_conjTranspose]
  rw [e1, e2]
  set Fp := F.framePassage (F.lineCarrier s) w
  set Sp := successiveCablePassage Fp Fp
  calc Fpᴴ * ((1 : Matrix (F.X s) (F.X s) ℂ) ⊗ₖ F.frameMul w)
      = Fpᴴ * ((1 : Matrix (F.X s) (F.X s) ℂ) ⊗ₖ F.frameMul w) * (Sp * Spᴴ) := by rw [hS.2, Matrix.mul_one]
    _ = Fpᴴ * (((1 : Matrix (F.X s) (F.X s) ℂ) ⊗ₖ F.frameMul w) * Sp) * Spᴴ := by simp only [Matrix.mul_assoc]
    _ = Fpᴴ * (Fp * (F.frameMul w ⊗ₖ (1 : Matrix (F.X s) (F.X s) ℂ))) * Spᴴ := by rw [hN]
    _ = _ := by rw [← Matrix.mul_assoc Fpᴴ, hu.2, Matrix.one_mul]

variable {Y : Type} [Fintype Y] [DecidableEq Y]

theorem halfBraid_slot_carrier (P : F.Carrier Y) (s b : σ) : ProbeHalfBraid (P.pass b) (F.cross b s) (P.pass s)ᴴ := by
  have h := (P.braid s b).adjoint_all
  rw [← F.opposite s b] at h
  have h' := h.reversed (by rw [conjTranspose_conjTranspose]; exact (P.unitary b).2)
    (by rw [conjTranspose_conjTranspose]; exact (P.unitary b).1)
  rwa [conjTranspose_conjTranspose] at h'

theorem hom_of_halfBraid_carrier {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (P : F.Carrier A) (Q : F.Carrier B) (C : Matrix (B × A) (A × B) ℂ)
    (iso : Cᴴ * C = 1) (coiso : C * Cᴴ = 1) (h : ∀ s, ProbeHalfBraid C (P.pass s)ᴴ (Q.pass s)ᴴ) :
    CodeFamily.Carrier.Hom (P.tensor Q) (Q.tensor P) C := by
  intro s
  have nat := (probeHalfBraid_iff_cableNatural _ _ _).mp (h s)
  unfold MatrixPassNatural at nat
  have adj := congrArg Matrix.conjTranspose nat
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one] at adj
  have hA : (Q.tensor P).pass s = (successiveCablePassage (Q.pass s)ᴴ (P.pass s)ᴴ)ᴴ := rfl
  have hB : (P.tensor Q).pass s = (successiveCablePassage (P.pass s)ᴴ (Q.pass s)ᴴ)ᴴ := rfl
  refine (matrixCarrierNaturality_iff_block _ _ C).mp ?_
  rw [hA, hB]
  set A' := (successiveCablePassage (Q.pass s)ᴴ (P.pass s)ᴴ)ᴴ
  set B' := (successiveCablePassage (P.pass s)ᴴ (Q.pass s)ᴴ)ᴴ
  have e1 : (C ⊗ₖ (1 : Matrix (F.X s) (F.X s) ℂ)) * (Cᴴ ⊗ₖ (1 : Matrix (F.X s) (F.X s) ℂ)) = 1 := by
    rw [← Matrix.mul_kronecker_mul, coiso, Matrix.one_mul, Matrix.one_kronecker_one]
  have e2 : ((1 : Matrix (F.X s) (F.X s) ℂ) ⊗ₖ Cᴴ) * ((1 : Matrix (F.X s) (F.X s) ℂ) ⊗ₖ C) = 1 := by
    rw [← Matrix.mul_kronecker_mul, iso, Matrix.one_mul, Matrix.one_kronecker_one]
  calc A' * ((1 : Matrix (F.X s) (F.X s) ℂ) ⊗ₖ C)
      = (C ⊗ₖ (1 : Matrix (F.X s) (F.X s) ℂ)) * ((Cᴴ ⊗ₖ (1 : Matrix (F.X s) (F.X s) ℂ)) * A') *
          ((1 : Matrix (F.X s) (F.X s) ℂ) ⊗ₖ C) := by
        rw [← Matrix.mul_assoc, e1, Matrix.one_mul]
    _ = (C ⊗ₖ (1 : Matrix (F.X s) (F.X s) ℂ)) * (B' * ((1 : Matrix (F.X s) (F.X s) ℂ) ⊗ₖ Cᴴ)) *
          ((1 : Matrix (F.X s) (F.X s) ℂ) ⊗ₖ C) := by
        rw [adj]
    _ = (C ⊗ₖ (1 : Matrix (F.X s) (F.X s) ℂ)) * B' := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, e2, Matrix.mul_one]

/-- **The frame passage through a carrier is natural for the codes.** -/
theorem framePassage_hom (P : F.Carrier Y) :
    CodeFamily.Carrier.Hom ((tupCarrier F w).tensor P) (P.tensor (tupCarrier F w)) (F.framePassage P w) := by
  have hu := CodeFamily.cablePass_unitary (fun i => P.pass (w i)) (fun i => P.magic (w i))
  refine hom_of_halfBraid_carrier F _ P _ hu.2 hu.1 fun s => ?_
  rw [tupCarrier_pass, conjTranspose_conjTranspose]
  exact Frames.ProbeHalfBraid.cablePass _ _ _ fun i => halfBraid_slot_carrier F P s (w i)

end Frame

/-! ### The reference and the corner as carriers -/

section Generic

variable {Z T : Type} [Fintype Z] [DecidableEq Z] [Fintype T] [DecidableEq T]

/-- The inverse of a passage natural for a self-adjoint matrix on the passing labels has blocks commuting with
it. -/
theorem adj_block_comm (Fp : Matrix (Z × T) (T × Z) ℂ) (Q : Matrix T T ℂ) (hQ : Qᴴ = Q)
    (h : Fp * (Q ⊗ₖ (1 : Matrix Z Z ℂ)) = ((1 : Matrix Z Z ℂ) ⊗ₖ Q) * Fp) (a b : Z) :
    passageBlock Fpᴴ a b * Q = Q * passageBlock Fpᴴ a b := by
  refine passageBlock_comm_of_carrierNatural _ _ ?_ a b
  have h' := congrArg Matrix.conjTranspose h
  rw [conjTranspose_mul Fp, conjTranspose_mul ((1 : Matrix Z Z ℂ) ⊗ₖ Q), conjTranspose_kronecker,
    conjTranspose_kronecker, conjTranspose_one, hQ] at h'
  exact h'.symm

/-- The blocks of a passage compressed on both sides. -/
theorem passageBlock_compress_carrier {U Z' : Type} [Fintype U] [DecidableEq U] [Fintype Z'] [DecidableEq Z']
    (p : Matrix (T × U) (U × T) ℂ) (J₁ : Matrix Z' T ℂ) (J₂ : Matrix T Z' ℂ) (a b : U) :
    passageBlock ((J₁ ⊗ₖ (1 : Matrix U U ℂ)) * p * ((1 : Matrix U U ℂ) ⊗ₖ J₂)) a b =
      J₁ * passageBlock p a b * J₂ := by
  ext z z'
  simp [passageBlock, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    ite_mul, mul_ite, Finset.sum_mul]

/-- The compression of a passage as a restriction. -/
theorem restrictPass_eq_compress {U Z' : Type} [Fintype U] [DecidableEq U] [Fintype Z'] [DecidableEq Z']
    (p : Matrix (T × U) (U × T) ℂ) (J : Matrix T Z' ℂ) :
    CodeFamily.Carrier.restrictPass p J = (Jᴴ ⊗ₖ (1 : Matrix U U ℂ)) * p * ((1 : Matrix U U ℂ) ⊗ₖ J) := by
  ext ⟨z, u⟩ ⟨v, z'⟩
  have h := congrFun (congrFun (passageBlock_compress_carrier p Jᴴ J u v) z) z'
  simp only [passageBlock, CodeFamily.Carrier.restrictPass] at h ⊢
  exact h.symm

end Generic

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}
  {d : FineCodeData X CR CL} (c : FineCut d)

namespace FineCut

theorem refKeep : ∀ s a b, passageBlock ((tupCarrier d.codeFamily c.sort).pass s) a b * c.R.ι =
    c.R.ι * (c.R.ιᴴ * passageBlock ((tupCarrier d.codeFamily c.sort).pass s) a b * c.R.ι) := by
  intro s a b
  refine keep_of_range_comm _ c.R.iso _ ?_
  rw [tupCarrier_pass]
  exact adj_block_comm _ _ (by rw [conjTranspose_mul, conjTranspose_conjTranspose])
    (c.R.comm (P := d.codeFamily.lineCarrier s)) a b

/-- **The reference is a carrier of the fine codes**: the compressions of their passages through the slot
tuples. -/
def refCarrier : d.codeFamily.Carrier (Fin c.k) :=
  (tupCarrier d.codeFamily c.sort).restrict c.R.ι c.R.iso (FineCut.refKeep c)

theorem refCarrier_pass (s : Bool) :
    (FineCut.refCarrier c).pass s = (d.codeFamily.compPass (d.codeFamily.lineCarrier s) c.sort c.R.ι)ᴴ := by
  rw [refCarrier, CodeFamily.Carrier.restrict_pass, restrictPass_eq_compress, tupCarrier_pass,
    CodeFamily.compPass]
  simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose,
    Matrix.mul_assoc]

theorem cornerKeep : ∀ s a b, passageBlock ((FineCut.refCarrier c).pass s) a b * c.V =
    c.V * (c.Vᴴ * passageBlock ((FineCut.refCarrier c).pass s) a b * c.V) := by
  intro s a b
  refine keep_of_range_comm _ c.hV.iso _ ?_
  rw [FineCut.refCarrier_pass]
  have hnat := natural_of_passesCarrier c.R.specialDaggerFrobenius
    (c.R.compPass_unitary' (d.codeFamily.lineCarrier s)).2 (fun T hT => c.hV.central T hT)
    (line_passes c.R c.full s c.hV c.hp)
  exact adj_block_comm _ _ (by rw [conjTranspose_mul, conjTranspose_conjTranspose]) hnat a b

/-- **The corner of the reference is a carrier of the fine codes.** -/
def cornerCarrier : d.codeFamily.Carrier (Fin c.r) :=
  (FineCut.refCarrier c).restrict c.V c.hV.iso (FineCut.cornerKeep c)

theorem refIncl : CodeFamily.Carrier.Hom (FineCut.refCarrier c) (tupCarrier d.codeFamily c.sort) c.R.ι :=
  CodeFamily.Carrier.Hom.restrict _ _ _ (FineCut.refKeep c)

theorem cornerIncl : CodeFamily.Carrier.Hom (FineCut.cornerCarrier c) (FineCut.refCarrier c) c.V :=
  CodeFamily.Carrier.Hom.restrict _ _ _ (FineCut.cornerKeep c)

variable {Z : Type} [Fintype Z] [DecidableEq Z]

/-- **The passage of the reference through a carrier is natural for the codes.** -/
theorem compPass_hom (P : d.codeFamily.Carrier Z) :
    CodeFamily.Carrier.Hom ((FineCut.refCarrier c).tensor P) (P.tensor (FineCut.refCarrier c))
      (d.codeFamily.compPass P c.sort c.R.ι) := by
  have h := (((FineCut.refIncl c).kron (CodeFamily.Carrier.Hom.id P)).comp
    (framePassage_hom d.codeFamily c.sort P)).comp
      ((CodeFamily.Carrier.Hom.id P).kron (FineCut.refIncl c).adjoint)
  rw [CodeFamily.compPass]
  simpa only [Matrix.mul_assoc] using h

/-- **The product of the reference is natural for the codes.** -/
theorem compMul_hom :
    CodeFamily.Carrier.Hom ((FineCut.refCarrier c).tensor (FineCut.refCarrier c)) (FineCut.refCarrier c)
      (d.codeFamily.compMulOf c.sort c.R.ι) := by
  have h := (((FineCut.refIncl c).kron (FineCut.refIncl c)).comp (frameMul_hom d.codeFamily c.sort)).comp
    (FineCut.refIncl c).adjoint
  rw [← CodeFamily.compMul_eq_compMulOf, CodeFamily.compMul]
  simpa only [Matrix.mul_assoc] using h

end FineCut

section Assoc

variable {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]

theorem assocMat_conj_mul_apply {V : Type} [Fintype V] (M : Matrix ((A × B) × C) V ℂ) (a : A) (b : B) (c : C)
    (v : V) : ((CodeFamily.Carrier.assocMat A B C)ᴴ * M) (a, (b, c)) v = M ((a, b), c) v := by
  rw [Matrix.mul_apply, Finset.sum_eq_single ((a, b), c)]
  · simp [CodeFamily.Carrier.assocMat, conjTranspose_apply]
  · rintro ⟨⟨a', b'⟩, c'⟩ _ h
    simp only [conjTranspose_apply, CodeFamily.Carrier.assocMat, of_apply]
    split_ifs with hh
    · obtain ⟨rfl, rfl, rfl⟩ := hh
      exact absurd rfl h
    · simp
  · simp

theorem kron_one_mul_apply {U U' W V : Type} [Fintype U'] [Fintype W] [DecidableEq W] (A : Matrix U U' ℂ)
    (M : Matrix (U' × W) V ℂ) (u : U) (z : W) (v : V) :
    ((A ⊗ₖ (1 : Matrix W W ℂ)) * M) (u, z) v = ∑ u', A u u' * M (u', z) v := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u' _ => ?_
  rw [Finset.sum_eq_single z]
  · simp
  · intro b _ hb; simp [Matrix.one_apply, Ne.symm hb]
  · simp

theorem one_kron_mul_apply_carrier {U U' W V : Type} [Fintype U'] [Fintype W] [DecidableEq W] (A : Matrix U U' ℂ)
    (M : Matrix (W × U') V ℂ) (z : W) (u : U) (v : V) :
    (((1 : Matrix W W ℂ) ⊗ₖ A) * M) (z, u) v = ∑ u', A u u' * M (z, u') v := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single z]
  · simp
  · intro b _ hb; simp [Matrix.one_apply, Ne.symm hb]
  · simp

theorem sum_assocMat_mul (f : A × (B × C) → ℂ) (u : (A × B) × C) :
    ∑ v, CodeFamily.Carrier.assocMat A B C u v * f v = f (u.1.1, (u.1.2, u.2)) := by
  obtain ⟨⟨a, b⟩, c⟩ := u
  rw [Finset.sum_eq_single (a, (b, c))]
  · simp [CodeFamily.Carrier.assocMat]
  · rintro ⟨a', ⟨b', c'⟩⟩ _ h
    simp only [CodeFamily.Carrier.assocMat, of_apply]
    split_ifs with hh
    · obtain ⟨rfl, rfl, rfl⟩ := hh
      exact absurd rfl h
    · simp
  · simp

end Assoc

namespace FineCut

variable {Z₁ Z₂ : Type} [Fintype Z₁] [DecidableEq Z₁] [Fintype Z₂] [DecidableEq Z₂]

open CodeFamily.Carrier in
/-- **The multiplication map of the opened carriers**, as a composite: the reference of the first letter is
carried through it, multiplied with that of the second, and carried back. -/
def jComp (P₁ : d.codeFamily.Carrier Z₁) :
    Matrix (Fin c.k × (Z₁ × Z₂)) ((Fin c.k × Z₁) × (Fin c.k × Z₂)) ℂ :=
  (assocMat (Fin c.k) Z₁ Z₂)ᴴ * (((d.codeFamily.compPass P₁ c.sort c.R.ι)ᴴ ⊗ₖ (1 : Matrix Z₂ Z₂ ℂ)) *
    (assocMat Z₁ (Fin c.k) Z₂ * (((1 : Matrix Z₁ Z₁ ℂ) ⊗ₖ (d.codeFamily.compMulOf c.sort c.R.ι ⊗ₖ
      (1 : Matrix Z₂ Z₂ ℂ))) * (((1 : Matrix Z₁ Z₁ ℂ) ⊗ₖ assocMat (Fin c.k) (Fin c.k) Z₂) *
        ((assocMat Z₁ (Fin c.k) (Fin c.k × Z₂))ᴴ * (d.codeFamily.compPass P₁ c.sort c.R.ι ⊗ₖ
          (1 : Matrix (Fin c.k × Z₂) (Fin c.k × Z₂) ℂ)))))))

open CodeFamily.Carrier in
/-- **The multiplication map of the opened carriers is natural for the codes.** -/
theorem jComp_hom (P₁ : d.codeFamily.Carrier Z₁) (P₂ : d.codeFamily.Carrier Z₂) :
    Hom (((FineCut.refCarrier c).tensor P₁).tensor ((FineCut.refCarrier c).tensor P₂))
      ((FineCut.refCarrier c).tensor (P₁.tensor P₂)) (FineCut.jComp c P₁ (Z₂ := Z₂)) := by
  have h1 := (FineCut.compPass_hom c P₁).kron (Hom.id ((FineCut.refCarrier c).tensor P₂))
  have h2 := (Hom.assoc P₁ (FineCut.refCarrier c) ((FineCut.refCarrier c).tensor P₂)).adjoint
  have h3 := (Hom.id P₁).kron (Hom.assoc (FineCut.refCarrier c) (FineCut.refCarrier c) P₂)
  have h4 := (Hom.id P₁).kron ((FineCut.compMul_hom c).kron (Hom.id P₂))
  have h5 := Hom.assoc P₁ (FineCut.refCarrier c) P₂
  have h6 := (FineCut.compPass_hom c P₁).adjoint.kron (Hom.id P₂)
  have h7 := (Hom.assoc (FineCut.refCarrier c) P₁ P₂).adjoint
  have h := ((((((h1.comp h2).comp h3).comp h4).comp h5).comp h6).comp h7)
  unfold jComp
  exact h

theorem jt_eq_jComp (P₁ : d.codeFamily.Carrier Z₁) (cu cu') :
    Odd.Record.jt (refRegAlgebra c.R.specialDaggerFrobenius)
      (refPassageOf (d.codeFamily.compPass P₁ c.sort c.R.ι) cu cu') Z₂ = FineCut.jComp c P₁ := by
  ext ⟨x, y₁, y₂⟩ ⟨⟨x₁, y₁'⟩, ⟨x₂, y₂'⟩⟩
  rw [jComp, assocMat_conj_mul_apply, kron_one_mul_apply, Fintype.sum_prod_type]
  simp only [CodeFamily.Carrier.assocMat_mul_apply, one_kron_mul_apply_carrier, sum_assocMat_mul, assocMat_conj_mul_apply,
    kroneckerMap_apply, Matrix.one_apply]
  have hR : ∀ (z : Z₁) (a : Fin c.k), (∑ u : (Fin c.k × Fin c.k) × Z₂,
      (d.codeFamily.compMulOf c.sort c.R.ι a u.1 * if y₂ = u.2 then 1 else 0) * (d.codeFamily.compPass P₁ c.sort c.R.ι (z, u.1.1) (x₁, y₁') * if (u.1.2, u.2) = (x₂, y₂') then 1 else 0)) =
      (∑ b, d.codeFamily.compMulOf c.sort c.R.ι a (b, x₂) * d.codeFamily.compPass P₁ c.sort c.R.ι (z, b) (x₁, y₁')) * (if y₂ = y₂' then 1 else 0) := by
    intro z a
    simp only [Fintype.sum_prod_type, Prod.mk.injEq, ite_and, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
    calc (∑ b : Fin c.k, ∑ b' : Fin c.k, ∑ y : Z₂, if b' = x₂ then if y = y₂' then
          if y₂ = y then d.codeFamily.compMulOf c.sort c.R.ι a (b, b') * d.codeFamily.compPass P₁ c.sort c.R.ι (z, b) (x₁, y₁') else 0 else 0 else 0)
        = ∑ b, (if y₂ = y₂' then d.codeFamily.compMulOf c.sort c.R.ι a (b, x₂) * d.codeFamily.compPass P₁ c.sort c.R.ι (z, b) (x₁, y₁') else 0) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_eq_single x₂ (fun j _ hj => by simp [hj]) (by simp)]
          rw [Finset.sum_eq_single y₂' (fun j _ hj => by simp [hj]) (by simp)]
          simp
      _ = _ := by split_ifs <;> simp
  conv_rhs => enter [2, z, 2, a, 2]; rw [hR z a]
  simp only [Odd.Record.jt, Odd.Record.passRightAct, Odd.Record.rightMulR, refPassageOf, refRegAlgebra,
    Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply]
  have hRm : ∀ a b : Fin c.k, ∑ x, d.codeFamily.compMulOf c.sort c.R.ι a (b, x) * (Pi.single x₂ (1 : ℂ) : Fin c.k → ℂ) x =
      d.codeFamily.compMulOf c.sort c.R.ι a (b, x₂) := by
    intro a b
    simp [Pi.single_apply]
  simp only [hRm]
  by_cases hy : y₂ = y₂'
  · simp only [hy, ite_true, mul_one]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
    have key : ∀ b : Fin c.k, (∑ z' : Z₁, ∑ a : Fin c.k, if z' = z then
        (d.codeFamily.compPass P₁ c.sort c.R.ι)ᴴ (x, y₁) (z', a) * d.codeFamily.compMulOf c.sort c.R.ι a (b, x₂)
        else 0) = ∑ a, (d.codeFamily.compPass P₁ c.sort c.R.ι)ᴴ (x, y₁) (z, a) *
          d.codeFamily.compMulOf c.sort c.R.ι a (b, x₂) := fun b => by
      rw [Finset.sum_eq_single z (fun j _ hj => by simp [hj]) (by simp)]
      simp
    simp only [key, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  · simp [hy]

end FineCut

namespace FineCut

/-- The carrier of the word `D_R D_L` of the two fine strands. -/
abbrev strandPair : d.codeFamily.Carrier (FineProbeLabel S T true × FineProbeLabel S T false) :=
  (d.strandCarrier true).tensor (d.strandCarrier false)

/-- The opened carrier of the word of the two fine strands. -/
abbrev pairData := carrierData c.R (FineCut.strandPair (d := d)) c.hV c.hp (d.pass_strands c.R c.hV c.hp c.pass true false)

theorem tensorMap_eq :
    OpenedCarrierData.tensorMap (FineCut.pairData c) (FineCut.pairData c) =
      (c.Vᴴ ⊗ₖ (1 : Matrix ((FineProbeLabel S T true × FineProbeLabel S T false) ×
          (FineProbeLabel S T true × FineProbeLabel S T false))
        ((FineProbeLabel S T true × FineProbeLabel S T false) × (FineProbeLabel S T true × FineProbeLabel S T false))
          ℂ)) *
        FineCut.jComp c (FineCut.strandPair (d := d)) (Z₂ := FineProbeLabel S T true × FineProbeLabel S T false) *
        ((c.V ⊗ₖ (1 : Matrix (FineProbeLabel S T true × FineProbeLabel S T false)
            (FineProbeLabel S T true × FineProbeLabel S T false) ℂ)) ⊗ₖ
          (c.V ⊗ₖ (1 : Matrix (FineProbeLabel S T true × FineProbeLabel S T false)
            (FineProbeLabel S T true × FineProbeLabel S T false) ℂ))) := by
  unfold OpenedCarrierData.tensorMap
  rw [← FineCut.jt_eq_jComp c (FineCut.strandPair (d := d)) (FineCut.pairData c).cu (FineCut.pairData c).cu']
  rfl

/-- **The comparison of the openings of the word of the two strands is natural for the codes.** -/
theorem tensorMap_hom :
    CodeFamily.Carrier.Hom (((FineCut.cornerCarrier c).tensor (FineCut.strandPair (d := d))).tensor
        ((FineCut.cornerCarrier c).tensor (FineCut.strandPair (d := d))))
      ((FineCut.cornerCarrier c).tensor ((FineCut.strandPair (d := d)).tensor (FineCut.strandPair (d := d))))
      (OpenedCarrierData.tensorMap (FineCut.pairData c) (FineCut.pairData c)) := by
  have hW := (FineCut.cornerIncl c).kron (CodeFamily.Carrier.Hom.id (FineCut.strandPair (d := d)))
  have h := ((hW.kron hW).comp (FineCut.jComp_hom c _ (FineCut.strandPair (d := d)))).comp
    ((FineCut.cornerIncl c).adjoint.kron
      (CodeFamily.Carrier.Hom.id ((FineCut.strandPair (d := d)).tensor (FineCut.strandPair (d := d)))))
  rw [FineCut.tensorMap_eq, Matrix.mul_assoc]
  exact h

end FineCut

namespace FineCut

/-- The comparison of the openings of the word of the two strands, in the coordinates of the labels. -/
abbrev pairMap : Matrix (Fin c.r × ((FineProbeLabel S T true × FineProbeLabel S T false) ×
      (FineProbeLabel S T true × FineProbeLabel S T false)))
    ((Fin c.r × (FineProbeLabel S T true × FineProbeLabel S T false)) ×
      (Fin c.r × (FineProbeLabel S T true × FineProbeLabel S T false))) ℂ :=
  OpenedCarrierData.tensorMap (FineCut.pairData c) (FineCut.pairData c)

/-- The opened product of the word of the two strands from the product of the fine host. -/
abbrev pairMul :=
  hostMulOf c.R (d.strandCarrier true) (d.strandCarrier false) c.hV c.hp (c.pass true) (c.pass false)
    (d.pass_strands c.R c.hV c.hp c.pass true false) d.hostProduct_hom
    (passesCarrier_tensor c.R c.hV c.hp _ _ (d.pass_strands c.R c.hV c.hp c.pass true false)
      (d.pass_strands c.R c.hV c.hp c.pass true false))

/-- The isomorphism `F(D_R) ⊗_K F(D_L) ≅ F(D_R ⊗ D_L)`. -/
abbrev pairIso := carrierTensorIso c.R (d.strandCarrier true) (d.strandCarrier false) c.hV c.hp (c.pass true)
  (c.pass false) (d.pass_strands c.R c.hV c.hp c.pass true false)

/-- The component passes the doubled word of the two strands. -/
abbrev pairPass2 := passesCarrier_tensor c.R c.hV c.hp _ _ (d.pass_strands c.R c.hV c.hp c.pass true false)
  (d.pass_strands c.R c.hV c.hp c.pass true false)

/-- The comparison of the openings of the doubled word, in the coordinates of the openings. -/
abbrev pairMapB : Matrix (carrierData c.R ((FineCut.strandPair (d := d)).tensor (FineCut.strandPair (d := d)))
      c.hV c.hp (FineCut.pairPass2 c)).letter.bim.ι
      ((FineCut.pairData c).letter.bim.ι × (FineCut.pairData c).letter.bim.ι) ℂ :=
  OpenedCarrierData.tensorMapB (FineCut.pairData c) (FineCut.pairData c)
    (d.codeFamily.compPass ((FineCut.strandPair (d := d)).tensor (FineCut.strandPair (d := d))) c.sort c.R.ι)
    (CodeFamily.compPass_tensor c.R (FineCut.strandPair (d := d)) (FineCut.strandPair (d := d)))
    (c.R.compPass_mul' _) (FineCut.pairPass2 c)

/-- The opening of the product of the fine host. -/
abbrev pairProd := carrierHom c.R c.hV c.hp d.hostProduct_hom (FineCut.pairPass2 c)
  (d.pass_strands c.R c.hV c.hp c.pass true false)

open CategoryTheory CategoryTheory.MonoidalCategory in
/-- **The opened product read through the opening of the word of the two strands**:
`Φ m = F(μ₀) T (Φ ⊗ Φ)`. -/
theorem pairIso_flatMul :
    BimCat.mat (FineCut.pairIso c).hom * flatMul (FineCut.pairMul c) =
      BimCat.mat (FineCut.pairProd c) *
        (FineCut.pairMapB c * (BimCat.mat (FineCut.pairIso c).hom ⊗ₖ BimCat.mat (FineCut.pairIso c).hom)) := by
  have hchart : ((FineCut.pairIso c).inv ⊗ₘ (FineCut.pairIso c).inv) ≫ FineCut.pairMul c =
      ((carrierTensorIso c.R (FineCut.strandPair (d := d)) (FineCut.strandPair (d := d)) c.hV c.hp
        (d.pass_strands c.R c.hV c.hp c.pass true false) (d.pass_strands c.R c.hV c.hp c.pass true false)
        (FineCut.pairPass2 c)).hom ≫ FineCut.pairProd c) ≫ (FineCut.pairIso c).inv := by
    simp only [pairMul, hostMulOf, ← Category.assoc, tensorHom_comp_tensorHom, Iso.inv_hom_id,
      id_tensorHom_id, Category.id_comp]
  have hfm := flatMul_chart _ _ _ hchart
  have hbal : ∀ a, FineCut.pairMapB c * ((FineCut.pairData c).letter.bim.right (MulOpposite.op a) ⊗ₖ
      (1 : Matrix (FineCut.pairData c).letter.bim.ι (FineCut.pairData c).letter.bim.ι ℂ)) =
      FineCut.pairMapB c * ((1 : Matrix (FineCut.pairData c).letter.bim.ι (FineCut.pairData c).letter.bim.ι ℂ) ⊗ₖ
        (FineCut.pairData c).letter.bim.left a) := fun a => by
    rw [OpenedCarrierData.letter_right, OpenedCarrierData.letter_left, MulOpposite.unop_op]
    exact OpenedCarrierData.tensorMap_balanced (FineCut.pairData c) (FineCut.pairData c) (Supported.pre a).2
  have hTP := (FineCut.pairData c).letter.bim.mul_balancing_of_balanced (FineCut.pairData c).letter.bim
    (cornerRefFrobenius c.hV).toSeparability (FineCut.pairMapB c) hbal
  have hflat : flatMul ((carrierTensorIso c.R (FineCut.strandPair (d := d)) (FineCut.strandPair (d := d)) c.hV c.hp
        (d.pass_strands c.R c.hV c.hp c.pass true false) (d.pass_strands c.R c.hV c.hp c.pass true false)
        (FineCut.pairPass2 c)).hom ≫ FineCut.pairProd c) =
        BimCat.mat (FineCut.pairProd c) * FineCut.pairMapB c := by
    change BimCat.mat (FineCut.pairProd c) * (FineCut.pairMapB c *
      (BimCat.bc (FineCut.pairData c).letter (FineCut.pairData c).letter).E) *
      (BimCat.bc (FineCut.pairData c).letter (FineCut.pairData c).letter).Eᴴ = _
    rw [Matrix.mul_assoc, Matrix.mul_assoc, (BimCat.bc (FineCut.pairData c).letter (FineCut.pairData c).letter).range,
      hTP]
  have hhi : BimCat.mat (FineCut.pairIso c).inv * BimCat.mat (FineCut.pairIso c).hom = 1 := by
    have h := congrArg BimCat.mat (FineCut.pairIso c).hom_inv_id
    rw [BimCat.mat_comp, BimCat.mat_id] at h
    exact h
  have hih : BimCat.mat (FineCut.pairIso c).hom * BimCat.mat (FineCut.pairIso c).inv = 1 := by
    have h := congrArg BimCat.mat (FineCut.pairIso c).inv_hom_id
    rw [BimCat.mat_comp, BimCat.mat_id] at h
    exact h
  calc BimCat.mat (FineCut.pairIso c).hom * flatMul (FineCut.pairMul c)
      = BimCat.mat (FineCut.pairIso c).hom * (flatMul (FineCut.pairMul c) *
          (BimCat.mat (FineCut.pairIso c).inv ⊗ₖ BimCat.mat (FineCut.pairIso c).inv)) *
          (BimCat.mat (FineCut.pairIso c).hom ⊗ₖ BimCat.mat (FineCut.pairIso c).hom) := by
        rw [Matrix.mul_assoc _ (flatMul _ * _), Matrix.mul_assoc (flatMul _), ← mul_kronecker_mul, hhi,
          one_kronecker_one, Matrix.mul_one]
    _ = BimCat.mat (FineCut.pairIso c).hom * (BimCat.mat (FineCut.pairIso c).inv *
          (BimCat.mat (FineCut.pairProd c) * FineCut.pairMapB c)) *
          (BimCat.mat (FineCut.pairIso c).hom ⊗ₖ BimCat.mat (FineCut.pairIso c).hom) := by
        rw [← hfm, hflat]
    _ = _ := by
        rw [← Matrix.mul_assoc (BimCat.mat (FineCut.pairIso c).hom), hih, Matrix.one_mul, Matrix.mul_assoc]

end FineCut

namespace FineCut

/-- **The flat product of the host is the flat opened product of the word of the two strands.** -/
theorem hostFlatMul_eq :
    (show Matrix (labelHost c.R (d.strandCarrier true) (d.strandCarrier false) c.hV c.hp (c.pass true)
        (c.pass false)).bim.ι ((labelHost c.R (d.strandCarrier true) (d.strandCarrier false) c.hV c.hp (c.pass true)
          (c.pass false)).bim.ι × (labelHost c.R (d.strandCarrier true) (d.strandCarrier false) c.hV c.hp
            (c.pass true) (c.pass false)).bim.ι) ℂ from hostFlatMul c.strands.host) =
      flatMul (FineCut.pairMul c) := by
  have hm : BimCat.mat (SymPlGH.Decision.Spaces.Pair.BalObj.hom c.strands.host.mul) =
      BimCat.mat (FineCut.pairMul c) := by
    change BimCat.mat c.strands.hostMul = _
    rw [FineCodeData.cutStrands_hostMul]
    rfl
  dsimp only
  unfold hostFlatMul flatMul
  rw [hm]
  rfl

/-- **The host product in the coordinates of the opening of the word of the two strands**:
`Φ m = (1 ⊗ μ₀) T (Φ ⊗ Φ)`. -/
theorem hostOpening_mul :
    FineCut.hostOpening c * hostFlatMul c.strands.host =
      ((1 : Matrix (Fin c.r) (Fin c.r) ℂ) ⊗ₖ d.hostProductMat) *
        (FineCut.pairMap c * (FineCut.hostOpening c ⊗ₖ FineCut.hostOpening c)) := by
  have h := FineCut.pairIso_flatMul c
  rw [← FineCut.hostFlatMul_eq c] at h
  exact h

/-- The ambient form of the host product. -/
def ambMul : Matrix (FineCut.Amb c) (FineCut.Amb c × FineCut.Amb c) ℂ :=
  (FineCut.cornerTup c ⊗ₖ (1 : Matrix (FineProbeLabel S T true × FineProbeLabel S T false)
    (FineProbeLabel S T true × FineProbeLabel S T false) ℂ)) *
    (((1 : Matrix (Fin c.r) (Fin c.r) ℂ) ⊗ₖ d.hostProductMat) * (FineCut.pairMap c *
      ((FineCut.cornerTup c ⊗ₖ (1 : Matrix (FineProbeLabel S T true × FineProbeLabel S T false)
        (FineProbeLabel S T true × FineProbeLabel S T false) ℂ))ᴴ ⊗ₖ
       (FineCut.cornerTup c ⊗ₖ (1 : Matrix (FineProbeLabel S T true × FineProbeLabel S T false)
        (FineProbeLabel S T true × FineProbeLabel S T false) ℂ))ᴴ)))

theorem cornerIncl_tup : CodeFamily.Carrier.Hom (FineCut.cornerCarrier c) (tupCarrier d.codeFamily c.sort)
    (FineCut.cornerTup c) :=
  (FineCut.cornerIncl c).comp (FineCut.refIncl c)

/-- **The ambient host product is natural for the codes.** -/
theorem ambMul_hom :
    CodeFamily.Carrier.Hom ((FineCut.ambCarrier c).tensor (FineCut.ambCarrier c)) (FineCut.ambCarrier c)
      (FineCut.ambMul c) := by
  have hI := (FineCut.cornerIncl_tup c).kron (CodeFamily.Carrier.Hom.id (FineCut.strandPair (d := d)))
  have hμ := (CodeFamily.Carrier.Hom.id (FineCut.cornerCarrier c)).kron d.hostProduct_hom
  have h := ((hI.adjoint.kron hI.adjoint).comp (FineCut.tensorMap_hom c)).comp (hμ.comp hI)
  rw [Matrix.mul_assoc] at h
  exact h

theorem cornerTup_kron_iso :
    (FineCut.cornerTup c ⊗ₖ (1 : Matrix (FineProbeLabel S T true × FineProbeLabel S T false)
      (FineProbeLabel S T true × FineProbeLabel S T false) ℂ))ᴴ *
      (FineCut.cornerTup c ⊗ₖ (1 : Matrix (FineProbeLabel S T true × FineProbeLabel S T false)
        (FineProbeLabel S T true × FineProbeLabel S T false) ℂ)) = 1 := by
  rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, FineCut.cornerTup_iso, Matrix.one_mul,
    one_kronecker_one]

theorem ambMul_chart :
    FineCut.ambMul c * (FineCut.hostChart c ⊗ₖ FineCut.hostChart c) =
      FineCut.hostChart c * hostFlatMul c.strands.host := by
  unfold ambMul hostChart
  symm
  rw [Matrix.mul_assoc _ (FineCut.hostOpening c), FineCut.hostOpening_mul]
  simp only [Matrix.mul_assoc]
  rw [← mul_kronecker_mul, ← Matrix.mul_assoc _ (FineCut.cornerTup c ⊗ₖ _), cornerTup_kron_iso, Matrix.one_mul]

/-- **The host product is natural for the codes**: `P_ab m = m Σ_c P_cb ⊗ P_ac`, the passage through the
tensor square passing the first factor first. -/
theorem hostCarrier_mul_hom :
    CodeFamily.Carrier.Hom ((FineCut.hostCarrier c).tensor (FineCut.hostCarrier c)) (FineCut.hostCarrier c)
      (hostFlatMul c.strands.host) := by
  have hJ : CodeFamily.Carrier.Hom (FineCut.hostCarrier c) (FineCut.ambCarrier c) (FineCut.hostChart c) :=
    CodeFamily.Carrier.Hom.restrict (FineCut.ambCarrier c) (FineCut.hostChart c) (FineCut.hostChart_iso c)
      (FineCut.code_keep c)
  have h := ((hJ.kron hJ).comp (FineCut.ambMul_hom c)).comp hJ.adjoint
  rw [FineCut.ambMul_chart, ← Matrix.mul_assoc, FineCut.hostChart_iso, Matrix.one_mul] at h
  exact h

/-- **The host product is natural for the codes**, in blocks. -/
theorem hostCarrier_mul_blocks (s : Bool) (a b : d.codeFamily.X s) :
    passageBlock ((FineCut.hostCarrier c).pass s) a b * hostFlatMul c.strands.host =
      hostFlatMul c.strands.host * ∑ h, passageBlock ((FineCut.hostCarrier c).pass s) h b ⊗ₖ
        passageBlock ((FineCut.hostCarrier c).pass s) a h := by
  have h := FineCut.hostCarrier_mul_hom c s a b
  rw [CodeFamily.Carrier.tensor_pass, passageBlock_successiveCarrierPassage] at h
  exact h

end FineCut

/-! ### The unit -/

section ColKron

variable {A B A' B' : Type} [Fintype A'] [Fintype B']

/-- The column `x ⊗ y`. -/
def colKron (x : Matrix A Unit ℂ) (y : Matrix B Unit ℂ) : Matrix (A × B) Unit ℂ :=
  Matrix.of fun q _ => x q.1 () * y q.2 ()

theorem kron_mul_colKron (M : Matrix A A' ℂ) (N : Matrix B B' ℂ) (x : Matrix A' Unit ℂ) (y : Matrix B' Unit ℂ) :
    (M ⊗ₖ N) * colKron x y = colKron (M * x) (N * y) := by
  ext ⟨a, b⟩ u
  simp only [colKron, Matrix.mul_apply, Matrix.of_apply, kroneckerMap_apply, Fintype.sum_prod_type,
    Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem vecLeft_mul (x : Matrix A Unit ℂ) [Fintype B] [DecidableEq B] (y : Matrix B Unit ℂ) :
    vecLeft (Y := B) x * y = colKron x y := by
  ext ⟨a, b⟩ u
  simp [vecLeft, colKron, Matrix.mul_apply]

end ColKron

namespace FineCut

/-- **The blocks of the passages through the reference fix or kill its unit.** -/
theorem refCarrier_unit (s : Bool) (a b : d.codeFamily.X s) :
    passageBlock ((FineCut.refCarrier c).pass s) a b * c.R.unitCol = if a = b then c.R.unitCol else 0 := by
  rw [FineCut.refCarrier_pass]
  have hu := d.codeFamily.compPass_unit (d.codeFamily.lineCarrier s) c.sort c.R.ι c.R.iso
    (c.R.comm (P := d.codeFamily.lineCarrier s))
  have hun := (c.R.compPass_unitary' (d.codeFamily.lineCarrier s)).1
  set w := c.R.ιᴴ *ᵥ d.codeFamily.frameUnit c.sort with hw
  have hcol : c.R.unitCol = Matrix.of fun i (_ : Unit) => w i := rfl
  have hx : d.codeFamily.compPass (d.codeFamily.lineCarrier s) c.sort c.R.ι *ᵥ
      (fun q : Fin c.k × d.codeFamily.X s => w q.1 * if q.2 = b then 1 else 0) =
      fun q => if q.1 = b then w q.2 else 0 := by
    funext ⟨y', v⟩
    rw [← hu y' v b]
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    exact Finset.sum_congr rfl fun u _ => mul_comm _ _
  have hy : (d.codeFamily.compPass (d.codeFamily.lineCarrier s) c.sort c.R.ι)ᴴ *ᵥ
      (fun q : d.codeFamily.X s × Fin c.k => if q.1 = b then w q.2 else 0) =
      fun q => w q.1 * if q.2 = b then 1 else 0 := by
    rw [← hx, mulVec_mulVec, hun, one_mulVec]
  ext v u
  have h := congrFun hy (v, a)
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, mul_ite, mul_zero] at h
  rw [Finset.sum_eq_single b (fun j _ hj => Finset.sum_eq_zero fun x _ => by split_ifs with h0 <;> first | rfl | exact absurd h0 hj)
    (fun hb => absurd (Finset.mem_univ b) hb)] at h
  simp only [ite_true] at h
  rw [hcol]
  simp only [passageBlock, Matrix.mul_apply, Matrix.of_apply]
  rw [h]
  split_ifs <;> simp

theorem refCarrier_corner_comm (s : Bool) (a b : d.codeFamily.X s) :
    passageBlock ((FineCut.refCarrier c).pass s) a b * (c.V * c.Vᴴ) =
      (c.V * c.Vᴴ) * passageBlock ((FineCut.refCarrier c).pass s) a b := by
  rw [FineCut.refCarrier_pass]
  have hnat := natural_of_passesCarrier c.R.specialDaggerFrobenius
    (c.R.compPass_unitary' (d.codeFamily.lineCarrier s)).2 (fun T hT => c.hV.central T hT)
    (line_passes c.R c.full s c.hV c.hp)
  exact adj_block_comm _ _ (by rw [conjTranspose_mul, conjTranspose_conjTranspose]) hnat a b

/-- **The blocks of the passages through the slot tuples fix or kill the unit of the corner.** -/
theorem tup_unit (s : Bool) (a b : d.codeFamily.X s) :
    passageBlock ((tupCarrier d.codeFamily c.sort).pass s) a b * (FineCut.cornerTup c * (c.Vᴴ * c.R.unitCol)) =
      if a = b then FineCut.cornerTup c * (c.Vᴴ * c.R.unitCol) else 0 := by
  have e : FineCut.cornerTup c * (c.Vᴴ * c.R.unitCol) = c.R.ι * ((c.V * c.Vᴴ) * c.R.unitCol) := by
    simp only [cornerTup, Matrix.mul_assoc]
  rw [e, ← Matrix.mul_assoc, FineCut.refKeep c s a b]
  have hb : c.R.ιᴴ * passageBlock ((tupCarrier d.codeFamily c.sort).pass s) a b * c.R.ι =
      passageBlock ((FineCut.refCarrier c).pass s) a b := rfl
  rw [hb, Matrix.mul_assoc, ← Matrix.mul_assoc _ (c.V * c.Vᴴ), FineCut.refCarrier_corner_comm,
    Matrix.mul_assoc, FineCut.refCarrier_unit]
  split_ifs <;> simp

/-- **The blocks of the passages through the word of the host fix or kill the unit of the host.** -/
theorem amb_unit (s : Bool) (a b : d.codeFamily.X s) :
    passageBlock ((FineCut.ambCarrier c).pass s) a b *
        colKron (FineCut.cornerTup c * (c.Vᴴ * c.R.unitCol)) (FineCodeData.hostUnitMat S T) =
      if a = b then colKron (FineCut.cornerTup c * (c.Vᴴ * c.R.unitCol)) (FineCodeData.hostUnitMat S T) else 0 := by
  rw [FineCut.ambCarrier, CodeFamily.Carrier.tensor_pass, passageBlock_successiveCarrierPassage, Matrix.sum_mul]
  simp only [kron_mul_colKron]
  have hU : ∀ h, passageBlock ((FineCut.strandPair (d := d)).pass s) a h * FineCodeData.hostUnitMat S T =
      if a = h then FineCodeData.hostUnitMat S T else 0 := fun h => by
    rw [d.hostUnitMat_hom s a h, CodeFamily.Carrier.unitC_block]
    split_ifs <;> simp
  simp only [hU, FineCut.tup_unit]
  rw [Finset.sum_eq_single a]
  · split_ifs <;> first | rfl | (exfalso; tauto) | (ext; simp [colKron])
  · intro h _ hh
    split_ifs <;> first | (exfalso; tauto) | (ext; simp [colKron])
  · exact fun ha => absurd (Finset.mem_univ a) ha

end FineCut

namespace FineCut

/-- **The unit of the host in the coordinates of the opening of the word of the two strands**:
`Φ u = (Vᴴ η) ⊗ u₀`, `u₀` the unit of the fine host. -/
theorem hostOpening_unit :
    FineCut.hostOpening c * hostFlatUnit c.strands.host =
      colKron (c.Vᴴ * c.R.unitCol) (FineCodeData.hostUnitMat S T) := by
  have h := d.fineLabelOpening_unit c.R c.hV c.hp c.pass c.hk c.full c.vacR c.vacL c.hzR c.hzL c.hmin
  have hih : BimCat.mat (FineCut.pairIso c).hom * BimCat.mat (FineCut.pairIso c).inv = 1 := by
    have h' := congrArg BimCat.mat (FineCut.pairIso c).inv_hom_id
    rw [BimCat.mat_comp, BimCat.mat_id] at h'
    exact h'
  have e : BimCat.mat (FineCut.pairIso c).hom * (d.fineLabelOpening c.R c.hV c.hp c.pass * FineCodeData.hostUnitMat S T) =
      colKron (c.Vᴴ * c.R.unitCol) (FineCodeData.hostUnitMat S T) := by
    rw [FineCodeData.fineLabelOpening, labelOpening, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hih, Matrix.one_mul,
      labelSeed]
    exact vecLeft_mul _ _
  rw [h] at e
  exact e

/-- **The blocks of the passages of the fine codes through the host fix or kill its unit.** -/
theorem hostCarrier_unit_blocks (s : Bool) (a b : d.codeFamily.X s) :
    passageBlock ((FineCut.hostCarrier c).pass s) a b * hostFlatUnit c.strands.host =
      if a = b then hostFlatUnit c.strands.host else 0 := by
  have hJu : FineCut.hostChart c * hostFlatUnit c.strands.host =
      colKron (FineCut.cornerTup c * (c.Vᴴ * c.R.unitCol)) (FineCodeData.hostUnitMat S T) := by
    rw [FineCut.hostChart, Matrix.mul_assoc, FineCut.hostOpening_unit, kron_mul_colKron, Matrix.one_mul]
  show (FineCut.hostChart c)ᴴ * passageBlock ((FineCut.ambCarrier c).pass s) a b * FineCut.hostChart c *
    hostFlatUnit c.strands.host = _
  simp only [Matrix.mul_assoc]
  rw [hJu, FineCut.amb_unit, ← hJu]
  split_ifs
  · rw [← Matrix.mul_assoc, FineCut.hostChart_iso, Matrix.one_mul]
  · rw [Matrix.mul_zero]

end FineCut

namespace FineCut

/-- **The unit of the host is natural for the codes.** -/
theorem hostCarrier_unit_hom :
    CodeFamily.Carrier.Hom (CodeFamily.Carrier.unitC d.codeFamily) (FineCut.hostCarrier c)
      (hostFlatUnit c.strands.host) := fun s a b => by
  rw [FineCut.hostCarrier_unit_blocks, CodeFamily.Carrier.unitC_block]
  split_ifs <;> simp

/-- **The coproduct of the host is natural for the codes.** -/
theorem hostCarrier_comul_hom :
    CodeFamily.Carrier.Hom (FineCut.hostCarrier c) ((FineCut.hostCarrier c).tensor (FineCut.hostCarrier c))
      (hostFlatMul c.strands.host)ᴴ :=
  (FineCut.hostCarrier_mul_hom c).adjoint

/-- **The counit of the host is natural for the codes.** -/
theorem hostCarrier_counit_hom :
    CodeFamily.Carrier.Hom (FineCut.hostCarrier c) (CodeFamily.Carrier.unitC d.codeFamily)
      (hostFlatUnit c.strands.host)ᴴ :=
  (FineCut.hostCarrier_unit_hom c).adjoint

end FineCut

end SymPlGH.Paper.Section15
