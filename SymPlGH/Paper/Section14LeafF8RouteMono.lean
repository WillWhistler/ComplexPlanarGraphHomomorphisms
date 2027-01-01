module

public import SymPlGH.Paper.Section14RouteExchangeSwap
public import SymPlGH.Paper.Section14LeafF8Strands
public import SymPlGH.Paper.Section14LeafF8SideAlgebraEq
public import SymPlGH.Paper.Section14LeafF8SideAlgebraRight

/-!
# For `F₈` the four label wires pass each other by the exchange (Section 14)

Section 14, the paragraph on `F₈`, "The label wires": "The four wires pass each other by the exchange". For the
Fourier matrix `F₈` every passage of a code through the left colour wire has blocks that are invariant under the
translation of the colours (circulant matrices): the passage of the right code is built from the crossings of the
Fourier matrix, whose blocks `⅛ ζ^{t(x-b)(y-z)}` depend on `x - b` only; the passage `c_t` of the class code is
`¼ ∑_d i^{t d (J'-J)} R_d`; the own passage of the left code has Schur products of its atoms as blocks. The atoms of
the left code are circulant, the algebra of the left side being `span{I, X², X⁴, X⁶}`. Circulant matrices commute,
so every exchange of `Q_L` is the exchange of the wires. The class code passes the right colour wire by the
exchange, so its exchanges with `Q_R` and with itself are the exchange of the wires; the atoms of the right code are
circulant too, the algebra of the right side being `span{I, Y², Y⁴, Y⁶}`, which gives the self-exchange of `Q_R`.

* `Circ`, `circ_comm`: circulant matrices of `ℤ/8` and their commutation.
* `routeExchange_swap_F8`: every exchange of the entrance of the route is the exchange of the wires.
* `mono_F8`: the fused crossing of the route is the exchange on distinct fused points (`Permit.Mono`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.LeafF8

open SymPlGH.TwoSorted SymPlGH.Envelope FieldReaderCycle SymPlGH.CopyPartition SymPlGH.Record.Direct
  SymPlGH.Evaluation.Frames
open scoped Matrix

section Circulant

/-- **A circulant matrix** of the colours `ℤ/8`: its entries are invariant under the translation of both indices. -/
def Circ (M : Matrix (Fin 8) (Fin 8) ℂ) : Prop := ∀ x y : Fin 8, M (x + 1) (y + 1) = M x y

theorem sub_one_val_succ : ∀ y : Fin 8, y ≠ 0 → (y - 1).val + 1 = y.val := by decide

theorem Circ.apply_eq {M : Matrix (Fin 8) (Fin 8) ℂ} (h : Circ M) (x y : Fin 8) : M x y = M (x - y) 0 := by
  have key : ∀ k : ℕ, ∀ x y : Fin 8, y.val = k → M x y = M (x - y) 0 := by
    intro k
    induction k with
    | zero =>
      intro x y hy
      have : y = 0 := Fin.ext hy
      subst this
      simp
    | succ k ih =>
      intro x y hy
      have hy0 : y ≠ 0 := fun h0 => by simp [h0] at hy
      have hk : (y - 1).val = k := by have := sub_one_val_succ y hy0; omega
      calc M x y = M ((x - 1) + 1) ((y - 1) + 1) := by rw [sub_add_cancel, sub_add_cancel]
        _ = M (x - 1) (y - 1) := h _ _
        _ = M (x - 1 - (y - 1)) 0 := ih _ _ hk
        _ = M (x - y) 0 := by congr 1; abel
  exact key _ x y rfl

/-- **Circulant matrices commute.** -/
theorem circ_comm {M N : Matrix (Fin 8) (Fin 8) ℂ} (hM : Circ M) (hN : Circ N) : M * N = N * M := by
  ext x y
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine Fintype.sum_equiv (Equiv.subLeft (x + y)) _ _ fun z => ?_
  simp only [Equiv.subLeft_apply]
  rw [hM.apply_eq, hN.apply_eq, hN.apply_eq x, hM.apply_eq (x + y - z)]
  rw [mul_comm]
  congr 2 <;> abel

theorem circ_mul {M N : Matrix (Fin 8) (Fin 8) ℂ} (hM : Circ M) (hN : Circ N) : Circ (M * N) := by
  intro x y
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine Fintype.sum_equiv (Equiv.subRight 1) _ _ fun z => ?_
  simp only [Equiv.subRight_apply]
  have hz : z = (z - 1) + 1 := by abel
  conv_lhs => rw [hz]
  rw [hM, hN]

theorem circ_add {M N : Matrix (Fin 8) (Fin 8) ℂ} (hM : Circ M) (hN : Circ N) : Circ (M + N) := by
  intro x y
  simp [hM x y, hN x y]

theorem circ_smul {M : Matrix (Fin 8) (Fin 8) ℂ} (c : ℂ) (hM : Circ M) : Circ (c • M) := by
  intro x y
  simp [hM x y]

theorem circ_zero : Circ 0 := fun _ _ => rfl

theorem circ_X2_iff : ∀ (k : ZMod 4) (x y : Fin 8),
    (zc (y + 1) = zc (x + 1) + tr k ↔ zc y = zc x + tr k) := by decide

theorem circ_X2 (k : ZMod 4) : Circ (X2 k) := by
  intro x y
  simp only [X2]
  rw [if_congr (circ_X2_iff k x y) rfl rfl]

theorem circ_of_mem_span {M : Matrix (Fin 8) (Fin 8) ℂ} (h : M ∈ Submodule.span ℂ (Set.range X2)) : Circ M := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    exact circ_X2 k
  | zero => exact circ_zero
  | add x y _ _ hx hy => exact circ_add hx hy
  | smul a x _ hx => exact circ_smul a hx

/-- **The passages invariant under the translation of the host colours**: every block is circulant. -/
def HostInv {U : Type} (P : Matrix (Fin 8 × U) (U × Fin 8) ℂ) : Prop :=
  ∀ (x y : Fin 8) (u u' : U), P (x + 1, u) (u', y + 1) = P (x, u) (u', y)

theorem HostInv.circ {U : Type} {P : Matrix (Fin 8 × U) (U × Fin 8) ℂ} (h : HostInv P) (k i : U) :
    Circ (passageBlock P k i) := fun x y => h x y k i

theorem hostInv_successive {U S : Type} [Fintype U] [Fintype S] {A : Matrix (Fin 8 × U) (U × Fin 8) ℂ}
    {B : Matrix (Fin 8 × S) (S × Fin 8) ℂ} (hA : HostInv A) (hB : HostInv B) :
    HostInv (successiveCablePassage A B) := by
  intro x y u u'
  exact circ_mul (hA.circ u.1 u'.1) (hB.circ u.2 u'.2) x y

theorem hostInv_restrict_adjoint {X' Y : Type} [Fintype X'] [Fintype Y] [DecidableEq Y]
    (J : Matrix X' Y ℂ) (S : Matrix (Fin 8 × X') (X' × Fin 8) ℂ) (hS : HostInv S) :
    HostInv (restrictProbePassage J Sᴴ)ᴴ := by
  intro x y u u'
  have hb : passageBlock Sᴴ (y + 1) (x + 1) = passageBlock Sᴴ y x := by
    ext a b
    simp only [passageBlock, Matrix.conjTranspose_apply]
    rw [hS]
  simp only [Matrix.conjTranspose_apply, restrictProbePassage, Matrix.of_apply, hb]

theorem natCast_val_succ : ∀ x : Fin 8, (((x + 1 : Fin 8).val : ℕ) : ZMod 8) = ((x.val : ℕ) : ZMod 8) + 1 := by
  decide

theorem hostInv_crossing (t : ZMod 8) (H : Matrix (Fin 8) (Fin 8) ℂ) (hH : ∀ i j : Fin 8, H i j = e (t * i.val * j.val)) :
    HostInv (checkerboardSourceCrossing H) := by
  intro x y u u'
  simp only [checkerboardSourceCrossing, Matrix.of_apply, checkerboardEncoderPhase_apply, hH, star_e, star_mul',
    star_star, natCast_val_succ]
  simp only [mul_assoc, ← e_add]
  congr 2
  ring

end Circulant

section Route

variable {P₀ : Presentation 8 8} {R₀ : ResiduePalette P₀} {D : FramedProductData P₀ R₀} {period phasePeriod : ℕ}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin 8 ↪ Fin 8 ⊕ Fin 8) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour 8 8) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}

local notation "Ty" => EntranceCodeType D (L := L) (T := T) DR

/-- The entries of the opposite current passage. -/
theorem oppositePassage_apply {M : Type} [Fintype M] (scale : ℂ) (J : Matrix (Fin 8 × Fin 8) M ℂ) (m : M) (c c' : Fin 8)
    (m' : M) :
    checkerboardCurrentOppositePassage scale J (m, c) (c', m') = star (scale * J (c', c) m) * (scale * J (c', c) m') := by
  simp only [checkerboardCurrentOppositePassage, checkerboardCurrentRightChart, checkerboardCurrentLeftChart,
    Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul]
  rw [Finset.sum_eq_single c']
  · rw [Finset.sum_eq_single c]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  · intro b _ hb
    refine Finset.sum_eq_zero fun d _ => ?_
    simp [Ne.symm hb]
  · simp

/-- **The own passage of a code with circulant atoms is invariant under the translation of the colours.** -/
theorem hostInv_own {side : Bool} {colour : Fin 8 ↪ Fin 8 ⊕ Fin 8}
    {Q : NativeUniformCodeModel D.residuePalette side colour D.presentation.field.complexEmbedding} (B : NativeBankShoreData Q)
    (atoms : ∀ a, Circ (Q.split.codeAtom a)) : HostInv B.originalOwnCodePassage := by
  intro x y u u'
  simp only [NativeBankShoreData.originalOwnCodePassage, Matrix.conjTranspose_apply, oppositePassage_apply]
  simp only [NativeUniformCodeModel.codeAtomProbeChart, NativeUniformCodeModel.codeAtomMatrix, Matrix.smul_apply,
    Matrix.of_apply, smul_eq_mul, atoms _ x y]

set_option maxHeartbeats 1000000 in
theorem source_matrix_F8 (fourier : ∀ x y : Fin 8, D.presentation.field.complexEmbedding (D.presentation.block x y) = e (x.val * y.val))
    (t : NativeSourceUnit period phasePeriod) (i j : Fin 8) :
    (C.source DL.control t).matrix i j = e ((t.val.val : ZMod 8) * i.val * j.val) := by
  show D.presentation.field.complexEmbedding (D.presentation.block i j ^ t.val.val) = _
  rw [map_pow, fourier, e_pow]
  congr 1
  ring

/-- **The passage of the right code through the left strand is invariant under the translation of the colours.** -/
theorem hostInv_codeStrandL_right (fourier : ∀ x y : Fin 8, D.presentation.field.complexEmbedding (D.presentation.block x y) = e (x.val * y.val))
    (t : NativeSourceUnit period phasePeriod) : HostInv (codeStrandL D DL DR C t .right) := by
  have hS := hostInv_successive (hostInv_crossing _ _ (source_matrix_F8 (C := C) (DL := DL) fourier t))
    (hostInv_crossing _ _ (source_matrix_F8 (C := C) (DL := DL) fourier t))
  have hdef : codeStrandL D DL DR C t .right = (restrictProbePassage (T.codeAtomProbeChart DR.root)
      (successiveCablePassage (checkerboardSourceCrossing (C.source DL.control t).matrix)
        (checkerboardSourceCrossing (C.source DL.control t).matrix))ᴴ)ᴴ := rfl
  rw [hdef]
  exact hostInv_restrict_adjoint _ _ hS

/-- **The passage `c_t` of the class code through the left strand is invariant under the translation of the
colours.** -/
theorem hostInv_codeStrandL_class (fourier : ∀ x y : Fin 8, D.presentation.field.complexEmbedding (D.presentation.block x y) = e (x.val * y.val))
    (t : NativeSourceUnit period phasePeriod) : HostInv (codeStrandL D DL DR C t .classCode) := by
  intro f x J' J
  rw [codeStrandL_classCode_F8 D DL DR C fourier, codeStrandL_classCode_F8 D DL DR C fourier]
  have par : ∀ x f : Fin 8, ((x + 1 : Fin 8).val + (f + 1 : Fin 8).val) % 2 = (x.val + f.val) % 2 := by decide
  rw [par, natCast_val_succ, natCast_val_succ]
  congr 3
  ring

variable (hL2 : D.residuePalette.leftOrder = 2) (hR2 : D.residuePalette.rightOrder = 2)
  (gL : ∀ i, Even (D.residuePalette.left_grade i)) (gR : ∀ i, Even (D.residuePalette.right_grade i))
  (fL : ∀ i (x : Fin 8), D.presentation.field.complexEmbedding (D.presentation.leftFields.get i (x + 4)) = D.presentation.field.complexEmbedding (D.presentation.leftFields.get i x))
  (fR : ∀ i (x : Fin 8), D.presentation.field.complexEmbedding (D.presentation.rightFields.get i (x + 4)) = D.presentation.field.complexEmbedding (D.presentation.rightFields.get i x))
  (fourier : ∀ x y : Fin 8, D.presentation.field.complexEmbedding (D.presentation.block x y) = e (x.val * y.val))

include hL2 hR2 gL gR fL fR fourier in
/-- **The atoms of the left code of `F₈` are circulant** (the algebra of the left side is `span{I, X², X⁴, X⁶}`). -/
theorem leftAtoms_circ (X : RouteEntrance D DL DR C) (a : Fin L.split.blockCount) : Circ (L.split.codeAtom a) := by
  have h := sideAlgebra_eq hL2 hR2 gL gR fL fR fourier (X.finite _ _) L
  have mem := L.codeAtoms.atom_mem a
  rw [h] at mem
  exact circ_of_mem_span mem

include hL2 hR2 gL gR fL fR fourier in
/-- **The atoms of the right code of `F₈` are circulant** (the algebra of the right side is `span{I, Y², Y⁴, Y⁶}`). -/
theorem rightAtoms_circ (X : RouteEntrance D DL DR C) (a : Fin T.split.blockCount) : Circ (T.split.codeAtom a) := by
  have h := sideAlgebra_eq_right hL2 hR2 gL gR fL fR (fourier := fourier) (X.finite _ _) T
  have mem := T.codeAtoms.atom_mem a
  rw [h] at mem
  exact circ_of_mem_span mem

include hL2 hR2 gL gR fL fR fourier in
/-- **Every exchange of `Q_L` at the entrance of the route of `F₈` is the exchange of the wires.** -/
theorem left_exchange_swap_F8 (X : RouteEntrance D DL DR C) (t : EntranceCode) :
    (X.ex .left t).exchange = swapM (Ty .left) (Ty t) := by
  obtain ⟨V, hV⟩ := exists_typedCodeProbes_left D DL DR C X.fixed (nativeSourceOne C.large)
  have atoms := leftAtoms_circ hL2 hR2 gL gR fL fR fourier X
  refine X.left_exchange_eq_swap t (V t) fun k i a => ?_
  refine circ_comm ?_ (atoms a)
  rw [hV t]
  cases t
  · exact (hostInv_codeStrandL_right fourier _).circ k i
  · exact (hostInv_own DL atoms).circ k i
  · exact (hostInv_codeStrandL_class fourier _).circ k i

include fourier in
/-- **The exchange of `Q_R` through the class code at the entrance of the route of `F₈` is the exchange of the
wires**: the class code passes the right colour wire by the exchange. -/
theorem right_class_exchange_swap_F8 (X : RouteEntrance D DL DR C) :
    (X.ex .right .classCode).exchange = swapM (Ty .right) (Ty .classCode) := by
  obtain ⟨V, hV⟩ := exists_typedCodeProbes_right D DL DR C X.fixed (nativeSourceOne C.large)
  refine X.right_exchange_eq_swap .classCode (V .classCode) fun k i a => ?_
  have hb : passageBlock (V .classCode).passage k i = if k = i then 1 else 0 := by
    ext u u₂
    rw [hV .classCode]
    simp only [passageBlock]
    rw [codeStrandR_classCode_F8 D DL DR C fourier]
    by_cases e : k = i
    · subst e
      simp [Matrix.one_apply]
    · simp [e, Ne.symm e]
  rw [hb]
  split_ifs <;> simp

include fourier in
/-- **The self-exchange of the class code at the entrance of the route of `F₈` is the exchange of the wires.** -/
theorem class_exchange_swap_F8 (X : RouteEntrance D DL DR C) :
    (X.ex .classCode .classCode).exchange = swapM (Ty .classCode) (Ty .classCode) := by
  rw [X.class_exchange_eq]
  have g : reverseEndCoarsePassage (rightPowerRightMatrix D.presentation.field.complexEmbedding DR.control.conjugate C.fine C.baseStart.val
      C.baseFinish.val) = swapM (Fin 8) (Ty .classCode) := by
    have h : (codeStrandR D DL DR C (nativeSourceOne C.large) .classCode) = swapM (Ty .classCode) (Fin 8) := by
      ext ⟨u, c⟩ ⟨c', u₂⟩
      rw [codeStrandR_classCode_F8 D DL DR C fourier]
      simp [swapM, and_comm]
    have h' := congrArg Matrix.conjTranspose h
    simp only [codeStrandR, Matrix.conjTranspose_conjTranspose, swapM_conjTranspose] at h'
    exact h'
  rw [g]
  exact rightCarryClassPassage_swapM _ (NativeCarryChart.neutralChart_isometry _)

include hL2 hR2 gL gR fL fR fourier in
/-- **Every exchange of the entrance of the route of `F₈` is the exchange of the wires** (Section 14, "The four wires
pass each other by the exchange"). -/
theorem routeExchange_swap_F8 (X : RouteEntrance D DL DR C)
    (s t : EntranceCode) : (X.ex s t).exchange = swapM (Ty s) (Ty t) := by
  have rightAtoms := rightAtoms_circ hL2 hR2 gL gR fL fR fourier X
  have LL := left_exchange_swap_F8 hL2 hR2 gL gR fL fR fourier X
  have RD := right_class_exchange_swap_F8 fourier X
  have RR : (X.ex .right .right).exchange = swapM (Ty .right) (Ty .right) := by
    obtain ⟨V, hV⟩ := exists_typedCodeProbes_right D DL DR C X.fixed (nativeSourceOne C.large)
    refine X.right_exchange_eq_swap .right (V .right) fun k i a => ?_
    refine circ_comm ?_ (rightAtoms a)
    rw [hV .right]
    exact (hostInv_own DR rightAtoms).circ k i
  cases s <;> cases t
  · exact RR
  · exact X.exchange_eq_swap_of_opposite .left .right (LL .right)
  · exact RD
  · exact LL .right
  · exact LL .left
  · exact LL .classCode
  · exact X.exchange_eq_swap_of_opposite .right .classCode RD
  · exact X.exchange_eq_swap_of_opposite .left .classCode (LL .classCode)
  · exact class_exchange_swap_F8 fourier X

end Route

end SymPlGH.Paper.LeafF8
