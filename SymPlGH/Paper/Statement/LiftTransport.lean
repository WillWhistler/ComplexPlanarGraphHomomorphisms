module

public import SymPlGH.Paper.Statement.Defs
public import SymPlGH.Assembly.Sheet

@[expose] public section

attribute [local simp] Function.swap

/-!
# Twinned Hadamard matrices over the algebraic numbers and periodic lifts

A twinned Hadamard matrix over `Qbar` (`Defs`) and the periodic lift of the
library (`OrdinaryLift`, `PeriodicLift`, Section 2)
are the same shape read in two places. An embedding `φ : Qbar →+* ℂ` carries
the first to the second: roots of unity go to roots of unity, whose conjugates
are their inverses, so the identity `∑ k, H a k * (H b k)⁻¹ = m δ a b` becomes
`H H* = m I`. Conversely every complex root of unity is the image of one in
`Qbar` (a primitive root of each order exists there), the scalar is a quotient
of entries, and the identities pull back along the injective `φ`.

Every complex embedding of an exact field factors through `intoQbar`
(`exists_qbar_complex`), so a twinned Hadamard matrix is a periodic lift at
every complex embedding of its field.
-/

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Assembly

/-- The conjugate of a complex root of unity is its inverse. -/
theorem star_eq_inv_of_pow_eq_one {z : ℂ} {n : ℕ} (hn : 0 < n) (h : z ^ n = 1) :
    star z = z⁻¹ := by
  have hz : ‖z‖ = 1 := Complex.norm_eq_one_of_pow_eq_one h hn.ne'
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne'] at h
    exact zero_ne_one h
  have hm : z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    simp
  exact (eq_inv_of_mul_eq_one_right hm)

/-- An embedding carries the Hadamard identity of a matrix with root-of-unity
entries to `H H* = m I`. -/
theorem IsButsonHadamard.map (φ : Qbar →+* ℂ) {m : ℕ} {H : Matrix (Fin m) (Fin m) Qbar}
    (hH : IsButsonHadamard H) :
    H.map φ * (H.map φ).conjTranspose = (m : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) := by
  ext a b
  have hc : ∀ k, star (φ (H b k)) = φ (H b k)⁻¹ := fun k => by
    obtain ⟨n, hn, h⟩ := (hH.1 b k).map φ
    rw [map_inv₀]
    exact star_eq_inv_of_pow_eq_one hn h
  have hs := congrArg φ (hH.2 a b)
  rw [map_sum] at hs
  simp only [map_mul] at hs
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply, hc, hs,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

/-- **A twinned Hadamard matrix is an ordinary periodic lift** at every
embedding of the algebraic numbers. -/
def TwinnedHadamard.toOrdinaryLift {q : ℕ} {M : Fin q → Fin q → Qbar} (L : TwinnedHadamard M)
    (φ : Qbar →+* ℂ) : OrdinaryLift fun x y => φ (M x y) where
  order := L.order
  order_pos := L.order_pos
  rowClass := L.twinClass
  colClass := L.twinClass
  rowSize := L.twinSize
  colSize := L.twinSize
  rowSize_pos := L.twinSize_pos
  colSize_pos := L.twinSize_pos
  row_card := L.twinClass_card
  col_card := L.twinClass_card
  scale := φ L.scale
  scale_ne_zero := (map_ne_zero φ).2 L.scale_ne_zero
  rowPhase x := φ (L.phase x)
  colPhase x := φ (L.phase x)
  core := L.core.map φ
  rowPhase_torsion x := (L.phase_root x).map φ
  colPhase_torsion y := (L.phase_root y).map φ
  core_torsion a b := (L.core_hadamard.1 a b).map φ
  hadamard := L.core_hadamard.map φ
  entry x y := by
    rw [L.entry]
    simp only [map_mul, Matrix.map_apply]
  class_eq := rfl
  phase_eq := rfl
  core_symmetric := by
    ext a b
    simp only [Matrix.transpose_apply, Matrix.map_apply, L.core_symmetric]

/-- **A twinned Hadamard block is a periodic lift** at every embedding of the
algebraic numbers. -/
def TwinnedHadamardBlock.toPeriodicLift {l r : ℕ} {B : Fin l → Fin r → Qbar}
    (L : TwinnedHadamardBlock B) (φ : Qbar →+* ℂ) : PeriodicLift fun x y => φ (B x y) where
  order := L.order
  order_pos := L.order_pos
  rowClass := L.rowClass
  colClass := L.colClass
  rowSize := L.rowSize
  colSize := L.colSize
  rowSize_pos := L.rowSize_pos
  colSize_pos := L.colSize_pos
  row_card := L.rowClass_card
  col_card := L.colClass_card
  scale := φ L.scale
  scale_ne_zero := (map_ne_zero φ).2 L.scale_ne_zero
  rowPhase x := φ (L.rowPhase x)
  colPhase y := φ (L.colPhase y)
  core := L.core.map φ
  rowPhase_torsion x := (L.rowPhase_root x).map φ
  colPhase_torsion y := (L.colPhase_root y).map φ
  core_torsion a b := (L.core_hadamard.1 a b).map φ
  hadamard := L.core_hadamard.map φ
  entry x y := by
    rw [L.entry]
    simp only [map_mul, Matrix.map_apply]

/-! ### Back from the complex numbers -/

/-- Every complex root of unity is the image of a root of unity of `Qbar`. -/
theorem exists_root_preimage (φ : Qbar →+* ℂ) {z : ℂ} (h : ∃ n, 0 < n ∧ z ^ n = 1) :
    ∃ w : Qbar, IsRootOfUnity w ∧ φ w = z := by
  obtain ⟨n, hn, hz⟩ := h
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Qbar n
  obtain ⟨i, -, hi⟩ := (hζ.map_of_injective φ.injective).eq_pow_of_pow_eq_one hz
  refine ⟨ζ ^ i, ⟨n, hn, ?_⟩, by rw [map_pow, hi]⟩
  rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]

/-- The class of an index of positive size is inhabited. -/
theorem exists_mem_class {k o s : ℕ} (ho : 0 < o) (hs : 0 < s) (c : Fin k → Fin o)
    (hc : ∀ a, Fintype.card {x // c x = a} = s) : ∃ x : Fin k, c x = ⟨0, ho⟩ := by
  have : 0 < Fintype.card {x // c x = ⟨0, ho⟩} := by rw [hc]; exact hs
  obtain ⟨⟨x, hx⟩⟩ := Fintype.card_pos_iff.mp this
  exact ⟨x, hx⟩

/-- The Hadamard identity pulls back along an embedding. -/
theorem isButsonHadamard_of_map (φ : Qbar →+* ℂ) {m : ℕ} {H : Matrix (Fin m) (Fin m) Qbar}
    (root : ∀ a b, IsRootOfUnity (H a b))
    (had : H.map φ * (H.map φ).conjTranspose = (m : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)) :
    IsButsonHadamard H := by
  refine ⟨root, fun a b => φ.injective ?_⟩
  have e := congrFun (congrFun had a) b
  have hc : ∀ k, star (φ (H b k)) = φ (H b k)⁻¹ := fun k => by
    obtain ⟨n, hn, h⟩ := (root b k).map φ
    rw [map_inv₀]
    exact star_eq_inv_of_pow_eq_one hn h
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply, hc,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at e
  rw [map_sum]
  simp only [map_mul]
  rw [e]
  split_ifs <;> simp

/-- **An ordinary periodic lift of the image of a matrix is a twinned Hadamard
matrix.** -/
theorem nonempty_twinnedHadamard_of_lift (φ : Qbar →+* ℂ) {q : ℕ} {M : Fin q → Fin q → Qbar}
    (L : OrdinaryLift fun x y => φ (M x y)) : Nonempty (TwinnedHadamard M) := by
  have hcore : ∀ a b, ∃ w, IsRootOfUnity w ∧ φ w = L.core a b := fun a b =>
    exists_root_preimage φ (L.core_torsion a b)
  have hphase : ∀ x, ∃ w, IsRootOfUnity w ∧ φ w = L.rowPhase x := fun x =>
    exists_root_preimage φ (L.rowPhase_torsion x)
  choose H hHroot hHval using hcore
  choose θ hθroot hθval using hphase
  obtain ⟨x₀, -⟩ := exists_mem_class L.order_pos L.rowSize_pos L.rowClass L.row_card
  have hcol : ∀ y, L.colPhase y = L.rowPhase y := fun y => by rw [L.phase_eq]
  have hcls : ∀ y, L.colClass y = L.rowClass y := fun y => by rw [L.class_eq]
  have hd : θ x₀ * θ x₀ * H (L.rowClass x₀) (L.rowClass x₀) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (hθroot x₀).ne_zero (hθroot x₀).ne_zero) (hHroot _ _).ne_zero
  have hdφ : φ (θ x₀ * θ x₀ * H (L.rowClass x₀) (L.rowClass x₀)) ≠ 0 := (map_ne_zero φ).2 hd
  set s := M x₀ x₀ / (θ x₀ * θ x₀ * H (L.rowClass x₀) (L.rowClass x₀)) with hs
  have hsφ : φ s = L.scale := by
    rw [hs, map_div₀, div_eq_iff hdφ]
    have := L.entry x₀ x₀
    simp only [map_mul, hθval, hHval, hcol, hcls] at this ⊢
    rw [this]
    ring
  have hentry : ∀ x y, M x y = s * θ x * θ y * H (L.rowClass x) (L.rowClass y) := fun x y => by
    apply φ.injective
    have := L.entry x y
    simp only [map_mul, hθval, hHval, hsφ, hcol, hcls] at this ⊢
    exact this
  have hsym : ∀ a b, H a b = H b a := fun a b => by
    apply φ.injective
    rw [hHval, hHval]
    have := congrFun (congrFun L.core_symmetric b) a
    simpa [Matrix.transpose_apply] using this
  have hButson : IsButsonHadamard (Matrix.of H) := by
    refine isButsonHadamard_of_map φ hHroot ?_
    have e : (Matrix.of H).map φ = L.core := by
      ext a b
      exact hHval a b
    rw [e]
    exact L.hadamard
  refine ⟨{
      order := L.order
      order_pos := L.order_pos
      core := Matrix.of H
      core_hadamard := hButson
      core_symmetric := hsym
      twinClass := L.rowClass
      twinSize := L.rowSize
      twinSize_pos := L.rowSize_pos
      twinClass_card := L.row_card
      scale := s
      scale_ne_zero := ?_
      phase := θ
      phase_root := hθroot
      entry := hentry }⟩
  intro h0
  apply L.scale_ne_zero
  rw [← hsφ, h0, map_zero]

/-- **A periodic lift of the image of a rectangular block is a twinned
Hadamard block.** -/
theorem nonempty_twinnedHadamardBlock_of_lift (φ : Qbar →+* ℂ) {l r : ℕ}
    {B : Fin l → Fin r → Qbar} (L : PeriodicLift fun x y => φ (B x y)) :
    Nonempty (TwinnedHadamardBlock B) := by
  have hcore : ∀ a b, ∃ w, IsRootOfUnity w ∧ φ w = L.core a b := fun a b =>
    exists_root_preimage φ (L.core_torsion a b)
  have hrow : ∀ x, ∃ w, IsRootOfUnity w ∧ φ w = L.rowPhase x := fun x =>
    exists_root_preimage φ (L.rowPhase_torsion x)
  have hcolp : ∀ y, ∃ w, IsRootOfUnity w ∧ φ w = L.colPhase y := fun y =>
    exists_root_preimage φ (L.colPhase_torsion y)
  choose H hHroot hHval using hcore
  choose α hαroot hαval using hrow
  choose β hβroot hβval using hcolp
  obtain ⟨x₀, -⟩ := exists_mem_class L.order_pos L.rowSize_pos L.rowClass L.row_card
  obtain ⟨y₀, -⟩ := exists_mem_class L.order_pos L.colSize_pos L.colClass L.col_card
  have hd : α x₀ * β y₀ * H (L.rowClass x₀) (L.colClass y₀) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (hαroot x₀).ne_zero (hβroot y₀).ne_zero) (hHroot _ _).ne_zero
  have hdφ : φ (α x₀ * β y₀ * H (L.rowClass x₀) (L.colClass y₀)) ≠ 0 := (map_ne_zero φ).2 hd
  set s := B x₀ y₀ / (α x₀ * β y₀ * H (L.rowClass x₀) (L.colClass y₀)) with hs
  have hsφ : φ s = L.scale := by
    rw [hs, map_div₀, div_eq_iff hdφ]
    have := L.entry x₀ y₀
    simp only [map_mul, hαval, hβval, hHval] at this ⊢
    rw [this]
    ring
  have hentry : ∀ x y, B x y = s * α x * β y * H (L.rowClass x) (L.colClass y) := fun x y => by
    apply φ.injective
    have := L.entry x y
    simp only [map_mul, hαval, hβval, hHval, hsφ] at this ⊢
    exact this
  have hButson : IsButsonHadamard (Matrix.of H) := by
    refine isButsonHadamard_of_map φ hHroot ?_
    have e : (Matrix.of H).map φ = L.core := by
      ext a b
      exact hHval a b
    rw [e]
    exact L.hadamard
  refine ⟨{
      order := L.order
      order_pos := L.order_pos
      core := Matrix.of H
      core_hadamard := hButson
      rowClass := L.rowClass
      colClass := L.colClass
      rowSize := L.rowSize
      colSize := L.colSize
      rowSize_pos := L.rowSize_pos
      colSize_pos := L.colSize_pos
      rowClass_card := L.row_card
      colClass_card := L.col_card
      scale := s
      scale_ne_zero := ?_
      rowPhase := α
      colPhase := β
      rowPhase_root := hαroot
      colPhase_root := hβroot
      entry := hentry }⟩
  intro h0
  apply L.scale_ne_zero
  rw [← hsφ, h0, map_zero]

/-! ### Every complex embedding of an exact field -/

/-- Every complex embedding of an exact field factors through its embedding
into the algebraic numbers. -/
theorem exists_qbar_complex (F : ExactFieldPresentation) (σ : F.K →+* ℂ) :
    ∃ φ : Qbar →+* ℂ, ∀ x, φ (F.intoQbar x) = σ x := by
  let _ : Algebra F.K Qbar := F.intoQbar.toAlgebra
  let _ : Algebra F.K ℂ := σ.toAlgebra
  have : IsScalarTower ℚ F.K Qbar := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  have : Algebra.IsAlgebraic F.K Qbar := Algebra.IsAlgebraic.tower_top (K := ℚ) F.K
  exact ⟨(IsAlgClosed.lift (R := F.K) (S := Qbar) (M := ℂ)).toRingHom, fun x =>
    (IsAlgClosed.lift (R := F.K) (S := Qbar) (M := ℂ)).commutes x⟩

/-! ### The sheets of the library -/

/-- **The matrix of a presentation is a twinned Hadamard matrix exactly when
its ordinary edge is a sheet** (a periodic lift at the fixed complex
embedding of its field). -/
theorem isTwinnedHadamard_iff_isSheet {q : ℕ} (P : Presentation q) :
    IsTwinnedHadamard P ↔ (EdgeProblem.ordinary P).IsSheet :=
  ⟨fun ⟨L⟩ => ⟨L.toOrdinaryLift SymPlGH.Bridge.qbarComplexEmbedding⟩,
    fun ⟨L⟩ => nonempty_twinnedHadamard_of_lift SymPlGH.Bridge.qbarComplexEmbedding L⟩

/-- **A rectangular block is a twinned Hadamard block exactly when its sorted
edge is a sheet.** -/
theorem isTwinnedHadamardBlock_iff_isSheet {l r : ℕ} (F : ExactFieldPresentation)
    (B : Fin l → Fin r → F.K) :
    IsTwinnedHadamardBlock F B ↔ (EdgeProblem.sorted F B).IsSheet :=
  ⟨fun ⟨L⟩ => ⟨L.toPeriodicLift SymPlGH.Bridge.qbarComplexEmbedding⟩,
    fun ⟨L⟩ => nonempty_twinnedHadamardBlock_of_lift SymPlGH.Bridge.qbarComplexEmbedding L⟩

/-- A twinned Hadamard matrix is a periodic lift at every complex embedding
of its field. -/
theorem ordinaryLift_of_isTwinnedHadamard {q : ℕ} {P : Presentation q} (h : IsTwinnedHadamard P)
    (σ : P.field.K →+* ℂ) : Nonempty (OrdinaryLift fun x y => σ (P.interaction.table x y)) := by
  obtain ⟨L⟩ := h
  obtain ⟨φ, hφ⟩ := exists_qbar_complex P.field σ
  have e : (fun x y => σ (P.interaction.table x y)) = fun x y => φ (P.denotation.table x y) := by
    funext x y
    exact (hφ _).symm
  rw [e]
  exact ⟨L.toOrdinaryLift φ⟩

/-- A twinned Hadamard block is a periodic lift at every complex embedding of
its field. -/
theorem periodicLift_of_isTwinnedHadamardBlock {l r : ℕ} {F : ExactFieldPresentation}
    {B : Fin l → Fin r → F.K} (h : IsTwinnedHadamardBlock F B) (σ : F.K →+* ℂ) :
    Nonempty (PeriodicLift fun x y => σ (B x y)) := by
  obtain ⟨L⟩ := h
  obtain ⟨φ, hφ⟩ := exists_qbar_complex F σ
  have e : (fun x y => σ (B x y)) = fun x y => φ (F.intoQbar (B x y)) := by
    funext x y
    exact (hφ _).symm
  rw [e]
  exact ⟨L.toPeriodicLift φ⟩

/-! ### Renumbering the colours -/

/-- A twinned Hadamard matrix stays one when its colours are renumbered. -/
def TwinnedHadamard.reindex {q q' : ℕ} {M : Fin q → Fin q → Qbar} (L : TwinnedHadamard M)
    (e : Fin q' ≃ Fin q) : TwinnedHadamard fun x y => M (e x) (e y) where
  order := L.order
  order_pos := L.order_pos
  core := L.core
  core_hadamard := L.core_hadamard
  core_symmetric := L.core_symmetric
  twinClass x := L.twinClass (e x)
  twinSize := L.twinSize
  twinSize_pos := L.twinSize_pos
  twinClass_card k := by
    rw [← L.twinClass_card k]
    exact Fintype.card_congr (e.subtypeEquiv fun _ => Iff.rfl)
  scale := L.scale
  scale_ne_zero := L.scale_ne_zero
  phase x := L.phase (e x)
  phase_root x := L.phase_root (e x)
  entry x y := L.entry (e x) (e y)

/-- A twinned Hadamard block stays one when the colours of its shores are
renumbered. -/
def TwinnedHadamardBlock.reindex {l r l' r' : ℕ} {B : Fin l → Fin r → Qbar}
    (L : TwinnedHadamardBlock B) (eL : Fin l' ≃ Fin l) (eR : Fin r' ≃ Fin r) :
    TwinnedHadamardBlock fun x y => B (eL x) (eR y) where
  order := L.order
  order_pos := L.order_pos
  core := L.core
  core_hadamard := L.core_hadamard
  rowClass x := L.rowClass (eL x)
  colClass y := L.colClass (eR y)
  rowSize := L.rowSize
  colSize := L.colSize
  rowSize_pos := L.rowSize_pos
  colSize_pos := L.colSize_pos
  rowClass_card k := by
    rw [← L.rowClass_card k]
    exact Fintype.card_congr (eL.subtypeEquiv fun _ => Iff.rfl)
  colClass_card k := by
    rw [← L.colClass_card k]
    exact Fintype.card_congr (eR.subtypeEquiv fun _ => Iff.rfl)
  scale := L.scale
  scale_ne_zero := L.scale_ne_zero
  rowPhase x := L.rowPhase (eL x)
  colPhase y := L.colPhase (eR y)
  rowPhase_root x := L.rowPhase_root (eL x)
  colPhase_root y := L.colPhase_root (eR y)
  entry x y := L.entry (eL x) (eR y)

end SymPlGH.Paper
