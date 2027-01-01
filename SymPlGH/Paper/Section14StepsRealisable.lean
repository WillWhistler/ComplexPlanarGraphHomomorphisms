module

public import SymPlGH.Paper.Section14StepsFiveWireBank
public import SymPlGH.Paper.Section14StepsChannelPhase
public import SymPlGH.Paper.Section14StepsChannelBridgeVector
public import SymPlGH.Problem.Marked.MarkedChannelObjects

@[expose] public section

attribute [local simp] Function.swap

/-!
# Channels at a framed product datum (Section 14.6, `Channels and displacement wires')

A *channel* (`IsChannel`) on the colour wire `V` of a side is a map in Kraus form `X ↦ ∑_l G_l X G_l^*`
that is unital, preserves the trace and fixes `𝟙𝟙^*`, and that is realisable with its auxiliary wire on one
side of the colour wire: for some Kraus expression `X ↦ ∑_m H_m X H_m^*` of the same map, the isometry
`x ↦ ∑_m H_m e_x ⊗ e_m` (`stinespring`) is a realisable map from `V` to the juxtaposed wire `V ⊗ K`
(`prodWire`) for a wire `K` of the indices `m`.

* `FramedWire.prodWire`: the juxtaposition of two wires, with the ordered product chart;
* `finitePowerRays_of_bank`, `pow_mem_bank`: a map whose positive powers are realisable on a wire with
  finitely many lines has finitely many rays of powers.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsFiveWire

open Matrix SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator SymPlGH.Paper.StepsChannel
open scoped Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {D : FramedProductData P R}

namespace FramedWire

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- **The juxtaposition** `X ⊗ Y` of two wires: the strings one after the other, the ordered product
chart. -/
def prodWire (V : FramedWire D X) (W : FramedWire D Y) : FramedWire D (X × Y) where
  len := V.len + W.len
  word := Fin.append V.word W.word
  chart := orderedProductChart V.chart W.chart
  iso := orderedProductChart_isometry V.chart W.chart V.iso W.iso
  unit := by
    have h := D.neutralCodeMapBank_parallel V.unit W.unit
    rwa [one_kronecker_one] at h

end FramedWire

/-- **The Stinespring isometry** of a Kraus family, `x ↦ ∑_l G_l e_x ⊗ e_l`: the matrix with the entries
`((z, l), x) ↦ G_l(z, x)`. -/
def stinespring {ι L : Type} (G : L → Matrix ι ι ℂ) : Matrix (ι × L) ι ℂ :=
  Matrix.of fun p x => G p.2 p.1 x

/-- **A channel** on the wire `V`: a unital, trace-preserving map in Kraus form fixing `𝟙𝟙^*`, with a
realisable Kraus expression whose auxiliary wire `K` lies on one side. -/
structure IsChannel (D : FramedProductData P R) {ι : Type} [Fintype ι] [DecidableEq ι] (V : FramedWire D ι)
    {L : Type} [Fintype L] [DecidableEq L] (G : L → Matrix ι ι ℂ) : Prop where
  aux : ∃ (M : Type) (_ : Fintype M) (_ : DecidableEq M) (H : M → Matrix ι ι ℂ) (K : FramedWire D M),
    Realisable V (V.prodWire K) (stinespring H) ∧ ∀ X, kraus H X = kraus G X
  unital : ∑ l, G l * (G l)ᴴ = 1
  tp : ∑ l, (G l)ᴴ * G l = 1
  ones : kraus G ones = ones

/-- The positive powers of a realisable map of a wire to itself are realisable. -/
theorem pow_mem_bank {a : ℕ} {X : Type} [Fintype X] [DecidableEq X] {w : Fin a → Bool}
    {c : Matrix (Fin a → Fin l ⊕ Fin r) X ℂ} (iso : cᴴ * c = 1) {T : Matrix X X ℂ}
    (h : T ∈ D.neutralCodeMapBank w w c c) (j : ℕ) : T ^ (j + 1) ∈ D.neutralCodeMapBank w w c c := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [pow_succ']
    exact D.neutralCodeMapBank_series (by convert iso) ih h

/-- **Finitely many rays of powers** from finitely many lines of the realisable maps. -/
theorem finitePowerRays_of_bank {X : Type} [Fintype X] [DecidableEq X] {S : Set (Matrix X X ℂ)}
    (finite : (projectiveRay ℂ '' S).Finite) {T : Matrix X X ℂ} (pow : ∀ j : ℕ, T ^ (j + 1) ∈ S) :
    SymPlGH.Evaluation.Frames.FinitePowerRays T := by
  refine finite.subset ?_
  rintro _ ⟨j, rfl⟩
  exact ⟨_, pow j, rfl⟩


theorem append_comp_cast {M : Type} {a b b' : ℕ} (u : Fin a → M) (v : Fin b → M) (z : b' = b)
    (h : a + b' = a + b) : Fin.append u v ∘ Fin.cast h = Fin.append u (v ∘ Fin.cast z) := by
  subst z
  funext i
  simp

theorem elim0_append_cast {M : Type} {n : ℕ} (v : Fin n → M) (z : n = 0 + n) :
    Fin.append (Fin.elim0 : Fin 0 → M) v ∘ Fin.cast z = v := by
  funext i
  simp

theorem oPC_apply {n m : ℕ} {A B : Type} (U : Matrix (Fin n → Fin l ⊕ Fin r) A ℂ)
    (W : Matrix (Fin m → Fin l ⊕ Fin r) B ℂ) (pins : Fin (n + m) → Fin l ⊕ Fin r) (i : A) (j : B) :
    orderedProductChart U W pins (i, j) =
      U (fun k => pins (Fin.castAdd m k)) i * W (fun k => pins (Fin.natAdd n k)) j := by
  conv_lhs => rw [← Fin.append_castAdd_natAdd (f := pins)]
  exact oPC_entry U W _ _ i j

/-- The conjugate Stinespring isometry on the dual wires, `((l, z), x) ↦ conj G_l(z, x)`. -/
def stinespringBar {ι L : Type} (G : L → Matrix ι ι ℂ) : Matrix (L × ι) ι ℂ :=
  Matrix.of fun p x => star (G p.1 p.2 x)

theorem sop_eq_contract {ι L : Type} [Fintype ι] [DecidableEq ι] [Fintype L] [DecidableEq L]
    (G : L → Matrix ι ι ℂ) :
    (((1 : Matrix ι ι ℂ) ⊗ₖ (((coordCup : Matrix (L × L) Unit ℂ)ᴴ ⊗ₖ (1 : Matrix ι ι ℂ)).submatrix id
        (Equiv.prodAssoc L L ι).symm)) *
      ((stinespring G ⊗ₖ stinespringBar G).submatrix (Equiv.prodAssoc ι L (L × ι)).symm id)).submatrix
        (fun p : ι × ι => (p.1, ((), p.2))) id = sop G := by
  ext ⟨a, b⟩ ⟨c, e⟩
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.kronecker_apply, Matrix.one_apply, id,
    Equiv.prodAssoc_symm_apply, conjTranspose_apply, coordCup, Matrix.of_apply, stinespring, stinespringBar,
    sop, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_eq_single a (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
  simp only [ite_true]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single k (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
  simp [Complex.star_def]

variable {ι L : Type} [Fintype ι] [DecidableEq ι] [Fintype L] [DecidableEq L]

/-- **The map of a channel on the matrices is realisable**: from the Stinespring isometry on `V ⊗ K` and its
conjugate on the dual wires, the matrix `sop G` of `X ↦ ∑_l G_l X G_l^*` on the vectors of entries is
realisable on the wire of the matrices of `V`. -/
theorem realisableOnMatrices_sop (entryPeriod : ℕ) (positive : 0 < entryPeriod)
    (periodic : ∀ x y, D.presentation.block x y ^ entryPeriod = 1)
    (V : FramedWire D ι) (K : FramedWire D L) (G : L → Matrix ι ι ℂ)
    (h1 : Realisable V (V.prodWire K) (stinespring G))
    (h2 : Realisable V.dual (K.dual.prodWire V.dual) (stinespringBar G)) :
    RealisableOnMatrices V (sop G) := by
  obtain ⟨mirror, edges, left, right⟩ := D.exists_markedConjugatePlacement entryPeriod positive periodic
  have P1 := D.neutralCodeMapBank_parallel h1 h2
  have P2 := D.neutralCodeMapBank_assocOutputRight P1
  have cap := D.neutralCodeMapBank_adjoint mirror edges left right K.cupS_holds
  have Q1 := D.neutralCodeMapBank_parallel cap V.dual.unit
  have Q2 := D.neutralCodeMapBank_assocInputRight Q1
  have Q3 := D.neutralCodeMapBank_parallel V.unit Q2
  have mid : (orderedProductChart V.chart (orderedProductChart K.chart (K.dual.prodWire V.dual).chart))ᴴ *
      orderedProductChart V.chart (orderedProductChart K.chart (K.dual.prodWire V.dual).chart) = 1 :=
    orderedProductChart_isometry _ _ V.iso (orderedProductChart_isometry _ _ K.iso (K.dual.prodWire V.dual).iso)
  have Q4 := D.neutralCodeMapBank_series (by convert mid) P2 Q3
  have Q5 := bank_recast Q4 rfl (show V.len + V.len = V.len + (0 + V.len) by omega) rfl ?_
    (Equiv.refl _) ⟨fun p : ι × ι => (p.1, ((), p.2)), fun q => (q.1, q.2.2), fun _ => rfl, fun _ => rfl⟩ ?_ ?_
    (u' := V.matricesWord) (v' := V.matricesWord) (A' := V.matricesChart) (B' := V.matricesChart)
  · rw [← sop_eq_contract]
    exact Q5
  · refine (append_comp_cast (a := V.len) (b := 0 + V.len) (b' := V.len) V.word
      (Fin.append Fin.elim0 V.dual.word) (by omega) _).trans ?_
    exact congrArg (Fin.append V.word) (elim0_append_cast (n := V.len) V.dual.word _)
  · ext pins x; rfl
  · ext pins ⟨a, b⟩
    simp only [Matrix.submatrix_apply, FramedWire.matricesChart, Equiv.coe_fn_mk, oPC_apply, emptyPacketChart,
      Matrix.of_apply, one_mul, Function.comp_apply]
    congr 2
    funext k; congr 1; apply Fin.ext; simp only [Fin.val_cast, Fin.val_natAdd]; first | rfl | (exact (Fin.val_natAdd _ _).symm) | (simp [Fin.natAdd]) | (show _ = V.len + (k : ℕ); rfl)


theorem matrix_ext_vecE {M N : Matrix (ι × ι) (ι × ι) ℂ} (h : ∀ X : Matrix ι ι ℂ, M *ᵥ vecE X = N *ᵥ vecE X) :
    M = N := by
  refine Matrix.ext fun p q => ?_
  have e : vecE (Matrix.single q.1 q.2 (1 : ℂ)) = Pi.single q 1 := by
    funext t; simp [vecE, Matrix.single_apply, Pi.single_apply, Prod.ext_iff, and_comm, eq_comm]
  have := congrFun (h (Matrix.single q.1 q.2 1)) p
  rwa [e, mulVec_single_one, mulVec_single_one] at this

/-- Two Kraus expressions of one map have one matrix on the vectors of entries. -/
theorem sop_eq_of_kraus {M N : Type} [Fintype M] [Fintype N] [DecidableEq M] [DecidableEq N] {H : M → Matrix ι ι ℂ} {G : N → Matrix ι ι ℂ}
    (h : ∀ X, kraus H X = kraus G X) : sop H = sop G :=
  matrix_ext_vecE fun X => by rw [sop_mulVec, sop_mulVec, h]

/-- Two Kraus expressions of one map have one adjoint. -/
theorem krausAdj_eq_of_kraus {M N : Type} [Fintype M] [Fintype N] [DecidableEq M] [DecidableEq N] {H : M → Matrix ι ι ℂ}
    {G : N → Matrix ι ι ℂ} (h : ∀ X, kraus H X = kraus G X) (X : Matrix ι ι ℂ) : krausAdj H X = krausAdj G X := by
  apply StepsChannel.vec_injective
  rw [krausAdj_eq, krausAdj_eq, ← sop_mulVec, ← sop_mulVec, sop_krausAdj, sop_krausAdj, sop_eq_of_kraus h]

theorem matricesChart_iso (V : FramedWire D ι) : V.matricesChartᴴ * V.matricesChart = 1 :=
  orderedProductChart_isometry _ _ V.iso V.dual.iso

section Channel

variable (entryPeriod : ℕ) (positive : 0 < entryPeriod)
  (periodic : ∀ x y, D.presentation.block x y ^ entryPeriod = 1)
include positive periodic

/-- **The map of a channel on the matrices is realisable.** -/
theorem IsChannel.realisableOnMatrices {V : FramedWire D ι} {G : L → Matrix ι ι ℂ} (h : IsChannel D V G) :
    RealisableOnMatrices V (sop G) := by
  obtain ⟨M, _, _, H, K, h1, hk⟩ := h.aux
  obtain ⟨mirror, edges, left, right⟩ := D.exists_markedConjugatePlacement entryPeriod positive periodic
  have hc := realisable_conj mirror edges left right h1
  have h2 := bank_dual_product_output hc
  have e : ((stinespring H).map star).submatrix (Equiv.prodComm M ι) id = stinespringBar H := by
    ext ⟨k, z⟩ x; rfl
  rw [e] at h2
  rw [← sop_eq_of_kraus hk]
  exact realisableOnMatrices_sop entryPeriod positive periodic V K H h1 h2

/-- The adjoint of a realisable map on the matrices is realisable. -/
theorem realisableOnMatrices_adjoint {V : FramedWire D ι} {T : Matrix (ι × ι) (ι × ι) ℂ}
    (h : RealisableOnMatrices V T) : RealisableOnMatrices V Tᴴ := by
  obtain ⟨mirror, edges, left, right⟩ := D.exists_markedConjugatePlacement entryPeriod positive periodic
  exact D.neutralCodeMapBank_adjoint mirror edges left right h

/-- **Two projections** (Lemma 14.17, the normal form of a channel): at finite type at the four legs of
the colour wire, the powers of `Ψ = Φ^*Φ` lie on finitely many rays. -/
theorem IsChannel.finitePowerRays_psi {V : FramedWire D ι} {G : L → Matrix ι ι ℂ} (h : IsChannel D V G)
    (finite : FiniteAt D V.matricesWord) : SymPlGH.Evaluation.Frames.FinitePowerRays (sopPsi G) := by
  have hs := h.realisableOnMatrices entryPeriod positive periodic
  have ha := realisableOnMatrices_adjoint entryPeriod positive periodic hs
  have hp : sopPsi G ∈ D.neutralCodeMapBank V.matricesWord V.matricesWord V.matricesChart V.matricesChart :=
    D.neutralCodeMapBank_series (by convert matricesChart_iso V) hs ha
  exact finitePowerRays_of_bank (finite_bank_rays V.matricesChart (matricesChart_iso V)
    finite) (pow_mem_bank (matricesChart_iso V) hp)

/-- The same for `ΦΦ^*`. -/
theorem IsChannel.finitePowerRays_psi' {V : FramedWire D ι} {G : L → Matrix ι ι ℂ} (h : IsChannel D V G)
    (finite : FiniteAt D V.matricesWord) :
    SymPlGH.Evaluation.Frames.FinitePowerRays (sop G * (sop G)ᴴ) := by
  have hs := h.realisableOnMatrices entryPeriod positive periodic
  have ha := realisableOnMatrices_adjoint entryPeriod positive periodic hs
  have hp : sop G * (sop G)ᴴ ∈ D.neutralCodeMapBank V.matricesWord V.matricesWord V.matricesChart
      V.matricesChart :=
    D.neutralCodeMapBank_series (by convert matricesChart_iso V) ha hs
  exact finitePowerRays_of_bank (finite_bank_rays V.matricesChart (matricesChart_iso V)
    finite) (pow_mem_bank (matricesChart_iso V) hp)

/-- **A channel read on the matrices**: a unital, trace-preserving map in Kraus form fixing `𝟙𝟙^*`, whose matrix
on the vectors of entries is realisable on the wire of the matrices of `V`. -/
structure IsMatrixChannel (D : FramedProductData P R) (V : FramedWire D ι) (G : L → Matrix ι ι ℂ) : Prop where
  real : RealisableOnMatrices V (sop G)
  unital : ∑ l, G l * (G l)ᴴ = 1
  tp : ∑ l, (G l)ᴴ * G l = 1
  ones : kraus G StepsChannel.ones = StepsChannel.ones

/-- A channel is a channel read on the matrices. -/
theorem IsChannel.toMatrix {V : FramedWire D ι} {G : L → Matrix ι ι ℂ} (h : IsChannel D V G) :
    IsMatrixChannel D V G :=
  ⟨h.realisableOnMatrices entryPeriod positive periodic, h.unital, h.tp, h.ones⟩

/-- **Two projections**, for a channel read on the matrices. -/
theorem IsMatrixChannel.finitePowerRays_psi {V : FramedWire D ι} {G : L → Matrix ι ι ℂ}
    (h : IsMatrixChannel D V G) (finite : FiniteAt D V.matricesWord) :
    SymPlGH.Evaluation.Frames.FinitePowerRays (sopPsi G) := by
  have ha := realisableOnMatrices_adjoint entryPeriod positive periodic h.real
  have hp : sopPsi G ∈ D.neutralCodeMapBank V.matricesWord V.matricesWord V.matricesChart V.matricesChart :=
    D.neutralCodeMapBank_series (by convert matricesChart_iso V) h.real ha
  exact finitePowerRays_of_bank (finite_bank_rays V.matricesChart (matricesChart_iso V)
    finite) (pow_mem_bank (matricesChart_iso V) hp)

end Channel


open scoped ComplexOrder in
/-- **The adjoint of a channel fixes `𝟙𝟙^*`**: for a unital trace-preserving map in Kraus form fixing
`J = 𝟙𝟙^*`, the equality case of the Kadison–Schwarz inequality for `Φ^*` gives `Φ^*(J) = J`. -/
theorem kraus_adj_ones (G : L → Matrix ι ι ℂ) (unital : ∑ l, G l * (G l)ᴴ = 1)
    (tp : ∑ l, (G l)ᴴ * G l = 1) (h : kraus G ones = ones) : kraus (fun l => (G l)ᴴ) ones = ones := by
  set K' : L → Matrix ι ι ℂ := fun l => (G l)ᴴ
  set J : Matrix ι ι ℂ := ones
  set Y := kraus K' J
  have unital' : ∑ l, K' l * (K' l)ᴴ = 1 := by simpa [K'] using tp
  have tp' : ∑ l, (K' l)ᴴ * K' l = 1 := by simpa [K'] using unital
  obtain ⟨D, hD⟩ := kadisonSchwarz_defect K' unital' J
  have t1 : trace (Yᴴ * Y) = trace (Jᴴ * J) - trace (Dᴴ * D) := by
    rw [← hD, trace_sub, trace_kraus K' tp']; ring
  have hadj : krausAdj K' J = J := by
    rw [krausAdj]; simpa [K', kraus] using h
  have t2 : trace (Yᴴ * J) = trace (Jᴴ * J) := by
    rw [trace_kraus_adj, hadj]
  have t3 : trace (Jᴴ * Y) = trace (Jᴴ * J) := by
    have e1 : Jᴴ * Y = (Yᴴ * J)ᴴ := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
    have e2 : Jᴴ * J = (Jᴴ * J)ᴴ := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
    rw [e1, trace_conjTranspose, t2, ← trace_conjTranspose, ← e2]
  have t4 : trace ((Y - J)ᴴ * (Y - J)) = - trace (Dᴴ * D) := by
    rw [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, trace_sub, trace_sub, trace_sub,
      t1, t2, t3]
    ring
  have n1 : 0 ≤ trace ((Y - J)ᴴ * (Y - J)) := (posSemidef_conjTranspose_mul_self _).trace_nonneg
  have n2 : 0 ≤ trace (Dᴴ * D) := (posSemidef_conjTranspose_mul_self _).trace_nonneg
  have z : trace ((Y - J)ᴴ * (Y - J)) = 0 := by
    refine le_antisymm ?_ n1
    rw [t4]; exact neg_nonpos.mpr n2
  exact sub_eq_zero.mp (trace_conjTranspose_mul_self_eq_zero_iff.mp z)


/-- Reassociating three adjacent output intervals to the left. -/
theorem bank_reassocOutputLeft {n a b c : ℕ} {I J K E : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype E]
    {word : Fin n → Bool} {u : Fin a → Bool} {v : Fin b → Bool} {w : Fin c → Bool}
    {F : Matrix (Fin n → Fin l ⊕ Fin r) E ℂ} {A : Matrix (Fin a → Fin l ⊕ Fin r) I ℂ}
    {B : Matrix (Fin b → Fin l ⊕ Fin r) J ℂ} {C : Matrix (Fin c → Fin l ⊕ Fin r) K ℂ}
    {T : Matrix (I × (J × K)) E ℂ}
    (h : T ∈ D.neutralCodeMapBank word (Fin.append u (Fin.append v w)) F
      (orderedProductChart A (orderedProductChart B C))) :
    T.submatrix (Equiv.prodAssoc I J K) id ∈ D.neutralCodeMapBank word (Fin.append (Fin.append u v) w) F
      (orderedProductChart (orderedProductChart A B) C) :=
  bank_recast h rfl (Nat.add_assoc a b c) rfl (Fin.append_assoc u v w).symm (Equiv.refl E)
    (Equiv.prodAssoc I J K) (by ext; rfl) (orderedProductChart_assocLeft A B C)

/-- **The composite of two channels** `X ↦ Φ(Φ'(X))`, with the Kraus family `G_l H_m`, is a channel. -/
theorem IsChannel.comp {M : Type} [Fintype M] [DecidableEq M] {V : FramedWire D ι} {G : L → Matrix ι ι ℂ}
    {H : M → Matrix ι ι ℂ} (hG : IsChannel D V G) (hH : IsChannel D V H) :
    IsChannel D V (fun p : L × M => G p.1 * H p.2) := by
  obtain ⟨M₁, _, _, H₁, K, hK, k₁⟩ := hG.aux
  obtain ⟨M₂, _, _, H₂, N, hN, k₂⟩ := hH.aux
  refine ⟨⟨M₁ × M₂, inferInstance, inferInstance, fun p => H₁ p.1 * H₂ p.2, K.prodWire N, ?_, ?_⟩, ?_, ?_, ?_⟩
  · have h1 := D.neutralCodeMapBank_parallel hK N.unit
    have h2 := D.neutralCodeMapBank_series (by convert (V.prodWire N).iso) hN h1
    have h3 := D.neutralCodeMapBank_assocOutputRight h2
    have e : ((stinespring H₁ ⊗ₖ (1 : Matrix M₂ M₂ ℂ)) * stinespring H₂).submatrix
        (Equiv.prodAssoc ι M₁ M₂).symm id = stinespring (fun p : M₁ × M₂ => H₁ p.1 * H₂ p.2) := by
      ext ⟨z, k, m⟩ x
      simp only [Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply, id, Matrix.mul_apply, Fintype.sum_prod_type,
        Matrix.kronecker_apply, stinespring, Matrix.of_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
        ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [e] at h3
    exact h3
  · intro X
    have c : ∀ {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] (F₁ : A → Matrix ι ι ℂ) (F₂ : B → Matrix ι ι ℂ),
        kraus (fun p : A × B => F₁ p.1 * F₂ p.2) X = kraus F₁ (kraus F₂ X) := by
      intro A B _ _ _ _ F₁ F₂
      simp only [kraus, Fintype.sum_prod_type, conjTranspose_mul, Matrix.mul_sum, Matrix.sum_mul,
        Matrix.mul_assoc]
    rw [c, c, k₂, k₁]
  · simp only [Fintype.sum_prod_type, conjTranspose_mul, Matrix.mul_assoc]
    simp only [← Matrix.mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
    simp only [Matrix.mul_assoc, ← Finset.mul_sum, hH.unital, Matrix.mul_one, hG.unital]
  · rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [conjTranspose_mul, Matrix.mul_assoc]
    simp only [← Matrix.mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
    simp only [Matrix.mul_assoc, ← Finset.mul_sum, hG.tp, Matrix.mul_one, hH.tp]
  · have : kraus (fun p : L × M => G p.1 * H p.2) StepsChannel.ones =
        kraus G (kraus H StepsChannel.ones) := by
      simp only [kraus, Fintype.sum_prod_type, conjTranspose_mul, Matrix.mul_sum, Matrix.sum_mul,
        Matrix.mul_assoc]
    rw [this, hH.ones, hG.ones]


/-- **The adjoint of a channel** `Φ^*`, with the Kraus family `G_l^*`, is a channel: its auxiliary wire is
the dual `K^∨`, through the cup of `K ⊗ K^∨`. -/
theorem IsChannel.adj (entryPeriod : ℕ) (positive : 0 < entryPeriod)
    (periodic : ∀ x y, D.presentation.block x y ^ entryPeriod = 1) {V : FramedWire D ι}
    {G : L → Matrix ι ι ℂ} (h : IsChannel D V G) : IsChannel D V (fun l => (G l)ᴴ) := by
  obtain ⟨M, _, _, H, K, hK, hk⟩ := h.aux
  obtain ⟨mirror, edges, left, right⟩ := D.exists_markedConjugatePlacement entryPeriod positive periodic
  refine ⟨⟨M, inferInstance, inferInstance, fun m => (H m)ᴴ, K.dual, ?_, fun X => ?_⟩, by simpa using h.tp,
    by simpa using h.unital, kraus_adj_ones G h.unital h.tp h.ones⟩
  swap
  · have := krausAdj_eq_of_kraus hk X
    rwa [krausAdj_eq, krausAdj_eq] at this
  have U1 := D.neutralCodeMapBank_parallel V.unit K.cupS_holds
  have U2 := bank_reassocOutputLeft U1
  have Sa := D.neutralCodeMapBank_adjoint mirror edges left right hK
  have U3 := D.neutralCodeMapBank_parallel Sa K.dual.unit
  have mid : (orderedProductChart (orderedProductChart V.chart K.chart) K.dualChart)ᴴ *
      orderedProductChart (orderedProductChart V.chart K.chart) K.dualChart = 1 :=
    orderedProductChart_isometry _ _ (V.prodWire K).iso K.dual.iso
  have U4 := D.neutralCodeMapBank_series (by convert mid) U2 U3
  have U5 := bank_recast U4 (show V.len = V.len + 0 by omega) rfl ?_ rfl
    ⟨fun x : ι => (x, ()), fun p => p.1, fun _ => rfl, fun _ => rfl⟩ (Equiv.refl _) ?_ ?_
    (u' := V.word) (A' := V.chart) (v' := (V.prodWire K.dual).word) (B' := (V.prodWire K.dual).chart)
  · have e : (((stinespring H)ᴴ ⊗ₖ (1 : Matrix M M ℂ)) * ((1 : Matrix ι ι ℂ) ⊗ₖ
        (coordCup : Matrix (M × M) Unit ℂ)).submatrix (Equiv.prodAssoc ι M M) id).submatrix (Equiv.refl _)
        (fun x : ι => (x, ())) = stinespring (fun m => (H m)ᴴ) := by
      ext ⟨z, k⟩ x
      simp only [Matrix.submatrix_apply, Equiv.refl_apply, Equiv.prodAssoc_apply, id, Matrix.mul_apply,
        Fintype.sum_prod_type, Matrix.kronecker_apply, conjTranspose_apply, stinespring, coordCup,
        Matrix.of_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, Fintype.sum_unique]
      rw [Finset.sum_eq_single x (fun y _ hy => by simp [hy]) (by simp)]
      simp
    rw [← e]
    exact U5
  · funext i; simp
  · ext pins x
    simp only [Matrix.submatrix_apply, Equiv.coe_fn_mk, oPC_apply, emptyPacketChart, Matrix.of_apply, mul_one]
    congr 1
  · ext pins x; rfl


open SymPlGH.Paper.StepsChannelBridge in
/-- **The matrices of a realisable vector form a channel** (Lemma 14.17, the part `The matrices of a
vector'): for a realisable passage `f` of the colour through a wire `Y` with the blocks `P_{zx}` and a
realisable vector `ψ ≠ 0` on `Y`, the channel `X ↦ ‖ψ‖⁻² ∑_μ G_μ X G_μ^*` of the matrices
`G_μ(z, x) = ⟨μ, P_{xz} ψ⟩` is a channel: its Stinespring map is the inverse passage applied to `ψ ⊗ 1`,
with the auxiliary wire `Y`. -/
theorem isChannel_vecChannel (entryPeriod : ℕ) (positive : 0 < entryPeriod)
    (periodic : ∀ x y, D.presentation.block x y ^ entryPeriod = 1) {Y : Type} [Fintype Y] [DecidableEq Y]
    (V : FramedWire D ι) (W : FramedWire D Y) {f : Matrix (Y × ι) (ι × Y) ℂ}
    (hf : RealisablePassage V W f) (blocks : PassageBlocks (passageBlock f)) {ψ : Y → ℂ} (hψ0 : ψ ≠ 0)
    (hψ : (Matrix.of fun μ (_ : Unit) => ψ μ) ∈ D.neutralCodeMapBank (Fin.elim0 : Fin 0 → Bool) W.word
      emptyPacketChart W.chart) :
    IsChannel D V (vecChannel (fun z x => passageBlock f x z) ψ) := by
  have tb : PassageBlocks (fun z x => passageBlock f x z) :=
    ⟨fun z x => blocks.herm x z, fun z x => blocks.idem x z, fun z => blocks.col z, fun x => blocks.row x⟩
  refine ⟨⟨Y, inferInstance, inferInstance, _, W, ?_, fun _ => rfl⟩, vecChannel_unital tb hψ0, vecChannel_tp tb hψ0,
    vecChannel_ones tb hψ0⟩
  obtain ⟨mirror, edges, left, right⟩ := D.exists_markedConjugatePlacement entryPeriod positive periodic
  have fa := D.neutralCodeMapBank_adjoint mirror edges left right hf
  have U1 := D.neutralCodeMapBank_parallel hψ V.unit
  have mid : (orderedProductChart W.chart V.chart)ᴴ * orderedProductChart W.chart V.chart = 1 :=
    orderedProductChart_isometry _ _ W.iso V.iso
  have U2 := D.neutralCodeMapBank_series (by convert mid) U1 fa
  have U3 := bank_recast U2 (show V.len = 0 + V.len by omega) rfl ?_ rfl
    ⟨fun x : ι => ((), x), fun p => p.2, fun _ => rfl, fun _ => rfl⟩ (Equiv.refl _) ?_ ?_
    (u' := V.word) (A' := V.chart) (v' := (V.prodWire W).word) (B' := (V.prodWire W).chart)
  · have c0 : ((((Real.sqrt (nsqR ψ))⁻¹ : ℝ) : ℂ)) ≠ 0 := by
      rw [Complex.ofReal_ne_zero]
      exact inv_ne_zero (Real.sqrt_pos.mpr (nsqR_pos hψ0)).ne'
    have U4 := D.neutralCodeMapBank_smul U3 _ c0
    have e : (((((Real.sqrt (nsqR ψ))⁻¹ : ℝ) : ℂ)) • (fᴴ * ((Matrix.of fun μ (_ : Unit) => ψ μ) ⊗ₖ
        (1 : Matrix ι ι ℂ))).submatrix (Equiv.refl _) (fun x : ι => ((), x))) =
        stinespring (vecChannel (fun z x => passageBlock f x z) ψ) := by
      ext ⟨z, k⟩ x
      have hherm := congrFun (congrFun (blocks.herm x z) k)
      simp only [Matrix.smul_apply, Matrix.submatrix_apply, Equiv.refl_apply, Matrix.mul_apply,
        Fintype.sum_prod_type, Matrix.kronecker_apply, Matrix.of_apply, Matrix.one_apply, conjTranspose_apply,
        stinespring, vecChannel, vecMatrices, mulVec, dotProduct, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      congr 1
      refine Finset.sum_congr rfl fun ν _ => ?_
      have := hherm ν
      simp only [conjTranspose_apply, passageBlock] at this
      rw [this]; rfl
    rw [← e]
    exact U4
  · funext i; simp
  · ext pins x
    simp only [Matrix.submatrix_apply, Equiv.coe_fn_mk, oPC_apply, emptyPacketChart, Matrix.of_apply, one_mul]
    congr 1; funext k; show pins (Fin.cast _ (Fin.natAdd 0 k)) = pins k; congr 1; apply Fin.ext; simp
  · ext pins x; rfl


theorem sop_comp {M N : Type} [Fintype M] [DecidableEq M] [Fintype N] [DecidableEq N] (G : M → Matrix ι ι ℂ)
    (H : N → Matrix ι ι ℂ) : sop (fun p : M × N => G p.1 * H p.2) = sop G * sop H := by
  apply matrix_ext_vecE
  intro X
  rw [← mulVec_mulVec, sop_mulVec, sop_mulVec, sop_mulVec]
  congr 1
  simp only [kraus, Fintype.sum_prod_type, conjTranspose_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]

/-- The composite of two channels read on the matrices. -/
theorem IsMatrixChannel.comp {M N : Type} [Fintype M] [DecidableEq M] [Fintype N] [DecidableEq N]
    {V : FramedWire D ι} {G : M → Matrix ι ι ℂ} {H : N → Matrix ι ι ℂ} (hG : IsMatrixChannel D V G)
    (hH : IsMatrixChannel D V H) : IsMatrixChannel D V (fun p : M × N => G p.1 * H p.2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sop_comp]
    exact D.neutralCodeMapBank_series (by convert matricesChart_iso V) hH.real hG.real
  · simp only [Fintype.sum_prod_type, conjTranspose_mul, Matrix.mul_assoc]
    simp only [← Matrix.mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
    simp only [Matrix.mul_assoc, ← Finset.mul_sum, hH.unital, Matrix.mul_one, hG.unital]
  · rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [conjTranspose_mul, Matrix.mul_assoc]
    simp only [← Matrix.mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
    simp only [Matrix.mul_assoc, ← Finset.mul_sum, hG.tp, Matrix.mul_one, hH.tp]
  · have : kraus (fun p : M × N => G p.1 * H p.2) StepsChannel.ones =
        kraus G (kraus H StepsChannel.ones) := by
      simp only [kraus, Fintype.sum_prod_type, conjTranspose_mul, Matrix.mul_sum, Matrix.sum_mul,
        Matrix.mul_assoc]
    rw [this, hH.ones, hG.ones]

/-- The adjoint of a channel read on the matrices. -/
theorem IsMatrixChannel.adj (entryPeriod : ℕ) (positive : 0 < entryPeriod)
    (periodic : ∀ x y, D.presentation.block x y ^ entryPeriod = 1) {V : FramedWire D ι}
    {G : L → Matrix ι ι ℂ} (h : IsMatrixChannel D V G) : IsMatrixChannel D V (fun l => (G l)ᴴ) := by
  refine ⟨?_, by simpa using h.tp, by simpa using h.unital, kraus_adj_ones G h.unital h.tp h.ones⟩
  rw [sop_krausAdj]
  exact realisableOnMatrices_adjoint entryPeriod positive periodic h.real

end SymPlGH.Paper.StepsFiveWire
