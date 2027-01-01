module

public import SymPlGH.Paper.Section14RouteExchangeUnique
public import SymPlGH.Even.Direct.EntrancePointedExchanges
public import SymPlGH.Even.Direct.Typed.TypedCodeProbes

/-!
# When the exchanges of the entrance of the route are the exchange of the wires (Sections 13 and 14)

The passage of a code `Q` of a bank through a code `c` is the compression to the atoms of `Q` of the passage of `c`
through both legs of the colour wire of the bank (Corollary 13.8, the labels pass). When every block of the passage of
`c` through the colour wire commutes with every atom of `Q`, the compression is the exchange of the two wires
(`restrictProbePassage_mixed_eq_swap`): a block carries an atom `Z` to `∑ₖ pₖᵢ Z pₖⱼ = Z ∑ₖ pₖᵢ pₖⱼ = [i = j] Z`.
Since the exchanges of the entrance are fixed by one vector for each label (`RouteEntrance.left_exchange_eq`,
`RouteEntrance.right_exchange_eq`), the exchange of the entrance is then the exchange of the wires
(`RouteEntrance.left_exchange_eq_swap`, `RouteEntrance.right_exchange_eq_swap`). The self-passage of the class code
is the compression of the passage of the class code through the right colour wire to the classes
(`RouteEntrance.class_exchange_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.TwoSorted FieldReaderCycle
  MarkedRectangularOperator
open scoped Matrix Kronecker

/-- **The exchange of two wires**: `e_a ⊗ e_b ↦ e_b ⊗ e_a`. -/
def swapM (A B : Type) [DecidableEq A] [DecidableEq B] : Matrix (B × A) (A × B) ℂ :=
  fun p q => if p.2 = q.1 ∧ p.1 = q.2 then 1 else 0

theorem swapM_mulVec_single {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] (a : A) (b : B) :
    swapM A B *ᵥ (Pi.single (a, b) 1 : A × B → ℂ) = Pi.single (b, a) 1 := by
  funext p
  rw [Matrix.mulVec_single_one]
  obtain ⟨b', a'⟩ := p
  simp only [swapM, Matrix.col_apply, Pi.single_apply, Prod.mk.injEq]
  by_cases h1 : a' = a <;> by_cases h2 : b' = b <;> simp [h1, h2]

theorem swapM_conjTranspose (A B : Type) [DecidableEq A] [DecidableEq B] : (swapM A B)ᴴ = swapM B A := by
  ext ⟨a, b⟩ ⟨b', a'⟩
  simp only [swapM, Matrix.conjTranspose_apply]
  by_cases h1 : a = a' <;> by_cases h2 : b = b' <;> simp [h1, h2, eq_comm]

/-- The blocks of a unitary passage with Hermitian blocks: `∑ₖ pₖᵢ pₖⱼ = [i = j]`. -/
theorem sum_passageBlock_mul {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    (p : Matrix (I × D) (D × I) ℂ) (iso : pᴴ * p = 1) (herm : ∀ k i, (passageBlock p k i).IsHermitian) (i j : D) :
    ∑ k, passageBlock p k i * passageBlock p k j = if i = j then 1 else 0 := by
  ext x x'
  have h := congrFun (congrFun iso (i, x)) (j, x')
  rw [Matrix.mul_apply, Fintype.sum_prod_type] at h
  rw [Matrix.sum_apply]
  have rhs : (if i = j then (1 : Matrix I I ℂ) else 0) x x' = (1 : Matrix (D × I) (D × I) ℂ) (i, x) (j, x') := by
    by_cases e : i = j
    · subst e
      simp [Matrix.one_apply]
    · simp [e, Matrix.one_apply]
  rw [rhs, ← h, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hh := congrFun (congrFun (herm k i).eq x) y
  rw [Matrix.conjTranspose_apply] at hh
  rw [← hh, Matrix.conjTranspose_apply]
  rfl

/-- The matrix of a vector on pairs. -/
def unvec {I : Type} (v : I × I → ℂ) : Matrix I I ℂ := Matrix.of fun a b => v (a, b)

/-- **A passage whose blocks commute with a code is the exchange on it**: if every block of the unitary passage `p`
with Hermitian blocks commutes with the matrix of every column of the isometric chart `B`, the compression by `B` of
the passage of `p` through both legs is the exchange of the two wires. -/
theorem restrictProbePassage_mixed_eq_swap {I D M : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Fintype M] [DecidableEq M]
    (p : Matrix (I × D) (D × I) ℂ) (iso : pᴴ * p = 1) (herm : ∀ k i, (passageBlock p k i).IsHermitian)
    (B : Matrix (I × I) M ℂ) (biso : Bᴴ * B = 1)
    (comm : ∀ k i m, passageBlock p k i * unvec (fun x => B x m) = unvec (fun x => B x m) * passageBlock p k i) :
    restrictProbePassage B (mixedProbePassage p p) = swapM D M := by
  have col : ∀ j i, passageBlock (mixedProbePassage p p) j i * B = if i = j then B else 0 := by
    intro j i
    ext ⟨u, v⟩ m
    have key2 : ∑ k, passageBlock p k i * unvec (fun x => B x m) * passageBlock p k j =
        if i = j then unvec (fun x => B x m) else 0 := by
      have e1 : ∀ k, passageBlock p k i * unvec (fun x => B x m) * passageBlock p k j =
          unvec (fun x => B x m) * (passageBlock p k i * passageBlock p k j) := by
        intro k
        rw [comm k i m, Matrix.mul_assoc]
      simp only [e1]
      rw [← Matrix.mul_sum, sum_passageBlock_mul p iso herm i j]
      split_ifs <;> simp
    have key : ∑ k, (passageBlock p k i * unvec (fun x => B x m) * passageBlock p k j) u v =
        (if i = j then B else 0) (u, v) m := by
      rw [← Matrix.sum_apply, key2]
      by_cases e : i = j
      · simp [e, unvec]
      · simp [e]
    rw [← key, Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.mul_apply, passageBlock, mixedProbePassage_apply, unvec, Matrix.of_apply, Finset.sum_mul]
    conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    ring
  ext ⟨m, j⟩ ⟨i, m'⟩
  rw [restrictProbePassage, Matrix.of_apply, Matrix.mul_assoc, col j i]
  by_cases e : i = j
  · subst e
    rw [if_pos rfl, biso]
    simp [swapM, Matrix.one_apply, eq_comm]
  · rw [if_neg e, Matrix.mul_zero]
    simp [swapM, Ne.symm e]

section Coherent

variable {l r b : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  {colour : I ↪ Fin l ⊕ Fin r} {emb : P.field.K →+* ℂ}
  {C : NativeUniformCodeModel R side colour emb} (Bk : NativeBankShoreData C)

/-- **The coherent exchange is the exchange of the wires when the probe commutes with the code**: for a probe of a
code through the strand of a bank whose passage has blocks commuting with every atom of the code of the bank, the
coherent exchange at the root of the bank is the exchange of the two wires. -/
theorem exists_coherentExchange_swap {probe : Fin b → Bool} {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
    {J : Matrix (Fin b → Fin l ⊕ Fin r) D ℂ} (V : NativeProbePlacement R colour emb side probe J)
    (comm : ∀ k i a, passageBlock V.passage k i * C.split.codeAtom a = C.split.codeAtom a * passageBlock V.passage k i) :
    ∃ X : NativeProbeExchange R emb (neutralChannelWord side) probe (C.physicalCodeAtomProbeChart Bk.root) J,
      X.exchange = swapM (Fin C.split.blockCount) D := by
  have _ : Nonempty (Fin C.split.blockCount) := ⟨Bk.root⟩
  obtain ⟨X, restrictX, -⟩ := C.exists_nativeCoherentProbeExchange Bk.control.complete Bk.finiteHost Bk.root V
    Bk.control.wire Bk.control.wireScale Bk.control.wireScale.ne_zero Bk.control.readWire
    Bk.control.mirror Bk.control.conjugate Bk.control.compatible
    (fun x y => emb.injective ((Bk.control.edge x y).trans (Bk.control.compatible _).symm))
    (fun m x => emb.injective ((Bk.control.left m x).trans (Bk.control.compatible _).symm))
    (fun m x => emb.injective ((Bk.control.right m x).trans (Bk.control.compatible _).symm))
  have commB : ∀ k i a, passageBlock V.passage k i * unvec (fun x => C.codeAtomProbeChart Bk.root x a) =
      unvec (fun x => C.codeAtomProbeChart Bk.root x a) * passageBlock V.passage k i := by
    intro k i a
    have e : unvec (fun x => C.codeAtomProbeChart Bk.root x a) =
        (C.codeAtomLength Bk.root)⁻¹ • C.split.codeAtom a := by
      ext u v
      simp [unvec, NativeUniformCodeModel.codeAtomProbeChart, NativeUniformCodeModel.codeAtomMatrix]
    rw [e, Matrix.mul_smul, Matrix.smul_mul, comm k i a]
  have sw := restrictProbePassage_mixed_eq_swap V.passage V.iso V.hermitian_block _
    (C.codeAtomProbeChart_isometry Bk.root) commB
  refine ⟨X, ?_⟩
  have h : X.exchangeᴴ = swapM D (Fin C.split.blockCount) := restrictX.trans sw
  rw [← Matrix.conjTranspose_conjTranspose X.exchange, h, swapM_conjTranspose]

end Coherent

section Datum

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}

local notation "Ty" => EntranceCodeType D (L := L) (T := T) DR

/-- **The exchange of `Q_L` through a code is the exchange of the wires** when a probe of the code through the left
strand commutes with the atoms of `Q_L`. -/
theorem RouteEntrance.left_exchange_eq_swap (X : RouteEntrance D DL DR C) (t : EntranceCode)
    (V : NativeProbePlacement D.residuePalette (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
      D.presentation.field.complexEmbedding false (entranceCodeWord t) (entranceCodeChart D DL DR C t))
    (comm : ∀ k i a, passageBlock V.passage k i * L.split.codeAtom a = L.split.codeAtom a * passageBlock V.passage k i) :
    (X.ex .left t).exchange = swapM (Ty .left) (Ty t) := by
  have := entranceCodeType_nonempty D DL DR t
  obtain ⟨Y, hY⟩ := exists_coherentExchange_swap DL V comm
  rw [X.left_exchange_eq t Y fun b => by rw [hY]; exact swapM_mulVec_single _ _]
  exact hY

/-- **The exchange of `Q_R` through a code is the exchange of the wires** when a probe of the code through the right
strand commutes with the atoms of `Q_R`. -/
theorem RouteEntrance.right_exchange_eq_swap (X : RouteEntrance D DL DR C) (t : EntranceCode)
    (V : NativeProbePlacement D.residuePalette (FieldReaderCycle.rightCarryColour q q)
      D.presentation.field.complexEmbedding true (entranceCodeWord t) (entranceCodeChart D DL DR C t))
    (comm : ∀ k i a, passageBlock V.passage k i * T.split.codeAtom a = T.split.codeAtom a * passageBlock V.passage k i) :
    (X.ex .right t).exchange = swapM (Ty .right) (Ty t) := by
  have := entranceCodeType_nonempty D DL DR t
  obtain ⟨Y, hY⟩ := exists_coherentExchange_swap DR V comm
  rw [X.right_exchange_eq t Y fun b => by rw [hY]; exact swapM_mulVec_single _ _]
  exact hY

/-- The opposite of an exchange of the wires is the exchange of the wires. -/
theorem RouteEntrance.exchange_eq_swap_of_opposite (X : RouteEntrance D DL DR C) (s t : EntranceCode)
    (h : (X.ex s t).exchange = swapM (Ty s) (Ty t)) : (X.ex t s).exchange = swapM (Ty t) (Ty s) := by
  rw [X.opposite, h, swapM_conjTranspose]

end Datum

theorem swapM_mul_apply {A B Z : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (M : Matrix (A × B) Z ℂ) (b : B) (a : A) (z : Z) : (swapM A B * M) (b, a) z = M (a, b) z := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (a, b)]
  · simp [swapM]
  · intro c _ hc
    have : ¬ (a = c.1 ∧ b = c.2) := fun h => hc (Prod.ext h.1.symm h.2.symm)
    simp [swapM, this]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **The compression of the exchange of the colours to the classes is the exchange of the classes.** -/
theorem rightCarryClassPassage_swapM {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype K] [DecidableEq K] (N : Matrix I J ℂ) (iso : Nᴴ * N = 1) :
    rightCarryClassPassage N (swapM I K) = swapM J K := by
  ext ⟨k, j⟩ ⟨j', k'⟩
  have h := congrFun (congrFun iso j) j'
  rw [Matrix.mul_apply] at h
  rw [rightCarryClassPassage, Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [swapM_mul_apply, Matrix.kronecker_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp only [mul_ite, mul_one, mul_zero, Matrix.conjTranspose_apply] at h ⊢
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [h, Matrix.one_apply]
  by_cases hk : k = k' <;> by_cases e : j = j' <;> simp [swapM, hk, e]

section Class

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  {C : D.RightEntranceCarriers DR.control period phasePeriod}

/-- **The self-exchange of the class code** (Section 14, the self-passages: the compression `S_D` of `G`): the
exchange of the class code with itself at the entrance is the compression to the classes of the passage `g` of the
class code through the right colour wire. -/
theorem RouteEntrance.class_exchange_eq (X : RouteEntrance D DL DR C) :
    (X.ex .classCode .classCode).exchange =
      rightCarryClassPassage
        (FramedProductData.rightCarryChartForControl (half := 1) D DR.control C.positive C.hadamard C.fine
          C.fine).neutralChart
        (reverseEndCoarsePassage (rightPowerRightMatrix D.presentation.field.complexEmbedding
          DR.control.conjugate C.fine C.baseStart.val C.baseFinish.val)) := by
  obtain ⟨G, hG, point⟩ := D.exists_originalBankRightFineOwnPassage DL DR C
  obtain ⟨Y, hY, diag⟩ := (FramedProductData.rightCarryChartForControl (half := 1) D DR.control C.positive
    C.hadamard C.fine C.fine).exists_rightNeutralFineSelfPassage DR.control G point (X.finite _ _)
  have copied : Y.exchange * copyMatrix (Envelope.FieldReaderClass
      (rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2)) = copyMatrix _ := by
    ext p j
    have h := congrFun (diag j) p
    rw [Matrix.mulVec_single_one] at h
    rw [Matrix.mul_apply, Finset.sum_eq_single (j, j)]
    · have h' : Y.exchange p (j, j) = if p = (j, j) then 1 else 0 := by
        simpa [Matrix.col_apply, Pi.single_apply] using h
      rw [h']
      simp [copyMatrix, Prod.ext_iff]
    · intro c _ hc
      have : ¬ (c.1 = j ∧ c.2 = j) := fun e => hc (Prod.ext e.1 e.2)
      simp [copyMatrix, this]
    · intro hn
      exact absurd (Finset.mem_univ _) hn
  rw [X.self_exchange_eq .classCode Y copied, hY, hG]

end Class

end SymPlGH.Record.Direct
