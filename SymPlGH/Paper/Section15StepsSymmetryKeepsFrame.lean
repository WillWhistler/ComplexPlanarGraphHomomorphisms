module

public import SymPlGH.Paper.Section15StepsLiftsHostSupplyKeepsBank
public import SymPlGH.Paper.Section15GradeZeroRealisableActual
public import SymPlGH.Paper.Section15GradeZeroLetterShift
public import SymPlGH.Paper.Section15GradeZeroOnes
public import SymPlGH.Evaluation.Odd.Fine.FineFrameBank
public import SymPlGH.Evaluation.Frames.CompressTensor
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotPassTie
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedRightFrame

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 15.44(iii), (15.keeps) for the numbering wire of the grade labels

The numberings at a component `c` of the fine opening are the compressed regular frame of the fine code family. The right multiplication of the numberings is carried across a string `L` of fine classes by the
passages of the numbering wire through its letters; in coordinates of the frame this is the conjugation by the
passage `Φ_L` of the frame through `L`, compressed by the coordinates `ι` of the regular range.

The passage of the frame through a string is realisable (the passages of the codes through the fine strands are
members of the palette, cabled over the slots), unitary, carries the vector `𝟙` of the string across (the code
passages fix the unit of a strand), and passes the vector `𝟙` of the frame (its blocks sum to the identity along the
columns). So (15.keeps) holds for it with the part of grade zero `P_X` (`frame_keeps`): `(P ⊗ 1) Φ_L = Φ_L (1 ⊗ P)`.
Compressing by `ι` keeps the identity (`compPass_keeps`), and a map carried across `L` by a passage that keeps
`P_X` commutes with `1 ⊗ P_X` (`keeps_conj_comm`). Hence every map of the numberings carried across a string
commutes with `1 ⊗ P_X` on all of `𝒩 ⊗ X` (`numCarry_gradeZeroProj`).

* `keeps_conj_comm`: `Cᴴ (1 ⊗ M) C` commutes with `1 ⊗ P` when `C (1 ⊗ P) = (P ⊗ 1) C`.
* `carryAcross_conjOpen`: carrying a conjugate `Cᴴ (1 ⊗ M) C` across a letter is the conjugate by the successive passage.
* `strCar`: a string of fine classes as a carrier of the fine code family.
* `frame_keeps`, `compPass_keeps`: (15.keeps) for the passage of the frame and of the numbering wire through a string.
* `numCarry`, `numCarry_gradeZeroProj`: a map of the numberings carried across a string commutes with `1 ⊗ P_X`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Fine MarkedRectangularOperator
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {Y K Z T : Type} [Fintype Y] [DecidableEq Y] [Fintype K] [DecidableEq K] [Fintype Z] [DecidableEq Z]
  [Fintype T] [DecidableEq T]

/-- **A map carried across by a passage that keeps a projection commutes with it**: if
`C (1 ⊗ P) = (P ⊗ 1) C` for a self-adjoint `P`, then `Cᴴ (1 ⊗ M) C` commutes with `1 ⊗ P`. -/
theorem keeps_conj_comm (C : Matrix (Y × K) (K × Y) ℂ) {P : Matrix Y Y ℂ} (hP : Pᴴ = P)
    (hC : C * ((1 : Matrix K K ℂ) ⊗ₖ P) = (P ⊗ₖ (1 : Matrix K K ℂ)) * C) (M : Matrix K K ℂ) :
    Cᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ M) * C * ((1 : Matrix K K ℂ) ⊗ₖ P) =
      ((1 : Matrix K K ℂ) ⊗ₖ P) * (Cᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ M) * C) := by
  have hC' : Cᴴ * (P ⊗ₖ (1 : Matrix K K ℂ)) = ((1 : Matrix K K ℂ) ⊗ₖ P) * Cᴴ := by
    have h := congrArg Matrix.conjTranspose hC
    simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, hP] at h
    exact h.symm
  have hM : ((1 : Matrix Y Y ℂ) ⊗ₖ M) * (P ⊗ₖ (1 : Matrix K K ℂ)) =
      (P ⊗ₖ (1 : Matrix K K ℂ)) * ((1 : Matrix Y Y ℂ) ⊗ₖ M) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_one]
  calc Cᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ M) * C * ((1 : Matrix K K ℂ) ⊗ₖ P)
      = Cᴴ * (((1 : Matrix Y Y ℂ) ⊗ₖ M) * (P ⊗ₖ (1 : Matrix K K ℂ))) * C := by
        rw [Matrix.mul_assoc, hC]; simp only [Matrix.mul_assoc]
    _ = (Cᴴ * (P ⊗ₖ (1 : Matrix K K ℂ))) * ((1 : Matrix Y Y ℂ) ⊗ₖ M) * C := by
        rw [hM]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [hC']; simp only [Matrix.mul_assoc]

/-- The outermost of four sums moved innermost. -/
theorem sum_rot_four {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] (g : α → β → γ → δ → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ e, g a b c e = ∑ b, ∑ c, ∑ e, ∑ a, g a b c e := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]

/-- The entries of the successive passage of a wire through two carriers. -/
theorem succCarrierPass_apply (f : Matrix (Z × K) (K × Z) ℂ) (g : Matrix (T × K) (K × T) ℂ)
    (z : Z) (u : T) (k k' : K) (z' : Z) (u' : T) :
    successiveCarrierPassage f g ((z, u), k) (k', (z', u')) = ∑ h, f (z, h) (k', z') * g (u, k) (h, u') := by
  simp only [successiveCarrierPassage, successiveCablePassage, passageBlock, conjTranspose_apply,
    Matrix.mul_apply, star_sum, star_mul', star_star]

/-- **Carrying a conjugate across a letter**: `carryAcross Pn (Cᴴ (1 ⊗ M) C)` is the conjugate of `1 ⊗ M` by the
successive passage of the wire through the letter and then through the tail. -/
theorem carryAcross_conjOpen (Pn : Matrix (Z × K) (K × Z) ℂ) (C : Matrix (T × K) (K × T) ℂ) (M : Matrix K K ℂ) :
    carryAcross Pn (Cᴴ * ((1 : Matrix T T ℂ) ⊗ₖ M) * C) =
      (successiveCarrierPassage Pn C)ᴴ * ((1 : Matrix (Z × T) (Z × T) ℂ) ⊗ₖ M) * successiveCarrierPassage Pn C := by
  ext ⟨k₁, z, u⟩ ⟨k₂, z', u'⟩
  rw [carryAcross_apply, conj_one_kron_apply]
  simp only [conj_one_kron_apply, Fintype.sum_prod_type, succCarrierPass_apply, star_sum, star_mul',
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z₁ _ => ?_
  have step : ∀ a : K, (∑ b : K, ∑ y : T, ∑ j : K, ∑ j' : K,
      star (Pn (z₁, a) (k₁, z)) * (star (C (y, j) (a, u)) * M j j' * C (y, j') (b, u')) * Pn (z₁, b) (k₂, z')) =
      ∑ y : T, ∑ j : K, ∑ j' : K, ∑ b : K,
        star (Pn (z₁, a) (k₁, z)) * star (C (y, j) (a, u)) * M j j' * (Pn (z₁, b) (k₂, z') * C (y, j') (b, u')) := by
    intro a
    rw [sum_rot_four]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  exact (Finset.sum_congr rfl fun a _ => step a).trans (sum_rot_four (fun (a : K) (y : T) (j j' : K) => ∑ b : K,
    star (Pn (z₁, a) (k₁, z)) * star (C (y, j) (a, u)) * M j j' * (Pn (z₁, b) (k₂, z') * C (y, j') (b, u'))))
    |>.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_comm)

/-- **A passage keeps a projection exactly when the projection commutes with its blocks.** -/
theorem keeps_iff_blocks_comm {U : Type} [Fintype U] [DecidableEq U] (C : Matrix (Y × U) (U × Y) ℂ) (P : Matrix Y Y ℂ) :
    (P ⊗ₖ (1 : Matrix U U ℂ)) * C = C * ((1 : Matrix U U ℂ) ⊗ₖ P) ↔
      ∀ a c, P * passageBlock C a c = passageBlock C a c * P := by
  constructor
  · intro h a c
    ext y z
    have e := congrFun (congrFun h (y, a)) (c, z)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one,
      mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at e
    simp only [Matrix.mul_apply, passageBlock]
    rw [Finset.sum_comm] at e
    simpa only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using e
  · intro h
    ext ⟨y, a⟩ ⟨c, z⟩
    have e := congrFun (congrFun (h a c) y) z
    simp only [Matrix.mul_apply, passageBlock] at e
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one,
      mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [Finset.sum_comm]
    simpa only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using e

/-- **A cable keeps a projection that every passage of the cable keeps.** -/
theorem cablePass_keeps {k : ℕ} {D : Fin k → Type} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    (C : ∀ i, Matrix (Y × D i) (D i × Y) ℂ) (P : Matrix Y Y ℂ)
    (h : ∀ i a c, P * passageBlock (C i) a c = passageBlock (C i) a c * P) :
    (P ⊗ₖ (1 : Matrix (∀ i, D i) (∀ i, D i) ℂ)) * Opened.cablePass C =
      Opened.cablePass C * ((1 : Matrix (∀ i, D i) (∀ i, D i) ℂ) ⊗ₖ P) := by
  rw [keeps_iff_blocks_comm]
  intro a c
  rw [Opened.passageBlock_cablePass]
  have hc : Commute P (List.ofFn fun i => passageBlock (C i) (a i) (c i)).prod :=
    Commute.list_prod_right _ _ fun y hy => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hy
      exact h i (a i) (c i)
  exact hc.eq

end Generic

/-! ### A string of fine classes as a carrier, and the numbering carried across it -/

section Carried

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} {d : FineCodeData X CR CL}
  {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ}

variable (car : ∀ l : FineLetter, F.Carrier (fineWire d l.1))

/-- **A string of fine classes as a carrier** of a code family: the tensor carrier of its letters, the unit carrier
when empty. -/
def strCar : (L : List FineLetter) → F.Carrier (stringWire d L)
  | [] => CodeFamily.Carrier.unitC F
  | l :: L => (car l).tensor (strCar L)

theorem strCar_cons (l : FineLetter) (L : List FineLetter) :
    strCar car (l :: L) = (car l).tensor (strCar car L) := rfl

variable {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ} (R : F.SlotResolution sort k)

/-- **A map of the numberings carried across a string**: `M ⊗ 1` on the empty string, carried across each letter by
the compressed passage of the numbering wire through it. -/
def numCarry (M : Matrix (Fin k) (Fin k) ℂ) :
    (L : List FineLetter) → Matrix (Fin k × stringWire d L) (Fin k × stringWire d L) ℂ
  | [] => M ⊗ₖ (1 : Matrix (stringWire d []) (stringWire d []) ℂ)
  | l :: L => carryAcross (F.compPass (car l) sort R.ι) (numCarry M L)

theorem numCarry_cons (M : Matrix (Fin k) (Fin k) ℂ) (l : FineLetter) (L : List FineLetter) :
    numCarry car R M (l :: L) = carryAcross (F.compPass (car l) sort R.ι) (numCarry car R M L) := rfl

/-- **The carried map is the conjugate by the passage of the numbering wire through the string**:
`Cᴴ (1 ⊗ M) C` for the compressed passage `C` through the carrier of the string. -/
theorem numCarry_eq_conj (M : Matrix (Fin k) (Fin k) ℂ) : ∀ L : List FineLetter,
    numCarry car R M L = (F.compPass (strCar car L) sort R.ι)ᴴ *
      ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ M) * F.compPass (strCar car L) sort R.ι
  | [] => by
    have e := SymPlGH.Evaluation.Odd.Record.compPass_unitC_apply R
    show (M ⊗ₖ (1 : Matrix Unit Unit ℂ)) =
      (F.compPass (CodeFamily.Carrier.unitC F) sort R.ι)ᴴ * ((1 : Matrix Unit Unit ℂ) ⊗ₖ M) *
        F.compPass (CodeFamily.Carrier.unitC F) sort R.ι
    ext ⟨k₁, ⟨⟩⟩ ⟨k₂, ⟨⟩⟩
    rw [conj_one_kron_apply]
    simp only [Fintype.univ_unit, Finset.sum_singleton, e, kroneckerMap_apply, Matrix.one_apply, apply_ite star,
      star_one, star_zero, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  | l :: L => by
    have h := CodeFamily.compPass_tensor R (car l) (strCar car L)
    rw [numCarry_cons, numCarry_eq_conj M L, carryAcross_conjOpen, strCar_cons]
    exact congrArg (fun C : Matrix ((fineWire d l.1 × stringWire d L) × Fin k) (Fin k × (fineWire d l.1 × stringWire d L)) ℂ =>
      Cᴴ * ((1 : Matrix (fineWire d l.1 × stringWire d L) (fineWire d l.1 × stringWire d L) ℂ) ⊗ₖ M) * C) h.symm

/-- **Compressing a passage that keeps a projection keeps it**: if the passage `Φ` of the frame through a carrier
satisfies `(P ⊗ 1) Φ = Φ (1 ⊗ P)`, the compressed passage `C` satisfies `C (1 ⊗ P) = (P ⊗ 1) C`. -/
theorem compPass_keeps {Y : Type} [Fintype Y] [DecidableEq Y] (Q : F.Carrier Y) {P : Matrix Y Y ℂ}
    (h : (P ⊗ₖ (1 : Matrix (F.Tup sort) (F.Tup sort) ℂ)) * F.framePassage Q sort =
      F.framePassage Q sort * ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ P)) :
    F.compPass Q sort R.ι * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ P) =
      (P ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * F.compPass Q sort R.ι := by
  unfold CodeFamily.compPass
  have e1 : (R.ι ⊗ₖ (1 : Matrix Y Y ℂ)) * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ P) =
      ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ P) * (R.ι ⊗ₖ (1 : Matrix Y Y ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_one]
  have e2 : (P ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) * ((1 : Matrix Y Y ℂ) ⊗ₖ R.ιᴴ) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ R.ιᴴ) * (P ⊗ₖ (1 : Matrix (F.Tup sort) (F.Tup sort) ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_one]
  rw [Matrix.mul_assoc, e1, ← Matrix.mul_assoc, Matrix.mul_assoc _ (F.framePassage Q sort), ← h, ← Matrix.mul_assoc,
    ← e2]
  simp only [Matrix.mul_assoc]

/-- **A map of the numberings carried across a string commutes with a projection kept by the frame**: if the
passage of the frame through the string keeps the self-adjoint `P`, then `(1 ⊗ P)` commutes with the carried map. -/
theorem numCarry_comm (M : Matrix (Fin k) (Fin k) ℂ) (L : List FineLetter) {P : Matrix (stringWire d L) (stringWire d L) ℂ}
    (hP : Pᴴ = P)
    (h : (P ⊗ₖ (1 : Matrix (F.Tup sort) (F.Tup sort) ℂ)) * F.framePassage (strCar car L) sort =
      F.framePassage (strCar car L) sort * ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ P)) :
    numCarry car R M L * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ P) =
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ P) * numCarry car R M L := by
  rw [numCarry_eq_conj]
  exact keeps_conj_comm _ hP (compPass_keeps R _ h) M

/-- **(15.keeps) for the passage of a frame through a string, from realisability**: let the frame on the slots
`sort` be read on a word with an isometric chart whose identity is realisable, let the passage of the frame through
a string be realisable (its inverse, from the string beside the frame to the frame beside the string), and let the
code passages through the string fix its unit. Then every realisable orthogonal projection `P` on the string fixing
`𝟙` is kept: `(P ⊗ 1) Φ_L = Φ_L (1 ⊗ P)`. The vector `𝟙` of the frame is transparent for `Φ_L`, the blocks of its
magic arrays summing to the identity along every column. -/
theorem framePassage_keeps_of_mem {N : ℕ} (srt : Fin N → σ) [Nonempty (F.Tup srt)] {Pr : Presentation q q}
    (Rp : ResiduePalette Pr) (Mi : BankAdjointData Rp) {len : ℕ} (word : Fin len → Bool)
    (cur : Fin len → Rp.PortCurrent) (H : Matrix (Fin len → Fin q ⊕ Fin q) (F.Tup srt) ℂ) (iso : Hᴴ * H = 1)
    (wire : (1 : Matrix (F.Tup srt) (F.Tup srt) ℂ) ∈ Rp.currentCodeMapBank word word cur cur H H)
    (L : List FineLetter)
    (finite : (ResidueBoundaryGadget.rays Rp (operatorContour (stringWord d L) (stringWord d L))).Finite)
    (Q : F.Carrier (stringWire d L)) (hrowQ : ∀ t, CarrierRowUnit (Q.pass t))
    (hmem : (F.framePassage Q srt)ᴴ ∈ Rp.currentCodeMapBank (Fin.append (stringWord d L) word)
      (Fin.append word (stringWord d L)) (Fin.append 0 cur) (Fin.append cur 0)
      (orderedProductChart (stringChart d L) H) (orderedProductChart H (stringChart d L)))
    {P : Matrix (stringWire d L) (stringWire d L) ℂ} (hPh : Pᴴ = P) (hPi : P * P = P)
    (hPr : P ∈ Rp.currentCodeMapBank (stringWord d L) (stringWord d L) 0 0 (stringChart d L) (stringChart d L))
    (hP1 : P *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1) :
    (P ⊗ₖ (1 : Matrix (F.Tup srt) (F.Tup srt) ℂ)) * F.framePassage Q srt =
      F.framePassage Q srt * ((1 : Matrix (F.Tup srt) (F.Tup srt) ℂ) ⊗ₖ P) := by
  set Φ := F.framePassage Q srt with hΦ
  have hu := CodeFamily.cablePass_unitary (fun i => Q.pass (srt i)) (fun i => Q.magic (srt i))
  have hU : Φᴴᴴ * Φᴴ = 1 ∧ Φᴴ * Φᴴᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose]; exact ⟨hu.1, hu.2⟩
  have hrow : ∀ a, ∑ b, passageBlock Φᴴ a b = 1 :=
    (rowUnit_adjoint_iff Φ).mpr (carrierRowUnit_cablePass _ fun i => hrowQ (srt i))
  have ht₀ : (fun _ : F.Tup srt => (1 : ℂ)) ≠ 0 := by
    intro h
    have := congrFun h (Classical.arbitrary _)
    simp at this
  have hcol : ∀ c : F.Tup srt, ∑ a, Opened.cableBlocks (fun i => Q.pass (srt i)) a c = 1 :=
    SymPlGH.Evaluation.Odd.Codes.FrameChain.cableBlocks_colSum _ fun i c => (Q.magic (srt i)).columnSum c
  have htr : Transparent Φᴴ (fun _ => (1 : ℂ)) := by
    intro a b
    funext t
    have e := congrFun (congrFun (hcol t) b) a
    simp only [Matrix.sum_apply] at e
    simp only [Matrix.mulVec, dotProduct, passageBlock, Matrix.conjTranspose_apply, mul_one]
    rw [← star_sum]
    change star (∑ x, Opened.cableBlocks (fun i => Q.pass (srt i)) x t b a) = _
    rw [e, Matrix.one_apply]
    by_cases h : a = b
    · subst h; simp
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h]; simp
  have hk := keeps_of_transparent_bank d Rp word cur H Mi iso wire L finite Φᴴ hU hrow ht₀ htr hmem hPh hPi hPr hP1
  unfold KeepsPart at hk
  have h := congrArg Matrix.conjTranspose hk
  simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, hPh,
    Matrix.conjTranspose_conjTranspose] at h
  exact h

end Carried

end SymPlGH.Paper.Section15Steps
