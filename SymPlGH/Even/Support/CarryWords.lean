module

public import SymPlGH.Even.Support.CarryCancel
public import SymPlGH.Even.Support.ClassFrame
public import SymPlGH.Even.Support.WordReduction
public import SymPlGH.Decision.Even.Bound.Params

@[expose] public section

attribute [local simp] Function.swap

/-!
# One complementary carry

In Theorem 42.2, insert the mirror power together with one carry of
complementary grade. Cancel equal lengths and absorb the two resulting code powers in the
regular frames. Only the underlying native objects of the residual family use the shorter
square period. The actual table and the source paths retain their original indices.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Even.Support

open SymPlGH.TwoSorted SymPlGH.Record.Direct SymPlGH.CopyPartition Matrix NativeObject
  MarkedRectangularOperator FieldReaderCycle SymPlGH.Envelope
open scoped Matrix Kronecker

open SymPlGH.Decision.Even.Bound (squareGrades squareGrades_le squareGrades_pos dvd_twice_squareGrades)

section

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

private theorem keep_carrier (A : NativeObject R) : Dominated A (fun _ : Unit => A) :=
  Dominated.single () rfl

/-- Insert a pair on the right and use a cancellation on its first factor. -/
private theorem insertRight (Mi : MirrorData R) {A B T G : NativeObject R}
    (ins : Dominated (unitObj R) (fun _ : Unit => B.tensor T))
    (red : Dominated (A.tensor B) (fun _ : Unit => G)) :
    Dominated A (fun _ : Unit => G.tensor T) := by
  have u : Dominated A (fun _ : Unit => A.tensor (unitObj R)) :=
    Dominated.of_isometry () _ (runit_mem _) (runit_iso _)
  have a : Dominated (A.tensor (B.tensor T)) (fun _ : Unit => (A.tensor B).tensor T) :=
    Dominated.of_isometry () _ (adjoint_mem Mi (assocMat_mem A B T))
      (by rw [Matrix.conjTranspose_conjTranspose]; exact assocMat_coiso A B T)
  refine u.trans fun _ => ((keep_carrier A).tensor ins).trans fun _ => a.trans fun _ => ?_
  exact (red.tensor (keep_carrier T)).reindex (fun _ => ()) (fun _ => rfl)

end

/-- The four letters of the reduction of powers of a carry. -/
inductive CarryStep
  | carry
  | mirror
  | right
  | left
  deriving DecidableEq

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T}
  (C : D.RightEntranceCarriers DR.control period phasePeriod)
  {L' : NativeUniformCodeModel (P := D.transpose.presentation) D.transpose.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
    D.transpose.presentation.field.complexEmbedding}
  {T' : NativeUniformCodeModel (P := D.transpose.presentation) D.transpose.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.transpose.presentation.field.complexEmbedding}
  {DL' : NativeBankShoreData L'} {DR' : NativeBankShoreData T'}
  (C' : D.transpose.RightEntranceCarriers DR'.control period phasePeriod)
  (divides : phasePeriod ∣ period) (twoPower : ∃ a : ℕ, phasePeriod = 2 ^ a)

local notation "FineL" =>
  FieldReaderClass (rightPowerConjugateRows (P := D.transpose.presentation) DR'.control.conjugate 2)

/-- The objects of the four letters: `W`, `V^∨`, `D_R`, `D_L`. -/
def stepObj : CarryStep → NativeObject D.residuePalette
  | .carry => carryW C divides twoPower
  | .mirror => carryV C' divides twoPower
  | .right => classR C divides twoPower
  | .left => classL C' divides twoPower

variable (DL) in
include DL in
/-- **`D_R` passes `W` to the left** (Section 13): the inverse class passage is a native isometry `W D_R → D_R W`. -/
theorem passRight_dominated :
    Dominated ((carryW C divides twoPower).tensor (classR C divides twoPower))
      (fun _ : Unit => (classR C divides twoPower).tensor (carryW C divides twoPower)) := by
  obtain ⟨τ, hτ, -, coiso⟩ := exists_classPass DL C divides twoPower 1
  have hc : (τᴴ)ᴴ * τᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose]
    exact coiso
  exact Dominated.of_isometry () τᴴ (adjoint_mem (MirrorData.ofControl DR.control) hτ) hc

variable (DL') in
include DL' in
/-- **`D_L` passes `V^∨` to the right**: the mirror of the class passage of the transposed datum. -/
theorem passMirror_dominated :
    Dominated ((classL C' divides twoPower).tensor (carryV C' divides twoPower))
      (fun _ : Unit => (carryV C' divides twoPower).tensor (classL C' divides twoPower)) := by
  obtain ⟨τ, hτ, iso, -⟩ := exists_classPass DL' C' divides twoPower 1
  have h := unmirror_mem D hτ
  have t₁ := unmirror_tensor_mem' D (carryObj C' (degreePower C' divides twoPower 0))
    (carryObj C' (degreePower C' divides twoPower 1))
  have t₂ := unmirror_tensor_mem D (carryObj C' (degreePower C' divides twoPower 1))
    (carryObj C' (degreePower C' divides twoPower 0))
  have c := comp_mem (comp_mem t₁ h) t₂
  have e : (1 : Matrix (FineL × FineL) (FineL × FineL) ℂ) * (τ * (1 : Matrix (FineL × FineL) (FineL × FineL) ℂ)) = τ := by
    rw [Matrix.mul_one, Matrix.one_mul]
  refine Dominated.of_isometry () τ ((congrArg (· ∈ ((classL C' divides twoPower).tensor
    (carryV C' divides twoPower)).Hom ((carryV C' divides twoPower).tensor (classL C' divides twoPower))) e).mp c) iso

variable (DL') in
include DL' in
/-- **Every power of `D_L` is dominated by one object of dimension at most `q!`** (Section 42): the mirror
of the class frame of the transposed datum. -/
theorem exists_mirrorFrame_dims (Mi : MirrorData D.residuePalette) (name : NativeSourceUnit period phasePeriod)
    (dRoot : D.presentation.field.K)
    (dRead : D.transpose.presentation.field.complexEmbedding dRoot = balancedCopyScale
      (FramedProductData.rightCarryChartForControl (half := 1) D.transpose DR'.control C'.positive C'.hadamard
        C'.fine C'.fine).fineWidth)
    (finite : ∀ n (word : Fin n → Bool), (ResidueBoundaryGadget.rays D.transpose.residuePalette word).Finite) :
    ∃ K : NativeObject D.residuePalette, Fintype.card K.X ≤ q.factorial ∧ ∀ m : ℕ,
      Dominated (wordObj (fun _ : Unit => classL C' divides twoPower) (List.replicate m ())) (fun _ : Unit => K) := by
  obtain ⟨K, hdim, hK⟩ := exists_classFrame_dims DL' C' divides twoPower name dRoot dRead finite
  refine ⟨unmirrorObj D K, hdim, fun m => ?_⟩
  have pre : Dominated (wordObj (fun _ : Unit => classL C' divides twoPower) (List.replicate m ()))
      (fun _ : Unit => unmirrorObj D (wordObj (fun _ : Unit => carryObj C' (degreePower C' divides twoPower 0))
        (List.replicate m ()))) := by
    refine Dominated.of_isometry () (unmirrorWordIso D (fun _ : Unit => carryObj C' (degreePower C' divides twoPower 0))
      (List.replicate m ()))ᴴ (adjoint_mem Mi (unmirrorWordIso_mem D _ _)) ?_
    rw [Matrix.conjTranspose_conjTranspose]
    exact unmirrorWordIso_coiso D _ _
  exact pre.trans fun _ => Dominated.unmirror D (hK m)

/-- The length of the power of `W` into which the carry of power `k` embeds: `k`, or `period` for `k = 0`. -/
def carryLength (k : Fin period) : ℕ := if k.val = 0 then period else k.val

/-- The carry length is positive. -/
theorem carryLength_pos (k : Fin period) : 0 < carryLength k := by
  unfold carryLength
  split_ifs with h
  · exact Nat.zero_lt_of_lt k.isLt
  · exact Nat.pos_of_ne_zero h

variable (DL) in
include DL in
/-- **Every carry embeds into a power of `W`** (Section 14): `W_k ⪯ W^(carryLength k)`. -/
theorem carry_dominated_carryPower (k : Fin period) :
    Dominated (carryObj C k)
      (fun _ : Unit => wordObj (fun _ : Unit => carryW C divides twoPower) (List.replicate (carryLength k) ())) := by
  have h := carry_dominated_power DL C divides twoPower (carryLength k - 1)
  have e : carryLength k - 1 + 1 = carryLength k := Nat.sub_add_cancel (carryLength_pos k)
  rw [e] at h
  have hk : degreePower C divides twoPower (carryLength k) = k := by
    apply Fin.ext
    rw [degreePower_val]
    unfold carryLength
    split_ifs with h0
    · rw [Nat.mod_self, h0]
    · exact Nat.mod_eq_of_lt k.isLt
  rw [hk] at h
  exact h

variable (DL) in
include DL in
/-- **Every word of carries embeds into a power of `W`.** -/
theorem carryWord_dominated_power : ∀ ks : List (Fin period),
    Dominated (wordObj (fun k => carryObj C k) ks)
      (fun _ : Unit => wordObj (fun _ : Unit => carryW C divides twoPower)
        (List.replicate (ks.map carryLength).sum ()))
  | [] => Dominated.single () rfl
  | k :: ks => by
    have t := ((carry_dominated_carryPower DL C divides twoPower k).tensor (carryWord_dominated_power ks)).reindex
      (C := fun _ : Unit => (wordObj (fun _ : Unit => carryW C divides twoPower)
        (List.replicate (carryLength k) ())).tensor (wordObj (fun _ : Unit => carryW C divides twoPower)
          (List.replicate (ks.map carryLength).sum ()))) (fun _ => ()) (fun _ => rfl)
    refine t.trans fun _ => ?_
    have a := append_dominated (fun _ : Unit => carryW C divides twoPower) (MirrorData.ofControl DR.control)
      (List.replicate (carryLength k) ()) (List.replicate (ks.map carryLength).sum ())
    rw [← List.replicate_add] at a
    simpa only [List.map_cons, List.sum_cons] using a

/-- A shorter residual grade changes neither charge nor chart. -/
theorem carryObj_mod {p : ℕ} (hp : 0 < p) (hle : p ≤ period)
    (hcharge : period ∣ 2 * p) (i : Fin period) :
    carryObj C (⟨i.val % p, lt_of_lt_of_le (Nat.mod_lt _ hp) hle⟩ : Fin period) =
      carryObj C i := by
  let j : Fin period := ⟨i.val % p, lt_of_lt_of_le (Nat.mod_lt _ hp) hle⟩
  have a : j.val ≡ i.val [MOD p] := Nat.mod_modEq i.val p
  have b : 2 * j.val ≡ 2 * i.val [MOD period] := (a.mul_left' 2).of_dvd hcharge
  have cur : (fun _ : Fin 1 => -((2 * j.val : ℕ) : D.residuePalette.PortCurrent)) =
      (fun _ : Fin 1 => -((2 * i.val : ℕ) : D.residuePalette.PortCurrent)) := by
    funext _
    apply congrArg Neg.neg
    exact Prod.ext ((ZMod.natCast_eq_natCast_iff _ _ _).mpr (b.of_dvd C.leftDivides))
      ((ZMod.natCast_eq_natCast_iff _ _ _).mpr (b.of_dvd C.rightDivides))
  have chart : (C.cut j).chart = (C.cut i).chart := by
    rw [C.cut_chart, C.cut_chart]
    congr 2
    funext x
    let y : Fin q := ⟨0, C.positive⟩
    have root (z : Fin q) :
        rightPowerConjugateRows (P := D.presentation) DR.control.conjugate 2 z y ^ p = 1 := by
      unfold rightPowerConjugateRows
      rw [← map_pow, ← pow_mul]
      obtain ⟨k, e⟩ := hcharge
      rw [e, pow_mul, C.torsion, one_pow, map_one]
    have h := congrArg (fun u : D.presentation.field.K => u ^ p) (C.fine.row x y)
    rw [root, mul_pow, root, mul_one] at h
    have hh := congrArg D.presentation.field.complexEmbedding h.symm
    rw [map_pow, map_one] at hh
    change _ ^ (i.val % p) = _
    conv => rhs; rw [← Nat.mod_add_div i.val p, pow_add, pow_mul, hh, one_pow, mul_one]
  change ofCut (C.cut j) = ofCut (C.cut i)
  unfold ofCut
  congr 1

variable (DL) in
include DL in
/-- Split the unit into a length-j power and one carry of the complementary grade. -/
theorem complement (j : ℕ) :
    ∃ i : Fin period, Dominated (unitObj D.residuePalette)
      (fun _ : Unit => (carryPower C divides twoPower j).tensor (carryObj C i)) := by
  have u := unit_dominated_class C divides twoPower
  cases j with
  | zero =>
    refine ⟨degreePower C divides twoPower 0, u.trans fun _ => ?_⟩
    rw [carryPower_zero]
    exact Dominated.of_isometry () _ (lunit_mem _) (lunit_iso _)
  | succ m =>
    let k := period - (m + 1) % period
    have pos : 0 < period := by have := C.large; omega
    have e : degreePower C divides twoPower 0 = degreePower C divides twoPower (m + 1 + k) := by
      apply Fin.ext
      rw [degreePower_val, degreePower_val, Nat.zero_mod, ← Nat.mod_add_mod]
      rw [Nat.add_sub_of_le (Nat.mod_lt (m + 1) pos).le, Nat.mod_self]
    rw [e] at u
    refine ⟨degreePower C divides twoPower k, u.trans fun _ =>
      (carry_split_dominated DL C divides twoPower (m + 1) k).trans fun _ => ?_⟩
    exact ((carry_dominated_power DL C divides twoPower m).tensor
      (keep_carrier (carryObj C (degreePower C divides twoPower k)))).reindex (fun _ => ()) (fun _ => rfl)

variable (DL') in
include DL' in
/-- Some word of mirror carries dominates the unit object. -/
theorem mirror_complement (j : ℕ) :
    ∃ i : Fin period, Dominated (unitObj D.residuePalette) (fun _ : Unit =>
      (wordObj (fun _ : Unit => carryV C' divides twoPower) (List.replicate j ())).tensor
        (unmirrorObj D (carryObj C' i))) := by
  obtain ⟨i, h⟩ := complement DL' C' divides twoPower j
  let A := carryPower C' divides twoPower j
  let T₀ := carryObj C' i
  have pre : Dominated (unitObj D.residuePalette)
      (fun _ : Unit => unmirrorObj D (unitObj D.transpose.residuePalette)) :=
    Dominated.of_isometry () 1 (unmirror_unit_mem D) (by simp)
  have sep : Dominated (unmirrorObj D (A.tensor T₀))
      (fun _ : Unit => (unmirrorObj D A).tensor (unmirrorObj D T₀)) :=
    Dominated.of_isometry () _ (unmirror_tensor_mem D A T₀) (by rw [Matrix.conjTranspose_one, Matrix.one_mul])
  have post : Dominated (unmirrorObj D A) (fun _ : Unit =>
      wordObj (fun _ : Unit => carryV C' divides twoPower) (List.replicate j ())) :=
    Dominated.of_isometry ()
      (unmirrorWordIso D (fun _ : Unit => carryObj C' (degreePower C' divides twoPower 1)) (List.replicate j ()))
      (unmirrorWordIso_mem D _ _) (unmirrorWordIso_iso D _ _)
  refine ⟨i, pre.trans fun _ => (Dominated.unmirror D h).trans fun _ => sep.trans fun _ => ?_⟩
  exact (post.tensor (keep_carrier _)).reindex (fun _ => ()) (fun _ => rfl)

/-- The last factor is one mirror carry, with one representative per square grade. -/
abbrev carryFamily (KR KL : NativeObject D.residuePalette) (i : Fin (squareGrades period)) :=
  (KR.tensor KL).tensor (unmirrorObj D (carryObj C' (Fin.castLE (squareGrades_le period) i)))

variable (DL DL') in
include DL DL' in
/-- Cancel equal powers and retain one complementary grade Theorem 42.2. -/
theorem carryPower_dominated (Mi : MirrorData D.residuePalette)
    {KR KL : NativeObject D.residuePalette}
    (hR : ∀ j, Dominated (wordObj (fun _ : Unit => classR C divides twoPower) (List.replicate j ()))
      (fun _ : Unit => KR))
    (hL : ∀ j, Dominated (wordObj (fun _ : Unit => classL C' divides twoPower) (List.replicate j ()))
      (fun _ : Unit => KL)) (j : ℕ) :
    Dominated (carryPower C divides twoPower j) (carryFamily C' KR KL) := by
  let M := stepObj C C' divides twoPower
  open CarryStep in
    have hwa := pairWord_dominated Mi M (x := carry) (y := right) (x' := right) (y' := carry)
      (passRight_dominated DL C divides twoPower)
    have hbv := pairWord_dominated Mi M (x := left) (y := mirror) (x' := mirror) (y' := left)
      (passMirror_dominated DL' C' divides twoPower)
    have hwv := pairWord_dominated Mi M (x := carry) (y := mirror) (x' := right) (y' := left)
      (carryCancel_dominated DL C DL' C' divides twoPower)
    have h := cancel_many Mi M carry mirror right left hwa hbv hwv j j le_rfl 0 0
    simp only [List.replicate_zero, List.nil_append, List.append_nil, Nat.sub_self, Nat.zero_add] at h
    have join := append_dominated M Mi (List.replicate j carry) (List.replicate j mirror)
    have split := dominated_append M Mi (List.replicate j right) (List.replicate j left)
    rw [wordObj_replicate M carry, wordObj_replicate M mirror] at join
    rw [wordObj_replicate M right, wordObj_replicate M left] at split
    have red : Dominated ((carryPower C divides twoPower j).tensor
        (wordObj (fun _ : Unit => carryV C' divides twoPower) (List.replicate j ())))
        (fun _ : Unit => KR.tensor KL) :=
      join.trans fun _ => h.trans fun _ => split.trans fun _ =>
        ((hR j).tensor (hL j)).reindex (fun _ => ()) (fun _ => rfl)
    obtain ⟨i, ins⟩ := mirror_complement DL' C' divides twoPower j
    have hp := squareGrades_pos (Nat.zero_lt_of_lt C'.large)
    let j' : Fin (squareGrades period) := ⟨i.val % squareGrades period, Nat.mod_lt _ hp⟩
    refine (insertRight Mi ins red).reindex (fun _ => j') (fun _ => ?_)
    unfold carryFamily
    have same : carryObj C' (Fin.castLE (squareGrades_le period) j') = carryObj C' i :=
      carryObj_mod C' hp (squareGrades_le period) (dvd_twice_squareGrades period) i
    rw [same]

/-- A bound on the total size of the carry families. -/
theorem sum_card_carryFamily_le (KR KL : NativeObject D.residuePalette) (hR : Fintype.card KR.X ≤ q.factorial)
    (hL : Fintype.card KL.X ≤ q.factorial) :
    ∑ i : Fin (squareGrades period), Fintype.card (carryFamily C' KR KL i).X ≤
      squareGrades period * q.factorial ^ 2 * q := by
  calc
    _ ≤ ∑ _i : Fin (squareGrades period), q.factorial ^ 2 * q := by
      refine Finset.sum_le_sum fun i _ => ?_
      unfold carryFamily
      rw [Decision.Even.Bound.card_tensor, Decision.Even.Bound.card_tensor, sq]
      have small : Fintype.card (unmirrorObj D (carryObj C' (Fin.castLE (squareGrades_le period) i))).X ≤ q :=
        card_fine_le
      exact Nat.mul_le_mul (Nat.mul_le_mul hR hL) small
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring

variable (DL DL') in
include DL DL' divides twoPower in
/-- The bound for all carry words under the same hypotheses on the two regular frames. -/
theorem exists_carryWordDomination_dims (Mi : MirrorData D.residuePalette)
    (name : NativeSourceUnit period phasePeriod) (dRoot : D.presentation.field.K)
    (dRead : D.presentation.field.complexEmbedding dRoot = balancedCopyScale
      (FramedProductData.rightCarryChartForControl (half := 1) D DR.control C.positive C.hadamard C.fine C.fine).fineWidth)
    (finite : ∀ n (word : Fin n → Bool), (ResidueBoundaryGadget.rays D.residuePalette word).Finite)
    (dRoot' : D.presentation.field.K)
    (dRead' : D.transpose.presentation.field.complexEmbedding dRoot' = balancedCopyScale
      (FramedProductData.rightCarryChartForControl (half := 1) D.transpose DR'.control C'.positive C'.hadamard
        C'.fine C'.fine).fineWidth)
    (finite' : ∀ n (word : Fin n → Bool), (ResidueBoundaryGadget.rays D.transpose.residuePalette word).Finite) :
    ∃ F : Fin (squareGrades period) → NativeObject D.residuePalette,
      (∑ i : Fin (squareGrades period), Fintype.card (F i).X) ≤ squareGrades period * q.factorial ^ 2 * q ∧
      ∀ ks : List (Fin period), Dominated (wordObj (fun k => carryObj C k) ks) F := by
  obtain ⟨KR, hdR, hR⟩ := exists_classFrame_dims DL C divides twoPower name dRoot dRead finite
  obtain ⟨KL, hdL, hL⟩ := exists_mirrorFrame_dims DL' C' divides twoPower Mi name dRoot' dRead' finite'
  refine ⟨carryFamily C' KR KL, sum_card_carryFamily_le C' KR KL hdR hdL, fun ks => ?_⟩
  exact (carryWord_dominated_power DL C divides twoPower ks).trans fun _ =>
    carryPower_dominated DL C DL' C' divides twoPower Mi hR hL _

end SymPlGH.Even.Support
