module

public import SymPlGH.Problem.Paid.PaidQrimCrossingAtBank

/-!
# Exact contraction of the two paid channels of a rim crossing

Each exposed return has its two original row ends. Between them
the retained return is carried by the two physical mask factors.
A rim interval with m crossed darts has 2m private column
colours on its side of the crossing tensors.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open Matrix SymPlGH.Core
open scoped Classical BigOperators Matrix

variable {X Y K Q : Type} [Fintype X] [Field K]

/-- Isolate the unnormalised row masks from the two exact crossing
entries. The paid normalised carrier absorbs the original return on
both sides. -/
theorem qrimReturn_withTwoCrossings (transfer R : Matrix X X K)
    (column : Matrix Y Y K) (W : X → X → Y → Y → K) (price width : K)
    (left : transfer * R = R) (right : R * transfer = R)
    (read : ∀ a b i j, W a b i j = price * ((width • transfer) a b) * column i j)
    (a b : X) (i j k l : Y) :
    (∑ u : X, ∑ v : X, W a u i j * R u v * W v b k l) =
      (price * width)^2 * R a b * column i j * column k l := by
  let factor := (price * width)^2 * column i j * column k l
  have contraction :
      (∑ u : X, ∑ v : X, transfer a u * R u v * transfer v b) =
        (transfer * (R * transfer)) a b := by
    simp only [Matrix.mul_apply,Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    exact mul_assoc _ _ _
  calc
    _ = factor * (∑ u : X, ∑ v : X, transfer a u * R u v * transfer v b) := by
      simp only [Finset.mul_sum,read,Matrix.smul_apply,smul_eq_mul]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      dsimp only [factor]
      ring
    _ = _ := by rw [contraction,right,left]; dsimp only [factor]; ring

variable [Fintype Y] [DecidableEq Q]

/-- One step of the physical Q mask has exactly the width of its
original column fibre when an extra internal colour is summed. -/
theorem qrimColumnMask_mul (tag : Y → Q) (mask : Matrix Y Y K) (width : ℕ)
    (size : ∀ i : Y, Nat.card {j : Y // tag j = tag i} = width)
    (entry : ∀ i j, mask i j = if tag i = tag j then 1 else 0) :
    mask * mask = (width : K) • mask := by
  ext i j
  simp only [Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul]
  have term (k : Y) : mask i k * mask k j =
      if tag k = tag i then mask i j else 0 := by
    by_cases equal : tag k = tag i
    · rw [entry i k,entry k j,entry i j]
      simp [equal]
    · rw [entry i k,ite_eq_right (Ne.symm equal),zero_mul,ite_eq_right equal]
  simp_rw [term]
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,← Fintype.card_subtype,
    ← Nat.card_eq_fintype_card,size i]

/-- Pay the exact class width once for each private Q vertex on
a nonempty column path. -/
theorem qrimColumnPath_pow [dec : DecidableEq Y] (tag : Y → Q) (mask : Matrix Y Y K) (width : ℕ)
    (size : ∀ i : Y, Nat.card {j : Y // tag j = tag i} = width)
    (entry : ∀ i j, mask i j = if tag i = tag j then 1 else 0)
    (privateSites : ℕ) :
    mask^(privateSites+1) = ((width : K)^privateSites) • mask := by
  induction privateSites with
  | zero => simp
  | succ n ih =>
    rw [pow_succ _ (n+1),ih,smul_mul_assoc,qrimColumnMask_mul tag mask width size entry,
      smul_smul,← pow_succ]

/-- A column interval with m crossings keeps its original two
endpoints. Each crossed dart contributes two extra Q factors and
two free private column colours. -/
theorem qrimColumnInterval_pow [dec : DecidableEq Y] (tag : Y → Q) (mask : Matrix Y Y K) (width : ℕ)
    (size : ∀ i : Y, Nat.card {j : Y // tag j = tag i} = width)
    (entry : ∀ i j, mask i j = if tag i = tag j then 1 else 0)
    (crossings : ℕ) :
    mask^(2*crossings+1) = ((width : K)^(2*crossings)) • mask :=
  qrimColumnPath_pow tag mask width size entry (2*crossings)

section Width

variable {n : ℕ}

/-- The already paid diagonal of the original crossing determines the
width of its literal opposite code. -/
theorem qrimColumnClassWidth_of_crossing
    (H : Matrix (Fin n) (Fin n) ℂ) (hadamard : H.IsHadamard)
    (P : Setoid (Fin n)) (root : Fin n)
    (read : ∀ i, classFourCycle H P (hadamardColumnDual H hadamard P) root i root i = (n : ℂ)^2)
    (i : Fin n) :
    (matrixAverageClass P root).card * (matrixAverageClass (hadamardColumnDual H hadamard P) i).card = n := by
  let Q := hadamardColumnDual H hadamard P
  let rowSize := (matrixAverageClass P root).card
  let colSize := (matrixAverageClass Q i).card
  have occupied (x y u v : Fin n) (hx : x ∈ matrixAverageClass Q i) (hy : y ∈ matrixAverageClass Q i)
      (hu : u ∈ matrixAverageClass P root) (hv : v ∈ matrixAverageClass P root) :
      diamondColumnPhase H x y u * star (diamondColumnPhase H x y v) = 1 := by
    have xy : Q.r y x := Q.trans (Q.symm ((mem_matrixAverageClass Q).mp hy)) ((mem_matrixAverageClass Q).mp hx)
    have uv : P.r u v := P.trans (P.symm ((mem_matrixAverageClass P).mp hu)) ((mem_matrixAverageClass P).mp hv)
    have equal := xy u v uv
    rw [equal]
    exact Unitary.mul_star_self_of_mem
      (mul_mem (hadamard.apply_mem v x) (Unitary.star_mem (hadamard.apply_mem v y)))
  have counted : classFourCycle H P Q root i root i = ((rowSize : ℂ) * (colSize : ℂ))^2 := by
    unfold classFourCycle
    calc
      _ = ∑ _ ∈ matrixAverageClass Q i, ∑ _ ∈ matrixAverageClass Q i,
          ∑ _ ∈ matrixAverageClass P root, ∑ _ ∈ matrixAverageClass P root, (1 : ℂ) := by
        refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
        exact Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => occupied x y u v hx hy hu hv
      _ = _ := by
        simp only [Finset.sum_const,nsmul_eq_mul,mul_one,rowSize,colSize]
        ring
  have powers : (rowSize * colSize)^2 = n^2 := by
    exact_mod_cast counted.symm.trans (read i)
  exact Nat.pow_left_injective (by decide : (2 : ℕ) ≠ 0) powers

end Width

namespace TwinPhaseCompletionData

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TypedPendant PlanarHom.HomogeneousSourceOrientation

variable {F : ExactFieldPresentation} {l r q : ℕ} (D : TwinPhaseCompletionData F l r q q)

local notation "Dom" => crossDomains l r

/-- Read the physical multiplicity in the very bank that pays for the
crossing. The multiplier includes the actual original colour twins
at all intervening Q ports. -/
theorem qrimColumnPath_atBank {tag : Fin 2}
    (H : Matrix (Fin q) (Fin q) ℂ) (hadamard : H.IsHadamard)
    (P : Setoid (Fin q)) (root : Fin q)
    (crossing : ∀ a i b j, classFourCycle H P (hadamardColumnDual H hadamard P) a i b j =
      if P.r a b ∧ (hadamardColumnDual H hadamard P).r i j then (q : ℂ)^2 else 0)
    (ordinaryWidth : ℕ) (positive : 0 < ordinaryWidth)
    (ordinary : ∀ a, Nat.card {j : Dom (1-tag) // D.quotientClass j.val = a} = ordinaryWidth)
    (mask : Matrix (Dom (1-tag)) (Dom (1-tag)) F.K)
    (masked : ∀ i j, mask i j =
      if (hadamardColumnDual H hadamard P).r (D.quotientClass i.val) (D.quotientClass j.val) then 1 else 0) :
    let dual := hadamardColumnDual H hadamard P
    let width := (matrixAverageClass dual root).card * ordinaryWidth
    0 < width ∧
      (∀ i : Dom (1-tag), Nat.card {j : Dom (1-tag) //
        dual.r (D.quotientClass i.val) (D.quotientClass j.val)} = width) ∧
      ∀ privateSites, mask^(privateSites+1) = ((width : F.K)^privateSites) • mask := by
  let dual := hadamardColumnDual H hadamard P
  let width := (matrixAverageClass dual root).card * ordinaryWidth
  let oldTag := Quotient.mk dual
  let tagAt (i : Dom (1-tag)) := oldTag (D.quotientClass i.val)
  have diagonal (i : Fin q) : classFourCycle H P dual root i root i = (q : ℂ)^2 := by
    rw [crossing]
    exact ite_eq_left ⟨P.refl _,dual.refl _⟩
  have rowSize : 0 < (matrixAverageClass P root).card :=
    Finset.card_pos.mpr ⟨root,(mem_matrixAverageClass P).mpr (P.refl root)⟩
  have widthAt (i : Fin q) : (matrixAverageClass dual i).card = (matrixAverageClass dual root).card :=
    Nat.eq_of_mul_eq_mul_left rowSize ((qrimColumnClassWidth_of_crossing H hadamard P root diagonal i).trans
      (qrimColumnClassWidth_of_crossing H hadamard P root diagonal root).symm)
  have widthPos : 0 < width := Nat.mul_pos
    (Finset.card_pos.mpr ⟨root,(mem_matrixAverageClass dual).mpr (dual.refl root)⟩) positive
  have tagRead (a b : Fin q) : dual.r a b ↔ oldTag b = oldTag a :=
    ⟨fun related => Quotient.sound (dual.symm related),
      fun name => dual.symm (Quotient.exact name)⟩
  have count (i : Dom (1-tag)) : Nat.card {j : Dom (1-tag) // tagAt j = tagAt i} = width := by
    let a := D.quotientClass i.val
    calc
      _ = Nat.card {j // oldTag j = oldTag a} * ordinaryWidth :=
        natCard_composite_fibre (fun j : Dom (1-tag) => D.quotientClass j.val) oldTag
          (oldTag a) ordinaryWidth ordinary
      _ = (matrixAverageClass dual a).card * ordinaryWidth := by
        rw [Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl _) (fun j => (tagRead a j).symm)),
          Nat.card_eq_fintype_card,Fintype.card_subtype,matrixAverageClass]
      _ = width := by rw [widthAt]
  have onTags (i j : Dom (1-tag)) : mask i j = if tagAt i = tagAt j then 1 else 0 := by
    rw [masked]
    exact if_congr (show dual.r (D.quotientClass i.val) (D.quotientClass j.val) ↔ tagAt i = tagAt j from
      (tagRead _ _).trans eq_comm) rfl rfl
  refine ⟨widthPos,fun i => ?_,
    qrimColumnPath_pow (dec := Subtype.instDecidableEq) tagAt mask width count onTags⟩
  exact (Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl _) (fun j => tagRead _ _))).trans (count i)

/-- Read the physical multiplicity in the very bank that pays for the
crossing. The multiplier includes the actual original colour twins
at all intervening Q ports. -/
theorem qrimColumnInterval_atBank {tag : Fin 2}
    (H : Matrix (Fin q) (Fin q) ℂ) (hadamard : H.IsHadamard)
    (P : Setoid (Fin q)) (root : Fin q)
    (crossing : ∀ a i b j, classFourCycle H P (hadamardColumnDual H hadamard P) a i b j =
      if P.r a b ∧ (hadamardColumnDual H hadamard P).r i j then (q : ℂ)^2 else 0)
    (ordinaryWidth : ℕ) (positive : 0 < ordinaryWidth)
    (ordinary : ∀ a, Nat.card {j : Dom (1-tag) // D.quotientClass j.val = a} = ordinaryWidth)
    (mask : Matrix (Dom (1-tag)) (Dom (1-tag)) F.K)
    (masked : ∀ i j, mask i j =
      if (hadamardColumnDual H hadamard P).r (D.quotientClass i.val) (D.quotientClass j.val) then 1 else 0) :
    let dual := hadamardColumnDual H hadamard P
    let width := (matrixAverageClass dual root).card * ordinaryWidth
    0 < width ∧
      (∀ i : Dom (1-tag), Nat.card {j : Dom (1-tag) //
        dual.r (D.quotientClass i.val) (D.quotientClass j.val)} = width) ∧
      ∀ crossings, mask^(2*crossings+1) = ((width : F.K)^(2*crossings)) • mask := by
  obtain ⟨positiveWidth, count, path⟩ :=
    D.qrimColumnPath_atBank H hadamard P root crossing ordinaryWidth positive ordinary mask masked
  exact ⟨positiveWidth, count, fun crossings => path (2*crossings)⟩

end TwinPhaseCompletionData

end SymPlGH.TwoSorted
