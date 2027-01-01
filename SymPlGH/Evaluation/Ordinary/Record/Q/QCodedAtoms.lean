module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QEntryValue
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelledCells

/-!
# The ribbon form of coded atoms from the ribbon forms of their twisted matrix parts

For type Q the same calculation is first done on the even matrix units, and products involving $X$ use the same
calculation on the full multiplicity spaces; on a closed path the changes of $\sigma$ are fixed, and
$\sigma=t+\sigma_0$ with one independent $t$ per path; a multiplicity product is computed for both choices, and all
remaining $t$ factors can be included in the two separate multiplicity traces on each path (Lemma 17.27).

The program of an atom of type Q is the program of its matrix part with at most one flagged entry, the multiplicity
matrix of its `X` path. At the twist `τ` the flagged entry reads the twisted part `TabS ℓ τ` of its letter
(`qSecProg`), and the coded letter of the flagged entry at the code `c` is the sum over the twist of the twisted parts
weighted by `qWeight ι c τ` (`hcode`). The kernel of a program is linear in the matrix of one of its moves
(`kern_toMove_sum`), so the kernel of the coded program is the weighted sum of the kernels at the two twists
(`kern_qAtomProg`). Hence when the twisted matrix parts of the atoms are the kernels of their programs at the twists
(and, for an atom without a flagged entry, its matrix part is the kernel at the twist `0` and zero at the twist `1`),
the coded atoms are in ribbon form with the weighted sums of their matrix parts (`atomForm_qAtomProg`, the hypothesis
`hR` of `qValueL_of_skel`), and their moves are homogeneous when the tables and twisted parts are (`moveHomog_qCode`,
the hypothesis `hH`). The coded alphabet (`codedTab`, `codedLetter`, `codedTwist`) adds to the plain letters, for every
plain letter and code, the weighted sum of its twisted parts (`codedTab_codedLetter`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Core SymPlGH.Evaluation.Odd.Record LabelProp Strand Ribbon
open scoped BigOperators

namespace Strand

/-! ## Linearity of the kernel in the matrix of one move -/

section Linear

variable {K : Type} [CommRing K] {d : ℕ} [NeZero d] (par : Fin d → ZMod 2) {m : ℕ}

/-- A symbolic move other than a crossing. -/
def SMove.NotCross : SMove m → Prop
  | .cross _ => False
  | _ => True

/-- A step by a combination of matrices is the combination of the steps. -/
theorem step_toMove_sum {ι : Type} (S : Finset ι) (c : ι → K) (B : ι → Matrix (Fin d) (Fin d) K) (s : SMove m)
    (hs : s.NotCross) (ψ : List (Fin d) → K) :
    step par (s.toMove fun _ => ∑ j ∈ S, c j • B j) ψ =
      fun w => ∑ j ∈ S, c j * step par (s.toMove fun _ => B j) ψ w := by
  funext w
  cases s with
  | mat i a =>
    simp only [SMove.toMove, step]
    split_ifs
    · simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ => by ring
    · simp
  | cup i a =>
    simp only [SMove.toMove, step]
    split_ifs
    · simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    · simp
  | cap i a =>
    simp only [SMove.toMove, step]
    split_ifs
    · simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_congr rfl fun (x : Fin d) _ => Finset.sum_comm, Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun (x : Fin d) _ =>
        Finset.sum_congr rfl fun (y : Fin d) _ => by ring
    · simp
  | cross i => exact absurd hs id

/-- **The kernel of a program is linear in the matrix of one of its moves** other than a crossing. -/
theorem kern_toMove_sum {ι : Type} (S : Finset ι) (c : ι → K) (B : ι → Matrix (Fin d) (Fin d) K) (s : SMove m)
    (hs : s.NotCross) (P Q : List (Move K d)) (y x : List (Fin d)) :
    kern par (P ++ (s.toMove fun _ => ∑ j ∈ S, c j • B j) :: Q) y x =
      ∑ j ∈ S, c j * kern par (P ++ (s.toMove fun _ => B j) :: Q) y x := by
  simp only [kern, run_append]
  change run par Q (step par _ (run par P (delta x))) y = ∑ j ∈ S, c j * run par Q (step par _ (run par P (delta x))) y
  rw [step_toMove_sum par S c B s hs, run_sum]

/-- A strand move acts on the same slot for any table. -/
theorem sameSlot_toMove {K' : Type} [CommRing K'] {d' : ℕ} [NeZero d'] (s : SMove m)
    (T : Fin m → Matrix (Fin d) (Fin d) K) (T' : Fin m → Matrix (Fin d') (Fin d') K') :
    SameSlot (s.toMove T) (s.toMove T') := by
  cases s <;> rfl

end Linear

/-! ## Coded atoms -/

section Coded

variable {n : ℕ} {A : Type} {inp out : A → List (Fin n)} {m : ℕ} {E : Type} (atomQ : A → List (E × Bool))
  (inst : E → MoveCode m) (codeLetter : Fin m → Fin 4 → Fin m) {K : Type} [CommRing K] {sd : ℕ} [NeZero sd]
  (Tab : Fin m → Matrix (Fin sd) (Fin sd) K) (TabS : Fin m → Fin 2 → Matrix (Fin sd) (Fin sd) K)

/-- **The program of an atom at a twist**: the moves of its entries, the flagged entry reading the twisted part of its
letter. -/
def qSecProg (a : A) (τ : Fin 2) : List (Move K sd) :=
  (atomQ a).map fun tb => if tb.2 then (inst tb.1).decode.1.toMove (fun _ => TabS (inst tb.1).2.2.1 τ)
    else (codeMove Tab (inst tb.1)).1

/-- The move of a code with a given letter. -/
theorem codeMove_fst_letter (μ : MoveCode m) (ℓ : Fin m) :
    (codeMove Tab (μ.1, μ.2.1, ℓ, μ.2.2.2)).1 = μ.decode.1.toMove (fun _ => Tab ℓ) := by
  obtain ⟨k, i, a, sh⟩ := μ
  simp only [codeMove, MoveCode.decode]
  split_ifs <;> rfl

/-- The move of a coded entry. -/
theorem qCodeMove_eq (cs : List (Fin 4)) (tb : E × Bool) :
    (codeMove Tab (qCodeInst inst codeLetter cs (tb.1, (tb.2, 0)))).1 =
      if tb.2 = true then (inst tb.1).decode.1.toMove (fun _ => Tab (codeLetter (inst tb.1).2.2.1 (cs.getD 0 0)))
      else (codeMove Tab (inst tb.1)).1 := by
  obtain ⟨e, b⟩ := tb
  cases b
  · rfl
  · simp only [qCodeInst, ite_true]
    exact codeMove_fst_letter Tab (inst e) _

/-- Mapping a flag test over unflagged entries takes the `false` branch. -/
theorem map_ite_flag_false {β : Type} (X Y : E × Bool → β) (L : List (E × Bool)) (hL : ∀ z ∈ L, z.2 = false) :
    L.map (fun z => if z.2 = true then X z else Y z) = L.map Y :=
  List.map_congr_left fun z hz => by simp [hL z hz]

/-- A list with exactly one entry satisfying `p` splits around it. -/
theorem exists_split_flag {α : Type} (p : α → Bool) : ∀ l : List α, (l.filter p).length = 1 →
    ∃ pre x post, l = pre ++ x :: post ∧ p x = true ∧ ∀ y ∈ pre ++ post, p y = false
  | [], h => by simp at h
  | y :: l, h => by
    by_cases hy : p y = true
    · rw [List.filter_cons_of_pos hy, List.length_cons, Nat.add_eq_right, List.length_eq_zero_iff,
        List.filter_eq_nil_iff] at h
      exact ⟨[], y, l, rfl, hy, fun z hz => by simpa using h z (by simpa using hz)⟩
    · rw [List.filter_cons_of_neg hy] at h
      obtain ⟨pre, x, post, rfl, hx, hr⟩ := exists_split_flag p l h
      refine ⟨y :: pre, x, post, rfl, hx, fun z hz => ?_⟩
      simp only [List.cons_append, List.mem_cons, List.mem_append] at hz
      rcases hz with rfl | hz
      · simpa using hy
      · exact hr z (List.mem_append.2 hz)

variable {ι : K}

/-- **The kernel of a coded atom is the weighted sum of its kernels at the two twists** when it has one flagged entry,
not a crossing, whose coded letters are the weighted sums of the twisted parts of its letter. -/
theorem kern_qAtomProg (par : Fin sd → ZMod 2) (a : A)
    (hone : ((atomQ a).filter (·.2)).length = 1)
    (hnc : ∀ tb ∈ atomQ a, tb.2 = true → (inst tb.1).decode.1.NotCross)
    (hcode : ∀ tb ∈ atomQ a, tb.2 = true → ∀ c : Fin 4,
      Tab (codeLetter (inst tb.1).2.2.1 c) = ∑ τ, qWeight ι (c : ZMod 4) τ • TabS (inst tb.1).2.2.1 τ)
    (c : ZMod 4) (y x : List (Fin sd)) :
    kern par (qAtomProg atomQ inst codeLetter Tab (a, c)) y x =
      ∑ τ, qWeight ι c τ * kern par (qSecProg atomQ inst Tab TabS a τ) y x := by
  obtain ⟨pre, tb, post, hl, htb, hr⟩ := exists_split_flag (·.2) (atomQ a) hone
  have hmem : tb ∈ atomQ a := by rw [hl]; simp
  have hpre : ∀ z ∈ pre, z.2 = false := fun z hz => hr z (List.mem_append_left _ hz)
  have hpost : ∀ z ∈ post, z.2 = false := fun z hz => hr z (List.mem_append_right _ hz)
  simp only [qAtomProg, qSecProg, hl, List.map_append, List.map_cons, qCodeMove_eq]
  simp only [map_ite_flag_false _ _ pre hpre, map_ite_flag_false _ _ post hpost]
  simp only [show tb.2 = true from htb, ite_true]
  rw [hcode tb hmem htb _]
  exact kern_toMove_sum par Finset.univ (fun τ => qWeight ι c τ) (fun τ => TabS (inst tb.1).2.2.1 τ) _
    (hnc tb hmem htb) _ _ y x

/-- The program of an atom without flagged entries does not depend on the twist. -/
theorem qAtomProg_noFlag (a : A) (hzero : ∀ tb ∈ atomQ a, tb.2 = false) (c : ZMod 4) (τ : Fin 2) :
    qAtomProg atomQ inst codeLetter Tab (a, c) = qSecProg atomQ inst Tab TabS a τ := by
  simp only [qAtomProg, qSecProg]
  refine List.map_congr_left fun z hz => ?_
  rw [qCodeMove_eq, hzero z hz]
  simp

/-- The programs of an atom at two twists act on the same slots. -/
theorem forall₂_sameSlot_qAtomProg (a : A) (c : ZMod 4) :
    List.Forall₂ SameSlot (qAtomProg atomQ inst codeLetter Tab (a, c)) (qSecProg atomQ inst Tab TabS a 0) := by
  simp only [qAtomProg, qSecProg, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  refine List.forall₂_same.2 fun z _ => ?_
  rw [qCodeMove_eq]
  by_cases hz : z.2 = true
  · simp only [hz, ite_true]
    exact sameSlot_toMove _ _ _
  · simp only [hz]
    exact sameSlot_toMove _ _ _

variable (ι) (par : Fin sd → ZMod 2) (sc : Fin n → ℕ)

/-- **The ribbon form of the coded atoms** (the hypothesis `hR` of `qValueL_of_skel`): when every atom has at most one
flagged entry, not a crossing, with coded letters the weighted sums of the twisted parts of its letter, and the
twisted matrix parts of an atom are the kernels of its programs at the twists (for an atom without a flagged entry:
the kernel at the twist `0` and zero at the twist `1`), the coded atoms are in ribbon form with the weighted sums of
the twisted matrix parts. -/
theorem atomForm_qAtomProg
    (M₀ : ∀ a, Fin 2 → Matrix (WordIdx (strandDim (d := sd) sc) (out a)) (WordIdx (strandDim (d := sd) sc) (inp a)) K)
    (hle : ∀ a, ((atomQ a).filter (·.2)).length ≤ 1)
    (hnc : ∀ a, ∀ tb ∈ atomQ a, tb.2 = true → (inst tb.1).decode.1.NotCross)
    (hcode : ∀ a, ∀ tb ∈ atomQ a, tb.2 = true → ∀ c : Fin 4,
      Tab (codeLetter (inst tb.1).2.2.1 c) = ∑ τ, qWeight ι (c : ZMod 4) τ • TabS (inst tb.1).2.2.1 τ)
    (hrange : ∀ a, InRange (qSecProg atomQ inst Tab TabS a 0) (strandLen sc (inp a)))
    (hwidth : ∀ a, widthOut (qSecProg atomQ inst Tab TabS a 0) (strandLen sc (inp a)) = strandLen sc (out a))
    (hM₀ : ∀ a τ y x, M₀ a τ y x = if ((atomQ a).filter (·.2)).length = 1 then
      kern par (qSecProg atomQ inst Tab TabS a τ) (toListS sc _ y) (toListS sc _ x)
      else if τ = 0 then kern par (qSecProg atomQ inst Tab TabS a 0) (toListS sc _ y) (toListS sc _ x) else 0) :
    AtomForm (inp := fun aw : A × ZMod 4 => inp aw.1) (out := fun aw => out aw.1) par sc
      (fun aw => ∑ τ, qWeight ι aw.2 τ • M₀ aw.1 τ) (qAtomProg atomQ inst codeLetter Tab) where
  inRange aw := ((inRange_widthOut_of_sameSlot _ _ (forall₂_sameSlot_qAtomProg atomQ inst codeLetter Tab TabS aw.1
    aw.2) _).1).2 (hrange aw.1)
  widthOut aw := ((inRange_widthOut_of_sameSlot _ _ (forall₂_sameSlot_qAtomProg atomQ inst codeLetter Tab TabS aw.1
    aw.2) _).2).trans (hwidth aw.1)
  mat_eq aw y x := by
    obtain ⟨a, c⟩ := aw
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hM₀]
    by_cases h1 : ((atomQ a).filter (·.2)).length = 1
    · simp only [h1, ite_true]
      exact (kern_qAtomProg atomQ inst codeLetter Tab TabS par a h1 (hnc a) (hcode a) c _ _).symm
    · have h0 : ((atomQ a).filter (·.2)).length = 0 := by have := hle a; omega
      have hzero : ∀ tb ∈ atomQ a, tb.2 = false := fun tb htb => by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff] at h0
        simpa using h0 tb htb
      simp only [h1, ite_false, Fin.sum_univ_two, Fin.isValue, one_ne_zero, mul_zero, add_zero,
        ite_true]
      rw [qAtomProg_noFlag atomQ inst codeLetter Tab TabS a hzero c 0]
      simp [qWeight, fourthPhase]

end Coded

/-! ## The coded alphabet -/

section Alphabet

variable {K : Type} [CommRing K] {sd : ℕ} (ι : K) {m₀ : ℕ} (Tab₀ : Fin m₀ → Matrix (Fin sd) (Fin sd) K)
  (TabS₀ : Fin m₀ → Fin 2 → Matrix (Fin sd) (Fin sd) K)

/-- The plain letter of a letter of the coded alphabet. -/
def codedBase : Fin (m₀ + m₀ * 4) → Fin m₀ :=
  Fin.addCases id fun j => (finProdFinEquiv.symm j).1

/-- **The coded alphabet**: the plain letters, and for every plain letter and code the weighted sum of its twisted
parts. -/
def codedTab : Fin (m₀ + m₀ * 4) → Matrix (Fin sd) (Fin sd) K :=
  Fin.addCases Tab₀ fun j => ∑ τ, qWeight ι (((finProdFinEquiv.symm j).2 : Fin 4) : ZMod 4) τ •
    TabS₀ (finProdFinEquiv.symm j).1 τ

/-- The coded letter of a letter at a code. -/
def codedLetter (ℓ : Fin (m₀ + m₀ * 4)) (c : Fin 4) : Fin (m₀ + m₀ * 4) :=
  Fin.natAdd m₀ (finProdFinEquiv (codedBase ℓ, c))

/-- The twisted parts of a letter of the coded alphabet: those of its plain letter. -/
def codedTwist (ℓ : Fin (m₀ + m₀ * 4)) (τ : Fin 2) : Matrix (Fin sd) (Fin sd) K := TabS₀ (codedBase ℓ) τ

/-- **The coded letters are the weighted sums of the twisted parts** (the hypothesis `hcode`). -/
theorem codedTab_codedLetter (ℓ : Fin (m₀ + m₀ * 4)) (c : Fin 4) :
    codedTab ι Tab₀ TabS₀ (codedLetter ℓ c) = ∑ τ, qWeight ι (c : ZMod 4) τ • codedTwist TabS₀ ℓ τ := by
  simp only [codedTab, codedLetter, codedTwist, Fin.addCases_right, Equiv.symm_apply_apply]

/-- The coded table on the original letters is the original table. -/
theorem codedTab_castAdd (ℓ : Fin m₀) : codedTab ι Tab₀ TabS₀ (Fin.castAdd (m₀ * 4) ℓ) = Tab₀ ℓ := by
  simp only [codedTab, Fin.addCases_left]

/-- The coded twist on the original letters is the original twist. -/
theorem codedTwist_castAdd (ℓ : Fin m₀) (τ : Fin 2) :
    codedTwist TabS₀ (Fin.castAdd (m₀ * 4) ℓ) τ = TabS₀ ℓ τ := by
  simp only [codedTwist, codedBase, Fin.addCases_left, id]

end Alphabet

end Strand

end SymPlGH.Evaluation.Ordinary.TypedRecord
