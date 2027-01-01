module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.MatrixUnitRoleKeys
public import SymPlGH.Evaluation.Ordinary.Record.Strands.KeyedParity

/-!
# Constant parity sums at the letters of the roles from the moves of their matrix indices

See Lemma 17.27.

The **slot parity** of a coordinate is the sum of the parities of the indices on its strands (`coordSlotPar`), that of
a tuple of coordinates of a word the sum over its letters (`wordSlotPar`). For a copy, a split, a cup and a cap of
odd letters whose blocks keep the units of the slots their letters route (as for their keyed forms, `copy_keyedM`,
…), when the parity of the index on a row or column strand is the parity of the index of its slot and the unit strands
are even: the letters joining two slots have parity sum zero (the indices agree on the support); the letter of the
unit strands has parity sum zero; and when the slot parity of the output and the input together is the same at all
nonzero entries, the carrier has constant parity sum, the total minus the others (`copy_parM`, `split_parM`, `cup_parM`,
`cap_parM`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators

section SlotPar

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {n : ℕ} {σ : Fin n → L}
  {k : ℕ} {s : Fin n → ℕ} (tup : ∀ x (l l' : J₀), Φ.Idx (.letter (σ x)) l l' → Fin (s x) → Fin k)
  (parI : Fin k → ZMod 2)

/-- **The slot parity of a coordinate**: the sum of the parities of the indices on its strands. -/
def coordSlotPar (x : Fin n) (t : Fin (pdim Φ σ x)) : ZMod 2 := ∑ j, parI (tupT Φ σ s tup x t j)

/-- **The slot parity of a tuple of coordinates of a word**: the sum of the slot parities of its coordinates. -/
def wordSlotPar : ∀ w : List (Fin n), WordIdx (pdim Φ σ) w → ZMod 2
  | [], _ => 0
  | x :: w, o => coordSlotPar tup parI x o.1 + wordSlotPar w o.2

/-- The slot parity of a coordinate of a letter with two strands. -/
theorem coordSlotPar_two (x : Fin n) (hs : s x = 2) (t : Fin (pdim Φ σ x)) :
    coordSlotPar tup parI x t = parI (tupT Φ σ s tup x t ⟨0, by omega⟩) + parI (tupT Φ σ s tup x t ⟨1, by omega⟩) := by
  unfold coordSlotPar
  have e : ∀ (m : ℕ) (hm : m = 2) (f : Fin m → ZMod 2), ∑ j, f j = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
    intro m hm f
    subst hm
    rw [Fin.sum_univ_two]
    rfl
  exact e _ hs _

/-- The slot parity of a coordinate of a letter with four strands. -/
theorem coordSlotPar_four (x : Fin n) (hs : s x = 4) (t : Fin (pdim Φ σ x)) :
    coordSlotPar tup parI x t = parI (tupT Φ σ s tup x t ⟨0, by omega⟩) + parI (tupT Φ σ s tup x t ⟨1, by omega⟩) +
      parI (tupT Φ σ s tup x t ⟨2, by omega⟩) + parI (tupT Φ σ s tup x t ⟨3, by omega⟩) := by
  unfold coordSlotPar
  have e : ∀ (m : ℕ) (hm : m = 4) (f : Fin m → ZMod 2),
      ∑ j, f j = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩ := by
    intro m hm f
    subst hm
    rw [Fin.sum_univ_four]
    rfl
  exact e _ hs _

end SlotPar

section Roles

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {n : ℕ} {σ : Fin n → L}
  {G : Type} [DecidableEq G] {k sd : ℕ} [NeZero k] [NeZero sd] (crd : G × Fin k ↪ Fin sd)
  {s : Fin n → ℕ} {gr : ∀ x (l l' : J₀), Φ.Idx (.letter (σ x)) l l' → G}
  {tup : ∀ x (l l' : J₀), Φ.Idx (.letter (σ x)) l l' → Fin (s x) → Fin k}
  {Blk : Type} [DecidableEq Blk] {B : ℕ} {Acts : Fin n → Prop} [DecidablePred Acts]
  (Srow Scol : ∀ x, Acts x → IdxShift (Fin (pdim Φ σ x)) Blk B) (parI : Fin k → ZMod 2) (upar : Blk → Fin B → ZMod 2)

/-- **The letters of a copy have constant parity sums** (Lemma 17.19): under the laws of its keyed form, when the
parities of the row and the column strand of `A` are those of the indices of their slots and the slot parity of the
output and the input together is the same at all nonzero entries, the column letter and the cup letter have parity
sum zero and the row letter, the carrier, a constant one. -/
theorem copy_parM (a : Fin n) (hA : Acts a) (hs : s a = 2) {wo wi : List (Fin n)} (hwo : wo = [a, a])
    (hwi : wi = [a]) (K : Matrix (WordIdx (pdim Φ σ) wo) (WordIdx (pdim Φ σ) wi) ℂ)
    (hC : ∀ i r r', posOp wo (PosFam.single 1 (letterOps Acts Scol i r r')) * K =
      K * posOp wi (PosFam.single 0 (letterOps Acts Scol i r r')))
    (hU : ∀ i r r', posOp wo (PosFam.single 0 (letterOps Acts Scol i r' r)) * K =
      posOp wo (PosFam.single 1 (letterOps Acts Srow i r r')) * K)
    (Qo Qi : ℕ → ∀ x : Fin n, Fin (pdim Φ σ x) → Prop)
    (hnz : ∀ o i, K o i ≠ 0 → WordIn Qo wo o ∧ WordIn Qi wi i)
    (hbC : ∀ m, IdxStrand tup a (Scol a hA) ⟨1, by omega⟩ (Qo m a) ∧
      IdxStrand tup a (Scol a hA) ⟨1, by omega⟩ (Qi m a))
    (hpR : ∀ t, parI (tupT Φ σ s tup a t ⟨0, by omega⟩) = upar ((Srow a hA).blk t) ((Srow a hA).idx t))
    (hpC : ∀ t, parI (tupT Φ σ s tup a t ⟨1, by omega⟩) = upar ((Scol a hA).blk t) ((Scol a hA).idx t))
    (htot : ∀ o i o' i', K o i ≠ 0 → K o' i' ≠ 0 →
      wordSlotPar tup parI wo o + wordSlotPar tup parI wi i = wordSlotPar tup parI wo o' + wordSlotPar tup parI wi i')
    (j : Fin 3) :
    KeySumConst parI (copyPos crd) (fun o i => K o i) (fun o => toListS s wo (tupCoords Φ σ crd s gr tup wo o))
      (fun i => toListS s wi (tupCoords Φ σ crd s gr tup wi i)) j := by
  subst hwo hwi
  have h1 : 1 < ([a, a] : List (Fin n)).length := by simp
  have h0 : 0 < ([a, a] : List (Fin n)).length := by simp
  have h0' : 0 < ([a] : List (Fin n)).length := by simp
  set SO1 := wordShift Acts Scol [a, a] 1 h1 hA
  set SI0 := wordShift Acts Scol [a] 0 h0' hA
  set SC0 := wordShift Acts Scol [a, a] 0 h0 hA
  set SR1 := wordShift Acts Srow [a, a] 1 h1 hA
  have hCom : OpCommute SO1 SI0 K := fun i r r' => by
    have e := hC i r r'
    rw [posOp_single_op Acts Scol i r r' [a, a] 1 h1 hA, posOp_single_op Acts Scol i r r' [a] 0 h0' hA] at e
    exact e
  have hBal : OpBalancedOut SC0 SR1 K := fun i r r' => by
    have e := hU i r r'
    rw [posOp_single_op Acts Scol i r' r [a, a] 0 h0 hA, posOp_single_op Acts Srow i r r' [a, a] 1 h1 hA] at e
    exact e
  have hc1 : KeySumConst parI (copyPos crd) (fun o i => K o i)
      (fun o => toListS s [a, a] (tupCoords Φ σ crd s gr tup [a, a] o))
      (fun i => toListS s [a] (tupCoords Φ σ crd s gr tup [a] i)) 1 := keySumConst_of_eq fun o i he => by
    obtain ⟨⟨-, hq₂, -⟩, -⟩ := hnz _ _ he
    rw [copyPos_coords crd a hs]
    show parI (tupT Φ σ s tup a o.2.1 ⟨1, _⟩) = parI (tupT Φ σ s tup a i.1 ⟨1, _⟩)
    rw [hpC, hpC]
    exact (hCom.support he ((hbC 1).1.live _ hq₂)).elim (congrArg₂ upar)
  have hc2 : KeySumConst parI (copyPos crd) (fun o i => K o i)
      (fun o => toListS s [a, a] (tupCoords Φ σ crd s gr tup [a, a] o))
      (fun i => toListS s [a] (tupCoords Φ σ crd s gr tup [a] i)) 2 := keySumConst_of_eq fun o i he => by
    obtain ⟨⟨hq₁, -, -⟩, -⟩ := hnz _ _ he
    rw [copyPos_coords crd a hs]
    show parI (tupT Φ σ s tup a o.2.1 ⟨0, _⟩) = parI (tupT Φ σ s tup a o.1 ⟨1, _⟩)
    rw [hpR, hpC]
    exact ((hBal.support he ((hbC 0).1.live _ hq₁)).elim (congrArg₂ upar)).symm
  have hc0 : KeySumConst parI (copyPos crd) (fun o i => K o i)
      (fun o => toListS s [a, a] (tupCoords Φ σ crd s gr tup [a, a] o))
      (fun i => toListS s [a] (tupCoords Φ σ crd s gr tup [a] i)) 0 := by
    refine keySumConst_of_total 0 (fun o i => wordSlotPar tup parI [a, a] o + wordSlotPar tup parI [a] i) htot
      (fun o i _ => ?_) fun j hj => ?_
    · rw [Fin.sum_univ_three]
      unfold keySum
      rw [copyPos_coords crd a hs, copyPos_coords crd a hs, copyPos_coords crd a hs]
      simp only [wordSlotPar, add_zero]
      rw [coordSlotPar_two tup parI a hs, coordSlotPar_two tup parI a hs, coordSlotPar_two tup parI a hs]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      ring
    · fin_cases j
      · exact absurd rfl hj
      · exact hc1
      · exact hc2
  fin_cases j
  · exact hc0
  · exact hc1
  · exact hc2

/-- **The letters of a split have constant parity sums** (Section 17; `b` the orientation): under the laws of its
keyed form, when the parities of the row and the column strands are those of the indices of their slots, the unit
strand of the odd letter is even and the slot parity of the output and the input together is the same at all nonzero
entries, the letters joining two slots and the letter of the unit strands have parity sum zero and the letter of the
multiplicity strands, the carrier, a constant one. -/
theorem split_parM (b : Bool) (x a : Fin n) (hX : Acts x) (hA : Acts a) (hsx : s x = 4) (hsa : s a = 2)
    {wo wi : List (Fin n)} (hwo : wo = [x, a]) (hwi : wi = [x])
    (K : Matrix (WordIdx (pdim Φ σ) wo) (WordIdx (pdim Φ σ) wi) ℂ)
    (hR : ∀ i r r', posOp wo (PosFam.single 0 (letterOps Acts Srow i r r')) * K =
      K * posOp wi (PosFam.single 0 (letterOps Acts Srow i r r')))
    (hC : ∀ i r r', posOp wo (PosFam.single 1 (letterOps Acts Scol i r r')) * K =
      K * posOp wi (PosFam.single 0 (letterOps Acts Scol i r r')))
    (hU : ∀ i r r', posOp wo (PosFam.single 0 (letterOps Acts Scol i r' r)) * K =
      posOp wo (PosFam.single 1 (letterOps Acts Srow i r r')) * K)
    (Qo Qi : ℕ → ∀ y : Fin n, Fin (pdim Φ σ y) → Prop)
    (hnz : ∀ o i, K o i ≠ 0 → WordIn Qo wo o ∧ WordIn Qi wi i)
    (hbRx : ∀ m, IdxStrand tup x (Srow x hX) ⟨0, by omega⟩ (Qo m x) ∧
      IdxStrand tup x (Srow x hX) ⟨0, by omega⟩ (Qi m x))
    (hbCx : ∀ m, IdxStrand tup x (Scol x hX) ⟨3, by omega⟩ (Qo m x) ∧
      IdxStrand tup x (Scol x hX) ⟨3, by omega⟩ (Qi m x))
    (hbCa : ∀ m, IdxStrand tup a (Scol a hA) ⟨1, by omega⟩ (Qo m a))
    (hpRx : ∀ t, parI (tupT Φ σ s tup x t ⟨0, by omega⟩) = upar ((Srow x hX).blk t) ((Srow x hX).idx t))
    (hpCx : ∀ t, parI (tupT Φ σ s tup x t ⟨3, by omega⟩) = upar ((Scol x hX).blk t) ((Scol x hX).idx t))
    (hpRa : ∀ t, parI (tupT Φ σ s tup a t ⟨0, by omega⟩) = upar ((Srow a hA).blk t) ((Srow a hA).idx t))
    (hpCa : ∀ t, parI (tupT Φ σ s tup a t ⟨1, by omega⟩) = upar ((Scol a hA).blk t) ((Scol a hA).idx t))
    (hu : ∀ t, parI (tupT Φ σ s tup x t ⟨if b then 1 else 2, by split <;> omega⟩) = 0)
    (htot : ∀ o i o' i', K o i ≠ 0 → K o' i' ≠ 0 →
      wordSlotPar tup parI wo o + wordSlotPar tup parI wi i = wordSlotPar tup parI wo o' + wordSlotPar tup parI wi i')
    (j : Fin 5) :
    KeySumConst parI (splitPos crd) (fun o i => K o i) (fun o => toListS s wo (tupCoords Φ σ crd s gr tup wo o))
      (fun i => toListS s wi (tupCoords Φ σ crd s gr tup wi i)) j := by
  subst hwo hwi
  have h0 : 0 < ([x, a] : List (Fin n)).length := by simp
  have h1 : 1 < ([x, a] : List (Fin n)).length := by simp
  have h0' : 0 < ([x] : List (Fin n)).length := by simp
  set SR0 := wordShift Acts Srow [x, a] 0 h0 hX
  set SRi := wordShift Acts Srow [x] 0 h0' hX
  set SC1 := wordShift Acts Scol [x, a] 1 h1 hA
  set SCi := wordShift Acts Scol [x] 0 h0' hX
  set SC0 := wordShift Acts Scol [x, a] 0 h0 hX
  set SR1 := wordShift Acts Srow [x, a] 1 h1 hA
  have hRc : OpCommute SR0 SRi K := fun i r r' => by
    have e := hR i r r'
    rw [posOp_single_op Acts Srow i r r' [x, a] 0 h0 hX, posOp_single_op Acts Srow i r r' [x] 0 h0' hX] at e
    exact e
  have hCc : OpCommute SC1 SCi K := fun i r r' => by
    have e := hC i r r'
    rw [posOp_single_op Acts Scol i r r' [x, a] 1 h1 hA, posOp_single_op Acts Scol i r r' [x] 0 h0' hX] at e
    exact e
  have hUb : OpBalancedOut SC0 SR1 K := fun i r r' => by
    have e := hU i r r'
    rw [posOp_single_op Acts Scol i r' r [x, a] 0 h0 hX, posOp_single_op Acts Srow i r r' [x, a] 1 h1 hA] at e
    exact e
  have hc0 : KeySumConst parI (splitPos crd) (fun o i => K o i)
      (fun o => toListS s [x, a] (tupCoords Φ σ crd s gr tup [x, a] o))
      (fun i => toListS s [x] (tupCoords Φ σ crd s gr tup [x] i)) 0 := keySumConst_of_eq fun o i he => by
    obtain ⟨⟨hq₁, -, -⟩, -⟩ := hnz _ _ he
    rw [splitPos_coords crd x a hsx hsa]
    show parI (tupT Φ σ s tup x o.1 ⟨0, _⟩) = parI (tupT Φ σ s tup x i.1 ⟨0, _⟩)
    rw [hpRx, hpRx]
    exact (hRc.support he ((hbRx 0).1.live _ hq₁)).elim (congrArg₂ upar)
  have hc3 : KeySumConst parI (splitPos crd) (fun o i => K o i)
      (fun o => toListS s [x, a] (tupCoords Φ σ crd s gr tup [x, a] o))
      (fun i => toListS s [x] (tupCoords Φ σ crd s gr tup [x] i)) 3 := keySumConst_of_eq fun o i he => by
    obtain ⟨⟨-, hq₂, -⟩, -⟩ := hnz _ _ he
    rw [splitPos_coords crd x a hsx hsa]
    show parI (tupT Φ σ s tup a o.2.1 ⟨1, _⟩) = parI (tupT Φ σ s tup x i.1 ⟨3, _⟩)
    rw [hpCa, hpCx]
    exact (hCc.support he ((hbCa 1).live _ hq₂)).elim (congrArg₂ upar)
  have hc4 : KeySumConst parI (splitPos crd) (fun o i => K o i)
      (fun o => toListS s [x, a] (tupCoords Φ σ crd s gr tup [x, a] o))
      (fun i => toListS s [x] (tupCoords Φ σ crd s gr tup [x] i)) 4 := keySumConst_of_eq fun o i he => by
    obtain ⟨⟨hq₁, -, -⟩, -⟩ := hnz _ _ he
    rw [splitPos_coords crd x a hsx hsa]
    show parI (tupT Φ σ s tup a o.2.1 ⟨0, _⟩) = parI (tupT Φ σ s tup x o.1 ⟨3, _⟩)
    rw [hpRa, hpCx]
    exact ((hUb.support he ((hbCx 0).1.live _ hq₁)).elim (congrArg₂ upar)).symm
  have hsum : ∀ (o : WordIdx (pdim Φ σ) [x, a]) (i : WordIdx (pdim Φ σ) [x]),
      ∑ j, keySum parI (splitPos crd) j (toListS s [x, a] (tupCoords Φ σ crd s gr tup [x, a] o))
        (toListS s [x] (tupCoords Φ σ crd s gr tup [x] i)) =
        wordSlotPar tup parI [x, a] o + wordSlotPar tup parI [x] i := fun o i => by
    rw [Fin.sum_univ_five]
    unfold keySum
    simp only [splitPos_coords crd x a hsx hsa, wordSlotPar, add_zero]
    rw [coordSlotPar_four tup parI x hsx, coordSlotPar_four tup parI x hsx, coordSlotPar_two tup parI a hsa]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
    ring
  have hunit : ∀ jj : Fin 5, jj.val = (if b then 1 else 2) → KeySumConst parI (splitPos crd) (fun o i => K o i)
      (fun o => toListS s [x, a] (tupCoords Φ σ crd s gr tup [x, a] o))
      (fun i => toListS s [x] (tupCoords Φ σ crd s gr tup [x] i)) jj := fun jj hjj =>
    keySumConst_of_val 0 fun o i _ => by
      unfold keySum
      rw [splitPos_coords crd x a hsx hsa]
      cases b
      · obtain rfl : jj = 2 := Fin.ext (by simpa using hjj)
        show parI (tupT Φ σ s tup x o.1 ⟨2, _⟩) + parI (tupT Φ σ s tup x i.1 ⟨2, _⟩) = 0
        have e1 := hu o.1
        have e2 := hu i.1
        simp only [Bool.false_eq_true, ↓reduceIte] at e1 e2
        rw [e1, e2, add_zero]
      · obtain rfl : jj = 1 := Fin.ext (by simpa using hjj)
        show parI (tupT Φ σ s tup x o.1 ⟨1, _⟩) + parI (tupT Φ σ s tup x i.1 ⟨1, _⟩) = 0
        have e1 := hu o.1
        have e2 := hu i.1
        simp only [↓reduceIte] at e1 e2
        rw [e1, e2, add_zero]
  cases b
  · have hc2 := hunit 2 rfl
    have hc1 : KeySumConst parI (splitPos crd) (fun o i => K o i)
        (fun o => toListS s [x, a] (tupCoords Φ σ crd s gr tup [x, a] o))
        (fun i => toListS s [x] (tupCoords Φ σ crd s gr tup [x] i)) 1 :=
      keySumConst_of_total 1 _ htot (fun o i _ => hsum o i) fun j hj => by
        fin_cases j
        · exact hc0
        · exact absurd rfl hj
        · exact hc2
        · exact hc3
        · exact hc4
    fin_cases j
    · exact hc0
    · exact hc1
    · exact hc2
    · exact hc3
    · exact hc4
  · have hc1 := hunit 1 rfl
    have hc2 : KeySumConst parI (splitPos crd) (fun o i => K o i)
        (fun o => toListS s [x, a] (tupCoords Φ σ crd s gr tup [x, a] o))
        (fun i => toListS s [x] (tupCoords Φ σ crd s gr tup [x] i)) 2 :=
      keySumConst_of_total 2 _ htot (fun o i _ => hsum o i) fun j hj => by
        fin_cases j
        · exact hc0
        · exact hc1
        · exact absurd rfl hj
        · exact hc3
        · exact hc4
    fin_cases j
    · exact hc0
    · exact hc1
    · exact hc2
    · exact hc3
    · exact hc4

/-- **The letters of a cup of two odd letters have constant parity sums** (Section 17; `b` the orientation): under the
laws of its keyed form, when the parities of the row and the column strands are those of the indices of their slots,
the unit strands are even and the slot parity of the output and the input together is the same at all nonzero
entries, the letters joining two slots and the letter of the unit strands have parity sum zero and the letter of the
multiplicity strands, the carrier, a constant one. -/
theorem cup_parM (b : Bool) (x y a : Fin n) (hX : Acts x) (hY : Acts y) (hA : Acts a) (hsx : s x = 4)
    (hsy : s y = 4) (hsa : s a = 2) {wo wi : List (Fin n)} (hwo : wo = [x, y]) (hwi : wi = [a])
    (K : Matrix (WordIdx (pdim Φ σ) wo) (WordIdx (pdim Φ σ) wi) ℂ)
    (hR : ∀ i r r', posOp wo (PosFam.single 0 (letterOps Acts Srow i r r')) * K =
      K * posOp wi (PosFam.single 0 (letterOps Acts Srow i r r')))
    (hC : ∀ i r r', posOp wo (PosFam.single 1 (letterOps Acts Scol i r r')) * K =
      K * posOp wi (PosFam.single 0 (letterOps Acts Scol i r r')))
    (hU : ∀ i r r', posOp wo (PosFam.single 0 (letterOps Acts Scol i r' r)) * K =
      posOp wo (PosFam.single 1 (letterOps Acts Srow i r r')) * K)
    (Qo Qi : ℕ → ∀ z : Fin n, Fin (pdim Φ σ z) → Prop)
    (hnz : ∀ o i, K o i ≠ 0 → WordIn Qo wo o ∧ WordIn Qi wi i)
    (hbRx : ∀ m, IdxStrand tup x (Srow x hX) ⟨0, by omega⟩ (Qo m x))
    (hbCx : ∀ m, IdxStrand tup x (Scol x hX) ⟨3, by omega⟩ (Qo m x))
    (hbCy : ∀ m, IdxStrand tup y (Scol y hY) ⟨3, by omega⟩ (Qo m y))
    (hpRx : ∀ t, parI (tupT Φ σ s tup x t ⟨0, by omega⟩) = upar ((Srow x hX).blk t) ((Srow x hX).idx t))
    (hpCx : ∀ t, parI (tupT Φ σ s tup x t ⟨3, by omega⟩) = upar ((Scol x hX).blk t) ((Scol x hX).idx t))
    (hpRy : ∀ t, parI (tupT Φ σ s tup y t ⟨0, by omega⟩) = upar ((Srow y hY).blk t) ((Srow y hY).idx t))
    (hpCy : ∀ t, parI (tupT Φ σ s tup y t ⟨3, by omega⟩) = upar ((Scol y hY).blk t) ((Scol y hY).idx t))
    (hpRa : ∀ t, parI (tupT Φ σ s tup a t ⟨0, by omega⟩) = upar ((Srow a hA).blk t) ((Srow a hA).idx t))
    (hpCa : ∀ t, parI (tupT Φ σ s tup a t ⟨1, by omega⟩) = upar ((Scol a hA).blk t) ((Scol a hA).idx t))
    (hux : ∀ t, parI (tupT Φ σ s tup x t ⟨if b then 1 else 2, by split <;> omega⟩) = 0)
    (huy : ∀ t, parI (tupT Φ σ s tup y t ⟨if b then 2 else 1, by split <;> omega⟩) = 0)
    (htot : ∀ o i o' i', K o i ≠ 0 → K o' i' ≠ 0 →
      wordSlotPar tup parI wo o + wordSlotPar tup parI wi i = wordSlotPar tup parI wo o' + wordSlotPar tup parI wi i')
    (j : Fin 5) :
    KeySumConst parI (cupPos crd) (fun o i => K o i) (fun o => toListS s wo (tupCoords Φ σ crd s gr tup wo o))
      (fun i => toListS s wi (tupCoords Φ σ crd s gr tup wi i)) j := by
  subst hwo hwi
  have h0 : 0 < ([x, y] : List (Fin n)).length := by simp
  have h1 : 1 < ([x, y] : List (Fin n)).length := by simp
  have h0' : 0 < ([a] : List (Fin n)).length := by simp
  set SR0 := wordShift Acts Srow [x, y] 0 h0 hX
  set SRi := wordShift Acts Srow [a] 0 h0' hA
  set SC1 := wordShift Acts Scol [x, y] 1 h1 hY
  set SCi := wordShift Acts Scol [a] 0 h0' hA
  set SC0 := wordShift Acts Scol [x, y] 0 h0 hX
  set SR1 := wordShift Acts Srow [x, y] 1 h1 hY
  have hRc : OpCommute SR0 SRi K := fun i r r' => by
    have e := hR i r r'
    rw [posOp_single_op Acts Srow i r r' [x, y] 0 h0 hX, posOp_single_op Acts Srow i r r' [a] 0 h0' hA] at e
    exact e
  have hCc : OpCommute SC1 SCi K := fun i r r' => by
    have e := hC i r r'
    rw [posOp_single_op Acts Scol i r r' [x, y] 1 h1 hY, posOp_single_op Acts Scol i r r' [a] 0 h0' hA] at e
    exact e
  have hUb : OpBalancedOut SC0 SR1 K := fun i r r' => by
    have e := hU i r r'
    rw [posOp_single_op Acts Scol i r' r [x, y] 0 h0 hX, posOp_single_op Acts Srow i r r' [x, y] 1 h1 hY] at e
    exact e
  have hc0 : KeySumConst parI (cupPos crd) (fun o i => K o i)
      (fun o => toListS s [x, y] (tupCoords Φ σ crd s gr tup [x, y] o))
      (fun i => toListS s [a] (tupCoords Φ σ crd s gr tup [a] i)) 0 := keySumConst_of_eq fun o i he => by
    obtain ⟨⟨hq₁, -, -⟩, -⟩ := hnz _ _ he
    rw [cupPos_coords crd x y a hsx hsy hsa]
    show parI (tupT Φ σ s tup x o.1 ⟨0, _⟩) = parI (tupT Φ σ s tup a i.1 ⟨0, _⟩)
    rw [hpRx, hpRa]
    exact (hRc.support he ((hbRx 0).live _ hq₁)).elim (congrArg₂ upar)
  have hc1 : KeySumConst parI (cupPos crd) (fun o i => K o i)
      (fun o => toListS s [x, y] (tupCoords Φ σ crd s gr tup [x, y] o))
      (fun i => toListS s [a] (tupCoords Φ σ crd s gr tup [a] i)) 1 := keySumConst_of_eq fun o i he => by
    obtain ⟨⟨-, hq₂, -⟩, -⟩ := hnz _ _ he
    rw [cupPos_coords crd x y a hsx hsy hsa]
    show parI (tupT Φ σ s tup y o.2.1 ⟨3, _⟩) = parI (tupT Φ σ s tup a i.1 ⟨1, _⟩)
    rw [hpCy, hpCa]
    exact (hCc.support he ((hbCy 1).live _ hq₂)).elim (congrArg₂ upar)
  have hc4 : KeySumConst parI (cupPos crd) (fun o i => K o i)
      (fun o => toListS s [x, y] (tupCoords Φ σ crd s gr tup [x, y] o))
      (fun i => toListS s [a] (tupCoords Φ σ crd s gr tup [a] i)) 4 := keySumConst_of_eq fun o i he => by
    obtain ⟨⟨hq₁, -, -⟩, -⟩ := hnz _ _ he
    rw [cupPos_coords crd x y a hsx hsy hsa]
    show parI (tupT Φ σ s tup y o.2.1 ⟨0, _⟩) = parI (tupT Φ σ s tup x o.1 ⟨3, _⟩)
    rw [hpRy, hpCx]
    exact ((hUb.support he ((hbCx 0).live _ hq₁)).elim (congrArg₂ upar)).symm
  have hsum : ∀ (o : WordIdx (pdim Φ σ) [x, y]) (i : WordIdx (pdim Φ σ) [a]),
      ∑ j, keySum parI (cupPos crd) j (toListS s [x, y] (tupCoords Φ σ crd s gr tup [x, y] o))
        (toListS s [a] (tupCoords Φ σ crd s gr tup [a] i)) =
        wordSlotPar tup parI [x, y] o + wordSlotPar tup parI [a] i := fun o i => by
    rw [Fin.sum_univ_five]
    unfold keySum
    simp only [cupPos_coords crd x y a hsx hsy hsa, wordSlotPar, add_zero]
    rw [coordSlotPar_four tup parI x hsx, coordSlotPar_four tup parI y hsy, coordSlotPar_two tup parI a hsa]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
    ring
  cases b
  · have hc3 : KeySumConst parI (cupPos crd) (fun o i => K o i)
        (fun o => toListS s [x, y] (tupCoords Φ σ crd s gr tup [x, y] o))
        (fun i => toListS s [a] (tupCoords Φ σ crd s gr tup [a] i)) 3 :=
      keySumConst_of_val 0 fun o i _ => by
        unfold keySum
        rw [cupPos_coords crd x y a hsx hsy hsa]
        show parI (tupT Φ σ s tup y o.2.1 ⟨1, _⟩) + parI (tupT Φ σ s tup x o.1 ⟨2, _⟩) = 0
        have e1 := huy o.2.1
        have e2 := hux o.1
        simp only [Bool.false_eq_true, ↓reduceIte] at e1 e2
        rw [e1, e2, add_zero]
    have hc2 : KeySumConst parI (cupPos crd) (fun o i => K o i)
        (fun o => toListS s [x, y] (tupCoords Φ σ crd s gr tup [x, y] o))
        (fun i => toListS s [a] (tupCoords Φ σ crd s gr tup [a] i)) 2 :=
      keySumConst_of_total 2 _ htot (fun o i _ => hsum o i) fun j hj => by
        fin_cases j
        · exact hc0
        · exact hc1
        · exact absurd rfl hj
        · exact hc3
        · exact hc4
    fin_cases j
    · exact hc0
    · exact hc1
    · exact hc2
    · exact hc3
    · exact hc4
  · have hc2 : KeySumConst parI (cupPos crd) (fun o i => K o i)
        (fun o => toListS s [x, y] (tupCoords Φ σ crd s gr tup [x, y] o))
        (fun i => toListS s [a] (tupCoords Φ σ crd s gr tup [a] i)) 2 :=
      keySumConst_of_val 0 fun o i _ => by
        unfold keySum
        rw [cupPos_coords crd x y a hsx hsy hsa]
        show parI (tupT Φ σ s tup y o.2.1 ⟨2, _⟩) + parI (tupT Φ σ s tup x o.1 ⟨1, _⟩) = 0
        have e1 := huy o.2.1
        have e2 := hux o.1
        simp only [↓reduceIte] at e1 e2
        rw [e1, e2, add_zero]
    have hc3 : KeySumConst parI (cupPos crd) (fun o i => K o i)
        (fun o => toListS s [x, y] (tupCoords Φ σ crd s gr tup [x, y] o))
        (fun i => toListS s [a] (tupCoords Φ σ crd s gr tup [a] i)) 3 :=
      keySumConst_of_total 3 _ htot (fun o i _ => hsum o i) fun j hj => by
        fin_cases j
        · exact hc0
        · exact hc1
        · exact hc2
        · exact absurd rfl hj
        · exact hc4
    fin_cases j
    · exact hc0
    · exact hc1
    · exact hc2
    · exact hc3
    · exact hc4

/-- **The letters of a cap of two odd letters have constant parity sums** (Section 17; `b` the orientation): under
the laws of its keyed form, when the parities of the row and the column strands are those of the indices of their
slots, the unit strands are even and the slot parity of the input is the same at all nonzero entries, the letters
joining two slots and the letter of the unit strands have parity sum zero and the letter of the multiplicity strands,
the carrier, a constant one. -/
theorem cap_parM (b : Bool) (x y : Fin n) (hX : Acts x) (hY : Acts y) (hsx : s x = 4) (hsy : s y = 4)
    {wo wi : List (Fin n)} (hwo : wo = []) (hwi : wi = [x, y])
    (K : Matrix (WordIdx (pdim Φ σ) wo) (WordIdx (pdim Φ σ) wi) ℂ)
    (hP0 : ∀ i r r', K * posOp wi (PosFam.single 1 (letterOps Acts Srow i r r')) =
      K * posOp wi (PosFam.single 0 (letterOps Acts Scol i r' r)))
    (hP3 : ∀ i r r', K * posOp wi (PosFam.single 0 (letterOps Acts Srow i r r')) =
      K * posOp wi (PosFam.single 1 (letterOps Acts Scol i r' r)))
    (Qi : ℕ → ∀ z : Fin n, Fin (pdim Φ σ z) → Prop)
    (hnz : ∀ o i, K o i ≠ 0 → WordIn Qi wi i)
    (hbRx : ∀ m, IdxStrand tup x (Srow x hX) ⟨0, by omega⟩ (Qi m x))
    (hbRy : ∀ m, IdxStrand tup y (Srow y hY) ⟨0, by omega⟩ (Qi m y))
    (hpRx : ∀ t, parI (tupT Φ σ s tup x t ⟨0, by omega⟩) = upar ((Srow x hX).blk t) ((Srow x hX).idx t))
    (hpCx : ∀ t, parI (tupT Φ σ s tup x t ⟨3, by omega⟩) = upar ((Scol x hX).blk t) ((Scol x hX).idx t))
    (hpRy : ∀ t, parI (tupT Φ σ s tup y t ⟨0, by omega⟩) = upar ((Srow y hY).blk t) ((Srow y hY).idx t))
    (hpCy : ∀ t, parI (tupT Φ σ s tup y t ⟨3, by omega⟩) = upar ((Scol y hY).blk t) ((Scol y hY).idx t))
    (hux : ∀ t, parI (tupT Φ σ s tup x t ⟨if b then 1 else 2, by split <;> omega⟩) = 0)
    (huy : ∀ t, parI (tupT Φ σ s tup y t ⟨if b then 2 else 1, by split <;> omega⟩) = 0)
    (htot : ∀ o i o' i', K o i ≠ 0 → K o' i' ≠ 0 →
      wordSlotPar tup parI wo o + wordSlotPar tup parI wi i = wordSlotPar tup parI wo o' + wordSlotPar tup parI wi i')
    (j : Fin 4) :
    KeySumConst parI (capPos crd) (fun o i => K o i) (fun o => toListS s wo (tupCoords Φ σ crd s gr tup wo o))
      (fun i => toListS s wi (tupCoords Φ σ crd s gr tup wi i)) j := by
  subst hwo hwi
  have h0 : 0 < ([x, y] : List (Fin n)).length := by simp
  have h1 : 1 < ([x, y] : List (Fin n)).length := by simp
  set SR0 := wordShift Acts Srow [x, y] 0 h0 hX
  set SC0 := wordShift Acts Scol [x, y] 0 h0 hX
  set SR1 := wordShift Acts Srow [x, y] 1 h1 hY
  set SC1 := wordShift Acts Scol [x, y] 1 h1 hY
  have hPa : OpPairedIn SR1 SC0 K := fun i r r' => by
    have e := hP0 i r r'
    rw [posOp_single_op Acts Srow i r r' [x, y] 1 h1 hY, posOp_single_op Acts Scol i r' r [x, y] 0 h0 hX] at e
    exact e
  have hPb : OpPairedIn SR0 SC1 K := fun i r r' => by
    have e := hP3 i r r'
    rw [posOp_single_op Acts Srow i r r' [x, y] 0 h0 hX, posOp_single_op Acts Scol i r' r [x, y] 1 h1 hY] at e
    exact e
  have hc0 : KeySumConst parI (capPos crd) (fun o i => K o i)
      (fun o => toListS s [] (tupCoords Φ σ crd s gr tup [] o))
      (fun i => toListS s [x, y] (tupCoords Φ σ crd s gr tup [x, y] i)) 0 := keySumConst_of_eq fun o i he => by
    obtain ⟨-, hq₂, -⟩ := hnz _ _ he
    rw [capPos_coords crd x y hsx hsy]
    show parI (tupT Φ σ s tup y i.2.1 ⟨0, _⟩) = parI (tupT Φ σ s tup x i.1 ⟨3, _⟩)
    rw [hpRy, hpCx]
    exact (hPa.support he ((hbRy 1).live _ hq₂)).elim (congrArg₂ upar)
  have hc3 : KeySumConst parI (capPos crd) (fun o i => K o i)
      (fun o => toListS s [] (tupCoords Φ σ crd s gr tup [] o))
      (fun i => toListS s [x, y] (tupCoords Φ σ crd s gr tup [x, y] i)) 3 := keySumConst_of_eq fun o i he => by
    obtain ⟨hq₁, -, -⟩ := hnz _ _ he
    rw [capPos_coords crd x y hsx hsy]
    show parI (tupT Φ σ s tup y i.2.1 ⟨3, _⟩) = parI (tupT Φ σ s tup x i.1 ⟨0, _⟩)
    rw [hpCy, hpRx]
    exact ((hPb.support he ((hbRx 0).live _ hq₁)).elim (congrArg₂ upar)).symm
  have hsum : ∀ (o : WordIdx (pdim Φ σ) ([] : List (Fin n))) (i : WordIdx (pdim Φ σ) [x, y]),
      ∑ j, keySum parI (capPos crd) j (toListS s [] (tupCoords Φ σ crd s gr tup [] o))
        (toListS s [x, y] (tupCoords Φ σ crd s gr tup [x, y] i)) =
        wordSlotPar tup parI [] o + wordSlotPar tup parI [x, y] i := fun o i => by
    rw [Fin.sum_univ_four]
    unfold keySum
    simp only [capPos_coords crd x y hsx hsy, wordSlotPar, add_zero, zero_add]
    rw [coordSlotPar_four tup parI x hsx, coordSlotPar_four tup parI y hsy]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  cases b
  · have hc1 : KeySumConst parI (capPos crd) (fun o i => K o i)
        (fun o => toListS s [] (tupCoords Φ σ crd s gr tup [] o))
        (fun i => toListS s [x, y] (tupCoords Φ σ crd s gr tup [x, y] i)) 1 :=
      keySumConst_of_val 0 fun o i _ => by
        unfold keySum
        rw [capPos_coords crd x y hsx hsy]
        show parI (tupT Φ σ s tup y i.2.1 ⟨1, _⟩) + parI (tupT Φ σ s tup x i.1 ⟨2, _⟩) = 0
        have e1 := huy i.2.1
        have e2 := hux i.1
        simp only [Bool.false_eq_true, ↓reduceIte] at e1 e2
        rw [e1, e2, add_zero]
    have hc2 : KeySumConst parI (capPos crd) (fun o i => K o i)
        (fun o => toListS s [] (tupCoords Φ σ crd s gr tup [] o))
        (fun i => toListS s [x, y] (tupCoords Φ σ crd s gr tup [x, y] i)) 2 :=
      keySumConst_of_total 2 _ htot (fun o i _ => hsum o i) fun j hj => by
        fin_cases j
        · exact hc0
        · exact hc1
        · exact absurd rfl hj
        · exact hc3
    fin_cases j
    · exact hc0
    · exact hc1
    · exact hc2
    · exact hc3
  · have hc2 : KeySumConst parI (capPos crd) (fun o i => K o i)
        (fun o => toListS s [] (tupCoords Φ σ crd s gr tup [] o))
        (fun i => toListS s [x, y] (tupCoords Φ σ crd s gr tup [x, y] i)) 2 :=
      keySumConst_of_val 0 fun o i _ => by
        unfold keySum
        rw [capPos_coords crd x y hsx hsy]
        show parI (tupT Φ σ s tup y i.2.1 ⟨2, _⟩) + parI (tupT Φ σ s tup x i.1 ⟨1, _⟩) = 0
        have e1 := huy i.2.1
        have e2 := hux i.1
        simp only [↓reduceIte] at e1 e2
        rw [e1, e2, add_zero]
    have hc1 : KeySumConst parI (capPos crd) (fun o i => K o i)
        (fun o => toListS s [] (tupCoords Φ σ crd s gr tup [] o))
        (fun i => toListS s [x, y] (tupCoords Φ σ crd s gr tup [x, y] i)) 1 :=
      keySumConst_of_total 1 _ htot (fun o i _ => hsum o i) fun j hj => by
        fin_cases j
        · exact hc0
        · exact absurd rfl hj
        · exact hc2
        · exact hc3
    fin_cases j
    · exact hc0
    · exact hc1
    · exact hc2
    · exact hc3

end Roles

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
