module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.KeyedHomog
public import SymPlGH.Evaluation.Ordinary.Record.Strands.KeyedStrandData
public import SymPlGH.Evaluation.Ordinary.Record.Strands.MatrixUnitWords
public import SymPlGH.Evaluation.Ordinary.Record.Strands.ProjDiag

/-!
# Constant parity sums at the positions of the letters of a block

See Lemma 17.27.

The **parity sum** of a letter at a nonzero entry of a block is the sum of the parities of the output and the input
index at its positions (`keySum`). A letter whose parity sum is the same at all nonzero entries (`KeySumConst`) is
homogeneous of its shift (`homogMat_keyLetters_shift`). The parity sum is constant at a letter whose two indices have
equal parities on the support (`keySumConst_of_eq`), in particular at a letter joining the indices of two slots whose
units commute with the block, or act alike on it, when the parities of the slot indices are those of the strands
(`keySumConst_of_comm`, `keySumConst_of_balanced`); it stays constant on a smaller support (`KeySumConst.mono`), and
at the carrier it is constant when the sum over all letters is constant and the parity sums at the other letters are
(`keySumConst_of_total`). The operator of a diagonal family at one position of a word is diagonal and reads the entry
there (`posOp_single_diag`, `posOp_single_cons_zero`, `posOp_single_cons_succ`). With these facts for every block of
the guarded roles, the counit and the readers, the letters read off by keys are homogeneous of the shifts read off the
blocks (`keyFrSh`, `homogMat_keyFrL`, `homogMat_keyFrRL`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open scoped BigOperators Kronecker
open Strand SymPlGH.Evaluation.Odd.Record LabelProp

section Sums

variable {S O I : Type} {n m : ℕ} (parI : Fin n → ZMod 2)

/-- **The parity sum of a letter at strand lists**: the parity of the output index plus that of the input index at
the positions of the letter. -/
def keySum (pos : Fin m → S → S → Fin n × Fin n) (j : Fin m) (ys xs : S) : ZMod 2 :=
  parI (pos j ys xs).1 + parI (pos j ys xs).2

/-- **A letter of constant parity sum on a block**: all nonzero entries of the block have one parity sum at the
positions of the letter. -/
def KeySumConst (pos : Fin m → S → S → Fin n × Fin n) (B : O → I → ℂ) (sO : O → S) (sI : I → S) (j : Fin m) :
    Prop :=
  ∀ o i o' i', B o i ≠ 0 → B o' i' ≠ 0 → keySum parI pos j (sO o) (sI i) = keySum parI pos j (sO o') (sI i')

variable {parI} {pos : Fin m → S → S → Fin n × Fin n} {B : O → I → ℂ} {sO : O → S} {sI : I → S}

/-- A letter of constant parity sum keeps it on a block with a smaller support. -/
theorem KeySumConst.mono {j : Fin m} (h : KeySumConst parI pos B sO sI j) {B' : O → I → ℂ}
    (hB : ∀ o i, B' o i ≠ 0 → B o i ≠ 0) : KeySumConst parI pos B' sO sI j :=
  fun o i o' i' he he' => h o i o' i' (hB o i he) (hB o' i' he')

/-- **A letter whose parity sum is a fixed value on the support has constant parity sum.** -/
theorem keySumConst_of_val {j : Fin m} (c : ZMod 2) (h : ∀ o i, B o i ≠ 0 → keySum parI pos j (sO o) (sI i) = c) :
    KeySumConst parI pos B sO sI j :=
  fun o i o' i' he he' => (h o i he).trans (h o' i' he').symm

/-- **A letter joining indices of equal parities on the support has parity sum zero there.** -/
theorem keySumConst_of_eq {j : Fin m}
    (h : ∀ o i, B o i ≠ 0 → parI (pos j (sO o) (sI i)).1 = parI (pos j (sO o) (sI i)).2) :
    KeySumConst parI pos B sO sI j := by
  refine keySumConst_of_val 0 fun o i he => ?_
  unfold keySum
  rw [h o i he]
  have k : ∀ a : ZMod 2, a + a = 0 := by decide
  exact k _

/-- **The parity sum at the carrier from the total**: when the sum of the parity sums over all letters is the same at
all nonzero entries and the parity sums at the letters off the carrier are constant, the parity sum at the carrier is
constant. -/
theorem keySumConst_of_total (c : Fin m) (tot : O → I → ZMod 2)
    (htot : ∀ o i o' i', B o i ≠ 0 → B o' i' ≠ 0 → tot o i = tot o' i')
    (hsum : ∀ o i, B o i ≠ 0 → ∑ j, keySum parI pos j (sO o) (sI i) = tot o i)
    (hj : ∀ j, j ≠ c → KeySumConst parI pos B sO sI j) : KeySumConst parI pos B sO sI c := by
  classical
  intro o i o' i' he he'
  have split : ∀ o i, ∑ j, keySum parI pos j (sO o) (sI i) =
      keySum parI pos c (sO o) (sI i) + ∑ j ∈ Finset.univ.erase c, keySum parI pos j (sO o) (sI i) :=
    fun o i => (Finset.add_sum_erase _ _ (Finset.mem_univ c)).symm
  have hrest : ∑ j ∈ Finset.univ.erase c, keySum parI pos j (sO o) (sI i) =
      ∑ j ∈ Finset.univ.erase c, keySum parI pos j (sO o') (sI i') :=
    Finset.sum_congr rfl fun j hj' => hj j (Finset.ne_of_mem_erase hj') o i o' i' he he'
  have e := (hsum o i he).trans ((htot o i o' i' he he').trans (hsum o' i' he').symm)
  rw [split, split, hrest] at e
  exact add_right_cancel e

end Sums

section Families

variable {S O I Γ : Type} {n m : ℕ} (parI : Fin n → ZMod 2)

/-- **A letter of constant parity sum on a family of blocks**: all nonzero entries of all blocks of the family have
one parity sum at the positions of the letter. -/
def KeySumConstFam (pos : Fin m → S → S → Fin n × Fin n) (B : Γ → O → I → ℂ) (sO : O → S) (sI : I → S) (j : Fin m) :
    Prop :=
  ∀ g o i g' o' i', B g o i ≠ 0 → B g' o' i' ≠ 0 →
    keySum parI pos j (sO o) (sI i) = keySum parI pos j (sO o') (sI i')

open Classical in
/-- **The shift of a letter on a family of blocks**: the parity sum of one nonzero entry of one block, zero when all
blocks vanish. -/
def famShift (pos : Fin m → S → S → Fin n × Fin n) (B : Γ → O → I → ℂ) (sO : O → S) (sI : I → S) (j : Fin m) :
    ZMod 2 :=
  if h : ∃ g o i, B g o i ≠ 0 then
    keySum parI pos j (sO h.choose_spec.choose) (sI h.choose_spec.choose_spec.choose) else 0

variable {parI}

/-- On a family of constant parity sum every nonzero entry joins indices whose parities differ by the shift of the
family. -/
theorem famShift_spec {pos : Fin m → S → S → Fin n × Fin n} {B : Γ → O → I → ℂ} {sO : O → S} {sI : I → S} {j : Fin m}
    (h : KeySumConstFam parI pos B sO sI j) (g : Γ) (o : O) (i : I) (hne : B g o i ≠ 0) :
    parI (pos j (sO o) (sI i)).1 = parI (pos j (sO o) (sI i)).2 + famShift parI pos B sO sI j := by
  classical
  have hex : ∃ g o i, B g o i ≠ 0 := ⟨g, o, i, hne⟩
  have e := h g o i _ _ _ hne hex.choose_spec.choose_spec.choose_spec
  unfold famShift
  rw [dite_eq_left hex, ← e]
  unfold keySum
  have k : ∀ a b : ZMod 2, a = b + (a + b) := by decide
  exact k _ _

end Families

/-! ## Operators at one position of a word -/

section Single

variable {n : ℕ} {dim : Fin n → ℕ}

end Single

/-! ## Letters joining the indices of slots -/

section Slots

variable {O I Blk : Type} {B : ℕ} [DecidableEq O] [DecidableEq I] [DecidableEq Blk] [Fintype O] [Fintype I]
  {S : Type} {n m : ℕ} {parI : Fin n → ZMod 2} {pos : Fin m → S → S → Fin n × Fin n} {K : Matrix O I ℂ}
  {sO : O → S} {sI : I → S} (upar : Blk → Fin B → ZMod 2)

end Slots

/-! ## Homogeneity of the letters read off by keys -/

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record LabelProp CodeLegs

section Frames

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} {ρ : CompiledRoles T N W}
  {n : ℕ} {d : ℕ} [NeZero d] (tagTr : Fin d → G)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] (trX : Bool → J₀ → Fin d → G)
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader}
  {σ' : Fin T.letters → ι} (κ : Lp.K →+* ℂ)
  {sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd) (par : Fin sd → ZMod 2) (parI : Fin n → ZMod 2)
  (K : KeyBlocks ρ Φ σ' (G := G) (n := n) (d := d)) (Fr : GradedFramesOn Φ (someL σ') G n (sOf ρ))
  (tup : ∀ x (l l' : J₀), Φ.Idx (.letter (someL σ' x)) l l' → Fin (sOf ρ x) → Fin n)

set_option hygiene false in
local notation "SO" => (fun o => tupStrands crd Fr tup o)

open Classical in
/-- **The shift of a reader letter read off by keys**: zero on a line, otherwise the shift of the reader letter at
its strand read off the block of the reader at the tag and the label, zero beyond the strands of the letter. -/
def keyReaderSh [NeZero n] (a : Fin T.letters) (j : Fin 4) (v : Fin d) (l : J₀) : ZMod 2 :=
  if ∃ r b, letterOf ρ a = some (.line r b) then 0
  else if hj : j.val < sOf ρ a then
    keyShift parI (readerPos crd (sOf ρ a)) (fun o i => K.reader a v l o i) SO SO ⟨j.val, hj⟩ else 0

/-- **The shifts of the letters read off by keys**: at a configuration and a label, the shift of each letter of a
guarded role, of the counit and of a reader read off its block (the blocks of the edge and the line exchanges
multiplied by the signs of their crossings), zero at the class readers and at the other slots. -/
def keyFrSh [NeZero n] : Slot N T.letters T.signature.coupons → Config d → J₀ → ZMod 2
  | .copyR, τ, l => keyShift parI (copyPos crd) (fun o i => K.copy τ.1 τ.2.1 τ.2.2 l o i) SO SO 0
  | .copyC, τ, l => keyShift parI (copyPos crd) (fun o i => K.copy τ.1 τ.2.1 τ.2.2 l o i) SO SO 1
  | .copyU, τ, l => keyShift parI (copyPos crd) (fun o i => K.copy τ.1 τ.2.1 τ.2.2 l o i) SO SO 2
  | .split b j, τ, l => keyShift parI (splitPos crd) (fun o i => K.split b τ.1 τ.2.1 τ.2.2 l o i) SO SO j
  | .cup b j, τ, l => keyShift parI (cupPos crd) (fun o i => K.cup b τ.1 τ.2.1 τ.2.2 l o i) SO SO j
  | .cap b j, τ, l => keyShift parI (capPos crd) (fun o i => K.cap b τ.1 τ.2.1 τ.2.2 l o i) SO SO j
  | .edge b j, τ, l => keyShift parI (edgePos crd)
      (fun o i => κ (edgeSign par (tupStrands crd Fr tup i)) * K.edge b τ.1 τ.2.1 τ.2.2 l o i) SO SO j
  | .even r j, τ, l => keyShift parI (evenFieldPos crd) (fun o i => K.evenField r τ.1 τ.2.1 τ.2.2 l o i) SO SO j
  | .oddF r b j, τ, l => keyShift parI (oddFieldPos crd) (fun o i => K.oddField r b τ.1 τ.2.1 τ.2.2 l o i) SO SO j
  | .leaf r b j, τ, l => keyShift parI (oddLeafPos crd) (fun o i => K.oddLeaf r b τ.1 τ.2.1 τ.2.2 l o i) SO SO j
  | .exch ℓ b j, τ, l => keyShift parI (exchPos crd)
      (fun o i => κ (exchSg par (tupStrands crd Fr tup i)) * K.exch ℓ b τ.1 τ.2.1 τ.2.2 l o i) SO SO j
  | .counitU, τ, l => keyShift parI (counitPos crd) (fun o i => K.counit τ.1 l o i) SO SO 0
  | .reader a j, τ, l => keyReaderSh crd parI K Fr tup a j τ.1 l
  | .rootU, _, l => keyShift parI (rootPos crd) (fun o i => K.root l o i) SO SO 0
  | .swap ℓ ℓ', _, l => famShift parI (swapPos crd)
      (fun g o i => κ (swapSg par (tupStrands crd Fr tup i)) * K.swap ℓ ℓ' l g o i) SO SO 0
  | .blockA c j, _, l => famShift parI
      (blockPos crd (strandLen (sOf ρ) ((withReaders T.signature).output (Fin.castAdd T.letters c)) - 2))
      (fun g o i => K.block c l g o i) SO SO j
  | .lineCup ℓ, _, l => parI (K.lineIdx ℓ l).2 + parI (K.lineIdx ℓ l).1
  | _, _, _ => 0

/-- **The parity sums of the blocks read off by keys are constant** at every letter: the blocks of the guarded roles at
each configuration and label, of the counit and of the readers at each tag and label, of the root, and the families
over the grades of the line swaps and of the collected blocks at their coupons. -/
structure KeySumFacts [NeZero n] : Prop where
  copy : ∀ v v₁ v₂ l j, KeySumConst parI (copyPos crd) (fun o i => K.copy v v₁ v₂ l o i) SO SO j
  split : ∀ b v v₁ v₂ l j, KeySumConst parI (splitPos crd) (fun o i => K.split b v v₁ v₂ l o i) SO SO j
  cup : ∀ b v v₁ v₂ l j, KeySumConst parI (cupPos crd) (fun o i => K.cup b v v₁ v₂ l o i) SO SO j
  cap : ∀ b v v₁ v₂ l j, KeySumConst parI (capPos crd) (fun o i => K.cap b v v₁ v₂ l o i) SO SO j
  edge : ∀ b v v₁ v₂ l j, KeySumConst parI (edgePos crd) (fun o i => K.edge b v v₁ v₂ l o i) SO SO j
  evenField : ∀ r v v₁ v₂ l j,
    KeySumConst parI (evenFieldPos crd) (fun o i => K.evenField r v v₁ v₂ l o i) SO SO j
  oddField : ∀ r b v v₁ v₂ l j,
    KeySumConst parI (oddFieldPos crd) (fun o i => K.oddField r b v v₁ v₂ l o i) SO SO j
  oddLeaf : ∀ r b v v₁ v₂ l j,
    KeySumConst parI (oddLeafPos crd) (fun o i => K.oddLeaf r b v v₁ v₂ l o i) SO SO j
  exch : ∀ ℓ b v v₁ v₂ l j, KeySumConst parI (exchPos crd) (fun o i => K.exch ℓ b v v₁ v₂ l o i) SO SO j
  counit : ∀ v l j, KeySumConst parI (counitPos crd) (fun o i => K.counit v l o i) SO SO j
  reader : ∀ a v l j, KeySumConst parI (readerPos crd (sOf ρ a)) (fun o i => K.reader a v l o i) SO SO j
  root : ∀ l j, KeySumConst parI (rootPos crd) (fun o i => K.root l o i) SO SO j
  swap : ∀ ℓ ℓ' l j, KeySumConstFam parI (swapPos crd) (fun g o i => K.swap ℓ ℓ' l g o i) SO SO j
  block : ∀ w l j, KeySumConstFam parI
    (blockPos crd (strandLen (sOf ρ) ((withReaders T.signature).output
      (Fin.castAdd T.letters (ρ.coupon (.block w)))) - 2))
    (fun g o i => K.block (ρ.coupon (.block w)) l g o i) SO SO j

omit [CommGroup G] [NeZero d] in
/-- The zero letter is homogeneous of every shift. -/
theorem homogMat_zeroK {k : ℕ} [NeZero k] (p : Fin k → ZMod 2) (s : ZMod 2) :
    HomogMat p (0 : Matrix (Fin k) (Fin k) Lp.K) s := fun _ _ h => absurd rfl h

omit [CommGroup G] [NeZero d] in
/-- A diagonal letter is homogeneous of shift zero. -/
theorem homogMat_diagK {k : ℕ} [NeZero k] (p : Fin k → ZMod 2) (f : Fin k → Lp.K) :
    HomogMat p (Matrix.diagonal f) 0 := by
  intro x y h
  rw [Matrix.diagonal_apply] at h
  split_ifs at h with e
  · rw [e, add_zero]
  · exact absurd rfl h

omit [NeZero d] in
/-- **The letters of the guarded roles and the counit read off by keys are homogeneous** of the shifts read off their
blocks, when the parity sums of the blocks are constant at every letter. -/
theorem homogMat_keyFrL [NeZero n] (hK : KeySumFacts crd parI K Fr tup)
    (sl : Slot N T.letters T.signature.coupons) (v v₁ v₂ : Fin d) (l : J₀) :
    HomogMat parI (keyFrL κ crd par K Fr tup sl v v₁ v₂ l) (keyFrSh κ crd par parI K Fr tup sl (v, v₁, v₂) l) := by
  have sgnE : ∀ b (o : WordIdx (pdim Φ (someL σ'))
      ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.edge b)))))
      (i : WordIdx (pdim Φ (someL σ'))
      ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.edge b))))),
      κ (edgeSign par (tupStrands crd Fr tup i)) * K.edge b v v₁ v₂ l o i ≠ 0 → K.edge b v v₁ v₂ l o i ≠ 0 :=
    fun _ _ _ h => right_ne_zero_of_mul h
  have sgnX : ∀ ℓ b (o : WordIdx (pdim Φ (someL σ'))
      ((withReaders T.signature).output (Fin.castAdd T.letters (ρ.coupon (.exch ℓ b)))))
      (i : WordIdx (pdim Φ (someL σ'))
      ((withReaders T.signature).input (Fin.castAdd T.letters (ρ.coupon (.exch ℓ b))))),
      κ (exchSg par (tupStrands crd Fr tup i)) * K.exch ℓ b v v₁ v₂ l o i ≠ 0 → K.exch ℓ b v v₁ v₂ l o i ≠ 0 :=
    fun _ _ _ _ h => right_ne_zero_of_mul h
  cases sl with
  | copyR => exact homogMat_keyLetters_shift κ parI _ _ _ _ _ _ (hK.copy v v₁ v₂ l 0)
  | copyC => exact homogMat_keyLetters_shift κ parI _ _ _ _ _ _ (hK.copy v v₁ v₂ l 1)
  | copyU => exact homogMat_keyLetters_shift κ parI _ _ _ _ _ _ (hK.copy v v₁ v₂ l 2)
  | split b j => exact homogMat_keyLetters_shift κ parI _ _ _ _ _ _ (hK.split b v v₁ v₂ l j)
  | cup b j => exact homogMat_keyLetters_shift κ parI _ _ _ _ _ _ (hK.cup b v v₁ v₂ l j)
  | cap b j => exact homogMat_keyLetters_shift κ parI _ _ _ _ _ _ (hK.cap b v v₁ v₂ l j)
  | edge b j =>
    exact homogMat_keySetLetters_shift κ parI _ _ _ _ _ _ _ _ ((hK.edge b v v₁ v₂ l j).mono (sgnE b))
  | even r j => exact homogMat_keySetLetters_shift κ parI _ _ _ _ _ _ _ _ (hK.evenField r v v₁ v₂ l j)
  | oddF r b j => exact homogMat_keySetLetters_shift κ parI _ _ _ _ _ _ _ _ (hK.oddField r b v v₁ v₂ l j)
  | leaf r b j => exact homogMat_keySetLetters_shift κ parI _ _ _ _ _ _ _ _ (hK.oddLeaf r b v v₁ v₂ l j)
  | exch ℓ b j =>
    exact homogMat_keySetLetters_shift κ parI _ _ _ _ _ _ _ _ ((hK.exch ℓ b v v₁ v₂ l j).mono (sgnX ℓ b))
  | counitU => exact homogMat_keyLetters_shift κ parI _ _ _ _ _ _ (hK.counit v l 0)
  | reader _ _ => exact homogMat_zeroK parI _
  | gradeReader _ _ => exact homogMat_zeroK parI _
  | rootU => exact homogMat_zeroK parI _
  | swap _ _ => exact homogMat_zeroK parI _
  | blockA _ _ => exact homogMat_zeroK parI _
  | lineCup _ => exact homogMat_zeroK parI _

/-- **The reader letters read off by keys are homogeneous** of the shifts read off their blocks, the class readers
and the letters of the lines of shift zero, when the parity sums of the blocks of the readers are constant at every
letter. -/
theorem homogMat_keyFrRL [NeZero n] (hK : KeySumFacts crd parI K Fr tup)
    (sl : Slot N T.letters T.signature.coupons) (τ : Config d) (h : G) (l : J₀) :
    HomogMat parI (keyFrRL tagTr trX κ crd K Fr tup sl τ.1 h l) (keyFrSh κ crd par parI K Fr tup sl τ l) := by
  cases sl with
  | reader a j =>
    show HomogMat parI (keyReader tagTr trX κ crd K Fr tup a j τ.1 h l) (keyReaderSh crd parI K Fr tup a j τ.1 l)
    unfold keyReader
    split
    · rename_i r b hx
      have hl : ∃ r b, letterOf ρ a = some (.line r b) := ⟨r, b, hx⟩
      simp only [keyReaderSh, hl, ↓reduceIte]
      split_ifs
      · rw [← Matrix.diagonal_single]
        exact homogMat_diagK parI _
      · exact homogMat_zeroK parI _
    · rename_i hx
      have hn : ¬ ∃ r b, letterOf ρ a = some (.line r b) := fun ⟨r, b, e⟩ => hx r b e
      by_cases hc : h = keyReaderTr ρ tagTr trX a τ.1 l ∧ j.val < sOf ρ a
      · rw [dite_eq_left hc]
        simp only [keyReaderSh, hn, ↓reduceIte, hc.2, ↓reduceDIte]
        exact homogMat_keyLetters_shift κ parI _ _ _ _ _ _ (hK.reader a τ.1 l _)
      · rw [dite_eq_right hc]
        exact homogMat_zeroK parI _
  | gradeReader a j =>
    show HomogMat parI (keyGradeReader tagTr crd K Fr tup a j τ.1 h l) 0
    unfold keyGradeReader
    split_ifs
    · exact homogMat_diagK parI _
    · exact homogMat_zeroK parI _
  | copyR => exact homogMat_zeroK parI _
  | copyC => exact homogMat_zeroK parI _
  | copyU => exact homogMat_zeroK parI _
  | split _ _ => exact homogMat_zeroK parI _
  | cup _ _ => exact homogMat_zeroK parI _
  | cap _ _ => exact homogMat_zeroK parI _
  | edge _ _ => exact homogMat_zeroK parI _
  | even _ _ => exact homogMat_zeroK parI _
  | oddF _ _ _ => exact homogMat_zeroK parI _
  | leaf _ _ _ => exact homogMat_zeroK parI _
  | exch _ _ _ => exact homogMat_zeroK parI _
  | counitU => exact homogMat_zeroK parI _
  | rootU => exact homogMat_zeroK parI _
  | swap _ _ => exact homogMat_zeroK parI _
  | blockA _ _ => exact homogMat_zeroK parI _
  | lineCup _ => exact homogMat_zeroK parI _

open Classical in
omit [NeZero d] in
/-- **The plain letters read off by keys are homogeneous** of the shifts read off their blocks (the families of the
blocks of each grade for a line swap, multiplied by the signs of its crossings, and a collected block), the cup of a
line of the sum of the parities of its two strands, when the parity of a strand coordinate is that of its index and
the parity sums of the blocks are constant at every letter. -/
theorem homogMat_keyPlainML [NeZero n] (hpar : ∀ g j, par (crd (g, j)) = parI j) (hK : KeySumFacts crd parI K Fr tup)
    (sl : Slot N T.letters T.signature.coupons) (τ : Config d) (l : J₀) (hsl : sl.Plain) :
    HomogMat par (keyPlainML κ crd par K Fr tup sl l) (keyFrSh κ crd par parI K Fr tup sl τ l) := by
  cases sl with
  | rootU =>
    refine homogMat_gradedL crd par parI hpar _ _ fun h' h => ?_
    unfold moveL
    split_ifs
    · exact homogMat_keyLetters_shift κ parI _ _ _ _ _ _ (hK.root l 0)
    · exact homogMat_zeroK parI _
  | swap ℓ ℓ' =>
    refine homogMat_gradedL crd par parI hpar _ _ fun g' g => ?_
    unfold blockL
    split_ifs
    · exact homogMat_keyLetters κ parI _ _ _ _ _ _ _ fun o i hne =>
        famShift_spec (pos := swapPos crd)
          (B := fun g o i => κ (swapSg par (tupStrands crd Fr tup i)) * K.swap ℓ ℓ' l g o i)
          (fun g o i g' o' i' he he' => hK.swap ℓ ℓ' l 0 g o i g' o' i' (right_ne_zero_of_mul he)
            (right_ne_zero_of_mul he')) g o i hne
    · exact homogMat_zeroK parI _
  | blockA c j =>
    by_cases hc : ∃ w, c = ρ.coupon (.block w)
    · obtain ⟨w, rfl⟩ := hc
      show HomogMat par (if ∃ w', ρ.coupon (.block w) = ρ.coupon (.block w') then _ else 0) _
      rw [ite_eq_left ⟨w, rfl⟩]
      refine homogMat_gradedL crd par parI hpar _ _ fun g' g => ?_
      unfold blockL
      split_ifs
      · exact homogMat_keyLetters κ parI _ _ _ _ _ _ _ fun o i hne => famShift_spec (hK.block w l j) g o i hne
      · exact homogMat_zeroK parI _
    · show HomogMat par (if ∃ w, c = ρ.coupon (.block w) then _ else 0) _
      rw [ite_eq_right hc]
      exact homogMat_zeroK par _
  | lineCup ℓ =>
    intro x y h
    simp only [keyPlainML, Matrix.single_apply, ne_eq, ite_eq_right_iff, Classical.not_imp] at h
    obtain ⟨⟨rfl, rfl⟩, -⟩ := h
    rw [hpar, hpar]
    show _ = _ + (parI (K.lineIdx ℓ l).2 + parI (K.lineIdx ℓ l).1)
    have k : ∀ a b : ZMod 2, a = b + (a + b) := by decide
    exact k _ _
  | _ => exact absurd hsl id

end Frames

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
