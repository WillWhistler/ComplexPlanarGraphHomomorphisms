module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.MatrixUnitRoleParity
public import SymPlGH.Evaluation.Ordinary.Record.Strands.EdgeKeyedW

@[expose] public section

attribute [local simp] Function.swap

/-!
# Constant parity sums at the letters of the roles through implementers

See Lemma 17.27.

An implementer is **homogeneous of a degree** on each block when its matrices and their inverses join indices whose
parities differ by the degree (`ImplDeg`); so is its transpose (`ImplDeg.tr`). A block carrying the diagonal units
of a slot of its input to the images under an implementer of those of a slot of its output joins, at a nonzero entry,
an output index and an input index on which the implementer is nonzero (`implConj_ne`); a block after which the images
of the diagonal units of one slot of its input act as those of another joins two such indices of the input
(`implPair_ne`).
So the letters of an edge, a line exchange, an even and an odd field and an odd leaf at the slots through implementers
have the degree of the implementer at the block of the support as their parity sum, the letters of the lines and the
unit strands parity sum zero, and the carrier, when the slot parity of the output and the input together is the same at
all nonzero entries, a constant one (`edge_parM`, `exch_parM`, `evenField_parM`, `oddField_parM`, `oddLeaf_parM`). A
letter alone on its block has constant parity sum when the total is constant (`keySumConst_of_total_one`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open Matrix
open scoped Matrix BigOperators

namespace UnitImpl

variable {Blk : Type} {B : ℕ}

/-- **An implementer homogeneous of a degree on each block**: its matrices and their inverses join indices whose
parities, those of the image block and those of the block, differ by the degree of the block. -/
def ImplDeg (J : UnitImpl Blk B) (upar : Blk → Fin B → ZMod 2) (w : Blk → ZMod 2) : Prop :=
  (∀ i r p, J.W i r p ≠ 0 → upar (J.blk i) r = upar i p + w i) ∧
    (∀ i p r, J.Wi i p r ≠ 0 → upar (J.blk i) r = upar i p + w i)

/-- The transposed implementer is homogeneous of the same degree. -/
theorem ImplDeg.tr {J : UnitImpl Blk B} {upar : Blk → Fin B → ZMod 2} {w : Blk → ZMod 2} (h : ImplDeg J upar w) :
    ImplDeg J.tr upar w :=
  ⟨fun i r p hne => h.2 i p r hne, fun i p r hne => h.1 i r p hne⟩

/-- An implementer vanishing off the indices whose parities differ by a degree is homogeneous of it. -/
theorem implDeg_of_vanish {J : UnitImpl Blk B} {upar : Blk → Fin B → ZMod 2} {w : Blk → ZMod 2}
    (h : ∀ i r p, upar (J.blk i) r ≠ upar i p + w i → J.W i r p = 0 ∧ J.Wi i p r = 0) : ImplDeg J upar w :=
  ⟨fun i r p hne => by_contra fun hc => hne (h i r p hc).1, fun i p r hne => by_contra fun hc => hne (h i r p hc).2⟩

end UnitImpl

open UnitImpl

section Support

variable {O I Blk : Type} {B : ℕ} [Fintype O] [Fintype I] [DecidableEq O] [DecidableEq I] [DecidableEq Blk]

/-- **A block carrying the diagonal units of an input slot to the images of those of an output slot** joins, at a
nonzero entry live in the input slot, an output index and an input index on which the implementer is nonzero, the
block of the output the image of that of the input. -/
theorem implConj_ne (J : UnitImpl Blk B) {SO : IdxShift O Blk B} {SI : IdxShift I Blk B} {K : Matrix O I ℂ}
    (h : ∀ i p, J.conj (fun j r s => SO.op j r s) i p p * K = K * SI.op i p p) {o : O} {x : I} (hne : K o x ≠ 0)
    (hl : SI.live x = true) : SO.blk o = J.blk (SI.blk x) ∧ J.W (SI.blk x) (SO.idx o) (SI.idx x) ≠ 0 := by
  have e := congrFun (congrFun (h (SI.blk x) (SI.idx x)) o) x
  rw [IdxShift.mul_op_apply, ite_eq_left ⟨hl, rfl, rfl⟩, SI.set_idx] at e
  unfold UnitImpl.conj at e
  simp only [Matrix.sum_mul, Matrix.sum_apply, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
    IdxShift.op_mul_apply] at e
  by_contra hc
  apply hne
  rw [← e]
  refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ => ?_
  split_ifs with hh
  · obtain ⟨-, hb, rfl⟩ := hh
    have hw : J.W (SI.blk x) (SO.idx o) (SI.idx x) = 0 := by
      by_contra hw
      exact hc ⟨hb, hw⟩
    rw [hw, zero_mul, zero_mul]
  · rw [mul_zero]

omit [Fintype O] [DecidableEq O] in
/-- **A block after which the images of the diagonal units of an input slot act as those of another** joins, at
a nonzero entry live in the second slot, the indices of the two slots on which the inverse of the implementer is
nonzero, the block of the first slot the image of that of the second. -/
theorem implPair_ne (J : UnitImpl Blk B) {SA SB : IdxShift I Blk B} {K : Matrix O I ℂ}
    (h : ∀ i p, K * J.conj (fun j r s => SA.op j r s) i p p = K * SB.op i p p) {o : O} {x : I} (hne : K o x ≠ 0)
    (hl : SB.live x = true) : SA.blk x = J.blk (SB.blk x) ∧ J.Wi (SB.blk x) (SB.idx x) (SA.idx x) ≠ 0 := by
  have e := congrFun (congrFun (h (SB.blk x) (SB.idx x)) o) x
  rw [IdxShift.mul_op_apply, ite_eq_left ⟨hl, rfl, rfl⟩, SB.set_idx] at e
  unfold UnitImpl.conj at e
  simp only [Matrix.mul_sum, Matrix.sum_apply, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul,
    IdxShift.mul_op_apply] at e
  by_contra hc
  apply hne
  rw [← e]
  refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ => ?_
  split_ifs with hh
  · obtain ⟨-, hb, rfl⟩ := hh
    have hw : J.Wi (SB.blk x) (SB.idx x) (SA.idx x) = 0 := by
      by_contra hw
      exact hc ⟨hb, hw⟩
    rw [hw, mul_zero, zero_mul]
  · rw [mul_zero]

end Support

section One

variable {S O I : Type} {n : ℕ} {parI : Fin n → ZMod 2} {pos : Fin 1 → S → S → Fin n × Fin n} {B : O → I → ℂ}
  {sO : O → S} {sI : I → S}

/-- **A letter alone on its block has constant parity sum** when the total over its positions is constant. -/
theorem keySumConst_of_total_one (tot : O → I → ZMod 2)
    (htot : ∀ o i o' i', B o i ≠ 0 → B o' i' ≠ 0 → tot o i = tot o' i')
    (hsum : ∀ o i, B o i ≠ 0 → keySum parI pos 0 (sO o) (sI i) = tot o i) (j : Fin 1) :
    KeySumConst parI pos B sO sI j := by
  obtain rfl : j = 0 := Subsingleton.elim _ _
  exact fun o i o' i' he he' => (hsum o i he).trans ((htot o i o' i' he he').trans (hsum o' i' he').symm)

end One

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs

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

omit [NeZero k] in
private theorem zmod_aux (a w : ZMod 2) : a + w + a = w := by
  have e : ∀ a w : ZMod 2, a + w + a = w := by decide
  exact e a w

/-- **The letters of an edge through its implementers have constant parity sums** (Lemma 17.20; `b` the
orientation): under the laws of its keyed form (`edge_keyedW`), with implementers homogeneous of degrees, the
reversal pairs have the degrees at the blocks of the output as parity sums, the unit strands zero and the carrier,
when the slot parity of the output and the input together is the same at all nonzero entries, a constant one. -/
theorem edge_parM (b : Bool) (JΨ JΦ : UnitImpl Blk B) (x : Fin n) (hX : Acts x) (hsx : s x = 4)
    {wo wi : List (Fin n)} (hwo : wo = [x]) (hwi : wi = [x]) (ho0 : 0 < wo.length) (hi0 : 0 < wi.length)
    (hao : Acts wo[0]) (hai : Acts wi[0]) (K : Matrix (WordIdx (pdim Φ σ) wo) (WordIdx (pdim Φ σ) wi) ℂ)
    (hW : ∀ i p, JΨ.conj (fun j r s => (wordShift Acts Srow wo 0 ho0 hao).op j r s) i p p * K =
      K * (wordShift Acts Scol wi 0 hi0 hai).op i p p)
    (hV : ∀ i p, JΦ.conj (fun j r s => (wordShift Acts Scol wo 0 ho0 hao).op j r s) i p p * K =
      K * (wordShift Acts Srow wi 0 hi0 hai).op i p p)
    (Qo Qi : ℕ → ∀ z : Fin n, Fin (pdim Φ σ z) → Prop)
    (hnz : ∀ o i, K o i ≠ 0 → WordIn Qo wo o ∧ WordIn Qi wi i)
    (βR βC : Blk) (hβ : ∀ t, Qo 0 x t → (Srow x hX).blk t = βR ∧ (Scol x hX).blk t = βC)
    (hbRx : ∀ m, IdxStrand tup x (Srow x hX) ⟨0, by omega⟩ (Qi m x))
    (hbCx : ∀ m, IdxStrand tup x (Scol x hX) ⟨3, by omega⟩ (Qi m x))
    (wΨ wΦ : Blk → ZMod 2) (hdΨ : ImplDeg JΨ upar wΨ) (hdΦ : ImplDeg JΦ upar wΦ)
    (hpRx : ∀ t, parI (tupT Φ σ s tup x t ⟨0, by omega⟩) = upar ((Srow x hX).blk t) ((Srow x hX).idx t))
    (hpCx : ∀ t, parI (tupT Φ σ s tup x t ⟨3, by omega⟩) = upar ((Scol x hX).blk t) ((Scol x hX).idx t))
    (hu : ∀ t, parI (tupT Φ σ s tup x t ⟨if b then 1 else 2, by split <;> omega⟩) = 0)
    (htot : ∀ o i o' i', K o i ≠ 0 → K o' i' ≠ 0 →
      wordSlotPar tup parI wo o + wordSlotPar tup parI wi i = wordSlotPar tup parI wo o' + wordSlotPar tup parI wi i')
    (j : Fin 4) :
    KeySumConst parI (edgePos crd) (fun o i => K o i) (fun o => toListS s wo (tupCoords Φ σ crd s gr tup wo o))
      (fun i => toListS s wi (tupCoords Φ σ crd s gr tup wi i)) j := by
  subst hwo hwi
  have hc0 : KeySumConst parI (edgePos crd) (fun o i => K o i)
      (fun o => toListS s [x] (tupCoords Φ σ crd s gr tup [x] o))
      (fun i => toListS s [x] (tupCoords Φ σ crd s gr tup [x] i)) 0 :=
    keySumConst_of_val (wΨ (JΨ.blk.symm βR)) fun o i he => by
      obtain ⟨hq, -⟩ := (hnz _ _ he).1
      obtain ⟨hqi, -⟩ := (hnz _ _ he).2
      obtain ⟨hb, hw⟩ := implConj_ne JΨ hW he ((hbCx 0).live _ hqi)
      have hb' : (Scol x hX).blk i.1 = JΨ.blk.symm βR := by
        rw [Equiv.eq_symm_apply, ← (hβ _ hq).1]
        exact hb.symm
      unfold keySum
      rw [edgePos_coords crd x hsx]
      show parI (tupT Φ σ s tup x o.1 ⟨0, _⟩) + parI (tupT Φ σ s tup x i.1 ⟨3, _⟩) = _
      have hdeg : upar ((Srow x hX).blk o.1) ((Srow x hX).idx o.1) =
          upar ((Scol x hX).blk i.1) ((Scol x hX).idx i.1) + wΨ ((Scol x hX).blk i.1) := by
        exact (congrArg (fun j => upar j _) hb).trans (hdΨ.1 _ _ _ hw)
      rw [hpRx, hpCx, hdeg, hb', zmod_aux]
  have hc3 : KeySumConst parI (edgePos crd) (fun o i => K o i)
      (fun o => toListS s [x] (tupCoords Φ σ crd s gr tup [x] o))
      (fun i => toListS s [x] (tupCoords Φ σ crd s gr tup [x] i)) 3 :=
    keySumConst_of_val (wΦ (JΦ.blk.symm βC)) fun o i he => by
      obtain ⟨hq, -⟩ := (hnz _ _ he).1
      obtain ⟨hqi, -⟩ := (hnz _ _ he).2
      obtain ⟨hb, hw⟩ := implConj_ne JΦ hV he ((hbRx 0).live _ hqi)
      have hb' : (Srow x hX).blk i.1 = JΦ.blk.symm βC := by
        rw [Equiv.eq_symm_apply, ← (hβ _ hq).2]
        exact hb.symm
      unfold keySum
      rw [edgePos_coords crd x hsx]
      show parI (tupT Φ σ s tup x o.1 ⟨3, _⟩) + parI (tupT Φ σ s tup x i.1 ⟨0, _⟩) = _
      have hdeg : upar ((Scol x hX).blk o.1) ((Scol x hX).idx o.1) =
          upar ((Srow x hX).blk i.1) ((Srow x hX).idx i.1) + wΦ ((Srow x hX).blk i.1) := by
        exact (congrArg (fun j => upar j _) hb).trans (hdΦ.1 _ _ _ hw)
      rw [hpCx, hpRx, hdeg, hb', zmod_aux]
  have hsum : ∀ (o : WordIdx (pdim Φ σ) [x]) (i : WordIdx (pdim Φ σ) [x]),
      ∑ j, keySum parI (edgePos crd) j (toListS s [x] (tupCoords Φ σ crd s gr tup [x] o))
        (toListS s [x] (tupCoords Φ σ crd s gr tup [x] i)) =
        wordSlotPar tup parI [x] o + wordSlotPar tup parI [x] i := fun o i => by
    rw [Fin.sum_univ_four]
    unfold keySum
    simp only [edgePos_coords crd x hsx, wordSlotPar, add_zero]
    rw [coordSlotPar_four tup parI x hsx, coordSlotPar_four tup parI x hsx]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  cases b
  · have hc2 : KeySumConst parI (edgePos crd) (fun o i => K o i)
        (fun o => toListS s [x] (tupCoords Φ σ crd s gr tup [x] o))
        (fun i => toListS s [x] (tupCoords Φ σ crd s gr tup [x] i)) 2 :=
      keySumConst_of_val 0 fun o i _ => by
        unfold keySum
        rw [edgePos_coords crd x hsx]
        show parI (tupT Φ σ s tup x o.1 ⟨2, _⟩) + parI (tupT Φ σ s tup x i.1 ⟨2, _⟩) = 0
        have e1 := hu o.1
        have e2 := hu i.1
        simp only [Bool.false_eq_true, ↓reduceIte] at e1 e2
        rw [e1, e2, add_zero]
    have hc1 : KeySumConst parI (edgePos crd) (fun o i => K o i)
        (fun o => toListS s [x] (tupCoords Φ σ crd s gr tup [x] o))
        (fun i => toListS s [x] (tupCoords Φ σ crd s gr tup [x] i)) 1 :=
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
  · have hc1 : KeySumConst parI (edgePos crd) (fun o i => K o i)
        (fun o => toListS s [x] (tupCoords Φ σ crd s gr tup [x] o))
        (fun i => toListS s [x] (tupCoords Φ σ crd s gr tup [x] i)) 1 :=
      keySumConst_of_val 0 fun o i _ => by
        unfold keySum
        rw [edgePos_coords crd x hsx]
        show parI (tupT Φ σ s tup x o.1 ⟨1, _⟩) + parI (tupT Φ σ s tup x i.1 ⟨1, _⟩) = 0
        have e1 := hu o.1
        have e2 := hu i.1
        simp only [↓reduceIte] at e1 e2
        rw [e1, e2, add_zero]
    have hc2 : KeySumConst parI (edgePos crd) (fun o i => K o i)
        (fun o => toListS s [x] (tupCoords Φ σ crd s gr tup [x] o))
        (fun i => toListS s [x] (tupCoords Φ σ crd s gr tup [x] i)) 2 :=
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

/-- **The letters of a line exchange through its implementers have constant parity sums** (Section 17; `b`
the orientation): under the laws of its keyed form (`exch_keyedW`), with implementers homogeneous of degrees and even
line strands, the row and the column letter have the degrees at the blocks of the output as parity sums, the line
letters and the unit strands zero and the carrier, when the slot parity of the output and the input together is the
same at all nonzero entries, a constant one. -/
theorem exch_parM (b : Bool) (JL JR : UnitImpl Blk B) (x z : Fin n) (hX : Acts x) (hsx : s x = 4) (hsz : s z = 2)
    (hz : ∀ t (j : Fin (s z)), parI (tupT Φ σ s tup z t j) = 0)
    {wo wi : List (Fin n)} (hwo : wo = [x, z]) (hwi : wi = [z, x]) (ho0 : 0 < wo.length) (hi1 : 1 < wi.length)
    (hao : Acts wo[0]) (hai : Acts wi[1]) (K : Matrix (WordIdx (pdim Φ σ) wo) (WordIdx (pdim Φ σ) wi) ℂ)
    (hW : ∀ i p, JL.conj (fun j r s => (wordShift Acts Srow wo 0 ho0 hao).op j r s) i p p * K =
      K * (wordShift Acts Srow wi 1 hi1 hai).op i p p)
    (hV : ∀ i p, JR.conj (fun j r s => (wordShift Acts Scol wo 0 ho0 hao).op j r s) i p p * K =
      K * (wordShift Acts Scol wi 1 hi1 hai).op i p p)
    (Qo Qi : ℕ → ∀ y : Fin n, Fin (pdim Φ σ y) → Prop)
    (hnz : ∀ o i, K o i ≠ 0 → WordIn Qo wo o ∧ WordIn Qi wi i)
    (βR βC : Blk) (hβ : ∀ t, Qo 0 x t → (Srow x hX).blk t = βR ∧ (Scol x hX).blk t = βC)
    (hbRx : ∀ m, IdxStrand tup x (Srow x hX) ⟨0, by omega⟩ (Qi m x))
    (hbCx : ∀ m, IdxStrand tup x (Scol x hX) ⟨3, by omega⟩ (Qi m x))
    (wL wR : Blk → ZMod 2) (hdL : ImplDeg JL upar wL) (hdR : ImplDeg JR upar wR)
    (hpRx : ∀ t, parI (tupT Φ σ s tup x t ⟨0, by omega⟩) = upar ((Srow x hX).blk t) ((Srow x hX).idx t))
    (hpCx : ∀ t, parI (tupT Φ σ s tup x t ⟨3, by omega⟩) = upar ((Scol x hX).blk t) ((Scol x hX).idx t))
    (hu : ∀ t, parI (tupT Φ σ s tup x t ⟨if b then 1 else 2, by split <;> omega⟩) = 0)
    (htot : ∀ o i o' i', K o i ≠ 0 → K o' i' ≠ 0 →
      wordSlotPar tup parI wo o + wordSlotPar tup parI wi i = wordSlotPar tup parI wo o' + wordSlotPar tup parI wi i')
    (j : Fin 6) :
    KeySumConst parI (exchPos crd) (fun o i => K o i) (fun o => toListS s wo (tupCoords Φ σ crd s gr tup wo o))
      (fun i => toListS s wi (tupCoords Φ σ crd s gr tup wi i)) j := by
  subst hwo hwi
  have hc0 : KeySumConst parI (exchPos crd) (fun o i => K o i)
      (fun o => toListS s [x, z] (tupCoords Φ σ crd s gr tup [x, z] o))
      (fun i => toListS s [z, x] (tupCoords Φ σ crd s gr tup [z, x] i)) 0 :=
    keySumConst_of_val (wL (JL.blk.symm βR)) fun o i he => by
      obtain ⟨hq, -⟩ := (hnz _ _ he).1
      obtain ⟨-, hqi, -⟩ := (hnz _ _ he).2
      obtain ⟨hb, hw⟩ := implConj_ne JL hW he ((hbRx 1).live _ hqi)
      have hb' : (Srow x hX).blk i.2.1 = JL.blk.symm βR := by
        rw [Equiv.eq_symm_apply, ← (hβ _ hq).1]
        exact hb.symm
      unfold keySum
      rw [exchPos_coords crd x z hsx hsz]
      show parI (tupT Φ σ s tup x o.1 ⟨0, _⟩) + parI (tupT Φ σ s tup x i.2.1 ⟨0, _⟩) = _
      have hdeg : upar ((Srow x hX).blk o.1) ((Srow x hX).idx o.1) =
          upar ((Srow x hX).blk i.2.1) ((Srow x hX).idx i.2.1) + wL ((Srow x hX).blk i.2.1) := by
        exact (congrArg (fun j => upar j _) hb).trans (hdL.1 _ _ _ hw)
      rw [hpRx, hpRx, hdeg, hb', zmod_aux]
  have hc3 : KeySumConst parI (exchPos crd) (fun o i => K o i)
      (fun o => toListS s [x, z] (tupCoords Φ σ crd s gr tup [x, z] o))
      (fun i => toListS s [z, x] (tupCoords Φ σ crd s gr tup [z, x] i)) 3 :=
    keySumConst_of_val (wR (JR.blk.symm βC)) fun o i he => by
      obtain ⟨hq, -⟩ := (hnz _ _ he).1
      obtain ⟨-, hqi, -⟩ := (hnz _ _ he).2
      obtain ⟨hb, hw⟩ := implConj_ne JR hV he ((hbCx 1).live _ hqi)
      have hb' : (Scol x hX).blk i.2.1 = JR.blk.symm βC := by
        rw [Equiv.eq_symm_apply, ← (hβ _ hq).2]
        exact hb.symm
      unfold keySum
      rw [exchPos_coords crd x z hsx hsz]
      show parI (tupT Φ σ s tup x o.1 ⟨3, _⟩) + parI (tupT Φ σ s tup x i.2.1 ⟨3, _⟩) = _
      have hdeg : upar ((Scol x hX).blk o.1) ((Scol x hX).idx o.1) =
          upar ((Scol x hX).blk i.2.1) ((Scol x hX).idx i.2.1) + wR ((Scol x hX).blk i.2.1) := by
        exact (congrArg (fun j => upar j _) hb).trans (hdR.1 _ _ _ hw)
      rw [hpCx, hpCx, hdeg, hb', zmod_aux]
  have hc4 : KeySumConst parI (exchPos crd) (fun o i => K o i)
      (fun o => toListS s [x, z] (tupCoords Φ σ crd s gr tup [x, z] o))
      (fun i => toListS s [z, x] (tupCoords Φ σ crd s gr tup [z, x] i)) 4 :=
    keySumConst_of_val 0 fun o i _ => by
      unfold keySum
      rw [exchPos_coords crd x z hsx hsz]
      show parI (tupT Φ σ s tup z o.2.1 ⟨0, _⟩) + parI (tupT Φ σ s tup z i.1 ⟨0, _⟩) = 0
      rw [hz, hz, add_zero]
  have hc5 : KeySumConst parI (exchPos crd) (fun o i => K o i)
      (fun o => toListS s [x, z] (tupCoords Φ σ crd s gr tup [x, z] o))
      (fun i => toListS s [z, x] (tupCoords Φ σ crd s gr tup [z, x] i)) 5 :=
    keySumConst_of_val 0 fun o i _ => by
      unfold keySum
      rw [exchPos_coords crd x z hsx hsz]
      show parI (tupT Φ σ s tup z o.2.1 ⟨1, _⟩) + parI (tupT Φ σ s tup z i.1 ⟨1, _⟩) = 0
      rw [hz, hz, add_zero]
  have hsum : ∀ (o : WordIdx (pdim Φ σ) [x, z]) (i : WordIdx (pdim Φ σ) [z, x]),
      ∑ j, keySum parI (exchPos crd) j (toListS s [x, z] (tupCoords Φ σ crd s gr tup [x, z] o))
        (toListS s [z, x] (tupCoords Φ σ crd s gr tup [z, x] i)) =
        wordSlotPar tup parI [x, z] o + wordSlotPar tup parI [z, x] i := fun o i => by
    rw [Fin.sum_univ_six]
    unfold keySum
    simp only [exchPos_coords crd x z hsx hsz, wordSlotPar, add_zero]
    rw [coordSlotPar_four tup parI x hsx, coordSlotPar_four tup parI x hsx, coordSlotPar_two tup parI z hsz,
      coordSlotPar_two tup parI z hsz]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
    ring
  cases b
  · have hc2 : KeySumConst parI (exchPos crd) (fun o i => K o i)
        (fun o => toListS s [x, z] (tupCoords Φ σ crd s gr tup [x, z] o))
        (fun i => toListS s [z, x] (tupCoords Φ σ crd s gr tup [z, x] i)) 2 :=
      keySumConst_of_val 0 fun o i _ => by
        unfold keySum
        rw [exchPos_coords crd x z hsx hsz]
        show parI (tupT Φ σ s tup x o.1 ⟨2, _⟩) + parI (tupT Φ σ s tup x i.2.1 ⟨2, _⟩) = 0
        have e1 := hu o.1
        have e2 := hu i.2.1
        simp only [Bool.false_eq_true, ↓reduceIte] at e1 e2
        rw [e1, e2, add_zero]
    have hc1 : KeySumConst parI (exchPos crd) (fun o i => K o i)
        (fun o => toListS s [x, z] (tupCoords Φ σ crd s gr tup [x, z] o))
        (fun i => toListS s [z, x] (tupCoords Φ σ crd s gr tup [z, x] i)) 1 :=
      keySumConst_of_total 1 _ htot (fun o i _ => hsum o i) fun j hj => by
        fin_cases j
        · exact hc0
        · exact absurd rfl hj
        · exact hc2
        · exact hc3
        · exact hc4
        · exact hc5
    fin_cases j
    · exact hc0
    · exact hc1
    · exact hc2
    · exact hc3
    · exact hc4
    · exact hc5
  · have hc1 : KeySumConst parI (exchPos crd) (fun o i => K o i)
        (fun o => toListS s [x, z] (tupCoords Φ σ crd s gr tup [x, z] o))
        (fun i => toListS s [z, x] (tupCoords Φ σ crd s gr tup [z, x] i)) 1 :=
      keySumConst_of_val 0 fun o i _ => by
        unfold keySum
        rw [exchPos_coords crd x z hsx hsz]
        show parI (tupT Φ σ s tup x o.1 ⟨1, _⟩) + parI (tupT Φ σ s tup x i.2.1 ⟨1, _⟩) = 0
        have e1 := hu o.1
        have e2 := hu i.2.1
        simp only [↓reduceIte] at e1 e2
        rw [e1, e2, add_zero]
    have hc2 : KeySumConst parI (exchPos crd) (fun o i => K o i)
        (fun o => toListS s [x, z] (tupCoords Φ σ crd s gr tup [x, z] o))
        (fun i => toListS s [z, x] (tupCoords Φ σ crd s gr tup [z, x] i)) 2 :=
      keySumConst_of_total 2 _ htot (fun o i _ => hsum o i) fun j hj => by
        fin_cases j
        · exact hc0
        · exact hc1
        · exact absurd rfl hj
        · exact hc3
        · exact hc4
        · exact hc5
    fin_cases j
    · exact hc0
    · exact hc1
    · exact hc2
    · exact hc3
    · exact hc4
    · exact hc5

/-- **The letters of an even field through its implementers have constant parity sums** (Section 17): under
the laws of its keyed form (`evenField_keyedW`), with implementers homogeneous of degrees and an even line, the line
letter has parity sum zero and the row and the column letter the degrees at the blocks of the output. -/
theorem evenField_parM (JL JR : UnitImpl Blk B) (z x : Fin n) (hX : Acts x) (hsz : s z = 2) (hsx : s x = 2)
    (hz : ∀ t (j : Fin (s z)), parI (tupT Φ σ s tup z t j) = 0)
    {wo wi : List (Fin n)} (hwo : wo = [x]) (hwi : wi = [z, x]) (ho0 : 0 < wo.length) (hi1 : 1 < wi.length)
    (hao : Acts wo[0]) (hai : Acts wi[1]) (K : Matrix (WordIdx (pdim Φ σ) wo) (WordIdx (pdim Φ σ) wi) ℂ)
    (hW : ∀ i p, JL.conj (fun j r s => (wordShift Acts Srow wo 0 ho0 hao).op j r s) i p p * K =
      K * (wordShift Acts Srow wi 1 hi1 hai).op i p p)
    (hV : ∀ i p, JR.conj (fun j r s => (wordShift Acts Scol wo 0 ho0 hao).op j r s) i p p * K =
      K * (wordShift Acts Scol wi 1 hi1 hai).op i p p)
    (Qo Qi : ℕ → ∀ y : Fin n, Fin (pdim Φ σ y) → Prop)
    (hnz : ∀ o i, K o i ≠ 0 → WordIn Qo wo o ∧ WordIn Qi wi i)
    (hβ : ∀ t t', Qo 0 x t → Qo 0 x t' → (Srow x hX).blk t = (Srow x hX).blk t' ∧
      (Scol x hX).blk t = (Scol x hX).blk t')
    (hbRx : ∀ m, IdxStrand tup x (Srow x hX) ⟨0, by omega⟩ (Qi m x))
    (hbCx : ∀ m, IdxStrand tup x (Scol x hX) ⟨1, by omega⟩ (Qi m x))
    (wL wR : Blk → ZMod 2) (hdL : ImplDeg JL upar wL) (hdR : ImplDeg JR upar wR)
    (hpRx : ∀ t, parI (tupT Φ σ s tup x t ⟨0, by omega⟩) = upar ((Srow x hX).blk t) ((Srow x hX).idx t))
    (hpCx : ∀ t, parI (tupT Φ σ s tup x t ⟨1, by omega⟩) = upar ((Scol x hX).blk t) ((Scol x hX).idx t))
    (j : Fin 3) :
    KeySumConst parI (evenFieldPos crd) (fun o i => K o i) (fun o => toListS s wo (tupCoords Φ σ crd s gr tup wo o))
      (fun i => toListS s wi (tupCoords Φ σ crd s gr tup wi i)) j := by
  subst hwo hwi
  fin_cases j
  · exact keySumConst_of_val 0 fun o i _ => by
      unfold keySum
      rw [evenFieldPos_coords crd z x hsz hsx]
      show parI (tupT Φ σ s tup z i.1 ⟨1, _⟩) + parI (tupT Φ σ s tup z i.1 ⟨0, _⟩) = 0
      rw [hz, hz, add_zero]
  · have key : ∀ o i, K o i ≠ 0 → keySum parI (evenFieldPos crd) 1
        (toListS s [x] (tupCoords Φ σ crd s gr tup [x] o)) (toListS s [z, x] (tupCoords Φ σ crd s gr tup [z, x] i)) =
          wL (JL.blk.symm ((Srow x hX).blk o.1)) := fun o i he => by
      obtain ⟨-, hqi, -⟩ := (hnz _ _ he).2
      obtain ⟨hb, hw⟩ := implConj_ne JL hW he ((hbRx 1).live _ hqi)
      have hb' : (Srow x hX).blk i.2.1 = JL.blk.symm ((Srow x hX).blk o.1) := by
        rw [Equiv.eq_symm_apply]
        exact hb.symm
      unfold keySum
      rw [evenFieldPos_coords crd z x hsz hsx]
      show parI (tupT Φ σ s tup x o.1 ⟨0, _⟩) + parI (tupT Φ σ s tup x i.2.1 ⟨0, _⟩) = _
      have hdeg : upar ((Srow x hX).blk o.1) ((Srow x hX).idx o.1) =
          upar ((Srow x hX).blk i.2.1) ((Srow x hX).idx i.2.1) + wL ((Srow x hX).blk i.2.1) := by
        exact (congrArg (fun j => upar j _) hb).trans (hdL.1 _ _ _ hw)
      rw [hpRx, hpRx, hdeg, hb', zmod_aux]
    intro o i o' i' he he'
    have e := (hβ _ _ (hnz _ _ he).1.1 (hnz _ _ he').1.1).1
    exact (key o i he).trans (by rw [e]; exact (key o' i' he').symm)
  · have key : ∀ o i, K o i ≠ 0 → keySum parI (evenFieldPos crd) 2
        (toListS s [x] (tupCoords Φ σ crd s gr tup [x] o)) (toListS s [z, x] (tupCoords Φ σ crd s gr tup [z, x] i)) =
          wR (JR.blk.symm ((Scol x hX).blk o.1)) := fun o i he => by
      obtain ⟨-, hqi, -⟩ := (hnz _ _ he).2
      obtain ⟨hb, hw⟩ := implConj_ne JR hV he ((hbCx 1).live _ hqi)
      have hb' : (Scol x hX).blk i.2.1 = JR.blk.symm ((Scol x hX).blk o.1) := by
        rw [Equiv.eq_symm_apply]
        exact hb.symm
      unfold keySum
      rw [evenFieldPos_coords crd z x hsz hsx]
      show parI (tupT Φ σ s tup x o.1 ⟨1, _⟩) + parI (tupT Φ σ s tup x i.2.1 ⟨1, _⟩) = _
      have hdeg : upar ((Scol x hX).blk o.1) ((Scol x hX).idx o.1) =
          upar ((Scol x hX).blk i.2.1) ((Scol x hX).idx i.2.1) + wR ((Scol x hX).blk i.2.1) := by
        exact (congrArg (fun j => upar j _) hb).trans (hdR.1 _ _ _ hw)
      rw [hpCx, hpCx, hdeg, hb', zmod_aux]
    intro o i o' i' he he'
    have e := (hβ _ _ (hnz _ _ he).1.1 (hnz _ _ he').1.1).2
    exact (key o i he).trans (by rw [e]; exact (key o' i' he').symm)

/-- **The letters of an odd field through its implementers have constant parity sums** (Section 17): under the
laws of its keyed form (`oddField_keyedW`), with implementers homogeneous of degrees and an even line, the line letter
has parity sum zero, the row and the column letter the degrees at the blocks of the output and the letter of the inner
strands of the `X`, when the slot parity of the output and the input together is the same at all nonzero entries, a
constant one. -/
theorem oddField_parM (JL JR : UnitImpl Blk B) (z a x : Fin n) (hA : Acts a) (hX : Acts x) (hsz : s z = 2)
    (hsa : s a = 2) (hsx : s x = 4) (hz : ∀ t (j : Fin (s z)), parI (tupT Φ σ s tup z t j) = 0)
    {wo wi : List (Fin n)} (hwo : wo = [x]) (hwi : wi = [z, a]) (ho0 : 0 < wo.length) (hi1 : 1 < wi.length)
    (hao : Acts wo[0]) (hai : Acts wi[1]) (K : Matrix (WordIdx (pdim Φ σ) wo) (WordIdx (pdim Φ σ) wi) ℂ)
    (hW : ∀ i p, JL.conj (fun j r s => (wordShift Acts Srow wo 0 ho0 hao).op j r s) i p p * K =
      K * (wordShift Acts Srow wi 1 hi1 hai).op i p p)
    (hV : ∀ i p, JR.conj (fun j r s => (wordShift Acts Scol wo 0 ho0 hao).op j r s) i p p * K =
      K * (wordShift Acts Scol wi 1 hi1 hai).op i p p)
    (Qo Qi : ℕ → ∀ y : Fin n, Fin (pdim Φ σ y) → Prop)
    (hnz : ∀ o i, K o i ≠ 0 → WordIn Qo wo o ∧ WordIn Qi wi i)
    (βR βC : Blk) (hβ : ∀ t, Qo 0 x t → (Srow x hX).blk t = βR ∧ (Scol x hX).blk t = βC)
    (hbRa : ∀ m, IdxStrand tup a (Srow a hA) ⟨0, by omega⟩ (Qi m a))
    (hbCa : ∀ m, IdxStrand tup a (Scol a hA) ⟨1, by omega⟩ (Qi m a))
    (wL wR : Blk → ZMod 2) (hdL : ImplDeg JL upar wL) (hdR : ImplDeg JR upar wR)
    (hpRx : ∀ t, parI (tupT Φ σ s tup x t ⟨0, by omega⟩) = upar ((Srow x hX).blk t) ((Srow x hX).idx t))
    (hpCx : ∀ t, parI (tupT Φ σ s tup x t ⟨3, by omega⟩) = upar ((Scol x hX).blk t) ((Scol x hX).idx t))
    (hpRa : ∀ t, parI (tupT Φ σ s tup a t ⟨0, by omega⟩) = upar ((Srow a hA).blk t) ((Srow a hA).idx t))
    (hpCa : ∀ t, parI (tupT Φ σ s tup a t ⟨1, by omega⟩) = upar ((Scol a hA).blk t) ((Scol a hA).idx t))
    (htot : ∀ o i o' i', K o i ≠ 0 → K o' i' ≠ 0 →
      wordSlotPar tup parI wo o + wordSlotPar tup parI wi i = wordSlotPar tup parI wo o' + wordSlotPar tup parI wi i')
    (j : Fin 4) :
    KeySumConst parI (oddFieldPos crd) (fun o i => K o i) (fun o => toListS s wo (tupCoords Φ σ crd s gr tup wo o))
      (fun i => toListS s wi (tupCoords Φ σ crd s gr tup wi i)) j := by
  subst hwo hwi
  have hc0 : KeySumConst parI (oddFieldPos crd) (fun o i => K o i)
      (fun o => toListS s [x] (tupCoords Φ σ crd s gr tup [x] o))
      (fun i => toListS s [z, a] (tupCoords Φ σ crd s gr tup [z, a] i)) 0 :=
    keySumConst_of_val 0 fun o i _ => by
      unfold keySum
      rw [oddFieldPos_coords crd z a x hsz hsa hsx]
      show parI (tupT Φ σ s tup z i.1 ⟨1, _⟩) + parI (tupT Φ σ s tup z i.1 ⟨0, _⟩) = 0
      rw [hz, hz, add_zero]
  have hc1 : KeySumConst parI (oddFieldPos crd) (fun o i => K o i)
      (fun o => toListS s [x] (tupCoords Φ σ crd s gr tup [x] o))
      (fun i => toListS s [z, a] (tupCoords Φ σ crd s gr tup [z, a] i)) 1 :=
    keySumConst_of_val (wL (JL.blk.symm βR)) fun o i he => by
      obtain ⟨hq, -⟩ := (hnz _ _ he).1
      obtain ⟨-, hqi, -⟩ := (hnz _ _ he).2
      obtain ⟨hb, hw⟩ := implConj_ne JL hW he ((hbRa 1).live _ hqi)
      have hb' : (Srow a hA).blk i.2.1 = JL.blk.symm βR := by
        rw [Equiv.eq_symm_apply, ← (hβ _ hq).1]
        exact hb.symm
      unfold keySum
      rw [oddFieldPos_coords crd z a x hsz hsa hsx]
      show parI (tupT Φ σ s tup x o.1 ⟨0, _⟩) + parI (tupT Φ σ s tup a i.2.1 ⟨0, _⟩) = _
      have hdeg : upar ((Srow x hX).blk o.1) ((Srow x hX).idx o.1) =
          upar ((Srow a hA).blk i.2.1) ((Srow a hA).idx i.2.1) + wL ((Srow a hA).blk i.2.1) := by
        exact (congrArg (fun j => upar j _) hb).trans (hdL.1 _ _ _ hw)
      rw [hpRx, hpRa, hdeg, hb', zmod_aux]
  have hc2 : KeySumConst parI (oddFieldPos crd) (fun o i => K o i)
      (fun o => toListS s [x] (tupCoords Φ σ crd s gr tup [x] o))
      (fun i => toListS s [z, a] (tupCoords Φ σ crd s gr tup [z, a] i)) 2 :=
    keySumConst_of_val (wR (JR.blk.symm βC)) fun o i he => by
      obtain ⟨hq, -⟩ := (hnz _ _ he).1
      obtain ⟨-, hqi, -⟩ := (hnz _ _ he).2
      obtain ⟨hb, hw⟩ := implConj_ne JR hV he ((hbCa 1).live _ hqi)
      have hb' : (Scol a hA).blk i.2.1 = JR.blk.symm βC := by
        rw [Equiv.eq_symm_apply, ← (hβ _ hq).2]
        exact hb.symm
      unfold keySum
      rw [oddFieldPos_coords crd z a x hsz hsa hsx]
      show parI (tupT Φ σ s tup x o.1 ⟨3, _⟩) + parI (tupT Φ σ s tup a i.2.1 ⟨1, _⟩) = _
      have hdeg : upar ((Scol x hX).blk o.1) ((Scol x hX).idx o.1) =
          upar ((Scol a hA).blk i.2.1) ((Scol a hA).idx i.2.1) + wR ((Scol a hA).blk i.2.1) := by
        exact (congrArg (fun j => upar j _) hb).trans (hdR.1 _ _ _ hw)
      rw [hpCx, hpCa, hdeg, hb', zmod_aux]
  have hc3 : KeySumConst parI (oddFieldPos crd) (fun o i => K o i)
      (fun o => toListS s [x] (tupCoords Φ σ crd s gr tup [x] o))
      (fun i => toListS s [z, a] (tupCoords Φ σ crd s gr tup [z, a] i)) 3 := by
    refine keySumConst_of_total 3 _ htot (fun o i _ => ?_) fun j hj => ?_
    · rw [Fin.sum_univ_four]
      unfold keySum
      simp only [oddFieldPos_coords crd z a x hsz hsa hsx, wordSlotPar, add_zero]
      rw [coordSlotPar_four tup parI x hsx, coordSlotPar_two tup parI z hsz, coordSlotPar_two tup parI a hsa]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons]
      ring
    · fin_cases j
      · exact hc0
      · exact hc1
      · exact hc2
      · exact absurd rfl hj
  fin_cases j
  · exact hc0
  · exact hc1
  · exact hc2
  · exact hc3

/-- **The letters of an odd leaf through its implementer have constant parity sums** (Section 17): under the
law of its keyed form (`oddLeaf_keyedW`), with an implementer homogeneous of a degree and an even line, the line
letter has parity sum zero, the letter pairing the column and the row of its `X` the degree at the block of the row,
and the letter of the inner strands, when the slot parity of the input is the same at all nonzero entries, a constant
one. -/
theorem oddLeaf_parM (J : UnitImpl Blk B) (z x : Fin n) (hX : Acts x) (hsz : s z = 2) (hsx : s x = 4)
    (hz : ∀ t (j : Fin (s z)), parI (tupT Φ σ s tup z t j) = 0) {wo wi : List (Fin n)} (hwo : wo = [])
    (hwi : wi = [z, x]) (hi1 : 1 < wi.length) (hai : Acts wi[1])
    (K : Matrix (WordIdx (pdim Φ σ) wo) (WordIdx (pdim Φ σ) wi) ℂ)
    (hW : ∀ i p, K * J.conj (fun j r s => (wordShift Acts Srow wi 1 hi1 hai).op j r s) i p p =
      K * (wordShift Acts Scol wi 1 hi1 hai).op i p p)
    (Qi : ℕ → ∀ y : Fin n, Fin (pdim Φ σ y) → Prop)
    (hnz : ∀ o i, K o i ≠ 0 → WordIn Qi wi i)
    (β : Blk) (hβ : ∀ t, Qi 1 x t → (Srow x hX).blk t = β)
    (hbCx : ∀ m, IdxStrand tup x (Scol x hX) ⟨3, by omega⟩ (Qi m x))
    (w : Blk → ZMod 2) (hd : ImplDeg J upar w)
    (hpRx : ∀ t, parI (tupT Φ σ s tup x t ⟨0, by omega⟩) = upar ((Srow x hX).blk t) ((Srow x hX).idx t))
    (hpCx : ∀ t, parI (tupT Φ σ s tup x t ⟨3, by omega⟩) = upar ((Scol x hX).blk t) ((Scol x hX).idx t))
    (htot : ∀ o i o' i', K o i ≠ 0 → K o' i' ≠ 0 →
      wordSlotPar tup parI wo o + wordSlotPar tup parI wi i = wordSlotPar tup parI wo o' + wordSlotPar tup parI wi i')
    (j : Fin 3) :
    KeySumConst parI (oddLeafPos crd) (fun o i => K o i) (fun o => toListS s wo (tupCoords Φ σ crd s gr tup wo o))
      (fun i => toListS s wi (tupCoords Φ σ crd s gr tup wi i)) j := by
  subst hwo hwi
  have hc0 : KeySumConst parI (oddLeafPos crd) (fun o i => K o i)
      (fun o => toListS s [] (tupCoords Φ σ crd s gr tup [] o))
      (fun i => toListS s [z, x] (tupCoords Φ σ crd s gr tup [z, x] i)) 0 :=
    keySumConst_of_val 0 fun o i _ => by
      unfold keySum
      rw [oddLeafPos_coords crd z x hsz hsx]
      show parI (tupT Φ σ s tup z i.1 ⟨1, _⟩) + parI (tupT Φ σ s tup z i.1 ⟨0, _⟩) = 0
      rw [hz, hz, add_zero]
  have hc2 : KeySumConst parI (oddLeafPos crd) (fun o i => K o i)
      (fun o => toListS s [] (tupCoords Φ σ crd s gr tup [] o))
      (fun i => toListS s [z, x] (tupCoords Φ σ crd s gr tup [z, x] i)) 2 :=
    keySumConst_of_val (w (J.blk.symm β)) fun o i he => by
      obtain ⟨-, hqi, -⟩ := hnz _ _ he
      obtain ⟨hb, hw⟩ := implPair_ne J hW he ((hbCx 1).live _ hqi)
      have hb' : (Scol x hX).blk i.2.1 = J.blk.symm β := by
        rw [Equiv.eq_symm_apply, ← hβ _ hqi]
        exact hb.symm
      unfold keySum
      rw [oddLeafPos_coords crd z x hsz hsx]
      show parI (tupT Φ σ s tup x i.2.1 ⟨3, _⟩) + parI (tupT Φ σ s tup x i.2.1 ⟨0, _⟩) = _
      have hdeg : upar ((Srow x hX).blk i.2.1) ((Srow x hX).idx i.2.1) =
          upar ((Scol x hX).blk i.2.1) ((Scol x hX).idx i.2.1) + w ((Scol x hX).blk i.2.1) := by
        exact (congrArg (fun j => upar j _) hb).trans (hd.2 _ _ _ hw)
      rw [hpCx, hpRx, hdeg, hb']
      have e : ∀ a w : ZMod 2, a + (a + w) = w := by decide
      exact e _ _
  have hc1 : KeySumConst parI (oddLeafPos crd) (fun o i => K o i)
      (fun o => toListS s [] (tupCoords Φ σ crd s gr tup [] o))
      (fun i => toListS s [z, x] (tupCoords Φ σ crd s gr tup [z, x] i)) 1 := by
    refine keySumConst_of_total 1 _ htot (fun o i _ => ?_) fun j hj => ?_
    · rw [Fin.sum_univ_three]
      unfold keySum
      simp only [oddLeafPos_coords crd z x hsz hsx, wordSlotPar, add_zero, zero_add]
      rw [coordSlotPar_four tup parI x hsx, coordSlotPar_two tup parI z hsz]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      ring
    · fin_cases j
      · exact hc0
      · exact absurd rfl hj
      · exact hc2
  fin_cases j
  · exact hc0
  · exact hc1
  · exact hc2

/-- **The letter of the counit has constant parity sum** (Lemma 17.19): alone on its block, it has the slot parity of
its input when that is the same at all nonzero entries. -/
theorem counit_parM (a : Fin n) (hs : s a = 2) {wo wi : List (Fin n)} (hwo : wo = []) (hwi : wi = [a])
    (K : Matrix (WordIdx (pdim Φ σ) wo) (WordIdx (pdim Φ σ) wi) ℂ)
    (htot : ∀ o i o' i', K o i ≠ 0 → K o' i' ≠ 0 →
      wordSlotPar tup parI wo o + wordSlotPar tup parI wi i = wordSlotPar tup parI wo o' + wordSlotPar tup parI wi i')
    (j : Fin 1) :
    KeySumConst parI (counitPos crd) (fun o i => K o i) (fun o => toListS s wo (tupCoords Φ σ crd s gr tup wo o))
      (fun i => toListS s wi (tupCoords Φ σ crd s gr tup wi i)) j := by
  subst hwo hwi
  refine keySumConst_of_total_one _ htot (fun o i _ => ?_) j
  unfold keySum counitPos
  rw [toListS_one_two crd a hs]
  simp only [wordSlotPar, add_zero, zero_add]
  rw [coordSlotPar_two tup parI a hs]
  simp only [crdAt, List.getD_cons_zero, List.getD_cons_succ, crdIdx_crd]
  ring

/-- **A letter of a family of blocks whose parity sum is a fixed value on the supports has constant parity sum.** -/
theorem keySumConstFam_of_val {Γ' O I S' : Type} {m : ℕ} {pos : Fin m → S' → S' → Fin k × Fin k}
    {Bf : Γ' → O → I → ℂ} {sO : O → S'} {sI : I → S'} {j : Fin m} (c : ZMod 2)
    (h : ∀ g o i, Bf g o i ≠ 0 → keySum parI pos j (sO o) (sI i) = c) : KeySumConstFam parI pos Bf sO sI j :=
  fun g o i g' o' i' he he' => (h g o i he).trans (h g' o' i' he').symm

/-- **The letter of a line swap has parity sum zero** when the strands of the lines are even. -/
theorem swap_keySum (y z : Fin n) (hsy : s y = 2) (hsz : s z = 2)
    (hz : ∀ t (j : Fin (s z)), parI (tupT Φ σ s tup z t j) = 0) (o : WordIdx (pdim Φ σ) [z, y])
    (i : WordIdx (pdim Φ σ) [y, z]) :
    keySum parI (swapPos crd) 0 (toListS s [z, y] (tupCoords Φ σ crd s gr tup [z, y] o))
      (toListS s [y, z] (tupCoords Φ σ crd s gr tup [y, z] i)) = 0 := by
  unfold keySum swapPos
  rw [toListS_two_two crd z y hsz hsy, toListS_two_two crd y z hsy hsz]
  simp only [Fin.isValue, Matrix.cons_val_zero, crdAt, List.getD_cons_zero, List.getD_cons_succ, crdIdx_crd]
  rw [hz, hz, add_zero]

/-- **The letter of a line swap has parity sum zero on every family of blocks** when the strands of the lines are
even. -/
theorem swap_parM {Γ' : Type} (y z : Fin n) (hsy : s y = 2) (hsz : s z = 2)
    (hz : ∀ t (j : Fin (s z)), parI (tupT Φ σ s tup z t j) = 0) {wo wi : List (Fin n)} (hwo : wo = [z, y])
    (hwi : wi = [y, z]) (Bf : Γ' → Matrix (WordIdx (pdim Φ σ) wo) (WordIdx (pdim Φ σ) wi) ℂ) (j : Fin 1) :
    KeySumConstFam parI (swapPos crd) (fun g o i => Bf g o i)
      (fun o => toListS s wo (tupCoords Φ σ crd s gr tup wo o))
      (fun i => toListS s wi (tupCoords Φ σ crd s gr tup wi i)) j := by
  subst hwo hwi
  obtain rfl : j = 0 := Subsingleton.elim _ _
  exact keySumConstFam_of_val parI 0 fun g o i _ => swap_keySum crd parI y z hsy hsz hz o i

end Roles

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
