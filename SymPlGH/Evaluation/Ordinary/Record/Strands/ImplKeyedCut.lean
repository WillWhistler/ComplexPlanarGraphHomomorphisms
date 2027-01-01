module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.ImplKeyedProd
public import SymPlGH.Evaluation.Ordinary.Record.Strands.ImplKeyedCore
public import SymPlGH.Evaluation.Ordinary.Record.Strands.ExchKeyedImpl
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

/-!
# The sets, the keys and the positions of the blocks through implementers at the cut

See Lemma 17.27.

A block with the inverse implementers applied on two independent output slots is nonzero only on the sets of the
nonzero entries of the block, when these are closed under the moves of the slots (`reduce_ok`); commuting with the
relabelled units it meets the hypotheses of the keyed blocks with block maps in the form of operators by position
(`posOp_comm_of_opCommute`, `posOp_paired_of_opPairedIn`). A matrix commuting with the units of a slot keeps its
support under the moves (`inSupp_set`); sets by position closed under the moves of a letter are closed under the moves
at a position of a word, and the liveness and the block of the slot there are those of the letter (`wordIn_set`,
`wordIn_live`, `wordIn_blk`). The positions of the letters of a line exchange, an edge, a field insertion, an odd field
and an odd leaf determine the coordinates where the tuples fix them (`exch_det`, `edge_det`, `evenField_det`,
`oddField_det`, `oddLeaf_det`).

At the cut the sets of the ports are closed under the moves of the row and the column slots (`portSet_cutRow_set`,
`portSet_cutCol_set`, `wordIn_portSet_cutRow`, `wordIn_portSet_cutCol`); on them the blocks of a typed `X` are those of
its tag (`portSet_blk_X`) and the core of `A` beyond the labels and the tag is fixed (`portSet_core_A`), and the row and
the column strands are injective images of the indices beside the labels (`portSet_tupT_rowX`, `portSet_tupT_colX`,
`portSet_tupT_rowA`, `portSet_tupT_colA`, `encE_label_injective`, `encA_label_injective`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open Matrix
open scoped BigOperators

namespace IdxShift

variable {O I Blk : Type} {B : ℕ} [Fintype O] [DecidableEq O] [Fintype Blk] [DecidableEq Blk]

/-- A nonzero entry of a family acting on a slot before a matrix comes from a nonzero entry of the matrix at a move of
a live coordinate. -/
theorem act_mul_ne_zero (S : IdxShift O Blk B) (M : Blk → Matrix (Fin B) (Fin B) ℂ) (K : Matrix O I ℂ) {o : O}
    {x : I} (h : (S.act M * K) o x ≠ 0) : S.live o = true ∧ ∃ s, K (S.set o s) x ≠ 0 := by
  rw [act_mul_apply] at h
  by_cases hl : S.live o = true
  · rw [ite_eq_left hl] at h
    obtain ⟨s, -, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact ⟨hl, s, right_ne_zero_of_mul hs⟩
  · exact absurd (ite_eq_right hl) h

end IdxShift

section Impls

variable {O I Blk : Type} {B : ℕ} [Fintype O] [Fintype I] [DecidableEq O] [DecidableEq I] [Fintype Blk]
  [DecidableEq Blk] {SRo SCo : IdxShift O Blk B} (JΨ JΦ : UnitImpl Blk B) (G : Matrix O I ℂ)
  (hInd : IdxShift.Indep SRo SCo)

include hInd in
/-- A nonzero entry of a block with the inverse implementers applied on two independent output slots comes from a
nonzero entry of the block at moves of a coordinate live in both slots. -/
theorem reduce_ne_zero {o : O} {x : I}
    (h : (SCo.act (fun j => JΦ.Wi (JΦ.blk.symm j)) * (SRo.act (fun j => JΨ.Wi (JΨ.blk.symm j)) * G)) o x ≠ 0) :
    SRo.live o = true ∧ SCo.live o = true ∧ ∃ t s, G (SRo.set (SCo.set o t) s) x ≠ 0 := by
  obtain ⟨hlC, t, ht⟩ := IdxShift.act_mul_ne_zero SCo _ _ h
  obtain ⟨hlR, s, hs⟩ := IdxShift.act_mul_ne_zero SRo _ _ ht
  rw [hInd.live_set] at hlR
  exact ⟨hlR, hlC, t, s, hs⟩

include hInd in
/-- **The block with the inverse implementers applied on the output slots is nonzero on the sets of the block**, when
these are closed under the moves of the slots. -/
theorem reduce_ok (OkO : O → Prop) (OkI : I → Prop) (hokR : ∀ o r, OkO o → OkO (SRo.set o r))
    (hokC : ∀ o r, OkO o → OkO (SCo.set o r)) (hGok : ∀ o x, G o x ≠ 0 → OkO o ∧ OkI x) (o : O) (x : I)
    (h : (SCo.act (fun j => JΦ.Wi (JΦ.blk.symm j)) * (SRo.act (fun j => JΨ.Wi (JΨ.blk.symm j)) * G)) o x ≠ 0) :
    OkO o ∧ OkI x := by
  obtain ⟨-, -, t, s, hs⟩ := reduce_ne_zero JΨ JΦ G hInd h
  obtain ⟨ho, hx⟩ := hGok _ _ hs
  refine ⟨?_, hx⟩
  have e : SCo.set (SRo.set (SRo.set (SCo.set o t) s) (SRo.idx o)) (SCo.idx o) = o := by
    rw [SRo.set_set, hInd.comm, SRo.set_idx, SCo.set_set, SCo.set_idx]
  rw [← e]
  exact hokC _ _ (hokR _ _ ho)

end Impls

/-- **A matrix commuting with the units of a slot keeps its support under the moves of the slot.** -/
theorem inSupp_set {O Blk : Type} {B : ℕ} [Fintype O] [DecidableEq O] [DecidableEq Blk] (S : IdxShift O Blk B)
    (M : Matrix O O ℂ) (hM : ∀ i r s, S.op i r s * M = M * S.op i r s) {t : O} (ht : Ribbon.InSupp M t) (r : Fin B) :
    Ribbon.InSupp M (S.set t r) := by
  by_cases hl : S.live t = true
  · obtain ⟨y, hy | hy⟩ := ht
    · refine ⟨S.set y r, Or.inl ?_⟩
      have e := congrFun (congrFun (hM (S.blk t) r (S.idx t)) (S.set t r)) y
      rw [IdxShift.op_mul_apply, IdxShift.mul_op_apply,
        ite_eq_left ⟨(S.live_set t r).trans hl, S.blk_set t r, S.idx_set t r hl⟩, S.set_set, S.set_idx] at e
      rw [e] at hy
      by_contra hc
      exact hy (by rw [hc, ite_self])
    · refine ⟨S.set y r, Or.inr ?_⟩
      have e := congrFun (congrFun (hM (S.blk t) (S.idx t) r) y) (S.set t r)
      rw [IdxShift.mul_op_apply,
        ite_eq_left ⟨(S.live_set t r).trans hl, S.blk_set t r, S.idx_set t r hl⟩, S.set_set, S.set_idx,
        IdxShift.op_mul_apply] at e
      rw [← e] at hy
      by_contra hc
      exact hy (by rw [hc, ite_self])
  · rw [S.set_dead t r (Bool.eq_false_iff.mpr hl)]
    exact ht

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs

section Words

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {n : ℕ} {σ : Fin n → L}
  {Blk : Type} {B : ℕ} (Acts : Fin n → Prop) (S : ∀ x, Acts x → IdxShift (Fin (pdim Φ σ x)) Blk B)

variable [DecidableEq Blk] [DecidablePred Acts]

/-- **A matrix commuting with the units of two slots of words, the first relabelled, commutes with the operators by
position of the units of the letters**: the form of the hypotheses of the keyed blocks with block maps. -/
theorem posOp_comm_of_opCommute {wo wi : List (Fin n)} (So : ∀ x, Acts x → IdxShift (Fin (pdim Φ σ x)) Blk B)
    (m m' : ℕ) (hm : m < wo.length) (hm' : m' < wi.length) (h : Acts wo[m]) (h' : Acts wi[m']) (e : Blk ≃ Blk)
    (K : Matrix (WordIdx (pdim Φ σ) wo) (WordIdx (pdim Φ σ) wi) ℂ)
    (hK : OpCommute ((wordShift Acts So wo m hm h).reblk e) (wordShift Acts S wi m' hm' h') K) (i : Blk)
    (r s : Fin B) : posOp wo (PosFam.single m (letterOps Acts So (e i) r s)) * K =
      K * posOp wi (PosFam.single m' (letterOps Acts S i r s)) := by
  rw [posOp_single_op Acts So _ r s wo m hm h, posOp_single_op Acts S i r s wi m' hm' h', ← IdxShift.op_reblk]
  exact hK i r s

/-- **A matrix pairing the units of two slots of a word, the first relabelled, pairs the operators by position of the
units of the letters**: the form of the hypothesis of the keyed odd leaf with a block map. -/
theorem posOp_paired_of_opPairedIn {wo wi : List (Fin n)} (Sc : ∀ x, Acts x → IdxShift (Fin (pdim Φ σ x)) Blk B)
    (m : ℕ) (hm : m < wi.length) (h : Acts wi[m]) (e : Blk ≃ Blk)
    (K : Matrix (WordIdx (pdim Φ σ) wo) (WordIdx (pdim Φ σ) wi) ℂ)
    (hK : OpPairedIn ((wordShift Acts S wi m hm h).reblk e) (wordShift Acts Sc wi m hm h) K) (i : Blk)
    (r s : Fin B) : K * posOp wi (PosFam.single m (letterOps Acts S (e i) r s)) =
      K * posOp wi (PosFam.single m (letterOps Acts Sc i s r)) := by
  rw [posOp_single_op Acts S _ r s wi m hm h, posOp_single_op Acts Sc i s r wi m hm h, ← IdxShift.op_reblk]
  exact hK i r s

end Words

section Det

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {n : ℕ} {σ : Fin n → L}
  {G : Type} [DecidableEq G] {k sd : ℕ} [NeZero k] [NeZero sd] (crd : G × Fin k ↪ Fin sd)
  {s : Fin n → ℕ} {gr : ∀ x (l l' : J₀), Φ.Idx (.letter (σ x)) l l' → G}
  {tup : ∀ x (l l' : J₀), Φ.Idx (.letter (σ x)) l l' → Fin (s x) → Fin k}

set_option hygiene false in
local notation "SL" w:max o:max => toListS s w (tupCoords Φ σ crd s gr tup w o)

omit [NeZero sd] in
/-- Four strands with equal tuple entries give equal tuples. -/
theorem tupT_eq_four (x : Fin n) (hsx : s x = 4) {t t' : Fin (pdim Φ σ x)}
    (h : ∀ j : Fin 4, tupT Φ σ s tup x t ⟨j, by omega⟩ = tupT Φ σ s tup x t' ⟨j, by omega⟩) :
    tupT Φ σ s tup x t = tupT Φ σ s tup x t' := funext fun j => h ⟨j, by omega⟩

omit [NeZero sd] in
/-- Two strands with equal tuple entries give equal tuples. -/
theorem tupT_eq_two (x : Fin n) (hsx : s x = 2) {t t' : Fin (pdim Φ σ x)}
    (h : ∀ j : Fin 2, tupT Φ σ s tup x t ⟨j, by omega⟩ = tupT Φ σ s tup x t' ⟨j, by omega⟩) :
    tupT Φ σ s tup x t = tupT Φ σ s tup x t' := funext fun j => h ⟨j, by omega⟩

/-- **The positions of a line exchange determine its coordinates** on sets on which the tuples fix the coordinates,
the line sitting on the zero tuple. -/
theorem exch_det (x z : Fin n) (hsx : s x = 4) (hsz : s z = 2) (hz : ∀ t (j : Fin (s z)), tupT Φ σ s tup z t j = 0)
    {wo wi : List (Fin n)} (hwo : wo = [x, z]) (hwi : wi = [z, x]) (Qo Qi : ℕ → ∀ y : Fin n, Fin (pdim Φ σ y) → Prop)
    (hinjx : ∀ m, TupInj tup x (Qo m x) ∧ TupInj tup x (Qi m x))
    (hinjz : ∀ m, TupInj tup z (Qo m z) ∧ TupInj tup z (Qi m z)) (o o' : WordIdx (pdim Φ σ) wo)
    (i i' : WordIdx (pdim Φ σ) wi) (ho : WordIn Qo wo o) (ho' : WordIn Qo wo o') (hi : WordIn Qi wi i)
    (hi' : WordIn Qi wi i') (hp : ∀ j, exchPos crd j (SL wo o) (SL wi i) = exchPos crd j (SL wo o') (SL wi i')) :
    o = o' ∧ i = i' := by
  subst hwo hwi
  obtain ⟨t₁, w₁, u⟩ := o
  obtain ⟨t₁', w₁', v⟩ := o'
  obtain ⟨w, t, u'⟩ := i
  obtain ⟨w', t', v'⟩ := i'
  obtain ⟨hq₁, hqw, -⟩ := ho
  obtain ⟨hq₁', hqw₂, -⟩ := ho'
  obtain ⟨hqw', hqi, -⟩ := hi
  obtain ⟨hqw₂', hqi', -⟩ := hi'
  have e : ∀ j : Fin 4, (tupT Φ σ s tup x t₁ ⟨j, by omega⟩, tupT Φ σ s tup x t ⟨j, by omega⟩) =
      (tupT Φ σ s tup x t₁' ⟨j, by omega⟩, tupT Φ σ s tup x t' ⟨j, by omega⟩) := fun j => by
    have e' := hp ⟨j, by omega⟩
    rw [exchPos_coords crd x z hsx hsz, exchPos_coords crd x z hsx hsz] at e'
    fin_cases j <;> exact e'
  obtain rfl := (hinjx 0).1 t₁ t₁' hq₁ hq₁' (tupT_eq_four x hsx fun j => congrArg Prod.fst (e j))
  obtain rfl := (hinjx 1).2 t t' hqi hqi' (tupT_eq_four x hsx fun j => congrArg Prod.snd (e j))
  obtain rfl := (hinjz 1).1 w₁ w₁' hqw hqw₂ (funext fun j => line_tup_zero z hz _ _ j)
  obtain rfl := (hinjz 0).2 w w' hqw' hqw₂' (funext fun j => line_tup_zero z hz _ _ j)
  exact ⟨rfl, rfl⟩

/-- **The positions of an edge determine its coordinates** on sets on which the tuples fix the coordinates. -/
theorem edge_det (x : Fin n) (hsx : s x = 4) {wo wi : List (Fin n)} (hwo : wo = [x]) (hwi : wi = [x])
    (Qo Qi : ℕ → ∀ y : Fin n, Fin (pdim Φ σ y) → Prop) (hinjx : ∀ m, TupInj tup x (Qo m x) ∧ TupInj tup x (Qi m x))
    (o o' : WordIdx (pdim Φ σ) wo) (i i' : WordIdx (pdim Φ σ) wi) (ho : WordIn Qo wo o) (ho' : WordIn Qo wo o')
    (hi : WordIn Qi wi i) (hi' : WordIn Qi wi i')
    (hp : ∀ j, edgePos crd j (SL wo o) (SL wi i) = edgePos crd j (SL wo o') (SL wi i')) : o = o' ∧ i = i' := by
  subst hwo hwi
  obtain ⟨t₁, u⟩ := o
  obtain ⟨t₁', v⟩ := o'
  obtain ⟨t, u'⟩ := i
  obtain ⟨t', v'⟩ := i'
  have e : ∀ j : Fin 4, edgePos crd j (SL [x] (t₁, u)) (SL [x] (t, u')) =
      edgePos crd j (SL [x] (t₁', v)) (SL [x] (t', v')) := hp
  simp only [edgePos_coords crd x hsx] at e
  have e0 := e 0
  have e1 := e 1
  have e2 := e 2
  have e3 := e 3
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, Prod.mk.injEq] at e0 e1 e2 e3
  obtain rfl := (hinjx 0).1 t₁ t₁' ho.1 ho'.1 (tupT_eq_four x hsx fun j => by
    fin_cases j
    · exact e0.1
    · exact e1.1
    · exact e2.1
    · exact e3.1)
  obtain rfl := (hinjx 0).2 t t' hi.1 hi'.1 (tupT_eq_four x hsx fun j => by
    fin_cases j
    · exact e3.2
    · exact e1.2
    · exact e2.2
    · exact e0.2)
  exact ⟨rfl, rfl⟩

/-- **The positions of a field insertion determine its coordinates** on sets on which the tuples fix the coordinates,
the line sitting on the zero tuple. -/
theorem evenField_det (z a : Fin n) (hsz : s z = 2) (hsa : s a = 2)
    (hz : ∀ t (j : Fin (s z)), tupT Φ σ s tup z t j = 0) {wo wi : List (Fin n)} (hwo : wo = [a]) (hwi : wi = [z, a])
    (Qo Qi : ℕ → ∀ y : Fin n, Fin (pdim Φ σ y) → Prop) (hinja : ∀ m, TupInj tup a (Qo m a) ∧ TupInj tup a (Qi m a))
    (hinjz : ∀ m, TupInj tup z (Qi m z)) (o o' : WordIdx (pdim Φ σ) wo) (i i' : WordIdx (pdim Φ σ) wi)
    (ho : WordIn Qo wo o) (ho' : WordIn Qo wo o') (hi : WordIn Qi wi i) (hi' : WordIn Qi wi i')
    (hp : ∀ j, evenFieldPos crd j (SL wo o) (SL wi i) = evenFieldPos crd j (SL wo o') (SL wi i')) :
    o = o' ∧ i = i' := by
  subst hwo hwi
  obtain ⟨t₁, u⟩ := o
  obtain ⟨t₁', v⟩ := o'
  obtain ⟨w, t, u'⟩ := i
  obtain ⟨w', t', v'⟩ := i'
  have e : ∀ j : Fin 3, evenFieldPos crd j (SL [a] (t₁, u)) (SL [z, a] (w, t, u')) =
      evenFieldPos crd j (SL [a] (t₁', v)) (SL [z, a] (w', t', v')) := hp
  simp only [evenFieldPos_coords crd z a hsz hsa] at e
  have e1 := e 1
  have e2 := e 2
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Prod.mk.injEq] at e1 e2
  obtain rfl := (hinja 0).1 t₁ t₁' ho.1 ho'.1 (tupT_eq_two a hsa fun j => by
    fin_cases j
    · exact e1.1
    · exact e2.1)
  obtain rfl := (hinja 1).2 t t' hi.2.1 hi'.2.1 (tupT_eq_two a hsa fun j => by
    fin_cases j
    · exact e1.2
    · exact e2.2)
  obtain rfl := hinjz 0 w w' hi.1 hi'.1 (funext fun j => line_tup_zero z hz _ _ j)
  exact ⟨rfl, rfl⟩

/-- **The positions of an odd field determine its coordinates** on sets on which the tuples fix the coordinates, the
line sitting on the zero tuple. -/
theorem oddField_det (z a x : Fin n) (hsz : s z = 2) (hsa : s a = 2) (hsx : s x = 4)
    (hz : ∀ t (j : Fin (s z)), tupT Φ σ s tup z t j = 0) {wo wi : List (Fin n)} (hwo : wo = [x]) (hwi : wi = [z, a])
    (Qo Qi : ℕ → ∀ y : Fin n, Fin (pdim Φ σ y) → Prop) (hinjx : ∀ m, TupInj tup x (Qo m x))
    (hinja : ∀ m, TupInj tup a (Qi m a)) (hinjz : ∀ m, TupInj tup z (Qi m z)) (o o' : WordIdx (pdim Φ σ) wo)
    (i i' : WordIdx (pdim Φ σ) wi) (ho : WordIn Qo wo o) (ho' : WordIn Qo wo o') (hi : WordIn Qi wi i)
    (hi' : WordIn Qi wi i')
    (hp : ∀ j, oddFieldPos crd j (SL wo o) (SL wi i) = oddFieldPos crd j (SL wo o') (SL wi i')) :
    o = o' ∧ i = i' := by
  subst hwo hwi
  obtain ⟨t₁, u⟩ := o
  obtain ⟨t₁', v⟩ := o'
  obtain ⟨w, t, u'⟩ := i
  obtain ⟨w', t', v'⟩ := i'
  have e : ∀ j : Fin 4, oddFieldPos crd j (SL [x] (t₁, u)) (SL [z, a] (w, t, u')) =
      oddFieldPos crd j (SL [x] (t₁', v)) (SL [z, a] (w', t', v')) := hp
  simp only [oddFieldPos_coords crd z a x hsz hsa hsx] at e
  have e1 := e 1
  have e2 := e 2
  have e3 := e 3
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, Prod.mk.injEq] at e1 e2 e3
  obtain rfl := hinjx 0 t₁ t₁' ho.1 ho'.1 (tupT_eq_four x hsx fun j => by
    fin_cases j
    · exact e1.1
    · exact e3.2
    · exact e3.1
    · exact e2.1)
  obtain rfl := hinja 1 t t' hi.2.1 hi'.2.1 (tupT_eq_two a hsa fun j => by
    fin_cases j
    · exact e1.2
    · exact e2.2)
  obtain rfl := hinjz 0 w w' hi.1 hi'.1 (funext fun j => line_tup_zero z hz _ _ j)
  exact ⟨rfl, rfl⟩

/-- **The positions of an odd leaf determine its coordinates** on sets on which the tuples fix the coordinates, the
line sitting on the zero tuple. -/
theorem oddLeaf_det (z x : Fin n) (hsz : s z = 2) (hsx : s x = 4)
    (hz : ∀ t (j : Fin (s z)), tupT Φ σ s tup z t j = 0) {wo wi : List (Fin n)} (hwo : wo = []) (hwi : wi = [z, x])
    (Qi : ℕ → ∀ y : Fin n, Fin (pdim Φ σ y) → Prop) (hinjx : ∀ m, TupInj tup x (Qi m x))
    (hinjz : ∀ m, TupInj tup z (Qi m z)) (o o' : WordIdx (pdim Φ σ) wo) (i i' : WordIdx (pdim Φ σ) wi)
    (hi : WordIn Qi wi i) (hi' : WordIn Qi wi i')
    (hp : ∀ j, oddLeafPos crd j (SL wo o) (SL wi i) = oddLeafPos crd j (SL wo o') (SL wi i')) :
    o = o' ∧ i = i' := by
  subst hwo hwi
  obtain ⟨w, t, u'⟩ := i
  obtain ⟨w', t', v'⟩ := i'
  have e : ∀ j : Fin 3, oddLeafPos crd j (SL [] o) (SL [z, x] (w, t, u')) =
      oddLeafPos crd j (SL [] o') (SL [z, x] (w', t', v')) := hp
  simp only [oddLeafPos_coords crd z x hsz hsx] at e
  have e1 := e 1
  have e2 := e 2
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Prod.mk.injEq] at e1 e2
  obtain rfl := hinjx 1 t t' hi.2.1 hi'.2.1 (tupT_eq_four x hsx fun j => by
    fin_cases j
    · exact e2.2
    · exact e1.2
    · exact e1.1
    · exact e2.1)
  obtain rfl := hinjz 0 w w' hi.1 hi'.1 (funext fun j => line_tup_zero z hz _ _ j)
  exact ⟨rfl, rfl⟩

end Det

section Cut

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W)
  (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {n : ℕ} [NeZero n] {d : ℕ} [NeZero d] (tagTr : Fin d → G)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀]
  (lineR : LineLetter N → Equiv.Perm J₀) (trXL : Bool → J₀ → J₀ → G)
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {R : RegularFibre F J₀} (P : PlainPalette R line neutral evenSort reader) (gg : FibreGauge R)
  (σ' : Fin T.letters → ι)
  {Gy : Option ι → Type} [∀ y, Fintype (Gy y)] [∀ y, DecidableEq (Gy y)]
  (Tf : ∀ y, Gy y → ∀ a b, Matrix (R.Idx (.letter y) a b) (R.Idx (.letter y) a b) ℂ)
  {M : Option ι → ℕ} (grOf : ∀ y, Gy y → G) (tagged : Option ι → Prop)
  (fam : ∀ y (l l' : J₀), R.Idx (.letter y) l l' → Gy y)
  (mult : ∀ y (l l' : J₀), R.Idx (.letter y) l l' → Fin (M y))
  (tagIx : ∀ x : Fin T.letters, Fin d → Gy (someL σ' x))
  (enc : ∀ x : Fin T.letters, J₀ × J₀ × Gy (someL σ' x) × Fin (M (someL σ' x)) ↪ Fin n)
  {B K : ℕ} {Blk : Type} [DecidableEq Blk]
  (rowI colI : ∀ y (l l' : J₀), R.Idx (.letter y) l l' → Fin B)
  (blkX : ∀ y (l l' : J₀), R.Idx (.letter y) l l' → Blk × Blk)
  (multX : ∀ y (l l' : J₀), R.Idx (.letter y) l l' → Fin K)
  (liveI : ∀ y (l l' : J₀), R.Idx (.letter y) l l' → Bool)
  (encA : ∀ x : Fin T.letters, J₀ × Gy (someL σ' x) × Fin B ↪ Fin n)
  (encE : CutXSlot J₀ Blk B ↪ Fin n) (encX : J₀ × J₀ × (Blk × Blk) × Fin K ↪ Fin n)
  (ιA : ∀ y, Gy y → Gy y)
  (ptX : ∀ x : Fin T.letters, Fin d →
    Matrix (Fin (pdim (P.gauge gg).fibre (someL σ') x)) (Fin (pdim (P.gauge gg).fibre (someL σ') x)) ℂ)
  (ML MR : ∀ y : Option ι, Blk → Fin B → Fin B → ∀ a b : J₀, Matrix (R.Idx (.letter y) a b) (R.Idx (.letter y) a b) ℂ)
  (Fam : List (Fin d) → ∀ a : RefAtom (withReaders T.signature), ∀ b c : J₀,
    Matrix ((P.gauge gg).fibre.Idx (ofList (someL σ') ((withReaders T.signature).output a.1)) b c)
      ((P.gauge gg).fibre.Idx (ofList (someL σ') ((withReaders T.signature).input a.1)) b c) ℂ)
  {sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd)

open scoped Notation.PΦ_2_strands Notation.CoreT Notation.MTup Notation.GPt Notation.GPg

variable (hexM : ∀ x, ActsT ρ x → ∀ (l l' : J₀) (c : R.Idx (.letter (someL σ' x)) l l') (r q : Fin B),
    liveI _ l l' c = true → ∃ c', liveI _ l l' c' = true ∧ fam _ l l' c' = fam _ l l' c ∧
      blkX _ l l' c' = blkX _ l l' c ∧ multX _ l l' c' = multX _ l l' c ∧ rowI _ l l' c' = r ∧ colI _ l l' c' = q)
  (hinjA : ∀ (l l' : J₀) (i j : R.Idx (.letter (someL σ' (ρ.letter .even))) l l'), fam _ l l' i = fam _ l l' j →
    rowI _ l l' i = rowI _ l l' j → colI _ l l' i = colI _ l l' j → i = j)
  (hinjX : ∀ (b : Bool) (l l' : J₀) (i j : R.Idx (.letter (someL σ' (ρ.letter (.odd b)))) l l'),
    blkX _ l l' i = blkX _ l l' j → rowI _ l l' i = rowI _ l l' j → colI _ l l' i = colI _ l l' j →
    multX _ l l' i = multX _ l l' j → i = j)
  (hL : ∀ x, ActsT ρ x → ∀ (i : Blk) (r s : Fin B) (a b : J₀),
    gg.U (.letter (someL σ' x)) a b * ML (someL σ' x) i r s a b * (gg.U (.letter (someL σ' x)) a b)ᴴ =
      Matrix.of fun c' c => if liveI _ a b c = true ∧ (blkX _ a b c).1 = i ∧ rowI _ a b c = s ∧
        liveI _ a b c' = true ∧ fam _ a b c' = fam _ a b c ∧ blkX _ a b c' = blkX _ a b c ∧
        multX _ a b c' = multX _ a b c ∧ colI _ a b c' = colI _ a b c ∧ rowI _ a b c' = r then 1 else 0)
  (hR : ∀ x, ActsT ρ x → ∀ (i : Blk) (r s : Fin B) (a b : J₀),
    gg.U (.letter (someL σ' x)) a b * MR (someL σ' x) i r s a b * (gg.U (.letter (someL σ' x)) a b)ᴴ =
      Matrix.of fun c' c => if liveI _ a b c = true ∧ (blkX _ a b c).2 = i ∧ colI _ a b c = r ∧
        liveI _ a b c' = true ∧ fam _ a b c' = fam _ a b c ∧ blkX _ a b c' = blkX _ a b c ∧
        multX _ a b c' = multX _ a b c ∧ rowI _ a b c' = rowI _ a b c ∧ colI _ a b c' = s then 1 else 0)
  (hliveA : ∀ s : Fin (pdim PΦ (someL σ') (ρ.letter .even)), liveT P gg σ' liveI (ρ.letter .even) s = true)
  (hptXlive : ∀ b v s, InSupp (ptX (ρ.letter (.odd b)) v) s → liveT P gg σ' liveI (ρ.letter (.odd b)) s = true)

open scoped Notation.CutRow Notation.CutCol

variable (hinj : ∀ k, roleOf (ρ.coupon k) = k) (H : GaugeTags ρ tagTr lineR trXL P gg σ' Tf grOf tagged fam mult tagIx)
  (hptX : ∀ b v s, InSupp (ptX (ρ.letter (.odd b)) v) s →
    (coordLabels PΦ (someL σ') (ρ.letter (.odd b)) s).2 = tagTr v • (coordLabels PΦ (someL σ') (ρ.letter (.odd b)) s).1)
  (hptXl : ∀ b v s s', ptX (ρ.letter (.odd b)) v s s' ≠ 0 →
    coordLabels PΦ (someL σ') (ρ.letter (.odd b)) s = coordLabels PΦ (someL σ') (ρ.letter (.odd b)) s')
  (hXr : ∀ b v i r s, letterOps (ActsT ρ) CutRow i r s (ρ.letter (.odd b)) * ptX (ρ.letter (.odd b)) v =
    ptX (ρ.letter (.odd b)) v * letterOps (ActsT ρ) CutRow i r s (ρ.letter (.odd b)))
  (hXc : ∀ b v i r s, letterOps (ActsT ρ) CutCol i r s (ρ.letter (.odd b)) * ptX (ρ.letter (.odd b)) v =
    ptX (ρ.letter (.odd b)) v * letterOps (ActsT ρ) CutCol i r s (ρ.letter (.odd b)))

include hXr in
/-- **The sets of the ports are closed under the moves of the row slot of a letter.** -/
theorem portSet_cutRow_set (len : ℕ) (vs : ℕ → Fin d) (Ls : ℕ → J₀ × J₀) (m : ℕ) (x : Fin T.letters)
    (h : ActsT ρ x) (t : Fin (pdim PΦ (someL σ') x)) (r : Fin B) (ht : PortSet ρ PΦ σ' GPt len vs Ls m x t) :
    PortSet ρ PΦ σ' GPt len vs Ls m x ((CutRow x h).set t r) := by
  refine ⟨ht.1, fun hs => inSupp_set (CutRow x h) _ (fun i p q => ?_) (ht.2.1 hs) r, ?_⟩
  · have e := cutRow_comm_gaugePt ρ P gg σ' fam tagIx rowI colI blkX multX liveI ptX hexM hinjA hinjX hXr i p q x
      (vs m)
    rwa [letterOps_acts ρ P gg σ' _ i p q x h] at e
  · exact (congrArg Prod.fst (cutRow_core_set ρ P gg σ' fam rowI colI blkX multX liveI hexM hinjA hinjX x h t r)).trans
      ht.2.2

include hXc in
/-- **The sets of the ports are closed under the moves of the column slot of a letter.** -/
theorem portSet_cutCol_set (len : ℕ) (vs : ℕ → Fin d) (Ls : ℕ → J₀ × J₀) (m : ℕ) (x : Fin T.letters)
    (h : ActsT ρ x) (t : Fin (pdim PΦ (someL σ') x)) (r : Fin B) (ht : PortSet ρ PΦ σ' GPt len vs Ls m x t) :
    PortSet ρ PΦ σ' GPt len vs Ls m x ((CutCol x h).set t r) := by
  refine ⟨ht.1, fun hs => inSupp_set (CutCol x h) _ (fun i p q => ?_) (ht.2.1 hs) r, ?_⟩
  · have e := cutCol_comm_gaugePt ρ P gg σ' fam tagIx rowI colI blkX multX liveI ptX hexM hinjA hinjX hXc i p q x
      (vs m)
    rwa [letterOps_acts ρ P gg σ' _ i p q x h] at e
  · exact (congrArg Prod.fst (cutCol_core_set ρ P gg σ' fam rowI colI blkX multX liveI hexM hinjA hinjX x h t r)).trans
      ht.2.2

include hexM hinjA hliveA in
/-- **The blocks and the multiplicity number of `A` on the sets of the ports at one position are those of the labels
and the tag**: two ports of `A` at one position have one core beyond the labels and the tag. -/
theorem portSet_core_A (h : ActsT ρ (ρ.letter .even)) (len : ℕ) (vs : ℕ → Fin d) (Ls : ℕ → J₀ × J₀) (m : ℕ)
    (t t' : Fin (pdim PΦ (someL σ') (ρ.letter .even))) (ht : PortSet ρ PΦ σ' GPt len vs Ls m (ρ.letter .even) t)
    (ht' : PortSet ρ PΦ σ' GPt len vs Ls m (ρ.letter .even) t') : (CoreT _ t).2.2 = (CoreT _ t').2.2 := by
  obtain ⟨t'', -, hc'', hr'', hq''⟩ := cut_hex2 ρ P gg σ' fam rowI colI blkX multX liveI hexM _ h t
    (rowT P gg σ' rowI _ t') (colT P gg σ' colI _ t') (hliveA t)
  have hf : (CoreT _ t).2.1 = (CoreT _ t').2.1 :=
    (famT_of_inSupp ρ P gg σ' fam tagIx blkX multX ptX (ht.2.1 (isSortT_even ρ))).trans
      (famT_of_inSupp ρ P gg σ' fam tagIx blkX multX ptX (ht'.2.1 (isSortT_even ρ))).symm
  have hl : (CoreT _ t).1 = (CoreT _ t').1 := ht.2.2.trans ht'.2.2.symm
  have k : ∀ u u' : TotW PΦ (.letter (someL σ' (ρ.letter .even))), u.1 = u'.1 → fam _ _ _ u.2 = fam _ _ _ u'.2 →
      rowI _ _ _ u.2 = rowI _ _ _ u'.2 → colI _ _ _ u.2 = colI _ _ _ u'.2 → u = u' := by
    rintro ⟨ab, c⟩ ⟨ab', c'⟩ hab h1 h4 h5
    obtain rfl : ab = ab' := hab
    obtain rfl := hinjA ab.1 ab.2 c c' h1 h4 h5
    rfl
  have key : t'' = t' := (totEquiv PΦ (someL σ') _).symm.injective
    (k _ _ ((congrArg Prod.fst hc'').trans hl) ((congrArg (fun p => p.2.1) hc'').trans hf) hr'' hq'')
  rw [← key, hc'']

/-- **The row strand of a typed `X` on the sets of the ports** is its index of the row slot beside the left label and
the row block of the tag. -/
theorem portSet_tupT_rowX (blkXv : Bool → Fin d → Blk × Blk)
    (hptXblk : ∀ b v s, InSupp (ptX (ρ.letter (.odd b)) v) s → (CoreT _ s).2.2.1 = blkXv b v) (b : Bool)
    (h : ActsT ρ (ρ.letter (.odd b))) (len : ℕ) (vs : ℕ → Fin d)
    (Ls : ℕ → J₀ × J₀) (m : ℕ) (t : Fin (pdim PΦ (someL σ') (ρ.letter (.odd b))))
    (ht : PortSet ρ PΦ σ' GPt len vs Ls m (ρ.letter (.odd b)) t) (j : Fin (sOf ρ (ρ.letter (.odd b))))
    (hj : j.val = 0) :
    tupT PΦ (someL σ') (sOf ρ) MTup _ t j = encE ((Ls m).1, (blkXv b (vs m)).1, (CutRow _ h).idx t) := by
  rw [tupT_cutX_row ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA b t j hj,
    portSet_blk_X ρ P gg σ' fam tagIx blkX multX ptX blkXv hptXblk b len vs Ls m t ht]
  exact congrArg (fun l => encE (l, _, _)) (congrArg Prod.fst ht.2.2)

/-- **The column strand of a typed `X` on the sets of the ports** is its index of the column slot beside the right
label and the column block of the tag. -/
theorem portSet_tupT_colX (blkXv : Bool → Fin d → Blk × Blk)
    (hptXblk : ∀ b v s, InSupp (ptX (ρ.letter (.odd b)) v) s → (CoreT _ s).2.2.1 = blkXv b v) (b : Bool)
    (h : ActsT ρ (ρ.letter (.odd b))) (len : ℕ) (vs : ℕ → Fin d)
    (Ls : ℕ → J₀ × J₀) (m : ℕ) (t : Fin (pdim PΦ (someL σ') (ρ.letter (.odd b))))
    (ht : PortSet ρ PΦ σ' GPt len vs Ls m (ρ.letter (.odd b)) t) (j : Fin (sOf ρ (ρ.letter (.odd b))))
    (hj : j.val = 3) :
    tupT PΦ (someL σ') (sOf ρ) MTup _ t j = encE ((Ls m).2, (blkXv b (vs m)).2, (CutCol _ h).idx t) := by
  rw [tupT_cutX_col ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA b t j hj,
    portSet_blk_X ρ P gg σ' fam tagIx blkX multX ptX blkXv hptXblk b len vs Ls m t ht]
  exact congrArg (fun l => encE (l, _, _)) (congrArg Prod.snd ht.2.2)

/-- **The first strand of `A` on the sets of the ports** is its index of the row slot beside the left label and the
tag. -/
theorem portSet_tupT_rowA (h : ActsT ρ (ρ.letter .even)) (len : ℕ) (vs : ℕ → Fin d) (Ls : ℕ → J₀ × J₀) (m : ℕ)
    (t : Fin (pdim PΦ (someL σ') (ρ.letter .even))) (ht : PortSet ρ PΦ σ' GPt len vs Ls m (ρ.letter .even) t)
    (j : Fin (sOf ρ (ρ.letter .even))) (hj : j.val = 0) :
    tupT PΦ (someL σ') (sOf ρ) MTup _ t j =
      encA (ρ.letter .even) ((Ls m).1, tagIx (ρ.letter .even) (vs m), (CutRow _ h).idx t) := by
  rw [tupT_cutA_zero ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA t j hj,
    famT_of_inSupp ρ P gg σ' fam tagIx blkX multX ptX (ht.2.1 (isSortT_even ρ))]
  exact congrArg (fun l => encA _ (l, _, _)) (congrArg Prod.fst ht.2.2)

/-- **The second strand of `A` on the sets of the ports** is its index of the column slot beside the right label and
the partner tag. -/
theorem portSet_tupT_colA (h : ActsT ρ (ρ.letter .even)) (len : ℕ) (vs : ℕ → Fin d) (Ls : ℕ → J₀ × J₀) (m : ℕ)
    (t : Fin (pdim PΦ (someL σ') (ρ.letter .even))) (ht : PortSet ρ PΦ σ' GPt len vs Ls m (ρ.letter .even) t)
    (j : Fin (sOf ρ (ρ.letter .even))) (hj : j.val ≠ 0) :
    tupT PΦ (someL σ') (sOf ρ) MTup _ t j =
      encA (ρ.letter .even) ((Ls m).2, ιA _ (tagIx (ρ.letter .even) (vs m)), (CutCol _ h).idx t) := by
  rw [tupT_cutA_one ρ P gg σ' fam mult enc rowI colI blkX multX encA encE encX ιA t j hj,
    famT_of_inSupp ρ P gg σ' fam tagIx blkX multX ptX (ht.2.1 (isSortT_even ρ))]
  exact congrArg (fun l => encA _ (l, _, _)) (congrArg Prod.snd ht.2.2)

/-- The row and the column strands at a fixed label and block are injective images of the indices. -/
theorem encE_label_injective (l : J₀) (j : Blk) : Function.Injective fun r : Fin B => encE (l, j, r) :=
  fun _ _ h => congrArg (fun p : CutXSlot J₀ Blk B => p.2.2) (encE.injective h)

/-- The strands of `A` at a fixed label and tag are injective images of the indices. -/
theorem encA_label_injective (x : Fin T.letters) (l : J₀) (g : Gy (someL σ' x)) :
    Function.Injective fun r : Fin B => encA x (l, g, r) :=
  fun _ _ h => congrArg (fun p : J₀ × Gy (someL σ' x) × Fin B => p.2.2) ((encA x).injective h)

end Cut

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
