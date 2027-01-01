module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.MatrixUnitKeys
public import SymPlGH.Evaluation.Ordinary.Record.Strands.MatrixUnitWords
public import SymPlGH.Evaluation.Ordinary.Record.Strands.CopyKeys
public import SymPlGH.Evaluation.Ordinary.Record.Strands.OddKeys
public import SymPlGH.Evaluation.Ordinary.Record.Strands.UnitEntries

/-!
# Keyed blocks of the roles from the moves of their matrix indices

See Section 17 and Lemma 17.27.

A block between words whose letters carry index slots, keeping the units of the slots that its letters route
(`OpCommute` from the input to the output, `OpBalancedOut` across two outputs, `OpPairedIn` across two inputs), has
index moves (`IndexMoves`) along the letters of its layout when its nonzero entries have their coordinates in sets
(`WordIn`) on which a slot is live and fixes the strand it sits on (`IdxStrand`) and the tuple fixes the coordinate
(`TupInj`), and when moving a slot keeps the other strands. Its nonzero entries are then keyed at the carrier
(`keyedBy_of_moves_inj`): for the copy (`copy_keyedM`), the carrier is its row letter, the column letter moves the
columns of the input and of the second output, the cup letter the column of the first output with the row of the second;
for a split, a cup and a cap of odd letters (`split_keyedM`, `cup_keyedM`, `cap_keyedM`) the carrier is the letter of
the multiplicity strands, the unit strands of the odd letters being constant.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators

section Sets

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {n : ℕ} {σ : Fin n → L}

/-- **The coordinates of a word in sets given by position.** -/
def WordIn (Q : ℕ → ∀ x : Fin n, Fin (pdim Φ σ x) → Prop) : ∀ w : List (Fin n), WordIdx (pdim Φ σ) w → Prop
  | [], _ => True
  | x :: w, o => Q 0 x o.1 ∧ WordIn (fun m => Q (m + 1)) w o.2

variable {G : Type} {k : ℕ} {s : Fin n → ℕ} (tup : ∀ x (l l' : J₀), Φ.Idx (.letter (σ x)) l l' → Fin (s x) → Fin k)
  {Blk : Type} {B : ℕ}

/-- **A slot fixes a strand on a set of coordinates**: the coordinates of the set are live for the slot, and two of them
with one index of the slot have one index on the strand. -/
structure IdxStrand (x : Fin n) (S : IdxShift (Fin (pdim Φ σ x)) Blk B) (j : Fin (s x))
    (Q : Fin (pdim Φ σ x) → Prop) : Prop where
  live : ∀ t, Q t → S.live t = true
  strand : ∀ t t', Q t → Q t' → S.idx t = S.idx t' → tupT Φ σ s tup x t j = tupT Φ σ s tup x t' j

/-- **A slot keeps the strands off its own**: moving its index keeps the index of every other strand. -/
def SlotKeeps (x : Fin n) (S : IdxShift (Fin (pdim Φ σ x)) Blk B) (j : Fin (s x)) : Prop :=
  ∀ t r (j' : Fin (s x)), j' ≠ j → tupT Φ σ s tup x (S.set t r) j' = tupT Φ σ s tup x t j'

/-- **The tuple fixes the coordinate on a set.** -/
def TupInj (x : Fin n) (Q : Fin (pdim Φ σ x) → Prop) : Prop :=
  ∀ t t', Q t → Q t' → tupT Φ σ s tup x t = tupT Φ σ s tup x t' → t = t'

end Sets

section Roles

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {n : ℕ} {σ : Fin n → L}
  {G : Type} [DecidableEq G] {k sd : ℕ} [NeZero k] [NeZero sd] (crd : G × Fin k ↪ Fin sd)
  {s : Fin n → ℕ} {gr : ∀ x (l l' : J₀), Φ.Idx (.letter (σ x)) l l' → G}
  {tup : ∀ x (l l' : J₀), Φ.Idx (.letter (σ x)) l l' → Fin (s x) → Fin k}
  {Blk : Type} [DecidableEq Blk] {B : ℕ} {Acts : Fin n → Prop} [DecidablePred Acts]
  (Srow Scol : ∀ x, Acts x → IdxShift (Fin (pdim Φ σ x)) Blk B)

omit [NeZero k] in
/-- The strand coordinates of a coordinate of a word of one letter with two strands. -/
theorem toListS_one_two (a : Fin n) (hs : s a = 2) (o : WordIdx (pdim Φ σ) [a]) :
    toListS s [a] (tupCoords Φ σ crd s gr tup [a] o) =
      [crd (grT Φ σ gr a o.1, tupT Φ σ s tup a o.1 ⟨0, by omega⟩),
        crd (grT Φ σ gr a o.1, tupT Φ σ s tup a o.1 ⟨1, by omega⟩)] := by
  rw [toListS_tupCoords_cons, toListS_tupCoords_nil, List.append_nil, ofFn_of_eq_two hs]

omit [NeZero k] in
/-- The strand coordinates of a coordinate of a word of two letters with two strands each. -/
theorem toListS_two_two (a b : Fin n) (ha : s a = 2) (hb : s b = 2) (o : WordIdx (pdim Φ σ) [a, b]) :
    toListS s [a, b] (tupCoords Φ σ crd s gr tup [a, b] o) =
      [crd (grT Φ σ gr a o.1, tupT Φ σ s tup a o.1 ⟨0, by omega⟩),
        crd (grT Φ σ gr a o.1, tupT Φ σ s tup a o.1 ⟨1, by omega⟩),
        crd (grT Φ σ gr b o.2.1, tupT Φ σ s tup b o.2.1 ⟨0, by omega⟩),
        crd (grT Φ σ gr b o.2.1, tupT Φ σ s tup b o.2.1 ⟨1, by omega⟩)] := by
  rw [toListS_tupCoords_cons, toListS_tupCoords_cons, toListS_tupCoords_nil, List.append_nil, ofFn_of_eq_two ha,
    ofFn_of_eq_two hb]
  rfl

/-- The positions of the letters of a copy at coordinates of `A`: the row letter on the rows of the first output and
of the input, the column letter on the columns of the second output and of the input, the cup letter on the row of the
second output and the column of the first. -/
theorem copyPos_coords (a : Fin n) (hs : s a = 2) (o : WordIdx (pdim Φ σ) [a, a]) (i : WordIdx (pdim Φ σ) [a])
    (j : Fin 3) :
    copyPos crd j (toListS s [a, a] (tupCoords Φ σ crd s gr tup [a, a] o))
        (toListS s [a] (tupCoords Φ σ crd s gr tup [a] i)) =
      ![(tupT Φ σ s tup a o.1 ⟨0, by omega⟩, tupT Φ σ s tup a i.1 ⟨0, by omega⟩),
        (tupT Φ σ s tup a o.2.1 ⟨1, by omega⟩, tupT Φ σ s tup a i.1 ⟨1, by omega⟩),
        (tupT Φ σ s tup a o.2.1 ⟨0, by omega⟩, tupT Φ σ s tup a o.1 ⟨1, by omega⟩)] j := by
  rw [toListS_two_two crd a a hs hs, toListS_one_two crd a hs]
  fin_cases j <;> simp [copyPos, crdAt, crdIdx_crd]

/-- **The nonzero entries of a copy are keyed at its row letter** (Lemma 17.19): when the units of the column slot of
`A` at the second output and at the input commute with the block (`hC`), the column units at the first output and the
row units at the second act alike on it (`hU`), the nonzero entries have their coordinates in sets (`hnz`) on which
the slots fix their strands (`hbR`, `hbC`) and the tuples fix the coordinates (`hinjQ`) at every position, and the
slots keep the other strand (`hkR`, `hkC`). -/
theorem copy_keyedM (a : Fin n) (hA : Acts a) (hs : s a = 2) {wo wi : List (Fin n)} (hwo : wo = [a, a])
    (hwi : wi = [a]) (K : Matrix (WordIdx (pdim Φ σ) wo) (WordIdx (pdim Φ σ) wi) ℂ)
    (hC : ∀ i r r', posOp wo (PosFam.single 1 (letterOps Acts Scol i r r')) * K =
      K * posOp wi (PosFam.single 0 (letterOps Acts Scol i r r')))
    (hU : ∀ i r r', posOp wo (PosFam.single 0 (letterOps Acts Scol i r' r)) * K =
      posOp wo (PosFam.single 1 (letterOps Acts Srow i r r')) * K)
    (Qo Qi : ℕ → ∀ x : Fin n, Fin (pdim Φ σ x) → Prop)
    (hnz : ∀ o i, K o i ≠ 0 → WordIn Qo wo o ∧ WordIn Qi wi i)
    (hkR : SlotKeeps tup a (Srow a hA) ⟨0, by omega⟩) (hkC : SlotKeeps tup a (Scol a hA) ⟨1, by omega⟩)
    (hbR : ∀ m, IdxStrand tup a (Srow a hA) ⟨0, by omega⟩ (Qo m a))
    (hbC : ∀ m, IdxStrand tup a (Scol a hA) ⟨1, by omega⟩ (Qo m a) ∧
      IdxStrand tup a (Scol a hA) ⟨1, by omega⟩ (Qi m a))
    (hinjQ : ∀ m, TupInj tup a (Qo m a) ∧ TupInj tup a (Qi m a)) :
    KeyedBy (· = 0) (copyPos crd) (fun o i => K o i)
      (fun o => toListS s wo (tupCoords Φ σ crd s gr tup wo o))
      (fun i => toListS s wi (tupCoords Φ σ crd s gr tup wi i)) := by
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
  have hInd : IdxShift.Indep SC0 SR1 := wordShift_indep_ne Acts Scol Srow [a, a] 0 1 h0 h1 hA hA (by decide)
  have j0 : (0 : ℕ) < s a := by omega
  have j1 : (1 : ℕ) < s a := by omega
  have hfin : ∀ j : Fin (s a), j = ⟨0, j0⟩ ∨ j = ⟨1, j1⟩ := fun j => by
    rcases (by omega : j.val = 0 ∨ j.val = 1) with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  let ix : Fin 3 → WordIdx (pdim Φ σ) [a, a] × WordIdx (pdim Φ σ) [a] → Fin B :=
    ![fun e => SI0.idx e.2, fun e => SI0.idx e.2, fun e => SR1.idx e.1]
  let mv : Fin 3 → WordIdx (pdim Φ σ) [a, a] × WordIdx (pdim Φ σ) [a] → Fin B →
      WordIdx (pdim Φ σ) [a, a] × WordIdx (pdim Φ σ) [a] :=
    ![fun e _ => e, fun e r => (SO1.set e.1 r, SI0.set e.2 r), fun e r => (SC0.set (SR1.set e.1 r) r, e.2)]
  have hlv : ∀ e : WordIdx (pdim Φ σ) [a, a] × WordIdx (pdim Φ σ) [a], K e.1 e.2 ≠ 0 →
      SO1.live e.1 = true ∧ SI0.live e.2 = true ∧ SC0.live e.1 = true ∧ SR1.live e.1 = true := fun e he => by
    obtain ⟨⟨hq₁, hq₂, -⟩, hqi, -⟩ := hnz _ _ he
    exact ⟨(hbC 1).1.live _ hq₂, (hbC 0).2.live _ hqi, (hbC 0).1.live _ hq₁, (hbR 1).live _ hq₂⟩
  have hval : ∀ (j : Fin 3) e r, j ≠ 0 → K e.1 e.2 ≠ 0 → K (mv j e r).1 (mv j e r).2 = K e.1 e.2 := by
    intro j e r hj he
    fin_cases j
    · exact absurd rfl hj
    · obtain ⟨hb, hx⟩ := hCom.support he (hlv e he).1
      exact hCom.shift hb hx r (hlv e he).1 (hlv e he).2.1
    · obtain ⟨hb, hx⟩ := hBal.support he (hlv e he).2.2.1
      exact hBal.shift hInd hb hx r (hlv e he).2.2.1 (hlv e he).2.2.2
  refine keyedBy_of_moves_inj (mov := fun j => j ≠ 0) (ix := ix) (mv := mv) ⟨by simp, fun j e r hj he => ?_,
    hval, fun j e r hj he => ?_, fun j j' e r hj hj' => ?_, fun j e e' hj he he' hix => ?_,
    fun j e e' hj hj0 _ _ => absurd hj0 hj⟩ ?_
  · rw [hval j e r hj he]
    exact he
  · fin_cases j
    · exact absurd rfl hj
    · exact SI0.idx_set e.2 r (hlv e he).2.1
    · show SR1.idx (SC0.set (SR1.set e.1 r) r) = r
      rw [hInd.idx_set', SR1.idx_set _ _ (hlv e he).2.2.2]
  · obtain ⟨⟨t₁, t₂, u⟩, ⟨t, u'⟩⟩ := e
    rw [copyPos_coords crd a hs, copyPos_coords crd a hs]
    fin_cases j <;> fin_cases j'
    · exact absurd rfl hj
    · exact absurd rfl hj
    · exact absurd rfl hj
    · exact Prod.ext rfl (hkC t r _ (by simp))
    · exact absurd rfl hj'
    · exact Prod.ext (hkC t₂ r _ (by simp)) rfl
    · exact Prod.ext (hkC t₁ r _ (by simp)) rfl
    · exact Prod.ext (hkR t₂ r _ (by simp)) rfl
    · exact absurd rfl hj'
  · obtain ⟨⟨t₁, t₂, u⟩, ⟨t, u'⟩⟩ := e
    obtain ⟨⟨t₁', t₂', v⟩, ⟨t', v'⟩⟩ := e'
    obtain ⟨⟨hq₁, hq₂, -⟩, hqi, -⟩ := hnz _ _ he
    obtain ⟨⟨hq₁', hq₂', -⟩, hqi', -⟩ := hnz _ _ he'
    rw [copyPos_coords crd a hs, copyPos_coords crd a hs]
    fin_cases j
    · exact absurd rfl hj
    · have hc := (hCom.support he ((hbC 1).1.live _ hq₂)).2
      have hc' := (hCom.support he' ((hbC 1).1.live _ hq₂')).2
      have hx : (Scol a hA).idx t = (Scol a hA).idx t' := hix
      exact Prod.ext ((hbC 1).1.strand t₂ t₂' hq₂ hq₂' ((hc.trans hx).trans hc'.symm))
        ((hbC 0).2.strand t t' hqi hqi' hx)
    · have hb := (hBal.support he ((hbC 0).1.live _ hq₁)).2
      have hb' := (hBal.support he' ((hbC 0).1.live _ hq₁')).2
      have hx : (Srow a hA).idx t₂ = (Srow a hA).idx t₂' := hix
      exact Prod.ext ((hbR 1).strand t₂ t₂' hq₂ hq₂' hx)
        ((hbC 0).1.strand t₁ t₁' hq₁ hq₁' ((hb.trans hx).trans hb'.symm))
  · rintro ⟨t₁, t₂, u⟩ ⟨t, u'⟩ ⟨t₁', t₂', v⟩ ⟨t', v'⟩ he he' hp
    obtain ⟨⟨hq₁, hq₂, -⟩, hqi, -⟩ := hnz _ _ he
    obtain ⟨⟨hq₁', hq₂', -⟩, hqi', -⟩ := hnz _ _ he'
    have e0 := hp 0
    have e1 := hp 1
    have e2 := hp 2
    rw [copyPos_coords crd a hs, copyPos_coords crd a hs] at e0 e1 e2
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Prod.mk.injEq] at e0 e1 e2
    have k₁ : tupT Φ σ s tup a t₁ = tupT Φ σ s tup a t₁' := funext fun j => by
      rcases hfin j with rfl | rfl
      · exact e0.1
      · exact e2.2
    have k₂ : tupT Φ σ s tup a t₂ = tupT Φ σ s tup a t₂' := funext fun j => by
      rcases hfin j with rfl | rfl
      · exact e2.1
      · exact e1.1
    have k : tupT Φ σ s tup a t = tupT Φ σ s tup a t' := funext fun j => by
      rcases hfin j with rfl | rfl
      · exact e0.2
      · exact e1.2
    obtain rfl := (hinjQ 0).1 t₁ t₁' hq₁ hq₁' k₁
    obtain rfl := (hinjQ 1).1 t₂ t₂' hq₂ hq₂' k₂
    obtain rfl := (hinjQ 0).2 t t' hqi hqi' k
    exact ⟨rfl, rfl⟩

omit [NeZero k] in
/-- The strand coordinates of a coordinate of a word of one letter with four strands. -/
theorem toListS_one_four (x : Fin n) (hs : s x = 4) (o : WordIdx (pdim Φ σ) [x]) :
    toListS s [x] (tupCoords Φ σ crd s gr tup [x] o) =
      [crd (grT Φ σ gr x o.1, tupT Φ σ s tup x o.1 ⟨0, by omega⟩),
        crd (grT Φ σ gr x o.1, tupT Φ σ s tup x o.1 ⟨1, by omega⟩),
        crd (grT Φ σ gr x o.1, tupT Φ σ s tup x o.1 ⟨2, by omega⟩),
        crd (grT Φ σ gr x o.1, tupT Φ σ s tup x o.1 ⟨3, by omega⟩)] := by
  rw [toListS_tupCoords_cons, toListS_tupCoords_nil, List.append_nil, ofFn_of_eq_four hs]

omit [NeZero k] in
/-- The strand coordinates of a coordinate of a word of a letter with four strands and a letter with two. -/
theorem toListS_four_two (x a : Fin n) (hsx : s x = 4) (hsa : s a = 2) (o : WordIdx (pdim Φ σ) [x, a]) :
    toListS s [x, a] (tupCoords Φ σ crd s gr tup [x, a] o) =
      [crd (grT Φ σ gr x o.1, tupT Φ σ s tup x o.1 ⟨0, by omega⟩),
        crd (grT Φ σ gr x o.1, tupT Φ σ s tup x o.1 ⟨1, by omega⟩),
        crd (grT Φ σ gr x o.1, tupT Φ σ s tup x o.1 ⟨2, by omega⟩),
        crd (grT Φ σ gr x o.1, tupT Φ σ s tup x o.1 ⟨3, by omega⟩),
        crd (grT Φ σ gr a o.2.1, tupT Φ σ s tup a o.2.1 ⟨0, by omega⟩),
        crd (grT Φ σ gr a o.2.1, tupT Φ σ s tup a o.2.1 ⟨1, by omega⟩)] := by
  rw [toListS_tupCoords_cons, toListS_tupCoords_cons, toListS_tupCoords_nil, List.append_nil,
    ofFn_of_eq_four hsx, ofFn_of_eq_two hsa]
  rfl

omit [NeZero k] in
/-- The strand coordinates of a coordinate of a word of two letters with four strands each. -/
theorem toListS_four_four (x y : Fin n) (hsx : s x = 4) (hsy : s y = 4) (o : WordIdx (pdim Φ σ) [x, y]) :
    toListS s [x, y] (tupCoords Φ σ crd s gr tup [x, y] o) =
      [crd (grT Φ σ gr x o.1, tupT Φ σ s tup x o.1 ⟨0, by omega⟩),
        crd (grT Φ σ gr x o.1, tupT Φ σ s tup x o.1 ⟨1, by omega⟩),
        crd (grT Φ σ gr x o.1, tupT Φ σ s tup x o.1 ⟨2, by omega⟩),
        crd (grT Φ σ gr x o.1, tupT Φ σ s tup x o.1 ⟨3, by omega⟩),
        crd (grT Φ σ gr y o.2.1, tupT Φ σ s tup y o.2.1 ⟨0, by omega⟩),
        crd (grT Φ σ gr y o.2.1, tupT Φ σ s tup y o.2.1 ⟨1, by omega⟩),
        crd (grT Φ σ gr y o.2.1, tupT Φ σ s tup y o.2.1 ⟨2, by omega⟩),
        crd (grT Φ σ gr y o.2.1, tupT Φ σ s tup y o.2.1 ⟨3, by omega⟩)] := by
  rw [toListS_tupCoords_cons, toListS_tupCoords_cons, toListS_tupCoords_nil, List.append_nil,
    ofFn_of_eq_four hsx, ofFn_of_eq_four hsy]
  rfl

/-- The positions of the letters of a split at coordinates: the row letter on the rows of the odd letters, the inner
letters on their inner strands, the column letter on the column of `A` and of the input, the cup letter on the row of
`A` and the column of the output odd letter. -/
theorem splitPos_coords (x a : Fin n) (hsx : s x = 4) (hsa : s a = 2) (o : WordIdx (pdim Φ σ) [x, a])
    (i : WordIdx (pdim Φ σ) [x]) (j : Fin 5) :
    splitPos crd j (toListS s [x, a] (tupCoords Φ σ crd s gr tup [x, a] o))
        (toListS s [x] (tupCoords Φ σ crd s gr tup [x] i)) =
      ![(tupT Φ σ s tup x o.1 ⟨0, by omega⟩, tupT Φ σ s tup x i.1 ⟨0, by omega⟩),
        (tupT Φ σ s tup x o.1 ⟨1, by omega⟩, tupT Φ σ s tup x i.1 ⟨1, by omega⟩),
        (tupT Φ σ s tup x o.1 ⟨2, by omega⟩, tupT Φ σ s tup x i.1 ⟨2, by omega⟩),
        (tupT Φ σ s tup a o.2.1 ⟨1, by omega⟩, tupT Φ σ s tup x i.1 ⟨3, by omega⟩),
        (tupT Φ σ s tup a o.2.1 ⟨0, by omega⟩, tupT Φ σ s tup x o.1 ⟨3, by omega⟩)] j := by
  rw [toListS_four_two crd x a hsx hsa, toListS_one_four crd x hsx]
  fin_cases j <;> simp [splitPos, crdAt, crdIdx_crd]

/-- **The nonzero entries of a split are keyed at the letter of its multiplicity strands** (Section 17; `b` the
orientation, the multiplicity strand of the odd letter the second or the third, the unit strand the other): when the
row units at the output and the input odd letter commute with the block (`hR`), the column units of `A` and of the
input commute with it (`hC`), the column units of the output odd letter and the row units of `A` act alike on it
(`hU`), the nonzero entries have their coordinates in sets (`hnz`) on which the slots fix their strands and the tuples
fix the coordinates, the slots keep the other strands, and the unit strand is constant (`hunit`). -/
theorem split_keyedM (b : Bool) (x a : Fin n) (hX : Acts x) (hA : Acts a) (hsx : s x = 4) (hsa : s a = 2)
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
    (hkRx : SlotKeeps tup x (Srow x hX) ⟨0, by omega⟩) (hkCx : SlotKeeps tup x (Scol x hX) ⟨3, by omega⟩)
    (hkRa : SlotKeeps tup a (Srow a hA) ⟨0, by omega⟩) (hkCa : SlotKeeps tup a (Scol a hA) ⟨1, by omega⟩)
    (hunit : ∀ t t', tupT Φ σ s tup x t ⟨if b then 1 else 2, by split <;> omega⟩ =
      tupT Φ σ s tup x t' ⟨if b then 1 else 2, by split <;> omega⟩)
    (hbRx : ∀ m, IdxStrand tup x (Srow x hX) ⟨0, by omega⟩ (Qo m x) ∧
      IdxStrand tup x (Srow x hX) ⟨0, by omega⟩ (Qi m x))
    (hbCx : ∀ m, IdxStrand tup x (Scol x hX) ⟨3, by omega⟩ (Qo m x) ∧
      IdxStrand tup x (Scol x hX) ⟨3, by omega⟩ (Qi m x))
    (hbRa : ∀ m, IdxStrand tup a (Srow a hA) ⟨0, by omega⟩ (Qo m a))
    (hbCa : ∀ m, IdxStrand tup a (Scol a hA) ⟨1, by omega⟩ (Qo m a))
    (hinjx : ∀ m, TupInj tup x (Qo m x) ∧ TupInj tup x (Qi m x)) (hinja : ∀ m, TupInj tup a (Qo m a)) :
    KeyedBy (· = if b then 2 else 1) (splitPos crd) (fun o i => K o i)
      (fun o => toListS s wo (tupCoords Φ σ crd s gr tup wo o))
      (fun i => toListS s wi (tupCoords Φ σ crd s gr tup wi i)) := by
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
  have hInd : IdxShift.Indep SC0 SR1 := wordShift_indep_ne Acts Scol Srow [x, a] 0 1 h0 h1 hX hA (by decide)
  have hfin4 : ∀ j : Fin (s x), j = ⟨0, by omega⟩ ∨ j = ⟨1, by omega⟩ ∨ j = ⟨2, by omega⟩ ∨ j = ⟨3, by omega⟩ :=
    fun j => by
      rcases (by omega : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3) with h | h | h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
      · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))
  have hfin2 : ∀ j : Fin (s a), j = ⟨0, by omega⟩ ∨ j = ⟨1, by omega⟩ := fun j => by
    rcases (by omega : j.val = 0 ∨ j.val = 1) with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  let ix : Fin 5 → WordIdx (pdim Φ σ) [x, a] × WordIdx (pdim Φ σ) [x] → Fin B :=
    ![fun e => SRi.idx e.2, fun e => SRi.idx e.2, fun e => SRi.idx e.2, fun e => SCi.idx e.2, fun e => SR1.idx e.1]
  let mv : Fin 5 → WordIdx (pdim Φ σ) [x, a] × WordIdx (pdim Φ σ) [x] → Fin B →
      WordIdx (pdim Φ σ) [x, a] × WordIdx (pdim Φ σ) [x] :=
    ![fun e r => (SR0.set e.1 r, SRi.set e.2 r), fun e _ => e, fun e _ => e,
      fun e r => (SC1.set e.1 r, SCi.set e.2 r), fun e r => (SC0.set (SR1.set e.1 r) r, e.2)]
  have hlv : ∀ e : WordIdx (pdim Φ σ) [x, a] × WordIdx (pdim Φ σ) [x], K e.1 e.2 ≠ 0 →
      SR0.live e.1 = true ∧ SRi.live e.2 = true ∧ SC1.live e.1 = true ∧ SCi.live e.2 = true ∧ SC0.live e.1 = true ∧
        SR1.live e.1 = true := fun e he => by
    obtain ⟨⟨hq₁, hq₂, -⟩, hqi, -⟩ := hnz _ _ he
    exact ⟨(hbRx 0).1.live _ hq₁, (hbRx 0).2.live _ hqi, (hbCa 1).live _ hq₂, (hbCx 0).2.live _ hqi,
      (hbCx 0).1.live _ hq₁, (hbRa 1).live _ hq₂⟩
  have hval : ∀ (j : Fin 5) e r, (j = 0 ∨ j = 3 ∨ j = 4) → K e.1 e.2 ≠ 0 →
      K (mv j e r).1 (mv j e r).2 = K e.1 e.2 := by
    intro j e r hj he
    rcases hj with rfl | rfl | rfl
    · obtain ⟨hb, hx⟩ := hRc.support he (hlv e he).1
      exact hRc.shift hb hx r (hlv e he).1 (hlv e he).2.1
    · obtain ⟨hb, hx⟩ := hCc.support he (hlv e he).2.2.1
      exact hCc.shift hb hx r (hlv e he).2.2.1 (hlv e he).2.2.2.1
    · obtain ⟨hb, hx⟩ := hUb.support he (hlv e he).2.2.2.2.1
      exact hUb.shift hInd hb hx r (hlv e he).2.2.2.2.1 (hlv e he).2.2.2.2.2
  refine keyedBy_of_moves_inj (mov := fun j => j = 0 ∨ j = 3 ∨ j = 4) (ix := ix) (mv := mv)
    ⟨by cases b <;> simp, fun j e r hj he => ?_, hval, fun j e r hj he => ?_, fun j j' e r hj hj' => ?_,
      fun j e e' hj he he' hix => ?_, fun j e e' hj hjc he he' => ?_⟩ ?_
  · rw [hval j e r hj he]
    exact he
  · rcases hj with rfl | rfl | rfl
    · exact SRi.idx_set e.2 r (hlv e he).2.1
    · exact SCi.idx_set e.2 r (hlv e he).2.2.2.1
    · show SR1.idx (SC0.set (SR1.set e.1 r) r) = r
      rw [hInd.idx_set', SR1.idx_set _ _ (hlv e he).2.2.2.2.2]
  · obtain ⟨⟨t₁, t₂, u⟩, ⟨t, u'⟩⟩ := e
    rw [splitPos_coords crd x a hsx hsa, splitPos_coords crd x a hsx hsa]
    rcases hj with rfl | rfl | rfl <;> fin_cases j'
    all_goals first
      | exact absurd rfl hj'
      | exact Prod.ext (hkRx t₁ r _ (by simp)) (hkRx t r _ (by simp))
      | exact Prod.ext rfl (hkRx t r _ (by simp))
      | exact Prod.ext rfl (hkRx t₁ r _ (by simp))
      | exact Prod.ext rfl (hkCx t r _ (by simp))
      | exact Prod.ext (hkCa t₂ r _ (by simp)) rfl
      | exact Prod.ext (hkCx t₁ r _ (by simp)) rfl
      | exact Prod.ext (hkRa t₂ r _ (by simp)) rfl
  · obtain ⟨⟨t₁, t₂, u⟩, ⟨t, u'⟩⟩ := e
    obtain ⟨⟨t₁', t₂', v⟩, ⟨t', v'⟩⟩ := e'
    obtain ⟨⟨hq₁, hq₂, -⟩, hqi, -⟩ := hnz _ _ he
    obtain ⟨⟨hq₁', hq₂', -⟩, hqi', -⟩ := hnz _ _ he'
    rw [splitPos_coords crd x a hsx hsa, splitPos_coords crd x a hsx hsa]
    rcases hj with rfl | rfl | rfl
    · have hc := (hRc.support he ((hbRx 0).1.live _ hq₁)).2
      have hc' := (hRc.support he' ((hbRx 0).1.live _ hq₁')).2
      have hx : (Srow x hX).idx t = (Srow x hX).idx t' := hix
      exact Prod.ext ((hbRx 0).1.strand t₁ t₁' hq₁ hq₁' ((hc.trans hx).trans hc'.symm))
        ((hbRx 0).2.strand t t' hqi hqi' hx)
    · have hc := (hCc.support he ((hbCa 1).live _ hq₂)).2
      have hc' := (hCc.support he' ((hbCa 1).live _ hq₂')).2
      have hx : (Scol x hX).idx t = (Scol x hX).idx t' := hix
      exact Prod.ext ((hbCa 1).strand t₂ t₂' hq₂ hq₂' ((hc.trans hx).trans hc'.symm))
        ((hbCx 0).2.strand t t' hqi hqi' hx)
    · have hb := (hUb.support he ((hbCx 0).1.live _ hq₁)).2
      have hb' := (hUb.support he' ((hbCx 0).1.live _ hq₁')).2
      have hx : (Srow a hA).idx t₂ = (Srow a hA).idx t₂' := hix
      exact Prod.ext ((hbRa 1).strand t₂ t₂' hq₂ hq₂' hx)
        ((hbCx 0).1.strand t₁ t₁' hq₁ hq₁' ((hb.trans hx).trans hb'.symm))
  · obtain ⟨⟨t₁, t₂, u⟩, ⟨t, u'⟩⟩ := e
    obtain ⟨⟨t₁', t₂', v⟩, ⟨t', v'⟩⟩ := e'
    rw [splitPos_coords crd x a hsx hsa, splitPos_coords crd x a hsx hsa]
    fin_cases j
    · exact absurd (Or.inl rfl) hj
    · cases b
      · exact absurd rfl hjc
      · exact Prod.ext (hunit t₁ t₁') (hunit t t')
    · cases b
      · exact Prod.ext (hunit t₁ t₁') (hunit t t')
      · exact absurd rfl hjc
    · exact absurd (Or.inr (Or.inl rfl)) hj
    · exact absurd (Or.inr (Or.inr rfl)) hj
  · rintro ⟨t₁, t₂, u⟩ ⟨t, u'⟩ ⟨t₁', t₂', v⟩ ⟨t', v'⟩ he he' hp
    obtain ⟨⟨hq₁, hq₂, -⟩, hqi, -⟩ := hnz _ _ he
    obtain ⟨⟨hq₁', hq₂', -⟩, hqi', -⟩ := hnz _ _ he'
    have e0 := hp 0
    have e1 := hp 1
    have e2 := hp 2
    have e3 := hp 3
    have e4 := hp 4
    rw [splitPos_coords crd x a hsx hsa, splitPos_coords crd x a hsx hsa] at e0 e1 e2 e3 e4
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Prod.mk.injEq] at e0 e1 e2 e3 e4
    have k₁ : tupT Φ σ s tup x t₁ = tupT Φ σ s tup x t₁' := funext fun j => by
      rcases hfin4 j with rfl | rfl | rfl | rfl
      · exact e0.1
      · exact e1.1
      · exact e2.1
      · exact e4.2
    have k₂ : tupT Φ σ s tup a t₂ = tupT Φ σ s tup a t₂' := funext fun j => by
      rcases hfin2 j with rfl | rfl
      · exact e4.1
      · exact e3.1
    have k : tupT Φ σ s tup x t = tupT Φ σ s tup x t' := funext fun j => by
      rcases hfin4 j with rfl | rfl | rfl | rfl
      · exact e0.2
      · exact e1.2
      · exact e2.2
      · exact e3.2
    obtain rfl := (hinjx 0).1 t₁ t₁' hq₁ hq₁' k₁
    obtain rfl := hinja 1 t₂ t₂' hq₂ hq₂' k₂
    obtain rfl := (hinjx 0).2 t t' hqi hqi' k
    exact ⟨rfl, rfl⟩

/-- The positions of the letters of a cap of two odd letters at coordinates: the four nested cap letters, from the
inside out. -/
theorem capPos_coords (x y : Fin n) (hsx : s x = 4) (hsy : s y = 4) (o : WordIdx (pdim Φ σ) ([] : List (Fin n)))
    (i : WordIdx (pdim Φ σ) [x, y]) (j : Fin 4) :
    capPos crd j (toListS s [] (tupCoords Φ σ crd s gr tup [] o))
        (toListS s [x, y] (tupCoords Φ σ crd s gr tup [x, y] i)) =
      ![(tupT Φ σ s tup y i.2.1 ⟨0, by omega⟩, tupT Φ σ s tup x i.1 ⟨3, by omega⟩),
        (tupT Φ σ s tup y i.2.1 ⟨1, by omega⟩, tupT Φ σ s tup x i.1 ⟨2, by omega⟩),
        (tupT Φ σ s tup y i.2.1 ⟨2, by omega⟩, tupT Φ σ s tup x i.1 ⟨1, by omega⟩),
        (tupT Φ σ s tup y i.2.1 ⟨3, by omega⟩, tupT Φ σ s tup x i.1 ⟨0, by omega⟩)] j := by
  rw [toListS_four_four crd x y hsx hsy]
  fin_cases j <;> simp [capPos, crdAt, crdIdx_crd]

/-- **The nonzero entries of a cap of two odd letters are keyed at the letter of their multiplicity strands** (Section
17; `b` the orientation): when the row units of the second letter and the column units of the first act alike after
the block, the second reversed (`hP0`), and the row units of the first and the column units of the second too (`hP3`),
the nonzero entries have their coordinates in sets (`hnz`) on which the slots fix their strands and the tuples fix the
coordinates, the slots keep the other strands, and the unit strands are constant (`hux`, `huy`). -/
theorem cap_keyedM (b : Bool) (x y : Fin n) (hX : Acts x) (hY : Acts y) (hsx : s x = 4) (hsy : s y = 4)
    {wo wi : List (Fin n)} (hwo : wo = []) (hwi : wi = [x, y])
    (K : Matrix (WordIdx (pdim Φ σ) wo) (WordIdx (pdim Φ σ) wi) ℂ)
    (hP0 : ∀ i r r', K * posOp wi (PosFam.single 1 (letterOps Acts Srow i r r')) =
      K * posOp wi (PosFam.single 0 (letterOps Acts Scol i r' r)))
    (hP3 : ∀ i r r', K * posOp wi (PosFam.single 0 (letterOps Acts Srow i r r')) =
      K * posOp wi (PosFam.single 1 (letterOps Acts Scol i r' r)))
    (Qi : ℕ → ∀ z : Fin n, Fin (pdim Φ σ z) → Prop)
    (hnz : ∀ o i, K o i ≠ 0 → WordIn Qi wi i)
    (hkRx : SlotKeeps tup x (Srow x hX) ⟨0, by omega⟩) (hkCx : SlotKeeps tup x (Scol x hX) ⟨3, by omega⟩)
    (hkRy : SlotKeeps tup y (Srow y hY) ⟨0, by omega⟩) (hkCy : SlotKeeps tup y (Scol y hY) ⟨3, by omega⟩)
    (hux : ∀ t t', tupT Φ σ s tup x t ⟨if b then 1 else 2, by split <;> omega⟩ =
      tupT Φ σ s tup x t' ⟨if b then 1 else 2, by split <;> omega⟩)
    (huy : ∀ t t', tupT Φ σ s tup y t ⟨if b then 2 else 1, by split <;> omega⟩ =
      tupT Φ σ s tup y t' ⟨if b then 2 else 1, by split <;> omega⟩)
    (hbRx : ∀ m, IdxStrand tup x (Srow x hX) ⟨0, by omega⟩ (Qi m x))
    (hbCx : ∀ m, IdxStrand tup x (Scol x hX) ⟨3, by omega⟩ (Qi m x))
    (hbRy : ∀ m, IdxStrand tup y (Srow y hY) ⟨0, by omega⟩ (Qi m y))
    (hbCy : ∀ m, IdxStrand tup y (Scol y hY) ⟨3, by omega⟩ (Qi m y))
    (hinjx : ∀ m, TupInj tup x (Qi m x)) (hinjy : ∀ m, TupInj tup y (Qi m y)) :
    KeyedBy (· = if b then 1 else 2) (capPos crd) (fun o i => K o i)
      (fun o => toListS s wo (tupCoords Φ σ crd s gr tup wo o))
      (fun i => toListS s wi (tupCoords Φ σ crd s gr tup wi i)) := by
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
  have hIa : IdxShift.Indep SR1 SC0 := wordShift_indep_ne Acts Srow Scol [x, y] 1 0 h1 h0 hY hX (by decide)
  have hIb : IdxShift.Indep SR0 SC1 := wordShift_indep_ne Acts Srow Scol [x, y] 0 1 h0 h1 hX hY (by decide)
  have hfin4 : ∀ (z : Fin n) (hz : s z = 4) (j : Fin (s z)), j = ⟨0, by omega⟩ ∨ j = ⟨1, by omega⟩ ∨
      j = ⟨2, by omega⟩ ∨ j = ⟨3, by omega⟩ := fun z hz j => by
    rcases (by omega : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3) with h | h | h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
    · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))
  let ix : Fin 4 → WordIdx (pdim Φ σ) ([] : List (Fin n)) × WordIdx (pdim Φ σ) [x, y] → Fin B :=
    ![fun e => SR1.idx e.2, fun e => SR1.idx e.2, fun e => SR1.idx e.2, fun e => SR0.idx e.2]
  let mv : Fin 4 → WordIdx (pdim Φ σ) ([] : List (Fin n)) × WordIdx (pdim Φ σ) [x, y] → Fin B →
      WordIdx (pdim Φ σ) ([] : List (Fin n)) × WordIdx (pdim Φ σ) [x, y] :=
    ![fun e r => (e.1, SR1.set (SC0.set e.2 r) r), fun e _ => e, fun e _ => e,
      fun e r => (e.1, SR0.set (SC1.set e.2 r) r)]
  have hlv : ∀ e : WordIdx (pdim Φ σ) ([] : List (Fin n)) × WordIdx (pdim Φ σ) [x, y], K e.1 e.2 ≠ 0 →
      SR1.live e.2 = true ∧ SC0.live e.2 = true ∧ SR0.live e.2 = true ∧ SC1.live e.2 = true := fun e he => by
    obtain ⟨hq₁, hq₂, -⟩ := hnz _ _ he
    exact ⟨(hbRy 1).live _ hq₂, (hbCx 0).live _ hq₁, (hbRx 0).live _ hq₁, (hbCy 1).live _ hq₂⟩
  have hval : ∀ (j : Fin 4) e r, (j = 0 ∨ j = 3) → K e.1 e.2 ≠ 0 → K (mv j e r).1 (mv j e r).2 = K e.1 e.2 := by
    intro j e r hj he
    rcases hj with rfl | rfl
    · obtain ⟨hb, hx⟩ := hPa.support he (hlv e he).1
      exact hPa.shift hIa hb hx r (hlv e he).1 (hlv e he).2.1
    · obtain ⟨hb, hx⟩ := hPb.support he (hlv e he).2.2.1
      exact hPb.shift hIb hb hx r (hlv e he).2.2.1 (hlv e he).2.2.2
  refine keyedBy_of_moves_inj (mov := fun j => j = 0 ∨ j = 3) (ix := ix) (mv := mv)
    ⟨by cases b <;> simp, fun j e r hj he => ?_, hval, fun j e r hj he => ?_, fun j j' e r hj hj' => ?_,
      fun j e e' hj he he' hix => ?_, fun j e e' hj hjc he he' => ?_⟩ ?_
  · rw [hval j e r hj he]
    exact he
  · rcases hj with rfl | rfl
    · exact SR1.idx_set _ r ((hIa.live_set _ _).trans (hlv e he).1)
    · exact SR0.idx_set _ r ((hIb.live_set _ _).trans (hlv e he).2.2.1)
  · obtain ⟨u, ⟨t₁, t₂, u'⟩⟩ := e
    rw [capPos_coords crd x y hsx hsy, capPos_coords crd x y hsx hsy]
    rcases hj with rfl | rfl <;> fin_cases j'
    all_goals first
      | exact absurd rfl hj'
      | exact Prod.ext (hkRy t₂ r _ (by simp)) (hkCx t₁ r _ (by simp))
      | exact Prod.ext (hkCy t₂ r _ (by simp)) (hkRx t₁ r _ (by simp))
  · obtain ⟨u, ⟨t₁, t₂, u'⟩⟩ := e
    obtain ⟨v, ⟨t₁', t₂', v'⟩⟩ := e'
    obtain ⟨hq₁, hq₂, -⟩ := hnz _ _ he
    obtain ⟨hq₁', hq₂', -⟩ := hnz _ _ he'
    rw [capPos_coords crd x y hsx hsy, capPos_coords crd x y hsx hsy]
    rcases hj with rfl | rfl
    · have hp := (hPa.support he ((hbRy 1).live _ hq₂)).2
      have hp' := (hPa.support he' ((hbRy 1).live _ hq₂')).2
      have hx : (Srow y hY).idx t₂ = (Srow y hY).idx t₂' := hix
      exact Prod.ext ((hbRy 1).strand t₂ t₂' hq₂ hq₂' hx)
        ((hbCx 0).strand t₁ t₁' hq₁ hq₁' ((hp.symm.trans hx).trans hp'))
    · have hp := (hPb.support he ((hbRx 0).live _ hq₁)).2
      have hp' := (hPb.support he' ((hbRx 0).live _ hq₁')).2
      have hx : (Srow x hX).idx t₁ = (Srow x hX).idx t₁' := hix
      exact Prod.ext ((hbCy 1).strand t₂ t₂' hq₂ hq₂' ((hp.symm.trans hx).trans hp'))
        ((hbRx 0).strand t₁ t₁' hq₁ hq₁' hx)
  · obtain ⟨u, ⟨t₁, t₂, u'⟩⟩ := e
    obtain ⟨v, ⟨t₁', t₂', v'⟩⟩ := e'
    rw [capPos_coords crd x y hsx hsy, capPos_coords crd x y hsx hsy]
    fin_cases j
    · exact absurd (Or.inl rfl) hj
    · cases b
      · exact Prod.ext (huy t₂ t₂') (hux t₁ t₁')
      · exact absurd rfl hjc
    · cases b
      · exact absurd rfl hjc
      · exact Prod.ext (huy t₂ t₂') (hux t₁ t₁')
    · exact absurd (Or.inr rfl) hj
  · rintro u ⟨t₁, t₂, u'⟩ v ⟨t₁', t₂', v'⟩ he he' hp
    obtain ⟨hq₁, hq₂, -⟩ := hnz _ _ he
    obtain ⟨hq₁', hq₂', -⟩ := hnz _ _ he'
    have e0 := hp 0
    have e1 := hp 1
    have e2 := hp 2
    have e3 := hp 3
    rw [capPos_coords crd x y hsx hsy, capPos_coords crd x y hsx hsy] at e0 e1 e2 e3
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, Prod.mk.injEq] at e0 e1 e2 e3
    have k₁ : tupT Φ σ s tup x t₁ = tupT Φ σ s tup x t₁' := funext fun j => by
      rcases hfin4 x hsx j with rfl | rfl | rfl | rfl
      · exact e3.2
      · exact e2.2
      · exact e1.2
      · exact e0.2
    have k₂ : tupT Φ σ s tup y t₂ = tupT Φ σ s tup y t₂' := funext fun j => by
      rcases hfin4 y hsy j with rfl | rfl | rfl | rfl
      · exact e0.1
      · exact e1.1
      · exact e2.1
      · exact e3.1
    obtain rfl := hinjx 0 t₁ t₁' hq₁ hq₁' k₁
    obtain rfl := hinjy 1 t₂ t₂' hq₂ hq₂' k₂
    exact ⟨rfl, rfl⟩

/-- The positions of the letters of a cup of two odd letters at coordinates: the row letter on the rows of the first
odd letter and of `A`, the column letter on the columns of the second and of `A`, the nested cup letters on the inner
strands and on the column of the first odd letter with the row of the second. -/
theorem cupPos_coords (x y a : Fin n) (hsx : s x = 4) (hsy : s y = 4) (hsa : s a = 2)
    (o : WordIdx (pdim Φ σ) [x, y]) (i : WordIdx (pdim Φ σ) [a]) (j : Fin 5) :
    cupPos crd j (toListS s [x, y] (tupCoords Φ σ crd s gr tup [x, y] o))
        (toListS s [a] (tupCoords Φ σ crd s gr tup [a] i)) =
      ![(tupT Φ σ s tup x o.1 ⟨0, by omega⟩, tupT Φ σ s tup a i.1 ⟨0, by omega⟩),
        (tupT Φ σ s tup y o.2.1 ⟨3, by omega⟩, tupT Φ σ s tup a i.1 ⟨1, by omega⟩),
        (tupT Φ σ s tup y o.2.1 ⟨2, by omega⟩, tupT Φ σ s tup x o.1 ⟨1, by omega⟩),
        (tupT Φ σ s tup y o.2.1 ⟨1, by omega⟩, tupT Φ σ s tup x o.1 ⟨2, by omega⟩),
        (tupT Φ σ s tup y o.2.1 ⟨0, by omega⟩, tupT Φ σ s tup x o.1 ⟨3, by omega⟩)] j := by
  rw [toListS_four_four crd x y hsx hsy, toListS_one_two crd a hsa]
  fin_cases j <;> simp [cupPos, crdAt, crdIdx_crd]

/-- **The nonzero entries of a cup of two odd letters are keyed at the letter of their multiplicity strands** (Section
17; `b` the orientation): when the row units of the first odd letter and of `A` commute with the block (`hR`), the
column units of the second and of `A` commute with it (`hC`), the column units of the first and the row units of the
second act alike on it (`hU`), the nonzero entries have their coordinates in sets (`hnz`) on which the slots fix their
strands and the tuples fix the coordinates, the slots keep the other strands, and the unit strands are constant
(`hux`, `huy`). -/
theorem cup_keyedM (b : Bool) (x y a : Fin n) (hX : Acts x) (hY : Acts y) (hA : Acts a) (hsx : s x = 4)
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
    (hkRx : SlotKeeps tup x (Srow x hX) ⟨0, by omega⟩) (hkCx : SlotKeeps tup x (Scol x hX) ⟨3, by omega⟩)
    (hkRy : SlotKeeps tup y (Srow y hY) ⟨0, by omega⟩) (hkCy : SlotKeeps tup y (Scol y hY) ⟨3, by omega⟩)
    (hkRa : SlotKeeps tup a (Srow a hA) ⟨0, by omega⟩) (hkCa : SlotKeeps tup a (Scol a hA) ⟨1, by omega⟩)
    (hux : ∀ t t', tupT Φ σ s tup x t ⟨if b then 1 else 2, by split <;> omega⟩ =
      tupT Φ σ s tup x t' ⟨if b then 1 else 2, by split <;> omega⟩)
    (huy : ∀ t t', tupT Φ σ s tup y t ⟨if b then 2 else 1, by split <;> omega⟩ =
      tupT Φ σ s tup y t' ⟨if b then 2 else 1, by split <;> omega⟩)
    (hbRx : ∀ m, IdxStrand tup x (Srow x hX) ⟨0, by omega⟩ (Qo m x))
    (hbCx : ∀ m, IdxStrand tup x (Scol x hX) ⟨3, by omega⟩ (Qo m x))
    (hbRy : ∀ m, IdxStrand tup y (Srow y hY) ⟨0, by omega⟩ (Qo m y))
    (hbCy : ∀ m, IdxStrand tup y (Scol y hY) ⟨3, by omega⟩ (Qo m y))
    (hbRa : ∀ m, IdxStrand tup a (Srow a hA) ⟨0, by omega⟩ (Qi m a))
    (hbCa : ∀ m, IdxStrand tup a (Scol a hA) ⟨1, by omega⟩ (Qi m a))
    (hinjx : ∀ m, TupInj tup x (Qo m x)) (hinjy : ∀ m, TupInj tup y (Qo m y)) (hinja : ∀ m, TupInj tup a (Qi m a)) :
    KeyedBy (· = if b then 3 else 2) (cupPos crd) (fun o i => K o i)
      (fun o => toListS s wo (tupCoords Φ σ crd s gr tup wo o))
      (fun i => toListS s wi (tupCoords Φ σ crd s gr tup wi i)) := by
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
  have hInd : IdxShift.Indep SC0 SR1 := wordShift_indep_ne Acts Scol Srow [x, y] 0 1 h0 h1 hX hY (by decide)
  have hfin4 : ∀ (z : Fin n) (hz : s z = 4) (j : Fin (s z)), j = ⟨0, by omega⟩ ∨ j = ⟨1, by omega⟩ ∨
      j = ⟨2, by omega⟩ ∨ j = ⟨3, by omega⟩ := fun z hz j => by
    rcases (by omega : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3) with h | h | h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
    · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))
  have hfin2 : ∀ j : Fin (s a), j = ⟨0, by omega⟩ ∨ j = ⟨1, by omega⟩ := fun j => by
    rcases (by omega : j.val = 0 ∨ j.val = 1) with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  let ix : Fin 5 → WordIdx (pdim Φ σ) [x, y] × WordIdx (pdim Φ σ) [a] → Fin B :=
    ![fun e => SRi.idx e.2, fun e => SCi.idx e.2, fun e => SRi.idx e.2, fun e => SRi.idx e.2, fun e => SR1.idx e.1]
  let mv : Fin 5 → WordIdx (pdim Φ σ) [x, y] × WordIdx (pdim Φ σ) [a] → Fin B →
      WordIdx (pdim Φ σ) [x, y] × WordIdx (pdim Φ σ) [a] :=
    ![fun e r => (SR0.set e.1 r, SRi.set e.2 r), fun e r => (SC1.set e.1 r, SCi.set e.2 r), fun e _ => e,
      fun e _ => e, fun e r => (SC0.set (SR1.set e.1 r) r, e.2)]
  have hlv : ∀ e : WordIdx (pdim Φ σ) [x, y] × WordIdx (pdim Φ σ) [a], K e.1 e.2 ≠ 0 →
      SR0.live e.1 = true ∧ SRi.live e.2 = true ∧ SC1.live e.1 = true ∧ SCi.live e.2 = true ∧ SC0.live e.1 = true ∧
        SR1.live e.1 = true := fun e he => by
    obtain ⟨⟨hq₁, hq₂, -⟩, hqi, -⟩ := hnz _ _ he
    exact ⟨(hbRx 0).live _ hq₁, (hbRa 0).live _ hqi, (hbCy 1).live _ hq₂, (hbCa 0).live _ hqi,
      (hbCx 0).live _ hq₁, (hbRy 1).live _ hq₂⟩
  have hval : ∀ (j : Fin 5) e r, (j = 0 ∨ j = 1 ∨ j = 4) → K e.1 e.2 ≠ 0 →
      K (mv j e r).1 (mv j e r).2 = K e.1 e.2 := by
    intro j e r hj he
    rcases hj with rfl | rfl | rfl
    · obtain ⟨hb, hx⟩ := hRc.support he (hlv e he).1
      exact hRc.shift hb hx r (hlv e he).1 (hlv e he).2.1
    · obtain ⟨hb, hx⟩ := hCc.support he (hlv e he).2.2.1
      exact hCc.shift hb hx r (hlv e he).2.2.1 (hlv e he).2.2.2.1
    · obtain ⟨hb, hx⟩ := hUb.support he (hlv e he).2.2.2.2.1
      exact hUb.shift hInd hb hx r (hlv e he).2.2.2.2.1 (hlv e he).2.2.2.2.2
  refine keyedBy_of_moves_inj (mov := fun j => j = 0 ∨ j = 1 ∨ j = 4) (ix := ix) (mv := mv)
    ⟨by cases b <;> simp, fun j e r hj he => ?_, hval, fun j e r hj he => ?_, fun j j' e r hj hj' => ?_,
      fun j e e' hj he he' hix => ?_, fun j e e' hj hjc he he' => ?_⟩ ?_
  · rw [hval j e r hj he]
    exact he
  · rcases hj with rfl | rfl | rfl
    · exact SRi.idx_set e.2 r (hlv e he).2.1
    · exact SCi.idx_set e.2 r (hlv e he).2.2.2.1
    · show SR1.idx (SC0.set (SR1.set e.1 r) r) = r
      rw [hInd.idx_set', SR1.idx_set _ _ (hlv e he).2.2.2.2.2]
  · obtain ⟨⟨t₁, t₂, u⟩, ⟨t, u'⟩⟩ := e
    rw [cupPos_coords crd x y a hsx hsy hsa, cupPos_coords crd x y a hsx hsy hsa]
    rcases hj with rfl | rfl | rfl <;> fin_cases j'
    all_goals first
      | exact absurd rfl hj'
      | exact Prod.ext rfl (hkRa t r _ (by simp))
      | exact Prod.ext rfl (hkRx t₁ r _ (by simp))
      | exact Prod.ext rfl (hkCa t r _ (by simp))
      | exact Prod.ext (hkCy t₂ r _ (by simp)) rfl
      | exact Prod.ext (hkCx t₁ r _ (by simp)) rfl
      | exact Prod.ext (hkRy t₂ r _ (by simp)) rfl
      | exact Prod.ext (hkRy t₂ r _ (by simp)) (hkCx t₁ r _ (by simp))
  · obtain ⟨⟨t₁, t₂, u⟩, ⟨t, u'⟩⟩ := e
    obtain ⟨⟨t₁', t₂', v⟩, ⟨t', v'⟩⟩ := e'
    obtain ⟨⟨hq₁, hq₂, -⟩, hqi, -⟩ := hnz _ _ he
    obtain ⟨⟨hq₁', hq₂', -⟩, hqi', -⟩ := hnz _ _ he'
    rw [cupPos_coords crd x y a hsx hsy hsa, cupPos_coords crd x y a hsx hsy hsa]
    rcases hj with rfl | rfl | rfl
    · have hc := (hRc.support he ((hbRx 0).live _ hq₁)).2
      have hc' := (hRc.support he' ((hbRx 0).live _ hq₁')).2
      have hx : (Srow a hA).idx t = (Srow a hA).idx t' := hix
      exact Prod.ext ((hbRx 0).strand t₁ t₁' hq₁ hq₁' ((hc.trans hx).trans hc'.symm))
        ((hbRa 0).strand t t' hqi hqi' hx)
    · have hc := (hCc.support he ((hbCy 1).live _ hq₂)).2
      have hc' := (hCc.support he' ((hbCy 1).live _ hq₂')).2
      have hx : (Scol a hA).idx t = (Scol a hA).idx t' := hix
      exact Prod.ext ((hbCy 1).strand t₂ t₂' hq₂ hq₂' ((hc.trans hx).trans hc'.symm))
        ((hbCa 0).strand t t' hqi hqi' hx)
    · have hb := (hUb.support he ((hbCx 0).live _ hq₁)).2
      have hb' := (hUb.support he' ((hbCx 0).live _ hq₁')).2
      have hx : (Srow y hY).idx t₂ = (Srow y hY).idx t₂' := hix
      exact Prod.ext ((hbRy 1).strand t₂ t₂' hq₂ hq₂' hx)
        ((hbCx 0).strand t₁ t₁' hq₁ hq₁' ((hb.trans hx).trans hb'.symm))
  · obtain ⟨⟨t₁, t₂, u⟩, ⟨t, u'⟩⟩ := e
    obtain ⟨⟨t₁', t₂', v⟩, ⟨t', v'⟩⟩ := e'
    rw [cupPos_coords crd x y a hsx hsy hsa, cupPos_coords crd x y a hsx hsy hsa]
    fin_cases j
    · exact absurd (Or.inl rfl) hj
    · exact absurd (Or.inr (Or.inl rfl)) hj
    · cases b
      · exact absurd rfl hjc
      · exact Prod.ext (huy t₂ t₂') (hux t₁ t₁')
    · cases b
      · exact Prod.ext (huy t₂ t₂') (hux t₁ t₁')
      · exact absurd rfl hjc
    · exact absurd (Or.inr (Or.inr rfl)) hj
  · rintro ⟨t₁, t₂, u⟩ ⟨t, u'⟩ ⟨t₁', t₂', v⟩ ⟨t', v'⟩ he he' hp
    obtain ⟨⟨hq₁, hq₂, -⟩, hqi, -⟩ := hnz _ _ he
    obtain ⟨⟨hq₁', hq₂', -⟩, hqi', -⟩ := hnz _ _ he'
    have e0 := hp 0
    have e1 := hp 1
    have e2 := hp 2
    have e3 := hp 3
    have e4 := hp 4
    rw [cupPos_coords crd x y a hsx hsy hsa, cupPos_coords crd x y a hsx hsy hsa] at e0 e1 e2 e3 e4
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Prod.mk.injEq] at e0 e1 e2 e3 e4
    have k₁ : tupT Φ σ s tup x t₁ = tupT Φ σ s tup x t₁' := funext fun j => by
      rcases hfin4 x hsx j with rfl | rfl | rfl | rfl
      · exact e0.1
      · exact e2.2
      · exact e3.2
      · exact e4.2
    have k₂ : tupT Φ σ s tup y t₂ = tupT Φ σ s tup y t₂' := funext fun j => by
      rcases hfin4 y hsy j with rfl | rfl | rfl | rfl
      · exact e4.1
      · exact e3.1
      · exact e2.1
      · exact e1.1
    have k : tupT Φ σ s tup a t = tupT Φ σ s tup a t' := funext fun j => by
      rcases hfin2 j with rfl | rfl
      · exact e0.2
      · exact e1.2
    obtain rfl := hinjx 0 t₁ t₁' hq₁ hq₁' k₁
    obtain rfl := hinjy 1 t₂ t₂' hq₂ hq₂' k₂
    obtain rfl := hinja 0 t t' hqi hqi' k
    exact ⟨rfl, rfl⟩

end Roles

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
