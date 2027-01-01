module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.MatrixUnitRoleKeys
public import SymPlGH.Evaluation.Ordinary.Record.Strands.FieldKeys
public import SymPlGH.Evaluation.Ordinary.Record.Strands.ExchKeys
public import SymPlGH.Evaluation.Ordinary.Record.Strands.ReaderKeys
public import SymPlGH.Evaluation.Ordinary.Record.Strands.MatrixUnitImplementers

/-!
# Keyed blocks of the edges, the line exchanges, the fields, the leaves and the readers from the moves of their matrix
indices

A commuting map is the identity on the matrix indices times its restriction at $(1,1)$; at a reversal pair the row
is joined with the opposite column and the column with the opposite row; at a line endpoint the two slots are
connected by the endpoint matrix, at a line exchange both sides are followed through their implementing matrices,
and a multiplicity of $X$ follows its own path between consecutive carrier ports (Lemma 17.27).

As for the copy, the splits, the cups and the caps (`copy_keyedM`, …), the nonzero entries of the blocks of the
remaining guarded roles and of the readers are keyed at their carriers when the blocks keep the units of the slots
their letters route: the edge exchanges the row and the column (`edge_keyedM`), a line exchange passes the strands of
its `X` (`exch_keyedM`), a field insertion and an odd field pass the strands of `A` to the output (`evenField_keyedM`,
`oddField_keyedM`), an odd leaf pairs the column of its `X` with the row (`oddLeaf_keyedM`), and a reader passes every
strand (`readerA_keyedM`, `readerX_keyedM`); the strands of a line sit on the zero tuple, the unit strand of a typed
`X` is constant, and its multiplicity strand is held by the carrier.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators

section Ports

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {n : ℕ} {σ : Fin n → L}
  {G : Type} [DecidableEq G] {k sd : ℕ} [NeZero k] [NeZero sd] (crd : G × Fin k ↪ Fin sd)
  {s : Fin n → ℕ} {gr : ∀ x (l l' : J₀), Φ.Idx (.letter (σ x)) l l' → G}
  {tup : ∀ x (l l' : J₀), Φ.Idx (.letter (σ x)) l l' → Fin (s x) → Fin k}
  {Blk : Type} [DecidableEq Blk] {B : ℕ} {Acts : Fin n → Prop} [DecidablePred Acts]
  (Srow Scol : ∀ x, Acts x → IdxShift (Fin (pdim Φ σ x)) Blk B)

/-- The positions of the letters of an edge at coordinates: the row of the output with the column of the input, the
inner strands with themselves, the column of the output with the row of the input. -/
theorem edgePos_coords (x : Fin n) (hsx : s x = 4) (o i : WordIdx (pdim Φ σ) [x]) (j : Fin 4) :
    edgePos crd j (toListS s [x] (tupCoords Φ σ crd s gr tup [x] o))
        (toListS s [x] (tupCoords Φ σ crd s gr tup [x] i)) =
      ![(tupT Φ σ s tup x o.1 ⟨0, by omega⟩, tupT Φ σ s tup x i.1 ⟨3, by omega⟩),
        (tupT Φ σ s tup x o.1 ⟨1, by omega⟩, tupT Φ σ s tup x i.1 ⟨1, by omega⟩),
        (tupT Φ σ s tup x o.1 ⟨2, by omega⟩, tupT Φ σ s tup x i.1 ⟨2, by omega⟩),
        (tupT Φ σ s tup x o.1 ⟨3, by omega⟩, tupT Φ σ s tup x i.1 ⟨0, by omega⟩)] j := by
  rw [toListS_one_four crd x hsx, toListS_one_four crd x hsx]
  fin_cases j <;> simp [edgePos, crdAt, crdIdx_crd]

/-- **The nonzero entries of an edge are keyed at the letter of its multiplicity strands, with block
maps** (Lemma 17.27; `b` the orientation): when the row units of the output at the image blocks of
`eR` and the column units of the
input commute with the block (`hRC`), the column units of the output at the image blocks of `eC` and the row units of
the input too (`hCR`), the nonzero entries have their coordinates in sets (`hnz`) on which the slots fix their strands
and the tuples fix the coordinates, the slots keep the other strands, and the unit strand is constant (`hunit`). -/
theorem edge_keyedMB (b : Bool) (eR eC : Blk ≃ Blk) (x : Fin n) (hX : Acts x) (hsx : s x = 4) {wo wi : List (Fin n)}
    (hwo : wo = [x])
    (hwi : wi = [x]) (K : Matrix (WordIdx (pdim Φ σ) wo) (WordIdx (pdim Φ σ) wi) ℂ)
    (hRC : ∀ i r r', posOp wo (PosFam.single 0 (letterOps Acts Srow (eR i) r r')) * K =
      K * posOp wi (PosFam.single 0 (letterOps Acts Scol i r r')))
    (hCR : ∀ i r r', posOp wo (PosFam.single 0 (letterOps Acts Scol (eC i) r r')) * K =
      K * posOp wi (PosFam.single 0 (letterOps Acts Srow i r r')))
    (Qo Qi : ℕ → ∀ z : Fin n, Fin (pdim Φ σ z) → Prop)
    (hnz : ∀ o i, K o i ≠ 0 → WordIn Qo wo o ∧ WordIn Qi wi i)
    (hkRx : SlotKeeps tup x (Srow x hX) ⟨0, by omega⟩) (hkCx : SlotKeeps tup x (Scol x hX) ⟨3, by omega⟩)
    (hunit : ∀ t t', tupT Φ σ s tup x t ⟨if b then 1 else 2, by split <;> omega⟩ =
      tupT Φ σ s tup x t' ⟨if b then 1 else 2, by split <;> omega⟩)
    (hbRx : ∀ m, IdxStrand tup x (Srow x hX) ⟨0, by omega⟩ (Qo m x) ∧
      IdxStrand tup x (Srow x hX) ⟨0, by omega⟩ (Qi m x))
    (hbCx : ∀ m, IdxStrand tup x (Scol x hX) ⟨3, by omega⟩ (Qo m x) ∧
      IdxStrand tup x (Scol x hX) ⟨3, by omega⟩ (Qi m x))
    (hinjx : ∀ m, TupInj tup x (Qo m x) ∧ TupInj tup x (Qi m x)) :
    KeyedBy (· = if b then 2 else 1) (edgePos crd) (fun o i => K o i)
      (fun o => toListS s wo (tupCoords Φ σ crd s gr tup wo o))
      (fun i => toListS s wi (tupCoords Φ σ crd s gr tup wi i)) := by
  subst hwo hwi
  have h0 : 0 < ([x] : List (Fin n)).length := by simp
  set SRo := wordShift Acts Srow [x] 0 h0 hX
  set SCo := wordShift Acts Scol [x] 0 h0 hX
  have hRCc : OpCommute (SRo.reblk eR) SCo K := fun i r r' => by
    have e := hRC i r r'
    rw [posOp_single_op Acts Srow (eR i) r r' [x] 0 h0 hX, posOp_single_op Acts Scol i r r' [x] 0 h0 hX] at e
    rw [IdxShift.op_reblk]
    exact e
  have hCRc : OpCommute (SCo.reblk eC) SRo K := fun i r r' => by
    have e := hCR i r r'
    rw [posOp_single_op Acts Scol (eC i) r r' [x] 0 h0 hX, posOp_single_op Acts Srow i r r' [x] 0 h0 hX] at e
    rw [IdxShift.op_reblk]
    exact e
  have hfin4 : ∀ j : Fin (s x), j = ⟨0, by omega⟩ ∨ j = ⟨1, by omega⟩ ∨ j = ⟨2, by omega⟩ ∨ j = ⟨3, by omega⟩ :=
    fun j => by
      rcases (by omega : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3) with h | h | h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
      · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))
  let ix : Fin 4 → WordIdx (pdim Φ σ) [x] × WordIdx (pdim Φ σ) [x] → Fin B :=
    ![fun e => SCo.idx e.2, fun e => SCo.idx e.2, fun e => SCo.idx e.2, fun e => SRo.idx e.2]
  let mv : Fin 4 → WordIdx (pdim Φ σ) [x] × WordIdx (pdim Φ σ) [x] → Fin B →
      WordIdx (pdim Φ σ) [x] × WordIdx (pdim Φ σ) [x] :=
    ![fun e r => (SRo.set e.1 r, SCo.set e.2 r), fun e _ => e, fun e _ => e, fun e r => (SCo.set e.1 r, SRo.set e.2 r)]
  have hlv : ∀ e : WordIdx (pdim Φ σ) [x] × WordIdx (pdim Φ σ) [x], K e.1 e.2 ≠ 0 →
      SRo.live e.1 = true ∧ SCo.live e.2 = true ∧ SCo.live e.1 = true ∧ SRo.live e.2 = true := fun e he => by
    obtain ⟨⟨hq₁, -⟩, hqi, -⟩ := hnz _ _ he
    exact ⟨(hbRx 0).1.live _ hq₁, (hbCx 0).2.live _ hqi, (hbCx 0).1.live _ hq₁, (hbRx 0).2.live _ hqi⟩
  have hval : ∀ (j : Fin 4) e r, (j = 0 ∨ j = 3) → K e.1 e.2 ≠ 0 → K (mv j e r).1 (mv j e r).2 = K e.1 e.2 := by
    intro j e r hj he
    rcases hj with rfl | rfl
    · obtain ⟨hb, hx⟩ := hRCc.support he (hlv e he).1
      exact hRCc.shift hb hx r (hlv e he).1 (hlv e he).2.1
    · obtain ⟨hb, hx⟩ := hCRc.support he (hlv e he).2.2.1
      exact hCRc.shift hb hx r (hlv e he).2.2.1 (hlv e he).2.2.2
  refine keyedBy_of_moves_inj (mov := fun j => j = 0 ∨ j = 3) (ix := ix) (mv := mv)
    ⟨by cases b <;> simp, fun j e r hj he => ?_, hval, fun j e r hj he => ?_, fun j j' e r hj hj' => ?_,
      fun j e e' hj he he' hix => ?_, fun j e e' hj hjc he he' => ?_⟩ ?_
  · rw [hval j e r hj he]
    exact he
  · rcases hj with rfl | rfl
    · exact SCo.idx_set e.2 r (hlv e he).2.1
    · exact SRo.idx_set e.2 r (hlv e he).2.2.2
  · obtain ⟨⟨t₁, u⟩, ⟨t, u'⟩⟩ := e
    rw [edgePos_coords crd x hsx, edgePos_coords crd x hsx]
    rcases hj with rfl | rfl <;> fin_cases j'
    all_goals first
      | exact absurd rfl hj'
      | exact Prod.ext (hkRx t₁ r _ (by simp)) (hkCx t r _ (by simp))
      | exact Prod.ext (hkCx t₁ r _ (by simp)) (hkRx t r _ (by simp))
  · obtain ⟨⟨t₁, u⟩, ⟨t, u'⟩⟩ := e
    obtain ⟨⟨t₁', v⟩, ⟨t', v'⟩⟩ := e'
    obtain ⟨⟨hq₁, -⟩, hqi, -⟩ := hnz _ _ he
    obtain ⟨⟨hq₁', -⟩, hqi', -⟩ := hnz _ _ he'
    rw [edgePos_coords crd x hsx, edgePos_coords crd x hsx]
    rcases hj with rfl | rfl
    · have hc := (hRCc.support he ((hbRx 0).1.live _ hq₁)).2
      have hc' := (hRCc.support he' ((hbRx 0).1.live _ hq₁')).2
      have hx : (Scol x hX).idx t = (Scol x hX).idx t' := hix
      exact Prod.ext ((hbRx 0).1.strand t₁ t₁' hq₁ hq₁' ((hc.trans hx).trans hc'.symm))
        ((hbCx 0).2.strand t t' hqi hqi' hx)
    · have hc := (hCRc.support he ((hbCx 0).1.live _ hq₁)).2
      have hc' := (hCRc.support he' ((hbCx 0).1.live _ hq₁')).2
      have hx : (Srow x hX).idx t = (Srow x hX).idx t' := hix
      exact Prod.ext ((hbCx 0).1.strand t₁ t₁' hq₁ hq₁' ((hc.trans hx).trans hc'.symm))
        ((hbRx 0).2.strand t t' hqi hqi' hx)
  · obtain ⟨⟨t₁, u⟩, ⟨t, u'⟩⟩ := e
    obtain ⟨⟨t₁', v⟩, ⟨t', v'⟩⟩ := e'
    rw [edgePos_coords crd x hsx, edgePos_coords crd x hsx]
    fin_cases j
    · exact absurd (Or.inl rfl) hj
    · cases b
      · exact absurd rfl hjc
      · exact Prod.ext (hunit t₁ t₁') (hunit t t')
    · cases b
      · exact Prod.ext (hunit t₁ t₁') (hunit t t')
      · exact absurd rfl hjc
    · exact absurd (Or.inr rfl) hj
  · rintro ⟨t₁, u⟩ ⟨t, u'⟩ ⟨t₁', v⟩ ⟨t', v'⟩ he he' hp
    obtain ⟨⟨hq₁, -⟩, hqi, -⟩ := hnz _ _ he
    obtain ⟨⟨hq₁', -⟩, hqi', -⟩ := hnz _ _ he'
    have e0 := hp 0
    have e1 := hp 1
    have e2 := hp 2
    have e3 := hp 3
    rw [edgePos_coords crd x hsx, edgePos_coords crd x hsx] at e0 e1 e2 e3
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, Prod.mk.injEq] at e0 e1 e2 e3
    have k₁ : tupT Φ σ s tup x t₁ = tupT Φ σ s tup x t₁' := funext fun j => by
      rcases hfin4 j with rfl | rfl | rfl | rfl
      · exact e0.1
      · exact e1.1
      · exact e2.1
      · exact e3.1
    have k : tupT Φ σ s tup x t = tupT Φ σ s tup x t' := funext fun j => by
      rcases hfin4 j with rfl | rfl | rfl | rfl
      · exact e3.2
      · exact e1.2
      · exact e2.2
      · exact e0.2
    obtain rfl := (hinjx 0).1 t₁ t₁' hq₁ hq₁' k₁
    obtain rfl := (hinjx 0).2 t t' hqi hqi' k
    exact ⟨rfl, rfl⟩

/-- Two coordinates of a letter on the zero tuple have one index on every strand. -/
theorem line_tup_zero (z : Fin n) (hz : ∀ t (j : Fin (s z)), tupT Φ σ s tup z t j = 0) (t t' : Fin (pdim Φ σ z))
    (j : Fin (s z)) : tupT Φ σ s tup z t j = tupT Φ σ s tup z t' j := by
  rw [hz, hz]

omit [NeZero k] in
/-- The strand coordinates of a coordinate of a word of a letter with two strands and a letter with four. -/
theorem toListS_two_four (z x : Fin n) (hsz : s z = 2) (hsx : s x = 4) (o : WordIdx (pdim Φ σ) [z, x]) :
    toListS s [z, x] (tupCoords Φ σ crd s gr tup [z, x] o) =
      [crd (grT Φ σ gr z o.1, tupT Φ σ s tup z o.1 ⟨0, by omega⟩),
        crd (grT Φ σ gr z o.1, tupT Φ σ s tup z o.1 ⟨1, by omega⟩),
        crd (grT Φ σ gr x o.2.1, tupT Φ σ s tup x o.2.1 ⟨0, by omega⟩),
        crd (grT Φ σ gr x o.2.1, tupT Φ σ s tup x o.2.1 ⟨1, by omega⟩),
        crd (grT Φ σ gr x o.2.1, tupT Φ σ s tup x o.2.1 ⟨2, by omega⟩),
        crd (grT Φ σ gr x o.2.1, tupT Φ σ s tup x o.2.1 ⟨3, by omega⟩)] := by
  rw [toListS_tupCoords_cons, toListS_tupCoords_cons, toListS_tupCoords_nil, List.append_nil,
    ofFn_of_eq_two hsz, ofFn_of_eq_four hsx]
  rfl

/-- The positions of the letters of a line exchange at coordinates: the strands of `X` with themselves, the strands of
the line with themselves. -/
theorem exchPos_coords (x z : Fin n) (hsx : s x = 4) (hsz : s z = 2) (o : WordIdx (pdim Φ σ) [x, z])
    (i : WordIdx (pdim Φ σ) [z, x]) (j : Fin 6) :
    exchPos crd j (toListS s [x, z] (tupCoords Φ σ crd s gr tup [x, z] o))
        (toListS s [z, x] (tupCoords Φ σ crd s gr tup [z, x] i)) =
      ![(tupT Φ σ s tup x o.1 ⟨0, by omega⟩, tupT Φ σ s tup x i.2.1 ⟨0, by omega⟩),
        (tupT Φ σ s tup x o.1 ⟨1, by omega⟩, tupT Φ σ s tup x i.2.1 ⟨1, by omega⟩),
        (tupT Φ σ s tup x o.1 ⟨2, by omega⟩, tupT Φ σ s tup x i.2.1 ⟨2, by omega⟩),
        (tupT Φ σ s tup x o.1 ⟨3, by omega⟩, tupT Φ σ s tup x i.2.1 ⟨3, by omega⟩),
        (tupT Φ σ s tup z o.2.1 ⟨0, by omega⟩, tupT Φ σ s tup z i.1 ⟨0, by omega⟩),
        (tupT Φ σ s tup z o.2.1 ⟨1, by omega⟩, tupT Φ σ s tup z i.1 ⟨1, by omega⟩)] j := by
  rw [toListS_four_two crd x z hsx hsz, toListS_two_four crd z x hsz hsx]
  fin_cases j <;> simp [exchPos, crdAt, crdIdx_crd]

/-- The positions of the letters of a field insertion at coordinates: the endpoint letter on the strands of the line,
the row letter and the column letter on the strands of `A`. -/
theorem evenFieldPos_coords (z a : Fin n) (hsz : s z = 2) (hsa : s a = 2) (o : WordIdx (pdim Φ σ) [a])
    (i : WordIdx (pdim Φ σ) [z, a]) (j : Fin 3) :
    evenFieldPos crd j (toListS s [a] (tupCoords Φ σ crd s gr tup [a] o))
        (toListS s [z, a] (tupCoords Φ σ crd s gr tup [z, a] i)) =
      ![(tupT Φ σ s tup z i.1 ⟨1, by omega⟩, tupT Φ σ s tup z i.1 ⟨0, by omega⟩),
        (tupT Φ σ s tup a o.1 ⟨0, by omega⟩, tupT Φ σ s tup a i.2.1 ⟨0, by omega⟩),
        (tupT Φ σ s tup a o.1 ⟨1, by omega⟩, tupT Φ σ s tup a i.2.1 ⟨1, by omega⟩)] j := by
  rw [toListS_one_two crd a hsa, toListS_two_two crd z a hsz hsa]
  fin_cases j <;> simp [evenFieldPos, crdAt, crdIdx_crd]

/-- The positions of the letters of an odd field at coordinates: the endpoint letter on the strands of the line, the row
letter and the column letter from the strands of `A` to the outer strands of the output `X`, and the cup letter of
its inner strands. -/
theorem oddFieldPos_coords (z a x : Fin n) (hsz : s z = 2) (hsa : s a = 2) (hsx : s x = 4)
    (o : WordIdx (pdim Φ σ) [x]) (i : WordIdx (pdim Φ σ) [z, a]) (j : Fin 4) :
    oddFieldPos crd j (toListS s [x] (tupCoords Φ σ crd s gr tup [x] o))
        (toListS s [z, a] (tupCoords Φ σ crd s gr tup [z, a] i)) =
      ![(tupT Φ σ s tup z i.1 ⟨1, by omega⟩, tupT Φ σ s tup z i.1 ⟨0, by omega⟩),
        (tupT Φ σ s tup x o.1 ⟨0, by omega⟩, tupT Φ σ s tup a i.2.1 ⟨0, by omega⟩),
        (tupT Φ σ s tup x o.1 ⟨3, by omega⟩, tupT Φ σ s tup a i.2.1 ⟨1, by omega⟩),
        (tupT Φ σ s tup x o.1 ⟨2, by omega⟩, tupT Φ σ s tup x o.1 ⟨1, by omega⟩)] j := by
  rw [toListS_one_four crd x hsx, toListS_two_two crd z a hsz hsa]
  fin_cases j <;> simp [oddFieldPos, crdAt, crdIdx_crd]

/-- The positions of the letters of an odd leaf at coordinates: the endpoint letter on the strands of the line, the cap
letter of the inner strands of `X` and the cap letter of its column and row. -/
theorem oddLeafPos_coords (z x : Fin n) (hsz : s z = 2) (hsx : s x = 4) (o : WordIdx (pdim Φ σ) ([] : List (Fin n)))
    (i : WordIdx (pdim Φ σ) [z, x]) (j : Fin 3) :
    oddLeafPos crd j (toListS s [] (tupCoords Φ σ crd s gr tup [] o))
        (toListS s [z, x] (tupCoords Φ σ crd s gr tup [z, x] i)) =
      ![(tupT Φ σ s tup z i.1 ⟨1, by omega⟩, tupT Φ σ s tup z i.1 ⟨0, by omega⟩),
        (tupT Φ σ s tup x i.2.1 ⟨2, by omega⟩, tupT Φ σ s tup x i.2.1 ⟨1, by omega⟩),
        (tupT Φ σ s tup x i.2.1 ⟨3, by omega⟩, tupT Φ σ s tup x i.2.1 ⟨0, by omega⟩)] j := by
  rw [toListS_two_four crd z x hsz hsx]
  fin_cases j <;> simp [oddLeafPos, crdAt, crdIdx_crd]

/-- The positions of the letters of a reader at coordinates: every strand with itself. -/
theorem readerPos_coords (x : Fin n) (o i : WordIdx (pdim Φ σ) [x]) (j : Fin (s x)) :
    readerPos crd (s x) j (toListS s [x] (tupCoords Φ σ crd s gr tup [x] o))
        (toListS s [x] (tupCoords Φ σ crd s gr tup [x] i)) =
      (tupT Φ σ s tup x o.1 j, tupT Φ σ s tup x i.1 j) := by
  simp only [readerPos, toListS_tupCoords_cons, toListS_tupCoords_nil, List.append_nil, crdAt_ofFn]

/-- **The nonzero entries of the reader of `A` are keyed at its row letter** (Lemma 17.19): when the column units of `A`
commute with the block (`hC`), the nonzero entries have their coordinates in sets (`hnz`) on which the column slot
fixes its strand and the tuples fix the coordinates, and the column slot keeps the row strand. -/
theorem readerA_keyedM (a : Fin n) (hA : Acts a) (hsa : s a = 2) (c : Fin (s a)) (hc : c.val = 0)
    {wo wi : List (Fin n)} (hwo : wo = [a]) (hwi : wi = [a])
    (K : Matrix (WordIdx (pdim Φ σ) wo) (WordIdx (pdim Φ σ) wi) ℂ)
    (hC : ∀ i r r', posOp wo (PosFam.single 0 (letterOps Acts Scol i r r')) * K =
      K * posOp wi (PosFam.single 0 (letterOps Acts Scol i r r')))
    (Qo Qi : ℕ → ∀ y : Fin n, Fin (pdim Φ σ y) → Prop)
    (hnz : ∀ o i, K o i ≠ 0 → WordIn Qo wo o ∧ WordIn Qi wi i)
    (hkCa : SlotKeeps tup a (Scol a hA) ⟨1, by omega⟩)
    (hbCa : ∀ m, IdxStrand tup a (Scol a hA) ⟨1, by omega⟩ (Qo m a) ∧
      IdxStrand tup a (Scol a hA) ⟨1, by omega⟩ (Qi m a))
    (hinja : ∀ m, TupInj tup a (Qo m a) ∧ TupInj tup a (Qi m a)) :
    KeyedBy (· = c) (readerPos crd (s a)) (fun o i => K o i)
      (fun o => toListS s wo (tupCoords Φ σ crd s gr tup wo o))
      (fun i => toListS s wi (tupCoords Φ σ crd s gr tup wi i)) := by
  subst hwo hwi
  have h0 : 0 < ([a] : List (Fin n)).length := by simp
  set SCo := wordShift Acts Scol [a] 0 h0 hA
  have hCc : OpCommute SCo SCo K := fun i r r' => by
    have e := hC i r r'
    rw [posOp_single_op Acts Scol i r r' [a] 0 h0 hA] at e
    exact e
  have hj1 : ∀ j : Fin (s a), j ≠ c → j = ⟨1, by omega⟩ := fun j hj => Fin.ext (by
    show j.val = 1
    have h1 := Fin.val_ne_of_ne hj
    have h2 := j.isLt
    omega)
  have hlv : ∀ e : WordIdx (pdim Φ σ) [a] × WordIdx (pdim Φ σ) [a], K e.1 e.2 ≠ 0 →
      SCo.live e.1 = true ∧ SCo.live e.2 = true := fun e he => by
    obtain ⟨⟨hq₁, -⟩, hqi, -⟩ := hnz _ _ he
    exact ⟨(hbCa 0).1.live _ hq₁, (hbCa 0).2.live _ hqi⟩
  refine keyedBy_of_moves_inj (mov := fun j => j ≠ c) (ix := fun _ e => SCo.idx e.2)
    (mv := fun _ e r => (SCo.set e.1 r, SCo.set e.2 r))
    ⟨by simp, fun j e r _ he => ?_, fun j e r _ he => ?_, fun j e r _ he => SCo.idx_set _ r (hlv e he).2,
      fun j j' e r hj hj' => ?_, fun j e e' hj he he' hix => ?_, fun j e e' hj hjc _ _ => absurd hjc hj⟩ ?_
  · obtain ⟨hb, hx⟩ := hCc.support he (hlv e he).1
    rw [hCc.shift hb hx r (hlv e he).1 (hlv e he).2]
    exact he
  · obtain ⟨hb, hx⟩ := hCc.support he (hlv e he).1
    exact hCc.shift hb hx r (hlv e he).1 (hlv e he).2
  · obtain ⟨⟨t₁, u⟩, ⟨t, u'⟩⟩ := e
    rw [readerPos_coords crd a, readerPos_coords crd a]
    obtain rfl := hj1 j hj
    have hj'1 : j'.val ≠ 1 := fun h => hj' (Fin.ext h)
    exact Prod.ext (hkCa t₁ r j' fun h => hj'1 (congrArg Fin.val h)) (hkCa t r j' fun h => hj'1 (congrArg Fin.val h))
  · obtain ⟨⟨t₁, u⟩, ⟨t, u'⟩⟩ := e
    obtain ⟨⟨t₁', v⟩, ⟨t', v'⟩⟩ := e'
    obtain ⟨⟨hq₁, -⟩, hqi, -⟩ := hnz _ _ he
    obtain ⟨⟨hq₁', -⟩, hqi', -⟩ := hnz _ _ he'
    rw [readerPos_coords crd a, readerPos_coords crd a]
    obtain rfl := hj1 j hj
    have hc₁ := (hCc.support he ((hbCa 0).1.live _ hq₁)).2
    have hc₂ := (hCc.support he' ((hbCa 0).1.live _ hq₁')).2
    have hx : (Scol a hA).idx t = (Scol a hA).idx t' := hix
    exact Prod.ext ((hbCa 0).1.strand t₁ t₁' hq₁ hq₁' ((hc₁.trans hx).trans hc₂.symm))
      ((hbCa 0).2.strand t t' hqi hqi' hx)
  · rintro ⟨t₁, u⟩ ⟨t, u'⟩ ⟨t₁', v⟩ ⟨t', v'⟩ he he' hp
    obtain ⟨⟨hq₁, -⟩, hqi, -⟩ := hnz _ _ he
    obtain ⟨⟨hq₁', -⟩, hqi', -⟩ := hnz _ _ he'
    have k₁ : tupT Φ σ s tup a t₁ = tupT Φ σ s tup a t₁' := funext fun j => by
      have e := hp j
      rw [readerPos_coords crd a, readerPos_coords crd a] at e
      exact (Prod.mk.inj e).1
    have k : tupT Φ σ s tup a t = tupT Φ σ s tup a t' := funext fun j => by
      have e := hp j
      rw [readerPos_coords crd a, readerPos_coords crd a] at e
      exact (Prod.mk.inj e).2
    obtain rfl := (hinja 0).1 t₁ t₁' hq₁ hq₁' k₁
    obtain rfl := (hinja 0).2 t t' hqi hqi' k
    exact ⟨rfl, rfl⟩

/-- **The nonzero entries of the reader of a typed `X` are keyed at its multiplicity strand** (Section 17; `b` the
orientation): when the row units and the column units of the `X` commute with the block (`hR`, `hC`), the nonzero
entries have their coordinates in sets (`hnz`) on which the slots fix their strands and the tuples fix the
coordinates, the slots keep the other strands, and the unit strand is constant (`hunit`). -/
theorem readerX_keyedM (b : Bool) (x : Fin n) (hX : Acts x) (hsx : s x = 4) (c : Fin (s x))
    (hc : c.val = if b then 2 else 1) {wo wi : List (Fin n)} (hwo : wo = [x]) (hwi : wi = [x])
    (K : Matrix (WordIdx (pdim Φ σ) wo) (WordIdx (pdim Φ σ) wi) ℂ)
    (hR : ∀ i r r', posOp wo (PosFam.single 0 (letterOps Acts Srow i r r')) * K =
      K * posOp wi (PosFam.single 0 (letterOps Acts Srow i r r')))
    (hC : ∀ i r r', posOp wo (PosFam.single 0 (letterOps Acts Scol i r r')) * K =
      K * posOp wi (PosFam.single 0 (letterOps Acts Scol i r r')))
    (Qo Qi : ℕ → ∀ y : Fin n, Fin (pdim Φ σ y) → Prop)
    (hnz : ∀ o i, K o i ≠ 0 → WordIn Qo wo o ∧ WordIn Qi wi i)
    (hkRx : SlotKeeps tup x (Srow x hX) ⟨0, by omega⟩) (hkCx : SlotKeeps tup x (Scol x hX) ⟨3, by omega⟩)
    (hunit : ∀ t t', tupT Φ σ s tup x t ⟨if b then 1 else 2, by split <;> omega⟩ =
      tupT Φ σ s tup x t' ⟨if b then 1 else 2, by split <;> omega⟩)
    (hbRx : ∀ m, IdxStrand tup x (Srow x hX) ⟨0, by omega⟩ (Qo m x) ∧
      IdxStrand tup x (Srow x hX) ⟨0, by omega⟩ (Qi m x))
    (hbCx : ∀ m, IdxStrand tup x (Scol x hX) ⟨3, by omega⟩ (Qo m x) ∧
      IdxStrand tup x (Scol x hX) ⟨3, by omega⟩ (Qi m x))
    (hinjx : ∀ m, TupInj tup x (Qo m x) ∧ TupInj tup x (Qi m x)) :
    KeyedBy (· = c) (readerPos crd (s x)) (fun o i => K o i)
      (fun o => toListS s wo (tupCoords Φ σ crd s gr tup wo o))
      (fun i => toListS s wi (tupCoords Φ σ crd s gr tup wi i)) := by
  subst hwo hwi
  have h0 : 0 < ([x] : List (Fin n)).length := by simp
  set SRo := wordShift Acts Srow [x] 0 h0 hX
  set SCo := wordShift Acts Scol [x] 0 h0 hX
  have hRc : OpCommute SRo SRo K := fun i r r' => by
    have e := hR i r r'
    rw [posOp_single_op Acts Srow i r r' [x] 0 h0 hX] at e
    exact e
  have hCc : OpCommute SCo SCo K := fun i r r' => by
    have e := hC i r r'
    rw [posOp_single_op Acts Scol i r r' [x] 0 h0 hX] at e
    exact e
  let ix : Fin (s x) → WordIdx (pdim Φ σ) [x] × WordIdx (pdim Φ σ) [x] → Fin B :=
    fun j e => if j.val = 0 then SRo.idx e.2 else SCo.idx e.2
  let mv : Fin (s x) → WordIdx (pdim Φ σ) [x] × WordIdx (pdim Φ σ) [x] → Fin B →
      WordIdx (pdim Φ σ) [x] × WordIdx (pdim Φ σ) [x] :=
    fun j e r => if j.val = 0 then (SRo.set e.1 r, SRo.set e.2 r) else (SCo.set e.1 r, SCo.set e.2 r)
  have hlv : ∀ e : WordIdx (pdim Φ σ) [x] × WordIdx (pdim Φ σ) [x], K e.1 e.2 ≠ 0 →
      SRo.live e.1 = true ∧ SRo.live e.2 = true ∧ SCo.live e.1 = true ∧ SCo.live e.2 = true := fun e he => by
    obtain ⟨⟨hq₁, -⟩, hqi, -⟩ := hnz _ _ he
    exact ⟨(hbRx 0).1.live _ hq₁, (hbRx 0).2.live _ hqi, (hbCx 0).1.live _ hq₁, (hbCx 0).2.live _ hqi⟩
  have hval : ∀ (j : Fin (s x)) e r, (j.val = 0 ∨ j.val = 3) → K e.1 e.2 ≠ 0 →
      K (mv j e r).1 (mv j e r).2 = K e.1 e.2 := by
    intro j e r hj he
    by_cases h0j : j.val = 0
    · simp only [mv, h0j, ↓reduceIte]
      obtain ⟨hb, hx⟩ := hRc.support he (hlv e he).1
      exact hRc.shift hb hx r (hlv e he).1 (hlv e he).2.1
    · simp only [mv, h0j, ↓reduceIte]
      obtain ⟨hb, hx⟩ := hCc.support he (hlv e he).2.2.1
      exact hCc.shift hb hx r (hlv e he).2.2.1 (hlv e he).2.2.2
  refine keyedBy_of_moves_inj (mov := fun j => j.val = 0 ∨ j.val = 3) (ix := ix) (mv := mv)
    ⟨by rw [hc]; cases b <;> simp, fun j e r hj he => ?_, hval, fun j e r hj he => ?_, fun j j' e r hj hj' => ?_,
      fun j e e' hj he he' hix => ?_, fun j e e' hj hjc he he' => ?_⟩ ?_
  · rw [hval j e r hj he]
    exact he
  · by_cases h0j : j.val = 0
    · simp only [ix, mv, h0j, ↓reduceIte]
      exact SRo.idx_set e.2 r (hlv e he).2.1
    · simp only [ix, mv, h0j, ↓reduceIte]
      exact SCo.idx_set e.2 r (hlv e he).2.2.2
  · obtain ⟨⟨t₁, u⟩, ⟨t, u'⟩⟩ := e
    rw [readerPos_coords crd x, readerPos_coords crd x]
    by_cases h0j : j.val = 0
    · simp only [mv, h0j, ↓reduceIte]
      have hk : j' ≠ ⟨0, by omega⟩ := fun h => hj' (Fin.ext (by rw [h, h0j]))
      exact Prod.ext (hkRx t₁ r j' hk) (hkRx t r j' hk)
    · simp only [mv, h0j, ↓reduceIte]
      have h3 : j.val = 3 := hj.resolve_left h0j
      have hk : j' ≠ ⟨3, by omega⟩ := fun h => hj' (Fin.ext (by rw [h, h3]))
      exact Prod.ext (hkCx t₁ r j' hk) (hkCx t r j' hk)
  · obtain ⟨⟨t₁, u⟩, ⟨t, u'⟩⟩ := e
    obtain ⟨⟨t₁', v⟩, ⟨t', v'⟩⟩ := e'
    obtain ⟨⟨hq₁, -⟩, hqi, -⟩ := hnz _ _ he
    obtain ⟨⟨hq₁', -⟩, hqi', -⟩ := hnz _ _ he'
    rw [readerPos_coords crd x, readerPos_coords crd x]
    by_cases h0j : j.val = 0
    · have hj0 : j = ⟨0, by rw [hsx]; norm_num⟩ := Fin.ext h0j
      have hx : (Srow x hX).idx t = (Srow x hX).idx t' := by
        have e := hix
        simp only [ix, h0j, ↓reduceIte] at e
        exact e
      have hc₁ := (hRc.support he ((hbRx 0).1.live _ hq₁)).2
      have hc₂ := (hRc.support he' ((hbRx 0).1.live _ hq₁')).2
      rw [hj0]
      exact Prod.ext ((hbRx 0).1.strand t₁ t₁' hq₁ hq₁' ((hc₁.trans hx).trans hc₂.symm))
        ((hbRx 0).2.strand t t' hqi hqi' hx)
    · have h3j : j.val = 3 := hj.resolve_left h0j
      have hj3 : j = ⟨3, by rw [hsx]; norm_num⟩ := Fin.ext h3j
      have hx : (Scol x hX).idx t = (Scol x hX).idx t' := by
        have e := hix
        simp only [ix, h0j, ↓reduceIte] at e
        exact e
      have hc₁ := (hCc.support he ((hbCx 0).1.live _ hq₁)).2
      have hc₂ := (hCc.support he' ((hbCx 0).1.live _ hq₁')).2
      rw [hj3]
      exact Prod.ext ((hbCx 0).1.strand t₁ t₁' hq₁ hq₁' ((hc₁.trans hx).trans hc₂.symm))
        ((hbCx 0).2.strand t t' hqi hqi' hx)
  · obtain ⟨⟨t₁, u⟩, ⟨t, u'⟩⟩ := e
    obtain ⟨⟨t₁', v⟩, ⟨t', v'⟩⟩ := e'
    rw [readerPos_coords crd x, readerPos_coords crd x]
    have hju : j = ⟨if b then 1 else 2, by split <;> omega⟩ := Fin.ext (by
      have h1 : j.val ≠ c.val := fun h => hjc (Fin.ext h)
      rw [hc] at h1
      have := j.isLt
      cases b <;> simp at h1 hj ⊢ <;> omega)
    rw [hju]
    exact Prod.ext (hunit t₁ t₁') (hunit t t')
  · rintro ⟨t₁, u⟩ ⟨t, u'⟩ ⟨t₁', v⟩ ⟨t', v'⟩ he he' hp
    obtain ⟨⟨hq₁, -⟩, hqi, -⟩ := hnz _ _ he
    obtain ⟨⟨hq₁', -⟩, hqi', -⟩ := hnz _ _ he'
    have k₁ : tupT Φ σ s tup x t₁ = tupT Φ σ s tup x t₁' := funext fun j => by
      have e := hp j
      rw [readerPos_coords crd x, readerPos_coords crd x] at e
      exact (Prod.mk.inj e).1
    have k : tupT Φ σ s tup x t = tupT Φ σ s tup x t' := funext fun j => by
      have e := hp j
      rw [readerPos_coords crd x, readerPos_coords crd x] at e
      exact (Prod.mk.inj e).2
    obtain rfl := (hinjx 0).1 t₁ t₁' hq₁ hq₁' k₁
    obtain rfl := (hinjx 0).2 t t' hqi hqi' k
    exact ⟨rfl, rfl⟩

end Ports

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
