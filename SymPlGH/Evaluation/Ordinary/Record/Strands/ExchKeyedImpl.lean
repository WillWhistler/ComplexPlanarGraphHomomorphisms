module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.MatrixUnitPortKeys
public import SymPlGH.Evaluation.Ordinary.Record.Strands.MatrixUnitImplementers

/-!
# Keyed blocks of the line exchanges and the line endpoints with implementers

Removing the implementing matrices leaves just the multiplicity map; a line endpoint on $X$ satisfies
$za=\alpha(a)z$, and after removing the implementer it commutes with every matrix unit; at a line endpoint the two
slots are connected by the endpoint matrix, and at a line exchange both sides are followed through their implementing
matrices between the two chosen frames (Lemma 17.27).

The isomorphisms of the neutral algebras along a line permute the blocks. With the implementers removed the block of a
line exchange commutes with the units of its `X`, the blocks of the output the images of those of the input; its nonzero
entries are then keyed at the multiplicity strand of the `X` (`exch_keyedMB`), and so for the endpoints
(`evenField_keyedMB`, `oddField_keyedMB`, `oddLeaf_keyedMB`). Under the identity block maps these are the keyed blocks
without block maps.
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

/-- **The nonzero entries of a line exchange are keyed at the letter of the multiplicity strands of its `X`, with block
maps** (Lemma 17.27; `b` the
orientation): when the row units of the `X` at the output at the image blocks of `eR` and those of the input at the
blocks commute with the block (`hR`), the column units too through `eC` (`hC`), the
nonzero entries have their coordinates in sets (`hnz`) on which the slots fix their strands and the tuples fix the
coordinates, the slots keep the other strands, the unit strand of `X` is constant (`hunit`) and the line sits on the
zero tuple (`hz`). -/
theorem exch_keyedMB (b : Bool) (eR eC : Blk ≃ Blk) (x z : Fin n) (hX : Acts x) (hsx : s x = 4) (hsz : s z = 2)
    (hz : ∀ t (j : Fin (s z)), tupT Φ σ s tup z t j = 0) {wo wi : List (Fin n)} (hwo : wo = [x, z])
    (hwi : wi = [z, x]) (K : Matrix (WordIdx (pdim Φ σ) wo) (WordIdx (pdim Φ σ) wi) ℂ)
    (hR : ∀ i r r', posOp wo (PosFam.single 0 (letterOps Acts Srow (eR i) r r')) * K =
      K * posOp wi (PosFam.single 1 (letterOps Acts Srow i r r')))
    (hC : ∀ i r r', posOp wo (PosFam.single 0 (letterOps Acts Scol (eC i) r r')) * K =
      K * posOp wi (PosFam.single 1 (letterOps Acts Scol i r r')))
    (Qo Qi : ℕ → ∀ y : Fin n, Fin (pdim Φ σ y) → Prop)
    (hnz : ∀ o i, K o i ≠ 0 → WordIn Qo wo o ∧ WordIn Qi wi i)
    (hkRx : SlotKeeps tup x (Srow x hX) ⟨0, by omega⟩) (hkCx : SlotKeeps tup x (Scol x hX) ⟨3, by omega⟩)
    (hunit : ∀ t t', tupT Φ σ s tup x t ⟨if b then 1 else 2, by split <;> omega⟩ =
      tupT Φ σ s tup x t' ⟨if b then 1 else 2, by split <;> omega⟩)
    (hbRx : ∀ m, IdxStrand tup x (Srow x hX) ⟨0, by omega⟩ (Qo m x) ∧
      IdxStrand tup x (Srow x hX) ⟨0, by omega⟩ (Qi m x))
    (hbCx : ∀ m, IdxStrand tup x (Scol x hX) ⟨3, by omega⟩ (Qo m x) ∧
      IdxStrand tup x (Scol x hX) ⟨3, by omega⟩ (Qi m x))
    (hinjx : ∀ m, TupInj tup x (Qo m x) ∧ TupInj tup x (Qi m x))
    (hinjz : ∀ m, TupInj tup z (Qo m z) ∧ TupInj tup z (Qi m z)) :
    KeyedBy (· = if b then 2 else 1) (exchPos crd) (fun o i => K o i)
      (fun o => toListS s wo (tupCoords Φ σ crd s gr tup wo o))
      (fun i => toListS s wi (tupCoords Φ σ crd s gr tup wi i)) := by
  subst hwo hwi
  have h0 : 0 < ([x, z] : List (Fin n)).length := by simp
  have h1 : 1 < ([z, x] : List (Fin n)).length := by simp
  set SRo := (wordShift Acts Srow [x, z] 0 h0 hX).reblk eR
  set SRi := wordShift Acts Srow [z, x] 1 h1 hX
  set SCo := (wordShift Acts Scol [x, z] 0 h0 hX).reblk eC
  set SCi := wordShift Acts Scol [z, x] 1 h1 hX
  have hRc : OpCommute SRo SRi K := fun i r r' => by
    have e := hR i r r'
    rw [posOp_single_op Acts Srow (eR i) r r' [x, z] 0 h0 hX, posOp_single_op Acts Srow i r r' [z, x] 1 h1 hX] at e
    rw [IdxShift.op_reblk]
    exact e
  have hCc : OpCommute SCo SCi K := fun i r r' => by
    have e := hC i r r'
    rw [posOp_single_op Acts Scol (eC i) r r' [x, z] 0 h0 hX, posOp_single_op Acts Scol i r r' [z, x] 1 h1 hX] at e
    rw [IdxShift.op_reblk]
    exact e
  have hfin4 : ∀ j : Fin (s x), j = ⟨0, by omega⟩ ∨ j = ⟨1, by omega⟩ ∨ j = ⟨2, by omega⟩ ∨ j = ⟨3, by omega⟩ :=
    fun j => by
      rcases (by omega : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3) with h | h | h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
      · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))
  let ix : Fin 6 → WordIdx (pdim Φ σ) [x, z] × WordIdx (pdim Φ σ) [z, x] → Fin B :=
    ![fun e => SRi.idx e.2, fun e => SRi.idx e.2, fun e => SRi.idx e.2, fun e => SCi.idx e.2, fun e => SRi.idx e.2,
      fun e => SRi.idx e.2]
  let mv : Fin 6 → WordIdx (pdim Φ σ) [x, z] × WordIdx (pdim Φ σ) [z, x] → Fin B →
      WordIdx (pdim Φ σ) [x, z] × WordIdx (pdim Φ σ) [z, x] :=
    ![fun e r => (SRo.set e.1 r, SRi.set e.2 r), fun e _ => e, fun e _ => e, fun e r => (SCo.set e.1 r, SCi.set e.2 r),
      fun e _ => e, fun e _ => e]
  have hlv : ∀ e : WordIdx (pdim Φ σ) [x, z] × WordIdx (pdim Φ σ) [z, x], K e.1 e.2 ≠ 0 →
      SRo.live e.1 = true ∧ SRi.live e.2 = true ∧ SCo.live e.1 = true ∧ SCi.live e.2 = true := fun e he => by
    obtain ⟨⟨hq₁, -, -⟩, -, hqi, -⟩ := hnz _ _ he
    exact ⟨(hbRx 0).1.live _ hq₁, (hbRx 1).2.live _ hqi, (hbCx 0).1.live _ hq₁, (hbCx 1).2.live _ hqi⟩
  have hval : ∀ (j : Fin 6) e r, (j = 0 ∨ j = 3) → K e.1 e.2 ≠ 0 → K (mv j e r).1 (mv j e r).2 = K e.1 e.2 := by
    intro j e r hj he
    rcases hj with rfl | rfl
    · obtain ⟨hb, hx⟩ := hRc.support he (hlv e he).1
      exact hRc.shift hb hx r (hlv e he).1 (hlv e he).2.1
    · obtain ⟨hb, hx⟩ := hCc.support he (hlv e he).2.2.1
      exact hCc.shift hb hx r (hlv e he).2.2.1 (hlv e he).2.2.2
  refine keyedBy_of_moves_inj (mov := fun j => j = 0 ∨ j = 3) (ix := ix) (mv := mv)
    ⟨by cases b <;> simp, fun j e r hj he => ?_, hval, fun j e r hj he => ?_, fun j j' e r hj hj' => ?_,
      fun j e e' hj he he' hix => ?_, fun j e e' hj hjc he he' => ?_⟩ ?_
  · rw [hval j e r hj he]
    exact he
  · rcases hj with rfl | rfl
    · exact SRi.idx_set e.2 r (hlv e he).2.1
    · exact SCi.idx_set e.2 r (hlv e he).2.2.2
  · obtain ⟨⟨t₁, w₁, u⟩, ⟨w, t, u'⟩⟩ := e
    rw [exchPos_coords crd x z hsx hsz, exchPos_coords crd x z hsx hsz]
    rcases hj with rfl | rfl <;> fin_cases j'
    all_goals first
      | exact absurd rfl hj'
      | exact Prod.ext (hkRx t₁ r _ (by simp)) (hkRx t r _ (by simp))
      | exact Prod.ext (hkCx t₁ r _ (by simp)) (hkCx t r _ (by simp))
      | exact Prod.ext rfl rfl
  · obtain ⟨⟨t₁, w₁, u⟩, ⟨w, t, u'⟩⟩ := e
    obtain ⟨⟨t₁', w₁', v⟩, ⟨w', t', v'⟩⟩ := e'
    obtain ⟨⟨hq₁, -, -⟩, -, hqi, -⟩ := hnz _ _ he
    obtain ⟨⟨hq₁', -, -⟩, -, hqi', -⟩ := hnz _ _ he'
    rw [exchPos_coords crd x z hsx hsz, exchPos_coords crd x z hsx hsz]
    rcases hj with rfl | rfl
    · have hc := (hRc.support he ((hbRx 0).1.live _ hq₁)).2
      have hc' := (hRc.support he' ((hbRx 0).1.live _ hq₁')).2
      have hx : (Srow x hX).idx t = (Srow x hX).idx t' := hix
      exact Prod.ext ((hbRx 0).1.strand t₁ t₁' hq₁ hq₁' ((hc.trans hx).trans hc'.symm))
        ((hbRx 1).2.strand t t' hqi hqi' hx)
    · have hc := (hCc.support he ((hbCx 0).1.live _ hq₁)).2
      have hc' := (hCc.support he' ((hbCx 0).1.live _ hq₁')).2
      have hx : (Scol x hX).idx t = (Scol x hX).idx t' := hix
      exact Prod.ext ((hbCx 0).1.strand t₁ t₁' hq₁ hq₁' ((hc.trans hx).trans hc'.symm))
        ((hbCx 1).2.strand t t' hqi hqi' hx)
  · obtain ⟨⟨t₁, w₁, u⟩, ⟨w, t, u'⟩⟩ := e
    obtain ⟨⟨t₁', w₁', v⟩, ⟨w', t', v'⟩⟩ := e'
    rw [exchPos_coords crd x z hsx hsz, exchPos_coords crd x z hsx hsz]
    fin_cases j
    · exact absurd (Or.inl rfl) hj
    · cases b
      · exact absurd rfl hjc
      · exact Prod.ext (hunit t₁ t₁') (hunit t t')
    · cases b
      · exact Prod.ext (hunit t₁ t₁') (hunit t t')
      · exact absurd rfl hjc
    · exact absurd (Or.inr rfl) hj
    · exact Prod.ext (line_tup_zero z hz _ _ _) (line_tup_zero z hz _ _ _)
    · exact Prod.ext (line_tup_zero z hz _ _ _) (line_tup_zero z hz _ _ _)
  · rintro ⟨t₁, w₁, u⟩ ⟨w, t, u'⟩ ⟨t₁', w₁', v⟩ ⟨w', t', v'⟩ he he' hp
    obtain ⟨⟨hq₁, hqw, -⟩, hqw', hqi, -⟩ := hnz _ _ he
    obtain ⟨⟨hq₁', hqw₂, -⟩, hqw₂', hqi', -⟩ := hnz _ _ he'
    have e0 := hp 0
    have e1 := hp 1
    have e2 := hp 2
    have e3 := hp 3
    rw [exchPos_coords crd x z hsx hsz, exchPos_coords crd x z hsx hsz] at e0 e1 e2 e3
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
      · exact e0.2
      · exact e1.2
      · exact e2.2
      · exact e3.2
    obtain rfl := (hinjx 0).1 t₁ t₁' hq₁ hq₁' k₁
    obtain rfl := (hinjx 1).2 t t' hqi hqi' k
    obtain rfl := (hinjz 1).1 w₁ w₁' hqw hqw₂ (funext fun j => line_tup_zero z hz _ _ j)
    obtain rfl := (hinjz 0).2 w w' hqw' hqw₂' (funext fun j => line_tup_zero z hz _ _ j)
    exact ⟨rfl, rfl⟩

/-- **The nonzero entries of a field insertion are keyed at its endpoint letter, with block maps** (Lemma 17.19): when
the row units and the column units of `A` at the output, at the image blocks of `eR` and `eC`, and at the input commute
with the block (`hR`, `hC`), the nonzero entries have
their coordinates in sets (`hnz`) on which the slots fix their strands and the tuples fix the coordinates, the slots
keep the other strand, and the line sits on the zero tuple (`hz`). -/
theorem evenField_keyedMB (eR eC : Blk ≃ Blk) (z a : Fin n) (hA : Acts a) (hsz : s z = 2) (hsa : s a = 2)
    (hz : ∀ t (j : Fin (s z)), tupT Φ σ s tup z t j = 0) {wo wi : List (Fin n)} (hwo : wo = [a])
    (hwi : wi = [z, a]) (K : Matrix (WordIdx (pdim Φ σ) wo) (WordIdx (pdim Φ σ) wi) ℂ)
    (hR : ∀ i r r', posOp wo (PosFam.single 0 (letterOps Acts Srow (eR i) r r')) * K =
      K * posOp wi (PosFam.single 1 (letterOps Acts Srow i r r')))
    (hC : ∀ i r r', posOp wo (PosFam.single 0 (letterOps Acts Scol (eC i) r r')) * K =
      K * posOp wi (PosFam.single 1 (letterOps Acts Scol i r r')))
    (Qo Qi : ℕ → ∀ y : Fin n, Fin (pdim Φ σ y) → Prop)
    (hnz : ∀ o i, K o i ≠ 0 → WordIn Qo wo o ∧ WordIn Qi wi i)
    (hkRa : SlotKeeps tup a (Srow a hA) ⟨0, by omega⟩) (hkCa : SlotKeeps tup a (Scol a hA) ⟨1, by omega⟩)
    (hbRa : ∀ m, IdxStrand tup a (Srow a hA) ⟨0, by omega⟩ (Qo m a) ∧
      IdxStrand tup a (Srow a hA) ⟨0, by omega⟩ (Qi m a))
    (hbCa : ∀ m, IdxStrand tup a (Scol a hA) ⟨1, by omega⟩ (Qo m a) ∧
      IdxStrand tup a (Scol a hA) ⟨1, by omega⟩ (Qi m a))
    (hinja : ∀ m, TupInj tup a (Qo m a) ∧ TupInj tup a (Qi m a)) (hinjz : ∀ m, TupInj tup z (Qi m z)) :
    KeyedBy (· = 0) (evenFieldPos crd) (fun o i => K o i)
      (fun o => toListS s wo (tupCoords Φ σ crd s gr tup wo o))
      (fun i => toListS s wi (tupCoords Φ σ crd s gr tup wi i)) := by
  subst hwo hwi
  have h0 : 0 < ([a] : List (Fin n)).length := by simp
  have h1 : 1 < ([z, a] : List (Fin n)).length := by simp
  set SRo := (wordShift Acts Srow [a] 0 h0 hA).reblk eR
  set SRi := wordShift Acts Srow [z, a] 1 h1 hA
  set SCo := (wordShift Acts Scol [a] 0 h0 hA).reblk eC
  set SCi := wordShift Acts Scol [z, a] 1 h1 hA
  have hRc : OpCommute SRo SRi K := fun i r r' => by
    have e := hR i r r'
    rw [posOp_single_op Acts Srow (eR i) r r' [a] 0 h0 hA, posOp_single_op Acts Srow i r r' [z, a] 1 h1 hA] at e
    rw [IdxShift.op_reblk]
    exact e
  have hCc : OpCommute SCo SCi K := fun i r r' => by
    have e := hC i r r'
    rw [posOp_single_op Acts Scol (eC i) r r' [a] 0 h0 hA, posOp_single_op Acts Scol i r r' [z, a] 1 h1 hA] at e
    rw [IdxShift.op_reblk]
    exact e
  have hfin2 : ∀ j : Fin (s a), j = ⟨0, by omega⟩ ∨ j = ⟨1, by omega⟩ := fun j => by
    rcases (by omega : j.val = 0 ∨ j.val = 1) with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  let ix : Fin 3 → WordIdx (pdim Φ σ) [a] × WordIdx (pdim Φ σ) [z, a] → Fin B :=
    ![fun e => SRi.idx e.2, fun e => SRi.idx e.2, fun e => SCi.idx e.2]
  let mv : Fin 3 → WordIdx (pdim Φ σ) [a] × WordIdx (pdim Φ σ) [z, a] → Fin B →
      WordIdx (pdim Φ σ) [a] × WordIdx (pdim Φ σ) [z, a] :=
    ![fun e _ => e, fun e r => (SRo.set e.1 r, SRi.set e.2 r), fun e r => (SCo.set e.1 r, SCi.set e.2 r)]
  have hlv : ∀ e : WordIdx (pdim Φ σ) [a] × WordIdx (pdim Φ σ) [z, a], K e.1 e.2 ≠ 0 →
      SRo.live e.1 = true ∧ SRi.live e.2 = true ∧ SCo.live e.1 = true ∧ SCi.live e.2 = true := fun e he => by
    obtain ⟨⟨hq₁, -⟩, -, hqi, -⟩ := hnz _ _ he
    exact ⟨(hbRa 0).1.live _ hq₁, (hbRa 1).2.live _ hqi, (hbCa 0).1.live _ hq₁, (hbCa 1).2.live _ hqi⟩
  have hval : ∀ (j : Fin 3) e r, j ≠ 0 → K e.1 e.2 ≠ 0 → K (mv j e r).1 (mv j e r).2 = K e.1 e.2 := by
    intro j e r hj he
    fin_cases j
    · exact absurd rfl hj
    · obtain ⟨hb, hx⟩ := hRc.support he (hlv e he).1
      exact hRc.shift hb hx r (hlv e he).1 (hlv e he).2.1
    · obtain ⟨hb, hx⟩ := hCc.support he (hlv e he).2.2.1
      exact hCc.shift hb hx r (hlv e he).2.2.1 (hlv e he).2.2.2
  refine keyedBy_of_moves_inj (mov := fun j => j ≠ 0) (ix := ix) (mv := mv)
    ⟨by simp, fun j e r hj he => ?_, hval, fun j e r hj he => ?_, fun j j' e r hj hj' => ?_,
      fun j e e' hj he he' hix => ?_, fun j e e' hj hj0 _ _ => absurd hj0 hj⟩ ?_
  · rw [hval j e r hj he]
    exact he
  · fin_cases j
    · exact absurd rfl hj
    · exact SRi.idx_set e.2 r (hlv e he).2.1
    · exact SCi.idx_set e.2 r (hlv e he).2.2.2
  · obtain ⟨⟨t₁, u⟩, ⟨w, t, u'⟩⟩ := e
    rw [evenFieldPos_coords crd z a hsz hsa, evenFieldPos_coords crd z a hsz hsa]
    fin_cases j <;> fin_cases j'
    all_goals first
      | exact absurd rfl hj
      | exact absurd rfl hj'
      | exact Prod.ext rfl rfl
      | exact Prod.ext (hkRa t₁ r _ (by simp)) (hkRa t r _ (by simp))
      | exact Prod.ext (hkCa t₁ r _ (by simp)) (hkCa t r _ (by simp))
  · obtain ⟨⟨t₁, u⟩, ⟨w, t, u'⟩⟩ := e
    obtain ⟨⟨t₁', v⟩, ⟨w', t', v'⟩⟩ := e'
    obtain ⟨⟨hq₁, -⟩, -, hqi, -⟩ := hnz _ _ he
    obtain ⟨⟨hq₁', -⟩, -, hqi', -⟩ := hnz _ _ he'
    rw [evenFieldPos_coords crd z a hsz hsa, evenFieldPos_coords crd z a hsz hsa]
    fin_cases j
    · exact absurd rfl hj
    · have hc := (hRc.support he ((hbRa 0).1.live _ hq₁)).2
      have hc' := (hRc.support he' ((hbRa 0).1.live _ hq₁')).2
      have hx : (Srow a hA).idx t = (Srow a hA).idx t' := hix
      exact Prod.ext ((hbRa 0).1.strand t₁ t₁' hq₁ hq₁' ((hc.trans hx).trans hc'.symm))
        ((hbRa 1).2.strand t t' hqi hqi' hx)
    · have hc := (hCc.support he ((hbCa 0).1.live _ hq₁)).2
      have hc' := (hCc.support he' ((hbCa 0).1.live _ hq₁')).2
      have hx : (Scol a hA).idx t = (Scol a hA).idx t' := hix
      exact Prod.ext ((hbCa 0).1.strand t₁ t₁' hq₁ hq₁' ((hc.trans hx).trans hc'.symm))
        ((hbCa 1).2.strand t t' hqi hqi' hx)
  · rintro ⟨t₁, u⟩ ⟨w, t, u'⟩ ⟨t₁', v⟩ ⟨w', t', v'⟩ he he' hp
    obtain ⟨⟨hq₁, -⟩, hqw, hqi, -⟩ := hnz _ _ he
    obtain ⟨⟨hq₁', -⟩, hqw', hqi', -⟩ := hnz _ _ he'
    have e1 := hp 1
    have e2 := hp 2
    rw [evenFieldPos_coords crd z a hsz hsa, evenFieldPos_coords crd z a hsz hsa] at e1 e2
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Prod.mk.injEq] at e1 e2
    have k₁ : tupT Φ σ s tup a t₁ = tupT Φ σ s tup a t₁' := funext fun j => by
      rcases hfin2 j with rfl | rfl
      · exact e1.1
      · exact e2.1
    have k : tupT Φ σ s tup a t = tupT Φ σ s tup a t' := funext fun j => by
      rcases hfin2 j with rfl | rfl
      · exact e1.2
      · exact e2.2
    obtain rfl := (hinja 0).1 t₁ t₁' hq₁ hq₁' k₁
    obtain rfl := (hinja 1).2 t t' hqi hqi' k
    obtain rfl := hinjz 0 w w' hqw hqw' (funext fun j => line_tup_zero z hz _ _ j)
    exact ⟨rfl, rfl⟩

/-- **The nonzero entries of an odd field are keyed at the cup letter of the inner strands of its `X`, with block
maps** (Lemma 17.19): when the row units of the output `X`, at the image blocks of `eR`, and of the input `A` commute
with the block (`hR`), the column units too through `eC` (`hC`),
the nonzero entries have their coordinates in sets (`hnz`) on which the slots fix their strands and the tuples fix the
coordinates, the slots keep the other strands, and the line sits on the zero tuple (`hz`). -/
theorem oddField_keyedMB (eR eC : Blk ≃ Blk) (z a x : Fin n) (hA : Acts a) (hX : Acts x) (hsz : s z = 2)
    (hsa : s a = 2) (hsx : s x = 4)
    (hz : ∀ t (j : Fin (s z)), tupT Φ σ s tup z t j = 0) {wo wi : List (Fin n)} (hwo : wo = [x])
    (hwi : wi = [z, a]) (K : Matrix (WordIdx (pdim Φ σ) wo) (WordIdx (pdim Φ σ) wi) ℂ)
    (hR : ∀ i r r', posOp wo (PosFam.single 0 (letterOps Acts Srow (eR i) r r')) * K =
      K * posOp wi (PosFam.single 1 (letterOps Acts Srow i r r')))
    (hC : ∀ i r r', posOp wo (PosFam.single 0 (letterOps Acts Scol (eC i) r r')) * K =
      K * posOp wi (PosFam.single 1 (letterOps Acts Scol i r r')))
    (Qo Qi : ℕ → ∀ y : Fin n, Fin (pdim Φ σ y) → Prop)
    (hnz : ∀ o i, K o i ≠ 0 → WordIn Qo wo o ∧ WordIn Qi wi i)
    (hkRx : SlotKeeps tup x (Srow x hX) ⟨0, by omega⟩) (hkCx : SlotKeeps tup x (Scol x hX) ⟨3, by omega⟩)
    (hkRa : SlotKeeps tup a (Srow a hA) ⟨0, by omega⟩) (hkCa : SlotKeeps tup a (Scol a hA) ⟨1, by omega⟩)
    (hbRx : ∀ m, IdxStrand tup x (Srow x hX) ⟨0, by omega⟩ (Qo m x))
    (hbCx : ∀ m, IdxStrand tup x (Scol x hX) ⟨3, by omega⟩ (Qo m x))
    (hbRa : ∀ m, IdxStrand tup a (Srow a hA) ⟨0, by omega⟩ (Qi m a))
    (hbCa : ∀ m, IdxStrand tup a (Scol a hA) ⟨1, by omega⟩ (Qi m a))
    (hinjx : ∀ m, TupInj tup x (Qo m x)) (hinja : ∀ m, TupInj tup a (Qi m a)) (hinjz : ∀ m, TupInj tup z (Qi m z)) :
    KeyedBy (· = 3) (oddFieldPos crd) (fun o i => K o i)
      (fun o => toListS s wo (tupCoords Φ σ crd s gr tup wo o))
      (fun i => toListS s wi (tupCoords Φ σ crd s gr tup wi i)) := by
  subst hwo hwi
  have h0 : 0 < ([x] : List (Fin n)).length := by simp
  have h1 : 1 < ([z, a] : List (Fin n)).length := by simp
  set SRo := (wordShift Acts Srow [x] 0 h0 hX).reblk eR
  set SRi := wordShift Acts Srow [z, a] 1 h1 hA
  set SCo := (wordShift Acts Scol [x] 0 h0 hX).reblk eC
  set SCi := wordShift Acts Scol [z, a] 1 h1 hA
  have hRc : OpCommute SRo SRi K := fun i r r' => by
    have e := hR i r r'
    rw [posOp_single_op Acts Srow (eR i) r r' [x] 0 h0 hX, posOp_single_op Acts Srow i r r' [z, a] 1 h1 hA] at e
    rw [IdxShift.op_reblk]
    exact e
  have hCc : OpCommute SCo SCi K := fun i r r' => by
    have e := hC i r r'
    rw [posOp_single_op Acts Scol (eC i) r r' [x] 0 h0 hX, posOp_single_op Acts Scol i r r' [z, a] 1 h1 hA] at e
    rw [IdxShift.op_reblk]
    exact e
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
  let ix : Fin 4 → WordIdx (pdim Φ σ) [x] × WordIdx (pdim Φ σ) [z, a] → Fin B :=
    ![fun e => SRi.idx e.2, fun e => SRi.idx e.2, fun e => SCi.idx e.2, fun e => SRi.idx e.2]
  let mv : Fin 4 → WordIdx (pdim Φ σ) [x] × WordIdx (pdim Φ σ) [z, a] → Fin B →
      WordIdx (pdim Φ σ) [x] × WordIdx (pdim Φ σ) [z, a] :=
    ![fun e _ => e, fun e r => (SRo.set e.1 r, SRi.set e.2 r), fun e r => (SCo.set e.1 r, SCi.set e.2 r),
      fun e _ => e]
  have hlv : ∀ e : WordIdx (pdim Φ σ) [x] × WordIdx (pdim Φ σ) [z, a], K e.1 e.2 ≠ 0 →
      SRo.live e.1 = true ∧ SRi.live e.2 = true ∧ SCo.live e.1 = true ∧ SCi.live e.2 = true := fun e he => by
    obtain ⟨⟨hq₁, -⟩, -, hqi, -⟩ := hnz _ _ he
    exact ⟨(hbRx 0).live _ hq₁, (hbRa 1).live _ hqi, (hbCx 0).live _ hq₁, (hbCa 1).live _ hqi⟩
  have hval : ∀ (j : Fin 4) e r, (j = 1 ∨ j = 2) → K e.1 e.2 ≠ 0 → K (mv j e r).1 (mv j e r).2 = K e.1 e.2 := by
    intro j e r hj he
    rcases hj with rfl | rfl
    · obtain ⟨hb, hx⟩ := hRc.support he (hlv e he).1
      exact hRc.shift hb hx r (hlv e he).1 (hlv e he).2.1
    · obtain ⟨hb, hx⟩ := hCc.support he (hlv e he).2.2.1
      exact hCc.shift hb hx r (hlv e he).2.2.1 (hlv e he).2.2.2
  refine keyedBy_of_moves_inj (mov := fun j => j = 1 ∨ j = 2) (ix := ix) (mv := mv)
    ⟨by simp, fun j e r hj he => ?_, hval, fun j e r hj he => ?_, fun j j' e r hj hj' => ?_,
      fun j e e' hj he he' hix => ?_, fun j e e' hj hjc he he' => ?_⟩ ?_
  · rw [hval j e r hj he]
    exact he
  · rcases hj with rfl | rfl
    · exact SRi.idx_set e.2 r (hlv e he).2.1
    · exact SCi.idx_set e.2 r (hlv e he).2.2.2
  · obtain ⟨⟨t₁, u⟩, ⟨w, t, u'⟩⟩ := e
    rw [oddFieldPos_coords crd z a x hsz hsa hsx, oddFieldPos_coords crd z a x hsz hsa hsx]
    rcases hj with rfl | rfl <;> fin_cases j'
    all_goals first
      | exact absurd rfl hj'
      | exact Prod.ext rfl rfl
      | exact Prod.ext (hkRx t₁ r _ (by simp)) (hkRa t r _ (by simp))
      | exact Prod.ext (hkCx t₁ r _ (by simp)) (hkCa t r _ (by simp))
      | exact Prod.ext (hkRx t₁ r _ (by simp)) (hkRx t₁ r _ (by simp))
      | exact Prod.ext (hkCx t₁ r _ (by simp)) (hkCx t₁ r _ (by simp))
  · obtain ⟨⟨t₁, u⟩, ⟨w, t, u'⟩⟩ := e
    obtain ⟨⟨t₁', v⟩, ⟨w', t', v'⟩⟩ := e'
    obtain ⟨⟨hq₁, -⟩, -, hqi, -⟩ := hnz _ _ he
    obtain ⟨⟨hq₁', -⟩, -, hqi', -⟩ := hnz _ _ he'
    rw [oddFieldPos_coords crd z a x hsz hsa hsx, oddFieldPos_coords crd z a x hsz hsa hsx]
    rcases hj with rfl | rfl
    · have hc := (hRc.support he ((hbRx 0).live _ hq₁)).2
      have hc' := (hRc.support he' ((hbRx 0).live _ hq₁')).2
      have hx : (Srow a hA).idx t = (Srow a hA).idx t' := hix
      exact Prod.ext ((hbRx 0).strand t₁ t₁' hq₁ hq₁' ((hc.trans hx).trans hc'.symm))
        ((hbRa 1).strand t t' hqi hqi' hx)
    · have hc := (hCc.support he ((hbCx 0).live _ hq₁)).2
      have hc' := (hCc.support he' ((hbCx 0).live _ hq₁')).2
      have hx : (Scol a hA).idx t = (Scol a hA).idx t' := hix
      exact Prod.ext ((hbCx 0).strand t₁ t₁' hq₁ hq₁' ((hc.trans hx).trans hc'.symm))
        ((hbCa 1).strand t t' hqi hqi' hx)
  · obtain ⟨⟨t₁, u⟩, ⟨w, t, u'⟩⟩ := e
    obtain ⟨⟨t₁', v⟩, ⟨w', t', v'⟩⟩ := e'
    rw [oddFieldPos_coords crd z a x hsz hsa hsx, oddFieldPos_coords crd z a x hsz hsa hsx]
    fin_cases j
    · exact Prod.ext (line_tup_zero z hz _ _ _) (line_tup_zero z hz _ _ _)
    · exact absurd (Or.inl rfl) hj
    · exact absurd (Or.inr rfl) hj
    · exact absurd rfl hjc
  · rintro ⟨t₁, u⟩ ⟨w, t, u'⟩ ⟨t₁', v⟩ ⟨w', t', v'⟩ he he' hp
    obtain ⟨⟨hq₁, -⟩, hqw, hqi, -⟩ := hnz _ _ he
    obtain ⟨⟨hq₁', -⟩, hqw', hqi', -⟩ := hnz _ _ he'
    have e1 := hp 1
    have e2 := hp 2
    have e3 := hp 3
    rw [oddFieldPos_coords crd z a x hsz hsa hsx, oddFieldPos_coords crd z a x hsz hsa hsx] at e1 e2 e3
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, Prod.mk.injEq] at e1 e2 e3
    have k₁ : tupT Φ σ s tup x t₁ = tupT Φ σ s tup x t₁' := funext fun j => by
      rcases hfin4 j with rfl | rfl | rfl | rfl
      · exact e1.1
      · exact e3.2
      · exact e3.1
      · exact e2.1
    have k : tupT Φ σ s tup a t = tupT Φ σ s tup a t' := funext fun j => by
      rcases hfin2 j with rfl | rfl
      · exact e1.2
      · exact e2.2
    obtain rfl := hinjx 0 t₁ t₁' hq₁ hq₁' k₁
    obtain rfl := hinja 1 t t' hqi hqi' k
    obtain rfl := hinjz 0 w w' hqw hqw' (funext fun j => line_tup_zero z hz _ _ j)
    exact ⟨rfl, rfl⟩

omit [DecidableEq Blk] in
/-- **Relabelling the blocks of the first of two independent slots keeps them independent.** -/
theorem _root_.SymPlGH.Evaluation.Ordinary.TypedRecord.IdxShift.Indep.reblk_left {O : Type}
    {S T : IdxShift O Blk B} (h : IdxShift.Indep S T) (e : Blk ≃ Blk) :
    IdxShift.Indep (S.reblk e) T where
  live_set := h.live_set
  live_set' := h.live_set'
  blk_set o r := by simp only [IdxShift.reblk, h.blk_set]
  idx_set := h.idx_set
  blk_set' := h.blk_set'
  idx_set' := h.idx_set'
  comm := h.comm

/-- **The nonzero entries of an odd leaf are keyed at the cap letter of the inner strands of its `X`, with a block
map** (Lemma 17.19): when the row units of the `X` at the image blocks of `eL` and its column units act alike after
the block, the second reversed (`hP`), the
nonzero entries have their coordinates in sets (`hnz`) on which the slots fix their strands and the tuples fix the
coordinates, the slots of a letter are independent (`hind`) and keep the other strands, and the line sits on the zero
tuple (`hz`). -/
theorem oddLeaf_keyedMB (eL : Blk ≃ Blk) (z x : Fin n) (hX : Acts x) (hsz : s z = 2) (hsx : s x = 4)
    (hz : ∀ t (j : Fin (s z)), tupT Φ σ s tup z t j = 0) {wo wi : List (Fin n)} (hwo : wo = [])
    (hwi : wi = [z, x]) (K : Matrix (WordIdx (pdim Φ σ) wo) (WordIdx (pdim Φ σ) wi) ℂ)
    (hP : ∀ i r r', K * posOp wi (PosFam.single 1 (letterOps Acts Srow (eL i) r r')) =
      K * posOp wi (PosFam.single 1 (letterOps Acts Scol i r' r)))
    (hind : ∀ y (h h' : Acts y), IdxShift.Indep (Srow y h) (Scol y h'))
    (Qi : ℕ → ∀ y : Fin n, Fin (pdim Φ σ y) → Prop)
    (hnz : ∀ o i, K o i ≠ 0 → WordIn Qi wi i)
    (hkRx : SlotKeeps tup x (Srow x hX) ⟨0, by omega⟩) (hkCx : SlotKeeps tup x (Scol x hX) ⟨3, by omega⟩)
    (hbRx : ∀ m, IdxStrand tup x (Srow x hX) ⟨0, by omega⟩ (Qi m x))
    (hbCx : ∀ m, IdxStrand tup x (Scol x hX) ⟨3, by omega⟩ (Qi m x))
    (hinjx : ∀ m, TupInj tup x (Qi m x)) (hinjz : ∀ m, TupInj tup z (Qi m z)) :
    KeyedBy (· = 1) (oddLeafPos crd) (fun o i => K o i)
      (fun o => toListS s wo (tupCoords Φ σ crd s gr tup wo o))
      (fun i => toListS s wi (tupCoords Φ σ crd s gr tup wi i)) := by
  subst hwo hwi
  have h1 : 1 < ([z, x] : List (Fin n)).length := by simp
  set SR := (wordShift Acts Srow [z, x] 1 h1 hX).reblk eL
  set SC := wordShift Acts Scol [z, x] 1 h1 hX
  have hPc : OpPairedIn SR SC K := fun i r r' => by
    have e := hP i r r'
    rw [posOp_single_op Acts Srow (eL i) r r' [z, x] 1 h1 hX, posOp_single_op Acts Scol i r' r [z, x] 1 h1 hX] at e
    rw [IdxShift.op_reblk]
    exact e
  have hInd : IdxShift.Indep SR SC :=
    (wordShift_indep_same Acts Srow Scol hind [z, x] 1 h1 hX hX).reblk_left eL
  have hfin4 : ∀ j : Fin (s x), j = ⟨0, by omega⟩ ∨ j = ⟨1, by omega⟩ ∨ j = ⟨2, by omega⟩ ∨ j = ⟨3, by omega⟩ :=
    fun j => by
      rcases (by omega : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3) with h | h | h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
      · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))
  let ix : Fin 3 → WordIdx (pdim Φ σ) ([] : List (Fin n)) × WordIdx (pdim Φ σ) [z, x] → Fin B :=
    fun _ e => SR.idx e.2
  let mv : Fin 3 → WordIdx (pdim Φ σ) ([] : List (Fin n)) × WordIdx (pdim Φ σ) [z, x] → Fin B →
      WordIdx (pdim Φ σ) ([] : List (Fin n)) × WordIdx (pdim Φ σ) [z, x] :=
    fun _ e r => (e.1, SR.set (SC.set e.2 r) r)
  have hlv : ∀ e : WordIdx (pdim Φ σ) ([] : List (Fin n)) × WordIdx (pdim Φ σ) [z, x], K e.1 e.2 ≠ 0 →
      SR.live e.2 = true ∧ SC.live e.2 = true := fun e he => by
    obtain ⟨-, hqi, -⟩ := hnz _ _ he
    exact ⟨(hbRx 1).live _ hqi, (hbCx 1).live _ hqi⟩
  have hval : ∀ (j : Fin 3) e r, j = 2 → K e.1 e.2 ≠ 0 → K (mv j e r).1 (mv j e r).2 = K e.1 e.2 := by
    intro j e r _ he
    obtain ⟨hb, hx⟩ := hPc.support he (hlv e he).1
    exact hPc.shift hInd hb hx r (hlv e he).1 (hlv e he).2
  refine keyedBy_of_moves_inj (mov := fun j => j = 2) (ix := ix) (mv := mv)
    ⟨by simp, fun j e r hj he => ?_, hval, fun j e r _ he => SR.idx_set _ r ((hInd.live_set _ _).trans (hlv e he).1),
      fun j j' e r hj hj' => ?_,
      fun j e e' hj he he' hix => ?_, fun j e e' hj hjc he he' => ?_⟩ ?_
  · rw [hval j e r hj he]
    exact he
  · obtain ⟨u, ⟨w, t, u'⟩⟩ := e
    subst hj
    rw [oddLeafPos_coords crd z x hsz hsx, oddLeafPos_coords crd z x hsz hsx]
    fin_cases j'
    · exact Prod.ext rfl rfl
    · exact Prod.ext ((hkRx _ r _ (by simp)).trans (hkCx t r _ (by simp)))
        ((hkRx _ r _ (by simp)).trans (hkCx t r _ (by simp)))
    · exact absurd rfl hj'
  · obtain ⟨u, ⟨w, t, u'⟩⟩ := e
    obtain ⟨v, ⟨w', t', v'⟩⟩ := e'
    obtain ⟨-, hqi, -⟩ := hnz _ _ he
    obtain ⟨-, hqi', -⟩ := hnz _ _ he'
    subst hj
    rw [oddLeafPos_coords crd z x hsz hsx, oddLeafPos_coords crd z x hsz hsx]
    have hp := (hPc.support he ((hbRx 1).live _ hqi)).2
    have hp' := (hPc.support he' ((hbRx 1).live _ hqi')).2
    have hx : (Srow x hX).idx t = (Srow x hX).idx t' := hix
    exact Prod.ext ((hbCx 1).strand t t' hqi hqi' ((hp.symm.trans hx).trans hp'))
      ((hbRx 1).strand t t' hqi hqi' hx)
  · obtain ⟨u, ⟨w, t, u'⟩⟩ := e
    obtain ⟨v, ⟨w', t', v'⟩⟩ := e'
    rw [oddLeafPos_coords crd z x hsz hsx, oddLeafPos_coords crd z x hsz hsx]
    fin_cases j
    · exact Prod.ext (line_tup_zero z hz _ _ _) (line_tup_zero z hz _ _ _)
    · exact absurd rfl hjc
    · exact absurd rfl hj
  · rintro u ⟨w, t, u'⟩ v ⟨w', t', v'⟩ he he' hp
    obtain ⟨hqw, hqi, -⟩ := hnz _ _ he
    obtain ⟨hqw', hqi', -⟩ := hnz _ _ he'
    have e1 := hp 1
    have e2 := hp 2
    rw [oddLeafPos_coords crd z x hsz hsx, oddLeafPos_coords crd z x hsz hsx] at e1 e2
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Prod.mk.injEq] at e1 e2
    have k : tupT Φ σ s tup x t = tupT Φ σ s tup x t' := funext fun j => by
      rcases hfin4 j with rfl | rfl | rfl | rfl
      · exact e2.2
      · exact e1.2
      · exact e1.1
      · exact e2.1
    obtain rfl := hinjx 1 t t' hqi hqi' k
    obtain rfl := hinjz 0 w w' hqw hqw' (funext fun j => line_tup_zero z hz _ _ j)
    exact ⟨rfl, rfl⟩

end Ports

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
