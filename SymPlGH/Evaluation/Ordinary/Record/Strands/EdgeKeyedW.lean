module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.ImplKeyedCut
public import SymPlGH.Evaluation.Ordinary.Record.Strands.ImplProdForm
public import SymPlGH.Evaluation.Ordinary.Record.Strands.ImplKeyedOne

/-!
# Keyed blocks of an edge through its two implementers

See Lemmas 17.20 and 17.27. `E_ij ⊗ u ↦ W E_ji V^* ⊗ T u`.

When the units of the row slot of the output of an edge carried by the implementer `JΨ` commute with its block against
the units of the column slot of the input, and those of the column slot of the output carried by `JΦ` against the
units of the row slot of the input, the block with the inverse implementers applied is keyed at its carrier
(`edge_keyedMB`, through `opCommute_reduce`); at one pair of blocks on the coordinates the block is the entry of `W`
at the row of the output and the column of the input, times the entry of `V` at the column of the output and the row
of the input, times the reduced block (`implProd_of_reduce`), so it is keyed at the two reversal pairs and the carrier,
with rank one at the reversal pairs (`edge_keyedW`, through `keyed_of_implProd`); the same holds for a line
exchange at the row and the column of its `X` (`exch_keyedW`).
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
  {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ} {Acts : Fin n → Prop} [DecidablePred Acts]
  (Srow Scol : ∀ x, Acts x → IdxShift (Fin (pdim Φ σ x)) Blk B)

/-- **The nonzero entries of an edge through its two implementers are keyed at the reversal pairs and the carrier,
with rank one at the reversal pairs** (Lemmas 17.20 and 17.27): when the row units of the output carried by `JΨ`
commute with the block against the column units of the input (`hW`), the column units of the output carried by `JΦ`
against the row units of the input (`hV`), the slots of the letter are independent (`hind`), the nonzero entries have
their coordinates in sets (`hnz`) closed under the moves of the slots (`hQR`, `hQC`) on which the slots fix their
strands, the tuples fix the coordinates and the blocks are `βR`, `βC` (`hβ`), the slots keep the other strands, the
unit strand is constant (`hunit`), and the row and column strands are injective images of the indices (`htR`, …). -/
theorem edge_keyedW (b : Bool) (JΨ JΦ : UnitImpl Blk B) (x : Fin n) (hX : Acts x) (hsx : s x = 4)
    {wo wi : List (Fin n)} (hwo : wo = [x]) (hwi : wi = [x]) (ho0 : 0 < wo.length) (hi0 : 0 < wi.length)
    (hao : Acts wo[0]) (hai : Acts wi[0]) (K : Matrix (WordIdx (pdim Φ σ) wo) (WordIdx (pdim Φ σ) wi) ℂ)
    (hind : ∀ y (h h' : Acts y), IdxShift.Indep (Srow y h) (Scol y h'))
    (hW : ∀ i p q, JΨ.conj (fun j r s => (wordShift Acts Srow wo 0 ho0 hao).op j r s) i p q * K =
      K * (wordShift Acts Scol wi 0 hi0 hai).op i p q)
    (hV : ∀ i p q, JΦ.conj (fun j r s => (wordShift Acts Scol wo 0 ho0 hao).op j r s) i p q * K =
      K * (wordShift Acts Srow wi 0 hi0 hai).op i p q)
    (Qo Qi : ℕ → ∀ z : Fin n, Fin (pdim Φ σ z) → Prop)
    (hnz : ∀ o i, K o i ≠ 0 → WordIn Qo wo o ∧ WordIn Qi wi i)
    (hQR : ∀ t r, Qo 0 x t → Qo 0 x ((Srow x hX).set t r)) (hQC : ∀ t r, Qo 0 x t → Qo 0 x ((Scol x hX).set t r))
    (βR βC : Blk) (hβ : ∀ t, Qo 0 x t → (Srow x hX).blk t = βR ∧ (Scol x hX).blk t = βC)
    (hkRx : SlotKeeps tup x (Srow x hX) ⟨0, by omega⟩) (hkCx : SlotKeeps tup x (Scol x hX) ⟨3, by omega⟩)
    (hunit : ∀ t t', tupT Φ σ s tup x t ⟨if b then 1 else 2, by split <;> omega⟩ =
      tupT Φ σ s tup x t' ⟨if b then 1 else 2, by split <;> omega⟩)
    (hbRx : ∀ m, IdxStrand tup x (Srow x hX) ⟨0, by omega⟩ (Qo m x) ∧
      IdxStrand tup x (Srow x hX) ⟨0, by omega⟩ (Qi m x))
    (hbCx : ∀ m, IdxStrand tup x (Scol x hX) ⟨3, by omega⟩ (Qo m x) ∧
      IdxStrand tup x (Scol x hX) ⟨3, by omega⟩ (Qi m x))
    (hinjx : ∀ m, TupInj tup x (Qo m x) ∧ TupInj tup x (Qi m x))
    (fR gR fC gC : Fin B → Fin k) (hfRi : Function.Injective fR) (hgRi : Function.Injective gR)
    (hfCi : Function.Injective fC) (hgCi : Function.Injective gC)
    (htR : ∀ t, Qo 0 x t → tupT Φ σ s tup x t ⟨0, by omega⟩ = fR ((Srow x hX).idx t))
    (htC : ∀ t, Qo 0 x t → tupT Φ σ s tup x t ⟨3, by omega⟩ = fC ((Scol x hX).idx t))
    (htRi : ∀ t, Qi 0 x t → tupT Φ σ s tup x t ⟨3, by omega⟩ = gR ((Scol x hX).idx t))
    (htCi : ∀ t, Qi 0 x t → tupT Φ σ s tup x t ⟨0, by omega⟩ = gC ((Srow x hX).idx t)) :
    KeyedBy (fun j => j = 0 ∨ j = (if b then 2 else 1) ∨ j = 3) (edgePos crd) (fun o i => K o i)
        (fun o => toListS s wo (tupCoords Φ σ crd s gr tup wo o))
        (fun i => toListS s wi (tupCoords Φ σ crd s gr tup wi i)) ∧
      KeysSep (fun j => j = 0 ∨ j = (if b then 2 else 1) ∨ j = 3) (if b then 2 else 1) (edgePos crd)
        (fun o i => K o i) (fun o => toListS s wo (tupCoords Φ σ crd s gr tup wo o))
        (fun i => toListS s wi (tupCoords Φ σ crd s gr tup wi i)) := by
  subst hwo hwi
  have h0 : 0 < ([x] : List (Fin n)).length := by simp
  set SRo := wordShift Acts Srow [x] 0 h0 hX
  set SCo := wordShift Acts Scol [x] 0 h0 hX
  set SRi := wordShift Acts Scol [x] 0 h0 hX
  set SCi := wordShift Acts Srow [x] 0 h0 hX
  have hInd : IdxShift.Indep SRo SCo := wordShift_indep_same Acts Srow Scol hind [x] 0 h0 hX hX
  obtain ⟨hK1, hK2⟩ := opCommute_reduce SRo SCo SCi SRi hInd JΨ JΦ K hW hV
  set Kr := SCo.act (fun j => JΦ.Wi (JΦ.blk.symm j)) * (SRo.act (fun j => JΨ.Wi (JΨ.blk.symm j)) * K) with hKr
  set OkO : WordIdx (pdim Φ σ) [x] → Prop := WordIn Qo [x]
  set OkI : WordIdx (pdim Φ σ) [x] → Prop := WordIn Qi [x]
  have hlive : ∀ o, OkO o → SRo.live o = true ∧ SCo.live o = true := fun o ho =>
    ⟨(hbRx 0).1.live o.1 ho.1, (hbCx 0).1.live o.1 ho.1⟩
  have hokR : ∀ o r, OkO o → OkO (SRo.set o r) := fun o r ho => ⟨hQR o.1 r ho.1, ho.2⟩
  have hokC : ∀ o r, OkO o → OkO (SCo.set o r) := fun o r ho => ⟨hQC o.1 r ho.1, ho.2⟩
  have hKok : ∀ o i, Kr o i ≠ 0 → OkO o ∧ OkI i := fun o i h =>
    reduce_ok JΨ JΦ K hInd OkO OkI hokR hokC hnz o i h
  have hKm : ∀ o i, Kr o i ≠ 0 → SRo.idx o = SRi.idx i ∧ SCo.idx o = SCi.idx i := fun o i h =>
    ⟨(hK1.support h (hlive o (hKok o i h).1).1).2, (hK2.support h (hlive o (hKok o i h).1).2).2⟩
  have hK : KeyedBy (· = if b then 2 else 1) (edgePos crd) (fun o i => Kr o i)
      (fun o => toListS s [x] (tupCoords Φ σ crd s gr tup [x] o))
      (fun i => toListS s [x] (tupCoords Φ σ crd s gr tup [x] i)) :=
    edge_keyedMB crd Srow Scol b JΨ.blk JΦ.blk x hX hsx rfl rfl Kr
      (posOp_comm_of_opCommute Acts Scol Srow 0 0 h0 h0 hX hX JΨ.blk Kr hK1)
      (posOp_comm_of_opCommute Acts Srow Scol 0 0 h0 h0 hX hX JΦ.blk Kr hK2) Qo Qi hKok hkRx hkCx hunit hbRx hbCx
      hinjx
  have hdetK : ∀ o i o' i', Kr o i ≠ 0 → Kr o' i' ≠ 0 →
      (∀ j, edgePos crd j (toListS s [x] (tupCoords Φ σ crd s gr tup [x] o))
          (toListS s [x] (tupCoords Φ σ crd s gr tup [x] i)) =
        edgePos crd j (toListS s [x] (tupCoords Φ σ crd s gr tup [x] o'))
          (toListS s [x] (tupCoords Φ σ crd s gr tup [x] i'))) → o = o' ∧ i = i' :=
    fun o i o' i' h h' hp => edge_det crd x hsx rfl rfl Qo Qi hinjx o o' i i' (hKok o i h).1 (hKok o' i' h').1
      (hKok o i h).2 (hKok o' i' h').2 hp
  have hkR : ∀ j, j ≠ 0 → ∀ o i r, OkO o →
      edgePos crd j (toListS s [x] (tupCoords Φ σ crd s gr tup [x] (SRo.set o r)))
          (toListS s [x] (tupCoords Φ σ crd s gr tup [x] i)) =
        edgePos crd j (toListS s [x] (tupCoords Φ σ crd s gr tup [x] o))
          (toListS s [x] (tupCoords Φ σ crd s gr tup [x] i)) := by
    intro j hj o i r _
    rw [edgePos_coords crd x hsx, edgePos_coords crd x hsx]
    fin_cases j
    · exact absurd rfl hj
    all_goals exact Prod.ext (hkRx o.1 r _ (by simp [Fin.ext_iff])) rfl
  have hkC : ∀ j, j ≠ 3 → ∀ o i r, OkO o →
      edgePos crd j (toListS s [x] (tupCoords Φ σ crd s gr tup [x] (SCo.set o r)))
          (toListS s [x] (tupCoords Φ σ crd s gr tup [x] i)) =
        edgePos crd j (toListS s [x] (tupCoords Φ σ crd s gr tup [x] o))
          (toListS s [x] (tupCoords Φ σ crd s gr tup [x] i)) := by
    intro j hj o i r _
    rw [edgePos_coords crd x hsx, edgePos_coords crd x hsx]
    fin_cases j
    all_goals first
      | exact absurd rfl hj
      | exact Prod.ext (hkCx o.1 r _ (by simp [Fin.ext_iff])) rfl
  have hfR : ∀ o i, OkO o → OkI i →
      edgePos crd 0 (toListS s [x] (tupCoords Φ σ crd s gr tup [x] o))
          (toListS s [x] (tupCoords Φ σ crd s gr tup [x] i)) = (fR (SRo.idx o), gR (SRi.idx i)) := by
    intro o i ho hi
    rw [edgePos_coords crd x hsx]
    exact Prod.ext (htR o.1 ho.1) (htRi i.1 hi.1)
  have hfC : ∀ o i, OkO o → OkI i →
      edgePos crd 3 (toListS s [x] (tupCoords Φ σ crd s gr tup [x] o))
          (toListS s [x] (tupCoords Φ σ crd s gr tup [x] i)) = (fC (SCo.idx o), gC (SCi.idx i)) := by
    intro o i ho hi
    rw [edgePos_coords crd x hsx]
    exact Prod.ext (htC o.1 ho.1) (htCi i.1 hi.1)
  have hG : ∀ o i, OkO o → OkI i →
      K o i = JΨ.W (JΨ.blk.symm βR) (SRo.idx o) (SRi.idx i) * JΦ.W (JΦ.blk.symm βC) (SCo.idx o) (SCi.idx i) *
        Kr (implDown SRo SCo SRi SCi o i) i := fun o i ho _ =>
    implProd_of_reduce SRo SCo SRi SCi hInd JΨ JΦ K OkO hlive βR βC
      (fun o ho => ⟨(hβ o.1 ho.1).1, (hβ o.1 ho.1).2⟩) hKm o i ho
  exact keyed_of_implProd hInd OkO OkI hlive hokR hokC 0 3 (if b then 2 else 1) (edgePos crd)
    (fun o => toListS s [x] (tupCoords Φ σ crd s gr tup [x] o))
    (fun i => toListS s [x] (tupCoords Φ σ crd s gr tup [x] i)) K Kr
    (JΨ.W (JΨ.blk.symm βR)) (JΦ.W (JΦ.blk.symm βC)) fR gR fC gC (by cases b <;> decide) (by cases b <;> decide)
    (by decide) hnz hKok hKm hG hK hdetK hkR hkC hfR hfC hfRi hgRi hfCi hgCi

/-- **The nonzero entries of a line exchange through its two implementers are keyed at the row and the column of its
`X` and the carrier, with rank one at the row and the column** (Lemma 17.27): as `edge_keyedW`, the row units of the
`X` of the output carried by `JL` against those of the input (`hW`), the column units carried by `JR` against those of
the input (`hV`), the line on the zero tuple (`hz`). -/
theorem exch_keyedW (b : Bool) (JL JR : UnitImpl Blk B) (x z : Fin n) (hX : Acts x) (hsx : s x = 4) (hsz : s z = 2)
    (hz : ∀ t (j : Fin (s z)), tupT Φ σ s tup z t j = 0)
    {wo wi : List (Fin n)} (hwo : wo = [x, z]) (hwi : wi = [z, x]) (ho0 : 0 < wo.length) (hi1 : 1 < wi.length)
    (hao : Acts wo[0]) (hai : Acts wi[1]) (K : Matrix (WordIdx (pdim Φ σ) wo) (WordIdx (pdim Φ σ) wi) ℂ)
    (hind : ∀ y (h h' : Acts y), IdxShift.Indep (Srow y h) (Scol y h'))
    (hW : ∀ i p q, JL.conj (fun j r s => (wordShift Acts Srow wo 0 ho0 hao).op j r s) i p q * K =
      K * (wordShift Acts Srow wi 1 hi1 hai).op i p q)
    (hV : ∀ i p q, JR.conj (fun j r s => (wordShift Acts Scol wo 0 ho0 hao).op j r s) i p q * K =
      K * (wordShift Acts Scol wi 1 hi1 hai).op i p q)
    (Qo Qi : ℕ → ∀ y : Fin n, Fin (pdim Φ σ y) → Prop)
    (hnz : ∀ o i, K o i ≠ 0 → WordIn Qo wo o ∧ WordIn Qi wi i)
    (hQR : ∀ t r, Qo 0 x t → Qo 0 x ((Srow x hX).set t r)) (hQC : ∀ t r, Qo 0 x t → Qo 0 x ((Scol x hX).set t r))
    (βR βC : Blk) (hβ : ∀ t, Qo 0 x t → (Srow x hX).blk t = βR ∧ (Scol x hX).blk t = βC)
    (hkRx : SlotKeeps tup x (Srow x hX) ⟨0, by omega⟩) (hkCx : SlotKeeps tup x (Scol x hX) ⟨3, by omega⟩)
    (hunit : ∀ t t', tupT Φ σ s tup x t ⟨if b then 1 else 2, by split <;> omega⟩ =
      tupT Φ σ s tup x t' ⟨if b then 1 else 2, by split <;> omega⟩)
    (hbRx : ∀ m, IdxStrand tup x (Srow x hX) ⟨0, by omega⟩ (Qo m x) ∧
      IdxStrand tup x (Srow x hX) ⟨0, by omega⟩ (Qi m x))
    (hbCx : ∀ m, IdxStrand tup x (Scol x hX) ⟨3, by omega⟩ (Qo m x) ∧
      IdxStrand tup x (Scol x hX) ⟨3, by omega⟩ (Qi m x))
    (hinjx : ∀ m, TupInj tup x (Qo m x) ∧ TupInj tup x (Qi m x))
    (hinjz : ∀ m, TupInj tup z (Qo m z) ∧ TupInj tup z (Qi m z))
    (fR gR fC gC : Fin B → Fin k) (hfRi : Function.Injective fR) (hgRi : Function.Injective gR)
    (hfCi : Function.Injective fC) (hgCi : Function.Injective gC)
    (htR : ∀ t, Qo 0 x t → tupT Φ σ s tup x t ⟨0, by omega⟩ = fR ((Srow x hX).idx t))
    (htC : ∀ t, Qo 0 x t → tupT Φ σ s tup x t ⟨3, by omega⟩ = fC ((Scol x hX).idx t))
    (htRi : ∀ t, Qi 1 x t → tupT Φ σ s tup x t ⟨0, by omega⟩ = gR ((Srow x hX).idx t))
    (htCi : ∀ t, Qi 1 x t → tupT Φ σ s tup x t ⟨3, by omega⟩ = gC ((Scol x hX).idx t)) :
    KeyedBy (fun j => j = 0 ∨ j = (if b then 2 else 1) ∨ j = 3) (exchPos crd) (fun o i => K o i)
        (fun o => toListS s wo (tupCoords Φ σ crd s gr tup wo o))
        (fun i => toListS s wi (tupCoords Φ σ crd s gr tup wi i)) ∧
      KeysSep (fun j => j = 0 ∨ j = (if b then 2 else 1) ∨ j = 3) (if b then 2 else 1) (exchPos crd)
        (fun o i => K o i) (fun o => toListS s wo (tupCoords Φ σ crd s gr tup wo o))
        (fun i => toListS s wi (tupCoords Φ σ crd s gr tup wi i)) := by
  subst hwo hwi
  have h0 : 0 < ([x, z] : List (Fin n)).length := by simp
  have h1 : 1 < ([z, x] : List (Fin n)).length := by simp
  set SRo := wordShift Acts Srow [x, z] 0 h0 hX
  set SCo := wordShift Acts Scol [x, z] 0 h0 hX
  set SRi := wordShift Acts Srow [z, x] 1 h1 hX
  set SCi := wordShift Acts Scol [z, x] 1 h1 hX
  have hInd : IdxShift.Indep SRo SCo := wordShift_indep_same Acts Srow Scol hind [x, z] 0 h0 hX hX
  obtain ⟨hK1, hK2⟩ := opCommute_reduce SRo SCo SCi SRi hInd JL JR K hW hV
  set Kr := SCo.act (fun j => JR.Wi (JR.blk.symm j)) * (SRo.act (fun j => JL.Wi (JL.blk.symm j)) * K) with hKr
  set OkO : WordIdx (pdim Φ σ) [x, z] → Prop := WordIn Qo [x, z]
  set OkI : WordIdx (pdim Φ σ) [z, x] → Prop := WordIn Qi [z, x]
  have hlive : ∀ o, OkO o → SRo.live o = true ∧ SCo.live o = true := fun o ho =>
    ⟨(hbRx 0).1.live o.1 ho.1, (hbCx 0).1.live o.1 ho.1⟩
  have hokR : ∀ o r, OkO o → OkO (SRo.set o r) := fun o r ho => ⟨hQR o.1 r ho.1, ho.2⟩
  have hokC : ∀ o r, OkO o → OkO (SCo.set o r) := fun o r ho => ⟨hQC o.1 r ho.1, ho.2⟩
  have hKok : ∀ o i, Kr o i ≠ 0 → OkO o ∧ OkI i := fun o i h =>
    reduce_ok JL JR K hInd OkO OkI hokR hokC hnz o i h
  have hKm : ∀ o i, Kr o i ≠ 0 → SRo.idx o = SRi.idx i ∧ SCo.idx o = SCi.idx i := fun o i h =>
    ⟨(hK1.support h (hlive o (hKok o i h).1).1).2, (hK2.support h (hlive o (hKok o i h).1).2).2⟩
  have hK : KeyedBy (· = if b then 2 else 1) (exchPos crd) (fun o i => Kr o i)
      (fun o => toListS s [x, z] (tupCoords Φ σ crd s gr tup [x, z] o))
      (fun i => toListS s [z, x] (tupCoords Φ σ crd s gr tup [z, x] i)) :=
    exch_keyedMB crd Srow Scol b JL.blk JR.blk x z hX hsx hsz hz rfl rfl Kr
      (posOp_comm_of_opCommute Acts Srow Srow 0 1 h0 h1 hX hX JL.blk Kr hK1)
      (posOp_comm_of_opCommute Acts Scol Scol 0 1 h0 h1 hX hX JR.blk Kr hK2) Qo Qi hKok hkRx hkCx hunit hbRx hbCx
      hinjx hinjz
  have hdetK : ∀ o i o' i', Kr o i ≠ 0 → Kr o' i' ≠ 0 →
      (∀ j, exchPos crd j (toListS s [x, z] (tupCoords Φ σ crd s gr tup [x, z] o))
          (toListS s [z, x] (tupCoords Φ σ crd s gr tup [z, x] i)) =
        exchPos crd j (toListS s [x, z] (tupCoords Φ σ crd s gr tup [x, z] o'))
          (toListS s [z, x] (tupCoords Φ σ crd s gr tup [z, x] i'))) → o = o' ∧ i = i' :=
    fun o i o' i' h h' hp => exch_det crd x z hsx hsz hz rfl rfl Qo Qi hinjx hinjz o o' i i' (hKok o i h).1
      (hKok o' i' h').1 (hKok o i h).2 (hKok o' i' h').2 hp
  have hkR : ∀ j, j ≠ 0 → ∀ o i r, OkO o →
      exchPos crd j (toListS s [x, z] (tupCoords Φ σ crd s gr tup [x, z] (SRo.set o r)))
          (toListS s [z, x] (tupCoords Φ σ crd s gr tup [z, x] i)) =
        exchPos crd j (toListS s [x, z] (tupCoords Φ σ crd s gr tup [x, z] o))
          (toListS s [z, x] (tupCoords Φ σ crd s gr tup [z, x] i)) := by
    intro j hj o i r _
    rw [exchPos_coords crd x z hsx hsz, exchPos_coords crd x z hsx hsz]
    fin_cases j
    all_goals first
      | exact absurd rfl hj
      | exact Prod.ext (hkRx o.1 r _ (by simp [Fin.ext_iff])) rfl
      | rfl
  have hkC : ∀ j, j ≠ 3 → ∀ o i r, OkO o →
      exchPos crd j (toListS s [x, z] (tupCoords Φ σ crd s gr tup [x, z] (SCo.set o r)))
          (toListS s [z, x] (tupCoords Φ σ crd s gr tup [z, x] i)) =
        exchPos crd j (toListS s [x, z] (tupCoords Φ σ crd s gr tup [x, z] o))
          (toListS s [z, x] (tupCoords Φ σ crd s gr tup [z, x] i)) := by
    intro j hj o i r _
    rw [exchPos_coords crd x z hsx hsz, exchPos_coords crd x z hsx hsz]
    fin_cases j
    all_goals first
      | exact absurd rfl hj
      | exact Prod.ext (hkCx o.1 r _ (by simp [Fin.ext_iff])) rfl
      | rfl
  have hfR : ∀ o i, OkO o → OkI i →
      exchPos crd 0 (toListS s [x, z] (tupCoords Φ σ crd s gr tup [x, z] o))
          (toListS s [z, x] (tupCoords Φ σ crd s gr tup [z, x] i)) = (fR (SRo.idx o), gR (SRi.idx i)) := by
    intro o i ho hi
    rw [exchPos_coords crd x z hsx hsz]
    exact Prod.ext (htR o.1 ho.1) (htRi i.2.1 hi.2.1)
  have hfC : ∀ o i, OkO o → OkI i →
      exchPos crd 3 (toListS s [x, z] (tupCoords Φ σ crd s gr tup [x, z] o))
          (toListS s [z, x] (tupCoords Φ σ crd s gr tup [z, x] i)) = (fC (SCo.idx o), gC (SCi.idx i)) := by
    intro o i ho hi
    rw [exchPos_coords crd x z hsx hsz]
    exact Prod.ext (htC o.1 ho.1) (htCi i.2.1 hi.2.1)
  have hG : ∀ o i, OkO o → OkI i →
      K o i = JL.W (JL.blk.symm βR) (SRo.idx o) (SRi.idx i) * JR.W (JR.blk.symm βC) (SCo.idx o) (SCi.idx i) *
        Kr (implDown SRo SCo SRi SCi o i) i := fun o i ho _ =>
    implProd_of_reduce SRo SCo SRi SCi hInd JL JR K OkO hlive βR βC
      (fun o ho => ⟨(hβ o.1 ho.1).1, (hβ o.1 ho.1).2⟩) hKm o i ho
  exact keyed_of_implProd hInd OkO OkI hlive hokR hokC 0 3 (if b then 2 else 1) (exchPos crd)
    (fun o => toListS s [x, z] (tupCoords Φ σ crd s gr tup [x, z] o))
    (fun i => toListS s [z, x] (tupCoords Φ σ crd s gr tup [z, x] i)) K Kr
    (JL.W (JL.blk.symm βR)) (JR.W (JR.blk.symm βC)) fR gR fC gC (by cases b <;> decide) (by cases b <;> decide)
    (by decide) hnz hKok hKm hG hK hdetK hkR hkC hfR hfC hfRi hgRi hfCi hgCi

/-- **The nonzero entries of a field insertion through its two implementers are keyed at the row and the column of its
`A` and the line, with rank one at the row and the column** (Lemma 17.27): as `exch_keyedW`, for the `A` of the output
and of the input after the line. -/
theorem evenField_keyedW (JL JR : UnitImpl Blk B) (z x : Fin n) (hX : Acts x) (hsz : s z = 2) (hsx : s x = 2)
    (hz : ∀ t (j : Fin (s z)), tupT Φ σ s tup z t j = 0)
    {wo wi : List (Fin n)} (hwo : wo = [x]) (hwi : wi = [z, x]) (ho0 : 0 < wo.length) (hi1 : 1 < wi.length)
    (hao : Acts wo[0]) (hai : Acts wi[1]) (K : Matrix (WordIdx (pdim Φ σ) wo) (WordIdx (pdim Φ σ) wi) ℂ)
    (hind : ∀ y (h h' : Acts y), IdxShift.Indep (Srow y h) (Scol y h'))
    (hW : ∀ i p q, JL.conj (fun j r s => (wordShift Acts Srow wo 0 ho0 hao).op j r s) i p q * K =
      K * (wordShift Acts Srow wi 1 hi1 hai).op i p q)
    (hV : ∀ i p q, JR.conj (fun j r s => (wordShift Acts Scol wo 0 ho0 hao).op j r s) i p q * K =
      K * (wordShift Acts Scol wi 1 hi1 hai).op i p q)
    (Qo Qi : ℕ → ∀ y : Fin n, Fin (pdim Φ σ y) → Prop)
    (hnz : ∀ o i, K o i ≠ 0 → WordIn Qo wo o ∧ WordIn Qi wi i)
    (hQR : ∀ t r, Qo 0 x t → Qo 0 x ((Srow x hX).set t r)) (hQC : ∀ t r, Qo 0 x t → Qo 0 x ((Scol x hX).set t r))
    (βR βC : Blk) (hβ : ∀ t, Qo 0 x t → (Srow x hX).blk t = βR ∧ (Scol x hX).blk t = βC)
    (hkRx : SlotKeeps tup x (Srow x hX) ⟨0, by omega⟩) (hkCx : SlotKeeps tup x (Scol x hX) ⟨1, by omega⟩)
    (hbRx : ∀ m, IdxStrand tup x (Srow x hX) ⟨0, by omega⟩ (Qo m x) ∧
      IdxStrand tup x (Srow x hX) ⟨0, by omega⟩ (Qi m x))
    (hbCx : ∀ m, IdxStrand tup x (Scol x hX) ⟨1, by omega⟩ (Qo m x) ∧
      IdxStrand tup x (Scol x hX) ⟨1, by omega⟩ (Qi m x))
    (hinjx : ∀ m, TupInj tup x (Qo m x) ∧ TupInj tup x (Qi m x))
    (hinjz : ∀ m, TupInj tup z (Qi m z))
    (fR gR fC gC : Fin B → Fin k) (hfRi : Function.Injective fR) (hgRi : Function.Injective gR)
    (hfCi : Function.Injective fC) (hgCi : Function.Injective gC)
    (htR : ∀ t, Qo 0 x t → tupT Φ σ s tup x t ⟨0, by omega⟩ = fR ((Srow x hX).idx t))
    (htC : ∀ t, Qo 0 x t → tupT Φ σ s tup x t ⟨1, by omega⟩ = fC ((Scol x hX).idx t))
    (htRi : ∀ t, Qi 1 x t → tupT Φ σ s tup x t ⟨0, by omega⟩ = gR ((Srow x hX).idx t))
    (htCi : ∀ t, Qi 1 x t → tupT Φ σ s tup x t ⟨1, by omega⟩ = gC ((Scol x hX).idx t)) :
    KeyedBy (fun j => j = 1 ∨ j = 0 ∨ j = 2) (evenFieldPos crd) (fun o i => K o i)
        (fun o => toListS s wo (tupCoords Φ σ crd s gr tup wo o))
        (fun i => toListS s wi (tupCoords Φ σ crd s gr tup wi i)) ∧
      KeysSep (fun j => j = 1 ∨ j = 0 ∨ j = 2) 0 (evenFieldPos crd)
        (fun o i => K o i) (fun o => toListS s wo (tupCoords Φ σ crd s gr tup wo o))
        (fun i => toListS s wi (tupCoords Φ σ crd s gr tup wi i)) := by
  subst hwo hwi
  have h0 : 0 < ([x] : List (Fin n)).length := by simp
  have h1 : 1 < ([z, x] : List (Fin n)).length := by simp
  set SRo := wordShift Acts Srow [x] 0 h0 hX
  set SCo := wordShift Acts Scol [x] 0 h0 hX
  set SRi := wordShift Acts Srow [z, x] 1 h1 hX
  set SCi := wordShift Acts Scol [z, x] 1 h1 hX
  have hInd : IdxShift.Indep SRo SCo := wordShift_indep_same Acts Srow Scol hind [x] 0 h0 hX hX
  obtain ⟨hK1, hK2⟩ := opCommute_reduce SRo SCo SCi SRi hInd JL JR K hW hV
  set Kr := SCo.act (fun j => JR.Wi (JR.blk.symm j)) * (SRo.act (fun j => JL.Wi (JL.blk.symm j)) * K) with hKr
  set OkO : WordIdx (pdim Φ σ) [x] → Prop := WordIn Qo [x]
  set OkI : WordIdx (pdim Φ σ) [z, x] → Prop := WordIn Qi [z, x]
  have hlive : ∀ o, OkO o → SRo.live o = true ∧ SCo.live o = true := fun o ho =>
    ⟨(hbRx 0).1.live o.1 ho.1, (hbCx 0).1.live o.1 ho.1⟩
  have hokR : ∀ o r, OkO o → OkO (SRo.set o r) := fun o r ho => ⟨hQR o.1 r ho.1, ho.2⟩
  have hokC : ∀ o r, OkO o → OkO (SCo.set o r) := fun o r ho => ⟨hQC o.1 r ho.1, ho.2⟩
  have hKok : ∀ o i, Kr o i ≠ 0 → OkO o ∧ OkI i := fun o i h =>
    reduce_ok JL JR K hInd OkO OkI hokR hokC hnz o i h
  have hKm : ∀ o i, Kr o i ≠ 0 → SRo.idx o = SRi.idx i ∧ SCo.idx o = SCi.idx i := fun o i h =>
    ⟨(hK1.support h (hlive o (hKok o i h).1).1).2, (hK2.support h (hlive o (hKok o i h).1).2).2⟩
  have hK : KeyedBy (· = 0) (evenFieldPos crd) (fun o i => Kr o i)
      (fun o => toListS s [x] (tupCoords Φ σ crd s gr tup [x] o))
      (fun i => toListS s [z, x] (tupCoords Φ σ crd s gr tup [z, x] i)) :=
    evenField_keyedMB crd Srow Scol JL.blk JR.blk z x hX hsz hsx hz rfl rfl Kr
      (posOp_comm_of_opCommute Acts Srow Srow 0 1 h0 h1 hX hX JL.blk Kr hK1)
      (posOp_comm_of_opCommute Acts Scol Scol 0 1 h0 h1 hX hX JR.blk Kr hK2) Qo Qi hKok hkRx hkCx hbRx hbCx
      hinjx hinjz
  have hdetK : ∀ o i o' i', Kr o i ≠ 0 → Kr o' i' ≠ 0 →
      (∀ j, evenFieldPos crd j (toListS s [x] (tupCoords Φ σ crd s gr tup [x] o))
          (toListS s [z, x] (tupCoords Φ σ crd s gr tup [z, x] i)) =
        evenFieldPos crd j (toListS s [x] (tupCoords Φ σ crd s gr tup [x] o'))
          (toListS s [z, x] (tupCoords Φ σ crd s gr tup [z, x] i'))) → o = o' ∧ i = i' :=
    fun o i o' i' h h' hp => evenField_det crd z x hsz hsx hz rfl rfl Qo Qi hinjx hinjz o o' i i' (hKok o i h).1
      (hKok o' i' h').1 (hKok o i h).2 (hKok o' i' h').2 hp
  have hkR : ∀ j, j ≠ 1 → ∀ o i r, OkO o →
      evenFieldPos crd j (toListS s [x] (tupCoords Φ σ crd s gr tup [x] (SRo.set o r)))
          (toListS s [z, x] (tupCoords Φ σ crd s gr tup [z, x] i)) =
        evenFieldPos crd j (toListS s [x] (tupCoords Φ σ crd s gr tup [x] o))
          (toListS s [z, x] (tupCoords Φ σ crd s gr tup [z, x] i)) := by
    intro j hj o i r _
    rw [evenFieldPos_coords crd z x hsz hsx, evenFieldPos_coords crd z x hsz hsx]
    fin_cases j
    all_goals first
      | exact absurd rfl hj
      | exact Prod.ext (hkRx o.1 r _ (by simp [Fin.ext_iff])) rfl
      | rfl
  have hkC : ∀ j, j ≠ 2 → ∀ o i r, OkO o →
      evenFieldPos crd j (toListS s [x] (tupCoords Φ σ crd s gr tup [x] (SCo.set o r)))
          (toListS s [z, x] (tupCoords Φ σ crd s gr tup [z, x] i)) =
        evenFieldPos crd j (toListS s [x] (tupCoords Φ σ crd s gr tup [x] o))
          (toListS s [z, x] (tupCoords Φ σ crd s gr tup [z, x] i)) := by
    intro j hj o i r _
    rw [evenFieldPos_coords crd z x hsz hsx, evenFieldPos_coords crd z x hsz hsx]
    fin_cases j
    all_goals first
      | exact absurd rfl hj
      | exact Prod.ext (hkCx o.1 r _ (by simp [Fin.ext_iff])) rfl
      | rfl
  have hfR : ∀ o i, OkO o → OkI i →
      evenFieldPos crd 1 (toListS s [x] (tupCoords Φ σ crd s gr tup [x] o))
          (toListS s [z, x] (tupCoords Φ σ crd s gr tup [z, x] i)) = (fR (SRo.idx o), gR (SRi.idx i)) := by
    intro o i ho hi
    rw [evenFieldPos_coords crd z x hsz hsx]
    exact Prod.ext (htR o.1 ho.1) (htRi i.2.1 hi.2.1)
  have hfC : ∀ o i, OkO o → OkI i →
      evenFieldPos crd 2 (toListS s [x] (tupCoords Φ σ crd s gr tup [x] o))
          (toListS s [z, x] (tupCoords Φ σ crd s gr tup [z, x] i)) = (fC (SCo.idx o), gC (SCi.idx i)) := by
    intro o i ho hi
    rw [evenFieldPos_coords crd z x hsz hsx]
    exact Prod.ext (htC o.1 ho.1) (htCi i.2.1 hi.2.1)
  have hG : ∀ o i, OkO o → OkI i →
      K o i = JL.W (JL.blk.symm βR) (SRo.idx o) (SRi.idx i) * JR.W (JR.blk.symm βC) (SCo.idx o) (SCi.idx i) *
        Kr (implDown SRo SCo SRi SCi o i) i := fun o i ho _ =>
    implProd_of_reduce SRo SCo SRi SCi hInd JL JR K OkO hlive βR βC
      (fun o ho => ⟨(hβ o.1 ho.1).1, (hβ o.1 ho.1).2⟩) hKm o i ho
  exact keyed_of_implProd hInd OkO OkI hlive hokR hokC 1 2 0 (evenFieldPos crd)
    (fun o => toListS s [x] (tupCoords Φ σ crd s gr tup [x] o))
    (fun i => toListS s [z, x] (tupCoords Φ σ crd s gr tup [z, x] i)) K Kr
    (JL.W (JL.blk.symm βR)) (JR.W (JR.blk.symm βC)) fR gR fC gC (by decide) (by decide)
    (by decide) hnz hKok hKm hG hK hdetK hkR hkC hfR hfC hfRi hgRi hfCi hgCi

/-- **The nonzero entries of a field insertion through its two implementers are keyed at the row and the column of its
`A` and the line, with rank one at the row and the column**, when the blocks of the `A` of the output agree on the sets
of the coordinates (`hβ`): as `evenField_keyedW`, the blocks read at a nonzero entry; a vanishing block is keyed. -/
theorem evenField_keyedW_of_agree (JL JR : UnitImpl Blk B) (z x : Fin n) (hX : Acts x) (hsz : s z = 2)
    (hsx : s x = 2) (hz : ∀ t (j : Fin (s z)), tupT Φ σ s tup z t j = 0)
    {wo wi : List (Fin n)} (hwo : wo = [x]) (hwi : wi = [z, x]) (ho0 : 0 < wo.length) (hi1 : 1 < wi.length)
    (hao : Acts wo[0]) (hai : Acts wi[1]) (K : Matrix (WordIdx (pdim Φ σ) wo) (WordIdx (pdim Φ σ) wi) ℂ)
    (hind : ∀ y (h h' : Acts y), IdxShift.Indep (Srow y h) (Scol y h'))
    (hW : ∀ i p q, JL.conj (fun j r s => (wordShift Acts Srow wo 0 ho0 hao).op j r s) i p q * K =
      K * (wordShift Acts Srow wi 1 hi1 hai).op i p q)
    (hV : ∀ i p q, JR.conj (fun j r s => (wordShift Acts Scol wo 0 ho0 hao).op j r s) i p q * K =
      K * (wordShift Acts Scol wi 1 hi1 hai).op i p q)
    (Qo Qi : ℕ → ∀ y : Fin n, Fin (pdim Φ σ y) → Prop)
    (hnz : ∀ o i, K o i ≠ 0 → WordIn Qo wo o ∧ WordIn Qi wi i)
    (hQR : ∀ t r, Qo 0 x t → Qo 0 x ((Srow x hX).set t r)) (hQC : ∀ t r, Qo 0 x t → Qo 0 x ((Scol x hX).set t r))
    (hβ : ∀ t t', Qo 0 x t → Qo 0 x t' → (Srow x hX).blk t = (Srow x hX).blk t' ∧
      (Scol x hX).blk t = (Scol x hX).blk t')
    (hkRx : SlotKeeps tup x (Srow x hX) ⟨0, by omega⟩) (hkCx : SlotKeeps tup x (Scol x hX) ⟨1, by omega⟩)
    (hbRx : ∀ m, IdxStrand tup x (Srow x hX) ⟨0, by omega⟩ (Qo m x) ∧
      IdxStrand tup x (Srow x hX) ⟨0, by omega⟩ (Qi m x))
    (hbCx : ∀ m, IdxStrand tup x (Scol x hX) ⟨1, by omega⟩ (Qo m x) ∧
      IdxStrand tup x (Scol x hX) ⟨1, by omega⟩ (Qi m x))
    (hinjx : ∀ m, TupInj tup x (Qo m x) ∧ TupInj tup x (Qi m x))
    (hinjz : ∀ m, TupInj tup z (Qi m z))
    (fR gR fC gC : Fin B → Fin k) (hfRi : Function.Injective fR) (hgRi : Function.Injective gR)
    (hfCi : Function.Injective fC) (hgCi : Function.Injective gC)
    (htR : ∀ t, Qo 0 x t → tupT Φ σ s tup x t ⟨0, by omega⟩ = fR ((Srow x hX).idx t))
    (htC : ∀ t, Qo 0 x t → tupT Φ σ s tup x t ⟨1, by omega⟩ = fC ((Scol x hX).idx t))
    (htRi : ∀ t, Qi 1 x t → tupT Φ σ s tup x t ⟨0, by omega⟩ = gR ((Srow x hX).idx t))
    (htCi : ∀ t, Qi 1 x t → tupT Φ σ s tup x t ⟨1, by omega⟩ = gC ((Scol x hX).idx t)) :
    KeyedBy (fun j => j = 1 ∨ j = 0 ∨ j = 2) (evenFieldPos crd) (fun o i => K o i)
        (fun o => toListS s wo (tupCoords Φ σ crd s gr tup wo o))
        (fun i => toListS s wi (tupCoords Φ σ crd s gr tup wi i)) ∧
      KeysSep (fun j => j = 1 ∨ j = 0 ∨ j = 2) 0 (evenFieldPos crd)
        (fun o i => K o i) (fun o => toListS s wo (tupCoords Φ σ crd s gr tup wo o))
        (fun i => toListS s wi (tupCoords Φ σ crd s gr tup wi i)) := by
  subst hwo hwi
  by_cases hne : ∃ o i, K o i ≠ 0
  · obtain ⟨o₀, i₀, h₀⟩ := hne
    have ho₀ : Qo 0 x o₀.1 := (hnz o₀ i₀ h₀).1.1
    exact evenField_keyedW crd Srow Scol JL JR z x hX hsz hsx hz rfl rfl ho0 hi1 hao hai K hind hW hV Qo Qi hnz
      hQR hQC ((Srow x hX).blk o₀.1) ((Scol x hX).blk o₀.1)
      (fun t ht => ⟨(hβ t o₀.1 ht ho₀).1, (hβ t o₀.1 ht ho₀).2⟩) hkRx hkCx hbRx hbCx hinjx hinjz fR gR fC gC hfRi
      hgRi hfCi hgCi htR htC htRi htCi
  · have hK0 : ∀ o i, K o i = 0 := fun o i => by
      by_contra h
      exact hne ⟨o, i, h⟩
    refine ⟨⟨fun P hP => ?_, fun o i _ _ h _ _ => absurd (hK0 o i) h⟩, ?_⟩
    · obtain ⟨o, i, h, -⟩ := hP 0
      exact absurd (hK0 o i) h
    · intro _ _ _ o₁ i₁ _ _ _ _ _ _ h₁
      exact absurd (hK0 o₁ i₁) h₁

/-- **The nonzero entries of an odd field through its two implementers are keyed at the row and the column of its `X`
against those of the `A` after the line, and at the multiplicity strand of the `X`, with rank one at the row and the
column** (Lemma 17.27): as
`evenField_keyedW`, the `X` of the output against the `A` of the input after the line. -/
theorem oddField_keyedW (JL JR : UnitImpl Blk B) (z a x : Fin n) (hA : Acts a) (hX : Acts x) (hsz : s z = 2)
    (hsa : s a = 2) (hsx : s x = 4) (hz : ∀ t (j : Fin (s z)), tupT Φ σ s tup z t j = 0)
    {wo wi : List (Fin n)} (hwo : wo = [x]) (hwi : wi = [z, a]) (ho0 : 0 < wo.length) (hi1 : 1 < wi.length)
    (hao : Acts wo[0]) (hai : Acts wi[1]) (K : Matrix (WordIdx (pdim Φ σ) wo) (WordIdx (pdim Φ σ) wi) ℂ)
    (hind : ∀ y (h h' : Acts y), IdxShift.Indep (Srow y h) (Scol y h'))
    (hW : ∀ i p q, JL.conj (fun j r s => (wordShift Acts Srow wo 0 ho0 hao).op j r s) i p q * K =
      K * (wordShift Acts Srow wi 1 hi1 hai).op i p q)
    (hV : ∀ i p q, JR.conj (fun j r s => (wordShift Acts Scol wo 0 ho0 hao).op j r s) i p q * K =
      K * (wordShift Acts Scol wi 1 hi1 hai).op i p q)
    (Qo Qi : ℕ → ∀ y : Fin n, Fin (pdim Φ σ y) → Prop)
    (hnz : ∀ o i, K o i ≠ 0 → WordIn Qo wo o ∧ WordIn Qi wi i)
    (hQR : ∀ t r, Qo 0 x t → Qo 0 x ((Srow x hX).set t r)) (hQC : ∀ t r, Qo 0 x t → Qo 0 x ((Scol x hX).set t r))
    (βR βC : Blk) (hβ : ∀ t, Qo 0 x t → (Srow x hX).blk t = βR ∧ (Scol x hX).blk t = βC)
    (hkRx : SlotKeeps tup x (Srow x hX) ⟨0, by omega⟩) (hkCx : SlotKeeps tup x (Scol x hX) ⟨3, by omega⟩)
    (hkRa : SlotKeeps tup a (Srow a hA) ⟨0, by omega⟩) (hkCa : SlotKeeps tup a (Scol a hA) ⟨1, by omega⟩)
    (hbRx : ∀ m, IdxStrand tup x (Srow x hX) ⟨0, by omega⟩ (Qo m x))
    (hbCx : ∀ m, IdxStrand tup x (Scol x hX) ⟨3, by omega⟩ (Qo m x))
    (hbRa : ∀ m, IdxStrand tup a (Srow a hA) ⟨0, by omega⟩ (Qi m a))
    (hbCa : ∀ m, IdxStrand tup a (Scol a hA) ⟨1, by omega⟩ (Qi m a))
    (hinjx : ∀ m, TupInj tup x (Qo m x)) (hinja : ∀ m, TupInj tup a (Qi m a)) (hinjz : ∀ m, TupInj tup z (Qi m z))
    (fR gR fC gC : Fin B → Fin k) (hfRi : Function.Injective fR) (hgRi : Function.Injective gR)
    (hfCi : Function.Injective fC) (hgCi : Function.Injective gC)
    (htR : ∀ t, Qo 0 x t → tupT Φ σ s tup x t ⟨0, by omega⟩ = fR ((Srow x hX).idx t))
    (htC : ∀ t, Qo 0 x t → tupT Φ σ s tup x t ⟨3, by omega⟩ = fC ((Scol x hX).idx t))
    (htRi : ∀ t, Qi 1 a t → tupT Φ σ s tup a t ⟨0, by omega⟩ = gR ((Srow a hA).idx t))
    (htCi : ∀ t, Qi 1 a t → tupT Φ σ s tup a t ⟨1, by omega⟩ = gC ((Scol a hA).idx t)) :
    KeyedBy (fun j => j = 1 ∨ j = 3 ∨ j = 2) (oddFieldPos crd) (fun o i => K o i)
        (fun o => toListS s wo (tupCoords Φ σ crd s gr tup wo o))
        (fun i => toListS s wi (tupCoords Φ σ crd s gr tup wi i)) ∧
      KeysSep (fun j => j = 1 ∨ j = 3 ∨ j = 2) 3 (oddFieldPos crd)
        (fun o i => K o i) (fun o => toListS s wo (tupCoords Φ σ crd s gr tup wo o))
        (fun i => toListS s wi (tupCoords Φ σ crd s gr tup wi i)) := by
  subst hwo hwi
  have h0 : 0 < ([x] : List (Fin n)).length := by simp
  have h1 : 1 < ([z, a] : List (Fin n)).length := by simp
  set SRo := wordShift Acts Srow [x] 0 h0 hX
  set SCo := wordShift Acts Scol [x] 0 h0 hX
  set SRi := wordShift Acts Srow [z, a] 1 h1 hA
  set SCi := wordShift Acts Scol [z, a] 1 h1 hA
  have hInd : IdxShift.Indep SRo SCo := wordShift_indep_same Acts Srow Scol hind [x] 0 h0 hX hX
  obtain ⟨hK1, hK2⟩ := opCommute_reduce SRo SCo SCi SRi hInd JL JR K hW hV
  set Kr := SCo.act (fun j => JR.Wi (JR.blk.symm j)) * (SRo.act (fun j => JL.Wi (JL.blk.symm j)) * K) with hKr
  set OkO : WordIdx (pdim Φ σ) [x] → Prop := WordIn Qo [x]
  set OkI : WordIdx (pdim Φ σ) [z, a] → Prop := WordIn Qi [z, a]
  have hlive : ∀ o, OkO o → SRo.live o = true ∧ SCo.live o = true := fun o ho =>
    ⟨(hbRx 0).live o.1 ho.1, (hbCx 0).live o.1 ho.1⟩
  have hokR : ∀ o r, OkO o → OkO (SRo.set o r) := fun o r ho => ⟨hQR o.1 r ho.1, ho.2⟩
  have hokC : ∀ o r, OkO o → OkO (SCo.set o r) := fun o r ho => ⟨hQC o.1 r ho.1, ho.2⟩
  have hKok : ∀ o i, Kr o i ≠ 0 → OkO o ∧ OkI i := fun o i h =>
    reduce_ok JL JR K hInd OkO OkI hokR hokC hnz o i h
  have hKm : ∀ o i, Kr o i ≠ 0 → SRo.idx o = SRi.idx i ∧ SCo.idx o = SCi.idx i := fun o i h =>
    ⟨(hK1.support h (hlive o (hKok o i h).1).1).2, (hK2.support h (hlive o (hKok o i h).1).2).2⟩
  have hK : KeyedBy (· = 3) (oddFieldPos crd) (fun o i => Kr o i)
      (fun o => toListS s [x] (tupCoords Φ σ crd s gr tup [x] o))
      (fun i => toListS s [z, a] (tupCoords Φ σ crd s gr tup [z, a] i)) :=
    oddField_keyedMB crd Srow Scol JL.blk JR.blk z a x hA hX hsz hsa hsx hz rfl rfl Kr
      (posOp_comm_of_opCommute Acts Srow Srow 0 1 h0 h1 hX hA JL.blk Kr hK1)
      (posOp_comm_of_opCommute Acts Scol Scol 0 1 h0 h1 hX hA JR.blk Kr hK2) Qo Qi hKok hkRx hkCx hkRa hkCa
      hbRx hbCx hbRa hbCa hinjx hinja hinjz
  have hdetK : ∀ o i o' i', Kr o i ≠ 0 → Kr o' i' ≠ 0 →
      (∀ j, oddFieldPos crd j (toListS s [x] (tupCoords Φ σ crd s gr tup [x] o))
          (toListS s [z, a] (tupCoords Φ σ crd s gr tup [z, a] i)) =
        oddFieldPos crd j (toListS s [x] (tupCoords Φ σ crd s gr tup [x] o'))
          (toListS s [z, a] (tupCoords Φ σ crd s gr tup [z, a] i'))) → o = o' ∧ i = i' :=
    fun o i o' i' h h' hp => oddField_det crd z a x hsz hsa hsx hz rfl rfl Qo Qi hinjx hinja hinjz o o' i i'
      (hKok o i h).1 (hKok o' i' h').1 (hKok o i h).2 (hKok o' i' h').2 hp
  have hkR : ∀ j, j ≠ 1 → ∀ o i r, OkO o →
      oddFieldPos crd j (toListS s [x] (tupCoords Φ σ crd s gr tup [x] (SRo.set o r)))
          (toListS s [z, a] (tupCoords Φ σ crd s gr tup [z, a] i)) =
        oddFieldPos crd j (toListS s [x] (tupCoords Φ σ crd s gr tup [x] o))
          (toListS s [z, a] (tupCoords Φ σ crd s gr tup [z, a] i)) := by
    intro j hj o i r _
    rw [oddFieldPos_coords crd z a x hsz hsa hsx, oddFieldPos_coords crd z a x hsz hsa hsx]
    fin_cases j
    all_goals first
      | exact absurd rfl hj
      | rfl
      | exact Prod.ext (hkRx o.1 r _ (by simp [Fin.ext_iff])) rfl
      | exact Prod.ext (hkRx o.1 r _ (by simp [Fin.ext_iff])) (hkRx o.1 r _ (by simp [Fin.ext_iff]))
  have hkC : ∀ j, j ≠ 2 → ∀ o i r, OkO o →
      oddFieldPos crd j (toListS s [x] (tupCoords Φ σ crd s gr tup [x] (SCo.set o r)))
          (toListS s [z, a] (tupCoords Φ σ crd s gr tup [z, a] i)) =
        oddFieldPos crd j (toListS s [x] (tupCoords Φ σ crd s gr tup [x] o))
          (toListS s [z, a] (tupCoords Φ σ crd s gr tup [z, a] i)) := by
    intro j hj o i r _
    rw [oddFieldPos_coords crd z a x hsz hsa hsx, oddFieldPos_coords crd z a x hsz hsa hsx]
    fin_cases j
    all_goals first
      | exact absurd rfl hj
      | rfl
      | exact Prod.ext (hkCx o.1 r _ (by simp [Fin.ext_iff])) rfl
      | exact Prod.ext (hkCx o.1 r _ (by simp [Fin.ext_iff])) (hkCx o.1 r _ (by simp [Fin.ext_iff]))
  have hfR : ∀ o i, OkO o → OkI i →
      oddFieldPos crd 1 (toListS s [x] (tupCoords Φ σ crd s gr tup [x] o))
          (toListS s [z, a] (tupCoords Φ σ crd s gr tup [z, a] i)) = (fR (SRo.idx o), gR (SRi.idx i)) := by
    intro o i ho hi
    rw [oddFieldPos_coords crd z a x hsz hsa hsx]
    exact Prod.ext (htR o.1 ho.1) (htRi i.2.1 hi.2.1)
  have hfC : ∀ o i, OkO o → OkI i →
      oddFieldPos crd 2 (toListS s [x] (tupCoords Φ σ crd s gr tup [x] o))
          (toListS s [z, a] (tupCoords Φ σ crd s gr tup [z, a] i)) = (fC (SCo.idx o), gC (SCi.idx i)) := by
    intro o i ho hi
    rw [oddFieldPos_coords crd z a x hsz hsa hsx]
    exact Prod.ext (htC o.1 ho.1) (htCi i.2.1 hi.2.1)
  have hG : ∀ o i, OkO o → OkI i →
      K o i = JL.W (JL.blk.symm βR) (SRo.idx o) (SRi.idx i) * JR.W (JR.blk.symm βC) (SCo.idx o) (SCi.idx i) *
        Kr (implDown SRo SCo SRi SCi o i) i := fun o i ho _ =>
    implProd_of_reduce SRo SCo SRi SCi hInd JL JR K OkO hlive βR βC
      (fun o ho => ⟨(hβ o.1 ho.1).1, (hβ o.1 ho.1).2⟩) hKm o i ho
  exact keyed_of_implProd hInd OkO OkI hlive hokR hokC 1 2 3 (oddFieldPos crd)
    (fun o => toListS s [x] (tupCoords Φ σ crd s gr tup [x] o))
    (fun i => toListS s [z, a] (tupCoords Φ σ crd s gr tup [z, a] i)) K Kr
    (JL.W (JL.blk.symm βR)) (JR.W (JR.blk.symm βC)) fR gR fC gC (by decide) (by decide)
    (by decide) hnz hKok hKm hG hK hdetK hkR hkC hfR hfC hfRi hgRi hfCi hgCi

/-- **The nonzero entries of an odd leaf through its implementer are keyed at its multiplicity strand and at the
letter pairing the column and the row of its `X`, with rank one at that letter** (Lemma 17.27): when, after the block,
the row units of the `X` carried by `J` act as the column units with exchanged indices (`hW`), with the facts of
`oddLeaf_keyedMB`, the block `β` of the row slot on the sets of the coordinates, and the row and column strands
injective images of the indices. -/
theorem oddLeaf_keyedW (J : UnitImpl Blk B) (z x : Fin n) (hX : Acts x) (hsz : s z = 2) (hsx : s x = 4)
    (hz : ∀ t (j : Fin (s z)), tupT Φ σ s tup z t j = 0) {wo wi : List (Fin n)} (hwo : wo = []) (hwi : wi = [z, x])
    (hi1 : 1 < wi.length) (hai : Acts wi[1]) (K : Matrix (WordIdx (pdim Φ σ) wo) (WordIdx (pdim Φ σ) wi) ℂ)
    (hind : ∀ y (h h' : Acts y), IdxShift.Indep (Srow y h) (Scol y h'))
    (hW : ∀ i p q, K * J.conj (fun j r s => (wordShift Acts Srow wi 1 hi1 hai).op j r s) i p q =
      K * (wordShift Acts Scol wi 1 hi1 hai).op i q p)
    (Qi : ℕ → ∀ y : Fin n, Fin (pdim Φ σ y) → Prop)
    (hnz : ∀ o i, K o i ≠ 0 → WordIn Qi wi i)
    (hQR : ∀ t r, Qi 1 x t → Qi 1 x ((Srow x hX).set t r))
    (β : Blk) (hβ : ∀ t, Qi 1 x t → (Srow x hX).blk t = β)
    (hkRx : SlotKeeps tup x (Srow x hX) ⟨0, by omega⟩) (hkCx : SlotKeeps tup x (Scol x hX) ⟨3, by omega⟩)
    (hbRx : ∀ m, IdxStrand tup x (Srow x hX) ⟨0, by omega⟩ (Qi m x))
    (hbCx : ∀ m, IdxStrand tup x (Scol x hX) ⟨3, by omega⟩ (Qi m x))
    (hinjx : ∀ m, TupInj tup x (Qi m x)) (hinjz : ∀ m, TupInj tup z (Qi m z))
    (fC fR : Fin B → Fin k) (hfCi : Function.Injective fC) (hfRi : Function.Injective fR)
    (htR : ∀ t, Qi 1 x t → tupT Φ σ s tup x t ⟨0, by omega⟩ = fR ((Srow x hX).idx t))
    (htC : ∀ t, Qi 1 x t → tupT Φ σ s tup x t ⟨3, by omega⟩ = fC ((Scol x hX).idx t)) :
    KeyedBy (fun j => j = 1 ∨ j = 2) (oddLeafPos crd) (fun o i => K o i)
        (fun o => toListS s wo (tupCoords Φ σ crd s gr tup wo o))
        (fun i => toListS s wi (tupCoords Φ σ crd s gr tup wi i)) ∧
      KeysSep (fun j => j = 1 ∨ j = 2) 1 (oddLeafPos crd) (fun o i => K o i)
        (fun o => toListS s wo (tupCoords Φ σ crd s gr tup wo o))
        (fun i => toListS s wi (tupCoords Φ σ crd s gr tup wi i)) := by
  subst hwo hwi
  have h1 : 1 < ([z, x] : List (Fin n)).length := by simp
  set SR := wordShift Acts Srow [z, x] 1 h1 hX
  set SC := wordShift Acts Scol [z, x] 1 h1 hX
  have hInd : IdxShift.Indep SR SC := wordShift_indep_same Acts Srow Scol hind [z, x] 1 h1 hX hX
  have hPc := opPaired_act_of_impl SR SC hInd J K hW
  set Kr := K * SR.act (fun j => J.W (J.blk.symm j)) with hKr
  set OkI : WordIdx (pdim Φ σ) [z, x] → Prop := WordIn Qi [z, x]
  have hlive : ∀ y, OkI y → SR.live y = true ∧ SC.live y = true := fun y hy =>
    ⟨(hbRx 1).live y.2.1 hy.2.1, (hbCx 1).live y.2.1 hy.2.1⟩
  have hokR : ∀ y r, OkI y → OkI (SR.set y r) := fun y r hy => ⟨hy.1, hQR y.2.1 r hy.2.1, hy.2.2⟩
  have hKok : ∀ o y, Kr o y ≠ 0 → OkI y := fun o y h => by
    rw [hKr, IdxShift.mul_act_apply] at h
    by_cases hl : SR.live y = true
    · rw [ite_eq_left hl] at h
      obtain ⟨t, -, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      have hy := hokR _ (SR.idx y) (hnz o _ (right_ne_zero_of_mul ht))
      rwa [SR.set_set, SR.set_idx] at hy
    · rw [ite_eq_right hl] at h
      exact absurd rfl h
  have hKm : ∀ o y, Kr o y ≠ 0 → SR.idx y = SC.idx y := fun o y h =>
    (hPc.support h (hlive y (hKok o y h)).1).2
  have hK : KeyedBy (· = 1) (oddLeafPos crd) (fun o i => Kr o i)
      (fun o => toListS s [] (tupCoords Φ σ crd s gr tup [] o))
      (fun i => toListS s [z, x] (tupCoords Φ σ crd s gr tup [z, x] i)) :=
    oddLeaf_keyedMB crd Srow Scol J.blk z x hX hsz hsx hz rfl rfl Kr
      (posOp_paired_of_opPairedIn Acts Srow Scol 1 h1 hX J.blk Kr hPc) hind Qi hKok hkRx hkCx hbRx hbCx hinjx hinjz
  have hdetK : ∀ o y o' y', Kr o y ≠ 0 → Kr o' y' ≠ 0 →
      (∀ j, oddLeafPos crd j (toListS s [] (tupCoords Φ σ crd s gr tup [] o))
          (toListS s [z, x] (tupCoords Φ σ crd s gr tup [z, x] y)) =
        oddLeafPos crd j (toListS s [] (tupCoords Φ σ crd s gr tup [] o'))
          (toListS s [z, x] (tupCoords Φ σ crd s gr tup [z, x] y'))) → o = o' ∧ y = y' :=
    fun o y o' y' h h' hp => oddLeaf_det crd z x hsz hsx hz rfl rfl Qi hinjx hinjz o o' y y' (hKok o y h)
      (hKok o' y' h') hp
  have hkL : ∀ j, j ≠ 2 → ∀ o y r, OkI y →
      oddLeafPos crd j (toListS s [] (tupCoords Φ σ crd s gr tup [] o))
          (toListS s [z, x] (tupCoords Φ σ crd s gr tup [z, x] (SR.set y r))) =
        oddLeafPos crd j (toListS s [] (tupCoords Φ σ crd s gr tup [] o))
          (toListS s [z, x] (tupCoords Φ σ crd s gr tup [z, x] y)) := by
    intro j hj o y r _
    rw [oddLeafPos_coords crd z x hsz hsx, oddLeafPos_coords crd z x hsz hsx]
    fin_cases j
    all_goals first
      | exact absurd rfl hj
      | rfl
      | exact Prod.ext (hkRx y.2.1 r _ (by simp [Fin.ext_iff])) (hkRx y.2.1 r _ (by simp [Fin.ext_iff]))
  have hfL : ∀ o y, OkI y →
      oddLeafPos crd 2 (toListS s [] (tupCoords Φ σ crd s gr tup [] o))
          (toListS s [z, x] (tupCoords Φ σ crd s gr tup [z, x] y)) = (fC (SC.idx y), fR (SR.idx y)) := by
    intro o y hy
    rw [oddLeafPos_coords crd z x hsz hsx]
    exact Prod.ext (htC y.2.1 hy.2.1) (htR y.2.1 hy.2.1)
  have hG : ∀ o y, OkI y → K o y = J.Wi (J.blk.symm β) (SC.idx y) (SR.idx y) * Kr o (SR.set y (SC.idx y)) :=
    fun o y hy => implOne_of_reduce SR SC hInd J K β hKm o y (hlive y hy).1 (hβ y.2.1 hy.2.1)
  exact keyed_of_implOne hInd OkI hlive hokR 2 1 (oddLeafPos crd)
    (fun o => toListS s [] (tupCoords Φ σ crd s gr tup [] o))
    (fun i => toListS s [z, x] (tupCoords Φ σ crd s gr tup [z, x] i)) K Kr (J.Wi (J.blk.symm β)) fC fR
    (by decide) (fun o y h => (hnz o y h)) hKok hKm hG hK hdetK hkL hfL hfCi hfRi

end Ports

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
