module

public import SymPlGH.Evaluation.Odd.Record.RegularSpan
public import SymPlGH.Evaluation.Odd.Structure.OuterAdjoinedRawMerges
public import SymPlGH.Evaluation.Odd.Fine.PaletteFrameBank
public import SymPlGH.Even.Direct.Even.EvenRouteFrameSlot

@[expose] public section

attribute [local simp] Function.swap

/-!
# The maps made of exchanges and COPYs are scaled frame members (Lemma 15.16 and Section 13)Lemma

Section 13 (the COPY coproduct of a code; crossings extend to words by cabling, and slot products, units, adjoints
and permutations on the full frame are realisable; the merges), Lemma 15.16.

When the identities, the crossings and the COPY coproducts of the codes are bank members at their charts, every fused
map made of the coherent exchanges and the COPY of the last wire (`CodeFamily.ExchangeCopy`), read between the sectors
of its sorts, is a scaled frame member:

* `scaledFrameMem_copyLast_one`: the COPY of the last wire on one slot, read on the sectors, is the COPY coproduct of
  its code, recast to the frame charts;
* `scaledFrameMem_copyLast`: on more slots it is the identity on the first slot beside the COPY on the others;
* `scaledFrameMem_of_exchangeCopy`: the exchanges are members (`SymPlGH.Record.Direct.frameExchange_mem`), and a
  product is read through the sector of the intermediate sorts (`CodeFamily.sectorConj_comp`).

On a frame datum `Dd` on the palette:

* `rawAdjoinedMergeOn_scaledFrameMem`, `rawAdjoinedMerge_scaledFrameMem`: the raw merges of the adjoined pairs are
  scaled frame members from the old frame to the frame with the pairs;
* `conj_mem_of_scaledFrameMem`: a member of the frame `sort'` beside a word, conjugated by a scaled frame member from
  `sort` to `sort'` beside the identity of the word, is zero or a member of the frame `sort` beside the word;
* `tensorRegroup`, `kronecker_one_regroup_prod`, `kronecker_one_regroup`, `conj_mem_regroup`: the same for the frames
  beside two words, the second word renamed and the tuples regrouped as in the presentation over the adjoined frame;
* `rawAdjoinedMerge_conj_mem`: **the map merged by the raw merges of the pairs is zero or a member of the old frame**
  when the map is a member of the frame with the pairs.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Decision.Spaces
  SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Record.Direct SymPlGH.CopyPartition
open scoped Kronecker

/-! ### Exchanges and COPYs at code words and charts -/

section Codes

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr}
  {σ : Type} [Fintype σ] [DecidableEq σ] {Fm : CodeFamily σ} {codeWord : σ → Word (Letter Rp)}
  {codeChart : ∀ s, Matrix (Fin (len (codeWord s)) → Fin qP ⊕ Fin qP) (Fm.X s) ℂ}

/-- **The COPY of the last wire on one slot of sort `s`, read on the sectors, is a scaled frame member** when the COPY
coproduct of the code `s` is a member: it is that coproduct, recast to the frame charts. -/
theorem scaledFrameMem_copyLast_one {s : σ}
    (comul : copyMatrix (Fm.X s) ∈ Rp.currentCodeMapBank (shores (codeWord s))
      (Fin.append (shores (codeWord s)) (shores (codeWord s))) (currents (codeWord s))
      (Fin.append (currents (codeWord s)) (currents (codeWord s))) (codeChart s)
      (orderedProductChart (codeChart s) (codeChart s))) :
    ScaledFrameMem codeWord codeChart ![s] ![s, s]
      ((Fm.sectorMat ![s, s])ᴴ * copyLastWireMatrix (C := Fm.Pt) (K := ℂ) (n := 0) * Fm.sectorMat ![s]) := by
  let src : Fm.Tup ![s] ≃ Fm.X s := oneSlotEquiv (fun i => Fm.X (![s] i))
  let tgt : Fm.Tup ![s, s] ≃ Fm.X s × Fm.X s :=
    (Fin.consEquiv fun i => Fm.X (![s, s] i)).symm.trans
      ((Equiv.refl (Fm.X s)).prodCongr (oneSlotEquiv fun i : Fin 1 => Fm.X (![s, s] i.succ)))
  have e : (Fm.sectorMat ![s, s])ᴴ * copyLastWireMatrix (C := Fm.Pt) (K := ℂ) (n := 0) * Fm.sectorMat ![s] =
      (copyMatrix (Fm.X s)).submatrix tgt src := by
    ext x y
    rw [Fm.sector_copyLast_one s x y]
    rfl
  rw [e]
  refine Or.inr (ResiduePalette.scaledMem_recastCuts (ResiduePalette.scaledMem_of_mem comul) rfl rfl rfl ?_ rfl ?_
    src tgt rfl rfl)
  · rw [shores_frameCableWord_succ]
    rfl
  · rw [currents_frameCableWord_succ]
    rfl

/-- **The COPY of the last wire, read on the sectors, is a scaled frame member** when the identities and the COPY
coproducts of the codes are members: on the slots `cons s r` it is the identity on the first slot beside the COPY on
the slots `r` (`sector_copyLast_succ_eq`). -/
theorem scaledFrameMem_copyLast
    (wire : ∀ s, (1 : Matrix (Fm.X s) (Fm.X s) ℂ) ∈ Rp.currentCodeMapBank (shores (codeWord s))
      (shores (codeWord s)) (currents (codeWord s)) (currents (codeWord s)) (codeChart s) (codeChart s))
    (comul : ∀ s, copyMatrix (Fm.X s) ∈ Rp.currentCodeMapBank (shores (codeWord s))
      (Fin.append (shores (codeWord s)) (shores (codeWord s))) (currents (codeWord s))
      (Fin.append (currents (codeWord s)) (currents (codeWord s))) (codeChart s)
      (orderedProductChart (codeChart s) (codeChart s))) :
    ∀ (m : ℕ) (w : Fin (m + 1) → σ) (v : Fin (m + 2) → σ), v = Fin.snoc w (w (Fin.last m)) →
      ScaledFrameMem codeWord codeChart w v
        ((Fm.sectorMat v)ᴴ * copyLastWireMatrix (C := Fm.Pt) (K := ℂ) (n := m) * Fm.sectorMat w)
  | 0, w, v, hv => by
    obtain ⟨s, rfl⟩ : ∃ s, w = ![s] := ⟨w 0, by funext i; fin_cases i; rfl⟩
    obtain rfl : v = ![s, s] := by
      rw [hv]
      funext i
      fin_cases i <;> rfl
    exact scaledFrameMem_copyLast_one (comul s)
  | m + 1, w, v, hv => by
    obtain ⟨s, r, rfl⟩ : ∃ s r, w = Fin.cons s r := ⟨w 0, Fin.tail w, (Fin.cons_self_tail w).symm⟩
    obtain rfl : v = Fin.cons s (Fin.snoc r (r (Fin.last m)) : Fin (m + 2) → σ) := by
      rw [hv, Fin.cons_snoc_eq_snoc_cons]
      rfl
    rw [Fm.sector_copyLast_succ_eq s r]
    rcases scaledFrameMem_copyLast wire comul m r _ rfl with h | h
    · left
      simp [h]
    · exact ScaledFrameMem.of_cons (ResiduePalette.scaledMem_parallel (ResiduePalette.scaledMem_of_mem (wire s)) h)

/-- **Every fused map made of exchanges and COPYs, read between the sectors of its sorts, is a scaled frame member**
when the identities, the crossings and the COPY coproducts of the codes are members. -/
theorem scaledFrameMem_of_exchangeCopy (iso : ∀ s, (codeChart s)ᴴ * codeChart s = 1)
    (wire : ∀ s, (1 : Matrix (Fm.X s) (Fm.X s) ℂ) ∈ Rp.currentCodeMapBank (shores (codeWord s))
      (shores (codeWord s)) (currents (codeWord s)) (currents (codeWord s)) (codeChart s) (codeChart s))
    (cross : ∀ s t, Fm.cross s t ∈ Rp.currentCodeMapBank
      (Fin.append (shores (codeWord s)) (shores (codeWord t))) (Fin.append (shores (codeWord t)) (shores (codeWord s)))
      (Fin.append (currents (codeWord s)) (currents (codeWord t)))
      (Fin.append (currents (codeWord t)) (currents (codeWord s)))
      (orderedProductChart (codeChart s) (codeChart t)) (orderedProductChart (codeChart t) (codeChart s)))
    (comul : ∀ s, copyMatrix (Fm.X s) ∈ Rp.currentCodeMapBank (shores (codeWord s))
      (Fin.append (shores (codeWord s)) (shores (codeWord s))) (currents (codeWord s))
      (Fin.append (currents (codeWord s)) (currents (codeWord s))) (codeChart s)
      (orderedProductChart (codeChart s) (codeChart s)))
    {a b : ℕ} {w : Fin (a + 1) → σ} {v : Fin (b + 1) → σ} {M : Matrix (Fin (b + 1) → Fm.Pt) (Fin (a + 1) → Fm.Pt) ℂ}
    (h : Fm.ExchangeCopy w v M) :
    ScaledFrameMem codeWord codeChart w v ((Fm.sectorMat v)ᴴ * M * Fm.sectorMat w) := by
  induction h with
  | exchange π w v hv => exact Or.inr (ResiduePalette.scaledMem_of_mem (frameExchange_mem iso wire cross π w v hv))
  | copy w v hv => exact scaledFrameMem_copyLast wire comul _ w v hv
  | comp hB _ ihB ihA =>
    rw [Fm.sectorConj_comp _ _ _ _ _ hB.sector]
    exact ScaledFrameMem.comp iso ihB ihA

end Codes

/-! ### The merged maps on a frame datum of the palette -/

section Datum

variable {q : ℕ} {Pr : Presentation q q} {Pal : ResiduePalette Pr} {σ : Type} [Fintype σ] [DecidableEq σ]
  {F : CodeFamily σ} {L : Type} {Yl : L → Type} [∀ a, Fintype (Yl a)] [∀ a, DecidableEq (Yl a)]
  (Dd : Fine.PaletteFrameData Pal F Yl)

/-- **A member of the frame `sort'` beside a word, conjugated by a scaled frame member from `sort` to `sort'` beside
the identity of the word, is zero or a member of the frame `sort` beside the word.** -/
theorem conj_mem_of_scaledFrameMem (adj : Pal.AdjointClosed) {n n' : ℕ} {sort : Fin (n + 2) → σ}
    {sort' : Fin (n' + 2) → σ} {Mg : Matrix (F.Tup sort') (F.Tup sort) ℂ}
    (hMg : ScaledFrameMem Dd.codeWord Dd.codeChart sort sort' Mg) {u : Word L}
    {X : Matrix (F.Tup sort' × Fine.wordTy Yl u) (F.Tup sort' × Fine.wordTy Yl u) ℂ} (hX : X ∈ Dd.mem sort' u u) :
    (Mg ⊗ₖ (1 : Matrix (Fine.wordTy Yl u) (Fine.wordTy Yl u) ℂ))ᴴ * X *
        (Mg ⊗ₖ (1 : Matrix (Fine.wordTy Yl u) (Fine.wordTy Yl u) ℂ)) = 0 ∨
      (Mg ⊗ₖ (1 : Matrix (Fine.wordTy Yl u) (Fine.wordTy Yl u) ℂ))ᴴ * X *
        (Mg ⊗ₖ (1 : Matrix (Fine.wordTy Yl u) (Fine.wordTy Yl u) ℂ)) ∈ Dd.mem sort u u := by
  rcases hMg with rfl | hMg
  · left
    simp
  right
  have h1 : Mg ⊗ₖ (1 : Matrix (Fine.wordTy Yl u) (Fine.wordTy Yl u) ℂ) ∈ Pal.ScaledMem (Dd.fullShores sort u)
      (Dd.fullShores sort' u) (Dd.fullCurrents sort u) (Dd.fullCurrents sort' u) (Dd.fullChart sort u)
      (Dd.fullChart sort' u) :=
    ResiduePalette.scaledMem_parallel hMg (ResiduePalette.scaledMem_of_mem (Dd.pal_wire u))
  have h2 := ResiduePalette.scaledMem_series (Dd.full_iso sort' u) h1 hX
  have h3 := ResiduePalette.scaledMem_series (Dd.full_iso sort' u) h2 (ResiduePalette.scaledMem_adjoint' adj h1)
  rw [Matrix.mul_assoc]
  exact h3

/-- The tuples of a frame beside the tensor of two words, regrouped, the second word renamed by `eu`. -/
abbrev tensorRegroup {n : ℕ} (sort : Fin (n + 2) → σ) {a b : Word L} {Yu : Type} (eu : Yu ≃ Fine.wordTy Yl b) :
    F.Tup sort × Fine.wordTy Yl (.tensor a b) ≃ (F.Tup sort × Fine.wordTy Yl a) × Yu :=
  (Equiv.prodAssoc (F.Tup sort) (Fine.wordTy Yl a) (Fine.wordTy Yl b)).symm.trans ((Equiv.refl _).prodCongr eu.symm)

/-- A matrix beside two identities, regrouped with the second factor renamed, is the matrix beside the identity of the
product. -/
theorem kronecker_one_regroup_prod {T T' W V Yu : Type} [DecidableEq W] [DecidableEq V] [DecidableEq Yu]
    (Mg : Matrix T' T ℂ) (eu : Yu ≃ V) :
    ((Mg ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Yu Yu ℂ)).submatrix
        ((Equiv.prodAssoc T' W V).symm.trans ((Equiv.refl _).prodCongr eu.symm))
        ((Equiv.prodAssoc T W V).symm.trans ((Equiv.refl _).prodCongr eu.symm)) =
      Mg ⊗ₖ ((1 : Matrix W W ℂ) ⊗ₖ (1 : Matrix V V ℂ)) := by
  ext ⟨x', w', v'⟩ ⟨x, w, v⟩
  by_cases h1 : w' = w <;> by_cases h2 : v' = v <;> simp [Matrix.kroneckerMap_apply, h1, h2]

/-- A matrix beside the identities of two words, regrouped, is the matrix beside the identity of their tensor. -/
theorem kronecker_one_regroup {n n' : ℕ} {sort : Fin (n + 2) → σ} {sort' : Fin (n' + 2) → σ}
    (Mg : Matrix (F.Tup sort') (F.Tup sort) ℂ) {a b : Word L} {Yu : Type} [DecidableEq Yu]
    (eu : Yu ≃ Fine.wordTy Yl b) :
    ((Mg ⊗ₖ (1 : Matrix (Fine.wordTy Yl a) (Fine.wordTy Yl a) ℂ)) ⊗ₖ (1 : Matrix Yu Yu ℂ)).submatrix
        (tensorRegroup sort' eu) (tensorRegroup sort eu) =
      Mg ⊗ₖ (1 : Matrix (Fine.wordTy Yl (.tensor a b)) (Fine.wordTy Yl (.tensor a b)) ℂ) := by
  rw [show (1 : Matrix (Fine.wordTy Yl (.tensor a b)) (Fine.wordTy Yl (.tensor a b)) ℂ) =
      (1 : Matrix (Fine.wordTy Yl a) (Fine.wordTy Yl a) ℂ) ⊗ₖ (1 : Matrix (Fine.wordTy Yl b) (Fine.wordTy Yl b) ℂ)
    from Matrix.one_kronecker_one.symm]
  exact kronecker_one_regroup_prod Mg eu

/-- **A member of the frame `sort'` beside two words, conjugated by a scaled frame member from `sort` to `sort'`
beside their identities, is zero or a member of the frame `sort` beside the two words**, the tuples regrouped. -/
theorem conj_mem_regroup (adj : Pal.AdjointClosed) {n n' : ℕ} {sort : Fin (n + 2) → σ} {sort' : Fin (n' + 2) → σ}
    {Mg : Matrix (F.Tup sort') (F.Tup sort) ℂ} (hMg : ScaledFrameMem Dd.codeWord Dd.codeChart sort sort' Mg)
    {a b : Word L} {Yu : Type} [Fintype Yu] [DecidableEq Yu] (eu : Yu ≃ Fine.wordTy Yl b)
    {X : Matrix ((F.Tup sort' × Fine.wordTy Yl a) × Yu) ((F.Tup sort' × Fine.wordTy Yl a) × Yu) ℂ}
    (hX : X.submatrix (tensorRegroup sort' eu) (tensorRegroup sort' eu) ∈ Dd.mem sort' (.tensor a b) (.tensor a b)) :
    ((Mg ⊗ₖ (1 : Matrix (Fine.wordTy Yl a) (Fine.wordTy Yl a) ℂ)) ⊗ₖ (1 : Matrix Yu Yu ℂ))ᴴ * X *
        ((Mg ⊗ₖ (1 : Matrix (Fine.wordTy Yl a) (Fine.wordTy Yl a) ℂ)) ⊗ₖ (1 : Matrix Yu Yu ℂ)) = 0 ∨
      (((Mg ⊗ₖ (1 : Matrix (Fine.wordTy Yl a) (Fine.wordTy Yl a) ℂ)) ⊗ₖ (1 : Matrix Yu Yu ℂ))ᴴ * X *
        ((Mg ⊗ₖ (1 : Matrix (Fine.wordTy Yl a) (Fine.wordTy Yl a) ℂ)) ⊗ₖ (1 : Matrix Yu Yu ℂ))).submatrix
          (tensorRegroup sort eu) (tensorRegroup sort eu) ∈ Dd.mem sort (.tensor a b) (.tensor a b) := by
  have e : (((Mg ⊗ₖ (1 : Matrix (Fine.wordTy Yl a) (Fine.wordTy Yl a) ℂ)) ⊗ₖ (1 : Matrix Yu Yu ℂ))ᴴ * X *
        ((Mg ⊗ₖ (1 : Matrix (Fine.wordTy Yl a) (Fine.wordTy Yl a) ℂ)) ⊗ₖ (1 : Matrix Yu Yu ℂ))).submatrix
          (tensorRegroup sort eu) (tensorRegroup sort eu) =
      (Mg ⊗ₖ (1 : Matrix (Fine.wordTy Yl (.tensor a b)) (Fine.wordTy Yl (.tensor a b)) ℂ))ᴴ *
        X.submatrix (tensorRegroup sort' eu) (tensorRegroup sort' eu) *
        (Mg ⊗ₖ (1 : Matrix (Fine.wordTy Yl (.tensor a b)) (Fine.wordTy Yl (.tensor a b)) ℂ)) := by
    rw [← Matrix.submatrix_mul_equiv _ _ _ (tensorRegroup sort' eu),
      ← Matrix.submatrix_mul_equiv _ _ _ (tensorRegroup sort' eu), ← Matrix.conjTranspose_submatrix,
      kronecker_one_regroup Mg eu]
  rcases conj_mem_of_scaledFrameMem Dd adj hMg hX with h | h
  · left
    have z : (((Mg ⊗ₖ (1 : Matrix (Fine.wordTy Yl a) (Fine.wordTy Yl a) ℂ)) ⊗ₖ (1 : Matrix Yu Yu ℂ))ᴴ * X *
        ((Mg ⊗ₖ (1 : Matrix (Fine.wordTy Yl a) (Fine.wordTy Yl a) ℂ)) ⊗ₖ (1 : Matrix Yu Yu ℂ))).submatrix
          (tensorRegroup sort eu) (tensorRegroup sort eu) = 0 := by
      rw [e, h]
    ext i j
    have zij := congrFun (congrFun z ((tensorRegroup sort eu).symm i)) ((tensorRegroup sort eu).symm j)
    simpa using zij
  · right
    rw [e]
    exact h

variable {Dd}

section Pairs

variable (F' : CodeFamily Bool) (O : OuterOpening F') {Ylb : L → Type} [∀ a, Fintype (Ylb a)]
  [∀ a, DecidableEq (Ylb a)] (Db : Fine.PaletteFrameData Pal F' Ylb)
  (cross : ∀ s t, F'.cross s t ∈ Pal.currentCodeMapBank
    (Fin.append (shores (Db.codeWord s)) (shores (Db.codeWord t)))
    (Fin.append (shores (Db.codeWord t)) (shores (Db.codeWord s)))
    (Fin.append (currents (Db.codeWord s)) (currents (Db.codeWord t)))
    (Fin.append (currents (Db.codeWord t)) (currents (Db.codeWord s)))
    (orderedProductChart (Db.codeChart s) (Db.codeChart t)) (orderedProductChart (Db.codeChart t) (Db.codeChart s)))
  (comul : ∀ s, copyMatrix (F'.X s) ∈ Pal.currentCodeMapBank (shores (Db.codeWord s))
    (Fin.append (shores (Db.codeWord s)) (shores (Db.codeWord s))) (currents (Db.codeWord s))
    (Fin.append (currents (Db.codeWord s)) (currents (Db.codeWord s))) (Db.codeChart s)
    (orderedProductChart (Db.codeChart s) (Db.codeChart s)))

include cross comul in
/-- **The raw merges of `p` numbered pairs are scaled frame members** from the old frame to the frame with the pairs,
when the crossings and the COPY coproducts of the codes are members. -/
theorem rawAdjoinedMergeOn_scaledFrameMem (p : ℕ) (c : Fin p → PositionPair F' O) :
    ScaledFrameMem Db.codeWord Db.codeChart O.sort (adjoinedSort F' O p) (rawAdjoinedMergeOn F' O p c) :=
  scaledFrameMem_of_exchangeCopy Db.codeIso Db.codeWire cross comul (rawPairMerges_exchangeCopy F' O p c)

variable (J : Type) [Fintype J] [DecidableEq J] (eJ : J ≃ Fin (Fintype.card J))

include cross comul in
/-- **The raw merges of the pairs `J` are scaled frame members** from the old frame to the frame with the pairs. -/
theorem rawAdjoinedMerge_scaledFrameMem (c : J → PositionPair F' O) :
    ScaledFrameMem Db.codeWord Db.codeChart O.sort (adjoinedSort F' O (Fintype.card J)) (rawAdjoinedMerge F' O J eJ c)
        :=
  rawAdjoinedMergeOn_scaledFrameMem F' O Db cross comul _ _

include cross comul in
/-- **The map merged by the raw merges of the pairs is zero or a member of the old frame** beside two words, the
tuples regrouped, when the map is a member of the frame with the pairs (`X_c = (Mg_raw c ⊗ 1 ⊗ 1)ᴴ X
(Mg_raw c ⊗ 1 ⊗ 1)`). -/
theorem rawAdjoinedMerge_conj_mem (adj : Pal.AdjointClosed) (c : J → PositionPair F' O) {a b : Word L} {Yu : Type}
    [Fintype Yu] [DecidableEq Yu] (eu : Yu ≃ Fine.wordTy Ylb b)
    {X : Matrix ((F'.Tup (adjoinedSort F' O (Fintype.card J)) × Fine.wordTy Ylb a) × Yu)
      ((F'.Tup (adjoinedSort F' O (Fintype.card J)) × Fine.wordTy Ylb a) × Yu) ℂ}
    (hX : X.submatrix (tensorRegroup (adjoinedSort F' O (Fintype.card J)) eu)
        (tensorRegroup (adjoinedSort F' O (Fintype.card J)) eu) ∈
      Db.mem (adjoinedSort F' O (Fintype.card J)) (.tensor a b) (.tensor a b)) :
    ((rawAdjoinedMerge F' O J eJ c ⊗ₖ (1 : Matrix (Fine.wordTy Ylb a) (Fine.wordTy Ylb a) ℂ)) ⊗ₖ
          (1 : Matrix Yu Yu ℂ))ᴴ * X *
        ((rawAdjoinedMerge F' O J eJ c ⊗ₖ (1 : Matrix (Fine.wordTy Ylb a) (Fine.wordTy Ylb a) ℂ)) ⊗ₖ
          (1 : Matrix Yu Yu ℂ)) = 0 ∨
      (((rawAdjoinedMerge F' O J eJ c ⊗ₖ (1 : Matrix (Fine.wordTy Ylb a) (Fine.wordTy Ylb a) ℂ)) ⊗ₖ
          (1 : Matrix Yu Yu ℂ))ᴴ * X *
        ((rawAdjoinedMerge F' O J eJ c ⊗ₖ (1 : Matrix (Fine.wordTy Ylb a) (Fine.wordTy Ylb a) ℂ)) ⊗ₖ
          (1 : Matrix Yu Yu ℂ))).submatrix (tensorRegroup O.sort eu) (tensorRegroup O.sort eu) ∈
        Db.mem O.sort (.tensor a b) (.tensor a b) :=
  conj_mem_regroup Db adj (rawAdjoinedMerge_scaledFrameMem F' O Db cross comul J eJ c) eu hX

end Pairs

end Datum

end SymPlGH.Evaluation.Odd.Record
