module

public import SymPlGH.Paper.Section14WrapCrossChiReads
public import SymPlGH.Paper.Section14WrapCrossChiTyped
public import SymPlGH.Paper.Section14WrapCrossChiWordExpand
public import SymPlGH.Paper.Section14PlusCrossWrapChiDrop
public import SymPlGH.Paper.Section14PlusCrossDualWordTableAt

/-!
# The typed pieces of the crossings of a crossing wrap by a string at `D⁺` (Lemma 14.51)

In the proof of Lemma 14.51 the cup of a numbered letter pairs a summand with its image under the matching. At the typed
datum of `D⁺` the genuine cup of a typed letter factors at a slot read on both of its legs and its genuine cap has a
right inverse after such readers, the letter and its dual being lines (`plusLetterCup_crossFac`,
`plusLetterCap_rightInv`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.StepsDiscs
open SymPlGH.Paper.Section14Composite

/-- The letters of a typed word are typed letters of the letters of the word. -/
theorem mem_typedWordAt_of {L' : PlanarCounting.Statement.ExactFieldPresentation} {R' : RecordDatum L'} {n : ℕ}
    {H : Type} [Group H] (T' : LiftedLetters R' n H) (lo : Letter → Fin n) (tl : Letter → H → Letter) :
    ∀ (w : Word) (l : H) (a : Letter), a ∈ typedWordAt T' lo tl w l → ∃ y ∈ w, ∃ l', a = tl y l'
  | [], _, _, h => absurd h List.not_mem_nil
  | y :: w, l, a, h => by
      rcases List.mem_cons.mp h with h | h
      · exact ⟨y, List.mem_cons_self, l, h⟩
      · obtain ⟨y', hy', l', e⟩ := mem_typedWordAt_of T' lo tl w _ a h
        exact ⟨y', List.mem_cons_of_mem _ hy', l', e⟩

/-- The genuine cap of a letter, with its words, is the cap coupon of its datum letter. -/
theorem sigma_letterCapOf' {L' : PlanarCounting.Statement.ExactFieldPresentation} {R' : RecordDatum L'}
    (lo : Letter → Fin R'.letters) (hd : ∀ a, lo (dualLetter a) = R'.dual (lo a)) (y : Letter) :
    (⟨_, _, letterCapOf lo hd y⟩ : Σ u v, OExpr R'.signature u v) = ⟨_, _, datumCapE R' (lo y)⟩ := by
  unfold letterCapOf datumCapE
  exact ((Record.Direct.sigma_castTarget _ _).trans (Record.Direct.sigma_castSource _ _)).trans
    ((Record.Direct.sigma_castTarget _ _).trans (Record.Direct.sigma_castSource _ _)).symm

end SymPlGH.Paper.Section14Record

namespace SymPlGH.Paper.StepsDiscs

open Matrix SymPlGH.Evaluation.Odd.Record RecordDatum SymPlGH.Record.Direct SymPlGH.Paper.Section14Record
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

section Datum

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e names dimOf) {L : ExactFieldPresentation} {f : ℂ → L.K} {conj : L.K →+* L.K}
  (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
  (hc : ∀ x, L.complexEmbedding (conj x) = starRingEnd ℂ (L.complexEmbedding x))

include hf hc in
/-- **The genuine cup of a letter of an even datum factors at a slot read on both of its legs** (Lemma 14.51), the
letter and its dual being lines meeting every block on the left. -/
theorem letterCupOf_datum_crossFac (laws : (C.datum f conj).Laws) {M : MoritaLines (C.datum f conj) laws}
    {hsize : ∀ c, 0 < M.size c} (ML : MultLines M hsize) (t : Letter) (hb : M.isLine (C.lo t))
    (hb' : M.isLine ((C.datum f conj).dual (C.lo t)))
    (hrow : ∀ (i : Fin ((C.datum f conj).readerCount (C.lo t))) c, ∃ c', 0 < M.mult (C.lo t) i c c') (n : ℕ) :
    ∀ ℓ, (C.datum f conj).ConsistentNode laws (letterCupOf (R := C.datum f conj) C.lo (C.lo_dual_datum (f := f) (conj := conj)) t) ℓ →
      CrossFac ((C.datum f conj).selAtO laws [C.lo t, C.lo (dualLetter t)] (optPos [some n, some n]))
        ((C.datum f conj).unitOf laws (letterCupOf (R := C.datum f conj) C.lo (C.lo_dual_datum (f := f) (conj := conj)) t) ℓ) :=
  transfer_sigma (FactorProp (C.datum f conj) laws (optPos [some n, some n]))
    (sigma_letterCupOf (R := C.datum f conj) C.lo (C.lo_dual_datum (f := f) (conj := conj)) t).symm
    (factorProp_datumCupE C hf hc laws ML _ hb hb' hrow n)

include hf hc in
/-- **The genuine cap of a letter of an even datum has a right inverse after the readers of its two legs at a common
slot** (Lemma 14.51), the slot of the dual letter meeting every block on the left. -/
theorem letterCapOf_datum_rightInv (laws : (C.datum f conj).Laws) (M : MoritaLines (C.datum f conj) laws)
    (t : Letter) (n : ℕ) (hn : n < (C.datum f conj).readerCount (C.lo (dualLetter t)))
    (hn' : n < (C.datum f conj).readerCount (C.lo t))
    (hrow : ∀ c, ∃ c', 0 < M.mult (C.lo (dualLetter t)) ⟨n, hn⟩ c c') :
    ∀ ℓ, (C.datum f conj).ConsistentNode laws (letterCapOf (R := C.datum f conj) C.lo (C.lo_dual_datum (f := f) (conj := conj)) t) ℓ →
      ∃ W : Matrix ((C.datum f conj).Reg × WordIdx (C.datum f conj).letterDim [C.lo (dualLetter t), C.lo t])
          ((C.datum f conj).Reg × WordIdx (C.datum f conj).letterDim []) L.K,
        (C.datum f conj).unitOf laws (letterCapOf (R := C.datum f conj) C.lo (C.lo_dual_datum (f := f) (conj := conj)) t) ℓ *
          (C.datum f conj).selAtO laws [C.lo (dualLetter t), C.lo t] (optPos [some n, some n]) * W = 1 := by
  classical
  have hd : C.lo (dualLetter t) = (C.datum f conj).dual (C.lo t) := C.lo_dual_datum t
  refine transfer_sigma (fun u v e => ∀ ℓ, (C.datum f conj).ConsistentNode laws e ℓ →
      ∃ W : Matrix ((C.datum f conj).Reg × WordIdx (C.datum f conj).letterDim u)
        ((C.datum f conj).Reg × WordIdx (C.datum f conj).letterDim v) L.K,
        (C.datum f conj).unitOf laws e ℓ * (C.datum f conj).selAtO laws u (optPos [some n, some n]) * W = 1)
    (sigma_letterCapOf' (R' := C.datum f conj) C.lo (C.lo_dual_datum (f := f) (conj := conj)) t).symm ?_
  intro ℓ' hc'
  rw [unitOf_datumCapE laws (C.lo t) ℓ' hc']
  have hn₀ : n < (C.datum f conj).readerCount ((C.datum f conj).dual (C.lo t)) := by rw [← hd]; exact hn
  obtain ⟨Z, hZ⟩ := exists_datumCapE_sel_rightInv C hf hc laws M (C.lo t) n hn₀ hn' (by
    intro c
    obtain ⟨c', h'⟩ := hrow c
    refine ⟨c', ?_⟩
    have e1 : ∀ (a b : Fin (2 * names.length)) (hab : a = b) (i : Fin ((C.datum f conj).readerCount a)),
        M.mult a i c c' = M.mult b ⟨i.val, hab ▸ i.isLt⟩ c c' := by
      intro a b hab i; subst hab; rfl
    rw [e1 _ _ hd ⟨n, hn⟩] at h'
    exact h')
  refine ⟨Z, ?_⟩
  rw [← hZ, (C.datum f conj).selAt_eq_selAtO laws]
  congr 2

include hf hc in
set_option maxHeartbeats 4000000 in
/-- **The colour passing a whole string from its left carries its numbers and factors at an even datum** (Lemma
14.51): `crossXFac_crossRightXW_reads` with the laws of the genuine cups and caps of the letters of the string, the
letters, their duals and the datum duals being lines meeting every block on the left. -/
theorem crossXFac_crossRightXW_datum (laws : (C.datum f conj).Laws) {M : MoritaLines (C.datum f conj) laws}
    {hsize : ∀ c, 0 < M.size c} (ML : MultLines M hsize)
    (hrow : ∀ x, M.isLine x → ∀ (i : Fin ((C.datum f conj).readerCount x)) c, ∃ c', 0 < M.mult x i c c')
    (w : Word) (hw : ∀ a ∈ w, M.isLine (C.lo a) ∧ M.isLine ((C.datum f conj).dual (C.lo a)) ∧
      M.isLine (C.lo (dualLetter a)))
    {Y Yd : List (Fin (C.datum f conj).letters)} {c c₁ : Fin (C.datum f conj).letters}
    (rc : OExpr (C.datum f conj).signature [] (Y ++ Yd))
    (E : OExpr (C.datum f conj).signature (Yd ++ [c]) ([c₁] ++ Yd)) (rk : OExpr (C.datum f conj).signature (Yd ++ Y) [])
    (hrc : (⟨_, _, rc⟩ : Σ u v, OExpr (C.datum f conj).signature u v) =
      ⟨_, _, readCup C.lo (letterCupOf (R := C.datum f conj) C.lo (C.lo_dual_datum (f := f) (conj := conj))) w⟩)
    (hrk : (⟨_, _, rk⟩ : Σ u v, OExpr (C.datum f conj).signature u v) =
      ⟨_, _, readCap C.lo (letterCapOf (R := C.datum f conj) C.lo (C.lo_dual_datum (f := f) (conj := conj))) w⟩)
    (hYl : Y.length = w.length) (hYdl : Yd.length = w.length) (hEs : readSlots E = []) (ns : ℕ → ℕ)
    (hE : ∀ ℓE, (C.datum f conj).ConsistentNode laws E ℓE → (C.datum f conj).topLabel E ℓE = 1 ∧
      (C.datum f conj).unitOf laws E ℓE * (C.datum f conj).selAtO laws (Yd ++ [c])
          ((C.datum f conj).appendPosO Yd (fun k => some (ns (w.length - 1 - k))) (fun _ => none)) =
        (C.datum f conj).selAtO laws ([c₁] ++ Yd)
          ((C.datum f conj).appendPosO [c₁] (fun _ => none) (fun k => some (ns (w.length - 1 - k)))) *
          (C.datum f conj).unitOf laws E ℓE ∧
      ∃ (W : Matrix ((C.datum f conj).Reg × WordIdx (C.datum f conj).letterDim (Yd ++ [c]))
        ((C.datum f conj).Reg × WordIdx (C.datum f conj).letterDim ([c₁] ++ Yd)) L.K),
        (C.datum f conj).unitOf laws E ℓE * W = 1) :
    ∀ ℓ, (C.datum f conj).ConsistentNode laws (crossRightXW (crossPinvXW rc E rk)) ℓ →
      LayerReads (crossReadsPat w.length ns) (crossRightXW (crossPinvXW rc E rk)) ℓ →
      CrossXFac laws (colPos 1 (fun k => some (ns k))) (strPos Y.length (fun k => some (ns k)))
        (crossRightXW (crossPinvXW rc E rk)) ℓ :=
  crossXFac_crossRightXW_reads laws C.lo (C.lo_dual_datum (f := f) (conj := conj)) w
    (fun b => naturalCoupon_datumCup laws b) (fun b => naturalCoupon_datumCap laws b)
    (fun a ha n ℓ hcl => letterCupOf_datum_crossFac C hf hc laws ML a (hw a ha).1 (hw a ha).2.1
      (hrow _ (hw a ha).1) n ℓ hcl)
    (fun a ha n hn hn' ℓ hcl => letterCapOf_datum_rightInv C hf hc laws M a n hn hn'
      (hrow _ (hw a ha).2.2 ⟨n, hn⟩) ℓ hcl)
    rc E rk hrc hrk hYl hYdl hEs ns hE

end Datum

end SymPlGH.Paper.StepsDiscs
