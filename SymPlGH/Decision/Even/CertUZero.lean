module

public import SymPlGH.Decision.Even.CertFamilies
public import SymPlGH.Decision.Even.CertUDec

/-!
# The unmarked root readings vanish off the unit name

Section 42 (the spans are taken over the trees, multiplicities and endpoint choices, retaining the physical
colours as indices; the empty interval contributes `H_0`, and `U_i = 0` is required for `i ≠ 0`, so every
unmarked tree is allowed at every cut). An unmarked tree rooted at a vertex corner is a piece with no parent leg
(parent code `0`) with its slots filled; its reading at the name `i` is the contraction of a fill state of type
`(slots, i)` with the tensor of the piece. The fill states lie in the span of the list of their type (the closure of
Section 42), so `U_i = 0` for `i ≠ 0` is the identity `v · T_π = 0` for every root piece `π`, every name code `i ≠ 0`
and every list vector `v` of the fill type `(1, 0, slots, i, 0)` (`uzeroIds`). These are the further identities
`uzeroOf`; in the slot model they give that every unmarked root reading at a name other than `R₀` vanishes
(`rootReading_zero`, `rootReading_span_zero`). The further identities of an even certificate with this test are
`moreV := moreU ++ uzeroOf`, with the bounded specification `evenSpecV`.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Cert

open CategoryTheory MonoidalCategory SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal Matrix
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Even
open SymPlGH.Decision.Run (SheetCode)

/-- **The identities of `U_i = 0`**: `v · T_π = 0` for every piece `π` with parent code `0`, every name code `i ≠ 0`
and every list vector `v` of the fill type of `π` at `i`. -/
def uzeroIds (s : Shape) (lay : EvenLayout) : List (List MTok × List MTok) :=
  lay.pieces.flatMap fun p => if p.1 = 0 then (names s).flatMap fun i => if i = 0 then [] else
    (listSlots s lay (1, 0, p.2.1, i, 0)).map fun v => zeroId (bin (slotTok v) (slotTok (pslot p)) 2) else []

/-- **The further identities of `U_i = 0`.** -/
def uzeroOf (_c : SheetCode) (_cc : Option SymPlGH.Decision.Branch.CycCode) (s : Shape) (lay : EvenLayout) : Ids :=
  uzeroIds s lay

/-- The flat product is additive in its left factor. -/
theorem fmul_sum_left {r n c : ℕ} (T : FM) {W₁ W₂ : FM} :
    fmul r n c (W₁ + W₂) T = fmul r n c W₁ T + fmul r n c W₂ T := by
  funext i j
  simp only [fmul, Pi.add_apply]
  split_ifs
  · rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ => add_mul _ _ _
  · simp

/-- The flat product is linear in its left factor under scalars. -/
theorem fmul_smul_left {r n c : ℕ} (T : FM) (a : ℂ) (W : FM) : fmul r n c (a • W) T = a • fmul r n c W T := by
  funext i j
  simp only [fmul, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => mul_assoc _ _ _
  · simp

section Slot

variable {s : Shape} {lay : EvenLayout} {A : ℕ → FM} (M : Model (evenAug s lay) A) (Dt : M.WData)
  (h : EvenFlat M.r M.R M.D) (hP : Dt.P.Unitary M.d) (hE : Dt.E.Isometric M.d)
  (hok : LayOK s lay)
include hok

/-- **Every unmarked root reading at a name other than `R₀` vanishes** (Section 42, `U_i = 0`): for every piece with no
parent leg and every remainder `r`, the contraction of every list vector of the fill type at `r` with the tensor of the
piece is zero. -/
theorem rootReading_zero
    (hz : ∀ e ∈ uzeroIds s lay, PairAt ((evenAug s lay).mat A) (evenAug s lay).rows (evenAug s lay).cols e) :
    ∀ π : (alphaOf M Dt h hP hE lay).Piece, (alphaOf M Dt h hP hE lay).parent π = none → ∀ r : (evenAug s lay).Rem,
      ∀ V ∈ flatL M Dt h hP hE (.inl (.inr ((alphaOf M Dt h hP hE lay).sig π, some r))),
        fmul ((numOf M Dt h hP hE lay).hn (some r)).n ((numOf M Dt h hP hE lay).sig ((alphaOf M Dt h hP hE lay).sig π)).n
          ((numOf M Dt h hP hE lay).po ((alphaOf M Dt h hP hE lay).parent π)).n V (TFof M Dt h hP hE π) = 0 := by
  intro π hnone r V hV
  have hpm := List.get_mem lay.pieces π
  have hp0 : (lay.pieces.get π).1 = 0 := by
    have hn' : decPar lay (lay.pieces.get π).1 = none := hnone
    by_contra h0
    rcases hok.parent _ hpm with h0' | h1
    · exact h0 h0'
    · unfold decPar at hn'
      simp [h0, h1] at hn'
  have hsig := sigCode_sig M Dt h hP hE hok π
  have hkey : keyOf M Dt h hP hE (.inl (.inr ((alphaOf M Dt h hP hE lay).sig π, some r))) =
      (1, 0, (lay.pieces.get π).2.1, (evenAug s lay).ocode (some r), 0) := by
    show (1, 0, sigCode _, _, 0) = _
    erw [hsig]
  have hkIn := keyOf_mem M Dt h hP hE hok (.inl (.inr ((alphaOf M Dt h hP hE lay).sig π, some r)))
    (FillReach.sig π)
  rw [hkey] at hkIn
  have hV' : V ∈ (listSlots s lay (1, 0, (lay.pieces.get π).2.1, (evenAug s lay).ocode (some r), 0)).map
      ((evenAug s lay).mat A) := by rw [← hkey]; exact hV
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hV'
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hk
  have hm' := List.mem_range.mp hm
  have hrow : (evenAug s lay).rows (pslot (lay.pieces.get π)) = sigSz s lay (lay.pieces.get π).2.1 := by
    rw [evenAug_rows_old s lay (hok.slotIdx _ hpm), hok.rows _ hpm]
  have hcol : (evenAug s lay).cols (pslot (lay.pieces.get π)) = parSz lay (lay.pieces.get π).1 := by
    rw [evenAug_cols_old s lay (hok.slotIdx _ hpm), hok.cols _ hpm]
  have hev := Ev.mul (ev_listSlot (A := A) hkIn hm') (ev_slot (o := fOps ((evenAug s lay).mat A))
    (rows := (evenAug s lay).rows) (cols := (evenAug s lay).cols) (pslot (lay.pieces.get π))) (by
      rw [hrow]; rfl)
  have hmem : zeroId (bin (slotTok (listSlot s lay (1, 0, (lay.pieces.get π).2.1, (evenAug s lay).ocode (some r), 0) m))
      (slotTok (pslot (lay.pieces.get π))) 2) ∈ uzeroIds s lay := by
    refine List.mem_flatMap.mpr ⟨_, hpm, ?_⟩
    simp only [hp0, ↓reduceIte]
    refine List.mem_flatMap.mpr ⟨(evenAug s lay).ocode (some r), ocode_mem_names (some r), ?_⟩
    simp only [Shape.ocode, Nat.add_one_ne_zero, ↓reduceIte]
    exact List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨m, hm, rfl⟩, rfl⟩
  have hzero := eq_zero_of_pairAt' (boxed_fmul _ _ _ _ _) hev (hz _ hmem)
  rw [hn_n M Dt h hP hE hok, sig_n M Dt h hP hE hok,
    show ((alphaOf M Dt h hP hE lay).parent π) = decPar lay (lay.pieces.get π).1 from rfl,
    po_n M Dt h hP hE _ (hok.parent _ hpm)]
  erw [hsig]
  rw [← hcol]
  exact hzero

/-- **Every unmarked root reading at a name other than `R₀` of the span of the list vanishes.** -/
theorem rootReading_span_zero
    (hz : ∀ e ∈ uzeroIds s lay, PairAt ((evenAug s lay).mat A) (evenAug s lay).rows (evenAug s lay).cols e)
    (π : (alphaOf M Dt h hP hE lay).Piece) (hnone : (alphaOf M Dt h hP hE lay).parent π = none)
    (r : (evenAug s lay).Rem) :
    ∀ W ∈ FSpan (flatL M Dt h hP hE (.inl (.inr ((alphaOf M Dt h hP hE lay).sig π, some r)))),
      fmul ((numOf M Dt h hP hE lay).hn (some r)).n ((numOf M Dt h hP hE lay).sig ((alphaOf M Dt h hP hE lay).sig π)).n
        ((numOf M Dt h hP hE lay).po ((alphaOf M Dt h hP hE lay).parent π)).n W (TFof M Dt h hP hE π) = 0 := by
  intro W hW
  induction hW using Submodule.span_induction with
  | mem x hx => exact rootReading_zero M Dt h hP hE hok hz π hnone r x hx
  | zero => funext i j; simp [fmul]
  | add x y _ _ hx hy => rw [fmul_sum_left, hx, hy, add_zero]
  | smul a x _ hx => rw [fmul_smul_left, hx, smul_zero]

end Slot

/-! ### The branch with the test -/

open Primrec in
/-- **The identities of `U_i = 0` are primitive recursive.** -/
theorem uzeroIds_primrec : Primrec fun x : Shape × EvenLayout => uzeroIds x.1 x.2 := by
  have hS : Primrec fun x : Shape × EvenLayout => x.1 := fst
  have hL : Primrec fun x : Shape × EvenLayout => x.2 := snd
  -- contexts: (x, p), ((x, p), i), (((x, p), i), v)
  have c1 : Primrec fun z : (Shape × EvenLayout) × (ℕ × List ℕ × ℕ) => z.1 := fst
  have c2 : Primrec fun z : ((Shape × EvenLayout) × (ℕ × List ℕ × ℕ)) × ℕ => z.1.1 := fst.comp fst
  have p2 : Primrec fun z : ((Shape × EvenLayout) × (ℕ × List ℕ × ℕ)) × ℕ => z.1.2 := snd.comp fst
  have key : Primrec fun z : ((Shape × EvenLayout) × (ℕ × List ℕ × ℕ)) × ℕ => ((1, 0, z.1.2.2.1, z.2, 0) : Key) :=
    Primrec.pair (const 1) (Primrec.pair (const 0) (Primrec.pair (fst.comp (snd.comp p2))
      (Primrec.pair snd (const 0))))
  have tok : Primrec fun z : (((Shape × EvenLayout) × (ℕ × List ℕ × ℕ)) × ℕ) × ℕ =>
      zeroId (bin (slotTok z.2) (slotTok (pslot z.1.1.2)) 2) :=
    pr_zeroId (pr_bin (pr_slotTok snd) (pr_slotTok (pr_pslot (snd.comp (fst.comp fst)))) (const 2))
  have perI : Primrec fun z : ((Shape × EvenLayout) × (ℕ × List ℕ × ℕ)) × ℕ =>
      (listSlots z.1.1.1 z.1.1.2 (1, 0, z.1.2.2.1, z.2, 0)).map fun v => zeroId (bin (slotTok v) (slotTok (pslot z.1.2)) 2) :=
    list_map (pr_listSlots (hS.comp c2) (hL.comp c2) key) tok.to₂
  have perI' : Primrec fun z : ((Shape × EvenLayout) × (ℕ × List ℕ × ℕ)) × ℕ =>
      if z.2 = 0 then [] else (listSlots z.1.1.1 z.1.1.2 (1, 0, z.1.2.2.1, z.2, 0)).map fun v =>
        zeroId (bin (slotTok v) (slotTok (pslot z.1.2)) 2) :=
    Primrec.ite (Primrec.eq.comp snd (const 0)) (const []) perI
  have perP : Primrec fun z : (Shape × EvenLayout) × (ℕ × List ℕ × ℕ) =>
      if z.2.1 = 0 then (names z.1.1).flatMap fun i => if i = 0 then [] else
        (listSlots z.1.1 z.1.2 (1, 0, z.2.2.1, i, 0)).map fun v => zeroId (bin (slotTok v) (slotTok (pslot z.2)) 2)
      else [] :=
    Primrec.ite (Primrec.eq.comp (fst.comp snd) (const 0)) (list_flatMap (pr_names (hS.comp c1)) perI'.to₂) (const [])
  exact (list_flatMap (pr_pieces hL) perP.to₂).of_eq fun _ => rfl

/-- **The further identities of an even certificate with the test `U_i = 0`.** -/
def moreV (c : SheetCode) (cc : Option SymPlGH.Decision.Branch.CycCode) (s : Shape) (lay : EvenLayout) : Ids :=
  moreU c cc s lay ++ uzeroOf c cc s lay

/-- **The further identities with the test `U_i = 0` are computable.** -/
theorem moreV_computable :
    Computable fun x : SheetCode × Option SymPlGH.Decision.Branch.CycCode × Shape × EvenLayout =>
      moreV x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  have h2 : Computable fun x : SheetCode × Option SymPlGH.Decision.Branch.CycCode × Shape × EvenLayout =>
      uzeroOf x.1 x.2.1 x.2.2.1 x.2.2.2 :=
    (uzeroIds_primrec.to_comp.comp (Computable.snd.comp Computable.snd)).of_eq fun _ => rfl
  exact (Computable.list_append.comp moreU_computable h2).of_eq fun _ => rfl

/-- **Passing `moreV` passes `moreU`** (and hence `moreT`): the earlier laws hold at a certificate passing `moreV`. -/
theorem evenValid_moreU_of_moreV {c : SheetCode} {cc : Option SymPlGH.Decision.Branch.CycCode} {s : Shape}
    (hv : evenValid moreV c cc s = true) : evenValid moreU c cc s = true :=
  evenValid_mono (fun _ _ _ _ _ he => List.mem_append_left _ he) hv

/-- **The identities of `U_i = 0` hold** at matrices of the augmented shape with its further identities, at a
certificate passing `moreV`. -/
theorem uzeroIds_of_moreV {c : SheetCode} {cc : Option SymPlGH.Decision.Branch.CycCode} {s : Shape} {A : ℕ → FM}
    (hv : evenValid moreV c cc s = true) (hex : (evenAug s (layOf s)).Extra A) :
    ∀ e ∈ uzeroIds s (layOf s), PairAt ((evenAug s (layOf s)).mat A) (evenAug s (layOf s)).rows
      (evenAug s (layOf s)).cols e := fun e he =>
  hex e (by rw [evenAug_extra]; exact List.mem_append_left _ (List.mem_append_left _
    (evenValid_more hv e (List.mem_append_right _ he))))

end SymPlGH.Decision.Even.Cert
