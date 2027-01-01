module

public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedPairsBank
public import SymPlGH.Evaluation.Odd.Record.FrobFramePlacement
public import SymPlGH.Evaluation.Odd.Fine.PalettePairWords
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# The new codes of the frame word, regrouped in front of their cell words (Section 15)

Lemma 15.17 (`A` is presented by all the old slots, one old pair for every factor that is a
bundle), Section 15 (the lifts of the extra code factors), Lemma 13.19 (the passage through
a word is the successive passage through its letters).

The coordinates of a list of new codes are carried into their ambient coordinates (`FrameChain.listEmb`), and the
ambient coordinates are regrouped into the pairs of all the codes in front of all the cell words (`regroupMat`). Both
are members: `CodeRanges.listEmb_bank`, `CodeRanges.regroupMat_bank`, and their composite
`CodeRanges.newCodes_bank`. The regroupings of four factors are members by the associators (`bank_regroupRight`,
`bank_regroupLeft`); the chart of a word read on its palette word is its chart (`bank_palWordRight`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes SymPlGH.Decision.Spaces Word
open SymPlGH.Record.Direct (emptyChart)
open SymPlGH.OrderedCoordinateMatrix (ofEquiv ofEquiv_trans ofEquiv_prod ofEquiv_refl ofEquiv_mul)
open scoped Kronecker

/-- The identity read through a bijection of its rows is the permutation matrix of the inverse bijection. -/
theorem one_submatrix_ofEquiv {X Y : Type*} [Fintype X] [DecidableEq X] [DecidableEq Y] (f : Y ≃ X) :
    (1 : Matrix X X ℂ).submatrix f id = ofEquiv f.symm := by
  rw [← Matrix.mul_one (ofEquiv f.symm), ofEquiv_mul, Equiv.symm_symm]

section Regroup

variable {l r : ℕ} {Pq : Presentation l r} (R : ResiduePalette Pq)
  {a b c d : ℕ} {I J K E : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype K]
  [DecidableEq K] [Fintype E] [DecidableEq E]
  {u : Fin a → Bool} {v : Fin b → Bool} {w : Fin c → Bool} {x : Fin d → Bool}
  {pu : Fin a → R.PortCurrent} {pv : Fin b → R.PortCurrent} {pw : Fin c → R.PortCurrent}
  {px : Fin d → R.PortCurrent}
  {A : Matrix (Fin a → Fin l ⊕ Fin r) I ℂ} {B : Matrix (Fin b → Fin l ⊕ Fin r) J ℂ}
  {C : Matrix (Fin c → Fin l ⊕ Fin r) K ℂ} {G : Matrix (Fin d → Fin l ⊕ Fin r) E ℂ}

/-- **Regrouping `(A B)(C G)` as `A((B C) G)` is a member** when the identities of the four factors are. -/
theorem bank_regroupRight (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) (hC : Cᴴ * C = 1) (hG : Gᴴ * G = 1)
    (wA : (1 : Matrix I I ℂ) ∈ R.currentCodeMapBank u u pu pu A A)
    (wB : (1 : Matrix J J ℂ) ∈ R.currentCodeMapBank v v pv pv B B)
    (wC : (1 : Matrix K K ℂ) ∈ R.currentCodeMapBank w w pw pw C C)
    (wG : (1 : Matrix E E ℂ) ∈ R.currentCodeMapBank x x px px G G) :
    ofEquiv ((Equiv.prodAssoc I J (K × E)).trans ((Equiv.refl I).prodCongr (Equiv.prodAssoc J K E).symm)) ∈
      R.currentCodeMapBank (Fin.append (Fin.append u v) (Fin.append w x)) (Fin.append u (Fin.append (Fin.append v w) x))
        (Fin.append (Fin.append pu pv) (Fin.append pw px)) (Fin.append pu (Fin.append (Fin.append pv pw) px))
        (orderedProductChart (orderedProductChart A B) (orderedProductChart C G))
        (orderedProductChart A (orderedProductChart (orderedProductChart B C) G)) := by
  have wCG := R.currentCodeMapBank_parallel wC wG
  rw [Matrix.one_kronecker_one] at wCG
  have wAB := R.currentCodeMapBank_parallel wA wB
  rw [Matrix.one_kronecker_one] at wAB
  have w0 := R.currentCodeMapBank_parallel wAB wCG
  rw [Matrix.one_kronecker_one] at w0
  have s1 := R.currentCodeMapBank_assocOutputRight w0
  have wBCG := R.currentCodeMapBank_parallel wB wCG
  rw [Matrix.one_kronecker_one] at wBCG
  have s2 := R.currentCodeMapBank_parallel wA (R.currentCodeMapBank_assocOutputLeft wBCG)
  have iso := orderedProductChart_isometry _ _ hA
    (orderedProductChart_isometry _ _ hB (orderedProductChart_isometry _ _ hC hG))
  have h := R.currentCodeMapBank_series (by convert iso) s1 s2
  rw [one_submatrix_ofEquiv, one_submatrix_ofEquiv, Equiv.symm_symm, ← ofEquiv_refl, ofEquiv_prod,
    ofEquiv_trans] at h
  exact h

/-- **Regrouping `A((B C) G)` as `(A B)(C G)` is a member** when the identities of the four factors are. -/
theorem bank_regroupLeft (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) (hC : Cᴴ * C = 1) (hG : Gᴴ * G = 1)
    (wA : (1 : Matrix I I ℂ) ∈ R.currentCodeMapBank u u pu pu A A)
    (wB : (1 : Matrix J J ℂ) ∈ R.currentCodeMapBank v v pv pv B B)
    (wC : (1 : Matrix K K ℂ) ∈ R.currentCodeMapBank w w pw pw C C)
    (wG : (1 : Matrix E E ℂ) ∈ R.currentCodeMapBank x x px px G G) :
    ofEquiv (((Equiv.refl I).prodCongr (Equiv.prodAssoc J K E)).trans (Equiv.prodAssoc I J (K × E)).symm) ∈
      R.currentCodeMapBank (Fin.append u (Fin.append (Fin.append v w) x)) (Fin.append (Fin.append u v) (Fin.append w x))
        (Fin.append pu (Fin.append (Fin.append pv pw) px)) (Fin.append (Fin.append pu pv) (Fin.append pw px))
        (orderedProductChart A (orderedProductChart (orderedProductChart B C) G))
        (orderedProductChart (orderedProductChart A B) (orderedProductChart C G)) := by
  have wBC := R.currentCodeMapBank_parallel wB wC
  rw [Matrix.one_kronecker_one] at wBC
  have wBC_G := R.currentCodeMapBank_parallel wBC wG
  rw [Matrix.one_kronecker_one] at wBC_G
  have s1 := R.currentCodeMapBank_parallel wA (R.currentCodeMapBank_assocOutputRight wBC_G)
  have wCG := R.currentCodeMapBank_parallel wC wG
  rw [Matrix.one_kronecker_one] at wCG
  have wBCG := R.currentCodeMapBank_parallel wB wCG
  rw [Matrix.one_kronecker_one] at wBCG
  have wABCG := R.currentCodeMapBank_parallel wA wBCG
  rw [Matrix.one_kronecker_one] at wABCG
  have s2 := R.currentCodeMapBank_assocOutputLeft wABCG
  have iso := orderedProductChart_isometry _ _ hA
    (orderedProductChart_isometry _ _ hB (orderedProductChart_isometry _ _ hC hG))
  have h := R.currentCodeMapBank_series (by convert iso) s1 s2
  rw [one_submatrix_ofEquiv, one_submatrix_ofEquiv, Equiv.symm_symm, ← ofEquiv_refl, ofEquiv_prod,
    ofEquiv_trans] at h
  exact h

end Regroup

section PalWord

variable {q : ℕ} {Pr : Presentation q q} {Pal : ResiduePalette Pr} {F : CodeFamily Bool}
  {L : Type} {Y : L → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)] (D : Fine.PaletteFrameData Pal F Y)
  {a c : ℕ} {I J : Type} [Fintype I] [Fintype J] {u : Fin c → Bool} {p : Fin c → Pal.PortCurrent}
  {A' : Matrix (Fin c → Fin q ⊕ Fin q) I ℂ} {x : Fin a → Bool} {px : Fin a → Pal.PortCurrent}
  {A : Matrix (Fin a → Fin q ⊕ Fin q) J ℂ}

omit [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)] in
/-- Membership in the bank of current code maps is invariant under recasting the number of ports along an equality. -/
theorem _root_.SymPlGH.Evaluation.Odd.Fine.PaletteFrameData.bank_castRight {K : Type} [Fintype K] {m m' : ℕ}
    (hm : m' = m) {y : Fin m → Bool} {py : Fin m → Pal.PortCurrent} {B : Matrix (Fin m → Fin q ⊕ Fin q) K ℂ}
    {M : Matrix (J × K) I ℂ}
    (h : M ∈ Pal.currentCodeMapBank u (Fin.append x (y ∘ Fin.cast hm)) p (Fin.append px (py ∘ Fin.cast hm)) A'
      (orderedProductChart A (B.submatrix (fun pins => pins ∘ Fin.cast hm.symm) id))) :
    M ∈ Pal.currentCodeMapBank u (Fin.append x y) p (Fin.append px py) A' (orderedProductChart A B) := by
  subst hm
  exact h

/-- **A member onto a chart beside the palette word of a word is a member onto the chart beside the word.** -/
theorem _root_.SymPlGH.Evaluation.Odd.Fine.PaletteFrameData.bank_palWordRight (w : Word L)
    {M : Matrix (J × Fine.wordTy Y w) I ℂ} (h : M ∈ Pal.currentCodeMapBank u (Fin.append x (shores (D.palWord w))) p
      (Fin.append px (currents (D.palWord w))) A' (orderedProductChart A (D.palWordChart w))) :
    M ∈ Pal.currentCodeMapBank u (Fin.append x (D.palShores w)) p (Fin.append px (D.palCurrents w)) A'
      (orderedProductChart A (D.palChart w)) := by
  rw [← D.shores_palWord, ← D.currents_palWord] at h
  exact Fine.PaletteFrameData.bank_castRight (D.len_palWord w) h

end PalWord

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period]

open scoped Notation.Lp

namespace CodeRanges

variable {F : CodeFamily Bool} {τ : Type} [Fintype τ] [DecidableEq τ] {G : FrobCodeFamily τ}
  {M : FrobMixedCrossing F.toFrob G} {V W : ℕ → (F.toFrob.sum G M).Carrier (Fin q)}
  (Cr : CodeRanges D period (F.toFrob.sum G M) V W)
  {L : Type} {Yl : L → Type} [∀ a, Fintype (Yl a)] [∀ a, DecidableEq (Yl a)]
  (Dd : Fine.PaletteFrameData (Lp) F Yl) (Pcar : ∀ a, F.Carrier (Yl a)) (lw : τ → Word L)
  (eI : ∀ t, Cr.I (Sum.inr t) ≃ (F.X false × F.X true) × Fine.wordTy Yl (lw t))

/-- **The ambient chart of a list of new codes**: the ordered product of the ambient charts of their codes. -/
def ambChartL : ∀ ts : List τ,
    Matrix (Fin (len (Cr.wordAmb (ts.map Sum.inr))) → Fin q ⊕ Fin q) (wordOf (fun t => Cr.I (Sum.inr t)) ts) ℂ
  | [] => emptyChart q
  | t :: ts => orderedProductChart (Cr.ambChart (Sum.inr t)) (ambChartL ts)

/-- The ambient chart of a list of codes is an isometry. -/
theorem ambChartL_iso : ∀ ts : List τ, (Cr.ambChartL ts)ᴴ * Cr.ambChartL ts = 1
  | [] => Fine.emptyChart_iso
  | _ :: ts => orderedProductChart_isometry _ _ (Cr.ambIso _) (ambChartL_iso ts)

variable (full : ∀ t, Cr.emb t * (Cr.emb t)ᴴ ∈ (Lp).currentCodeMapBank (shores (Cr.amb t)) (shores (Cr.amb t))
  (currents (Cr.amb t)) (currents (Cr.amb t)) (Cr.ambChart t) (Cr.ambChart t))

include full in
/-- **The isometries of a list of new codes into their ambient coordinates are a member.** -/
theorem listEmb_bank (ew : EmptyWire D period) : ∀ ts : List τ,
    FrameChain.listEmb (fun t => Cr.emb (Sum.inr t)) ts ∈ (Lp).currentCodeMapBank
      (shores (Cr.wordAmb (ts.map Sum.inr))) (shores (Cr.wordAmb (ts.map Sum.inr)))
      (currents (Cr.wordAmb (ts.map Sum.inr))) (currents (Cr.wordAmb (ts.map Sum.inr)))
      ((Cr.wordChart (ts.map Sum.inr)).submatrix id (FrameChain.wordMapInr F G M ts).symm) (Cr.ambChartL ts)
  | [] => by
    have e : FrameChain.listEmb (fun t => Cr.emb (Sum.inr t)) [] =
        (1 : Matrix Unit Unit ℂ).submatrix (Equiv.refl _) (Equiv.refl _) := by
      ext a b
      rfl
    rw [e]
    exact (Lp).currentCodeMapBank_recastCuts ew rfl rfl rfl rfl rfl rfl (Equiv.refl _) (Equiv.refl _)
      (by ext z y; exact (Cr.wordChart_nil_apply _ _).symm) rfl
  | t :: ts => by
    have hemb : Cr.emb (Sum.inr t) ∈ (Lp).currentCodeMapBank (shores (Cr.amb (Sum.inr t)))
        (shores (Cr.amb (Sum.inr t))) (currents (Cr.amb (Sum.inr t))) (currents (Cr.amb (Sum.inr t)))
        (Cr.codeChart (Sum.inr t)) (Cr.ambChart (Sum.inr t)) :=
      bank_chartIn (full (Sum.inr t))
    have pair := (Lp).currentCodeMapBank_parallel hemb (listEmb_bank ew ts)
    have hc : Cr.wordChart (Sum.inr t :: ts.map Sum.inr) =
        orderedProductChart (Cr.codeChart (Sum.inr t)) (Cr.wordChart (ts.map Sum.inr)) :=
      Cr.wordChart_cons _ _
    refine (Lp).currentCodeMapBank_recastCuts pair rfl rfl ?_ ?_ ?_ ?_ (Equiv.refl _) (Equiv.refl _) ?_ rfl
    · exact (shores_tensor (Cr.amb (Sum.inr t)) (Cr.wordAmb (ts.map Sum.inr))).symm
    · exact (shores_tensor (Cr.amb (Sum.inr t)) (Cr.wordAmb (ts.map Sum.inr))).symm
    · exact (currents_tensor (Cr.amb (Sum.inr t)) (Cr.wordAmb (ts.map Sum.inr))).symm
    · exact (currents_tensor (Cr.amb (Sum.inr t)) (Cr.wordAmb (ts.map Sum.inr))).symm
    · exact (congrArg (fun X => X.submatrix id ⇑(FrameChain.wordMapInr F G M (t :: ts)).symm) hc).symm

omit full in
/-- **The ambient coordinates of a new code read on its pair beside its cell word**, at the chart of the cell word. -/
theorem eI_bank (t : τ)
    (h : ofEquiv (eI t) ∈ (Lp).currentCodeMapBank (shores (Cr.amb (Sum.inr t)))
      (shores (.tensor (.tensor (Dd.codeWord false) (Dd.codeWord true)) (Dd.palWord (lw t))))
      (currents (Cr.amb (Sum.inr t)))
      (currents (.tensor (.tensor (Dd.codeWord false) (Dd.codeWord true)) (Dd.palWord (lw t))))
      (Cr.ambChart (Sum.inr t))
      (orderedProductChart (orderedProductChart (Dd.codeChart false) (Dd.codeChart true)) (Dd.palWordChart (lw t)))) :
    ofEquiv (eI t) ∈ (Lp).currentCodeMapBank (shores (Cr.amb (Sum.inr t)))
      (Fin.append Dd.pairShores (Dd.palShores (lw t))) (currents (Cr.amb (Sum.inr t)))
      (Fin.append Dd.pairCurrents (Dd.palCurrents (lw t))) (Cr.ambChart (Sum.inr t))
      (orderedProductChart Dd.pairChart (Dd.palChart (lw t))) := by
  rw [shores_tensor, shores_tensor, currents_tensor, currents_tensor] at h
  exact Dd.bank_palWordRight (lw t) h

omit full in
/-- **The regrouping of the pairs of a list of new codes in front of their cell words is a member**: the ambient
coordinates of each code read on its pair beside its cell word (`eI_bank`), the regrouping, the pairs of the later
codes passing back through the cell word of the earlier one (`slotPairsPass_bank`), and the regrouping again. -/
theorem regroupMat_bank (adj : (Lp).AdjointClosed) (hP : Dd.SlotPassesBank Pcar)
    (hNew : ∀ t, ofEquiv (eI t) ∈ (Lp).currentCodeMapBank (shores (Cr.amb (Sum.inr t)))
      (shores (.tensor (.tensor (Dd.codeWord false) (Dd.codeWord true)) (Dd.palWord (lw t))))
      (currents (Cr.amb (Sum.inr t)))
      (currents (.tensor (.tensor (Dd.codeWord false) (Dd.codeWord true)) (Dd.palWord (lw t))))
      (Cr.ambChart (Sum.inr t))
      (orderedProductChart (orderedProductChart (Dd.codeChart false) (Dd.codeChart true)) (Dd.palWordChart (lw t)))) :
    ∀ ts : List τ, regroupMat Pcar (fun t => Cr.I (Sum.inr t)) lw eI ts ∈ (Lp).currentCodeMapBank
      (shores (Cr.wordAmb (ts.map Sum.inr))) (Fin.append (Dd.pairsShores ts.length) (Dd.palShores (regroupWord lw ts)))
      (currents (Cr.wordAmb (ts.map Sum.inr)))
      (Fin.append (Dd.pairsCurrents ts.length) (Dd.palCurrents (regroupWord lw ts)))
      (Cr.ambChartL ts) (orderedProductChart (Dd.pairsChart ts.length) (Dd.palChart (regroupWord lw ts)))
  | [] => by
    have h := Fine.bank_emptyOutputLeft (Dd.pairsShores 0) (Dd.pairsCurrents 0) Dd.emptyWire
    have e : regroupMat Pcar (fun t => Cr.I (Sum.inr t)) lw eI [] =
        ((1 : Matrix Unit Unit ℂ).submatrix (Equiv.punitProd Unit) id).submatrix
          ((Fine.PaletteFrameData.pairsNilEquiv F).prodCongr (Equiv.refl _)) (Equiv.refl _) := by
      ext a b
      rfl
    rw [e]
    exact (Lp).currentCodeMapBank_recastCuts h rfl rfl rfl rfl rfl rfl (Equiv.refl _)
      ((Fine.PaletteFrameData.pairsNilEquiv F).prodCongr (Equiv.refl _)) rfl rfl
  | t :: ts => by
    have last := (Lp).currentCodeMapBank_recastCuts ((Lp).currentCodeMapBank_parallel
      (Cr.eI_bank Dd lw eI t (hNew t)) (regroupMat_bank adj hP hNew ts)) rfl rfl
      (shores_tensor (Cr.amb (Sum.inr t)) (Cr.wordAmb (ts.map Sum.inr))).symm
      (rfl : _ = Fin.append (Fin.append Dd.pairShores (Dd.palShores (lw t)))
        (Fin.append (Dd.pairsShores ts.length) (Dd.palShores (regroupWord lw ts))))
      (currents_tensor (Cr.amb (Sum.inr t)) (Cr.wordAmb (ts.map Sum.inr))).symm
      (rfl : _ = Fin.append (Fin.append Dd.pairCurrents (Dd.palCurrents (lw t)))
        (Fin.append (Dd.pairsCurrents ts.length) (Dd.palCurrents (regroupWord lw ts))))
      (Equiv.refl _) (Equiv.refl _) rfl
      (rfl : _ = orderedProductChart (orderedProductChart Dd.pairChart (Dd.palChart (lw t)))
        (orderedProductChart (Dd.pairsChart ts.length) (Dd.palChart (regroupWord lw ts))))
    have r2 := bank_regroupRight (Lp) Dd.pairChart_iso (Dd.pal_iso (lw t)) (Dd.pairsChart_iso ts.length)
      (Dd.pal_iso (regroupWord lw ts)) Dd.pairChart_wire (Dd.pal_wire (lw t)) (Dd.pairsChart_wire ts.length)
      (Dd.pal_wire (regroupWord lw ts))
    have mid := (Lp).currentCodeMapBank_parallel Dd.pairChart_wire ((Lp).currentCodeMapBank_parallel
      (adj (Dd.slotPairsPass_bank hP (lw t) ts.length)) (Dd.pal_wire (regroupWord lw ts)))
    have r1 := bank_regroupLeft (Lp) Dd.pairChart_iso (Dd.pairsChart_iso ts.length) (Dd.pal_iso (lw t))
      (Dd.pal_iso (regroupWord lw ts)) Dd.pairChart_wire (Dd.pairsChart_wire ts.length) (Dd.pal_wire (lw t))
      (Dd.pal_wire (regroupWord lw ts))
    have iso₁ := orderedProductChart_isometry _ _
      (orderedProductChart_isometry _ _ Dd.pairChart_iso (Dd.pal_iso (lw t)))
      (orderedProductChart_isometry _ _ (Dd.pairsChart_iso ts.length) (Dd.pal_iso (regroupWord lw ts)))
    have iso₂ := orderedProductChart_isometry _ _ Dd.pairChart_iso (orderedProductChart_isometry _ _
      (orderedProductChart_isometry _ _ (Dd.pal_iso (lw t)) (Dd.pairsChart_iso ts.length))
      (Dd.pal_iso (regroupWord lw ts)))
    have iso₃ := orderedProductChart_isometry _ _ Dd.pairChart_iso (orderedProductChart_isometry _ _
      (orderedProductChart_isometry _ _ (Dd.pairsChart_iso ts.length) (Dd.pal_iso (lw t)))
      (Dd.pal_iso (regroupWord lw ts)))
    have sa := (Lp).currentCodeMapBank_series (by convert iso₁) last r2
    have sb := (Lp).currentCodeMapBank_series (by convert iso₂) sa mid
    have e1 : ofEquiv (((Equiv.refl (F.X false × F.X true)).prodCongr
          (Equiv.prodAssoc (Fin ts.length → F.X false × F.X true) (Fine.wordTy Yl (lw t))
            (Fine.wordTy Yl (regroupWord lw ts)))).trans
          ((Equiv.prodAssoc (F.X false × F.X true) (Fin ts.length → F.X false × F.X true)
            (Fine.wordTy Yl (lw t) × Fine.wordTy Yl (regroupWord lw ts))).symm.trans
            ((Fin.consEquiv fun _ : Fin (ts.length + 1) => F.X false × F.X true).prodCongr
              (Equiv.refl (Fine.wordTy Yl (lw t) × Fine.wordTy Yl (regroupWord lw ts)))))) =
        (ofEquiv (((Equiv.refl (F.X false × F.X true)).prodCongr
          (Equiv.prodAssoc (Fin ts.length → F.X false × F.X true) (Fine.wordTy Yl (lw t))
            (Fine.wordTy Yl (regroupWord lw ts)))).trans
          (Equiv.prodAssoc (F.X false × F.X true) (Fin ts.length → F.X false × F.X true)
            (Fine.wordTy Yl (lw t) × Fine.wordTy Yl (regroupWord lw ts))).symm)).submatrix
          ⇑((Fin.consEquiv fun _ : Fin (ts.length + 1) => F.X false × F.X true).prodCongr
            (Equiv.refl (Fine.wordTy Yl (lw t) × Fine.wordTy Yl (regroupWord lw ts)))).symm id :=
      (ofEquiv_trans (((Equiv.refl (F.X false × F.X true)).prodCongr
          (Equiv.prodAssoc (Fin ts.length → F.X false × F.X true) (Fine.wordTy Yl (lw t))
            (Fine.wordTy Yl (regroupWord lw ts)))).trans
          (Equiv.prodAssoc (F.X false × F.X true) (Fin ts.length → F.X false × F.X true)
            (Fine.wordTy Yl (lw t) × Fine.wordTy Yl (regroupWord lw ts))).symm)
        ((Fin.consEquiv fun _ : Fin (ts.length + 1) => F.X false × F.X true).prodCongr
          (Equiv.refl (Fine.wordTy Yl (lw t) × Fine.wordTy Yl (regroupWord lw ts))))).symm.trans
        (ofEquiv_mul _ _)
    rw [regroupMat, Matrix.mul_assoc, Matrix.mul_assoc, e1]
    refine (Lp).currentCodeMapBank_series (by convert iso₃) sb ?_
    exact (Lp).currentCodeMapBank_recastCuts r1 rfl rfl rfl rfl rfl rfl (Equiv.refl _)
      ((Fin.consEquiv fun _ : Fin (ts.length + 1) => F.X false × F.X true).prodCongr
        (Equiv.refl (Fine.wordTy Yl (lw t) × Fine.wordTy Yl (regroupWord lw ts)))).symm rfl rfl

include full in
/-- **The new codes of a list, regrouped in front of their cell words, are a member**: the isometries into the
ambient coordinates, then the regrouping. -/
theorem newCodes_bank (ew : EmptyWire D period) (adj : (Lp).AdjointClosed) (hP : Dd.SlotPassesBank Pcar)
    (hNew : ∀ t, ofEquiv (eI t) ∈ (Lp).currentCodeMapBank (shores (Cr.amb (Sum.inr t)))
      (shores (.tensor (.tensor (Dd.codeWord false) (Dd.codeWord true)) (Dd.palWord (lw t))))
      (currents (Cr.amb (Sum.inr t)))
      (currents (.tensor (.tensor (Dd.codeWord false) (Dd.codeWord true)) (Dd.palWord (lw t))))
      (Cr.ambChart (Sum.inr t))
      (orderedProductChart (orderedProductChart (Dd.codeChart false) (Dd.codeChart true)) (Dd.palWordChart (lw t))))
    (ts : List τ) :
    regroupMat Pcar (fun t => Cr.I (Sum.inr t)) lw eI ts * FrameChain.listEmb (fun t => Cr.emb (Sum.inr t)) ts ∈
      (Lp).currentCodeMapBank (shores (Cr.wordAmb (ts.map Sum.inr)))
        (Fin.append (Dd.pairsShores ts.length) (Dd.palShores (regroupWord lw ts)))
        (currents (Cr.wordAmb (ts.map Sum.inr)))
        (Fin.append (Dd.pairsCurrents ts.length) (Dd.palCurrents (regroupWord lw ts)))
        ((Cr.wordChart (ts.map Sum.inr)).submatrix id (FrameChain.wordMapInr F G M ts).symm)
        (orderedProductChart (Dd.pairsChart ts.length) (Dd.palChart (regroupWord lw ts))) :=
  (Lp).currentCodeMapBank_series (by convert Cr.ambChartL_iso ts) (Cr.listEmb_bank full ew ts)
    (Cr.regroupMat_bank Dd Pcar lw eI adj hP hNew ts)

end CodeRanges

end SymPlGH.Evaluation.Odd.Record
