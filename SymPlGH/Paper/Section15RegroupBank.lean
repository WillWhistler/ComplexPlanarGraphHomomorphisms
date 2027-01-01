module

public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedNewCodes

/-!
# The regrouping of opened codes in front of their cell words, from the charts of the opened wires

Lemma 15.72(iii), Lemma 15.17 (one pair for every new point), Lemma 13.19 (the passage through a word is the
successive passage through its letters).

For every opened code `t` take an ambient word `amb t`, an isometric chart `ambChart t` of it, and a reading `eI t` of
its coordinates as a pair beside the cell word of `t` that is a member from `ambChart t` to the chart of the pair and
the cell word. Then the regrouping `regroupMat` of a list of opened codes, the pairs of all the codes in front of all
the cell words, is a member from the ordered product of the charts `ambChart t` to the chart of the pairs beside the
cell words (`regroupMat_bank_of`). No product, unit or crossing of the codes enters. The member
`CodeRanges.regroupMat_bank` is the case of the ambient charts of a family of code ranges (`regroupMat_bank_eq_of`).

* `regroupAmbWord`, `regroupAmbChart`, `regroupAmbChart_iso`: the ambient word and chart of a list of opened codes;
* `regroupMat_bank_of`: the regrouping is a member;
* `regroupMat_bank_eq_of`: `CodeRanges.regroupMat_bank` from `regroupMat_bank_of`.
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

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}

open scoped Notation.Lp

section Generic

variable {τ : Type} (amb : τ → Word (Letter (Lp))) (I : τ → Type) [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)]
  (ambChart : ∀ t, Matrix (Fin (len (amb t)) → Fin q ⊕ Fin q) (I t) ℂ)

/-- **The ambient word of a list of opened codes**: the ambient words of the codes, side by side. -/
def regroupAmbWord : List τ → Word (Letter (Lp))
  | [] => .empty
  | t :: ts => .tensor (amb t) (regroupAmbWord ts)

/-- **The ambient chart of a list of opened codes**: the ordered product of the charts of the codes. -/
def regroupAmbChart : ∀ ts : List τ, Matrix (Fin (len (regroupAmbWord amb ts)) → Fin q ⊕ Fin q) (wordOf I ts) ℂ
  | [] => emptyChart q
  | t :: ts => orderedProductChart (ambChart t) (regroupAmbChart ts)

variable {amb I ambChart} in
/-- The ambient chart of a list of opened codes is an isometry. -/
theorem regroupAmbChart_iso (iso : ∀ t, (ambChart t)ᴴ * ambChart t = 1) :
    ∀ ts : List τ, (regroupAmbChart amb I ambChart ts)ᴴ * regroupAmbChart amb I ambChart ts = 1
  | [] => Fine.emptyChart_iso
  | t :: ts => orderedProductChart_isometry _ _ (iso t) (regroupAmbChart_iso iso ts)

variable {amb I ambChart} {F : CodeFamily Bool} {L : Type} {Yl : L → Type} [∀ a, Fintype (Yl a)]
  [∀ a, DecidableEq (Yl a)] (Dd : Fine.PaletteFrameData (Lp) F Yl) (Pcar : ∀ a, F.Carrier (Yl a))
  (lw : τ → Word L) (eI : ∀ t, I t ≃ (F.X false × F.X true) × Fine.wordTy Yl (lw t))

/-- **The regrouping of the pairs of a list of opened codes in front of their cell words is a member**, from the
ordered product of the charts of the opened wires to the chart of the pairs beside the cell words: the coordinates of
each code read on its pair beside its cell word (`hNew`), the regrouping, the pairs of the later codes passing back
through the cell word of the earlier one (`slotPairsPass_bank`), and the regrouping again. -/
theorem regroupMat_bank_of (iso : ∀ t, (ambChart t)ᴴ * ambChart t = 1) (adj : (Lp).AdjointClosed)
    (hP : Dd.SlotPassesBank Pcar)
    (hNew : ∀ t, ofEquiv (eI t) ∈ (Lp).currentCodeMapBank (shores (amb t))
      (shores (.tensor (.tensor (Dd.codeWord false) (Dd.codeWord true)) (Dd.palWord (lw t))))
      (currents (amb t))
      (currents (.tensor (.tensor (Dd.codeWord false) (Dd.codeWord true)) (Dd.palWord (lw t))))
      (ambChart t)
      (orderedProductChart (orderedProductChart (Dd.codeChart false) (Dd.codeChart true)) (Dd.palWordChart (lw t)))) :
    ∀ ts : List τ, regroupMat Pcar I lw eI ts ∈ (Lp).currentCodeMapBank
      (shores (regroupAmbWord amb ts)) (Fin.append (Dd.pairsShores ts.length) (Dd.palShores (regroupWord lw ts)))
      (currents (regroupAmbWord amb ts))
      (Fin.append (Dd.pairsCurrents ts.length) (Dd.palCurrents (regroupWord lw ts)))
      (regroupAmbChart amb I ambChart ts)
      (orderedProductChart (Dd.pairsChart ts.length) (Dd.palChart (regroupWord lw ts)))
  | [] => by
    have h := Fine.bank_emptyOutputLeft (Dd.pairsShores 0) (Dd.pairsCurrents 0) Dd.emptyWire
    have e : regroupMat Pcar I lw eI [] =
        ((1 : Matrix Unit Unit ℂ).submatrix (Equiv.punitProd Unit) id).submatrix
          ((Fine.PaletteFrameData.pairsNilEquiv F).prodCongr (Equiv.refl _)) (Equiv.refl _) := by
      ext a b
      rfl
    rw [e]
    exact (Lp).currentCodeMapBank_recastCuts h rfl rfl rfl rfl rfl rfl (Equiv.refl _)
      ((Fine.PaletteFrameData.pairsNilEquiv F).prodCongr (Equiv.refl _)) rfl rfl
  | t :: ts => by
    have hN := hNew t
    rw [shores_tensor, shores_tensor, currents_tensor, currents_tensor] at hN
    have hE : ofEquiv (eI t) ∈ (Lp).currentCodeMapBank (shores (amb t))
        (Fin.append Dd.pairShores (Dd.palShores (lw t))) (currents (amb t))
        (Fin.append Dd.pairCurrents (Dd.palCurrents (lw t))) (ambChart t)
        (orderedProductChart Dd.pairChart (Dd.palChart (lw t))) :=
      Dd.bank_palWordRight (lw t) hN
    have last := (Lp).currentCodeMapBank_recastCuts ((Lp).currentCodeMapBank_parallel
      hE (regroupMat_bank_of iso adj hP hNew ts)) rfl rfl
      (shores_tensor (amb t) (regroupAmbWord amb ts)).symm
      (rfl : _ = Fin.append (Fin.append Dd.pairShores (Dd.palShores (lw t)))
        (Fin.append (Dd.pairsShores ts.length) (Dd.palShores (regroupWord lw ts))))
      (currents_tensor (amb t) (regroupAmbWord amb ts)).symm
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

end Generic

namespace CodeRanges

variable [NeZero period] {F : CodeFamily Bool} {τ : Type} [Fintype τ] [DecidableEq τ] {G : FrobCodeFamily τ}
  {M : FrobMixedCrossing F.toFrob G} {V W : ℕ → (F.toFrob.sum G M).Carrier (Fin q)}
  (Cr : CodeRanges D period (F.toFrob.sum G M) V W)

/-- The ambient word and chart of a list of new codes of a family of code ranges are the generic ones. -/
theorem wordAmb_ambChartL_eq : ∀ ts : List τ,
    (⟨Cr.wordAmb (ts.map Sum.inr), Cr.ambChartL ts⟩ :
      Σ w : Word (Letter (Lp)), Matrix (Fin (len w) → Fin q ⊕ Fin q) (wordOf (fun t => Cr.I (Sum.inr t)) ts) ℂ) =
      ⟨regroupAmbWord (fun t => Cr.amb (Sum.inr t)) ts,
        regroupAmbChart (fun t => Cr.amb (Sum.inr t)) (fun t => Cr.I (Sum.inr t)) (fun t => Cr.ambChart (Sum.inr t)) ts⟩
  | [] => rfl
  | t :: ts => congrArg (fun s : Σ w : Word (Letter (Lp)),
      Matrix (Fin (len w) → Fin q ⊕ Fin q) (wordOf (fun t => Cr.I (Sum.inr t)) ts) ℂ =>
        (⟨.tensor (Cr.amb (Sum.inr t)) s.1, orderedProductChart (Cr.ambChart (Sum.inr t)) s.2⟩ :
          Σ w : Word (Letter (Lp)),
            Matrix (Fin (len w) → Fin q ⊕ Fin q) (wordOf (fun t => Cr.I (Sum.inr t)) (t :: ts)) ℂ))
      (wordAmb_ambChartL_eq ts)

variable {L : Type} {Yl : L → Type} [∀ a, Fintype (Yl a)] [∀ a, DecidableEq (Yl a)]
  (Dd : Fine.PaletteFrameData (Lp) F Yl) (Pcar : ∀ a, F.Carrier (Yl a)) (lw : τ → Word L)
  (eI : ∀ t, Cr.I (Sum.inr t) ≃ (F.X false × F.X true) × Fine.wordTy Yl (lw t))

/-- **`CodeRanges.regroupMat_bank` is the case of the ambient charts of the code ranges of `regroupMat_bank_of`.** -/
theorem regroupMat_bank_eq_of (adj : (Lp).AdjointClosed) (hP : Dd.SlotPassesBank Pcar)
    (hNew : ∀ t, ofEquiv (eI t) ∈ (Lp).currentCodeMapBank (shores (Cr.amb (Sum.inr t)))
      (shores (.tensor (.tensor (Dd.codeWord false) (Dd.codeWord true)) (Dd.palWord (lw t))))
      (currents (Cr.amb (Sum.inr t)))
      (currents (.tensor (.tensor (Dd.codeWord false) (Dd.codeWord true)) (Dd.palWord (lw t))))
      (Cr.ambChart (Sum.inr t))
      (orderedProductChart (orderedProductChart (Dd.codeChart false) (Dd.codeChart true)) (Dd.palWordChart (lw t))))
    (ts : List τ) :
    regroupMat Pcar (fun t => Cr.I (Sum.inr t)) lw eI ts ∈ (Lp).currentCodeMapBank
      (shores (Cr.wordAmb (ts.map Sum.inr))) (Fin.append (Dd.pairsShores ts.length) (Dd.palShores (regroupWord lw ts)))
      (currents (Cr.wordAmb (ts.map Sum.inr)))
      (Fin.append (Dd.pairsCurrents ts.length) (Dd.palCurrents (regroupWord lw ts)))
      (Cr.ambChartL ts) (orderedProductChart (Dd.pairsChart ts.length) (Dd.palChart (regroupWord lw ts))) := by
  have key : ∀ s : Σ w : Word (Letter (Lp)),
      Matrix (Fin (len w) → Fin q ⊕ Fin q) (wordOf (fun t => Cr.I (Sum.inr t)) ts) ℂ,
      s = ⟨regroupAmbWord (fun t => Cr.amb (Sum.inr t)) ts, regroupAmbChart (fun t => Cr.amb (Sum.inr t))
        (fun t => Cr.I (Sum.inr t)) (fun t => Cr.ambChart (Sum.inr t)) ts⟩ →
      regroupMat Pcar (fun t => Cr.I (Sum.inr t)) lw eI ts ∈ (Lp).currentCodeMapBank
        (shores s.1) (Fin.append (Dd.pairsShores ts.length) (Dd.palShores (regroupWord lw ts)))
        (currents s.1) (Fin.append (Dd.pairsCurrents ts.length) (Dd.palCurrents (regroupWord lw ts)))
        s.2 (orderedProductChart (Dd.pairsChart ts.length) (Dd.palChart (regroupWord lw ts))) := by
    rintro s rfl
    exact regroupMat_bank_of Dd Pcar lw eI (fun t => Cr.ambIso (Sum.inr t)) adj hP hNew ts
  exact key ⟨_, _⟩ (Cr.wordAmb_ambChartL_eq ts)

end CodeRanges

end SymPlGH.Evaluation.Odd.Record
