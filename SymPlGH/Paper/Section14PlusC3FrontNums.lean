module

public import SymPlGH.Paper.Section14PlusDiscFrontVarsReads
public import SymPlGH.Paper.Section14PlusKeyFrontVars
public import SymPlGH.Paper.Section14PlusKeyInnerHoles

/-!
# The front numbers at the coordinates of the fronts are the values of the labels (proof of Lemma 14.36)

The completion of prescribed labels (`fillL`) carries at a reader of the letter `a` the slot of `a` decoded from the
label prescribed there (`valsAt_fillL_reader`). The labelling of the root of `D⁺` is the completion of its prescribed
labels, and the number of a front at a reader coordinate is that decoded slot (`plusPresNum`); so at a coordinate
whose reader reads the letter `a` the number is the value of the labelling of the root (`plusPresNum_val`), and the
numbers of a front read at coordinates whose readers read its letters are read there off the labelling of the root
(`plusFrontVarNums_readAt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Evaluation.Odd.Record

section Generic

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] (σ : Fin n → H) {G : Type} [Group G] {d : ℕ}
  (code : G ↪ Fin d) {readers : Fin n → ℕ} (hpos : ∀ a, 0 < readers a) (act : H → G → G)

/-- **The completion carries at a reader the decoded prescribed slot**: at a coordinate whose kind is the reader of the
letter `a`, the value of the completion is the slot of `a` decoded from the label prescribed there. -/
theorem valsAt_fillL_reader : ∀ (pres : ℕ → Option (Fin d)) (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (j : ℕ)
    (a : Fin n), (Expr.kindIdx e).getD j 0 = a.succ →
      valsAt e (fillL σ code hpos act pres ρ e) j = (((pres j).map (decSlot hpos a)).getD ⟨0, hpos a⟩ : ℕ)
  | _, _, _, _, .coupon _, j, a, h => by
      rcases j with _ | j
      · exact absurd h (Fin.succ_ne_zero a).symm
      · simp [Expr.kindIdx] at h; exact absurd h (Fin.succ_ne_zero a).symm
  | _, _, _, _, .id _, j, a, h => by
      rcases j with _ | j
      · exact absurd h (Fin.succ_ne_zero a).symm
      · simp [Expr.kindIdx] at h; exact absurd h (Fin.succ_ne_zero a).symm
  | pres, _, _, _, .read b, j, a, h => by
      rcases j with _ | _ | j
      · exact absurd h (Fin.succ_ne_zero a).symm
      · have hb : b = a := Fin.succ_injective _ h
        subst hb
        rfl
      · simp [Expr.kindIdx] at h; exact absurd h (Fin.succ_ne_zero a).symm
  | pres, ρ, _, _, .comp f g, j, a, h => by
      rcases j with _ | j
      · exact absurd h (Fin.succ_ne_zero a).symm
      · change (0 :: (Expr.kindIdx f ++ Expr.kindIdx g)).getD (j + 1) 0 = a.succ at h
        change (0 :: (labelVals f (fillL σ code hpos act (fun i => pres (i + 1)) ρ f) ++
          labelVals g (fillL σ code hpos act (fun i => pres (i + (1 + Expr.arity f))) ρ g))).getD (j + 1) 0 = _
        rw [List.getD_cons_succ] at h ⊢
        by_cases hj : j < Expr.arity f
        · rw [List.getD_append _ _ _ _ (by rw [Expr.length_kindIdx]; exact hj)] at h
          rw [List.getD_append _ _ _ _ (by rw [length_labelVals]; exact hj)]
          exact valsAt_fillL_reader (fun i => pres (i + 1)) ρ f j a h
        · rw [List.getD_append_right _ _ _ _ (by rw [Expr.length_kindIdx]; omega), Expr.length_kindIdx] at h
          rw [List.getD_append_right _ _ _ _ (by rw [length_labelVals]; omega), length_labelVals]
          have e := valsAt_fillL_reader (fun i => pres (i + (1 + Expr.arity f))) ρ g (j - Expr.arity f) a h
          rw [show j - Expr.arity f + (1 + Expr.arity f) = j + 1 by omega] at e
          exact e
  | pres, ρ, _, _, .tensor (v' := v') f g, j, a, h => by
      rcases j with _ | j
      · exact absurd h (Fin.succ_ne_zero a).symm
      · change (0 :: (Expr.kindIdx f ++ Expr.kindIdx g)).getD (j + 1) 0 = a.succ at h
        change (0 :: (labelVals f (fillL σ code hpos act (fun i => pres (i + 1)) (leftLift σ v' ρ) f) ++
          labelVals g (fillL σ code hpos act (fun i => pres (i + (1 + Expr.arity f))) ρ g))).getD (j + 1) 0 = _
        rw [List.getD_cons_succ] at h ⊢
        by_cases hj : j < Expr.arity f
        · rw [List.getD_append _ _ _ _ (by rw [Expr.length_kindIdx]; exact hj)] at h
          rw [List.getD_append _ _ _ _ (by rw [length_labelVals]; exact hj)]
          exact valsAt_fillL_reader (fun i => pres (i + 1)) (leftLift σ v' ρ) f j a h
        · rw [List.getD_append_right _ _ _ _ (by rw [Expr.length_kindIdx]; omega), Expr.length_kindIdx] at h
          rw [List.getD_append_right _ _ _ _ (by rw [length_labelVals]; omega), length_labelVals]
          have e := valsAt_fillL_reader (fun i => pres (i + (1 + Expr.arity f))) ρ g (j - Expr.arity f) a h
          rw [show j - Expr.arity f + (1 + Expr.arity f) = j + 1 by omega] at e
          exact e

end Generic

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.MovingNames
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Decorations
open Matrix SymPlGH.Paper.Section14RecordKit

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐫𝐝" => fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)

/-- **The number at a reader coordinate of the letter `a` is the value of the labelling of the root there.** -/
theorem plusPresNum_val (r₀ : Record) (t : PlusClosedText X Cp r₀)
    (hid : PlusTextTuple X r₀ t → ℕ → Fin (textLabelCount 𝐓𝐃)) (z : PlusTextTuple X r₀ t) (j : ℕ)
    (a : Fin (plusRD X (routeTyping X) (concExtra X)).letters) (hk : (Expr.kindIdx t.E).getD j 0 = a.succ) :
    (plusPresNum (runWs X Cp r₀) t.hE hid z j a : ℕ) = valsAt t.E (plusRootLab (runWs X Cp r₀) t.hE hid z) j := by
  unfold plusPresNum plusRootLab
  exact (valsAt_fillL_reader _ _ _ _ _ _ _ _ _ hk).symm

/-- **The numbers of a front at front variables are read there off the labelling of the root**, when the readers at
the front variables read the letters of the front. -/
theorem plusFrontVarNums_readAt (r₀ : Record) (t : PlusClosedText X Cp r₀)
    (hid : PlusTextTuple X r₀ t → ℕ → Fin (textLabelCount 𝐓𝐃)) (z : PlusTextTuple X r₀ t) :
    ∀ (ls : List (Fin (plusRD X (routeTyping X) (concExtra X)).letters)) (fv : List ℕ), fv.length = ls.length →
      (∀ m (hm : m < ls.length), (Expr.kindIdx t.E).getD (fv.getD m 0) 0 = (ls[m]).succ) →
      TSelReadAt (valsAt t.E (plusRootLab (runWs X Cp r₀) t.hE hid z))
        (frontOfNums ls (plusFrontVarNums X r₀ t hid fv z)) fv
  | [], [], _, _ => rfl
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | b :: w, j :: fv, hl, hk => by
      have ih := plusFrontVarNums_readAt r₀ t hid z w fv (by simpa using hl)
        (fun m hm => by
          have := hk (m + 1) (by simp; omega)
          simpa only [List.getD_cons_succ, List.getElem_cons_succ] using this)
      have e : (fun k => plusFrontVarNums X r₀ t hid (j :: fv) z (k + 1)) = plusFrontVarNums X r₀ t hid fv z := by
        funext k a
        unfold plusFrontVarNums
        simp
      unfold TSelReadAt at ih ⊢
      change (⟨b, plusFrontVarNums X r₀ t hid (j :: fv) z 0 b⟩ ::
        frontOfNums w (fun k => plusFrontVarNums X r₀ t hid (j :: fv) z (k + 1))).map (fun s => s.2.val) = _
      rw [e, List.map_cons, ih, List.map_cons]
      congr 1
      exact plusPresNum_val X r₀ t hid z j b (by
        have := hk 0 (by simp)
        simpa only [List.getD_cons_zero, List.getElem_cons_zero] using this)

end SymPlGH.Paper.Section14Record
