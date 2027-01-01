module

public import SymPlGH.Even.Direct.Even.EvenRouteFullAlphabet
public import SymPlGH.Even.Direct.Even.EvenRouteBankLetters
public import SymPlGH.Even.Direct.Even.EvenRouteFrameProduct
public import SymPlGH.Even.Direct.Even.EvenRouteFrameSlot
public import SymPlGH.Evaluation.Odd.Typed.CoefficientExtendFinite
public import SymPlGH.Even.Direct.BankLettersOrZero

/-!
# Finite type of the full-frame alphabet of the even datum, and the probe column bank

Lemma 14.35 (every member of that signature is the reading of an actual tensor at the boundary),
Lemmas 14.24 and 14.37, Theorems 13.16 and 15.22 and Lemmas 13.19, 13.25, 13.27 and 13.28.

The letters of the full alphabet are placed on the palette (`EvenDatumCore.fullBankLetters`): the
reference letter on the frame word at the frame chart `χ_F` (its identity is a member: no regular
projection is placed), the datum letters at their placements. The full generators are bank members:
the frame product and unit from the code COPY products, crossings and units (`currentCodeMapBank_frameMul`,
`currentCodeMapBank_frameUnit`), the frame passages from the code passages through the letters, the cups
and caps of the letters, the slot exchanges from the code crossings of all pairs of sorts
(`slotExchange_mem`), the literal readers `(β_j ⊗ I)(I ⊗ δ)` from the slot merges and the coactions
`δ` of the letters (`litReader_mem`), and, as hypotheses, the coactions and the coupons. Hence
the full alphabet has finite type (finitely many rays of diagrams at each boundary), and every probe column of the even
datum lies in a finite bank (`EvenDatumCore.exists_probeColumnBank`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Typed
open SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted.FramedCyclicPresentation (localPalette)
open scoped Matrix Kronecker

namespace EvenDatumCore

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e names dimOf) {L : ExactFieldPresentation} (f : ℂ → L.K) (conj : L.K →+* L.K)

/-- The full alphabet of the even datum. -/
abbrev fullAlphabet : SymPlGH.Decision.Spaces.Alphabet (Option (Fin (C.datum f conj).tensorsR.letters)) :=
  readAlphabet (C.datum f conj).alph.Gen (C.fullDim f conj) (C.fullRead f conj)

/-- The frame chart read on numbered tuples. -/
abbrev frameChartN (codePl : ∀ s, PortPlacement R (C.family.X s)) :
    Matrix (Fin (len (C.frameWord codePl)) → Fin q ⊕ Fin q) (Fin (Fintype.card (C.family.Tup C.sort))) ℂ :=
  (C.frameChart codePl).submatrix id C.tupEquiv.symm

/-- **The frame passage through a datum letter is a bank member** (Section 13): the cable of
the code passages through the letter, each a bank member at the ordered products of the port charts of
the code and the letter. -/
theorem frameLetterPass_mem (codePl : ∀ s, PortPlacement R (C.family.X s))
    (pl : ∀ i : Fin names.length, PortPlacement R (Fin (dimOf names[i]))) (a : Fin (2 * names.length))
    (codePass : ∀ s, (C.letterCarrier a).pass s ∈ R.currentCodeMapBank
      (Fin.append (codePl s).shore (C.letterPlacement pl a).shore)
      (Fin.append (C.letterPlacement pl a).shore (codePl s).shore)
      (Fin.append (codePl s).current (C.letterPlacement pl a).current)
      (Fin.append (C.letterPlacement pl a).current (codePl s).current)
      (orderedProductChart (codePl s).chart (C.letterPlacement pl a).chart)
      (orderedProductChart (C.letterPlacement pl a).chart (codePl s).chart)) :
    C.family.framePassage (C.letterCarrier a) C.sort ∈ R.currentCodeMapBank
      (Fin.append (shores (C.frameWord codePl)) (shores (C.letterPlacement pl a).word))
      (Fin.append (shores (C.letterPlacement pl a).word) (shores (C.frameWord codePl)))
      (Fin.append (currents (C.frameWord codePl)) (currents (C.letterPlacement pl a).word))
      (Fin.append (currents (C.letterPlacement pl a).word) (currents (C.frameWord codePl)))
      (orderedProductChart (C.frameChart codePl) (C.letterPlacement pl a).wordChart)
      (orderedProductChart (C.letterPlacement pl a).wordChart (C.frameChart codePl)) :=
  currentCodeMapBank_frameCable (C.letterPlacement pl a).wordChart_iso (C.letterPlacement pl a).wordChart_wire
    (fun i => (codePl (C.sort i)).word) (fun i => (codePl (C.sort i)).wordChart)
    (fun i => (codePl (C.sort i)).wordChart_iso) (fun i => (codePl (C.sort i)).wordChart_wire)
    (fun i => (C.letterCarrier a).pass (C.sort i))
    (fun i => PortPlacement.mem_tensorWord _ _ (codePass (C.sort i)))

private theorem conjByKappa_zero' {A B KA KB : Type} [Fintype KA] [Fintype KB]
    (κA : Matrix A KA ℂ) (κB : Matrix B KB ℂ) : conjByKappa κA κB 0 = 0 := by
  simp [conjByKappa]

/-- **The letters of the full alphabet placed on the palette** (Lemma 14.35): the reference letter
on the frame word at the frame chart, each datum letter at its placement. -/
def fullBankLetters (codePl : ∀ s, PortPlacement R (C.family.X s))
    (pl : ∀ i : Fin names.length, PortPlacement R (Fin (dimOf names[i]))) :
    BankLetters (C.fullAlphabet f conj) R where
  word
    | none => C.frameWord codePl
    | some j => (C.letterPlacement pl j).word
  chart
    | none => C.frameChartN codePl
    | some j => (C.letterPlacement pl j).wordChart
  typed
    | none => fun z hz x =>
      frameCableChart_typed _ _ (fun i => (codePl (C.sort i)).wordChart_typed) z hz (C.tupEquiv.symm x)
    | some j => (C.letterPlacement pl j).wordChart_typed
  iso
    | none => isometry_submatrix _ C.tupEquiv.symm (C.frameChart_isometry codePl)
    | some j => (C.letterPlacement pl j).wordChart_iso
  wire
    | none => by
      have w := frameCableChart_wire (R := R) (fun i => (codePl (C.sort i)).word)
        (fun i => (codePl (C.sort i)).wordChart) (fun i => (codePl (C.sort i)).wordChart_wire)
      have h := R.currentCodeMapBank_recastCuts w rfl rfl rfl rfl rfl rfl C.tupEquiv.symm C.tupEquiv.symm rfl rfl
      rw [Matrix.submatrix_one_equiv] at h
      exact h
    | some j => (C.letterPlacement pl j).wordChart_wire

variable {f conj}

/-- **The full generators are bank members** Theorem 13.16 and Lemma 14.35: from the placed codes (COPY products,
crossings, units), the code passages through the letters, the full readers and the coupons; the slot
exchanges from the code crossings (`slotExchange_mem`). -/
theorem fullBankLetters_mem (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
    (codePl : ∀ s, PortPlacement R (C.family.X s))
    (pl : ∀ i : Fin names.length, PortPlacement R (Fin (dimOf names[i])))
    (hd : ∀ i : Fin names.length, 0 < dimOf names[i])
    (codeMul : ∀ s, copyProduct (C.family.X s) ∈ R.currentCodeMapBank
      (Fin.append (shores (codePl s).word) (shores (codePl s).word)) (shores (codePl s).word)
      (Fin.append (currents (codePl s).word) (currents (codePl s).word)) (currents (codePl s).word)
      (orderedProductChart (codePl s).wordChart (codePl s).wordChart) (codePl s).wordChart)
    (codeCross : ∀ s t, C.family.cross s t ∈ R.currentCodeMapBank
      (Fin.append (shores (codePl s).word) (shores (codePl t).word))
      (Fin.append (shores (codePl t).word) (shores (codePl s).word))
      (Fin.append (currents (codePl s).word) (currents (codePl t).word))
      (Fin.append (currents (codePl t).word) (currents (codePl s).word))
      (orderedProductChart (codePl s).wordChart (codePl t).wordChart)
      (orderedProductChart (codePl t).wordChart (codePl s).wordChart))
    (codeUnit : ∀ s, unitColumn (C.family.X s) ∈ R.currentCodeMapBank
      (shores (.empty : Decision.Spaces.Word (Typed.Letter R))) (shores (codePl s).word)
      (currents (.empty : Decision.Spaces.Word (Typed.Letter R))) (currents (codePl s).word)
      (emptyChart q) (codePl s).wordChart)
    (codePass : ∀ a s, (C.letterCarrier a).pass s ∈ R.currentCodeMapBank
      (Fin.append (codePl s).shore (C.letterPlacement pl a).shore)
      (Fin.append (C.letterPlacement pl a).shore (codePl s).shore)
      (Fin.append (codePl s).current (C.letterPlacement pl a).current)
      (Fin.append (C.letterPlacement pl a).current (codePl s).current)
      (orderedProductChart (codePl s).chart (C.letterPlacement pl a).chart)
      (orderedProductChart (C.letterPlacement pl a).chart (codePl s).chart))
    (memReader : ∀ (a : Fin (2 * names.length))
      (i : Fin (C.family.slotCount C.sort (C.letterSort (nameOf a) (orientOf a)))),
      C.litReader a i ∈ R.currentCodeMapBank
        (Fin.append (shores (C.frameWord codePl)) (shores (C.letterPlacement pl a).word))
        (Fin.append (shores (C.frameWord codePl)) (shores (C.letterPlacement pl a).word))
        (Fin.append (currents (C.frameWord codePl)) (currents (C.letterPlacement pl a).word))
        (Fin.append (currents (C.frameWord codePl)) (currents (C.letterPlacement pl a).word))
        (orderedProductChart (C.frameChart codePl) (C.letterPlacement pl a).wordChart)
        (orderedProductChart (C.frameChart codePl) (C.letterPlacement pl a).wordChart))
    (memCoupon : ∀ k : Fin C.coupons,
      (C.datum f conj).alph.read (DatumTensors.Gen.coupon k) = 0 ∨
      (C.datum f conj).alph.read (DatumTensors.Gen.coupon k) ∈ R.currentCodeMapBank
        (shores ((C.fullBankLetters f conj codePl pl).realization.realize (listWord ((C.datum f conj).couponIn k))))
        (shores ((C.fullBankLetters f conj codePl pl).realization.realize (listWord ((C.datum f conj).couponOut k))))
        (currents ((C.fullBankLetters f conj codePl pl).realization.realize (listWord ((C.datum f conj).couponIn k))))
        (currents ((C.fullBankLetters f conj codePl pl).realization.realize (listWord ((C.datum f conj).couponOut k))))
        ((C.fullBankLetters f conj codePl pl).tupleChart (listWord ((C.datum f conj).couponIn k)) *
          C.wC f conj (listWord ((C.datum f conj).couponIn k)))
        ((C.fullBankLetters f conj codePl pl).tupleChart (listWord ((C.datum f conj).couponOut k)) *
          C.wC f conj (listWord ((C.datum f conj).couponOut k)))) :
    ∀ {X Y : Decision.Spaces.Word (Option (Fin (C.datum f conj).tensorsR.letters))}
      (g : (C.fullAlphabet f conj).Gen X Y),
      (C.fullAlphabet f conj).read g = 0 ∨ (C.fullAlphabet f conj).read g ∈ R.currentCodeMapBank
        (shores ((C.fullBankLetters f conj codePl pl).realization.realize X))
        (shores ((C.fullBankLetters f conj codePl pl).realization.realize Y))
        (currents ((C.fullBankLetters f conj codePl pl).realization.realize X))
        (currents ((C.fullBankLetters f conj codePl pl).realization.realize Y))
        ((C.fullBankLetters f conj codePl pl).tupleChart X) ((C.fullBankLetters f conj codePl pl).tupleChart Y)
  | _, _, .mul => Or.inr <| by
    have h0 := currentCodeMapBank_frameMul C.family (fun s => (codePl s).word) (fun s => (codePl s).wordChart)
      (fun s => (codePl s).wordChart_iso) (fun s => (codePl s).wordChart_wire) codeMul codeCross C.sort
    have h := R.currentCodeMapBank_recastCuts h0 rfl rfl rfl rfl rfl rfl
      (C.tupEquiv.symm.prodCongr C.tupEquiv.symm) C.tupEquiv.symm rfl rfl
    change _ ∈ R.currentCodeMapBank (shores (.tensor (C.frameWord codePl) (C.frameWord codePl)))
      (shores (C.frameWord codePl)) (currents (.tensor (C.frameWord codePl) (C.frameWord codePl)))
      (currents (C.frameWord codePl)) (orderedProductChart (C.frameChartN codePl) (C.frameChartN codePl))
      (C.frameChartN codePl)
    rw [shores_tensor, currents_tensor]
    exact h
  | _, _, .unit => Or.inr <| by
    have h0 := currentCodeMapBank_frameUnit (R := R) (fun i => (codePl (C.sort i)).word)
      (fun i => (codePl (C.sort i)).wordChart) (fun i => codeUnit (C.sort i))
    have h := R.currentCodeMapBank_recastCuts h0 rfl rfl rfl rfl rfl rfl (Equiv.refl Unit) C.tupEquiv.symm rfl rfl
    exact h
  | _, _, .slot g => Or.inr <| by
    have h0 := slotExchange_mem (Fm := C.family) (codeWord := fun s => (codePl s).word)
      (codeChart := fun s => (codePl s).wordChart) (fun s => (codePl s).wordChart_iso)
      (fun s => (codePl s).wordChart_wire) codeCross C.sort g
    have h := R.currentCodeMapBank_recastCuts h0 rfl rfl rfl rfl rfl rfl
      C.tupEquiv.symm C.tupEquiv.symm rfl rfl
    exact h
  | _, _, .passage a => Or.inr <| by
    have h0 := C.frameLetterPass_mem codePl pl a (codePass a)
    have h := R.currentCodeMapBank_recastCuts h0 rfl rfl rfl rfl rfl rfl
      (C.tupEquiv.symm.prodCongr (Equiv.refl _)) ((Equiv.refl _).prodCongr C.tupEquiv.symm) rfl rfl
    change _ ∈ R.currentCodeMapBank (shores (.tensor (C.frameWord codePl) (C.letterPlacement pl a).word))
      (shores (.tensor (C.letterPlacement pl a).word (C.frameWord codePl)))
      (currents (.tensor (C.frameWord codePl) (C.letterPlacement pl a).word))
      (currents (.tensor (C.letterPlacement pl a).word (C.frameWord codePl)))
      (orderedProductChart (C.frameChartN codePl) (C.letterPlacement pl a).wordChart)
      (orderedProductChart (C.letterPlacement pl a).wordChart (C.frameChartN codePl))
    rw [shores_tensor, shores_tensor, currents_tensor, currents_tensor]
    exact h
  | _, _, .reader a i => Or.inr <| by
    have h := R.currentCodeMapBank_recastCuts (memReader a i) rfl rfl rfl rfl rfl rfl
      (C.tupEquiv.symm.prodCongr (Equiv.refl _)) (C.tupEquiv.symm.prodCongr (Equiv.refl _)) rfl rfl
    change _ ∈ R.currentCodeMapBank (shores (.tensor (C.frameWord codePl) (C.letterPlacement pl a).word))
      (shores (.tensor (C.frameWord codePl) (C.letterPlacement pl a).word))
      (currents (.tensor (C.frameWord codePl) (C.letterPlacement pl a).word))
      (currents (.tensor (C.frameWord codePl) (C.letterPlacement pl a).word))
      (orderedProductChart (C.frameChartN codePl) (C.letterPlacement pl a).wordChart)
      (orderedProductChart (C.frameChartN codePl) (C.letterPlacement pl a).wordChart)
    rw [shores_tensor, currents_tensor]
    exact h
  | _, _, .coupon k => (memCoupon k).imp (fun h0 => by
      change conjByKappa _ _ ((C.datum f conj).alph.read (DatumTensors.Gen.coupon k)) = 0
      rw [h0]
      exact conjByKappa_zero' _ _) (fun h => (ResiduePalette.currentCodeMapBank_rechart R _ _ _ _ _).mp h)
  | _, _, .cup a => Or.inr <| by
    have : Nonempty (Fin (C.dim a)) := ⟨⟨0, hd _⟩⟩
    have h := PortPlacement.mem_cup_cast (C.letterPlacement pl a) (C.letterPlacement pl (dualAt a))
      (C.dim_dual a).symm (C.letterPlacement_dual pl a)
    have hw : C.wC f conj (listWord [a, (C.datum f conj).dual a]) =
        (1 : Matrix (Fin (C.dim a) × Fin (C.dim (dualAt a)) × Unit) (Fin (C.dim a) × Fin (C.dim (dualAt a)) × Unit) ℂ) := by
      show (1 : Matrix (Fin (C.dim a)) (Fin (C.dim a)) ℂ) ⊗ₖ
        ((1 : Matrix (Fin (C.dim (dualAt a))) (Fin (C.dim (dualAt a))) ℂ) ⊗ₖ (1 : Matrix Unit Unit ℂ)) = 1
      rw [Matrix.one_kronecker_one, Matrix.one_kronecker_one]
    have e : C.fullRead f conj (DatumTensors.Gen.cup a) = (C.datum f conj).alph.read (DatumTensors.Gen.cup a) := by
      simp only [fullRead, conjByKappa]
      rw [hw]
      simp only [wordCompression, Matrix.conjTranspose_one, Matrix.mul_one]
      exact Matrix.one_mul _
    change C.fullRead f conj (DatumTensors.Gen.cup a) ∈ _
    rw [e]
    refine Set.mem_of_eq_of_mem ?_ h
    ext ⟨x, y, u⟩ v
    exact hf _ (C.complexData.cup_mem a _ _)
  | _, _, .cap a => Or.inr <| by
    have : Nonempty (Fin (C.dim (dualAt a))) := ⟨⟨0, hd _⟩⟩
    have h := PortPlacement.mem_cap_cast (C.letterPlacement pl (dualAt a)) (C.letterPlacement pl a)
      (C.dim_dual a) (C.letterPlacement_of_dual pl a)
    have hw : C.wC f conj (listWord [(C.datum f conj).dual a, a]) =
        (1 : Matrix (Fin (C.dim (dualAt a)) × Fin (C.dim a) × Unit) (Fin (C.dim (dualAt a)) × Fin (C.dim a) × Unit) ℂ) := by
      show (1 : Matrix (Fin (C.dim (dualAt a))) (Fin (C.dim (dualAt a))) ℂ) ⊗ₖ
        ((1 : Matrix (Fin (C.dim a)) (Fin (C.dim a)) ℂ) ⊗ₖ (1 : Matrix Unit Unit ℂ)) = 1
      rw [Matrix.one_kronecker_one, Matrix.one_kronecker_one]
    have e : C.fullRead f conj (DatumTensors.Gen.cap a) = (C.datum f conj).alph.read (DatumTensors.Gen.cap a) := by
      have hwH : (C.wC f conj (listWord [(C.datum f conj).dual a, a]))ᴴ =
          (1 : Matrix (Fin (C.dim (dualAt a)) × Fin (C.dim a) × Unit)
            (Fin (C.dim (dualAt a)) × Fin (C.dim a) × Unit) ℂ) := by
        rw [hw]
        exact Matrix.conjTranspose_one
      simp only [fullRead, conjByKappa]
      rw [hwH]
      ext v ⟨x, y, u⟩
      show ∑ j : Fin (C.dim (dualAt a)) × Fin (C.dim a) × Unit,
          (∑ k : Unit, (1 : Matrix Unit Unit ℂ) v k * (C.datum f conj).alph.read (DatumTensors.Gen.cap a) k j) *
            (1 : Matrix (Fin (C.dim (dualAt a)) × Fin (C.dim a) × Unit)
              (Fin (C.dim (dualAt a)) × Fin (C.dim a) × Unit) ℂ) j (x, y, u) = _
      simp only [Matrix.one_apply, Finset.univ_unique, Finset.sum_singleton, mul_ite, mul_one, mul_zero]
      refine (Finset.sum_ite_eq' Finset.univ (x, y, u) _).trans ?_
      simp only [ite_true, one_mul]
      exact (ite_eq_left_of_eq_true _ _ (eq_true (Finset.mem_univ _))).trans rfl
    change C.fullRead f conj (DatumTensors.Gen.cap a) ∈ _
    rw [e]
    refine Set.mem_of_eq_of_mem ?_ h
    ext v ⟨x, y, u⟩
    exact hf _ (C.complexData.cap_mem a _ _)

/-- **The literal reader of a letter is a bank member from the coaction of the letter**
(Lemma 13.19: `Θ = (β_j ⊗ I)(I ⊗ δ)`): from the placed codes and the coaction `δ y = Σ_x e_x ⊗ ρ_x y`
of the action of the code of the letter's sort, a member at the letter chart and the ordered product of
the code chart with it. -/
theorem litReader_mem (codePl : ∀ s, PortPlacement R (C.family.X s))
    (pl : ∀ i : Fin names.length, PortPlacement R (Fin (dimOf names[i])))
    (codeMul : ∀ s, copyProduct (C.family.X s) ∈ R.currentCodeMapBank
      (Fin.append (shores (codePl s).word) (shores (codePl s).word)) (shores (codePl s).word)
      (Fin.append (currents (codePl s).word) (currents (codePl s).word)) (currents (codePl s).word)
      (orderedProductChart (codePl s).wordChart (codePl s).wordChart) (codePl s).wordChart)
    (codeCross : ∀ s t, C.family.cross s t ∈ R.currentCodeMapBank
      (Fin.append (shores (codePl s).word) (shores (codePl t).word))
      (Fin.append (shores (codePl t).word) (shores (codePl s).word))
      (Fin.append (currents (codePl s).word) (currents (codePl t).word))
      (Fin.append (currents (codePl t).word) (currents (codePl s).word))
      (orderedProductChart (codePl s).wordChart (codePl t).wordChart)
      (orderedProductChart (codePl t).wordChart (codePl s).wordChart))
    (codeUnit : ∀ s, unitColumn (C.family.X s) ∈ R.currentCodeMapBank
      (shores (.empty : Decision.Spaces.Word (Typed.Letter R))) (shores (codePl s).word)
      (currents (.empty : Decision.Spaces.Word (Typed.Letter R))) (currents (codePl s).word)
      (emptyChart q) (codePl s).wordChart)
    (a : Fin (2 * names.length))
    (memCoaction : SymPlGH.Evaluation.Frames.coactionMatrix (C.letterReader a).proj ∈ R.currentCodeMapBank
      (shores (C.letterPlacement pl a).word)
      (Fin.append (shores (codePl (C.letterSort (nameOf a) (orientOf a))).word)
        (shores (C.letterPlacement pl a).word))
      (currents (C.letterPlacement pl a).word)
      (Fin.append (currents (codePl (C.letterSort (nameOf a) (orientOf a))).word)
        (currents (C.letterPlacement pl a).word))
      (C.letterPlacement pl a).wordChart
      (orderedProductChart (codePl (C.letterSort (nameOf a) (orientOf a))).wordChart
        (C.letterPlacement pl a).wordChart))
    (i : Fin (C.family.slotCount C.sort (C.letterSort (nameOf a) (orientOf a)))) :
    C.litReader a i ∈ R.currentCodeMapBank
      (Fin.append (shores (C.frameWord codePl)) (shores (C.letterPlacement pl a).word))
      (Fin.append (shores (C.frameWord codePl)) (shores (C.letterPlacement pl a).word))
      (Fin.append (currents (C.frameWord codePl)) (currents (C.letterPlacement pl a).word))
      (Fin.append (currents (C.frameWord codePl)) (currents (C.letterPlacement pl a).word))
      (orderedProductChart (C.frameChart codePl) (C.letterPlacement pl a).wordChart)
      (orderedProductChart (C.frameChart codePl) (C.letterPlacement pl a).wordChart) :=
  currentCodeMapBank_literalSlotReader C.family (fun s => (codePl s).word) (fun s => (codePl s).wordChart)
    (fun s => (codePl s).wordChart_iso) (fun s => (codePl s).wordChart_wire) codeUnit codeMul codeCross C.sort
    (C.family.slotAt C.sort _ i) (C.family.sort_slotAt _ i) (C.letterReader a).proj
    (C.letterPlacement pl a).wordChart_iso (C.letterPlacement pl a).wordChart_wire memCoaction

end EvenDatumCore

end SymPlGH.Record.Direct
