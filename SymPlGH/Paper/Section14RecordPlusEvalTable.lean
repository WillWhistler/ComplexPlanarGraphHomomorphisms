module

public import SymPlGH.Paper.Section14RecordPlusEntryTransportSkip
public import SymPlGH.Paper.Section14RecordPlusEntryPrivateLedger
public import SymPlGH.Evaluation.Odd.Record.ExprSignatureMap

/-!
# The evaluation table of `D⁺` (Section 14.10)

The evaluation of an entry of the table of `D⁺` reads the colour trees as island cores, whose tables
are those of the route. The coupons of the route are coupons of the datum of `D⁺` (`plusOld`), with their words, and
the genuine cups and caps of the letters of both data are those of the same names: the coupons of the plane
expressions over the datum of the route are coupons of the plane expressions over the datum of `D⁺`
(`plusOldSig`, with its words `plusOldSig_input`, `plusOldSig_output`), and an expression of the route is an expression
of `D⁺` (`plusOldExpr`). The evaluation table (`plusEvalTableT`) is the table of `D⁺` at the label of the transports
and a table `isl` elsewhere; its expansion (`plusEvalX`) has the letters, cups and caps of the expansion of `D⁺`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)

namespace EvenDatumCore'

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e names dimOf) (ks : List PlusKey) (words : PlusKey → Word × Word)
  (table : PlusKey → List ℕ → List ℕ → K') {L : ExactFieldPresentation} (f : ℂ → L.K) (conj : L.K →+* L.K)

theorem datum_signature_coupons :
    ((C.datum f conj).signature).coupons = C.coupons + 2 * names.length + 2 * names.length := rfl

theorem withKeys_coupons : (withKeys C ks words table).coupons = C.coupons + ks.length := rfl

/-- **The coupon of the datum with further coupons of a coupon of the plane expressions of the datum**: a coupon is
its coupon, and the genuine cup or cap of a letter is the genuine cup or cap of the letter. -/
def oldSig (k : Fin (C.datum f conj).signature.coupons) :
    Fin ((withKeys C ks words table).datum f conj).signature.coupons :=
  if h : k.val < C.coupons then ⟨k.val, by
      have hk : k.val < C.coupons + 2 * names.length + 2 * names.length := k.2
      show k.val < (C.coupons + ks.length) + 2 * names.length + 2 * names.length
      omega⟩
  else ⟨k.val + ks.length, by
      have hk : k.val < C.coupons + 2 * names.length + 2 * names.length := k.2
      show k.val + ks.length < (C.coupons + ks.length) + 2 * names.length + 2 * names.length
      omega⟩

theorem datum_coupons_eqC : (C.datum f conj).coupons = C.coupons := rfl

theorem signature_input_cup (R : RecordDatum L) (k : Fin R.signature.coupons) (h : ¬ k.val < R.coupons)
    (h₂ : k.val < R.coupons + R.letters) : R.signature.input k = [] := by
  simp only [RecordDatum.signature, h, h₂, ↓reduceDIte]

theorem signature_input_cap (R : RecordDatum L) (k : Fin R.signature.coupons) (h : ¬ k.val < R.coupons)
    (h₂ : ¬ k.val < R.coupons + R.letters) (a : Fin R.letters) (ha : a.val = k.val - R.coupons - R.letters) :
    R.signature.input k = [R.dual a, a] := by
  have e : a = ⟨k.val - R.coupons - R.letters, ha ▸ a.2⟩ := Fin.ext ha
  rw [e]
  simp only [RecordDatum.signature, h, h₂, ↓reduceDIte]

theorem signature_output_cup (R : RecordDatum L) (k : Fin R.signature.coupons) (h : ¬ k.val < R.coupons)
    (h₂ : k.val < R.coupons + R.letters) (a : Fin R.letters) (ha : a.val = k.val - R.coupons) :
    R.signature.output k = [a, R.dual a] := by
  have e : a = ⟨k.val - R.coupons, ha ▸ a.2⟩ := Fin.ext ha
  rw [e]
  simp only [RecordDatum.signature, h, h₂, ↓reduceDIte]

theorem signature_output_cap (R : RecordDatum L) (k : Fin R.signature.coupons) (h : ¬ k.val < R.coupons)
    (h₂ : ¬ k.val < R.coupons + R.letters) : R.signature.output k = [] := by
  simp only [RecordDatum.signature, h, h₂, ↓reduceDIte]

theorem oldSig_input (k : Fin (C.datum f conj).signature.coupons) :
    ((withKeys C ks words table).datum f conj).signature.input (oldSig C ks words table f conj k) =
      (C.datum f conj).signature.input k := by
  have hc := datum_coupons_eqC C f conj
  have hc' := datum_coupons_eqC (withKeys C ks words table) f conj
  have hl : (C.datum f conj).letters = 2 * names.length := rfl
  have hl' : ((withKeys C ks words table).datum f conj).letters = 2 * names.length := rfl
  have hw := withKeys_coupons C ks words table
  unfold oldSig
  by_cases h : k.val < C.coupons
  · rw [dif_pos h]
    have h' : k.val < (withKeys C ks words table).coupons := by rw [hw]; omega
    have e1 := (withKeys C ks words table).tableCoupon_input (f := f) (conj := conj) ⟨k.val, h'⟩
    have e2 := C.tableCoupon_input (f := f) (conj := conj) ⟨k.val, h⟩
    have e3 := oldIdx_words C ks words table ⟨k.val, h⟩
    refine e1.trans (Eq.trans ?_ e2.symm)
    exact congrArg (fun w => List.map C.lo w.1) e3
  · rw [dif_neg h]
    have n1 : ¬ k.val < (C.datum f conj).coupons := h
    have n1' : ¬ (k.val + ks.length) < ((withKeys C ks words table).datum f conj).coupons :=
      show ¬ (k.val + ks.length) < C.coupons + ks.length by omega
    by_cases h₂ : k.val < C.coupons + 2 * names.length
    · have n2 : k.val < (C.datum f conj).coupons + (C.datum f conj).letters := h₂
      have n2' : (k.val + ks.length) < ((withKeys C ks words table).datum f conj).coupons +
          ((withKeys C ks words table).datum f conj).letters :=
        show (k.val + ks.length) < C.coupons + ks.length + 2 * names.length by omega
      rw [signature_input_cup _ _ n1 n2, signature_input_cup _ _ n1' n2']
      rfl
    · have n2 : ¬ k.val < (C.datum f conj).coupons + (C.datum f conj).letters := h₂
      have n2' : ¬ (k.val + ks.length) < ((withKeys C ks words table).datum f conj).coupons +
          ((withKeys C ks words table).datum f conj).letters :=
        show ¬ (k.val + ks.length) < C.coupons + ks.length + 2 * names.length by omega
      have hb : k.val - C.coupons - 2 * names.length < 2 * names.length := by
        have hk : k.val < C.coupons + 2 * names.length + 2 * names.length := k.2
        omega
      rw [signature_input_cap _ _ n1 n2 ⟨k.val - C.coupons - 2 * names.length, hb⟩ rfl,
        signature_input_cap _ _ n1' n2' ⟨k.val - C.coupons - 2 * names.length, hb⟩
          (show k.val - C.coupons - 2 * names.length = k.val + ks.length - (C.coupons + ks.length) - 2 * names.length
            by omega)]
      rfl

theorem oldSig_output (k : Fin (C.datum f conj).signature.coupons) :
    ((withKeys C ks words table).datum f conj).signature.output (oldSig C ks words table f conj k) =
      (C.datum f conj).signature.output k := by
  have hc := datum_coupons_eqC C f conj
  have hc' := datum_coupons_eqC (withKeys C ks words table) f conj
  have hl : (C.datum f conj).letters = 2 * names.length := rfl
  have hl' : ((withKeys C ks words table).datum f conj).letters = 2 * names.length := rfl
  have hw := withKeys_coupons C ks words table
  unfold oldSig
  by_cases h : k.val < C.coupons
  · rw [dif_pos h]
    have h' : k.val < (withKeys C ks words table).coupons := by rw [hw]; omega
    have e1 := (withKeys C ks words table).tableCoupon_output (f := f) (conj := conj) ⟨k.val, h'⟩
    have e2 := C.tableCoupon_output (f := f) (conj := conj) ⟨k.val, h⟩
    have e3 := oldIdx_words C ks words table ⟨k.val, h⟩
    refine e1.trans (Eq.trans ?_ e2.symm)
    exact congrArg (fun w => List.map C.lo w.2) e3
  · rw [dif_neg h]
    have n1 : ¬ k.val < (C.datum f conj).coupons := h
    have n1' : ¬ (k.val + ks.length) < ((withKeys C ks words table).datum f conj).coupons :=
      show ¬ (k.val + ks.length) < C.coupons + ks.length by omega
    by_cases h₂ : k.val < C.coupons + 2 * names.length
    · have n2 : k.val < (C.datum f conj).coupons + (C.datum f conj).letters := h₂
      have n2' : (k.val + ks.length) < ((withKeys C ks words table).datum f conj).coupons +
          ((withKeys C ks words table).datum f conj).letters :=
        show (k.val + ks.length) < C.coupons + ks.length + 2 * names.length by omega
      have hb : k.val - C.coupons < 2 * names.length := by omega
      rw [signature_output_cup _ _ n1 n2 ⟨k.val - C.coupons, hb⟩ rfl,
        signature_output_cup _ _ n1' n2' ⟨k.val - C.coupons, hb⟩
          (show k.val - C.coupons = k.val + ks.length - (C.coupons + ks.length) by omega)]
      rfl
    · have n2 : ¬ k.val < (C.datum f conj).coupons + (C.datum f conj).letters := h₂
      have n2' : ¬ (k.val + ks.length) < ((withKeys C ks words table).datum f conj).coupons +
          ((withKeys C ks words table).datum f conj).letters :=
        show ¬ (k.val + ks.length) < C.coupons + ks.length + 2 * names.length by omega
      rw [signature_output_cap _ _ n1 n2, signature_output_cap _ _ n1' n2']
      rfl

/-- **An expression of the datum is an expression of the datum with further coupons.** -/
abbrev oldExpr {u v : List (Fin (2 * names.length))} (e : OExpr (C.datum f conj).signature u v) :
    OExpr ((withKeys C ks words table).datum f conj).signature u v :=
  Expr.mapSig (oldSig C ks words table f conj) (oldSig_input C ks words table f conj)
    (oldSig_output C ks words table f conj) e

end EvenDatumCore'

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)

set_option hygiene false in
local notation "𝐟" => rangeSection (routeLetters X).K
set_option hygiene false in
local notation "𝐜" => starRingEnd (routeLetters X).K.K

/-- The datum letters of the route are those of `D⁺`. -/
theorem routeLo_eq_plusLo : (routeDatumAt X R).lo = plusLo X R ex := rfl

/-- **An expression of the route is an expression of `D⁺`**, along the coupons of `D⁺` of its coupons. -/
abbrev plusOldExpr {u v : List (Fin (2 * (routeKeyData X R).names.length))}
    (e : OExpr ((routeDatumAt X R).datum 𝐟 𝐜).signature u v) : OExpr (plusRD X R ex).signature u v :=
  EvenDatumCore'.oldExpr (routeDatumAt X R) (plusKeysAt X R ex) (plusWords (routeTable X R) (routeKeyData X R))
    (plusTable (routeTable X R) (routeKeyData X R)) 𝐟 𝐜 e

/-- **The evaluation table of `D⁺`**: the table of `D⁺` at the label of the transports, and the table `isl`
elsewhere. -/
def plusEvalTableT
    (isl : ℕ → (u v : Word) → Option (OExpr (plusRD X R ex).signature (u.map (plusLo X R ex)) (v.map (plusLo X R ex))))
    (l : ℕ) (u v : Word) :
    Option (OExpr (plusRD X R ex).signature (u.map (plusLo X R ex)) (v.map (plusLo X R ex))) :=
  if l = plusTrLabel X R then plusTableT X R ex l u v else isl l u v

theorem plusEvalTableT_tr
    (isl : ℕ → (u v : Word) → Option (OExpr (plusRD X R ex).signature (u.map (plusLo X R ex)) (v.map (plusLo X R ex))))
    (u v : Word) : plusEvalTableT X R ex isl (plusTrLabel X R) u v = plusTableT X R ex (plusTrLabel X R) u v := by
  simp [plusEvalTableT]

theorem plusEvalTableT_ne
    (isl : ℕ → (u v : Word) → Option (OExpr (plusRD X R ex).signature (u.map (plusLo X R ex)) (v.map (plusLo X R ex))))
    {l : ℕ} (hl : l ≠ plusTrLabel X R) (u v : Word) : plusEvalTableT X R ex isl l u v = isl l u v := by
  simp [plusEvalTableT, hl]

attribute [local irreducible] routeDatumAt plusCore in
/-- **The island table of `D⁺` from a table of the route**: the expressions of the route as expressions of `D⁺`. -/
def plusIslandOf
    (rt : ℕ → (u v : Word) → Option (OExpr ((routeDatumAt X R).datum 𝐟 𝐜).signature (u.map (routeDatumAt X R).lo)
      (v.map (routeDatumAt X R).lo))) (l : ℕ) (u v : Word) :
    Option (OExpr (plusRD X R ex).signature (u.map (plusLo X R ex)) (v.map (plusLo X R ex))) :=
  (rt l u v).map fun e => castSource (congrArg (List.map · u) (routeLo_eq_plusLo X R ex))
    (castTarget (congrArg (List.map · v) (routeLo_eq_plusLo X R ex)) (plusOldExpr X R ex e))

/-- **The evaluation expansion of `D⁺`**: the letters, cups and caps of the expansion of `D⁺`, and the evaluation
table. -/
def plusEvalX
    (isl : ℕ → (u v : Word) → Option (OExpr (plusRD X R ex).signature (u.map (plusLo X R ex)) (v.map (plusLo X R ex)))) :
    CompressedExpansion (plusRD X R ex).signature :=
  datumExpansionAt (plusLo X R ex) ((plusCore X R ex).lo_dual_datum (f := 𝐟) (conj := 𝐜)) (fun _ => false)
    (plusEvalTableT X R ex isl)

theorem plusEvalX_letterOf
    (isl : ℕ → (u v : Word) → Option (OExpr (plusRD X R ex).signature (u.map (plusLo X R ex)) (v.map (plusLo X R ex)))) :
    (plusEvalX X R ex isl).letterOf = (plusX X R ex).letterOf := rfl

theorem plusEvalX_cup
    (isl : ℕ → (u v : Word) → Option (OExpr (plusRD X R ex).signature (u.map (plusLo X R ex)) (v.map (plusLo X R ex)))) :
    (plusEvalX X R ex isl).cup = (plusX X R ex).cup := rfl

theorem plusEvalX_cap
    (isl : ℕ → (u v : Word) → Option (OExpr (plusRD X R ex).signature (u.map (plusLo X R ex)) (v.map (plusLo X R ex)))) :
    (plusEvalX X R ex isl).cap = (plusX X R ex).cap := rfl

theorem plusEvalX_table_tr
    (isl : ℕ → (u v : Word) → Option (OExpr (plusRD X R ex).signature (u.map (plusLo X R ex)) (v.map (plusLo X R ex))))
    (u v : Word) : (plusEvalX X R ex isl).table (plusTrLabel X R) u v = (plusX X R ex).table (plusTrLabel X R) u v :=
  plusEvalTableT_tr X R ex isl u v

end Route

end SymPlGH.Paper.Section14Record
