module

public import SymPlGH.Even.Direct.CupDiagUnit
public import SymPlGH.Even.Direct.Table.TableFlowCore
public import SymPlGH.Evaluation.Odd.Record.Tree.TreeEncodingRecord
public import SymPlGH.Even.Direct.EntryLinks
public import SymPlGH.Even.Direct.Route.RouteTypedLinks

/-!
# The typed leaves are compatible on their diagonal

Lemmas 14.23, 14.34 and 14.37, read at the typed datum.

A genuine cup of a datum letter of positive dimension, read by the readers of its two legs at one slot, does not vanish
(`EvenDatumCore.readCup_ne_zero`, the converse of `readCup_diag`). A passage of the rail is compatible on its diagonal
when its read cup is compatible where its two slots agree, its rail coupon everywhere and its read cap where its slots
read its input (`exprCompat_passShape`); a leaf passage by passage (`exprCompat_leafStepShape`). The typed images of the
pieces have these properties (`exprCompat_typedReadCup`, `exprCompat_typedCastCoupon`, `exprCompat_typedReadCap`), so
a typed passage (`exprCompat_typedLeftPass`) and a typed leaf (`exprCompat_typedLeaf`) are compatible on their diagonal:
at a consistent labelling whose four slots of every letter read the position of the next letter of the input.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace EvenDatumCore

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e names dimOf) {L : ExactFieldPresentation} {f : ℂ → L.K} {conj : L.K →+* L.K}
  (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
  (hc : ∀ x, L.complexEmbedding (conj x) = starRingEnd ℂ (L.complexEmbedding x))

include hf hc in
/-- **A read cup of a datum letter does not vanish on its diagonal** (Lemma 14.23): the cup coupon of a datum
letter of positive dimension retyped along its words, followed by the readers of its two legs, at a consistent
labelling whose two readers read one slot. -/
theorem readCup_ne_zero (laws : (C.datum f conj).Laws) (b x x' : Fin (C.datum f conj).letters)
    (hin : (C.datum f conj).signature.input (datumCup (C.datum f conj) b) = [])
    (hout : (C.datum f conj).signature.output (datumCup (C.datum f conj) b) = [x, x'])
    (hdim : 0 < (C.datum f conj).letterDim b)
    (hdd : (C.datum f conj).letterDim ((C.datum f conj).dual b) = (C.datum f conj).letterDim b)
    (hcount : (C.datum f conj).readerCount ((C.datum f conj).dual b) = (C.datum f conj).readerCount b)
    (ℓ : Expr.Labels (C.datum f conj).Perms (C.datum f conj).readerCount
      (SymPlGH.Evaluation.Odd.Record.Expr.comp (castTarget hout (castSource hin
        (SymPlGH.Evaluation.Odd.Record.Expr.coupon (datumCup (C.datum f conj) b))))
        (readsOn (S := (C.datum f conj).signature) [x, x'])))
    (hcn : (C.datum f conj).ConsistentNode laws (SymPlGH.Evaluation.Odd.Record.Expr.comp (castTarget hout
      (castSource hin (SymPlGH.Evaluation.Odd.Record.Expr.coupon (datumCup (C.datum f conj) b))))
        (readsOn (S := (C.datum f conj).signature) [x, x'])) ℓ)
    (heq : (readVals (readsOn (S := (C.datum f conj).signature) [x, x']) ℓ.2.2).getD 0 0 =
      (readVals (readsOn (S := (C.datum f conj).signature) [x, x']) ℓ.2.2).getD 1 0) :
    (C.datum f conj).unitOf laws (SymPlGH.Evaluation.Odd.Record.Expr.comp (castTarget hout
      (castSource hin (SymPlGH.Evaluation.Odd.Record.Expr.coupon (datumCup (C.datum f conj) b))))
        (readsOn (S := (C.datum f conj).signature) [x, x'])) ℓ *
      (C.datum f conj).selAt laws [] ((C.datum f conj).posOf []) ≠ 0 := by
  have hx : [x, x'] = [b, (C.datum f conj).dual b] := hout.symm.trans (datumCup_output _ b)
  simp only [List.cons.injEq, and_true] at hx
  obtain ⟨rfl, rfl⟩ := hx
  have h1 := (C.datum f conj).unitOf_comp laws _ _ ℓ hcn
  have h2 := unitOf_readsOn laws [x, (C.datum f conj).dual x] ℓ.2.2 hcn.2.1
  have h3 := eq_of_heq (unitOf_castCup laws x hout hin ℓ.2.1 hcn.1)
  change _ * 1 ≠ 0
  rw [Matrix.mul_one, h1, h2, h3]
  have hp : readsPos [x, (C.datum f conj).dual x] ℓ.2.2 0 = readsPos [x, (C.datum f conj).dual x] ℓ.2.2 1 := heq
  rw [RecordDatum.selAt_congr laws [x, (C.datum f conj).dual x]
    (q := fun k => if k = 0 then readsPos [x, (C.datum f conj).dual x] ℓ.2.2 0
      else readsPos [x, (C.datum f conj).dual x] ℓ.2.2 0) (by
      intro k hk
      rcases k with _ | _ | k
      · rfl
      · exact hp.symm
      · simp at hk)]
  exact selAt_cup_diag_ne_zero laws (C.cupsGenuine hf) (fun b i j hij => C.cupDiag_ne hf hc laws b i j hij)
    ((C.datum f conj).rdim_pos laws) hdim hdd hcount ℓ.2.2.2.1.2.isLt

end EvenDatumCore

/-! ## Compatibility of the shapes of a passage and a leaf -/

section Shapes

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} (laws : R.Laws)
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R) (carries : Fin R.signature.coupons → Bool)

/-- The labels, the slots, the outputs and the compatibility of a tensor product rewritten along equalities of its
words are those of its arms. -/
theorem castTensor_compat {u v u' v' U V : List (Fin R.letters)} (hu : u ++ u' = U) (hv : v ++ v' = V)
    (f : OExpr R.signature u v) (g : OExpr R.signature u' v')
    (ℓ : Expr.Labels R.Perms R.readerCount
      (Bend.castExpr hu hv (SymPlGH.Evaluation.Odd.Record.Expr.tensor f g))) :
    ∃ (ℓf : Expr.Labels R.Perms R.readerCount f) (ℓg : Expr.Labels R.Perms R.readerCount g),
      (R.ConsistentNode laws (Bend.castExpr hu hv (SymPlGH.Evaluation.Odd.Record.Expr.tensor f g)) ℓ →
        R.ConsistentNode laws f ℓf ∧ R.ConsistentNode laws g ℓg ∧
          R.topLabel (Bend.castExpr hu hv (SymPlGH.Evaluation.Odd.Record.Expr.tensor f g)) ℓ =
            R.topLabel f ℓf * R.topLabel g ℓg) ∧
      readVals (Bend.castExpr hu hv (SymPlGH.Evaluation.Odd.Record.Expr.tensor f g)) ℓ =
        readVals f ℓf ++ readVals g ℓg ∧
      (∀ σ, outSel couponOut (Bend.castExpr hu hv (SymPlGH.Evaluation.Odd.Record.Expr.tensor f g)) ℓ σ =
        outSel couponOut f ℓf (SelWord.move (R.topLabel g ℓg) (σ.take u.length)) ++
          outSel couponOut g ℓg (σ.drop u.length)) ∧
      ∀ σ, ExprCompat laws couponOut carries f ℓf (SelWord.move (R.topLabel g ℓg) (σ.take u.length)) →
        ExprCompat laws couponOut carries g ℓg (σ.drop u.length) →
        ExprCompat laws couponOut carries (Bend.castExpr hu hv (SymPlGH.Evaluation.Odd.Record.Expr.tensor f g)) ℓ
          σ := by
  subst hu hv
  exact ⟨ℓ.2.1, ℓ.2.2, fun h => h, rfl, fun _ => rfl, fun _ h₁ h₂ => ⟨h₁, h₂⟩⟩

/-- **A passage of the rail is compatible on its diagonal** (Lemmas 14.23 and 14.37): a read cup beside the input, the
rail passage beside the letter, a read cap beside the output, the words of the tensor products rewritten along
equalities. At a consistent labelling whose four slots read the position of the letter at the input, the read cup is
compatible when its two slots agree, the passage everywhere, and the read cap where its slots read its input. -/
theorem exprCompat_passShape
    (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
      (couponOut k g su).letters = R.signature.output k)
    {vC W₁ W₂ W₃ W₄ uR vR uK X₁ Y₁ Y₂ Y₃ Z₃ Z₃' : List (Fin R.letters)}
    {Cr : OExpr R.signature [] vC} {Rt : OExpr R.signature uR vR} {Kr : OExpr R.signature uK []}
    (a₁ : [] ++ W₁ = X₁) (b₁ : vC ++ W₁ = Y₁) (a₃ : uR ++ W₃ = Z₃) (b₃ : vR ++ W₃ = Z₃')
    (a₂ : W₂ ++ Z₃ = Y₁) (b₂ : W₂ ++ Z₃' = Y₂) (a₄ : W₄ ++ uK = Y₂) (b₄ : W₄ ++ [] = Y₃)
    (hvC : vC.length = 2) (hW₂ : W₂.length = 1) (huR : uR.length = 2) (hvR : vR.length = 2)
    (hW₄ : W₄.length = 2) (hCR : (readSlots Cr).length = 2) (hRtF : Forced R laws Rt)
    (hKG : ¬ Expr.IsGateReads (SymPlGH.Evaluation.Odd.Record.Expr.tensor
      (SymPlGH.Evaluation.Odd.Record.Expr.id (S := R.signature) W₄) Kr))
    (hC : ReadCupFacts laws couponOut carries Cr) (hR : PassLaw laws couponOut Rt)
    (hCE : ∀ ℓC, R.ConsistentNode laws Cr ℓC → (readVals Cr ℓC).getD 0 0 = (readVals Cr ℓC).getD 1 0 →
      ExprCompat laws couponOut carries Cr ℓC [])
    (hRE : ∀ ℓR σ, ExprCompat laws couponOut carries Rt ℓR σ)
    (hKE : ∀ ℓK (σ : SelWord R), σ.letters = uK → R.ConsistentNode laws Kr ℓK →
      R.posOf σ 0 = (readVals Kr ℓK).getD 0 0 → R.posOf σ 1 = (readVals Kr ℓK).getD 1 0 →
      (readVals Kr ℓK).getD 0 0 = (readVals Kr ℓK).getD 1 0 → ExprCompat laws couponOut carries Kr ℓK σ) :
    ∀ ℓ (σ : SelWord R), σ.letters = X₁ →
      R.ConsistentNode laws (SymPlGH.Evaluation.Odd.Record.Expr.comp
        (Bend.castExpr a₁ b₁ (SymPlGH.Evaluation.Odd.Record.Expr.tensor Cr (SymPlGH.Evaluation.Odd.Record.Expr.id W₁)))
        (SymPlGH.Evaluation.Odd.Record.Expr.comp
          (Bend.castExpr a₂ b₂ (SymPlGH.Evaluation.Odd.Record.Expr.tensor (SymPlGH.Evaluation.Odd.Record.Expr.id W₂)
            (Bend.castExpr a₃ b₃ (SymPlGH.Evaluation.Odd.Record.Expr.tensor Rt
              (SymPlGH.Evaluation.Odd.Record.Expr.id W₃)))))
          (Bend.castExpr a₄ b₄ (SymPlGH.Evaluation.Odd.Record.Expr.tensor (SymPlGH.Evaluation.Odd.Record.Expr.id W₄)
            Kr)))) ℓ →
      (∀ i < 4, (readVals (SymPlGH.Evaluation.Odd.Record.Expr.comp
        (Bend.castExpr a₁ b₁ (SymPlGH.Evaluation.Odd.Record.Expr.tensor Cr (SymPlGH.Evaluation.Odd.Record.Expr.id W₁)))
        (SymPlGH.Evaluation.Odd.Record.Expr.comp
          (Bend.castExpr a₂ b₂ (SymPlGH.Evaluation.Odd.Record.Expr.tensor (SymPlGH.Evaluation.Odd.Record.Expr.id W₂)
            (Bend.castExpr a₃ b₃ (SymPlGH.Evaluation.Odd.Record.Expr.tensor Rt
              (SymPlGH.Evaluation.Odd.Record.Expr.id W₃)))))
          (Bend.castExpr a₄ b₄ (SymPlGH.Evaluation.Odd.Record.Expr.tensor (SymPlGH.Evaluation.Odd.Record.Expr.id W₄)
            Kr)))) ℓ).getD i 0 = R.posOf σ 1) →
      ExprCompat laws couponOut carries (SymPlGH.Evaluation.Odd.Record.Expr.comp
        (Bend.castExpr a₁ b₁ (SymPlGH.Evaluation.Odd.Record.Expr.tensor Cr (SymPlGH.Evaluation.Odd.Record.Expr.id W₁)))
        (SymPlGH.Evaluation.Odd.Record.Expr.comp
          (Bend.castExpr a₂ b₂ (SymPlGH.Evaluation.Odd.Record.Expr.tensor (SymPlGH.Evaluation.Odd.Record.Expr.id W₂)
            (Bend.castExpr a₃ b₃ (SymPlGH.Evaluation.Odd.Record.Expr.tensor Rt
              (SymPlGH.Evaluation.Odd.Record.Expr.id W₃)))))
          (Bend.castExpr a₄ b₄ (SymPlGH.Evaluation.Odd.Record.Expr.tensor (SymPlGH.Evaluation.Odd.Record.Expr.id W₄)
            Kr)))) ℓ σ := by
  intro ℓ σ hσ hc hv
  obtain ⟨ℓC, ℓW₁, hcon₁, hrv₁, hout₁, hcomp₁⟩ := castTensor_compat laws couponOut carries a₁ b₁ Cr
    (SymPlGH.Evaluation.Odd.Record.Expr.id W₁) ℓ.2.1
  obtain ⟨hcC, -, -⟩ := hcon₁ hc.1
  obtain ⟨ℓW₂, ℓ₃, hcon₂, hrv₂, hout₂, hcomp₂⟩ := castTensor_compat laws couponOut carries a₂ b₂
    (SymPlGH.Evaluation.Odd.Record.Expr.id W₂) (Bend.castExpr a₃ b₃ (SymPlGH.Evaluation.Odd.Record.Expr.tensor Rt
      (SymPlGH.Evaluation.Odd.Record.Expr.id W₃))) ℓ.2.2.2.1
  obtain ⟨-, hc₃, -⟩ := hcon₂ hc.2.1.1
  obtain ⟨ℓRt, ℓW₃, hcon₃, hrv₃, hout₃, hcomp₃⟩ := castTensor_compat laws couponOut carries a₃ b₃ Rt
    (SymPlGH.Evaluation.Odd.Record.Expr.id W₃) ℓ₃
  obtain ⟨hcRt, hcW₃, ht₃⟩ := hcon₃ hc₃
  obtain ⟨ℓW₄, ℓK, hcon₄, hrv₄, hout₄, hcomp₄⟩ := castTensor_compat laws couponOut carries a₄ b₄
    (SymPlGH.Evaluation.Odd.Record.Expr.id W₄) Kr ℓ.2.2.2.2
  obtain ⟨-, hcK, -⟩ := hcon₄ hc.2.1.2.1
  -- the slot values
  have r₂ : readVals (Bend.castExpr a₂ b₂ (SymPlGH.Evaluation.Odd.Record.Expr.tensor
      (SymPlGH.Evaluation.Odd.Record.Expr.id W₂) (Bend.castExpr a₃ b₃ (SymPlGH.Evaluation.Odd.Record.Expr.tensor Rt
        (SymPlGH.Evaluation.Odd.Record.Expr.id W₃))))) ℓ.2.2.2.1 = [] := by
    apply readVals_of_readSlots_nil
    apply List.eq_nil_of_length_eq_zero
    rw [length_readSlots_castTensor, length_readSlots_castTensor, readSlots_forced Rt hRtF]
    rfl
  have hrv : readVals (SymPlGH.Evaluation.Odd.Record.Expr.comp
      (Bend.castExpr a₁ b₁ (SymPlGH.Evaluation.Odd.Record.Expr.tensor Cr (SymPlGH.Evaluation.Odd.Record.Expr.id W₁)))
      (SymPlGH.Evaluation.Odd.Record.Expr.comp
        (Bend.castExpr a₂ b₂ (SymPlGH.Evaluation.Odd.Record.Expr.tensor (SymPlGH.Evaluation.Odd.Record.Expr.id W₂)
          (Bend.castExpr a₃ b₃ (SymPlGH.Evaluation.Odd.Record.Expr.tensor Rt
            (SymPlGH.Evaluation.Odd.Record.Expr.id W₃)))))
        (Bend.castExpr a₄ b₄ (SymPlGH.Evaluation.Odd.Record.Expr.tensor (SymPlGH.Evaluation.Odd.Record.Expr.id W₄)
          Kr)))) ℓ = readVals Cr ℓC ++ readVals Kr ℓK := by
    change readVals _ ℓ.2.1 ++ (readVals _ ℓ.2.2.2.1 ++ readVals _ ℓ.2.2.2.2) = _
    rw [hrv₁, r₂, hrv₄, readVals_id, readVals_id, List.append_nil, List.nil_append, List.nil_append]
  have hCl' : (readVals Cr ℓC).length = 2 := by rw [length_readVals, hCR]
  have v0 : (readVals Cr ℓC).getD 0 0 = R.posOf σ 1 := by
    have := hv 0 (by omega); rwa [hrv, List.getD_append _ _ _ _ (by omega)] at this
  have v1 : (readVals Cr ℓC).getD 1 0 = R.posOf σ 1 := by
    have := hv 1 (by omega); rwa [hrv, List.getD_append _ _ _ _ (by omega)] at this
  have v2 : (readVals Kr ℓK).getD 0 0 = R.posOf σ 1 := by
    have := hv 2 (by omega); rwa [hrv, List.getD_append_right _ _ _ _ (by omega), hCl'] at this
  have v3 : (readVals Kr ℓK).getD 1 0 = R.posOf σ 1 := by
    have := hv 3 (by omega); rwa [hrv, List.getD_append_right _ _ _ _ (by omega), hCl'] at this
  -- the read cup beside the input
  have hECr : ExprCompat laws couponOut carries Cr ℓC [] := hCE ℓC hcC (v0.trans v1.symm)
  obtain ⟨-, pC0, pC1⟩ := hC ℓC hcC hECr
  have hCl : (outSel couponOut Cr ℓC []).length = 2 := by
    rw [selLength_of_letters (letters_outSel couponLetters Cr ℓC [] rfl), hvC]
  have hx : outSel couponOut (Bend.castExpr a₁ b₁ (SymPlGH.Evaluation.Odd.Record.Expr.tensor Cr
      (SymPlGH.Evaluation.Odd.Record.Expr.id W₁))) ℓ.2.1 σ = outSel couponOut Cr ℓC [] ++ σ := by
    rw [hout₁ σ, List.length_nil, List.take_zero, move_nil, List.drop_zero]
    rfl
  set x := outSel couponOut Cr ℓC [] ++ σ with hxd
  have hxL : x.letters = Y₁ := by
    rw [hxd, SelWord.letters_append, letters_outSel couponLetters Cr ℓC [] rfl, hσ, ← a₁, List.nil_append, b₁]
  have hxl : x.length = 2 + σ.length := by rw [hxd, List.length_append, hCl]
  have hE₁ : ExprCompat laws couponOut carries (Bend.castExpr a₁ b₁ (SymPlGH.Evaluation.Odd.Record.Expr.tensor Cr
      (SymPlGH.Evaluation.Odd.Record.Expr.id W₁))) ℓ.2.1 σ := by
    refine hcomp₁ σ ?_ trivial
    rw [List.length_nil, List.take_zero, move_nil]
    exact hECr
  -- the passage of the rail
  have tW₃ : R.topLabel (SymPlGH.Evaluation.Odd.Record.Expr.id (S := R.signature) W₃) ℓW₃ = 1 := hcW₃
  have t₃ : R.topLabel (Bend.castExpr a₃ b₃ (SymPlGH.Evaluation.Odd.Record.Expr.tensor Rt
      (SymPlGH.Evaluation.Odd.Record.Expr.id W₃))) ℓ₃ = 1 := by
    rw [ht₃, forced_topLabel Rt hRtF ℓRt hcRt, tW₃, mul_one]
  have hx₂ : outSel couponOut (Bend.castExpr a₂ b₂ (SymPlGH.Evaluation.Odd.Record.Expr.tensor
      (SymPlGH.Evaluation.Odd.Record.Expr.id W₂) (Bend.castExpr a₃ b₃ (SymPlGH.Evaluation.Odd.Record.Expr.tensor Rt
        (SymPlGH.Evaluation.Odd.Record.Expr.id W₃))))) ℓ.2.2.2.1 x =
      x.take 1 ++ (outSel couponOut Rt ℓRt ((x.drop 1).take 2) ++ (x.drop 1).drop 2) := by
    rw [hout₂ x, t₃, SelWord.move_one, hW₂, hout₃ (x.drop 1), tW₃, SelWord.move_one, huR]
    rfl
  have hRtL : SelWord.letters ((x.drop 1).take 2) = uR := by
    rw [SelWord.letters_take, SelWord.letters_drop, hxL, ← a₂, List.drop_left' hW₂, ← a₃, List.take_left' huR]
  have hpass := hR ℓRt ((x.drop 1).take 2) hRtL hcRt
  have hrl : (outSel couponOut Rt ℓRt ((x.drop 1).take 2)).length = 2 := by
    rw [selLength_of_letters (letters_outSel couponLetters Rt ℓRt _ hRtL), hvR]
  set rout := outSel couponOut Rt ℓRt ((x.drop 1).take 2) with hroutd
  have hE₂₁ : ExprCompat laws couponOut carries (Bend.castExpr a₂ b₂ (SymPlGH.Evaluation.Odd.Record.Expr.tensor
      (SymPlGH.Evaluation.Odd.Record.Expr.id W₂) (Bend.castExpr a₃ b₃ (SymPlGH.Evaluation.Odd.Record.Expr.tensor Rt
        (SymPlGH.Evaluation.Odd.Record.Expr.id W₃))))) ℓ.2.2.2.1 x :=
    hcomp₂ x trivial (hcomp₃ _ (hRE _ _) trivial)
  -- the read cap beside the output
  have hx₂L : SelWord.letters ((x.take 1 ++ (rout ++ (x.drop 1).drop 2)).drop 2) = uK := by
    have hl : SelWord.letters (x.take 1 ++ (rout ++ (x.drop 1).drop 2)) = W₄ ++ uK := by
      rw [SelWord.letters_append, SelWord.letters_append, SelWord.letters_take, SelWord.letters_drop,
        SelWord.letters_drop, hroutd, letters_outSel couponLetters Rt ℓRt _ hRtL, hxL, ← a₂, List.take_left' hW₂,
        List.drop_left' hW₂, ← a₃, List.drop_left' huR, b₃, b₂, a₄]
    rw [SelWord.letters_drop, hl, List.drop_left' hW₄]
  have l1 : (x.take 1).length = 1 := by rw [List.length_take, hxl]; omega
  have hd₂ : R.posOf ((x.take 1 ++ (rout ++ (x.drop 1).drop 2)).drop 2) 0 = R.posOf x 1 := by
    have e2 : 2 + 0 = (x.take 1).length + 1 := by rw [l1]
    have h1 : 1 < rout.length := by rw [hrl]; omega
    rw [SymPlGH.Evaluation.Odd.Record.posOf_drop', e2, SymPlGH.Evaluation.Odd.Record.posOf_append_right,
      SymPlGH.Evaluation.Odd.Record.posOf_append_left _ _ h1, hpass,
      SymPlGH.Evaluation.Odd.Record.posOf_take' _ (show 0 < 2 by omega), SymPlGH.Evaluation.Odd.Record.posOf_drop']
  have px3 : R.posOf x 3 = R.posOf σ 1 := by
    have e3 : (3 : ℕ) = (outSel couponOut Cr ℓC []).length + 1 := by rw [hCl]
    rw [hxd, e3, SymPlGH.Evaluation.Odd.Record.posOf_append_right]
  have hd₃ : R.posOf ((x.take 1 ++ (rout ++ (x.drop 1).drop 2)).drop 2) 1 = R.posOf x 3 := by
    have e2 : 2 + 1 = (x.take 1).length + (rout.length + 0) := by rw [l1, hrl]
    rw [SymPlGH.Evaluation.Odd.Record.posOf_drop', e2, SymPlGH.Evaluation.Odd.Record.posOf_append_right,
      SymPlGH.Evaluation.Odd.Record.posOf_append_right, SymPlGH.Evaluation.Odd.Record.posOf_drop',
      SymPlGH.Evaluation.Odd.Record.posOf_drop']
  have px1 : R.posOf x 1 = (readVals Cr ℓC).getD 1 0 := by
    rw [hxd, SymPlGH.Evaluation.Odd.Record.posOf_append_left _ _ (by rw [hCl]; omega), pC1]
  have hEK : ExprCompat laws couponOut carries Kr ℓK ((x.take 1 ++ (rout ++ (x.drop 1).drop 2)).drop 2) :=
    hKE ℓK _ hx₂L hcK (by rw [hd₂, px1, v1, v2]) (by rw [hd₃, px3, v3]) (v2.trans v3.symm)
  have hE₂₂ : ExprCompat laws couponOut carries (Bend.castExpr a₄ b₄ (SymPlGH.Evaluation.Odd.Record.Expr.tensor
      (SymPlGH.Evaluation.Odd.Record.Expr.id W₄) Kr)) ℓ.2.2.2.2 (x.take 1 ++ (rout ++ (x.drop 1).drop 2)) := by
    refine hcomp₄ _ trivial ?_
    rw [hW₄]
    exact hEK
  refine exprCompat_comp_of (by rw [occHead_castTensor]; simp) (by exact fun h => h.2) (by exact fun h => h.2)
    hE₁ ?_
  rw [hx]
  refine exprCompat_comp_of (by rw [occHead_castTensor]; simp)
    (fun h => not_isCoupon_castTensor a₄ b₄ _ _ h.2) (fun h => hKG ((isGateReads_castExpr a₄ b₄ _).mp h.2))
    hE₂₁ ?_
  rw [hx₂]
  exact hE₂₂

/-- **A leaf is compatible on its diagonal, passage by passage** (Lemmas 14.34 and 14.37): the passage of the rail
through the first letter beside the rest of the input, then the first letter beside the leaf of the remaining letters,
the words of the tensor products rewritten along equalities. At a consistent labelling whose four
slots of every letter `j` read
the position of the letter `j + 1` of the input, the leaf is compatible when the passage is compatible where its four
slots read the position of its letter, and the remaining leaf where its slots read the positions of its letters. -/
theorem exprCompat_leafStepShape
    (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
      (couponOut k g su).letters = R.signature.output k)
    {uP vP W B uL vL U M V : List (Fin R.letters)} {P : OExpr R.signature uP vP} {Lf : OExpr R.signature uL vL}
    (hu₁ : uP ++ W = U) (hv₁ : vP ++ W = M) (hu₂ : B ++ uL = M) (hv₂ : B ++ vL = V)
    (huP : uP.length = 2) (hvP : vP.length = 2) (hB : B.length = 1) (hPR : (readSlots P).length = 4)
    (hPE : ∀ ℓP (σ : SelWord R), σ.letters = uP → R.ConsistentNode laws P ℓP →
      (∀ i < 4, (readVals P ℓP).getD i 0 = R.posOf σ 1) → ExprCompat laws couponOut carries P ℓP σ)
    (hLE : ∀ ℓL (σ : SelWord R), σ.letters = uL → R.ConsistentNode laws Lf ℓL →
      (∀ j < vL.length, ∀ i < 4, (readVals Lf ℓL).getD (4 * j + i) 0 = R.posOf σ (j + 1)) →
      ExprCompat laws couponOut carries Lf ℓL σ) :
    ∀ ℓ (σ : SelWord R), σ.letters = U →
      R.ConsistentNode laws (SymPlGH.Evaluation.Odd.Record.Expr.comp
        (Bend.castExpr hu₁ hv₁ (SymPlGH.Evaluation.Odd.Record.Expr.tensor P (SymPlGH.Evaluation.Odd.Record.Expr.id W)))
        (Bend.castExpr hu₂ hv₂ (SymPlGH.Evaluation.Odd.Record.Expr.tensor (SymPlGH.Evaluation.Odd.Record.Expr.id B)
          Lf))) ℓ →
      (∀ j < V.length, ∀ i < 4, (readVals (SymPlGH.Evaluation.Odd.Record.Expr.comp
        (Bend.castExpr hu₁ hv₁ (SymPlGH.Evaluation.Odd.Record.Expr.tensor P (SymPlGH.Evaluation.Odd.Record.Expr.id W)))
        (Bend.castExpr hu₂ hv₂ (SymPlGH.Evaluation.Odd.Record.Expr.tensor (SymPlGH.Evaluation.Odd.Record.Expr.id B)
          Lf))) ℓ).getD (4 * j + i) 0 = R.posOf σ (j + 1)) →
      ExprCompat laws couponOut carries (SymPlGH.Evaluation.Odd.Record.Expr.comp
        (Bend.castExpr hu₁ hv₁ (SymPlGH.Evaluation.Odd.Record.Expr.tensor P (SymPlGH.Evaluation.Odd.Record.Expr.id W)))
        (Bend.castExpr hu₂ hv₂ (SymPlGH.Evaluation.Odd.Record.Expr.tensor (SymPlGH.Evaluation.Odd.Record.Expr.id B)
          Lf))) ℓ σ := by
  intro ℓ σ hσ hc hv
  have hPR' : readSlots (Bend.castExpr hu₁ hv₁ (SymPlGH.Evaluation.Odd.Record.Expr.tensor P
      (SymPlGH.Evaluation.Odd.Record.Expr.id W))) ≠ [] := by
    intro h
    have := congrArg List.length h
    rw [length_readSlots_castTensor, hPR] at this
    exact absurd this (by simp)
  obtain ⟨ℓP, ℓW, hcon₁, hrv₁, hout₁, hcomp₁⟩ := castTensor_compat laws couponOut carries hu₁ hv₁ P
    (SymPlGH.Evaluation.Odd.Record.Expr.id W) ℓ.2.1
  obtain ⟨hcP, hcW, -⟩ := hcon₁ hc.1
  have tW : R.topLabel (SymPlGH.Evaluation.Odd.Record.Expr.id (S := R.signature) W) ℓW = 1 := hcW
  obtain ⟨ℓB, ℓL, hcon₂, hrv₂, hout₂, hcomp₂⟩ := castTensor_compat laws couponOut carries hu₂ hv₂
    (SymPlGH.Evaluation.Odd.Record.Expr.id B) Lf ℓ.2.2
  obtain ⟨-, hc_l, -⟩ := hcon₂ hc.2.1
  have hrv : readVals (SymPlGH.Evaluation.Odd.Record.Expr.comp
      (Bend.castExpr hu₁ hv₁ (SymPlGH.Evaluation.Odd.Record.Expr.tensor P (SymPlGH.Evaluation.Odd.Record.Expr.id W)))
      (Bend.castExpr hu₂ hv₂ (SymPlGH.Evaluation.Odd.Record.Expr.tensor (SymPlGH.Evaluation.Odd.Record.Expr.id B)
        Lf))) ℓ = readVals P ℓP ++ readVals Lf ℓL := by
    change readVals _ ℓ.2.1 ++ readVals _ ℓ.2.2 = _
    rw [hrv₁, hrv₂, readVals_id, readVals_id, List.append_nil, List.nil_append]
  have hPv : (readVals P ℓP).length = 4 := by rw [length_readVals, hPR]
  have hVl : V.length = 1 + vL.length := by rw [← hv₂, List.length_append, hB]
  have hσP : SelWord.letters (σ.take 2) = uP := by
    rw [SelWord.letters_take, hσ, ← hu₁, List.take_left' huP]
  have hp1 : R.posOf (σ.take 2) 1 = R.posOf σ 1 := SymPlGH.Evaluation.Odd.Record.posOf_take' _ (by omega)
  have hEP : ExprCompat laws couponOut carries P ℓP (σ.take 2) := by
    refine hPE ℓP _ hσP hcP fun i hi => ?_
    have h := hv 0 (by omega) i hi
    rw [hrv, Nat.mul_zero, Nat.zero_add, List.getD_append _ _ _ _ (by omega)] at h
    rw [h, hp1]
  have hE₁ : ExprCompat laws couponOut carries (Bend.castExpr hu₁ hv₁ (SymPlGH.Evaluation.Odd.Record.Expr.tensor P
      (SymPlGH.Evaluation.Odd.Record.Expr.id W))) ℓ.2.1 σ := by
    refine hcomp₁ σ ?_ trivial
    rw [tW, SelWord.move_one, huP]
    exact hEP
  have hx : outSel couponOut (Bend.castExpr hu₁ hv₁ (SymPlGH.Evaluation.Odd.Record.Expr.tensor P
      (SymPlGH.Evaluation.Odd.Record.Expr.id W))) ℓ.2.1 σ = outSel couponOut P ℓP (σ.take 2) ++ σ.drop 2 := by
    rw [hout₁ σ, tW, SelWord.move_one, huP]
    rfl
  have hPl : (outSel couponOut P ℓP (σ.take 2)).length = 2 := by
    rw [selLength_of_letters (letters_outSel couponLetters P ℓP _ hσP), hvP]
  set x := outSel couponOut P ℓP (σ.take 2) ++ σ.drop 2 with hxd
  have hxL : SelWord.letters (x.drop 1) = uL := by
    rw [SelWord.letters_drop, hxd, SelWord.letters_append, letters_outSel couponLetters P ℓP _ hσP,
      SelWord.letters_drop, hσ, ← hu₁, List.drop_left' huP, hv₁, ← hu₂, List.drop_left' hB]
  have hEL : ExprCompat laws couponOut carries Lf ℓL (x.drop 1) := by
    refine hLE ℓL _ hxL hc_l fun j hj i hi => ?_
    have h := hv (j + 1) (by omega) i hi
    rw [hrv, show 4 * (j + 1) + i = 4 + (4 * j + i) by ring, List.getD_append_right _ _ _ _ (by omega), hPv,
      Nat.add_sub_cancel_left] at h
    rw [h]
    have e : 1 + (j + 1) = (outSel couponOut P ℓP (σ.take 2)).length + j := by rw [hPl]; omega
    rw [SymPlGH.Evaluation.Odd.Record.posOf_drop', hxd, e, SymPlGH.Evaluation.Odd.Record.posOf_append_right,
      SymPlGH.Evaluation.Odd.Record.posOf_drop']
    congr 1
    omega
  have hE₂ : ExprCompat laws couponOut carries (Bend.castExpr hu₂ hv₂ (SymPlGH.Evaluation.Odd.Record.Expr.tensor
      (SymPlGH.Evaluation.Odd.Record.Expr.id B) Lf)) ℓ.2.2 x := by
    refine hcomp₂ x trivial ?_
    rw [hB]
    exact hEL
  refine exprCompat_comp_of (by rw [occHead_castTensor]; simp)
    (fun h => not_isCoupon_castTensor hu₂ hv₂ _ _ h.2) (fun h => hPR' h.1) hE₁ ?_
  rw [hx]
  exact hE₂

end Shapes

/-! ## The typed pieces of a leaf -/

section TypedPieces

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K} (I : T.CouponImage mat)
  {laws : R.Laws} {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}
  {carries : Fin R.signature.coupons → Bool}

omit [Group H] in
/-- A coupon retyped along its words is compatible at every selection. -/
theorem exprCompat_castExpr_coupon (c : Fin R.signature.coupons) {u v : List (Fin R.letters)}
    (hin : R.signature.input c = u) (hout : R.signature.output c = v)
    (ℓ : Expr.Labels R.Perms R.readerCount
      (Bend.castExpr hin hout (SymPlGH.Evaluation.Odd.Record.Expr.coupon (S := R.signature) c))) (σ : SelWord R) :
    ExprCompat laws couponOut carries
      (Bend.castExpr hin hout (SymPlGH.Evaluation.Odd.Record.Expr.coupon (S := R.signature) c)) ℓ σ := by
  subst hin hout
  trivial

/-- **The typed image of a coupon retyped along its words is compatible at every selection.** -/
theorem exprCompat_typedCastCoupon (ρ : H) (k : Fin S.coupons) {u v : List (Fin n)} (h₂ : S.input k = u)
    (h₁ : S.output k = v) {e : OExpr S u v}
    (he : e = castTarget h₁ (castSource h₂ (SymPlGH.Evaluation.Odd.Record.Expr.coupon k)))
    (h : Expr.Untwisted T.σ e) :
    ∀ ℓ σ, ExprCompat laws couponOut carries (LiftedLetters.typedImage I ρ e h) ℓ σ := by
  obtain ⟨hin, hout, hE⟩ := typedImage_castCoupon I ρ k h₂ h₁ he h _ rfl
  rw [hE]
  exact exprCompat_castExpr_coupon _ hin hout

/-- **A typed read cup of a coupon carrying no position is compatible on its diagonal**
(Section 14): its typed cup is an
occurrence read by a reader layer, compatible where it does not vanish, which it does not where its two slots agree. -/
theorem exprCompat_typedReadCup (ρ : H) {v : List (Fin n)} (cupC : OExpr S [] v) (k : Fin S.coupons)
    (h₂ : S.input k = []) (h₁ : S.output k = v)
    (hcup : cupC = castTarget h₁ (castSource h₂ (SymPlGH.Evaluation.Odd.Record.Expr.coupon k)))
    (h : Expr.Untwisted T.σ (SymPlGH.Evaluation.Odd.Record.Expr.comp cupC (readsOn v)))
    (c : Fin R.signature.coupons) (hc : I.coupon ρ k = c) (hk : carries c = false)
    (hN : ∀ (hin : R.signature.input c = []) (hout : R.signature.output c = T.word v (leftLift T.σ v ρ))
      (ℓ : Expr.Labels R.Perms R.readerCount (SymPlGH.Evaluation.Odd.Record.Expr.comp
        (castTarget hout (castSource hin (SymPlGH.Evaluation.Odd.Record.Expr.coupon c)))
        (readsOn (S := R.signature) (T.word v (leftLift T.σ v ρ))))),
      R.ConsistentNode laws (SymPlGH.Evaluation.Odd.Record.Expr.comp
        (castTarget hout (castSource hin (SymPlGH.Evaluation.Odd.Record.Expr.coupon c)))
        (readsOn (S := R.signature) (T.word v (leftLift T.σ v ρ)))) ℓ →
      (readVals (readsOn (S := R.signature) (T.word v (leftLift T.σ v ρ))) ℓ.2.2).getD 0 0 =
        (readVals (readsOn (S := R.signature) (T.word v (leftLift T.σ v ρ))) ℓ.2.2).getD 1 0 →
      R.unitOf laws (SymPlGH.Evaluation.Odd.Record.Expr.comp
        (castTarget hout (castSource hin (SymPlGH.Evaluation.Odd.Record.Expr.coupon c)))
        (readsOn (S := R.signature) (T.word v (leftLift T.σ v ρ)))) ℓ * R.selAt laws [] (R.posOf []) ≠ 0) :
    ∀ ℓ, R.ConsistentNode laws ((SymPlGH.Evaluation.Odd.Record.Expr.comp (LiftedLetters.typedImage I ρ cupC h.1)
          (LiftedLetters.typedImage I ρ (readsOn v) h.2))) ℓ →
      (readVals ((SymPlGH.Evaluation.Odd.Record.Expr.comp (LiftedLetters.typedImage I ρ cupC h.1)
          (LiftedLetters.typedImage I ρ (readsOn v) h.2))) ℓ).getD
          0 0 =
        (readVals ((SymPlGH.Evaluation.Odd.Record.Expr.comp (LiftedLetters.typedImage I ρ cupC h.1)
          (LiftedLetters.typedImage I ρ (readsOn v) h.2)))
          ℓ).getD 1 0 →
      ExprCompat laws couponOut carries
        ((SymPlGH.Evaluation.Odd.Record.Expr.comp (LiftedLetters.typedImage I ρ cupC h.1)
          (LiftedLetters.typedImage I ρ (readsOn v) h.2))) ℓ [] := by
  obtain ⟨hin, hout, hE⟩ := typedImage_castCoupon I ρ k h₂ h₁ hcup h.1 c hc
  rw [hE, typedImage_readsOn, castExpr_eq_cast]
  intro ℓ hcn heq
  have hO : Expr.occHead carries (SymPlGH.Evaluation.Odd.Record.Expr.coupon (S := R.signature) c) = true := by
    show (!carries c) = true
    rw [hk]
    rfl
  have hcR : readSlots (castTarget hout (castSource hin (SymPlGH.Evaluation.Odd.Record.Expr.coupon
      (S := R.signature) c))) = [] := (readSlots_castTarget _ _).trans ((readSlots_castSource _ _).trans rfl)
  have hrv : readVals (SymPlGH.Evaluation.Odd.Record.Expr.comp
      (castTarget hout (castSource hin (SymPlGH.Evaluation.Odd.Record.Expr.coupon c)))
      (readsOn (S := R.signature) (T.word v (leftLift T.σ v ρ)))) ℓ =
      readVals (readsOn (S := R.signature) (T.word v (leftLift T.σ v ρ))) ℓ.2.2 := by
    change readVals _ ℓ.2.1 ++ readVals _ ℓ.2.2 = _
    rw [readVals_of_readSlots_nil hcR, List.nil_append]
  rw [hrv] at heq
  exact exprCompat_occ_of ⟨(occHead_castTarget' _ _ _).trans ((occHead_castSource' _ _ _).trans hO),
    isReads_readsOn _⟩ (hN hin hout ℓ hcn heq)

/-- **A typed read cap is compatible where its slots read its input on its diagonal** (Section 14): the readers of a
typed word of two letters, then a typed cap coupon. -/
theorem exprCompat_typedReadCap (ρ : H) {u : List (Fin n)} (capC : OExpr S u []) (k : Fin S.coupons)
    (h₂ : S.input k = u) (h₁ : S.output k = [])
    (hcap : capC = castTarget h₁ (castSource h₂ (SymPlGH.Evaluation.Odd.Record.Expr.coupon k))) (hu : u.length = 2)
    (h : Expr.Untwisted T.σ (SymPlGH.Evaluation.Odd.Record.Expr.comp (readsOn u) capC)) :
    ∀ ℓ (σ : SelWord R),
      R.posOf σ 0 = (readVals ((SymPlGH.Evaluation.Odd.Record.Expr.comp (LiftedLetters.typedImage I ρ (readsOn u) h.1)
          (LiftedLetters.typedImage I ρ capC h.2))) ℓ).getD 0 0 →
      R.posOf σ 1 = (readVals ((SymPlGH.Evaluation.Odd.Record.Expr.comp (LiftedLetters.typedImage I ρ (readsOn u) h.1)
          (LiftedLetters.typedImage I ρ capC h.2))) ℓ).getD 1 0 →
      (readVals ((SymPlGH.Evaluation.Odd.Record.Expr.comp (LiftedLetters.typedImage I ρ (readsOn u) h.1)
          (LiftedLetters.typedImage I ρ capC h.2))) ℓ).getD
          0 0 =
        (readVals ((SymPlGH.Evaluation.Odd.Record.Expr.comp (LiftedLetters.typedImage I ρ (readsOn u) h.1)
          (LiftedLetters.typedImage I ρ capC h.2)))
          ℓ).getD 1 0 →
      ExprCompat laws couponOut carries
        ((SymPlGH.Evaluation.Odd.Record.Expr.comp (LiftedLetters.typedImage I ρ (readsOn u) h.1)
          (LiftedLetters.typedImage I ρ capC h.2))) ℓ σ := by
  obtain ⟨hin, hout, hE⟩ := typedImage_castCoupon I ρ k h₂ h₁ hcap h.2 _ rfl
  rw [hE, typedImage_readsOn]
  intro ℓ σ h0 h1 h01
  have hkR : readSlots (Bend.castExpr hin hout (SymPlGH.Evaluation.Odd.Record.Expr.coupon (S := R.signature)
      (I.coupon ρ k))) = [] := (readSlots_castExpr _ _ _).trans rfl
  have hrv : readVals (SymPlGH.Evaluation.Odd.Record.Expr.comp (readsOn (S := R.signature)
      (T.word u (leftLift T.σ u ρ))) (Bend.castExpr hin hout (SymPlGH.Evaluation.Odd.Record.Expr.coupon
        (S := R.signature) (I.coupon ρ k)))) ℓ = readVals (readsOn (S := R.signature)
          (T.word u (leftLift T.σ u ρ))) ℓ.2.1 := by
    change readVals _ ℓ.2.1 ++ readVals _ ℓ.2.2 = _
    rw [readVals_of_readSlots_nil hkR, List.append_nil]
  rw [hrv] at h0 h1 h01
  have hl : (T.word u (leftLift T.σ u ρ)).length = 2 := (T.length_word u _).trans hu
  refine exprCompat_cap_of (by rw [occHead_readsOn]; simp) ⟨isReads_readsOn _, (isCoupon_castExpr _ _ _).mpr trivial⟩
    ⟨fun j hj => ?_, fun j hj => ?_⟩
  · rw [hl] at hj
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · exact h0
    · exact h1
  · rw [hl] at hj
    obtain rfl : j = 0 := by omega
    rw [hl]
    exact h01

end TypedPieces

/-! ## The typed leaves of the island cores -/

section TypedLeaf

variable {L : ExactFieldPresentation} [StarRing L.K] {κ : RouteKeyData (K := L.K)} {dimOf : ℕ → ℕ}
  {V : Type} [Fintype V] [DecidableEq V]
  {TD : EvenDatumCore L.K L.complexEmbedding (typedNames V κ.names) (typedDimOf dimOf)}
  {C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} {f : ℂ → L.K} {conj : L.K →+* L.K}
  {s : Letter → Equiv.Perm V} {T : ReplayTable L.K} (H : RouteCoupons κ (T := T) C) {hTC : TypedCouponsOf TD s C}
  {I : (routeLifted TD f conj s).CouponImage (routeMat C f conj)}
  (hI : I.coupon = routeTypedCoupon (f := f) (conj := conj) hTC)
  (hpos : ∀ a, 0 < (TD.datum f conj).readerCount a) {laws : (TD.datum f conj).Laws}
  (hfT : ∀ z ∈ TD.complexData.entries, L.complexEmbedding (f z) = z)
  (hc : ∀ x, L.complexEmbedding (conj x) = starRingEnd ℂ (L.complexEmbedding x))
  (readers : Fin (2 * κ.names.length) → ℕ)
  (hreaders : ∀ l a, (TD.datum f conj).readerCount ((routeLifted TD f conj s).lo l a) = readers a)
  {rotIdx : Bool → Letter → Fin C.coupons}
  (rotIn : ∀ sh z, (C.couponWords (rotIdx sh z)).1.map C.lo = [C.lo z, C.lo (T.L.strand sh, true)])
  (rotOut : ∀ sh z, (C.couponWords (rotIdx sh z)).2.map C.lo = [C.lo (T.L.strand sh, true), C.lo z])
  (hA : ∀ sh, T.L.strand sh ∈ κ.names) (hsA : ∀ sh, s (T.L.strand sh, true) = 1)
  {B : Equiv.Perm V → Matrix (TD.datum f conj).Reg (TD.datum f conj).Reg L.K} (hB1 : B 1 = 1)
  (hcupN : ∀ b, RouteLiftNatural TD C f conj s laws B (datumCup (C.datum f conj) b))
  (hcapN : ∀ b, RouteLiftNatural TD C f conj s laws B (datumCap (C.datum f conj) b))
  (natural : ∀ sh z, RouteLiftNatural TD C f conj s laws B (C.tableCoupon f conj (rotIdx sh z)))
  (hdimT : ∀ a, 0 < (TD.datum f conj).letterDim a)
  (hddT : ∀ a, (TD.datum f conj).letterDim ((TD.datum f conj).dual a) = (TD.datum f conj).letterDim a)
  (hcountT : ∀ a, (TD.datum f conj).readerCount ((TD.datum f conj).dual a) = (TD.datum f conj).readerCount a)

include hI hfT hc hreaders hA hsA hB1 natural hdimT hddT hcountT in
/-- **A typed passage of the left rail is compatible on its diagonal** (Lemmas 14.23 and 14.37): at every right lift, at
a consistent labelling whose four slots read the position of the letter at the input, when the letter is not a rail
letter: its typed read cup does not vanish, its typed rail coupon asks nothing, and its typed read cap reads its input
on its diagonal. -/
theorem exprCompat_typedLeftPass (sh : Bool) (y : Letter) (hy : canonLetter κ.names y ∉ κ.railLetters)
    (ρ : Equiv.Perm V)
    (h : Expr.Untwisted (routeLifted TD f conj s).σ (leftPass (loD C f conj) (T.L.strand sh)
      (rotC C f conj T sh (rotIdx sh) (rotIn sh) (rotOut sh)) (cupLR C f conj) (capLR C f conj) y)) :
    ∀ ℓ (σ : SelWord (TD.datum f conj)),
      σ.letters = (routeLifted TD f conj s).word [loD C f conj (T.L.strand sh, true), loD C f conj y]
        (leftLift (routeLifted TD f conj s).σ [loD C f conj (T.L.strand sh, true), loD C f conj y] ρ) →
      (TD.datum f conj).ConsistentNode laws (LiftedLetters.typedImage I ρ (leftPass (loD C f conj) (T.L.strand sh)
        (rotC C f conj T sh (rotIdx sh) (rotIn sh) (rotOut sh)) (cupLR C f conj) (capLR C f conj) y) h) ℓ →
      (∀ i < 4, (readVals (LiftedLetters.typedImage I ρ (leftPass (loD C f conj) (T.L.strand sh)
        (rotC C f conj T sh (rotIdx sh) (rotIn sh) (rotOut sh)) (cupLR C f conj) (capLR C f conj) y) h) ℓ).getD i 0 =
          (TD.datum f conj).posOf σ 1) →
      ExprCompat laws (typedCouponOut TD f conj hpos) (typedCarries TD f conj H hTC)
        (LiftedLetters.typedImage I ρ (leftPass (loD C f conj) (T.L.strand sh)
          (rotC C f conj T sh (rotIdx sh) (rotIn sh) (rotOut sh)) (cupLR C f conj) (capLR C f conj) y) h) ℓ σ := by
  have hZ : ∀ x ∈ [y], canonLetter κ.names x ∉ κ.railLetters := fun x hx => by
    rw [List.mem_singleton.mp hx]
    exact hy
  refine exprCompat_passShape laws (typedCouponOut TD f conj hpos) (typedCarries TD f conj H hTC)
    (typedCouponOut_letters TD f conj hpos) _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl ?_ ?_ (by exact fun h => h)
    (readCupFacts_typedCupLR H hI hpos hfT hc y hy _ _)
    (passLaw_typedRotC hI hpos readers hreaders rotIn rotOut hA hsA sh _ _ _) ?_ ?_ ?_
  · exact (length_readSlots_typedImage I _ _ _).trans (length_readSlots_letterReadCup (lo := loD C f conj)
      (cupC := fun b => letterCupOf (R := C.datum f conj) (loD C f conj) (loD_dualLetter C f conj) b)
      (fun b => readSlots_letterCupOf _ _ b) y)
  · exact forced_typedImage_of_liftForced I hB1 _ _ _ (liftForced_rotC (fun z => natural sh z) _)
  · exact exprCompat_typedReadCup I (leftLift (routeLifted TD f conj s).σ
        [loD C f conj (T.L.strand sh, true), loD C f conj y] ρ)
      (letterCupOf (R := C.datum f conj) (loD C f conj) (loD_dualLetter C f conj) y)
      (datumCup (C.datum f conj) (loD C f conj y)) _ _ rfl h.1.1
      (routeCupAt TD f conj s (leftLift (routeLifted TD f conj s).σ
        [loD C f conj (T.L.strand sh, true), loD C f conj y] ρ) (C.lo y))
      (by rw [hI]; exact routeTypedCoupon_cup hTC _ (C.lo y))
      (typedCarries_routeCupAt TD f conj H hTC hZ y (List.mem_singleton_self y) _)
      (fun hin hout ℓ hcn heq => TD.readCup_ne_zero hfT hc laws _ _ _ hin hout (hdimT _) (hddT _) (hcountT _) ℓ hcn
        heq)
  · exact exprCompat_typedCastCoupon I _ (C.tableCoupon f conj (rotIdx sh (dualLetter y))) _ _ rfl h.2.1.2.1
  · intro ℓK σ _ _ h0 h1 h01
    exact exprCompat_typedReadCap I _ (capL C f conj y) (datumCap (C.datum f conj) (loD C f conj y)) _ _ rfl rfl h.2.2.2
      ℓK σ h0 h1 h01

include hI hfT hc hreaders hA hsA hB1 natural hdimT hddT hcountT in
/-- **A typed leaf is compatible on its diagonal** (Lemmas 14.23, 14.34 and 14.37): at every right lift, on a word of
letters that are not rail letters, at a consistent labelling whose four slots of every letter `j` read the position of
the letter `j + 1` of the input, passage by passage (`exprCompat_leafStepShape`, `exprCompat_typedLeftPass`), the cap of
the rail asking nothing. -/
theorem exprCompat_typedLeaf (sh : Bool) :
    ∀ (Z : Word) (ρ : Equiv.Perm V)
      (h : Expr.Untwisted (routeLifted TD f conj s).σ (leafFold (loD C f conj) (T.L.strand sh)
        (rotC C f conj T sh (rotIdx sh) (rotIn sh) (rotOut sh)) (cupLR C f conj) (capLR C f conj)
        (capL C f conj (T.L.strand sh, false)) Z)),
      (∀ y ∈ Z, canonLetter κ.names y ∉ κ.railLetters) →
      ∀ ℓ (σ : SelWord (TD.datum f conj)),
        σ.letters = (routeLifted TD f conj s).word
          ([loD C f conj (T.L.strand sh, true)] ++ (Z.map (loD C f conj) ++ [loD C f conj (T.L.strand sh, false)]))
          (leftLift (routeLifted TD f conj s).σ
            ([loD C f conj (T.L.strand sh, true)] ++ (Z.map (loD C f conj) ++ [loD C f conj (T.L.strand sh, false)]))
            ρ) →
        (TD.datum f conj).ConsistentNode laws (LiftedLetters.typedImage I ρ (leafFold (loD C f conj) (T.L.strand sh)
          (rotC C f conj T sh (rotIdx sh) (rotIn sh) (rotOut sh)) (cupLR C f conj) (capLR C f conj)
          (capL C f conj (T.L.strand sh, false)) Z) h) ℓ →
        (∀ j < ((routeLifted TD f conj s).word (Z.map (loD C f conj))
            (leftLift (routeLifted TD f conj s).σ (Z.map (loD C f conj)) ρ)).length, ∀ i < 4,
          (readVals (LiftedLetters.typedImage I ρ (leafFold (loD C f conj) (T.L.strand sh)
            (rotC C f conj T sh (rotIdx sh) (rotIn sh) (rotOut sh)) (cupLR C f conj) (capLR C f conj)
            (capL C f conj (T.L.strand sh, false)) Z) h) ℓ).getD (4 * j + i) 0 = (TD.datum f conj).posOf σ (j + 1)) →
        ExprCompat laws (typedCouponOut TD f conj hpos) (typedCarries TD f conj H hTC)
          (LiftedLetters.typedImage I ρ (leafFold (loD C f conj) (T.L.strand sh)
            (rotC C f conj T sh (rotIdx sh) (rotIn sh) (rotOut sh)) (cupLR C f conj) (capLR C f conj)
            (capL C f conj (T.L.strand sh, false)) Z) h) ℓ σ
  | [], ρ, h, _ => fun ℓ σ _ _ _ =>
      exprCompat_typedCastCoupon I ρ (datumCap (C.datum f conj) (loD C f conj (T.L.strand sh, false))) _ _ rfl h ℓ σ
  | y :: Z, ρ, h, hZ => by
      refine exprCompat_leafStepShape laws (typedCouponOut TD f conj hpos) (typedCarries TD f conj H hTC)
        (typedCouponOut_letters TD f conj hpos) _ _ _ _ rfl rfl rfl ?_
        (exprCompat_typedLeftPass H hI hpos hfT hc readers hreaders rotIn rotOut hA hsA hB1 natural hdimT hddT
          hcountT sh y (hZ y List.mem_cons_self) _ h.1.1)
        (exprCompat_typedLeaf sh Z _ h.2.2 fun b hb => hZ b (List.mem_cons_of_mem y hb))
      exact (length_readSlots_typedImage I _ _ _).trans (length_readSlots_leftPass (lo := loD C f conj)
        (A := T.L.strand sh) (rot := rotC C f conj T sh (rotIdx sh) (rotIn sh) (rotOut sh))
        (cupC := fun b => letterCupOf (R := C.datum f conj) (loD C f conj) (loD_dualLetter C f conj) b)
        (capC := fun b => letterCapOf (R := C.datum f conj) (loD C f conj) (loD_dualLetter C f conj) b)
        (fun b => readSlots_letterCupOf _ _ b) (fun b => readSlots_letterCapOf _ _ b) (fun z => readSlots_rotC z) y)

end TypedLeaf

end SymPlGH.Record.Direct
