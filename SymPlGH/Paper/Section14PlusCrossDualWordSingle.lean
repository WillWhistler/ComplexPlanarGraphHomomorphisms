module

public import SymPlGH.Paper.Section14PlusCrossDualWord
public import SymPlGH.Paper.Section14PlusDiscRuleShapesC2CrossLeavesWordCap

/-! # Plain values of the genuine cup and cap of a singleton word -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs

open Matrix SymPlGH.Evaluation.Odd.Record RecordDatum SymPlGH.Record.Direct SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

section Generic

variable {L : ExactFieldPresentation} {R : RecordDatum L}

private theorem plain_cast_coupon (k : Fin R.signature.coupons) {u v u' v' : List (Fin R.letters)}
    (hi : R.signature.input k = u) (ho : R.signature.output k = v)
    (hi' : R.signature.input k = u') (ho' : R.signature.output k = v')
    (M : Matrix (WordIdx R.letterDim v') (WordIdx R.letterDim u') L.K)
    (hm : HEq (R.signatureMat k) M) (hp : PassesReference (R := R) u' v' M) :
    Expr.PlainPass R (castTarget ho (castSource hi (Expr.coupon k))) ∧
    HEq (Expr.value R.letterDim R.signatureMat (castTarget ho (castSource hi (Expr.coupon k)))) M := by
  subst hi ho hi' ho'
  obtain rfl := eq_of_heq hm
  exact ⟨hp, HEq.rfl⟩

private theorem plain_cap_pad {a b : Fin R.letters} (E : OExpr R.signature [a,b] []) :
    Expr.value R.letterDim R.signatureMat
      (Expr.comp (Expr.tensor (Expr.tensor (Expr.id []) E) (Expr.id [])) (Expr.id [])) =
    Expr.value R.letterDim R.signatureMat E := by
  simp only [Expr.value, Matrix.one_mul]
  ext ⟨⟩ ⟨x,y,⟨⟩⟩
  simp [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, appendEquiv]

end Generic

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e names dimOf) {L : ExactFieldPresentation} {f : ℂ → L.K} {conj : L.K →+* L.K}

set_option quotPrecheck false

local notation "𝐑" => C.datum f conj
local notation "𝐜𝐮𝐩" => letterCupOf (R := 𝐑) C.lo (C.lo_dual_datum (f := f) (conj := conj))
local notation "𝐜𝐚𝐩" => letterCapOf (R := 𝐑) C.lo (C.lo_dual_datum (f := f) (conj := conj))

/-- A singleton word cup passes the reference and has the genuine cup as its plain value. -/
theorem plainValue_wordCup_single_heq (laws : (𝐑).Laws) (t : Letter) :
    Expr.PlainPass 𝐑 (wordCup C.lo 𝐜𝐮𝐩 [t]) ∧
    HEq (Expr.value (𝐑).letterDim (𝐑).signatureMat (wordCup C.lo 𝐜𝐮𝐩 [t]))
      (letterCupMat 𝐑 (C.lo t)) := by
  let Φ : ∀ u v : List (Fin (𝐑).letters), OExpr (𝐑).signature u v → Prop :=
    fun _ _ E => Expr.PlainPass 𝐑 E ∧
      HEq (Expr.value (𝐑).letterDim (𝐑).signatureMat E) (letterCupMat 𝐑 (C.lo t))
  refine transfer_sigma Φ (sigma_wordCup_single (R := 𝐑) C.lo (C.lo_dual_datum (f := f) (conj := conj)) t).symm ?_
  have h : Φ _ _ (𝐜𝐮𝐩 t) := by
    unfold letterCupOf
    exact plain_cast_coupon (R := 𝐑) _ _ _ (SymPlGH.Record.Direct.datumCup_input 𝐑 (C.lo t))
      (SymPlGH.Record.Direct.datumCup_output 𝐑 (C.lo t)) (letterCupMat 𝐑 (C.lo t))
      (RecordDatum.heq_signatureMat_datumCup _) (fun p q => laws.cup_natural _ p q)
  refine ⟨⟨h.1, ⟨⟨trivial, trivial⟩, trivial⟩⟩, ?_⟩
  simp only [Expr.value, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv, Matrix.one_mul]
  exact h.2

/-- A singleton word cap passes the reference and has the genuine cap as its plain value. -/
theorem plainValue_wordCap_single_heq (laws : (𝐑).Laws) (t : Letter) :
    Expr.PlainPass 𝐑 (wordCap C.lo 𝐜𝐚𝐩 [t]) ∧
    HEq (Expr.value (𝐑).letterDim (𝐑).signatureMat (wordCap C.lo 𝐜𝐚𝐩 [t]))
      (letterCapMat 𝐑 (C.lo t)) := by
  let Φ : ∀ u v : List (Fin (𝐑).letters), OExpr (𝐑).signature u v → Prop :=
    fun _ _ E => Expr.PlainPass 𝐑 E ∧
      HEq (Expr.value (𝐑).letterDim (𝐑).signatureMat E) (letterCapMat 𝐑 (C.lo t))
  refine transfer_sigma Φ (sigma_wordCap_single (R := 𝐑) C.lo (C.lo_dual_datum (f := f) (conj := conj)) t).symm ?_
  have h : Φ _ _ (𝐜𝐚𝐩 t) := by
    unfold letterCapOf
    exact plain_cast_coupon (R := 𝐑) _ _ _ (SymPlGH.Record.Direct.datumCap_input 𝐑 (C.lo t))
      (SymPlGH.Record.Direct.datumCap_output 𝐑 (C.lo t)) (letterCapMat 𝐑 (C.lo t))
      (RecordDatum.heq_signatureMat_datumCap _) (fun p q => laws.cap_natural _ p q)
  exact ⟨⟨⟨⟨trivial, h.1⟩, trivial⟩, trivial⟩, (heq_of_eq (plain_cap_pad (𝐜𝐚𝐩 t))).trans h.2⟩


end SymPlGH.Paper.StepsDiscs
