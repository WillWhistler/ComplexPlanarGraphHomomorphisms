module

public import SymPlGH.Paper.Section14RecordPlusDatumData
public import SymPlGH.Paper.Section14PlusExpCoords

/-!
# The arity of crossings and transports in the expanded table (Lemma 14.36)

A new letter adds an identity, a coupon, another identity, two tensor nodes and
one composite node. Both kinds of entry finish with the same bounded read.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.Paper.Section14Record SymPlGH.Evaluation.Odd.Record

section Transport

variable {n : ℕ} {S : CouponSignature n} (lo : Letter → Fin n) (cl : ℕ → Fin n) (tr : Letter → ℕ → ℕ)
  (tp : Letter → ℕ → Fin S.coupons)
  (tin : ∀ x M, S.input (tp x M) = [lo x, cl M]) (tout : ∀ x M, S.output (tp x M) = [cl (tr x M), lo x])

theorem coAr_transportFold (Y : Word) (M : ℕ) :
    Expr.arity (transportFold lo cl tr tp tin tout Y M) = 6 * Y.length + 1 := by
  induction Y with
  | nil => rfl
  | cons x Y ih =>
    simp only [transportFold, Expr.arity, transportLeaf_eq, SymPlGH.Record.Direct.arity_castTarget,
      arity_castSource, ih, List.length_cons]
    omega

theorem coAr_transportRead (Y : Word) (M : ℕ) :
    Expr.arity (transportRead lo cl tr tp tin tout Y M) = 6 * Y.length + 8 := by
  simp only [transportRead, boundedRead, Expr.arity, coAr_transportFold]
  omega

theorem coAr_transportTableAt (old : List ℕ) (rail : Letter → Bool)
    (hin : ∀ x M, S.input (tp x M) = [lo x, lo (M, false)])
    (hout : ∀ x M, S.output (tp x M) = [lo (tr x M, false), lo x])
    {u v : Word} {e : OExpr S (u.map lo) (v.map lo)}
    (he : transportTableAt lo tr old rail tp hin hout u v = some e) :
    Expr.arity e = 6 * (u.length - 1) + 8 := by
  unfold transportTableAt at he
  split_ifs at he with ht
  cases he
  rw [SymPlGH.Record.Direct.arity_castTarget, arity_castSource, coAr_transportRead]
  have hl := congrArg List.length ht.choose_spec.1.1
  simp only [List.length_append, List.length_singleton] at hl
  omega

end Transport


open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)



open SymPlGH.Evaluation.Odd.Record (Expr)

theorem coAr_crossOneR (s c inv : Bool) (y : Letter)
    {e : OExpr (plusRD X R ex).signature [plusLo X R ex y, plusLo X R ex (colourAt X R s c)]
      [plusLo X R ex (colourAt X R s c), plusLo X R ex y]}
    (he : crossOneR X R ex s c inv y = some e) : Expr.arity e = 1 := by
  unfold crossOneR at he
  split_ifs at he
  cases he
  simp only [keyExpr, arity_castSource, SymPlGH.Record.Direct.arity_castTarget, Expr.arity]

theorem coAr_crossWordR (s c inv : Bool) (Y : Word)
    {e : OExpr (plusRD X R ex).signature ((Y ++ [colourAt X R s c]).map (plusLo X R ex))
      ((colourAt X R s c :: Y).map (plusLo X R ex))}
    (he : crossWordR X R ex s c inv Y = some e) : Expr.arity e = 6 * Y.length + 1 := by
  induction Y with
  | nil =>
    rw [crossWordR] at he
    cases he
    rw [arity_castSource]
    rfl
  | cons y Y ih =>
    rw [crossWordR] at he
    obtain ⟨e₁,h₁,h⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨e₂,h₂,rfl⟩ := Option.map_eq_some_iff.mp h
    have ha := coAr_crossOneR X R ex s c inv y h₁
    have hb := ih h₂
    simp only [arity_castSource, SymPlGH.Record.Direct.arity_castTarget, Expr.arity, ha, hb, List.length_cons]
    omega

theorem coAr_crossReadR (s : Bool) (Y : Word)
    {e : OExpr (plusRD X R ex).signature ((Y ++ [colourAt X R s false]).map (plusLo X R ex))
      ((colourAt X R s false :: Y).map (plusLo X R ex))}
    (he : crossReadR X R ex s Y = some e) : Expr.arity e = 6 * Y.length + 8 := by
  unfold crossReadR at he
  obtain ⟨e',he',rfl⟩ := Option.map_eq_some_iff.mp he
  simp only [Expr.arity, boundedRead, coAr_crossWordR X R ex s false false Y he']
  omega

/-- Each successful table expansion has the same arity for a given length of source. -/
theorem coAr_table (l : ℕ) (u v : Word)
    {e : OExpr (plusRD X R ex).signature (u.map (plusLo X R ex)) (v.map (plusLo X R ex))}
    (he : plusTableT X R ex l u v = some e) : Expr.arity e = 6 * (u.length - 1) + 8 := by
  rcases (plusTableT_cases X R ex he).2 with hc | ⟨_,ht⟩
  · obtain ⟨s,Y,rfl,rfl,-,e',h',heq⟩ := crossTable_shape X R ex hc
    rw [eq_of_heq heq, coAr_crossReadR X R ex s Y h']
    simp
  · exact coAr_transportTableAt (plusLo X R ex) (routeTr (routeKeyData X R)) (plusTrCoupon X R ex)
      (routeTable X R).oldLetters ((routeKeyData X R).transportRail (fun _ => false))
      (plusTrCoupon_input X R ex) (plusTrCoupon_output X R ex) ht

theorem coAr_plus_table (l : ℕ) (u v : Word) {e}
    (he : (plusX X R ex).table l u v = some e) : Expr.arity e = 6 * (u.length - 1) + 8 :=
  coAr_table X R ex l u v he


end SymPlGH.Paper.Section14Composite
