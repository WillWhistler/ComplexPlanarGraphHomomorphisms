module

public import SymPlGH.Paper.Section14RecordPlusEntryCrossCode
public import SymPlGH.Even.Direct.Route.RouteTransportGates
public import SymPlGH.Even.Direct.Route.RouteTransportCode

/-!
# The typed crossing coupons of `D⁺` carry the reader of the travelling letter (Lemma 14.51)

In the proof of Lemma 14.51 (Rule 2) the crossings of a wrapping letter with the colour wires of the port are unitary
and respect the numbered parts number by number. At the typed datum of the expansion a crossing of the colour of a side
(or of its dual) from the right with an old letter `y`, `[y, A] → [A, y]`, has at the output `(m, a')` and the input
`(a, i)` the entry `h^y_{i m}(a', a)` of the strand block of the letter (`plusCrossR_matrix_apply`). By the magic laws
of the blocks (self-adjoint blocks, orthogonal blocks in a row, each column a resolution of the identity) its complex
matrix is a coisometry (`plusCrossR_coisometry`). With the code form of the reader square of the travelling letter
(`plusCross_letterCode`) and the naturality for every code (`plusTD_codeNatural_crossR`), the typed crossing coupon
is natural, carries the reader of the travelling letter at every slot from its first input letter to its last output
letter, and has a right inverse at the unit (`plusCrossR_laws`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
open scoped Matrix Kronecker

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
local notation "𝐍" => (routeKeyData X R).names
set_option hygiene false in
local notation "𝐬" => tablePerm D DL DR C X.fixed X.finite
set_option hygiene false in
local notation "𝐕" => ClassVariant D DL DR C
set_option hygiene false in
local notation "𝐟" => rangeSection (routeLetters X).K
set_option hygiene false in
local notation "𝐜" => starRingEnd (routeLetters X).K.K

/-- The dimension of an old letter at every lift of the typed datum is its dimension in the old table. -/
theorem plusTD_dim_old (y : Letter) (hy : y.1 ∈ (routeLetters X).oldLetters) (μ : Equiv.Perm 𝐕) :
    (plusTD X R ex).dim ((plusTD X R ex).lo (typedLetter 𝐬 y μ)) = (routeTable X R).old.dim y.1 :=
  (typedDatum_dim_typedLetter (fun n => 𝐬 (n, false))
    (routeNameSort X) (routeLabelledName X R) (routeNames_pos X R) (routeSort X) (routeResolution X)
    (routeSort_full X) (routeFamily_cross_algebraic X) (routeResolution_algebraic X)
    (routeLabelled_carrier_algebraic X R) (routeLabelled_reader_algebraic X R)
    (routeLabelled_readerDual_algebraic X R)
    (Fintype.card (TypedCoupon 𝐕 (plusCore X R ex).coupons 𝐍))
    (fun c => typedCouponWords 𝐬 (plusCore X R ex).couponWords
      (typedCouponNumbering 𝐕 (plusCore X R ex).coupons 𝐍 c))
    (fun c => typedCouponTable (plusCore X R ex).couponTable
      (typedCouponNumbering 𝐕 (plusCore X R ex).coupons 𝐍 c))
    (plusCore X R ex).table_algebraic (routeActualsAt X) 𝐬
    y (routeNames_old X R _ hy) μ).trans (routeTable_dim_old X R hy)

/-- The colour of a side, or its dual, has `q` coordinates at every lift of the typed datum. -/
theorem plusTD_dim_colourAt (s c : Bool) (μ : Equiv.Perm 𝐕) :
    (plusTD X R ex).dim ((plusTD X R ex).lo (typedLetter 𝐬 (colourAt X R s c) μ)) = q :=
  plusTD_dim_colour X R ex s c μ

/-- **The entries of the complex matrix of a typed crossing from the right** (Section 14.10): at the output `(m, a')`
and the input `(a, i)`, the entry `h^y_{i m}(a', a)` of the strand block of the old letter `y`. -/
theorem plusCrossR_matrix_apply (s c : Bool) (y : Letter) (hy : y.1 ∈ (routeLetters X).oldLetters)
    (h : PlusKey.cross s c true false y ∈ plusKeysAt X R ex) (ρ : Equiv.Perm 𝐕)
    (o : WordIdx (plusTD X R ex).dim [(plusTD X R ex).lo (typedLetter 𝐬 (colourAt X R s c) ((𝐬 y)⁻¹ * ρ)),
      (plusTD X R ex).lo (typedLetter 𝐬 y ((𝐬 y)⁻¹ * ρ))])
    (i : WordIdx (plusTD X R ex).dim [(plusTD X R ex).lo (typedLetter 𝐬 y ((𝐬 y)⁻¹ * ρ)),
      (plusTD X R ex).lo (typedLetter 𝐬 (colourAt X R s c) (𝐬 y * ((𝐬 y)⁻¹ * ρ)))]) :
    (plusTD X R ex).transportMatrix ((plusTypedCouponsOf X R ex).num
        (.inl (plusKeyIdx X R ex (.cross s c true false y) h, ρ)))
      (plusCrossR_in X R ex s c y (routeNames_old X R _ hy) h ρ)
      (plusCrossR_out X R ex s c y (routeNames_old X R _ hy) h ρ) o i =
      (routeLetters X).K.complexEmbedding ((routeTable X R).pass s y i.2.1.val o.1.val o.2.1.val i.1.val) := by
  refine (transportMatrix_apply _ _ _ _ _ _).trans ?_
  rw [plusTD_cross_table, routeTable_pass]
  exact plusCrossR_entry X R ex s c y hy h _ _ _ _

/-- **The complex matrix of a typed crossing from the right is a coisometry** (Lemma 14.51: the crossings are
unitary): the rows of the strand blocks `h^y_{i m}` are orthogonal for different `m` and the column sums over `i` are
the identity (the magic laws of the passage of the strand). -/
theorem plusCrossR_coisometry (s c : Bool) (y : Letter) (hy : y.1 ∈ (routeLetters X).oldLetters)
    (h : PlusKey.cross s c true false y ∈ plusKeysAt X R ex) (ρ : Equiv.Perm 𝐕) :
    (plusTD X R ex).transportMatrix ((plusTypedCouponsOf X R ex).num
        (.inl (plusKeyIdx X R ex (.cross s c true false y) h, ρ)))
      (plusCrossR_in X R ex s c y (routeNames_old X R _ hy) h ρ)
      (plusCrossR_out X R ex s c y (routeNames_old X R _ hy) h ρ) *
    ((plusTD X R ex).transportMatrix ((plusTypedCouponsOf X R ex).num
        (.inl (plusKeyIdx X R ex (.cross s c true false y) h, ρ)))
      (plusCrossR_in X R ex s c y (routeNames_old X R _ hy) h ρ)
      (plusCrossR_out X R ex s c y (routeNames_old X R _ hy) h ρ))ᴴ = 1 := by
  have hold : y.1 ∈ (routeTable X R).oldLetters := hy
  have hM := (routeTable X R).magic s
  have ha := plusTD_dim_old X R ex y hy ((𝐬 y)⁻¹ * ρ)
  have hb := plusTD_dim_colourAt X R ex s c (𝐬 y * ((𝐬 y)⁻¹ * ρ))
  have hd := plusTD_dim_colourAt X R ex s c ((𝐬 y)⁻¹ * ρ)
  ext ⟨m, a', u⟩ ⟨m₂, a₂, u₂⟩
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.conjTranspose_apply, plusCrossR_matrix_apply X R ex s c y hy h ρ, Fintype.sum_prod_type,
    Fintype.sum_unique]
  -- the entry of the product as the image of one sum of the table
  have hstar : ∀ z, star ((routeLetters X).K.complexEmbedding z) = (routeLetters X).K.complexEmbedding (star z) := fun z => ((routeLetters X).star_emb z).symm
  simp only [hstar, ← map_mul]
  have hsa : ∀ (a : Fin ((plusTD X R ex).dim ((plusTD X R ex).lo (typedLetter 𝐬 y ((𝐬 y)⁻¹ * ρ)))))
      (i : Fin ((plusTD X R ex).dim ((plusTD X R ex).lo
        (typedLetter 𝐬 (colourAt X R s c) (𝐬 y * ((𝐬 y)⁻¹ * ρ)))))),
      (routeTable X R).pass s y i.val m.val a'.val a.val * star ((routeTable X R).pass s y i.val m₂.val a₂.val a.val) =
        (routeTable X R).pass s y i.val m.val a'.val a.val * (routeTable X R).pass s y i.val m₂.val a.val a₂.val := fun a i => by
    rw [hM.selfAdjoint y hold]
  simp only [hsa]
  simp only [← map_sum]
  rw [Finset.sum_comm]
  have hm : m.val < q := m.isLt.trans_eq hd
  have hm₂ : m₂.val < q := m₂.isLt.trans_eq hd
  have ha' : a'.val < (routeTable X R).old.dim y.1 := a'.isLt.trans_eq ha
  have ha₂ : a₂.val < (routeTable X R).old.dim y.1 := a₂.isLt.trans_eq ha
  have hrow : ∀ (i : Fin ((plusTD X R ex).dim ((plusTD X R ex).lo
        (typedLetter 𝐬 (colourAt X R s c) (𝐬 y * ((𝐬 y)⁻¹ * ρ)))))),
      ∑ a : Fin ((plusTD X R ex).dim ((plusTD X R ex).lo (typedLetter 𝐬 y ((𝐬 y)⁻¹ * ρ)))),
        (routeTable X R).pass s y i.val m.val a'.val a.val * (routeTable X R).pass s y i.val m₂.val a.val a₂.val =
      if m.val = m₂.val then (routeTable X R).pass s y i.val m.val a'.val a₂.val else 0 := fun i => by
    rw [← hM.rowOrthogonal y hold i.val m.val m₂.val (i.isLt.trans_eq hb) hm hm₂ a'.val a₂.val ha' ha₂]
    exact Fintype.sum_equiv (finCongr ha) _ _ fun a => rfl
  simp only [hrow]
  by_cases hmm : m = m₂
  · subst hmm
    simp only [ite_true]
    have hcol : ∑ i : Fin ((plusTD X R ex).dim ((plusTD X R ex).lo
        (typedLetter 𝐬 (colourAt X R s c) (𝐬 y * ((𝐬 y)⁻¹ * ρ))))), (routeTable X R).pass s y i.val m.val a'.val a₂.val =
        if a'.val = a₂.val then 1 else 0 := by
      rw [← hM.column y hold m.val hm a'.val a₂.val ha' ha₂]
      exact Fintype.sum_equiv (finCongr hb) _ _ fun i => rfl
    rw [hcol]
    by_cases haa : a' = a₂
    · subst haa
      simp [Subsingleton.elim u u₂]
    · have hne : a'.val ≠ a₂.val := fun e' => haa (Fin.ext e')
      have hne' : (m, a', u) ≠ (m, a₂, u₂) := fun e' => haa (congrArg (fun p => p.2.1) e')
      simp only [hne, ite_false, hne', map_zero]
  · have hne : m.val ≠ m₂.val := fun e' => hmm (Fin.ext e')
    have hne' : (m, a', u) ≠ (m₂, a₂, u₂) := fun e' => hmm (congrArg Prod.fst e')
    simp only [hne, ite_false, Finset.sum_const_zero, map_zero, hne']

/-- **The laws of a typed crossing coupon from the right** (Lemma 14.51: the crossings are unitary and respect the
numbered parts number by number; Section 14.10: the name of a letter does not change at a crossing): at every right
lift `ρ`, the typed crossing `[y, A] → [A, y]` of the colour `A` of the side `s`, or of its dual, with an old letter
`y` is natural, carries the reader of `y` at every slot `n` from its first input letter to its last output letter,
and has a right inverse at the unit. -/
theorem plusCrossR_laws (s c : Bool) (y : Letter) (hy : y.1 ∈ (routeLetters X).oldLetters)
    (h : PlusKey.cross s c true false y ∈ plusKeysAt X R ex) (ρ : Equiv.Perm 𝐕) :
    (plusTDatum X R ex).NaturalCoupon (plusTD_laws X R ex)
        ((plusTD X R ex).tableCoupon 𝐟 𝐜 ((plusTypedCouponsOf X R ex).num
          (.inl (plusKeyIdx X R ex (.cross s c true false y) h, ρ)))) ∧
      (∀ n : ℕ, SquareProp (plusTDatum X R ex) (plusTD_laws X R ex) (optPos [some n, none]) (optPos [none, some n])
        _ _ (castTarget (((plusTD X R ex).tableCoupon_output _).trans
            (plusCrossR_out X R ex s c y (routeNames_old X R _ hy) h ρ))
          (castSource (((plusTD X R ex).tableCoupon_input _).trans
            (plusCrossR_in X R ex s c y (routeNames_old X R _ hy) h ρ))
            (SymPlGH.Evaluation.Odd.Record.Expr.coupon ((plusTD X R ex).tableCoupon 𝐟 𝐜
              ((plusTypedCouponsOf X R ex).num (.inl (plusKeyIdx X R ex (.cross s c true false y) h, ρ)))))))) ∧
      RightInvProp (plusTDatum X R ex) (plusTD_laws X R ex) _ _
        (castTarget (((plusTD X R ex).tableCoupon_output _).trans
            (plusCrossR_out X R ex s c y (routeNames_old X R _ hy) h ρ))
          (castSource (((plusTD X R ex).tableCoupon_input _).trans
            (plusCrossR_in X R ex s c y (routeNames_old X R _ hy) h ρ))
            (SymPlGH.Evaluation.Odd.Record.Expr.coupon ((plusTD X R ex).tableCoupon 𝐟 𝐜
              ((plusTypedCouponsOf X R ex).num (.inl (plusKeyIdx X R ex (.cross s c true false y) h, ρ))))))) :=
  (plusTD X R ex).transportCoupon_laws (plusTD_rangeSection X R ex) (routeLetters X).conj_emb (plusTD_laws X R ex)
    _ (plusCrossR_in X R ex s c y (routeNames_old X R _ hy) h ρ)
    (plusCrossR_out X R ex s c y (routeNames_old X R _ hy) h ρ)
    (plusTD_codeNatural_crossR X R ex s c y hy h ρ) (plusCross_letterCode X R ex s c y hy h ρ)
    (plusCrossR_coisometry X R ex s c y hy h ρ)

end SymPlGH.Paper.Section14Record
