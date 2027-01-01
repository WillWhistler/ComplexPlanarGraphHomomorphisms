module

public import SymPlGH.Paper.Section14PlusCrossDualBent
public import SymPlGH.Paper.Section14PlusDiscRuleShapesC2CrossLeavesReadCross
public import SymPlGH.Paper.Section14PlusDiscRuleShapesC2CrossLeavesWordCap

/-!
# The typed pieces of the dual colour passing a letter at `D⁺` (Lemma 14.51)

In the proof of Lemma 14.51 (Rule 2) the crossings of a wrapping letter with the colour wires of the port are unitary
and respect the numbered parts number by number. The dual colour passing the letter is the colour passing it from its
right bent along the genuine cup and cap of the colour; an unread cup has no right inverse, so the bent crossing is
taken as a whole. At the typed datum of `D⁺` its pieces are plain:

* `EvenDatumCore.transportCoupon_plain`: a natural transport coupon has the value `1 ⊗ B` at the unit, and `1 ⊗ B`
  carries the reader of the travelling letter;
* `plusCrossR_matL_apply`, `plusCrossR_bentLaw`: the matrix `B` of a typed crossing from the right has the entries
  `h^y_{i m}` of the strand block, and it is a coisometry with its colour legs exchanged (the blocks at one output
  colour
  are orthogonal projections, and each row of blocks is a resolution of the identity);
* `plusTypedCross_unitOf_heq`: the typed crossing of the colour with one letter has the value `1 ⊗ B`;
* `idOnly_typedImage`: the typed image of an expression of identities is one.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.StepsDiscs
open scoped Kronecker

section DropAll

variable {n : ℕ} {S : CouponSignature n}

/-- A cast of the two words keeps an expression of identities. -/
theorem idOnly_castExpr {u v u' v' : List (Fin n)} (hu : u = u') (hv : v = v') (e : Expr S u v)
    (he : Expr.IdOnly e) : Expr.IdOnly (Bend.castExpr hu hv e) := by
  subst hu hv; exact he

end DropAll

section TypedIdOnly

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K} (I : T.CouponImage mat)

/-- **The typed image of an expression of identities is an expression of identities.** -/
theorem idOnly_typedImage : ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (h : Expr.Untwisted T.σ e),
    Expr.IdOnly e → Expr.IdOnly (LiftedLetters.typedImage I ρ e h)
  | _, _, _, .coupon _, _, he => he.elim
  | _, _, _, .id _, _, _ => trivial
  | _, _, _, .read _, _, he => he.elim
  | ρ, _, _, .comp f g, h, he => ⟨idOnly_typedImage ρ f h.1 he.1, idOnly_typedImage ρ g h.2 he.2⟩
  | ρ, _, _, .tensor (v' := v') f g, h, he =>
      idOnly_castExpr _ _ _ ⟨idOnly_typedImage (leftLift T.σ v' ρ) f h.1 he.1, idOnly_typedImage ρ g h.2 he.2⟩

end TypedIdOnly

end SymPlGH.Paper.Section14Record

namespace SymPlGH.Paper.StepsDiscs

open Matrix SymPlGH.Evaluation.Odd.Record RecordDatum SymPlGH.Record.Direct
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

section IdPair

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- The identities of two letters followed by a map beside the empty identity. -/
abbrev idPairThen {n : ℕ} {S : CouponSignature n} {a b c d : Fin n} (Cc : OExpr S [a, b] [c, d]) :
    OExpr S ([a] ++ [b]) ([c, d] ++ []) :=
  SymPlGH.Evaluation.Odd.Record.Expr.comp
    (SymPlGH.Evaluation.Odd.Record.Expr.tensor (SymPlGH.Evaluation.Odd.Record.Expr.id (S := S) [a])
      (SymPlGH.Evaluation.Odd.Record.Expr.id [b]))
    (SymPlGH.Evaluation.Odd.Record.Expr.tensor (u' := []) (v' := []) Cc (SymPlGH.Evaluation.Odd.Record.Expr.id []))

/-- **The identities of two letters followed by a map beside the empty identity** have the value of the map. -/
theorem unitOf_idPair_comp_tensorNil {a b c d : Fin R.letters} (Cc : OExpr R.signature [a, b] [c, d])
    (M : Matrix (R.Reg × WordIdx R.letterDim [c, d]) (R.Reg × WordIdx R.letterDim [a, b]) L.K)
    (hC : ∀ ℓ, R.ConsistentNode laws Cc ℓ → R.unitOf laws Cc ℓ = M)
    (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels R.Perms R.readerCount
      (idPairThen Cc))
    (hc : R.ConsistentNode laws
      (idPairThen Cc) ℓ) :
    R.unitOf laws
      (idPairThen Cc) ℓ =
      M := by
  rw [R.unitOf_comp laws _ _ ℓ hc, unitOf_id_pair laws a b _ hc.1, Matrix.mul_one,
    R.unitOf_tensor_id_right laws Cc [] ℓ.2.2 hc.2.1, firstOnR_nil_pair, hC _ hc.2.1.1]


end IdPair

end SymPlGH.Paper.StepsDiscs

namespace SymPlGH.Record.Direct.EvenDatumCore

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Record.Direct
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ}
  {C : EvenDatumCore K' e names dimOf} {L : ExactFieldPresentation} {f : ℂ → L.K} {conj : L.K →+* L.K}

/-- The matrix of a transport coupon read in `L`, on the words of the datum. -/
def transportMatL (f : ℂ → L.K) (conj : L.K →+* L.K) (k : Fin C.coupons) {a b d : Fin (2 * names.length)}
    (hin : (C.couponWords k).1.map C.lo = [a, b]) (hout : (C.couponWords k).2.map C.lo = [d, a]) :
    Matrix (WordIdx (C.datum f conj).letterDim [d, a]) (WordIdx (C.datum f conj).letterDim [a, b]) L.K :=
  (C.transportMatrix k hin hout).map f

/-- **A natural transport coupon is plain** (Lemma 13.19): retyped along its words `a b → d a`, its value at every
consistent label is `1 ⊗ B` for the matrix `B` of the coupon read in `L`, whose complex matrix is the transport matrix,
and `1 ⊗ B` carries the reader of the travelling letter at every slot when the transport matrix has the code form of
the reader square. -/
theorem transportCoupon_plain (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
    (hc : ∀ x, L.complexEmbedding (conj x) = starRingEnd ℂ (L.complexEmbedding x))
    (laws : (C.datum f conj).Laws) (k : Fin C.coupons) {a b d : Fin (2 * names.length)}
    (hin : (C.couponWords k).1.map C.lo = [a, b]) (hout : (C.couponWords k).2.map C.lo = [d, a])
    (nat : C.CodeNatural k) (hL : C.LetterCode a b d (C.transportMatrix k hin hout)) :
    (∀ (hin₂ : (C.datum f conj).signature.input (C.tableCoupon f conj k) = [a, b])
        (hout₂ : (C.datum f conj).signature.output (C.tableCoupon f conj k) = [d, a]) ℓ,
      (C.datum f conj).ConsistentNode laws
        (castTarget hout₂ (castSource hin₂ (SymPlGH.Evaluation.Odd.Record.Expr.coupon (C.tableCoupon f conj k)))) ℓ →
      (C.datum f conj).unitOf laws
        (castTarget hout₂ (castSource hin₂ (SymPlGH.Evaluation.Odd.Record.Expr.coupon (C.tableCoupon f conj k)))) ℓ =
        (1 : Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K) ⊗ₖ transportMatL f conj k hin hout) ∧
      (∀ n : ℕ, ((1 : Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K) ⊗ₖ transportMatL f conj k hin hout) *
          (C.datum f conj).selAtO laws [a, b] (optPos [some n, none]) =
        (C.datum f conj).selAtO laws [d, a] (optPos [none, some n]) *
          ((1 : Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K) ⊗ₖ transportMatL f conj k hin hout)) ∧
      (transportMatL f conj k hin hout).map L.complexEmbedding = C.transportMatrix k hin hout := by
  set BC := C.transportMatrix k hin hout with hBC
  have hBCh : HEq (C.couponMatrixC k) BC := C.transportMatrix_heq k hin hout
  set B : Matrix (WordIdx (C.datum f conj).letterDim [d, a]) (WordIdx (C.datum f conj).letterDim [a, b]) L.K :=
    transportMatL f conj k hin hout with hB
  have hk : (C.tableCoupon f conj k).val < (C.datum f conj).coupons := k.2
  have hmat : HEq ((C.datum f conj).signatureMat (C.tableCoupon f conj k)) B :=
    ((C.datum f conj).signatureMat_heq_coupon _ hk).trans
      (heq_map_of_heq (dim := C.dim) f hin hout (C.couponMatrixC k) BC hBCh)
  have hpass : PassesReference (R := C.datum f conj) [a, b] [d, a] B :=
    passesReference_of_heq (R := C.datum f conj) hin hout ((C.datum f conj).coupon k) B
      (heq_map_of_heq (dim := C.dim) f hin hout (C.couponMatrixC k) BC hBCh)
      (C.passesReference_tableCoupon hf k nat)
  have hBmap : B.map L.complexEmbedding = BC := by
    ext o i
    obtain ⟨o', i', e'⟩ := entries_of_heq hin hout (C.couponMatrixC k) BC hBCh o i
    change L.complexEmbedding (f (BC o i)) = BC o i
    rw [e']
    exact hf _ (C.complexData.coupon_mem k o' i')
  refine ⟨fun hin₂ hout₂ ℓ hcn => unitOf_castCoupon_of_passes laws _ hin₂ hout₂ B hmat hpass ℓ hcn, fun n => ?_, hBmap⟩
  exact selAtO_square_of_letterSquare (laws := laws) _
    (letterSquare_datum hf hc laws a b d B (by rw [hBmap]; exact hL)) n

/-- The matrix of a transport coupon read in `L` is its signature matrix. -/
theorem transportMatL_heq (k : Fin C.coupons) {a b d : Fin (2 * names.length)}
    (hin : (C.couponWords k).1.map C.lo = [a, b]) (hout : (C.couponWords k).2.map C.lo = [d, a]) :
    HEq ((C.datum f conj).signatureMat (C.tableCoupon f conj k)) (transportMatL f conj k hin hout) :=
  ((C.datum f conj).signatureMat_heq_coupon _ k.2).trans
    (heq_map_of_heq (dim := C.dim) f hin hout (C.couponMatrixC k) _ (C.transportMatrix_heq k hin hout))

/-- The matrix of a natural transport coupon read in `L` passes the reference. -/
theorem transportMatL_passes (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z) (k : Fin C.coupons)
    {a b d : Fin (2 * names.length)}
    (hin : (C.couponWords k).1.map C.lo = [a, b]) (hout : (C.couponWords k).2.map C.lo = [d, a])
    (nat : C.CodeNatural k) : PassesReference (R := C.datum f conj) [a, b] [d, a] (transportMatL f conj k hin hout) :=
  passesReference_of_heq (R := C.datum f conj) hin hout ((C.datum f conj).coupon k) _
    (heq_map_of_heq (dim := C.dim) f hin hout (C.couponMatrixC k) _ (C.transportMatrix_heq k hin hout))
    (C.passesReference_tableCoupon hf k nat)

end SymPlGH.Record.Direct.EvenDatumCore

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.StepsDiscs
open scoped Kronecker

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)

set_option quotPrecheck false
set_option hygiene false

/-- The permutations of the letters of the table. -/
local notation "𝐬" => tablePerm D DL DR C X.fixed X.finite
/-- The range section of the field of the route. -/
local notation "𝐟" => rangeSection (routeLetters X).K
/-- The conjugation of the field of the route. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K

/-- **The matrix of a typed crossing from the right, read in the field of the route** (Section 14.10): at the output
`(m, a')` and the input `(a, i)`, the entry `h^y_{i m}(a', a)` of the strand block of the old letter `y`. -/
theorem plusCrossR_matL_apply (s c : Bool) (y : Letter) (hy : y.1 ∈ (routeLetters X).oldLetters)
    (h : PlusKey.cross s c true false y ∈ plusKeysAt X R ex) (ρ : Equiv.Perm (ClassVariant D DL DR C))
    (o : WordIdx (plusTD X R ex).dim [(plusTD X R ex).lo (typedLetter 𝐬 (colourAt X R s c) ((𝐬 y)⁻¹ * ρ)),
      (plusTD X R ex).lo (typedLetter 𝐬 y ((𝐬 y)⁻¹ * ρ))])
    (i : WordIdx (plusTD X R ex).dim [(plusTD X R ex).lo (typedLetter 𝐬 y ((𝐬 y)⁻¹ * ρ)),
      (plusTD X R ex).lo (typedLetter 𝐬 (colourAt X R s c) (𝐬 y * ((𝐬 y)⁻¹ * ρ)))]) :
    EvenDatumCore.transportMatL 𝐟 𝐜 ((plusTypedCouponsOf X R ex).num
        (.inl (plusKeyIdx X R ex (.cross s c true false y) h, ρ)))
      (plusCrossR_in X R ex s c y (routeNames_old X R _ hy) h ρ)
      (plusCrossR_out X R ex s c y (routeNames_old X R _ hy) h ρ) o i =
      (routeTable X R).pass s y i.2.1.val o.1.val o.2.1.val i.1.val := by
  apply (routeLetters X).K.complexEmbedding.injective
  have h3 := (EvenDatumCore.transportCoupon_plain (plusTD_rangeSection X R ex) (routeLetters X).conj_emb
    (plusTD_laws X R ex) _ (plusCrossR_in X R ex s c y (routeNames_old X R _ hy) h ρ)
    (plusCrossR_out X R ex s c y (routeNames_old X R _ hy) h ρ) (plusTD_codeNatural_crossR X R ex s c y hy h ρ)
    (plusCross_letterCode X R ex s c y hy h ρ)).2.2
  have h4 := congrFun (congrFun h3 o) i
  rw [← plusCrossR_matrix_apply X R ex s c y hy h ρ o i]
  exact h4

set_option maxHeartbeats 1000000 in
/-- **The typed crossing from the right is a coisometry with its colour legs exchanged** (Lemma 14.51: the crossings
are unitary): for a fixed input colour, the entries over the output colour and the input letter are orthonormal (the
blocks of the strand at one output colour are orthogonal projections and each row is a resolution of the identity). -/
theorem plusCrossR_bentLaw (s c : Bool) (y : Letter) (hy : y.1 ∈ (routeLetters X).oldLetters)
    (h : PlusKey.cross s c true false y ∈ plusKeysAt X R ex) (ρ : Equiv.Perm (ClassVariant D DL DR C))
    (o o₂ : Fin ((plusTD X R ex).dim ((plusTD X R ex).lo
      (typedLetter 𝐬 (colourAt X R s c) (𝐬 y * ((𝐬 y)⁻¹ * ρ))))))
    (a' a₂ : Fin ((plusTD X R ex).dim ((plusTD X R ex).lo (typedLetter 𝐬 y ((𝐬 y)⁻¹ * ρ))))) :
    ∑ m : Fin ((plusTD X R ex).dim ((plusTD X R ex).lo (typedLetter 𝐬 (colourAt X R s c) ((𝐬 y)⁻¹ * ρ)))),
      ∑ a : Fin ((plusTD X R ex).dim ((plusTD X R ex).lo (typedLetter 𝐬 y ((𝐬 y)⁻¹ * ρ)))),
        EvenDatumCore.transportMatL 𝐟 𝐜 ((plusTypedCouponsOf X R ex).num
            (.inl (plusKeyIdx X R ex (.cross s c true false y) h, ρ)))
          (plusCrossR_in X R ex s c y (routeNames_old X R _ hy) h ρ)
          (plusCrossR_out X R ex s c y (routeNames_old X R _ hy) h ρ) (m, (a', ())) (a, (o, ())) *
        𝐜 (EvenDatumCore.transportMatL 𝐟 𝐜 ((plusTypedCouponsOf X R ex).num
            (.inl (plusKeyIdx X R ex (.cross s c true false y) h, ρ)))
          (plusCrossR_in X R ex s c y (routeNames_old X R _ hy) h ρ)
          (plusCrossR_out X R ex s c y (routeNames_old X R _ hy) h ρ) (m, (a₂, ())) (a, (o₂, ()))) =
      if o = o₂ ∧ a' = a₂ then 1 else 0 := by
  have hold : y.1 ∈ (routeTable X R).oldLetters := hy
  have hM := (routeTable X R).magic s
  have ha := plusTD_dim_old X R ex y hy ((𝐬 y)⁻¹ * ρ)
  have hb := plusTD_dim_colourAt X R ex s c (𝐬 y * ((𝐬 y)⁻¹ * ρ))
  have hd := plusTD_dim_colourAt X R ex s c ((𝐬 y)⁻¹ * ρ)
  refine (Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun a _ =>
    congrArg₂ (· * ·) (plusCrossR_matL_apply X R ex s c y hy h ρ (m, (a', ())) (a, (o, ())))
      (congrArg 𝐜 (plusCrossR_matL_apply X R ex s c y hy h ρ (m, (a₂, ())) (a, (o₂, ()))))).trans ?_
  have hsa : ∀ (m : Fin ((plusTD X R ex).dim ((plusTD X R ex).lo (typedLetter 𝐬 (colourAt X R s c) ((𝐬 y)⁻¹ * ρ)))))
      (a : Fin ((plusTD X R ex).dim ((plusTD X R ex).lo (typedLetter 𝐬 y ((𝐬 y)⁻¹ * ρ))))),
      𝐜 ((routeTable X R).pass s y o₂.val m.val a₂.val a.val) =
        (routeTable X R).pass s y o₂.val m.val a.val a₂.val := fun m a => hM.selfAdjoint y hold _ _ _ _
  simp only [hsa]
  have ho : o.val < q := o.isLt.trans_eq hb
  have ho₂ : o₂.val < q := o₂.isLt.trans_eq hb
  have ha' : a'.val < (routeTable X R).old.dim y.1 := a'.isLt.trans_eq ha
  have ha₂ : a₂.val < (routeTable X R).old.dim y.1 := a₂.isLt.trans_eq ha
  have hcol : ∀ m : Fin ((plusTD X R ex).dim ((plusTD X R ex).lo (typedLetter 𝐬 (colourAt X R s c) ((𝐬 y)⁻¹ * ρ)))),
      ∑ a : Fin ((plusTD X R ex).dim ((plusTD X R ex).lo (typedLetter 𝐬 y ((𝐬 y)⁻¹ * ρ)))),
        (routeTable X R).pass s y o.val m.val a'.val a.val * (routeTable X R).pass s y o₂.val m.val a.val a₂.val =
      if o.val = o₂.val then (routeTable X R).pass s y o.val m.val a'.val a₂.val else 0 := fun m => by
    have hm : m.val < q := m.isLt.trans_eq hd
    by_cases hoo : o.val = o₂.val
    · rw [ite_eq_left hoo, ← hoo, ← hM.idempotent y hold o.val m.val ho hm a'.val a₂.val ha' ha₂]
      exact Fintype.sum_equiv (finCongr ha) _ _ fun a => rfl
    · rw [ite_eq_right hoo, ← hM.orthogonal y hold o.val o₂.val m.val ho ho₂ hm hoo a'.val a₂.val ha' ha₂]
      exact Fintype.sum_equiv (finCongr ha) _ _ fun a => rfl
  simp only [hcol]
  by_cases hoo : o = o₂
  · subst hoo
    simp only [ite_true, true_and]
    rw [show (if a' = a₂ then (1 : (routeLetters X).K.K) else 0) = if a'.val = a₂.val then 1 else 0 by
      simp only [Fin.val_inj]]
    have hs : ∑ m : Fin ((plusTD X R ex).dim ((plusTD X R ex).lo
          (typedLetter 𝐬 (colourAt X R s c) ((𝐬 y)⁻¹ * ρ)))), (routeTable X R).pass s y o.val m.val a'.val a₂.val =
        ∑ i : Fin q, (routeTable X R).pass s y o.val i.val a'.val a₂.val :=
      Fintype.sum_equiv (finCongr hd) (fun m => (routeTable X R).pass s y o.val m.val a'.val a₂.val)
        (fun i => (routeTable X R).pass s y o.val i.val a'.val a₂.val) fun m => rfl
    rw [hs]
    exact hM.row y hold o.val ho a'.val a₂.val ha' ha₂
  · have hne : o.val ≠ o₂.val := fun e' => hoo (Fin.ext e')
    simp only [hne, ite_false, Finset.sum_const_zero, hoo, false_and]


/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)

set_option linter.constructorNameAsVariable false in
set_option maxHeartbeats 1000000 in
/-- **The value of the typed crossing of a colour with one letter is plain** (Lemma 14.51): at every consistent label,
the typed crossing `crossWordR` of the colour of a side with an old letter `y`, read at a right lift `κ`, has the value
`1 ⊗ B` at the unit, `B` the matrix of the typed crossing coupon at the lift `κ`. -/
theorem plusTypedCross_unitOf_heq (s : Bool) (y : Letter) (hy : y.1 ∈ (routeLetters X).oldLetters)
    (hmem : PlusKey.cross s false true false y ∈ plusKeysAt X R ex)
    {ew : OExpr (plusRD X R ex).signature (([y] ++ [colourAt X R s false]).map (plusLo X R ex))
      ((colourAt X R s false :: [y]).map (plusLo X R ex))}
    (hew : crossWordR X R ex s false false [y] = some ew) (κ : Equiv.Perm (ClassVariant D DL DR C))
    (hu : Expr.Untwisted (𝐓𝐋𝐔).σ ew)
    (ℓ : Expr.Labels (plusTDatum X R ex).Perms (plusTDatum X R ex).readerCount
      (LiftedLetters.typedImage (plusTypedImage X R ex) κ ew hu))
    (hc : (plusTDatum X R ex).ConsistentNode (plusTD_laws X R ex)
      (LiftedLetters.typedImage (plusTypedImage X R ex) κ ew hu) ℓ) :
    HEq ((plusTDatum X R ex).unitOf (plusTD_laws X R ex) (LiftedLetters.typedImage (plusTypedImage X R ex) κ ew hu) ℓ)
      ((1 : Matrix (plusTDatum X R ex).Reg (plusTDatum X R ex).Reg (routeLetters X).K.K) ⊗ₖ
        EvenDatumCore.transportMatL 𝐟 𝐜 ((plusTypedCouponsOf X R ex).num
          (.inl (plusKeyIdx X R ex (.cross s false true false y) hmem, leftLift (𝐓𝐋𝐔).σ [] κ)))
        (plusCrossR_in X R ex s false y (routeNames_old X R _ hy) hmem (leftLift (𝐓𝐋𝐔).σ [] κ))
        (plusCrossR_out X R ex s false y (routeNames_old X R _ hy) hmem (leftLift (𝐓𝐋𝐔).σ [] κ))) := by
  have hyn : y.1 ∈ (routeKeyData X R).names := routeNames_old X R _ hy
  have hAn : (colourAt X R s false).1 ∈ (routeKeyData X R).names := (routeStrand_names X R s).1
  simp only [crossWordR, crossOneR, dite_eq_left_of_eq_true (eq_true hmem), Option.bind_some, Option.map_some,
    Option.some.injEq] at hew
  subst hew
  have hσA : (𝐓𝐋𝐔).σ (plusLo X R ex (colourAt X R s false)) = 1 := plusX_σ_strand X R ex s _ rfl
  have hσy := plusX_σ_mem X R ex y hyn
  have hout₂ := ((plusTD X R ex).tableCoupon_output (f := 𝐟) (conj := 𝐜) ((plusTypedCouponsOf X R ex).num
          (.inl (plusKeyIdx X R ex (.cross s false true false y) hmem, leftLift (𝐓𝐋𝐔).σ [] κ)))).trans
      (plusCrossR_out X R ex s false y hyn hmem (leftLift (𝐓𝐋𝐔).σ [] κ))
  have hin₂ := ((plusTD X R ex).tableCoupon_input (f := 𝐟) (conj := 𝐜) ((plusTypedCouponsOf X R ex).num
          (.inl (plusKeyIdx X R ex (.cross s false true false y) hmem, leftLift (𝐓𝐋𝐔).σ [] κ)))).trans
      (plusCrossR_in X R ex s false y hyn hmem (leftLift (𝐓𝐋𝐔).σ [] κ))
  have hsig : (⟨_, _, LiftedLetters.typedImage (plusTypedImage X R ex) κ _ hu⟩ :
      Σ u v, OExpr (plusTDatum X R ex).signature u v) =
      ⟨_, _, Expr.comp (Expr.tensor
          (Expr.id [(plusTD X R ex).lo (typedLetter 𝐬 y ((𝐬 y)⁻¹ * leftLift (𝐓𝐋𝐔).σ [] κ))])
          (Expr.id [(plusTD X R ex).lo (typedLetter 𝐬 (colourAt X R s false)
            (𝐬 y * ((𝐬 y)⁻¹ * leftLift (𝐓𝐋𝐔).σ [] κ)))]))
        (Expr.tensor (u' := []) (v' := []) (castTarget hout₂ (castSource hin₂
            (Expr.coupon ((plusTD X R ex).tableCoupon (rangeSection (routeLetters X).K)
              (starRingEnd (routeLetters X).K.K) ((plusTypedCouponsOf X R ex).num
                (.inl (plusKeyIdx X R ex (.cross s false true false y) hmem, leftLift (𝐓𝐋𝐔).σ [] κ)))))))
          (Expr.id []))⟩ := by
    refine (sigma_typedImage_castSrc _ κ _ _ _).trans ?_
    refine (sigma_typedImage_castTgt _ κ _ _ _).trans ?_
    refine sigma_comp ?_ ?_
    · refine (sigma_typedImage_tensor _ κ _ _ _).trans (sigma_tensor (sigma_id ?_) ?_)
      · show [(𝐓𝐋𝐔).lo _ (plusLo X R ex y)] = _
        rw [plusX_lo_mem X R ex y hyn]
        simp [leftLift, hσA, hσy]
        rfl
      · refine (sigma_typedImage_castSrc _ _ _ _ _).trans (sigma_id ?_)
        show [(𝐓𝐋𝐔).lo _ (plusLo X R ex (colourAt X R s false))] = _
        rw [plusX_lo_mem X R ex _ hAn]
        simp [leftLift, hσA]
        rfl
    · refine (sigma_typedImage_castSrc _ κ _ _ _).trans ?_
      refine (sigma_typedImage_tensor _ κ _ _ _).trans ?_
      refine Eq.trans (sigma_tensor (u₁' := [(plusTD X R ex).lo (typedLetter 𝐬 y ((𝐬 y)⁻¹ * leftLift (𝐓𝐋𝐔).σ [] κ)),
        (plusTD X R ex).lo (typedLetter 𝐬 (colourAt X R s false) (𝐬 y * ((𝐬 y)⁻¹ * leftLift (𝐓𝐋𝐔).σ [] κ)))])
        (v₁' := [(plusTD X R ex).lo (typedLetter 𝐬 (colourAt X R s false) ((𝐬 y)⁻¹ * leftLift (𝐓𝐋𝐔).σ [] κ)),
        (plusTD X R ex).lo (typedLetter 𝐬 y ((𝐬 y)⁻¹ * leftLift (𝐓𝐋𝐔).σ [] κ))]) (u₂' := []) (v₂' := []) ?_ ?_) rfl
      rotate_left
      · exact (sigma_typedImage_id' _ _ _ _).trans (sigma_id rfl)
      · refine (sigma_typedImage_castSrc _ _ _ _ _).trans ((sigma_typedImage_castTgt _ _ _ _ _).trans ?_)
        unfold keyExpr
        refine (sigma_typedImage_castCoupon _ _ _ _ _ _).trans ?_
        refine Eq.trans ?_ ((SymPlGH.Record.Direct.sigma_castTarget _ _).trans
          (SymPlGH.Record.Direct.sigma_castSource _ _)).symm
        rw [show (plusTypedImage X R ex).coupon (leftLift (𝐓𝐋𝐔).σ (List.map (plusLo X R ex) []) κ)
            (keyCoupon X R ex (.cross s false true false y) hmem) =
          (plusTD X R ex).tableCoupon (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
            ((plusTypedCouponsOf X R ex).num (.inl (plusKeyIdx X R ex (.cross s false true false y) hmem,
              leftLift (𝐓𝐋𝐔).σ (List.map (plusLo X R ex) []) κ))) from routeTypedCoupon_table _ _ _]
        rfl
  have hplain := (EvenDatumCore.transportCoupon_plain (plusTD_rangeSection X R ex) (routeLetters X).conj_emb
    (plusTD_laws X R ex) _ (plusCrossR_in X R ex s false y hyn hmem (leftLift (𝐓𝐋𝐔).σ [] κ))
    (plusCrossR_out X R ex s false y hyn hmem (leftLift (𝐓𝐋𝐔).σ [] κ))
    (plusTD_codeNatural_crossR X R ex s false y hy hmem (leftLift (𝐓𝐋𝐔).σ [] κ))
    (plusCross_letterCode X R ex s false y hy hmem (leftLift (𝐓𝐋𝐔).σ [] κ))).1
  generalize hMdef : ((1 : Matrix (plusTDatum X R ex).Reg (plusTDatum X R ex).Reg (routeLetters X).K.K) ⊗ₖ
        EvenDatumCore.transportMatL 𝐟 𝐜 ((plusTypedCouponsOf X R ex).num
          (.inl (plusKeyIdx X R ex (.cross s false true false y) hmem, leftLift (𝐓𝐋𝐔).σ [] κ)))
        (plusCrossR_in X R ex s false y (routeNames_old X R _ hy) hmem (leftLift (𝐓𝐋𝐔).σ [] κ))
        (plusCrossR_out X R ex s false y (routeNames_old X R _ hy) hmem (leftLift (𝐓𝐋𝐔).σ [] κ))) = M at hplain ⊢
  revert ℓ hc
  refine transfer_sigma (fun u v E => ∀ ℓ', (plusTDatum X R ex).ConsistentNode (plusTD_laws X R ex) E ℓ' →
      HEq ((plusTDatum X R ex).unitOf (plusTD_laws X R ex) E ℓ') M) hsig.symm ?_
  intro ℓ' hc'
  exact heq_of_eq (unitOf_idPair_comp_tensorNil (plusTD_laws X R ex) _ M (hplain hin₂ hout₂) ℓ' hc')


/-- The typed letter of a letter at a lift. -/
local notation "𝐭𝐋" => routeTypedLetter (routeKeyData X R).names (routePerm X)

/-- **The typed genuine cup of a letter followed by identities has the value of the genuine cup of its typed letter**
(Lemma 14.51): at a right lift `κ`, the genuine cup of the word `[x]`, possibly rewritten, followed by an expression of
identities, has at every consistent label the value of the genuine cup of the typed letter of `x` at `κ` beside the
regular coordinates. -/
theorem plusTypedWordCup_unitOf_heq (x : Letter) (κ : Equiv.Perm (ClassVariant D DL DR C))
    {v : List (Fin (plusRD X R ex).letters)}
    (W : OExpr (plusRD X R ex).signature [] (([x] ++ WordNode.dualWord [x]).map (plusLo X R ex)))
    (hW : W = wordCup (plusLo X R ex) (letterCupOf (plusLo X R ex) ((plusCore X R ex).lo_dual_datum
      (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))) [x])
    (Dd : OExpr (plusRD X R ex).signature (([x] ++ WordNode.dualWord [x]).map (plusLo X R ex)) v)
    (hD : Expr.IdOnly Dd) (h : Expr.Untwisted (𝐓𝐋𝐔).σ (Expr.comp W Dd))
    (ℓ : Expr.Labels (plusTDatum X R ex).Perms (plusTDatum X R ex).readerCount
      (LiftedLetters.typedImage (plusTypedImage X R ex) κ (Expr.comp W Dd) h))
    (hc : (plusTDatum X R ex).ConsistentNode (plusTD_laws X R ex)
      (LiftedLetters.typedImage (plusTypedImage X R ex) κ (Expr.comp W Dd) h) ℓ) :
    HEq ((plusTDatum X R ex).unitOf (plusTD_laws X R ex)
        (LiftedLetters.typedImage (plusTypedImage X R ex) κ (Expr.comp W Dd) h) ℓ)
      ((1 : Matrix (plusTDatum X R ex).Reg (plusTDatum X R ex).Reg (routeLetters X).K.K) ⊗ₖ
        letterCupMat (plusTDatum X R ex) ((plusTD X R ex).lo (𝐭𝐋 x κ))) := by
  subst hW
  refine (unitOf_comp_idOnly_right (plusTD_laws X R ex) _ _
    (idOnly_typedImage (plusTypedImage X R ex) κ Dd h.2 hD) ℓ hc).trans ?_
  have hs := typedImage_wordCup (fun y l => (plusX_lo_typed X R ex y l).symm) (fun a => plusX_σ_dual' X R ex a)
    (fun y l => routeTypedLetter_dual (plusTD X R ex) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex) (tablePerm_dual D DL DR C X.fixed X.finite)
      y l)
    (plusTypedImage X R ex)
    ((plusCore X R ex).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))
    ((plusTD X R ex).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))
    (plusX_cup_coupon X R ex) [x] κ h.1
  exact transfer_sigma (fun u v E => ∀ ℓ', (plusTDatum X R ex).ConsistentNode (plusTD_laws X R ex) E ℓ' →
      HEq ((plusTDatum X R ex).unitOf (plusTD_laws X R ex) E ℓ')
        ((1 : Matrix (plusTDatum X R ex).Reg (plusTDatum X R ex).Reg (routeLetters X).K.K) ⊗ₖ
          letterCupMat (plusTDatum X R ex) ((plusTD X R ex).lo (𝐭𝐋 x κ)))) hs.symm
    (fun ℓ' hc' => unitOf_wordCup_single_heq (plusTD X R ex) (plusTD_laws X R ex) (𝐭𝐋 x κ) ℓ' hc') ℓ.2.1 hc.1

/-- **Identities followed by the typed genuine cap of a letter have the value of the genuine cap of its typed letter**
(Lemma 14.51): at a right lift `κ`, an expression of identities followed by the genuine cap of the word `[x]`,
possibly rewritten, has at every consistent label the value of the genuine cap of the typed letter of `x` at the lift
before it beside the regular coordinates. -/
theorem plusTypedWordCap_unitOf_heq (x : Letter) (κ : Equiv.Perm (ClassVariant D DL DR C))
    {u : List (Fin (plusRD X R ex).letters)}
    (W : OExpr (plusRD X R ex).signature ((WordNode.dualWord [x] ++ [x]).map (plusLo X R ex)) [])
    (hW : W = wordCap (plusLo X R ex) (letterCapOf (plusLo X R ex) ((plusCore X R ex).lo_dual_datum
      (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))) [x])
    (Dd : OExpr (plusRD X R ex).signature u ((WordNode.dualWord [x] ++ [x]).map (plusLo X R ex)))
    (hD : Expr.IdOnly Dd) (h : Expr.Untwisted (𝐓𝐋𝐔).σ (Expr.comp Dd W))
    (ℓ : Expr.Labels (plusTDatum X R ex).Perms (plusTDatum X R ex).readerCount
      (LiftedLetters.typedImage (plusTypedImage X R ex) κ (Expr.comp Dd W) h))
    (hc : (plusTDatum X R ex).ConsistentNode (plusTD_laws X R ex)
      (LiftedLetters.typedImage (plusTypedImage X R ex) κ (Expr.comp Dd W) h) ℓ) :
    HEq ((plusTDatum X R ex).unitOf (plusTD_laws X R ex)
        (LiftedLetters.typedImage (plusTypedImage X R ex) κ (Expr.comp Dd W) h) ℓ)
      ((1 : Matrix (plusTDatum X R ex).Reg (plusTDatum X R ex).Reg (routeLetters X).K.K) ⊗ₖ
        letterCapMat (plusTDatum X R ex)
          ((plusTD X R ex).lo (𝐭𝐋 x (leftLift (𝐓𝐋𝐔).σ ([x].map (plusLo X R ex)) κ)))) := by
  subst hW
  refine (unitOf_comp_idOnly_left (plusTD_laws X R ex) _ _
    (idOnly_typedImage (plusTypedImage X R ex) κ Dd h.1 hD) ℓ hc).trans ?_
  have hs := typedImage_wordCap (fun y l => (plusX_lo_typed X R ex y l).symm) (fun a => plusX_σ_dual' X R ex a)
    (fun y l => routeTypedLetter_dual (plusTD X R ex) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex) (tablePerm_dual D DL DR C X.fixed X.finite)
      y l)
    (plusTypedImage X R ex)
    ((plusCore X R ex).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))
    ((plusTD X R ex).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))
    (plusX_cap_coupon X R ex) [x] κ h.2
  exact transfer_sigma (fun u v E => ∀ ℓ', (plusTDatum X R ex).ConsistentNode (plusTD_laws X R ex) E ℓ' →
      HEq ((plusTDatum X R ex).unitOf (plusTD_laws X R ex) E ℓ')
        ((1 : Matrix (plusTDatum X R ex).Reg (plusTDatum X R ex).Reg (routeLetters X).K.K) ⊗ₖ
          letterCapMat (plusTDatum X R ex)
            ((plusTD X R ex).lo (𝐭𝐋 x (leftLift (𝐓𝐋𝐔).σ ([x].map (plusLo X R ex)) κ))))) hs.symm
    (fun ℓ' hc' => unitOf_wordCap_single_heq (plusTD X R ex) (plusTD_laws X R ex) _ ℓ' hc') ℓ.2.2 hc.2.1

end SymPlGH.Paper.Section14Record
