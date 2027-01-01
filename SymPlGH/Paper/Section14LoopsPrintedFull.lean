module

public import SymPlGH.Paper.Section14LoopsFull

/-!
# Lemma 14.49 as printed, at every labelling

The diagrams of the scheme of the paragraph 'The scheme' (Section 14) carry the restriction to numberings once, at the
root (Lemma 13.28). By (NR3) of Lemma 14.45 a labelled closed diagram vanishes after that restriction unless the list
at its root is `1`: its reading at the root is zero at every lift. The value of a closed labelled diagram of the
scheme is therefore `loopSchemeValue`: the value `twValue` at the list `1` at the root, and zero at another list; its
scalar at a simple summand `c` is `loopSchemeRead`.

`loops_printed_full` states Lemma 14.49 at the expansion `D⁺` for every labelling of a closed diagram of the scheme,
with no condition on the list at its root: the diagram defines an element `ζ` of the centre; enclosed in the loop of
the string of a word `W`, it has at the summand `c'` the scalar `∑_c m_{c c'} ζ(c)`, with
`m_{c c'} = n_{c'}^{-2} dim(the part of N ⊗ S between c and c')`; for a numbered string the part is that of the pure
numbered string and the sum has the one term at the summand that the matching assigns, with a positive weight; and the
closure of every map `Ψ` of `N ⊗ S` commuting with both actions is the multiplication by an element of the centre
with the scalar `n_{c'}^{-2} tr(Ψ on (N ⊗ S) · 1_{c'})` at `c'` (14.closure).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.LoopsBridge

open Matrix SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker ComplexOrder

section Scheme

variable {L : ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws) {n : ℕ} {H : Type} [Group H]
  (T : LiftedLetters R n H) {S : CouponSignature n}
  (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
  (A : H → Matrix R.Reg R.Reg L.K) (readers : Fin n → ℕ)
  (Θ : H → ∀ a, Fin (readers a) → Matrix (R.Reg × WordIdx T.dim [a]) (R.Reg × WordIdx T.dim [a]) L.K)

open scoped Classical in
/-- **The value of a closed labelled diagram of the scheme** at a right lift: the restriction to numberings made at
the root, the value `twValue` when the list at the root is `1`, and zero at another list (Lemma 14.45 (NR3)). -/
def loopSchemeValue (ρ : H) (E : Expr S [] []) (ℓ : Expr.Labels R.Perms readers E) : R.Reg → L.K :=
  if Expr.top E ℓ = 1 then twValue R laws T mat A readers Θ ρ E ℓ else 0

/-- **The scalar of a closed labelled diagram of the scheme at a simple summand `c`**: the coordinate of its value at
the first matrix unit of the block `c`. -/
def loopSchemeRead (M : MoritaLines R laws) (c : Fin M.blocks) (ρ : H) (E : Expr S [] [])
    (ℓ : Expr.Labels R.Perms readers E) : L.K :=
  M.coord (loopSchemeValue R laws T mat A readers Θ ρ E ℓ) c (M.i0 c) (M.i0 c)

variable {R laws T mat A readers Θ}

theorem schemeValue_of_top {ρ : H} {E : Expr S [] []} {ℓ : Expr.Labels R.Perms readers E}
    (h : Expr.top E ℓ = 1) : loopSchemeValue R laws T mat A readers Θ ρ E ℓ = twValue R laws T mat A readers Θ ρ E ℓ := by
  unfold loopSchemeValue; simp [h]

theorem schemeValue_of_top_ne {ρ : H} {E : Expr S [] []} {ℓ : Expr.Labels R.Perms readers E}
    (h : Expr.top E ℓ ≠ 1) : loopSchemeValue R laws T mat A readers Θ ρ E ℓ = 0 := by
  unfold loopSchemeValue; simp [h]

theorem schemeRead_of_top (M : MoritaLines R laws) (c : Fin M.blocks) {ρ : H} {E : Expr S [] []}
    {ℓ : Expr.Labels R.Perms readers E} (h : Expr.top E ℓ = 1) :
    loopSchemeRead R laws T mat A readers Θ M c ρ E ℓ = twReadAt R laws T mat A readers Θ M c ρ E ℓ := by
  unfold loopSchemeRead; rw [schemeValue_of_top h]; rfl

theorem schemeRead_of_top_ne (M : MoritaLines R laws) (c : Fin M.blocks) {ρ : H} {E : Expr S [] []}
    {ℓ : Expr.Labels R.Perms readers E} (h : Expr.top E ℓ ≠ 1) :
    loopSchemeRead R laws T mat A readers Θ M c ρ E ℓ = 0 := by
  unfold loopSchemeRead; rw [schemeValue_of_top_ne h]; exact LoopCaps.coord_zero M c _ _

end Scheme

namespace LoopCapsTop

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} (K : LoopCaps R laws T S mat A) {readers : Fin n → ℕ}

/-- The list at the root of the nested unselected loops of a nonempty word is `1`. -/
theorem top_loopLU_cons (a : Fin n) (W : List (Fin n)) {D : Expr S [] []} (ℓ : Expr.Labels R.Perms readers D) :
    Expr.top (K.loopU (a :: W) D) (K.loopLU (a :: W) ℓ) = 1 :=
  K.top_loopLU W (D := K.loop1U a D) (K.loop1LU a ℓ) rfl

/-- The list at the root of the nested selected loops of a nonempty word is `1`. -/
theorem top_loopLS_cons (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) (a : Fin n) (W : List (Fin n))
    (l : H) {D : Expr S [] []}
    (pos : (i : Fin (T.word (a :: W) l).length) → Fin (R.readerCount ((T.word (a :: W) l).get i)))
    (ℓ : Expr.Labels R.Perms readers D) :
    Expr.top (K.loopS (a :: W) D) (K.loopLS hreaders (a :: W) l pos ℓ) = 1 :=
  K.top_loopLS W (T.σ a * l) (D := K.loop1S a D) (T.posTail pos)
    (K.loop1LS a (Fin.cast (hreaders l a) (T.posHead pos)) ℓ) rfl

end LoopCapsTop

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Section14Record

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

/-- The lifts of the expansion. -/
local notation "𝐕" => ClassVariant D DL DR C
/-- The section of the field of the letters. -/
local notation "𝐟" => rangeSection (routeLetters X).K
/-- The conjugation of the field of the letters. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
/-- The typed datum of the expansion. -/
local notation "𝐑𝐃" => plusTDatum X R ex
/-- The laws of the typed datum of the expansion. -/
local notation "𝐥𝐰" => plusTD_laws X R ex
/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X R ex (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a
/-- The readers of the untyped letters. -/
local notation "𝐫𝐝" => fun a => (plusRD X R ex).readerCount a
/-- The signature of the expansion. -/
local notation "𝐒" => routeSignatureM (plusCore X R ex) 𝐟 𝐜
/-- The matrices of the coupons of the expansion. -/
local notation "𝐦" => routeMatM (plusCore X R ex) 𝐟 𝐜
/-- The twists of the expansion. -/
local notation "𝐀" => plusTwist X R ex
/-- The genuine cups and caps of the expansion. -/
local notation "𝐊" => plusLoopCaps X R ex
/-- The Morita lines of the typed datum of the expansion. -/
local notation "𝐌" => plusML X R ex
/-- The lifted readers of the expansion. -/
local notation "𝚯" => (𝐓𝐋𝐔).liftedReader 𝐫𝐝 𝐡𝐫

/-- **Lemma 14.49 (Step 11: loops)**, as printed, at the expansion `D⁺` and every labelling. Let `Dg` be a closed
diagram of the scheme with its labels `ℓ` (any list at its root), and `W` a word whose string `S` is closed round `Dg`
by its bend, the loops ending at the lift `ρ`. Then:

* the value of the labelled diagram of the scheme is `twValue` at the list `1` at its root; at another list its
  reading at the root vanishes at every lift (Lemma 14.45 (NR3)) and its value is zero;
* it defines an element `ζ` (`loopSchemeValue`) of the centre of the algebra, with the scalar `ζ(c)` (`loopSchemeRead`) at
  every simple summand `c`;
* enclosed in the loop of `S`, it has at the summand `c'` the scalar `∑_c m_{c c'} ζ(c)`, with
  `m_{c c'} = n_{c'}^{-2} dim(the part of N ⊗ S between c and c')` (`stringWeight`), a nonnegative real, nonzero
  exactly when the word joins `c` to `c'`;
* if the letters of `S` are given numbers, the part is that of the pure numbered string (`numbered_weight`), and the
  sum has the one term at the summand `c` that the matching assigns to `c'`, with a positive weight, and is zero when
  it assigns none;
* for every map `Ψ` of `N ⊗ S` commuting with both actions, the closure of `Ψ` by the cup and the pairing of `S`
  drawn round its left is the multiplication by an element of the centre whose scalar at `c'` is
  `n_{c'}^{-2} tr(Ψ on (N ⊗ S) · 1_{c'})` (14.closure). -/
theorem loops_printed_full (W : List (Fin (plusRD X R ex).letters)) (ρ : Equiv.Perm 𝐕) (Dg : Expr 𝐒 [] [])
    (ℓ : Expr.Labels (𝐑𝐃).Perms 𝐫𝐝 Dg) :
    (Expr.top Dg ℓ = 1 → ∀ ρ' : Equiv.Perm 𝐕,
      loopSchemeValue 𝐑𝐃 𝐥𝐰 𝐓𝐋𝐔 𝐦 𝐀 𝐫𝐝 𝚯 ρ' Dg ℓ = twValue 𝐑𝐃 𝐥𝐰 𝐓𝐋𝐔 𝐦 𝐀 𝐫𝐝 𝚯 ρ' Dg ℓ) ∧
    (Expr.top Dg ℓ ≠ 1 → ∀ ρ' : Equiv.Perm 𝐕,
      Expr.readRoot (𝐑𝐃).comul (𝐑𝐃).root (𝐑𝐃).reading (twTerm 𝐑𝐃 𝐥𝐰 𝐓𝐋𝐔 𝐦 𝐀 𝐫𝐝 𝚯 ρ' Dg ℓ) = 0 ∧
        loopSchemeValue 𝐑𝐃 𝐥𝐰 𝐓𝐋𝐔 𝐦 𝐀 𝐫𝐝 𝚯 ρ' Dg ℓ = 0) ∧
    (𝐑𝐃).IsCentral (loopSchemeValue 𝐑𝐃 𝐥𝐰 𝐓𝐋𝐔 𝐦 𝐀 𝐫𝐝 𝚯 (leftLift (𝐓𝐋𝐔).σ W ρ) Dg ℓ) ∧
    (∀ c c', 0 ≤ (routeLetters X).K.complexEmbedding (stringWeight 𝐌 𝐓𝐋𝐔 W (leftLift (𝐓𝐋𝐔).σ W ρ) c c') ∧
      (stringWeight 𝐌 𝐓𝐋𝐔 W (leftLift (𝐓𝐋𝐔).σ W ρ) c c' ≠ 0 ↔ (𝐓𝐋𝐔).wordLinks 𝐌 W ρ c c')) ∧
    (∀ c', loopSchemeRead 𝐑𝐃 𝐥𝐰 𝐓𝐋𝐔 𝐦 𝐀 𝐫𝐝 𝚯 𝐌 c' ρ ((𝐊).loopU W Dg) ((𝐊).loopLU W ℓ) =
      ∑ c, stringWeight 𝐌 𝐓𝐋𝐔 W (leftLift (𝐓𝐋𝐔).σ W ρ) c c' *
        loopSchemeRead 𝐑𝐃 𝐥𝐰 𝐓𝐋𝐔 𝐦 𝐀 𝐫𝐝 𝚯 𝐌 c (leftLift (𝐓𝐋𝐔).σ W ρ) Dg ℓ) ∧
    (∀ (pos : (i : Fin ((𝐓𝐋𝐔).word W (leftLift (𝐓𝐋𝐔).σ W ρ)).length) →
        Fin ((𝐑𝐃).readerCount (((𝐓𝐋𝐔).word W (leftLift (𝐓𝐋𝐔).σ W ρ)).get i))),
      (∀ x ∈ (𝐓𝐋𝐔).word W (leftLift (𝐓𝐋𝐔).σ W ρ), (𝐌).isLine x) → ∀ c',
      (∀ c, (𝐌).leftOf (selectedAt ((𝐓𝐋𝐔).word W (leftLift (𝐓𝐋𝐔).σ W ρ)) pos) c' = some c →
        loopSchemeRead 𝐑𝐃 𝐥𝐰 𝐓𝐋𝐔 𝐦 𝐀 𝐫𝐝 𝚯 𝐌 c' ρ ((𝐊).loopS W Dg) ((𝐊).loopLS 𝐡𝐫 W (leftLift (𝐓𝐋𝐔).σ W ρ) pos ℓ) =
          numbered_weight 𝐌 𝐓𝐋𝐔 W (leftLift (𝐓𝐋𝐔).σ W ρ) pos c c' *
            loopSchemeRead 𝐑𝐃 𝐥𝐰 𝐓𝐋𝐔 𝐦 𝐀 𝐫𝐝 𝚯 𝐌 c (leftLift (𝐓𝐋𝐔).σ W ρ) Dg ℓ ∧
        0 < (routeLetters X).K.complexEmbedding (numbered_weight 𝐌 𝐓𝐋𝐔 W (leftLift (𝐓𝐋𝐔).σ W ρ) pos c c')) ∧
      ((𝐌).leftOf (selectedAt ((𝐓𝐋𝐔).word W (leftLift (𝐓𝐋𝐔).σ W ρ)) pos) c' = none →
        loopSchemeRead 𝐑𝐃 𝐥𝐰 𝐓𝐋𝐔 𝐦 𝐀 𝐫𝐝 𝚯 𝐌 c' ρ ((𝐊).loopS W Dg)
          ((𝐊).loopLS 𝐡𝐫 W (leftLift (𝐓𝐋𝐔).σ W ρ) pos ℓ) = 0)) ∧
    (∀ (l : Equiv.Perm 𝐕)
      (Ψ : Matrix ((𝐑𝐃).Reg × WordIdx (𝐓𝐋𝐔).dim W) ((𝐑𝐃).Reg × WordIdx (𝐓𝐋𝐔).dim W) (routeLetters X).K.K),
      (∀ x, (leftMulR ((𝐑𝐃).regAlgebra 𝐥𝐰) x ⊗ₖ
          (1 : Matrix (WordIdx (𝐓𝐋𝐔).dim W) (WordIdx (𝐓𝐋𝐔).dim W) (routeLetters X).K.K)) * Ψ =
        Ψ * (leftMulR ((𝐑𝐃).regAlgebra 𝐥𝐰) x ⊗ₖ
          (1 : Matrix (WordIdx (𝐓𝐋𝐔).dim W) (WordIdx (𝐓𝐋𝐔).dim W) (routeLetters X).K.K))) →
      RightLin ((𝐑𝐃).regAlgebra 𝐥𝐰) (wordPassageAt (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage 𝐥𝐰) W l)
        (wordPassageAt (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage 𝐥𝐰) W l) Ψ →
      wordLoopP (wordPassageAt (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage 𝐥𝐰) W l) Ψ =
          (𝐑𝐃).leftMul (wordLoopP (wordPassageAt (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage 𝐥𝐰) W l) Ψ *ᵥ (𝐑𝐃).unit) ∧
        (𝐑𝐃).IsCentral (wordLoopP (wordPassageAt (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage 𝐥𝐰) W l) Ψ *ᵥ (𝐑𝐃).unit) ∧
        ∀ c', (𝐌).coord (wordLoopP (wordPassageAt (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage 𝐥𝐰) W l) Ψ *ᵥ (𝐑𝐃).unit) c'
            ((𝐌).i0 c') ((𝐌).i0 c') =
          (((𝐌).size c' : (routeLetters X).K.K) ^ 2)⁻¹ *
            trace (Ψ * passRightAct ((𝐑𝐃).regAlgebra 𝐥𝐰) (wordPassageAt (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage 𝐥𝐰) W l)
              ((𝐌).blockUnit c'))) := by
  have hF := loops_full_full X R ex W ρ Dg ℓ
  have h1 := (loops_full_full X R ex W ρ (Expr.id []) (1 : (𝐑𝐃).Perms)).2.2.1 rfl
  refine ⟨fun h ρ' => schemeValue_of_top h, fun h ρ' =>
    ⟨(loops_full_full X R ex W ρ' Dg ℓ).2.2.2 h |>.1 ρ', schemeValue_of_top_ne h⟩, ?_, hF.1, ?_, ?_, hF.2.1⟩
  · by_cases h : Expr.top Dg ℓ = 1
    · exact (congrArg (𝐑𝐃).IsCentral (schemeValue_of_top h)).mpr (hF.2.2.1 h).1
    · exact (congrArg (𝐑𝐃).IsCentral (schemeValue_of_top_ne h)).mpr (RecordDatum.isCentral_zero _)
  · intro c'
    by_cases h : Expr.top Dg ℓ = 1
    · exact (schemeRead_of_top _ _ ((𝐊).top_loopLU W ℓ h)).trans (((hF.2.2.1 h).2.1 c').trans
        (Finset.sum_congr rfl fun c _ => congrArg (HMul.hMul _) (schemeRead_of_top _ _ h).symm))
    · refine Eq.trans ?_ (Finset.sum_eq_zero fun c _ =>
        (congrArg (HMul.hMul _) (schemeRead_of_top_ne _ _ h)).trans (mul_zero _)).symm
      cases W with
      | nil => exact schemeRead_of_top_ne _ _ h
      | cons a W' =>
        exact (schemeRead_of_top _ _ (LoopCapsTop.top_loopLU_cons 𝐊 a W' ℓ)).trans
          ((hF.2.2.2 h).2 (List.cons_ne_nil a W') c').1
  · intro pos hline c'
    by_cases h : Expr.top Dg ℓ = 1
    · have hN := (hF.2.2.1 h).2.2.1 pos hline c'
      refine ⟨fun c hc => ⟨(schemeRead_of_top _ _ ((𝐊).top_loopLS W _ pos ℓ h)).trans (((hN.1 c hc).1).trans
        (congrArg (HMul.hMul _) (schemeRead_of_top _ _ h).symm)), (hN.1 c hc).2⟩, fun hc => ?_⟩
      exact (schemeRead_of_top _ _ ((𝐊).top_loopLS W _ pos ℓ h)).trans (hN.2 hc)
    · have hz : loopSchemeRead 𝐑𝐃 𝐥𝐰 𝐓𝐋𝐔 𝐦 𝐀 𝐫𝐝 𝚯 𝐌 c' ρ ((𝐊).loopS W Dg)
          ((𝐊).loopLS 𝐡𝐫 W (leftLift (𝐓𝐋𝐔).σ W ρ) pos ℓ) = 0 := by
        cases W with
        | nil => exact schemeRead_of_top_ne _ _ h
        | cons a W' =>
          exact (schemeRead_of_top _ _ (LoopCapsTop.top_loopLS_cons 𝐊 𝐡𝐫 a W' _ pos ℓ)).trans
            (((hF.2.2.2 h).2 (List.cons_ne_nil a W') c').2 pos)
      refine ⟨fun c hc => ⟨hz.trans (((congrArg (HMul.hMul _) (schemeRead_of_top_ne _ _ h)).trans
        (mul_zero _)).symm), ((h1.2.2.1 pos hline c').1 c hc).2⟩, fun _ => hz⟩

/-- **Lemma 14.49 (Step 11: loops).** The printed statement: `loops_printed_full`. -/
alias loops_full := loops_printed_full

end SymPlGH.Paper.LoopsBridge
