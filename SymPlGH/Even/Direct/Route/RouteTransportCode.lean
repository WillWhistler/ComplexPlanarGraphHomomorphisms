module

public import SymPlGH.Even.Direct.TransportReaderSquare
public import SymPlGH.Even.Direct.TransportSkipCoupon
public import SymPlGH.Even.Direct.Route.RouteRailLetterCode
public import SymPlGH.Even.Direct.Route.RouteTypedLift
public import SymPlGH.Even.Direct.Route.RouteIslandAdapter

/-!
# The transports of the route keep the selected parts away from their new current

Lemma 14.24: for the travelling argument of a transport the reader square is cabled through both
physical rails. At its reader leg this gives exactly on the bounded current. Thus the selection on the
travelling argument is unchanged through the transport, letter by letter; Lemmas 14.24, 14.34 and 14.37 and
Section 14.

At the datum of the typed names, the transport `[x, M] → [N, x]` of a bank current `M` of the shore `s` through an old
letter `x` at the right lift `ρ` reads the letter at `λ = (s x)⁻¹ ρ` and the transported current `N` at `λ`
(`typedTransport_words`). Its complex matrix is the letter transport of the table, the cable of the strand blocks of
`x` through `End(A_s)` in the coordinates of the two currents (`transportMatrix_apply`, `routeTransport_table`).

* The reader square of `x` at the gate of the dual rail of `A_s`, at the lift `λ`, is the code form of the reader
  square at the rails (`routeTD_rail_letterCode`) at the letter `x` (`routeTD_gateReaderSquare`): the passage of the
  dual rail through `x` has the strand blocks of `x`, and the dual rail at `λ` passes the code of the reader at its
  local code by the reflected passage of the code through the strand (`routeTD_railCarrier_block`).
* The transported current at `λ` passes the code of the reader by the cable of the same passage of the code
  through the strand (`routeTD_currentCarrier_block`, from `localCodePass_current`).
* So cabling the reader square through both rails (`transportBlock_readerSquare`, with the range of the transport,
  `shore_range`, and the reflection of the code passage, `localPassage_reflect`) gives the code form of the reader
  square of `x` at the transport (`routeTD_transport_letterCode`).
* The transported current is a current of the same bank, read by the same code as `M` (`routeNameSort_bank`,
  `routeTD_readerCount_congr`), so the transport keeps the selected parts away from its new current, its bounded
  port (`routeTD_transport_skip`, from `couponSwapSkipAt_transport_of_code`). A transport through a letter numbering
  no key, or of a name that is no bank current, is zero (`routeTransIdx_zero_of_not_old`, `routeTransIdx_zero`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Matrix Kronecker

/-! ## The entries of the code form of a reader square -/

section Entry

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ}

/-- **The entries of the code form of a reader square**: `LetterCode` at the entry `((m, a'), (a'', i))`. -/
theorem letterCode_entry {T : EvenDatumCore K' e names dimOf} {a b c : Fin (2 * names.length)}
    {B : Matrix (WordIdx T.dim [c, a]) (WordIdx T.dim [a, b]) ℂ} (hL : T.LetterCode a b c B)
    (x' : T.family.X (T.inputs.letterSort a)) (m : Fin (T.dim c)) (i : Fin (T.dim b)) (a' a'' : Fin (T.dim a)) :
    ∑ a3 : Fin (T.dim a), B (m, (a', ())) (a3, (i, ())) * (T.letterReader a).proj x' a3 a'' =
      ∑ x, ∑ m' : Fin (T.dim c), star (passageBlock ((T.letterCarrier c).pass (T.inputs.letterSort a)) x x' m' m) *
        ∑ a3 : Fin (T.dim a), (T.letterReader a).proj x a' a3 * B (m', (a3, ())) (a'', (i, ())) := by
  have h := congrFun (congrFun (hL x') (m, (a', ()))) (a'', (i, ()))
  have lhs : (B * ((T.letterReader a).proj x' ⊗ₖ (1 : Matrix (WordIdx T.dim [b]) (WordIdx T.dim [b]) ℂ)))
      (m, (a', ())) (a'', (i, ())) =
      ∑ a3 : Fin (T.dim a), B (m, (a', ())) (a3, (i, ())) * (T.letterReader a).proj x' a3 a'' := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a3 _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
    · simp [Matrix.kroneckerMap_apply]
    · intro i' _ hi'
      simp [Matrix.kroneckerMap_apply, hi']
    · simp
  have rhs : ((∑ x, (passageBlock ((T.letterCarrier c).pass (T.inputs.letterSort a)) x x')ᴴ ⊗ₖ
        ((T.letterReader a).proj x ⊗ₖ (1 : Matrix Unit Unit ℂ))) * B) (m, (a', ())) (a'', (i, ())) =
      ∑ x, ∑ m' : Fin (T.dim c), star (passageBlock ((T.letterCarrier c).pass (T.inputs.letterSort a)) x x' m' m) *
        ∑ a3 : Fin (T.dim a), (T.letterReader a).proj x a' a3 * B (m', (a3, ())) (a'', (i, ())) := by
    rw [Matrix.sum_mul, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun m' _ => ?_
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a3 _ => ?_
    simp [Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply, mul_assoc]
  rw [← lhs, ← rhs]
  exact h

end Entry

/-! ## The letter transports mapped to `ℂ` -/

section Map

variable {K : Type} [Field K] [StarRing K] (φ : K →+* ℂ) (hφ : ∀ z, φ (star z) = star (φ z))

/-- Mapping the letter cable maps its entries. -/
theorem letterCable_map (q d : ℕ) (h : ℕ → ℕ → ℕ → ℕ → K) (b : ℕ) (X : ℕ → ℕ → K) (u v j : ℕ) :
    φ (TransportLabel.letterCable q d h b X u v j) =
      TransportLabel.letterCable q d (fun i m a' a => φ (h i m a' a)) b (fun a₁ b₁ => φ (X a₁ b₁)) u v j := by
  simp only [TransportLabel.letterCable, map_sum, map_mul]

include hφ in
/-- Mapping the letter transport maps its entries. -/
theorem letterTransport_map (q d : ℕ) (h : ℕ → ℕ → ℕ → ℕ → K) (Mc Nc : ℕ → ℕ → ℕ → K) (n j b a : ℕ) :
    φ (TransportLabel.letterTransport q d h Mc Nc n j b a) =
      TransportLabel.letterTransport q d (fun i m a' a => φ (h i m a' a)) (fun a u v => φ (Mc a u v))
        (fun n u v => φ (Nc n u v)) n j b a := by
  simp only [TransportLabel.letterTransport, map_sum, map_mul, hφ, letterCable_map]

end Map

/-! ## The carriers and the transports at the datum of the typed names -/

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping)

/-- **The letter carriers of the datum of the typed names read the table at the lift of the letter**, for the names
whose labelled names read a table (Lemma 14.24). -/
theorem routeTD_letterCarrier_block (old : ℕ → Prop)
    (tab : VariantCode D DL DR C → Letter → ℕ → ℕ → ℕ → ℕ → ℂ)
    (hN : ∀ n (hn : n ∈ (routeKeyData X R).names), old n → ∀ (o : Bool) (c : VariantCode D DL DR C)
      (j l : (localFamily (R := ClassVariant D DL DR C) (routeCodes X)).X c)
      (a b : Fin ((routeTable X R).alphabet.dim n)),
      passageBlock (((routeLabelledName X R n hn).carrier o).pass c) j l a b =
        tab c (n, o) ((routeLetters X).Ts.eZ (LocalCode.forget c) j)
          ((routeLetters X).Ts.eZ (LocalCode.forget c) l) a b)
    (y : Letter) (hy : y.1 ∈ (routeKeyData X R).names) (ho : old y.1) (l : Equiv.Perm (ClassVariant D DL DR C))
    (c : VariantCode D DL DR C) (j p : (localFamily (R := ClassVariant D DL DR C) (routeCodes X)).X c)
    (a b : Fin ((routeTD X R).dim ((routeTD X R).lo (typedLetter (tablePerm D DL DR C X.fixed X.finite) y l)))) :
    passageBlock (((routeTD X R).letterCarrier ((routeTD X R).lo
        (typedLetter (tablePerm D DL DR C X.fixed X.finite) y l))).pass c) j p a b =
      tab (LocalCode.relabel l c) y ((routeLetters X).Ts.eZ (LocalCode.forget c) j)
        ((routeLetters X).Ts.eZ (LocalCode.forget c) p) a b :=
  typedDatum_letterCarrier_block (fun n => tablePerm D DL DR C X.fixed X.finite (n, false))
    (routeNameSort X) (routeLabelledName X R) (routeNames_pos X R) (routeSort X) (routeResolution X)
    (routeSort_full X) (routeFamily_cross_algebraic X) (routeResolution_algebraic X)
    (routeLabelled_carrier_algebraic X R) (routeLabelled_reader_algebraic X R)
    (routeLabelled_readerDual_algebraic X R)
    (Fintype.card (TypedCoupon (ClassVariant D DL DR C) (routeDatumAt X R).coupons (routeKeyData X R).names))
    (fun c => typedCouponWords (tablePerm D DL DR C X.fixed X.finite) (routeDatumAt X R).couponWords
      (typedCouponNumbering (ClassVariant D DL DR C) (routeDatumAt X R).coupons (routeKeyData X R).names c))
    (fun c => typedCouponTable (routeDatumAt X R).couponTable
      (typedCouponNumbering (ClassVariant D DL DR C) (routeDatumAt X R).coupons (routeKeyData X R).names c))
    (routeDatumAt X R).table_algebraic (routeActualsAt X) (tablePerm D DL DR C X.fixed X.finite) (fun _ => rfl)
    (tablePerm_dual D DL DR C X.fixed X.finite) old tab (fun c j => (routeLetters X).Ts.eZ c j) hN y hy ho l c j p a b

/-- **The dual rail of a strand at a lift passes a code by the reflected passage of its local code through the
strand** (Lemma 14.24). -/
theorem routeTD_railCarrier_block (sh : Bool) (l : Equiv.Perm (ClassVariant D DL DR C)) (c : VariantCode D DL DR C)
    (j p : (localFamily (R := ClassVariant D DL DR C) (routeCodes X)).X c)
    (a b : Fin ((routeTD X R).dim ((routeTD X R).lo
      (typedLetter (tablePerm D DL DR C X.fixed X.finite) ((routeTable X R).L.strand sh, true) l)))) :
    passageBlock (((routeTD X R).letterCarrier ((routeTD X R).lo
        (typedLetter (tablePerm D DL DR C X.fixed X.finite) ((routeTable X R).L.strand sh, true) l))).pass c) j p a b =
      (routeLetters X).localPassage sh (LocalCode.relabel l c) b ((routeLetters X).Ts.eZ (LocalCode.forget c) p)
        ((routeLetters X).Ts.eZ (LocalCode.forget c) j) a := by
  obtain ⟨hAn, hAold⟩ := routeStrand_names X R sh
  have hσr : ∀ w, tablePerm D DL DR C X.fixed X.finite ((routeTable X R).L.strand sh, false) w = w := fun w => by
    rw [tablePerm_of_not_old X hAold false]
    rfl
  have hR := routeLabelledName_railIdentified X R _ hAn sh (Or.inl rfl)
  rw [routeTD_letterCarrier_block X R (· = (routeTable X R).L.strand sh) ((routeLetters X).railTab sh)
    (fun n hn hnr => by
      subst hnr
      exact (routeLetters X).railNameIdentified_both X.ex X.opposite X.fixes X.probes X.M X.edge X.left X.right
        X.conjK X.keep X.finite sh (routeLabelledName X R _ hn) hσr hR _) _ hAn rfl l c j p a b]
  rfl

/-- **A current of a bank at a lift passes a code by the passage of the local code through the
current** (Lemma 14.24: the unmixed code cable of a current). -/
theorem routeTD_currentCarrier_block (N : ℕ) (hN : N ∈ (routeKeyData X R).names)
    (hNo : N ∈ (routeLetters X).oldLetters) (l : Equiv.Perm (ClassVariant D DL DR C)) (c : VariantCode D DL DR C)
    (j p : (localFamily (R := ClassVariant D DL DR C) (routeCodes X)).X c)
    (a b : Fin ((routeTD X R).dim ((routeTD X R).lo
      (typedLetter (tablePerm D DL DR C X.fixed X.finite) (N, false) l)))) :
    passageBlock (((routeTD X R).letterCarrier ((routeTD X R).lo
        (typedLetter (tablePerm D DL DR C X.fixed X.finite) (N, false) l))).pass c) j p a b =
      (routeLetters X).K.complexEmbedding ((routeLetters X).localCodePass (keyVariantReads D DL DR C X.fixed X.finite)
        (LocalCode.relabel l c) (N, false) ((routeLetters X).Ts.eZ (LocalCode.forget c) j)
        ((routeLetters X).Ts.eZ (LocalCode.forget c) p) a b) :=
  routeTD_letterCarrier_block X R (· ∈ (routeLetters X).oldLetters)
    (fun c y j l a b => (routeLetters X).K.complexEmbedding
      ((routeLetters X).localCodePass (keyVariantReads D DL DR C X.fixed X.finite) c y j l a b))
    (fun n hn ho o c j l a b => routeLabelledName_identified X R n hn ho o c j l a b) (N, false) hN hNo l c j p a b

end Route

/-! ## The reader square of the travelling letter at a transport -/

section Transport

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping)

/-- The dual rail of a strand has `q` colours at every lift. -/
theorem routeTD_dim_rail (sh : Bool) (μ : Equiv.Perm (ClassVariant D DL DR C)) :
    (routeTD X R).dim ((routeTD X R).lo (typedLetter (tablePerm D DL DR C X.fixed X.finite)
      ((routeTable X R).L.strand sh, true) μ)) = q :=
  (typedDatum_dim_typedLetter (fun n => tablePerm D DL DR C X.fixed X.finite (n, false))
    (routeNameSort X) (routeLabelledName X R) (routeNames_pos X R) (routeSort X) (routeResolution X)
    (routeSort_full X) (routeFamily_cross_algebraic X) (routeResolution_algebraic X)
    (routeLabelled_carrier_algebraic X R) (routeLabelled_reader_algebraic X R)
    (routeLabelled_readerDual_algebraic X R)
    (Fintype.card (TypedCoupon (ClassVariant D DL DR C) (routeDatumAt X R).coupons (routeKeyData X R).names))
    (fun c => typedCouponWords (tablePerm D DL DR C X.fixed X.finite) (routeDatumAt X R).couponWords
      (typedCouponNumbering (ClassVariant D DL DR C) (routeDatumAt X R).coupons (routeKeyData X R).names c))
    (fun c => typedCouponTable (routeDatumAt X R).couponTable
      (typedCouponNumbering (ClassVariant D DL DR C) (routeDatumAt X R).coupons (routeKeyData X R).names c))
    (routeDatumAt X R).table_algebraic (routeActualsAt X) (tablePerm D DL DR C X.fixed X.finite)
    ((routeTable X R).L.strand sh, true) (routeStrand_names X R sh).1 μ).trans ((routeTable X R).dim_strand sh)

/-- An old letter of the route has the dimension of its letter at every lift. -/
theorem routeTD_dim_old (y : Letter) (hy : y.1 ∈ (routeLetters X).oldLetters)
    (μ : Equiv.Perm (ClassVariant D DL DR C)) :
    (routeTD X R).dim ((routeTD X R).lo (typedLetter (tablePerm D DL DR C X.fixed X.finite) y μ)) =
      (routeLetters X).dim y.1 :=
  (typedDatum_dim_typedLetter (fun n => tablePerm D DL DR C X.fixed X.finite (n, false))
    (routeNameSort X) (routeLabelledName X R) (routeNames_pos X R) (routeSort X) (routeResolution X)
    (routeSort_full X) (routeFamily_cross_algebraic X) (routeResolution_algebraic X)
    (routeLabelled_carrier_algebraic X R) (routeLabelled_reader_algebraic X R)
    (routeLabelled_readerDual_algebraic X R)
    (Fintype.card (TypedCoupon (ClassVariant D DL DR C) (routeDatumAt X R).coupons (routeKeyData X R).names))
    (fun c => typedCouponWords (tablePerm D DL DR C X.fixed X.finite) (routeDatumAt X R).couponWords
      (typedCouponNumbering (ClassVariant D DL DR C) (routeDatumAt X R).coupons (routeKeyData X R).names c))
    (fun c => typedCouponTable (routeDatumAt X R).couponTable
      (typedCouponNumbering (ClassVariant D DL DR C) (routeDatumAt X R).coupons (routeKeyData X R).names c))
    (routeDatumAt X R).table_algebraic (routeActualsAt X) (tablePerm D DL DR C X.fixed X.finite) y
    (routeNames_old X R _ hy) μ).trans (routeTable_dim_old X R hy)

/-- **The reader square of a letter at the gate of the dual rail of a strand, at the datum of the typed names**
(Lemmas 14.24 and 14.34), from the code form of the reader squares at the rails (`routeTD_rail_letterCode`): the
passage of the dual rail through the letter has the strand blocks of the letter, and the dual rail at the lift of the
letter passes the code of the reader by the reflected passage of its local code through the strand. -/
theorem routeTD_gateReaderSquare
    (hrail : ∀ (sh : Bool) (z : Letter) (ρ : Equiv.Perm (ClassVariant D DL DR C)),
      (routeTD X R).LetterCode
        ((routeTD X R).lo (typedLetter (tablePerm D DL DR C X.fixed X.finite) (canonLetter (routeKeyData X R).names z)
          (railLineLift (tablePerm D DL DR C X.fixed X.finite) (routeKeyData X R).names z ρ)))
        ((routeTD X R).lo (typedLetter (tablePerm D DL DR C X.fixed X.finite) ((routeTable X R).L.strand sh, true) ρ))
        ((routeTD X R).lo (typedLetter (tablePerm D DL DR C X.fixed X.finite) ((routeTable X R).L.strand sh, true)
          (railLineLift (tablePerm D DL DR C X.fixed X.finite) (routeKeyData X R).names z ρ)))
        ((railSwapMatrix (routeTD X R) (routeDatumAt X R) (tablePerm D DL DR C X.fixed X.finite) (routeRotIdx X R sh)
          ((routeTable X R).L.strand sh, true) z ρ).map (routeLetters X).K.complexEmbedding))
    (sh : Bool) (x : Letter) (hxo : (canonLetter (routeKeyData X R).names x).1 ∈ (routeLetters X).oldLetters)
    (ρ : Equiv.Perm (ClassVariant D DL DR C)) :
    GateReaderSquare (q := q)
      ((routeLetters X).Ts.eZ (LocalCode.forget ((routeTD X R).inputs.letterSort ((routeTD X R).lo
        (typedLetter (tablePerm D DL DR C X.fixed X.finite) (canonLetter (routeKeyData X R).names x)
          (railLineLift (tablePerm D DL DR C X.fixed X.finite) (routeKeyData X R).names x ρ))))))
      (fun i m a' a'' => (routeLetters X).K.complexEmbedding
        ((routeLetters X).pass sh (canonLetter (routeKeyData X R).names x) i m a' a''))
      (fun x₀ => ((routeTD X R).letterReader ((routeTD X R).lo
        (typedLetter (tablePerm D DL DR C X.fixed X.finite) (canonLetter (routeKeyData X R).names x)
          (railLineLift (tablePerm D DL DR C X.fixed X.finite) (routeKeyData X R).names x ρ)))).proj x₀)
      ((routeLetters X).localPassage sh
        (LocalCode.relabel (railLineLift (tablePerm D DL DR C X.fixed X.finite) (routeKeyData X R).names x ρ)
          ((routeTD X R).inputs.letterSort ((routeTD X R).lo
            (typedLetter (tablePerm D DL DR C X.fixed X.finite) (canonLetter (routeKeyData X R).names x)
              (railLineLift (tablePerm D DL DR C X.fixed X.finite) (routeKeyData X R).names x ρ)))))) := by
  intro x₀ m i
  ext a' a''
  have hE := letterCode_entry (hrail sh x ρ) x₀ (Fin.cast (routeTD_dim_rail X R sh _).symm m)
    (Fin.cast (routeTD_dim_rail X R sh ρ).symm i) a' a''
  simp only [routeRailSwap_entry X R sh x ρ hxo, Fin.val_cast] at hE
  rw [Matrix.mul_apply]
  simp only [strandBlock, Matrix.of_apply]
  rw [hE]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.of_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  refine Fintype.sum_equiv (finCongr (routeTD_dim_rail X R sh _)) _ _ fun m' => ?_
  exact congrArg₂ (· * ·) (congrArg star (routeTD_railCarrier_block X R sh _ _ x x₀ m' _)) rfl

end Transport

/-! ## The entries of the transport matrix -/

section TransportEntries

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ}

/-- The entries of the complex matrix of a transport coupon are the entries of its table. -/
theorem transportMatrix_apply (C : EvenDatumCore K' e names dimOf) (k : Fin C.coupons)
    {a b d : Fin (2 * names.length)} (hin : (C.couponWords k).1.map C.lo = [a, b])
    (hout : (C.couponWords k).2.map C.lo = [d, a]) (o : WordIdx C.dim [d, a]) (i : WordIdx C.dim [a, b]) :
    C.transportMatrix k hin hout o i = e (C.couponTable k (idxList C.dim [d, a] o) (idxList C.dim [a, b] i)) := by
  have key : ∀ {u v : List (Fin (2 * names.length))} (hu : (C.couponWords k).1.map C.lo = u)
      (hv : (C.couponWords k).2.map C.lo = v) (o : WordIdx C.dim v) (i : WordIdx C.dim u),
      (cast (by rw [hu, hv]) (C.couponMatrixC k) : Matrix (WordIdx C.dim v) (WordIdx C.dim u) ℂ) o i =
        e (C.couponTable k (idxList C.dim v o) (idxList C.dim u i)) := by
    intro u v hu hv o i
    subst hu hv
    rfl
  exact key hin hout o i

end TransportEntries

namespace EvenTableLetters

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (E : EvenTableLetters D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **A letter numbering no key transports no current** (Section 14): its strand blocks vanish. -/
theorem letterBeta_of_not_old (y : Letter) (hy : y.1 ∉ E.oldLetters) (M n j b a : ℕ) :
    E.letterBeta y M n j b a = 0 := by
  unfold letterBeta
  split_ifs <;> simp [shoreBeta, TransportLabel.letterTransport, TransportLabel.letterCable, E.pass_of_not_old _ y hy]

end EvenTableLetters

/-! ## The transports at the datum of the typed names -/

section TransportTD

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping)

/-- **A transport through a letter numbering no key is zero** (Section 14). -/
theorem routeTransIdx_zero_of_not_old (x : Letter) (hx : (canonLetter (routeKeyData X R).names x).1 ∉
    (routeLetters X).oldLetters) (M : ℕ) (o i : List ℕ) :
    (routeDatumAt X R).couponTable ((routeCouponsAt X R).transIdx x M) o i = 0 := by
  rw [RouteCoupons.transIdx_table]
  change (routeTable X R).alphabet.coupon (routeTable X R).transportLabel
    ([canonLetter (routeKeyData X R).names x] ++ [(canonName (routeKeyData X R).names M, false)])
    ((trW (routeLetters X).letterTr [canonLetter (routeKeyData X R).names x]
      (canonName (routeKeyData X R).names M), false) :: [canonLetter (routeKeyData X R).names x]) o i = 0
  rw [routeTransport_coupon X R [canonLetter (routeKeyData X R).names x] (canonName (routeKeyData X R).names M)]
  rcases o with _ | ⟨n, _ | ⟨a', o'⟩⟩ <;> rcases i with _ | ⟨a, i'⟩ <;>
    simp [tableTransportFold, trW, EvenTableLetters.letterTransportEntry,
      (routeLetters X).letterBeta_of_not_old _ hx]

end TransportTD

/-! ## The code form of the reader square of the travelling letter at a transport -/

section TransportCode

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping)

/-- The transported current of a bank current through an old letter is the transport of the table on its shore. -/
theorem routeTr_shoreTr (x : Letter) (hxo : (canonLetter (routeKeyData X R).names x).1 ∈ (routeLetters X).oldLetters)
    (M : ℕ) (sh : Bool) (hMs : canonName (routeKeyData X R).names M ∈
      EvenTableLetters.strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) sh)
    (hMb : canonName (routeKeyData X R).names M ∈ (routeLetters X).bankLetterList) :
    routeTr (routeKeyData X R) (canonLetter (routeKeyData X R).names x) (canonName (routeKeyData X R).names M) =
      (routeLetters X).shoreTr sh (canonLetter (routeKeyData X R).names x) (canonName (routeKeyData X R).names M) := by
  have h := (routeTrW X R [canonLetter (routeKeyData X R).names x]
    (fun a ha => by rw [List.mem_singleton.mp ha]; exact hxo) _ hMb).1
  simp only [trW] at h
  rw [h, (routeLetters X).letterTr_of_mem sh _ _ hMs]

/-- **The transported current passes the code of the reader of the travelling letter by the cable** of the
passage of the local code through the strand, in the coordinates of the current (Lemma 14.24). -/
theorem routeTD_transport_codeCable (x : Letter)
    (hxo : (canonLetter (routeKeyData X R).names x).1 ∈ (routeLetters X).oldLetters) (M : ℕ) (sh : Bool)
    (hMs : canonName (routeKeyData X R).names M ∈
      EvenTableLetters.strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) sh)
    (hMb : canonName (routeKeyData X R).names M ∈ (routeLetters X).bankLetterList)
    (ρ : Equiv.Perm (ClassVariant D DL DR C))
    (x₁ x₀ : (routeTD X R).family.X ((routeTD X R).inputs.letterSort ((routeTD X R).lo
      (typedLetter (tablePerm D DL DR C X.fixed X.finite) (canonLetter (routeKeyData X R).names x)
        (railLineLift (tablePerm D DL DR C X.fixed X.finite) (routeKeyData X R).names x ρ)))))
    (n₀ n' : Fin ((routeTD X R).dim ((routeTD X R).lo (typedLetter (tablePerm D DL DR C X.fixed X.finite)
      (routeTr (routeKeyData X R) (canonLetter (routeKeyData X R).names x) (canonName (routeKeyData X R).names M),
        false) (railLineLift (tablePerm D DL DR C X.fixed X.finite) (routeKeyData X R).names x ρ))))) :
    passageBlock (((routeTD X R).letterCarrier ((routeTD X R).lo (typedLetter (tablePerm D DL DR C X.fixed X.finite)
        (routeTr (routeKeyData X R) (canonLetter (routeKeyData X R).names x) (canonName (routeKeyData X R).names M),
          false) (railLineLift (tablePerm D DL DR C X.fixed X.finite) (routeKeyData X R).names x ρ)))).pass
        ((routeTD X R).inputs.letterSort ((routeTD X R).lo
          (typedLetter (tablePerm D DL DR C X.fixed X.finite) (canonLetter (routeKeyData X R).names x)
            (railLineLift (tablePerm D DL DR C X.fixed X.finite) (routeKeyData X R).names x ρ))))) x₁ x₀ n₀ n' =
      codeCable (q := q)
        ((routeLetters X).Ts.eZ (LocalCode.forget ((routeTD X R).inputs.letterSort ((routeTD X R).lo
          (typedLetter (tablePerm D DL DR C X.fixed X.finite) (canonLetter (routeKeyData X R).names x)
            (railLineLift (tablePerm D DL DR C X.fixed X.finite) (routeKeyData X R).names x ρ))))))
        ((routeLetters X).localPassage sh
          (LocalCode.relabel (railLineLift (tablePerm D DL DR C X.fixed X.finite) (routeKeyData X R).names x ρ)
            ((routeTD X R).inputs.letterSort ((routeTD X R).lo
              (typedLetter (tablePerm D DL DR C X.fixed X.finite) (canonLetter (routeKeyData X R).names x)
                (railLineLift (tablePerm D DL DR C X.fixed X.finite) (routeKeyData X R).names x ρ))))))
        (fun n u v => (routeLetters X).K.complexEmbedding ((routeLetters X).strandCoord sh
          (routeTr (routeKeyData X R) (canonLetter (routeKeyData X R).names x) (canonName (routeKeyData X R).names M))
            n u v)) x₁ x₀ n₀ n' := by
  have hN := routeCur_closed X R _ hMb (canonLetter (routeKeyData X R).names x)
  have hNo := routeBankLetter_old X R hN
  refine (routeTD_currentCarrier_block X R _ (routeNames_old X R _ hNo) hNo _ _ x₁ x₀ n₀ n').trans ?_
  have htr := routeTr_shoreTr X R x hxo M sh hMs hMb
  obtain ⟨A, hA⟩ := (routeLetters X).shoreTr_mem sh (canonLetter (routeKeyData X R).names x) _ hMs
  have key := (routeLetters X).localCodePass_current X.fixed X.finite sh
    (LocalCode.relabel (railLineLift (tablePerm D DL DR C X.fixed X.finite) (routeKeyData X R).names x ρ)
      ((routeTD X R).inputs.letterSort ((routeTD X R).lo
        (typedLetter (tablePerm D DL DR C X.fixed X.finite) (canonLetter (routeKeyData X R).names x)
          (railLineLift (tablePerm D DL DR C X.fixed X.finite) (routeKeyData X R).names x ρ))))) A
    ((routeLetters X).Ts.eZ (LocalCode.forget ((routeTD X R).inputs.letterSort ((routeTD X R).lo
      (typedLetter (tablePerm D DL DR C X.fixed X.finite) (canonLetter (routeKeyData X R).names x)
        (railLineLift (tablePerm D DL DR C X.fixed X.finite) (routeKeyData X R).names x ρ))))) x₁)
    ((routeLetters X).Ts.eZ (LocalCode.forget ((routeTD X R).inputs.letterSort ((routeTD X R).lo
      (typedLetter (tablePerm D DL DR C X.fixed X.finite) (canonLetter (routeKeyData X R).names x)
        (railLineLift (tablePerm D DL DR C X.fixed X.finite) (routeKeyData X R).names x ρ))))) x₀) n₀ n'
  rw [show (routeLetters X).bankN sh A = routeTr (routeKeyData X R) (canonLetter (routeKeyData X R).names x)
    (canonName (routeKeyData X R).names M) from hA.trans htr.symm] at key
  refine key.trans ?_
  simp only [codeCable]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  exact Fintype.sum_equiv (finCongr (congrArg (routeLetters X).Ts.size (LocalCode.forget_relabel _ _))) _ _
    fun l => rfl

end TransportCode

/-! ## The transports carry the reader of their travelling letter -/

section TransportLetterCode

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping)

/-- **The range of the transport at the datum of the typed names** (Section 14): the cable of `x ⊗ M` lies in `N ⊗ x`,
in the dimensions of the typed letters. -/
theorem routeTD_transport_range (x : Letter)
    (hxo : (canonLetter (routeKeyData X R).names x).1 ∈ (routeLetters X).oldLetters) (M : ℕ) (sh : Bool)
    (hMs : canonName (routeKeyData X R).names M ∈
      EvenTableLetters.strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) sh)
    (hMb : canonName (routeKeyData X R).names M ∈ (routeLetters X).bankLetterList)
    (ρ : Equiv.Perm (ClassVariant D DL DR C))
    (b : Fin ((routeTD X R).dim ((routeTD X R).lo (typedLetter (tablePerm D DL DR C X.fixed X.finite)
      (canonLetter (routeKeyData X R).names x)
        (railLineLift (tablePerm D DL DR C X.fixed X.finite) (routeKeyData X R).names x ρ)))))
    (a : Fin ((routeTD X R).dim ((routeTD X R).lo (typedLetter (tablePerm D DL DR C X.fixed X.finite)
      (canonName (routeKeyData X R).names M, false)
        (tablePerm D DL DR C X.fixed X.finite (canonLetter (routeKeyData X R).names x) *
          railLineLift (tablePerm D DL DR C X.fixed X.finite) (routeKeyData X R).names x ρ)))))
    (u v : Fin q)
    (j : Fin ((routeTD X R).dim ((routeTD X R).lo (typedLetter (tablePerm D DL DR C X.fixed X.finite)
      (canonLetter (routeKeyData X R).names x)
        (railLineLift (tablePerm D DL DR C X.fixed X.finite) (routeKeyData X R).names x ρ))))) :
    ∑ n : Fin ((routeTD X R).dim ((routeTD X R).lo (typedLetter (tablePerm D DL DR C X.fixed X.finite)
        (routeTr (routeKeyData X R) (canonLetter (routeKeyData X R).names x) (canonName (routeKeyData X R).names M),
          false) (railLineLift (tablePerm D DL DR C X.fixed X.finite) (routeKeyData X R).names x ρ)))),
      (routeLetters X).K.complexEmbedding ((routeLetters X).strandCoord sh
          (routeTr (routeKeyData X R) (canonLetter (routeKeyData X R).names x) (canonName (routeKeyData X R).names M))
            n u v) *
        TransportLabel.letterTransport q ((routeTD X R).dim ((routeTD X R).lo
            (typedLetter (tablePerm D DL DR C X.fixed X.finite) (canonLetter (routeKeyData X R).names x)
              (railLineLift (tablePerm D DL DR C X.fixed X.finite) (routeKeyData X R).names x ρ))))
          (fun i m a' a'' => (routeLetters X).K.complexEmbedding
            ((routeLetters X).pass sh (canonLetter (routeKeyData X R).names x) i m a' a''))
          (fun a u v => (routeLetters X).K.complexEmbedding
            ((routeLetters X).strandCoord sh (canonName (routeKeyData X R).names M) a u v))
          (fun n u v => (routeLetters X).K.complexEmbedding ((routeLetters X).strandCoord sh
            (routeTr (routeKeyData X R) (canonLetter (routeKeyData X R).names x) (canonName (routeKeyData X R).names M))
              n u v)) n j b a =
      TransportLabel.letterCable q ((routeTD X R).dim ((routeTD X R).lo
            (typedLetter (tablePerm D DL DR C X.fixed X.finite) (canonLetter (routeKeyData X R).names x)
              (railLineLift (tablePerm D DL DR C X.fixed X.finite) (routeKeyData X R).names x ρ))))
          (fun i m a' a'' => (routeLetters X).K.complexEmbedding
            ((routeLetters X).pass sh (canonLetter (routeKeyData X R).names x) i m a' a'')) b
          (fun a₁ b₁ => (routeLetters X).K.complexEmbedding
            ((routeLetters X).strandCoord sh (canonName (routeKeyData X R).names M) a a₁ b₁)) u v j := by
  have hN := routeCur_closed X R _ hMb (canonLetter (routeKeyData X R).names x)
  have hNo := routeBankLetter_old X R hN
  have hMo := routeBankLetter_old X R hMb
  have hdA := routeTD_dim_old X R _ hxo
    (railLineLift (tablePerm D DL DR C X.fixed X.finite) (routeKeyData X R).names x ρ)
  have hdM := routeTD_dim_old X R (canonName (routeKeyData X R).names M, false) hMo
    (tablePerm D DL DR C X.fixed X.finite (canonLetter (routeKeyData X R).names x) *
      railLineLift (tablePerm D DL DR C X.fixed X.finite) (routeKeyData X R).names x ρ)
  have hdN := routeTD_dim_old X R (routeTr (routeKeyData X R) (canonLetter (routeKeyData X R).names x)
    (canonName (routeKeyData X R).names M), false) hNo
    (railLineLift (tablePerm D DL DR C X.fixed X.finite) (routeKeyData X R).names x ρ)
  have htr := routeTr_shoreTr X R x hxo M sh hMs hMb
  have rng := ((routeLetters X).shore_range sh (canonLetter (routeKeyData X R).names x) hxo _ hMs).1 b a u v j
    (hdA ▸ b.isLt) (hdM ▸ a.isLt) u.isLt v.isLt (hdA ▸ j.isLt)
  rw [← htr] at rng
  have e := congrArg (routeLetters X).K.complexEmbedding rng
  simp only [map_sum, map_mul, letterTransport_map _ (routeLetters X).star_emb, letterCable_map] at e
  rw [← hdA] at e
  refine Eq.trans ?_ e
  exact Fintype.sum_equiv (finCongr hdN) _ _ fun n => rfl

end TransportLetterCode

/-! ## The transports keep the selected parts away from their new current -/

section TransportSkip

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping)

/-- **A current of a bank is read by the code of its shore** (Section 14 and Lemma 14.32). -/
theorem routeNameSort_bank (sh : Bool) {n : ℕ}
    (hn : n ∈ EvenTableLetters.strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) sh) :
    routeNameSort X n = .inr sh := by
  obtain ⟨A, rfl⟩ := hn
  have hk : (routeLetters X).keyOf (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR sh A) =
      bankKey (period := period) (phasePeriod := phasePeriod) DL DR sh A :=
    tableLetterIndex_injective D DL DR ((routeLetters X).index_keyOf ((routeLetters X).bankKey_mem sh A))
  rw [routeNameSort_old X ((routeLetters X).bankKey_mem sh A), hk]
  cases sh <;> rfl

/-- **Two letters of the names read by the same code have as many slots at all lifts** (Lemma 13.23). -/
theorem routeTD_readerCount_congr (f : ℂ → (routeLetters X).K.K)
    (conj : (routeLetters X).K.K →+* (routeLetters X).K.K) {y y' : Letter} (hy : y.1 ∈ (routeKeyData X R).names)
    (hy' : y'.1 ∈ (routeKeyData X R).names) (hs : routeNameSort X y.1 = routeNameSort X y'.1)
    (l l' : Equiv.Perm (ClassVariant D DL DR C)) :
    ((routeTD X R).datum f conj).readerCount
        ((routeTD X R).lo (typedLetter (tablePerm D DL DR C X.fixed X.finite) y l)) =
      ((routeTD X R).datum f conj).readerCount
        ((routeTD X R).lo (typedLetter (tablePerm D DL DR C X.fixed X.finite) y' l')) := by
  rw [readerCount_typedLetter (routeTD X R) (routeDatumAt X R) f conj (tablePerm D DL DR C X.fixed X.finite)
      (fun a => ((routeDatumAt X R).datum f conj).readerCount a) (routeTD_readerCount_lifted X R f conj _) hy,
    readerCount_typedLetter (routeTD X R) (routeDatumAt X R) f conj (tablePerm D DL DR C X.fixed X.finite)
      (fun a => ((routeDatumAt X R).datum f conj).readerCount a) (routeTD_readerCount_lifted X R f conj _) hy']
  show (routeDatumAt X R).family.slotCount (routeDatumAt X R).sort ((routeDatumAt X R).letterSort _ _) =
    (routeDatumAt X R).family.slotCount (routeDatumAt X R).sort ((routeDatumAt X R).letterSort _ _)
  rw [(routeDatumAt X R).full, (routeDatumAt X R).full]
  refine Fintype.card_congr (Equiv.cast ?_)
  change (routeCodes X).X (LocalCode.forget ((routeNameCarriers X R (nameOf ((routeDatumAt X R).lo y))).sort
      (orientOf ((routeDatumAt X R).lo y)))) =
    (routeCodes X).X (LocalCode.forget ((routeNameCarriers X R (nameOf ((routeDatumAt X R).lo y'))).sort
      (orientOf ((routeDatumAt X R).lo y'))))
  rw [routeNameCarriers_sort, routeNameCarriers_sort, (routeDatumAt X R).names_nameOf_lo hy,
    (routeDatumAt X R).names_nameOf_lo hy', hs]

/-- **The transport of a bank current through an old letter carries the code reader of the travelling letter**
(Lemmas 14.24 and 14.34), from the code form of the reader squares at the rails (`routeTD_rail_letterCode`): the
reader square of the letter at the gate of the dual rail of the shore of the current (`routeTD_gateReaderSquare`),
cabled through both rails (`transportBlock_readerSquare`) at the range of the transport (`routeTD_transport_range`),
with the passage of the code through the transported current (`routeTD_transport_codeCable`). -/
theorem routeTD_transport_letterCode
    (hrail : ∀ (sh : Bool) (z : Letter) (ρ : Equiv.Perm (ClassVariant D DL DR C)),
      (routeTD X R).LetterCode
        ((routeTD X R).lo (typedLetter (tablePerm D DL DR C X.fixed X.finite) (canonLetter (routeKeyData X R).names z)
          (railLineLift (tablePerm D DL DR C X.fixed X.finite) (routeKeyData X R).names z ρ)))
        ((routeTD X R).lo (typedLetter (tablePerm D DL DR C X.fixed X.finite) ((routeTable X R).L.strand sh, true) ρ))
        ((routeTD X R).lo (typedLetter (tablePerm D DL DR C X.fixed X.finite) ((routeTable X R).L.strand sh, true)
          (railLineLift (tablePerm D DL DR C X.fixed X.finite) (routeKeyData X R).names z ρ)))
        ((railSwapMatrix (routeTD X R) (routeDatumAt X R) (tablePerm D DL DR C X.fixed X.finite) (routeRotIdx X R sh)
          ((routeTable X R).L.strand sh, true) z ρ).map (routeLetters X).K.complexEmbedding))
    (x : Letter) (hxo : (canonLetter (routeKeyData X R).names x).1 ∈ (routeLetters X).oldLetters) (M : ℕ)
    (hMb : canonName (routeKeyData X R).names M ∈ (routeLetters X).bankLetterList)
    (ρ : Equiv.Perm (ClassVariant D DL DR C))
    (hin : ((routeTD X R).couponWords ((routeTypedCouponsOf X R).num (.inl ((routeCouponsAt X R).transIdx
        (canonLetter (routeKeyData X R).names x) (canonName (routeKeyData X R).names M), ρ)))).1.map (routeTD X R).lo =
      [(routeTD X R).lo (typedLetter (tablePerm D DL DR C X.fixed X.finite) (canonLetter (routeKeyData X R).names x)
          (railLineLift (tablePerm D DL DR C X.fixed X.finite) (routeKeyData X R).names x ρ)),
        (routeTD X R).lo (typedLetter (tablePerm D DL DR C X.fixed X.finite)
          (canonName (routeKeyData X R).names M, false)
          (tablePerm D DL DR C X.fixed X.finite (canonLetter (routeKeyData X R).names x) *
            railLineLift (tablePerm D DL DR C X.fixed X.finite) (routeKeyData X R).names x ρ))])
    (hout : ((routeTD X R).couponWords ((routeTypedCouponsOf X R).num (.inl ((routeCouponsAt X R).transIdx
        (canonLetter (routeKeyData X R).names x) (canonName (routeKeyData X R).names M), ρ)))).2.map (routeTD X R).lo =
      [(routeTD X R).lo (typedLetter (tablePerm D DL DR C X.fixed X.finite)
          (routeTr (routeKeyData X R) (canonLetter (routeKeyData X R).names x) (canonName (routeKeyData X R).names M),
            false) (railLineLift (tablePerm D DL DR C X.fixed X.finite) (routeKeyData X R).names x ρ)),
        (routeTD X R).lo (typedLetter (tablePerm D DL DR C X.fixed X.finite) (canonLetter (routeKeyData X R).names x)
          (railLineLift (tablePerm D DL DR C X.fixed X.finite) (routeKeyData X R).names x ρ))]) :
    (routeTD X R).LetterCode
      ((routeTD X R).lo (typedLetter (tablePerm D DL DR C X.fixed X.finite) (canonLetter (routeKeyData X R).names x)
        (railLineLift (tablePerm D DL DR C X.fixed X.finite) (routeKeyData X R).names x ρ)))
      ((routeTD X R).lo (typedLetter (tablePerm D DL DR C X.fixed X.finite)
        (canonName (routeKeyData X R).names M, false)
        (tablePerm D DL DR C X.fixed X.finite (canonLetter (routeKeyData X R).names x) *
          railLineLift (tablePerm D DL DR C X.fixed X.finite) (routeKeyData X R).names x ρ)))
      ((routeTD X R).lo (typedLetter (tablePerm D DL DR C X.fixed X.finite)
        (routeTr (routeKeyData X R) (canonLetter (routeKeyData X R).names x) (canonName (routeKeyData X R).names M),
          false) (railLineLift (tablePerm D DL DR C X.fixed X.finite) (routeKeyData X R).names x ρ)))
      ((routeTD X R).transportMatrix _ hin hout) := by
  obtain ⟨sh, A, hA⟩ := (routeLetters X).mem_bankLetterList.mp hMb
  have hMs : canonName (routeKeyData X R).names M ∈
      EvenTableLetters.strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) sh := ⟨A, hA⟩
  have htr := routeTr_shoreTr X R x hxo M sh hMs hMb
  have hdA := routeTD_dim_old X R _ hxo
    (railLineLift (tablePerm D DL DR C X.fixed X.finite) (routeKeyData X R).names x ρ)
  have hdM := routeTD_dim_old X R (canonName (routeKeyData X R).names M, false) (routeBankLetter_old X R hMb)
    (tablePerm D DL DR C X.fixed X.finite (canonLetter (routeKeyData X R).names x) *
      railLineLift (tablePerm D DL DR C X.fixed X.finite) (routeKeyData X R).names x ρ)
  have core := transportBlock_readerSquare (routeTD_gateReaderSquare X R hrail sh x hxo ρ)
    (fun f x₀ l y => (routeLetters X).localPassage_reflect sh _ f.isLt
      (l.isLt.trans_eq (congrArg (routeLetters X).Ts.size (LocalCode.forget_relabel _ _)).symm)
      (y.isLt.trans_eq (congrArg (routeLetters X).Ts.size (LocalCode.forget_relabel _ _)).symm) x₀.isLt)
    (fun a u v => (routeLetters X).K.complexEmbedding
      ((routeLetters X).strandCoord sh (canonName (routeKeyData X R).names M) a u v))
    (fun n u v => (routeLetters X).K.complexEmbedding ((routeLetters X).strandCoord sh
      (routeTr (routeKeyData X R) (canonLetter (routeKeyData X R).names x) (canonName (routeKeyData X R).names M))
        n u v))
    (routeTD_transport_range X R x hxo M sh hMs hMb ρ)
  refine letterCode_of_readerSquareAt _ _ _ _ (fun i m a' a'' => TransportLabel.letterTransport q
      ((routeTD X R).dim ((routeTD X R).lo (typedLetter (tablePerm D DL DR C X.fixed X.finite)
        (canonLetter (routeKeyData X R).names x)
          (railLineLift (tablePerm D DL DR C X.fixed X.finite) (routeKeyData X R).names x ρ))))
      (fun i m a' a'' => (routeLetters X).K.complexEmbedding
        ((routeLetters X).pass sh (canonLetter (routeKeyData X R).names x) i m a' a''))
      (fun a u v => (routeLetters X).K.complexEmbedding
        ((routeLetters X).strandCoord sh (canonName (routeKeyData X R).names M) a u v))
      (fun n u v => (routeLetters X).K.complexEmbedding ((routeLetters X).strandCoord sh
        (routeTr (routeKeyData X R) (canonLetter (routeKeyData X R).names x) (canonName (routeKeyData X R).names M))
          n u v)) m a' a'' i) (fun m a' a'' i => ?_) (fun x₀ m i a' a'' => ?_)
  · refine (transportMatrix_apply _ _ hin hout _ _).trans ?_
    rw [((routeTypedCouponsOf X R).num_spec _).2]
    change (routeLetters X).K.complexEmbedding ((routeDatumAt X R).couponTable ((routeCouponsAt X R).transIdx
      (canonLetter (routeKeyData X R).names x) (canonName (routeKeyData X R).names M)) [m, a'] [a'', i]) = _
    rw [routeTransport_table X R _ hxo _ hMb _ _ _ _ (i.isLt.trans_eq hdM),
      (routeLetters X).letterBeta_of_mem sh _ _ hMs, EvenTableLetters.shoreBeta,
      letterTransport_map _ (routeLetters X).star_emb, ← htr, ← hdA]
  · have e1 := congrFun (congrFun (core x₀ m i) a') a''
    simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, transportBlock,
      Matrix.of_apply] at e1
    refine e1.trans (Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun m' _ => ?_)
    exact congrArg₂ (· * ·) (congrArg star
      (routeTD_transport_codeCable X R x hxo M sh hMs hMb ρ x₁ x₀ m' m).symm) rfl

/-- **The transports of the route keep the selected parts away from their new current at the datum of the typed
names** (Lemmas 14.24, 14.34 and 14.37), from the code form of the reader squares at the rails
(`routeTD_rail_letterCode`): through an old letter, a bank current travels with the code reader of the letter
(`routeTD_transport_letterCode`) into a current of the same bank, read by the same code; every other transport is
zero. -/
theorem routeTD_transport_skip_of_railCodes
    (hrail : ∀ (sh : Bool) (z : Letter) (ρ : Equiv.Perm (ClassVariant D DL DR C)),
      (routeTD X R).LetterCode
        ((routeTD X R).lo (typedLetter (tablePerm D DL DR C X.fixed X.finite) (canonLetter (routeKeyData X R).names z)
          (railLineLift (tablePerm D DL DR C X.fixed X.finite) (routeKeyData X R).names z ρ)))
        ((routeTD X R).lo (typedLetter (tablePerm D DL DR C X.fixed X.finite) ((routeTable X R).L.strand sh, true) ρ))
        ((routeTD X R).lo (typedLetter (tablePerm D DL DR C X.fixed X.finite) ((routeTable X R).L.strand sh, true)
          (railLineLift (tablePerm D DL DR C X.fixed X.finite) (routeKeyData X R).names z ρ)))
        ((railSwapMatrix (routeTD X R) (routeDatumAt X R) (tablePerm D DL DR C X.fixed X.finite) (routeRotIdx X R sh)
          ((routeTable X R).L.strand sh, true) z ρ).map (routeLetters X).K.complexEmbedding))
    {f : ℂ → (routeLetters X).K.K} {conj : (routeLetters X).K.K →+* (routeLetters X).K.K}
    (hfT : ∀ z ∈ (routeTD X R).complexData.entries, (routeLetters X).K.complexEmbedding (f z) = z)
    (hc : ∀ x, (routeLetters X).K.complexEmbedding (conj x) = starRingEnd ℂ ((routeLetters X).K.complexEmbedding x))
    (laws : ((routeTD X R).datum f conj).Laws) (x : Letter) (M : ℕ) (ρ : Equiv.Perm (ClassVariant D DL DR C)) :
    CouponSwapSkipAt laws ((routeTD X R).tableCoupon f conj ((routeTypedCouponsOf X R).num
        (.inl ((routeCouponsAt X R).transIdx x M, ρ))))
      ((routeTD X R).lo (typedLetter (tablePerm D DL DR C X.fixed X.finite)
        (canonLetter (routeKeyData X R).names (routeTr (routeKeyData X R) x M, false))
        ((tablePerm D DL DR C X.fixed X.finite (canonLetter (routeKeyData X R).names x))⁻¹ * ρ))) 0 := by
  have hpos := (routeDatumAt X R).names_pos
  have hidx : (routeCouponsAt X R).transIdx x M = (routeCouponsAt X R).transIdx
      (canonLetter (routeKeyData X R).names x) (canonName (routeKeyData X R).names M) := by
    simp only [RouteCoupons.transIdx, canonLetter_idem hpos, canonName_idem hpos]
  by_cases hxo : (canonLetter (routeKeyData X R).names x).1 ∈ (routeLetters X).oldLetters
  swap
  · refine (routeTD X R).couponSwapSkipAt_of_zero hfT laws _ (fun o i => ?_) _ 0
    rw [((routeTypedCouponsOf X R).num_spec _).2]
    exact routeTransIdx_zero_of_not_old X R x hxo M o i
  by_cases hMb : canonName (routeKeyData X R).names M ∈ (routeLetters X).bankLetterList
  swap
  · refine (routeTD X R).couponSwapSkipAt_of_zero hfT laws _ (fun o i => ?_) _ 0
    rw [((routeTypedCouponsOf X R).num_spec _).2]
    change (routeDatumAt X R).couponTable ((routeCouponsAt X R).transIdx x M) o i = 0
    rw [hidx]
    exact routeTransIdx_zero X R _ hxo _ (by rwa [canonName_idem hpos]) o i
  obtain ⟨sh, A, hA⟩ := (routeLetters X).mem_bankLetterList.mp hMb
  have hMs : canonName (routeKeyData X R).names M ∈
      EvenTableLetters.strandBank (period := period) (phasePeriod := phasePeriod) (DL := DL) (DR := DR) sh := ⟨A, hA⟩
  have hMo := routeBankLetter_old X R hMb
  have hN := routeCur_closed X R _ hMb (canonLetter (routeKeyData X R).names x)
  have hNo := routeBankLetter_old X R hN
  have hs : routeNameSort X (routeTr (routeKeyData X R) (canonLetter (routeKeyData X R).names x)
      (canonName (routeKeyData X R).names M)) = routeNameSort X (canonName (routeKeyData X R).names M) := by
    rw [routeTr_shoreTr X R x hxo M sh hMs hMb,
      routeNameSort_bank X sh ((routeLetters X).shoreTr_mem sh _ _ hMs), routeNameSort_bank X sh hMs]
  have hcd : canonLetter (routeKeyData X R).names (routeTr (routeKeyData X R) x M, false) =
      (routeTr (routeKeyData X R) (canonLetter (routeKeyData X R).names x) (canonName (routeKeyData X R).names M),
        false) := by
    have htr' : routeTr (routeKeyData X R) x M = routeTr (routeKeyData X R) (canonLetter (routeKeyData X R).names x)
        (canonName (routeKeyData X R).names M) := by
      simp only [routeTr, canonLetter_idem hpos, canonName_idem hpos]
    rw [htr']
    exact Prod.ext (canonName_of_mem (routeNames_old X R _ hNo)) rfl
  rw [hcd, hidx]
  have hw := typedTransport_words (routeCouponsAt X R) (routeTypedCouponsOf X R) (routeNames_old X R _ hxo)
    (routeNames_old X R _ hMo) (routeNames_old X R _ hNo)
    ((routeLetters X).tablePerm_bankLetter X.fixed X.finite hMb)
    ((routeLetters X).tablePerm_bankLetter X.fixed X.finite hN) ρ
  refine (routeTD X R).couponSwapSkipAt_transport_of_code hfT hc laws _ _ _ _ (by rw [hw]; rfl) (by rw [hw]; rfl)
    (routeTD_readerCount_congr X R f conj (routeNames_old X R _ hNo) (routeNames_old X R _ hMo) hs _ _)
    (routeTD_codeNatural_transport X R _ hxo _ hMb ρ) ?_
  exact routeTD_transport_letterCode X R hrail x hxo M hMb ρ _ _

/-- **The transports of the route keep the selected parts away from their new current at the datum of the typed
names** (Lemmas 14.24, 14.34 and 14.37): the typed transport of every name through every letter at every right lift
has the clause `CouponSwapSkipAt` at its new current, its output port `0`. -/
theorem routeTD_transport_skip {f : ℂ → (routeLetters X).K.K} {conj : (routeLetters X).K.K →+* (routeLetters X).K.K}
    (hfT : ∀ z ∈ (routeTD X R).complexData.entries, (routeLetters X).K.complexEmbedding (f z) = z)
    (hc : ∀ x, (routeLetters X).K.complexEmbedding (conj x) = starRingEnd ℂ ((routeLetters X).K.complexEmbedding x))
    (laws : ((routeTD X R).datum f conj).Laws) (x : Letter) (M : ℕ) (ρ : Equiv.Perm (ClassVariant D DL DR C)) :
    CouponSwapSkipAt laws ((routeTD X R).tableCoupon f conj ((routeTypedCouponsOf X R).num
        (.inl ((routeCouponsAt X R).transIdx x M, ρ))))
      ((routeTD X R).lo (typedLetter (tablePerm D DL DR C X.fixed X.finite)
        (canonLetter (routeKeyData X R).names (routeTr (routeKeyData X R) x M, false))
        ((tablePerm D DL DR C X.fixed X.finite (canonLetter (routeKeyData X R).names x))⁻¹ * ρ))) 0 :=
  routeTD_transport_skip_of_railCodes X R (routeTD_rail_letterCode X R) hfT hc laws x M ρ

end TransportSkip

end SymPlGH.Record.Direct
