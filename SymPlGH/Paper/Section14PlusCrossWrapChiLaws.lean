module

public import SymPlGH.Paper.Section14PlusCrossWrapInj
public import SymPlGH.Paper.Section14WrapCrossCapSlots
public import SymPlGH.Paper.Section14PlusDiscRuleShapesC2CrossLeavesReadCross
public import SymPlGH.Paper.Section14PlusDiscRuleShapesC2CrossLeavesWordCap
public import SymPlGH.Paper.Section14PlusDiscRuleShapesC2CrossLeavesPlus

/-!
# The typed pieces of the crossings of a crossing wrap at `D⁺` (Lemma 14.51)

In the proof of Lemma 14.51 the cup of a numbered letter pairs a summand with its image under the matching, and the
crossings of the letter with the colour wires of the port are unitary and respect the numbered parts number by number.
At the typed datum of `D⁺` the pieces of the colour passing a letter from its left (the read cup of the letter, the
crossing of the colour with the dual letter with its colour reader replaced by an identity, the read cap of the
letter)
satisfy the laws of the bent crossing:

* `plusCupT_kill`, `plusCupT_factor`: the genuine cup of a typed letter is killed by the readers of its output at two
  slots and its readers at one slot factor through it, the letter and its dual being lines;
* `plusCapT_kill`, `plusCapT_rightInvIn`, `plusCapT_forcedR`: the genuine cap of a typed letter is killed by the readers
  of its input at two slots, has a right inverse after the readers at a slot of its letters, the dual letter being a
  line, and is forced with its readers;
* `plusReadCrossId_forcedR`, `plusReadCrossId_laws`: the typed crossing of a colour with an old letter, its colour
  reader replaced by an identity, is forced with its readers, carries the reader of the letter and has a right inverse;
* `plusXR_crossXFac`: **the typed colour passing a letter from its left carries the reader of the letter at `j` and
  factors**, at labels whose readers all read `j`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.StepsDiscs
open SymPlGH.Paper.Section14Composite

section CastR

variable {L' : PlanarCounting.Statement.ExactFieldPresentation} {R' : RecordDatum L'} {laws' : R'.Laws}

/-- Casting the source does not change being forced with readers. -/
theorem forcedR_castSource' {u u' v : List (Fin R'.letters)} (h : u = u') (e : OExpr R'.signature u v) :
    ForcedR R' laws' (castSource h e) ↔ ForcedR R' laws' e := by
  subst h; rfl

/-- Casting the target does not change being forced with readers. -/
theorem forcedR_castTarget' {u v v' : List (Fin R'.letters)} (h : v = v') (e : OExpr R'.signature u v) :
    ForcedR R' laws' (castTarget h e) ↔ ForcedR R' laws' e := by
  subst h; rfl

/-- A composite of expressions forced with readers is forced with readers. -/
theorem forcedR_comp_of {u v w : List (Fin R'.letters)} {f : OExpr R'.signature u v} {g : OExpr R'.signature v w}
    (hf : ForcedR R' laws' f) (hg : ForcedR R' laws' g) : ForcedR R' laws' (Expr.comp f g) :=
  Or.inl ⟨hf, hg⟩

/-- A tensor product of expressions forced with readers is forced with readers. -/
theorem forcedR_tensor_of {u v u' v' : List (Fin R'.letters)} {f : OExpr R'.signature u v}
    {g : OExpr R'.signature u' v'} (hf : ForcedR R' laws' f) (hg : ForcedR R' laws' g) :
    ForcedR R' laws' (Expr.tensor f g) :=
  ⟨hf, hg⟩

/-- An identity is forced with readers. -/
theorem forcedR_id' (w : List (Fin R'.letters)) : ForcedR R' laws' (Expr.id (S := R'.signature) w) :=
  trivial

/-- **A natural coupon retyped along its words after the identities of two letters is forced with readers.** -/
theorem forcedR_idPair_castCoupon (a b : Fin R'.letters) {v : List (Fin R'.letters)} (k : Fin R'.signature.coupons)
    (h₁ : R'.signature.output k = v) (h₂ : R'.signature.input k = [a, b]) (hk : R'.NaturalCoupon laws' k) :
    ForcedR R' laws' (Expr.comp (Expr.tensor (Expr.id [a]) (Expr.id [b]))
      (Expr.tensor (u' := []) (v' := []) (castTarget h₁ (castSource h₂ (Expr.coupon (S := R'.signature) k)))
        (Expr.id []))) := by
  subst h₁
  have e : ∀ {w : List (Fin R'.letters)} (h : R'.signature.input k = w), ForcedR R' laws'
      (castSource h (Expr.coupon (S := R'.signature) k)) := by
    intro w h; subst h; exact hk
  exact Or.inl ⟨⟨trivial, trivial⟩, ⟨e h₂, trivial⟩⟩

/-- **The identity of a letter composed with itself beside the identity of a letter has the value one at the unit**
(the bounded read of a colour with its reader replaced by an identity). -/
theorem unitOf_idIdPair_one (a b : Fin R'.letters)
    (ℓ : Expr.Labels R'.Perms R'.readerCount (Expr.tensor (Expr.comp (Expr.id (S := R'.signature) [a]) (Expr.id [a]))
      (Expr.id [b])))
    (hc : R'.ConsistentNode laws' (Expr.tensor (Expr.comp (Expr.id (S := R'.signature) [a]) (Expr.id [a]))
      (Expr.id [b])) ℓ) :
    R'.unitOf laws' (Expr.tensor (Expr.comp (Expr.id (S := R'.signature) [a]) (Expr.id [a])) (Expr.id [b])) ℓ = 1 := by
  rw [R'.unitOf_tensor_one_right laws' _ _ ℓ hc (R'.unitOf_id laws' [b] _ hc.2.1),
    R'.unitOf_comp laws' _ _ ℓ.2.1 hc.1, R'.unitOf_id laws' [a] _ hc.1.1, R'.unitOf_id laws' [a] _ hc.1.2.1,
    Matrix.one_mul, firstOnR_one]
  exact Matrix.submatrix_one_equiv _

end CastR

section Laws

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

/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)
/-- The typed datum. -/
local notation "𝐓𝐃" => plusTDatum X R ex
/-- The laws of the typed datum. -/
local notation "𝐥𝐰" => plusTD_laws X R ex
/-- The genuine cup of a typed letter. -/
local notation "𝐜𝐮𝐩" => letterCupOf (R := plusTDatum X R ex) (plusTD X R ex).lo
  ((plusTD X R ex).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))
/-- The genuine cap of a typed letter. -/
local notation "𝐜𝐚𝐩" => letterCapOf (R := plusTDatum X R ex) (plusTD X R ex).lo
  ((plusTD X R ex).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))
/-- **The genuine cup of the word of one typed letter**, with its words. -/
abbrev plusCupW (t : Letter) :
    OExpr (plusTDatum X R ex).signature [] [(plusTD X R ex).lo t, (plusTD X R ex).lo (dualLetter t)] :=
  wordCup (plusTD X R ex).lo 𝐜𝐮𝐩 [t]

/-- **The genuine cap of the word of one typed letter**, with its words. -/
abbrev plusCapW (t : Letter) :
    OExpr (plusTDatum X R ex).signature [(plusTD X R ex).lo (dualLetter t), (plusTD X R ex).lo t] [] :=
  wordCap (plusTD X R ex).lo 𝐜𝐚𝐩 [t]

/-- **The genuine cup of a typed letter is killed by the readers of its output at two different slots.** -/
theorem plusCupT_kill (t : Letter) :
    ∀ i j : ℕ, i ≠ j → KillProp (𝐓𝐃) (𝐥𝐰) (optPos [some i, some j]) _ _ (plusCupW X R ex t) :=
  fun i j hij => killProp_wordCup_lo (plusTD X R ex) (plusTD_rangeSection X R ex) (routeLetters X).conj_emb
    (𝐥𝐰) t i j hij

/-- **The readers of the output of the genuine cup of a typed letter at one slot factor through it**, the letter and
its dual being lines. -/
theorem plusCupT_factor (t : Letter) (hbl : (plusML X R ex).isLine ((plusTD X R ex).lo t))
    (hbl' : (plusML X R ex).isLine ((𝐓𝐃).dual ((plusTD X R ex).lo t))) :
    ∀ n : ℕ, FactorProp (𝐓𝐃) (𝐥𝐰) (optPos [some n, some n]) _ _ (plusCupW X R ex t) :=
  fun n => factorProp_wordCup_single (𝐥𝐰) _ _ _ _
    (factorProp_datumCupE (plusTD X R ex) (plusTD_rangeSection X R ex) (routeLetters X).conj_emb
      (𝐥𝐰) (plusMLs X R ex) _ hbl hbl' (plusML_row X R ex _ hbl) n)

/-- **The genuine cap of a typed letter is killed by the readers of its input at two different slots.** -/
theorem plusCapT_kill (t : Letter) :
    ∀ i j : ℕ, i ≠ j → ∀ ℓk, (𝐓𝐃).ConsistentNode (𝐥𝐰) (plusCapW X R ex t) ℓk →
      (𝐓𝐃).unitOf (𝐥𝐰) (plusCapW X R ex t) ℓk *
        (𝐓𝐃).selAt (𝐥𝐰) [(plusTD X R ex).lo (dualLetter t), (plusTD X R ex).lo t]
          (fun k => if k = 0 then i else j) = 0 :=
  fun i j hij ℓk hk => cap_heq_mul_selAt_eq_zero (plusTD X R ex) (plusTD_rangeSection X R ex)
    (routeLetters X).conj_emb (𝐥𝐰) ((plusTD X R ex).lo t) _
    ((plusTD X R ex).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K) t)
    _ (unitOf_wordCap_single_heq (plusTD X R ex) (𝐥𝐰) t ℓk hk) i j hij

/-- **The genuine cap of a typed letter has a right inverse after the readers of its input at a slot of its letters**,
the dual letter being a line. -/
theorem plusCapT_rightInvIn (t : Letter) (hbl : (plusML X R ex).isLine ((plusTD X R ex).lo (dualLetter t))) :
    CapRightInvIn (𝐥𝐰) (plusCapW X R ex t) := by
  intro n hn hn' ℓk hk
  obtain ⟨Z, hZ⟩ := exists_cap_heq_sel_rightInv (plusTD X R ex) (plusTD_rangeSection X R ex)
    (routeLetters X).conj_emb (𝐥𝐰) (plusML X R ex) ((plusTD X R ex).lo t) _
    ((plusTD X R ex).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K) t)
    _ (unitOf_wordCap_single_heq (plusTD X R ex) (𝐥𝐰) t ℓk hk) n hn hn' (plusML_row X R ex _ hbl ⟨n, hn⟩)
  have e : (fun k : ℕ => if k = 0 then n else n) = fun _ => n := funext fun _ => ite_self _
  rw [e] at hZ
  exact ⟨Z, hZ⟩

set_option maxHeartbeats 2000000 in
/-- **The genuine cap of a typed letter read at its input is forced with its readers.** -/
theorem plusCapT_forcedR (t : Letter) :
    ForcedR (𝐓𝐃) (𝐥𝐰) (Expr.comp (readsOn (S := (𝐓𝐃).signature)
      [(plusTD X R ex).lo (dualLetter t), (plusTD X R ex).lo t]) (plusCapW X R ex t)) := by
  have hF : Forced (𝐓𝐃) (𝐥𝐰) (wordCap (plusTD X R ex).lo 𝐜𝐚𝐩 [t]) :=
    SymPlGH.Record.Direct.forced_wordCap (R := 𝐓𝐃) (laws := 𝐥𝐰) (plusTD X R ex).lo
      ((plusTD X R ex).lo_dual_datum (f := rangeSection (routeLetters X).K)
        (conj := starRingEnd (routeLetters X).K.K)) (fun b => naturalCoupon_datumCap (R := 𝐓𝐃) (𝐥𝐰) b) [t]
  exact Or.inr (Or.inr ⟨isReadLayer_readsOn _, hF⟩)

/-- The permutations of the letters of the table. -/
local notation "𝐬" => tablePerm D DL DR C X.fixed X.finite

set_option maxHeartbeats 4000000 in
/-- **The typed crossing of a colour with an old letter is forced** (Lemma 14.51): at every right lift its typed image
is the natural typed crossing coupon after identities. -/
theorem plusCrossWordOne_forcedR (s : Bool) (y : Letter) (hy : y.1 ∈ (routeLetters X).oldLetters)
    {ew : OExpr (plusRD X R ex).signature (([y] ++ [colourAt X R s false]).map (plusLo X R ex))
      ((colourAt X R s false :: [y]).map (plusLo X R ex))}
    (hew : crossWordR X R ex s false false [y] = some ew) (κ : Equiv.Perm (ClassVariant D DL DR C))
    (hu : Expr.Untwisted (𝐓𝐋𝐔).σ ew) :
    ForcedR (𝐓𝐃) (𝐥𝐰) (LiftedLetters.typedImage (plusTypedImage X R ex) κ ew hu) := by
  have hmem : PlusKey.cross s false true false y ∈ plusKeysAt X R ex := by
    by_contra hm
    simp [crossWordR, crossOneR, hm] at hew
  have hyn : y.1 ∈ (routeKeyData X R).names := routeNames_old X R _ hy
  have hAn : (colourAt X R s false).1 ∈ (routeKeyData X R).names := (routeStrand_names X R s).1
  simp only [crossWordR, crossOneR, dite_eq_left_of_eq_true (eq_true hmem), Option.bind_some, Option.map_some,
    Option.some.injEq] at hew
  subst hew
  have hnat := (plusCrossR_laws X R ex s false y hy hmem (leftLift (𝐓𝐋𝐔).σ [] κ)).1
  have hσA : (𝐓𝐋𝐔).σ (plusLo X R ex (colourAt X R s false)) = 1 := plusX_σ_strand X R ex s _ rfl
  have hσy := plusX_σ_mem X R ex y hyn
  have hsig : (⟨_, _, LiftedLetters.typedImage (plusTypedImage X R ex) κ _ hu⟩ :
      Σ u v, OExpr (plusTDatum X R ex).signature u v) =
      ⟨_, _, Expr.comp (Expr.tensor
          (Expr.id [(plusTD X R ex).lo (typedLetter 𝐬 y ((𝐬 y)⁻¹ * leftLift (𝐓𝐋𝐔).σ [] κ))])
          (Expr.id [(plusTD X R ex).lo (typedLetter 𝐬 (colourAt X R s false)
            (𝐬 y * ((𝐬 y)⁻¹ * leftLift (𝐓𝐋𝐔).σ [] κ)))]))
        (Expr.tensor (u' := []) (v' := []) (castTarget (((plusTD X R ex).tableCoupon_output _).trans
            (plusCrossR_out X R ex s false y hyn hmem (leftLift (𝐓𝐋𝐔).σ [] κ)))
          (castSource (((plusTD X R ex).tableCoupon_input _).trans
            (plusCrossR_in X R ex s false y hyn hmem (leftLift (𝐓𝐋𝐔).σ [] κ)))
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
        refine Eq.trans ?_ ((sigma_castTarget _ _).trans (sigma_castSource _ _)).symm
        rw [show (plusTypedImage X R ex).coupon (leftLift (𝐓𝐋𝐔).σ (List.map (plusLo X R ex) []) κ)
            (keyCoupon X R ex (.cross s false true false y) hmem) =
          (plusTD X R ex).tableCoupon (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
            ((plusTypedCouponsOf X R ex).num (.inl (plusKeyIdx X R ex (.cross s false true false y) hmem,
              leftLift (𝐓𝐋𝐔).σ (List.map (plusLo X R ex) []) κ))) from routeTypedCoupon_table _ _ _]
        rfl
  exact transfer_sigma _ hsig.symm (forcedR_idPair_castCoupon (laws' := 𝐥𝐰) _ _ _ _ _ hnat)

set_option maxHeartbeats 4000000 in
/-- **The laws of a typed crossing of a colour with an old letter, its colour reader replaced by an identity** (Lemma
14.51): the read crossing `Y A → A Y` with the reader of its bounded read replaced by the identity of the colour is,
at every right lift, forced with its readers, carries the reader of the letter at every slot from its first input
letter to its last output letter, and has a right inverse at every consistent label. -/
theorem plusReadCrossId_laws (s : Bool) (y : Letter) (hy : y.1 ∈ (routeLetters X).oldLetters)
    {ew : OExpr (plusRD X R ex).signature (([y] ++ [colourAt X R s false]).map (plusLo X R ex))
      ((colourAt X R s false :: [y]).map (plusLo X R ex))}
    (hew : crossWordR X R ex s false false [y] = some ew) (κ : Equiv.Perm (ClassVariant D DL DR C))
    (h : Expr.Untwisted (𝐓𝐋𝐔).σ (Expr.comp ew (Expr.tensor (Expr.comp
      (Expr.id [plusLo X R ex (colourAt X R s false)]) (Expr.id [plusLo X R ex (colourAt X R s false)]))
      (Expr.id [plusLo X R ex y])))) :
    ForcedR (𝐓𝐃) (𝐥𝐰) (LiftedLetters.typedImage (plusTypedImage X R ex) κ _ h) ∧
      (∀ n : ℕ, SquareProp (𝐓𝐃) (𝐥𝐰) (optPos [some n, none]) (optPos [none, some n])
        _ _ (LiftedLetters.typedImage (plusTypedImage X R ex) κ _ h)) ∧
      RightInvProp (𝐓𝐃) (𝐥𝐰) _ _ (LiftedLetters.typedImage (plusTypedImage X R ex) κ _ h) := by
  obtain ⟨hsq, hW⟩ := crossWordOne_typed_laws X R ex s y hy hew κ h.1
  have hsT := sigma_typedImage_tensor (plusTypedImage X R ex) κ _ _ h.2
  have hone : ∀ ℓ, (𝐓𝐃).ConsistentNode (𝐥𝐰) (LiftedLetters.typedImage (plusTypedImage X R ex) κ _ h.2) ℓ →
      ∀ N : Matrix ((𝐓𝐃).Reg × WordIdx (𝐓𝐃).letterDim ((𝐓𝐋𝐔).word (List.map (plusLo X R ex) [colourAt X R s false, y])
        (leftLift (𝐓𝐋𝐔).σ (List.map (plusLo X R ex) [colourAt X R s false, y]) κ)))
        ((𝐓𝐃).Reg × WordIdx (𝐓𝐃).letterDim ((𝐓𝐋𝐔).word (([y] ++ [colourAt X R s false]).map (plusLo X R ex))
          (leftLift (𝐓𝐋𝐔).σ (([y] ++ [colourAt X R s false]).map (plusLo X R ex)) κ))) (routeLetters X).K.K,
      (𝐓𝐃).unitOf (𝐥𝐰) (LiftedLetters.typedImage (plusTypedImage X R ex) κ _ h.2) ℓ * N = N := by
    have key : ∀ {v : List (Fin (𝐓𝐃).letters)} (e : OExpr (𝐓𝐃).signature v v),
        (⟨_, _, e⟩ : Σ u v, OExpr (𝐓𝐃).signature u v) =
          ⟨_, _, Expr.tensor (Expr.comp (Expr.id (S := (𝐓𝐃).signature) ((𝐓𝐋𝐔).word [plusLo X R ex (colourAt X R s false)]
            (leftLift (𝐓𝐋𝐔).σ [plusLo X R ex (colourAt X R s false)]
              (leftLift (𝐓𝐋𝐔).σ [plusLo X R ex y] κ))))
            (Expr.id ((𝐓𝐋𝐔).word [plusLo X R ex (colourAt X R s false)]
            (leftLift (𝐓𝐋𝐔).σ [plusLo X R ex (colourAt X R s false)]
              (leftLift (𝐓𝐋𝐔).σ [plusLo X R ex y] κ)))))
            (Expr.id ((𝐓𝐋𝐔).word [plusLo X R ex y] (leftLift (𝐓𝐋𝐔).σ [plusLo X R ex y] κ)))⟩ →
        ∀ ℓ, (𝐓𝐃).ConsistentNode (𝐥𝐰) e ℓ → ∀ {γ : Type} [Fintype γ]
          (N : Matrix ((𝐓𝐃).Reg × WordIdx (𝐓𝐃).letterDim v) γ (routeLetters X).K.K),
          (𝐓𝐃).unitOf (𝐥𝐰) e ℓ * N = N := by
      intro v e he
      obtain ⟨a', ha⟩ : ∃ a', (𝐓𝐋𝐔).word [plusLo X R ex (colourAt X R s false)]
          (leftLift (𝐓𝐋𝐔).σ [plusLo X R ex (colourAt X R s false)]
            (leftLift (𝐓𝐋𝐔).σ [plusLo X R ex y] κ)) = [a'] := ⟨_, rfl⟩
      obtain ⟨b', hb⟩ : ∃ b', (𝐓𝐋𝐔).word [plusLo X R ex y] (leftLift (𝐓𝐋𝐔).σ [plusLo X R ex y] κ) = [b'] :=
        ⟨_, rfl⟩
      rw [ha, hb] at he
      cases he
      intro ℓ hc γ _ N
      rw [unitOf_idIdPair_one a' b' ℓ hc, Matrix.one_mul]
    exact fun ℓ hc N => key _ hsT ℓ hc N
  have hFT : ForcedR (𝐓𝐃) (𝐥𝐰) (LiftedLetters.typedImage (plusTypedImage X R ex) κ _ h.2) :=
    transfer_sigma (fun _ _ e => ForcedR (𝐓𝐃) (𝐥𝐰) e) hsT.symm
      (forcedR_tensor_of (forcedR_comp_of (forcedR_id' _) (forcedR_id' _)) (forcedR_id' _))
  have hU : ∀ ℓ, (𝐓𝐃).ConsistentNode (𝐥𝐰) (LiftedLetters.typedImage (plusTypedImage X R ex) κ _ h) ℓ →
      (𝐓𝐃).unitOf (𝐥𝐰) (LiftedLetters.typedImage (plusTypedImage X R ex) κ _ h) ℓ =
        (𝐓𝐃).unitOf (𝐥𝐰) (LiftedLetters.typedImage (plusTypedImage X R ex) κ ew h.1) ℓ.2.1 := fun ℓ hc => by
    exact ((𝐓𝐃).unitOf_comp (𝐥𝐰) (LiftedLetters.typedImage (plusTypedImage X R ex) κ ew h.1)
      (LiftedLetters.typedImage (plusTypedImage X R ex) κ _ h.2) ℓ hc).trans (hone ℓ.2.2 hc.2.1 _)
  refine ⟨forcedR_comp_of (plusCrossWordOne_forcedR X R ex s y hy hew κ h.1) hFT, fun n ℓ hc => ?_,
    fun ℓ hc => ?_⟩
  · rw [hU ℓ hc]
    exact hsq n ℓ.2.1 hc.1
  · rw [hU ℓ hc]
    exact hW ℓ.2.1 hc.1

/-- The typed letter of a letter of the expansion at a lift. -/
local notation "𝐭𝐋" => routeTypedLetter (routeKeyData X R).names (routePerm X)

/-- A letter whose letters at every lift are lines has a typed letter that is a line. -/
theorem plus_isLine_typed {y : Letter} (hy : ∀ l, (plusML X R ex).isLine ((𝐓𝐋𝐔).lo l (plusLo X R ex y)))
    (l : Equiv.Perm (ClassVariant D DL DR C)) : (plusML X R ex).isLine ((plusTD X R ex).lo (𝐭𝐋 y l)) := by
  rw [← plusX_lo_typed X R ex y l]
  exact hy l

/-- The dual of the typed letter of a letter is a line when the letters of the dual letter at every lift are. -/
theorem plus_isLine_typed_dual {y : Letter}
    (hy' : ∀ l, (plusML X R ex).isLine ((𝐓𝐋𝐔).lo l (plusLo X R ex (dualLetter y))))
    (l : Equiv.Perm (ClassVariant D DL DR C)) :
    (plusML X R ex).isLine ((plusTD X R ex).lo (dualLetter (𝐭𝐋 y l))) := by
  rw [← routeTypedLetter_dual (plusTD X R ex) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex) (tablePerm_dual D DL DR C X.fixed X.finite) y l,
    ← plusX_lo_typed X R ex]
  exact hy' _

/-- The datum dual of the typed letter of a letter is a line when the letters of the dual letter are. -/
theorem plus_isLine_typed_datumDual {y : Letter}
    (hy' : ∀ l, (plusML X R ex).isLine ((𝐓𝐋𝐔).lo l (plusLo X R ex (dualLetter y))))
    (l : Equiv.Perm (ClassVariant D DL DR C)) :
    (plusML X R ex).isLine ((𝐓𝐃).dual ((plusTD X R ex).lo (𝐭𝐋 y l))) := by
  rw [← (plusTD X R ex).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K)]
  exact plus_isLine_typed_dual X R ex hy' l

/-- **The colour passing a letter from its left at `D⁺`, its colour reader replaced**: the bent crossing of the read cup
of `x`, the crossing of the colour `A` of the side `s` with the dual letter, its colour reader replaced by an identity, and
the read cap of `x`. -/
abbrev plusXR (x : Letter) (s : Bool)
    (ew : OExpr (plusRD X R ex).signature (([dualLetter x] ++ [colourAt X R s false]).map (plusLo X R ex))
      ((colourAt X R s false :: [dualLetter x]).map (plusLo X R ex))) :
    OExpr (plusRD X R ex).signature (([] ++ ([plusLo X R ex (colourAt X R s false)] ++ [plusLo X R ex x])) ++ [])
      ([plusLo X R ex x] ++ [plusLo X R ex (colourAt X R s false)]) :=
  crossRightX (crossPinvX (plusRC X R ex x)
    (Expr.comp ew (Expr.tensor (Expr.comp (Expr.id [plusLo X R ex (colourAt X R s false)])
      (Expr.id [plusLo X R ex (colourAt X R s false)])) (Expr.id [plusLo X R ex (dualLetter x)])))
    (plusRK X R ex x))

set_option maxHeartbeats 4000000 in
/-- **The typed colour passing a letter from its left carries the reader of the letter and factors** (Lemma 14.51): at
every right lift `κ`, at labels whose readers all read `j`, the typed `plusXR` carries the reader of the letter at `j`
from its last input letter to its first output letter, and these readers factor through it; the letter and its dual
are lines and the dual letter is old. -/
theorem plusXR_crossXFac (x : Letter) (s : Bool) (hy : (dualLetter x).1 ∈ (routeLetters X).oldLetters)
    {ew : OExpr (plusRD X R ex).signature (([dualLetter x] ++ [colourAt X R s false]).map (plusLo X R ex))
      ((colourAt X R s false :: [dualLetter x]).map (plusLo X R ex))}
    (hew : crossWordR X R ex s false false [dualLetter x] = some ew)
    (hx : ∀ l, (plusML X R ex).isLine ((𝐓𝐋𝐔).lo l (plusLo X R ex x)))
    (hx' : ∀ l, (plusML X R ex).isLine ((𝐓𝐋𝐔).lo l (plusLo X R ex (dualLetter x))))
    (κ : Equiv.Perm (ClassVariant D DL DR C)) (hE : Expr.Untwisted (𝐓𝐋𝐔).σ
      (Expr.comp ew (Expr.tensor (Expr.comp (Expr.id [plusLo X R ex (colourAt X R s false)])
        (Expr.id [plusLo X R ex (colourAt X R s false)])) (Expr.id [plusLo X R ex (dualLetter x)])))) (j : ℕ) :
    ∀ ℓ, (𝐓𝐃).ConsistentNode (𝐥𝐰) (LiftedLetters.typedImage (plusTypedImage X R ex) κ (plusXR X R ex x s ew)
        (untwisted_crossRightX (untwisted_crossPinvX (untwisted_plusRC X R ex x) hE (untwisted_plusRK X R ex x)))) ℓ →
      CrossAllReads j (LiftedLetters.typedImage (plusTypedImage X R ex) κ (plusXR X R ex x s ew)
        (untwisted_crossRightX (untwisted_crossPinvX (untwisted_plusRC X R ex x) hE (untwisted_plusRK X R ex x)))) ℓ →
      CrossXFac (𝐥𝐰) (optPos [none, some j]) (optPos [some j, none])
        (LiftedLetters.typedImage (plusTypedImage X R ex) κ (plusXR X R ex x s ew)
          (untwisted_crossRightX (untwisted_crossPinvX (untwisted_plusRC X R ex x) hE (untwisted_plusRK X R ex x))))
        ℓ := by
  obtain ⟨pinvS, hp1, hp2⟩ := exists_sigma_typedImage_crossRightX_plus X R ex x (colourAt X R s false)
    (colourAt X R s false) s s rfl rfl _ κ
    (untwisted_crossPinvX (untwisted_plusRC X R ex x) hE (untwisted_plusRK X R ex x))
  obtain ⟨rcS, ES, rkS, h1, h2, h3, h4⟩ := exists_sigma_typedImage_crossPinvX_plus X R ex x (colourAt X R s false)
    (colourAt X R s false) s s rfl rfl (plusRC X R ex x) _ (plusRK X R ex x) (leftLift (𝐓𝐋𝐔).σ [] κ)
    (untwisted_plusRC X R ex x) hE (untwisted_plusRK X R ex x)
  set ρc := leftLift (𝐓𝐋𝐔).σ ([plusLo X R ex (colourAt X R s false)] ++ [plusLo X R ex x]) (leftLift (𝐓𝐋𝐔).σ [] κ)
  set ρk := leftLift (𝐓𝐋𝐔).σ ([x].map (plusLo X R ex)) (leftLift (𝐓𝐋𝐔).σ [] κ)
  have hrc : (⟨_, _, rcS⟩ : Σ u v, OExpr (𝐓𝐃).signature u v) =
      ⟨_, _, Expr.comp (plusCupW X R ex (𝐭𝐋 x ρc)) (readsOn (S := (𝐓𝐃).signature)
        [(plusTD X R ex).lo (𝐭𝐋 x ρc), (plusTD X R ex).lo (dualLetter (𝐭𝐋 x ρc))])⟩ :=
    h1.trans (sigma_typedImage_plusRC X R ex x ρc)
  have hrk : (⟨_, _, rkS⟩ : Σ u v, OExpr (𝐓𝐃).signature u v) =
      ⟨_, _, Expr.comp (readsOn (S := (𝐓𝐃).signature)
        [(plusTD X R ex).lo (dualLetter (𝐭𝐋 x ρk)), (plusTD X R ex).lo (𝐭𝐋 x ρk)]) (plusCapW X R ex (𝐭𝐋 x ρk))⟩ :=
    h3.trans (sigma_typedImage_plusRK X R ex x (leftLift (𝐓𝐋𝐔).σ [] κ))
  obtain ⟨hF, hsq, hW⟩ := plusReadCrossId_laws X R ex s (dualLetter x) hy hew
    (leftLift (𝐓𝐋𝐔).σ [plusLo X R ex x] (leftLift (𝐓𝐋𝐔).σ [] κ)) hE
  have hFE := transfer_sigma (fun _ _ e => ForcedR (𝐓𝐃) (𝐥𝐰) e) h2.symm hF
  have hsqE : ∀ n : ℕ, SquareProp (𝐓𝐃) (𝐥𝐰) (optPos [some n, none]) (optPos [none, some n]) _ _ ES :=
    fun n => transfer_sigma (fun u v e => SquareProp (𝐓𝐃) (𝐥𝐰) (optPos [some n, none]) (optPos [none, some n]) u v e)
      h2.symm (hsq n)
  have hWE := transfer_sigma (fun u v e => RightInvProp (𝐓𝐃) (𝐥𝐰) u v e) h2.symm hW
  have key := crossXFac_crossRightPinv_sigma pinvS rcS ES rkS (hp1.trans h4) _ hrc _ hrk
    (plusCupT_kill X R ex _) (plusCupT_factor X R ex _ (plus_isLine_typed X R ex hx ρc)
      (plus_isLine_typed_datumDual X R ex hx' ρc))
    hFE hsqE hWE (plusCapT_kill X R ex _) (plusCapT_rightInvIn X R ex _ (plus_isLine_typed_dual X R ex hx' ρk))
    (plusCapT_forcedR X R ex _) j
  exact transfer_sigma (fun _ _ e => ∀ ℓ, (𝐓𝐃).ConsistentNode (𝐥𝐰) e ℓ → CrossAllReads j e ℓ →
    CrossXFac (𝐥𝐰) (optPos [none, some j]) (optPos [some j, none]) e ℓ) hp2.symm key

end Laws

end SymPlGH.Paper.Section14Record
