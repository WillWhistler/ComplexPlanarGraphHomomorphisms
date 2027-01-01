module

public import SymPlGH.Paper.Section14PlusDiscRuleShapesC2CrossLeavesPlus

/-!
# The read crossing of a colour with one letter (Lemma 14.51)

The crossing of the colour of a side with one letter from the right, as an entry of the table of the expansion
`D⁺`, is the read crossing `crossReadR`: the crossing itself (`crossWordR`, the crossing coupon between identities),
then the bounded read of the colour beside the identity of the letter. At a consistent label the bounded read beside an
identity is the reader of the colour at the slot of its label (`unitOf_boundedRead_tensor`), so the value at the unit
of a read crossing is that reader times the value of the crossing (`unitOf_comp_boundedRead`).

At the typed datum the crossing of the colour with one letter is, up to its words, the typed crossing coupon between
identities (`sigma_typedImage_crossWordOne`), so it carries the reader of the travelling letter at every slot and has a
right inverse at the unit (`crossWordOne_typed_laws`, from `plusCrossR_laws`). Hence the typed read crossing has the
value at the unit `Sel_colour(k) · U` with `U` the value of the typed crossing, which squares the readers of the
travelling letter and has a right inverse (`typedReadCross_laws`), and it is forced up to its reader layer
(`forcedR_readCross`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs

open Matrix SymPlGH.Evaluation.Odd.Record RecordDatum SymPlGH.Record.Direct
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

section Generic

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- The first-factor extension by the empty word is the matrix itself, on two-letter words. -/
theorem firstOnR_nil_pair {a b c d : Fin R.letters}
    (M : Matrix (R.Reg × WordIdx R.letterDim [c, d]) (R.Reg × WordIdx R.letterDim [a, b]) L.K) :
    (firstOnR M (WordIdx R.letterDim [])).submatrix (catEquiv [c, d] []) (catEquiv [a, b] []) = M := by
  ext ⟨r, c₁, d₁, u₁⟩ ⟨r', a₁, b₁, u₂⟩
  cases u₁
  cases u₂
  simp [firstOnR, appendEquiv]

/-- **The bounded read of a letter beside an identity is the reader at the slot of its label** (Lemma 14.51, the
bounded read of the colour after a crossing). -/
theorem unitOf_boundedRead_tensor (a b : Fin R.letters)
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.tensor (boundedRead (S := R.signature) a) (Expr.id [b])))
    (hc : R.ConsistentNode laws (Expr.tensor (boundedRead (S := R.signature) a) (Expr.id [b])) ℓ) :
    R.unitOf laws (Expr.tensor (boundedRead (S := R.signature) a) (Expr.id [b])) ℓ =
      R.selAtO laws [a, b] (optPos [some (ℓ.2.1.2.2.2 : ℕ), none]) := by
  rw [R.unitOf_tensor_id_right laws _ [b] ℓ hc, selAtO_pair_some_none]
  unfold boundedRead
  rw [R.unitOf_comp laws _ _ ℓ.2.1 hc.1, R.unitOf_read laws a _ hc.1.2.1, R.unitOf_id laws [a] _ hc.1.1,
    Matrix.mul_one]
  ext ⟨r, a₁, b₁, u₁⟩ ⟨r', a₂, b₂, u₂⟩
  cases u₁
  cases u₂
  simp [firstOnR, firstOn, appendEquiv, wordReader, RecordDatum.readerAt]

/-- **The value at the unit of a crossing followed by the bounded read of its output colour** is the reader of the
colour at the slot of the label of the read times the value of the crossing. -/
theorem unitOf_comp_boundedRead {u : List (Fin R.letters)} {a b : Fin R.letters} (Ew : OExpr R.signature u [a, b])
    (ℓ : Expr.Labels R.Perms R.readerCount
      (Expr.comp Ew (Expr.tensor (boundedRead (S := R.signature) a) (Expr.id [b]))))
    (hc : R.ConsistentNode laws (Expr.comp Ew (Expr.tensor (boundedRead (S := R.signature) a) (Expr.id [b]))) ℓ) :
    R.unitOf laws (Expr.comp Ew (Expr.tensor (boundedRead (S := R.signature) a) (Expr.id [b]))) ℓ =
      R.selAtO laws [a, b] (optPos [some (ℓ.2.2.2.1.2.2.2 : ℕ), none]) * R.unitOf laws Ew ℓ.2.1 := by
  rw [R.unitOf_comp laws _ _ ℓ hc, unitOf_boundedRead_tensor laws a b _ hc.2.1]

/-- A tensor product with the empty identity keeps a square, on two-letter words. -/
theorem squareProp_tensor_idNil {a b c d : Fin R.letters} (Y : OExpr R.signature [a, b] [c, d])
    (p p' : ℕ → Option ℕ) (hY : SquareProp R laws p p' _ _ Y) :
    SquareProp R laws p p' _ _ (Expr.tensor Y (Expr.id [])) := fun ℓ hc => by
  rw [R.unitOf_tensor_id_right laws Y [] ℓ hc, firstOnR_nil_pair]
  exact hY _ hc.1

/-- A tensor product with the empty identity keeps a right inverse, on two-letter words. -/
theorem rightInvProp_tensor_idNil {a b c d : Fin R.letters} (Y : OExpr R.signature [a, b] [c, d])
    (hY : RightInvProp R laws _ _ Y) : RightInvProp R laws _ _ (Expr.tensor Y (Expr.id [])) := fun ℓ hc => by
  obtain ⟨W, hW⟩ := hY _ hc.1
  exact ⟨W, by rw [R.unitOf_tensor_id_right laws Y [] ℓ hc, firstOnR_nil_pair]; exact hW⟩

/-- The identities of two letters have the value one at the unit. -/
theorem unitOf_id_pair (a b : Fin R.letters)
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.tensor (Expr.id (S := R.signature) [a]) (Expr.id [b])))
    (hc : R.ConsistentNode laws (Expr.tensor (Expr.id (S := R.signature) [a]) (Expr.id [b])) ℓ) :
    R.unitOf laws (Expr.tensor (Expr.id (S := R.signature) [a]) (Expr.id [b])) ℓ = 1 := by
  rw [R.unitOf_tensor_id_left laws [a] _ ℓ hc, R.unitOf_id laws [b] _ hc.2.1, passOnR_one]
  exact Matrix.submatrix_one_equiv _

/-- A map after the identities of two letters keeps a square. -/
theorem squareProp_comp_idPair {a b c d : Fin R.letters} (Y : OExpr R.signature [a, b] [c, d])
    (p p' : ℕ → Option ℕ) (hY : SquareProp R laws p p' _ _ Y) :
    SquareProp R laws p p' _ _ (Expr.comp (Expr.tensor (Expr.id [a]) (Expr.id [b])) Y) := fun ℓ hc => by
  rw [R.unitOf_comp laws _ _ ℓ hc, unitOf_id_pair laws a b _ hc.1, Matrix.mul_one]
  exact hY _ hc.2.1

/-- A map after the identities of two letters keeps a right inverse. -/
theorem rightInvProp_comp_idPair {a b c d : Fin R.letters} (Y : OExpr R.signature [a, b] [c, d])
    (hY : RightInvProp R laws _ _ Y) :
    RightInvProp R laws _ _ (Expr.comp (Expr.tensor (Expr.id [a]) (Expr.id [b])) Y) := fun ℓ hc => by
  obtain ⟨W, hW⟩ := hY _ hc.2.1
  exact ⟨W, by rw [R.unitOf_comp laws _ _ ℓ hc, unitOf_id_pair laws a b _ hc.1, Matrix.mul_one]; exact hW⟩

end Generic


section Cast

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n} {H : Type} [Group H]
  {T : LiftedLetters R n H} {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  (I : T.CouponImage mat)

/-- The typed image of a source cast, with its words, at the untwisting read through the cast. -/
theorem sigma_typedImage_castSrc (ρ : H) {u u' v : List (Fin n)} (hu : u = u') (e : OExpr S u v)
    (h : Expr.Untwisted T.σ (castSource hu e)) :
    (⟨_, _, LiftedLetters.typedImage I ρ (castSource hu e) h⟩ : Σ u v, OExpr R.signature u v) =
      ⟨_, _, LiftedLetters.typedImage I ρ e ((untwisted_castSource hu e).mp h)⟩ := by
  rw [typedImage_castSource]
  exact sigma_castSource _ _

/-- The typed image of a target cast, with its words, at the untwisting read through the cast. -/
theorem sigma_typedImage_castTgt (ρ : H) {u v v' : List (Fin n)} (hv : v = v') (e : OExpr S u v)
    (h : Expr.Untwisted T.σ (castTarget hv e)) :
    (⟨_, _, LiftedLetters.typedImage I ρ (castTarget hv e) h⟩ : Σ u v, OExpr R.signature u v) =
      ⟨_, _, LiftedLetters.typedImage I ρ e ((untwisted_castTarget hv e).mp h)⟩ := by
  rw [typedImage_castTarget]
  exact sigma_castTarget _ _

/-- **The value at the unit of the typed bounded read beside an identity** is a reader of its first letter. -/
theorem typedImage_boundedRead_reader (ρ : H) (a b : Fin n)
    (h : Expr.Untwisted T.σ (Expr.tensor (boundedRead (S := S) a) (Expr.id [b]))) (laws : R.Laws)
    (ℓ : Expr.Labels R.Perms R.readerCount
      (LiftedLetters.typedImage I ρ (Expr.tensor (boundedRead (S := S) a) (Expr.id [b])) h))
    (hc : R.ConsistentNode laws (LiftedLetters.typedImage I ρ (Expr.tensor (boundedRead (S := S) a) (Expr.id [b])) h) ℓ) :
    ∃ k : ℕ, R.unitOf laws (LiftedLetters.typedImage I ρ (Expr.tensor (boundedRead (S := S) a) (Expr.id [b])) h) ℓ =
      R.selAtO laws (T.word [a, b] (leftLift T.σ [a, b] ρ)) (optPos [some k, none]) := by
  have hs := sigma_typedImage_tensor I ρ (boundedRead (S := S) a) (Expr.id [b]) h
  have key : ∀ {v : List (Fin R.letters)} (e : OExpr R.signature v v),
      (⟨_, _, e⟩ : Σ u v, OExpr R.signature u v) =
        ⟨_, _, Expr.tensor (boundedRead (S := R.signature) (T.lo (leftLift T.σ [a] (leftLift T.σ [b] ρ)) a))
          (Expr.id (T.word [b] (leftLift T.σ [b] ρ)))⟩ →
      ∀ ℓ, R.ConsistentNode laws e ℓ → ∃ k : ℕ, R.unitOf laws e ℓ = R.selAtO laws v (optPos [some k, none]) := by
    intro v e he
    obtain ⟨b', hb⟩ : ∃ b', T.word [b] (leftLift T.σ [b] ρ) = [b'] := ⟨_, rfl⟩
    rw [hb] at he
    cases he
    intro ℓ hc
    exact ⟨_, unitOf_boundedRead_tensor laws _ b' ℓ hc⟩
  exact key _ hs ℓ hc

/-- The typed image of an identity is the identity of the typed word. -/
theorem sigma_typedImage_id' (ρ : H) (w : List (Fin n)) (h : Expr.Untwisted T.σ (Expr.id (S := S) w)) :
    (⟨_, _, LiftedLetters.typedImage I ρ (Expr.id (S := S) w) h⟩ : Σ u v, OExpr R.signature u v) =
      ⟨_, _, Expr.id (T.word w (leftLift T.σ w ρ))⟩ := rfl

/-- **The value at the unit of the typed identities of two letters is one.** -/
theorem typedImage_idPair_one (ρ : H) (a b : Fin n)
    (h : Expr.Untwisted T.σ (Expr.tensor (Expr.id (S := S) [a]) (Expr.id [b]))) (laws : R.Laws)
    (ℓ : Expr.Labels R.Perms R.readerCount
      (LiftedLetters.typedImage I ρ (Expr.tensor (Expr.id (S := S) [a]) (Expr.id [b])) h))
    (hc : R.ConsistentNode laws (LiftedLetters.typedImage I ρ (Expr.tensor (Expr.id (S := S) [a]) (Expr.id [b])) h) ℓ) :
    R.unitOf laws (LiftedLetters.typedImage I ρ (Expr.tensor (Expr.id (S := S) [a]) (Expr.id [b])) h) ℓ = 1 := by
  have hs := sigma_typedImage_tensor I ρ (Expr.id (S := S) [a]) (Expr.id [b]) h
  have key : ∀ {v : List (Fin R.letters)} (e : OExpr R.signature v v),
      (⟨_, _, e⟩ : Σ u v, OExpr R.signature u v) =
        ⟨_, _, Expr.tensor (Expr.id (S := R.signature) (T.word [a] (leftLift T.σ [a] (leftLift T.σ [b] ρ))))
          (Expr.id (T.word [b] (leftLift T.σ [b] ρ)))⟩ →
      ∀ ℓ, R.ConsistentNode laws e ℓ → R.unitOf laws e ℓ = 1 := by
    intro v e he
    obtain ⟨a', ha⟩ : ∃ a', T.word [a] (leftLift T.σ [a] (leftLift T.σ [b] ρ)) = [a'] := ⟨_, rfl⟩
    obtain ⟨b', hb⟩ : ∃ b', T.word [b] (leftLift T.σ [b] ρ) = [b'] := ⟨_, rfl⟩
    rw [ha, hb] at he
    cases he
    intro ℓ hc
    exact unitOf_id_pair laws a' b' ℓ hc
  exact key _ hs ℓ hc

/-- **The typed image of a coupon retyped along its words is its typed coupon**, with its words. -/
theorem sigma_typedImage_castCoupon (ρ : H) (k : Fin S.coupons) {u v : List (Fin n)} (h₁ : S.output k = v)
    (h₂ : S.input k = u) (h : Expr.Untwisted T.σ (castTarget h₁ (castSource h₂ (Expr.coupon (S := S) k)))) :
    (⟨_, _, LiftedLetters.typedImage I ρ (castTarget h₁ (castSource h₂ (Expr.coupon (S := S) k))) h⟩ :
        Σ u v, OExpr R.signature u v) = ⟨_, _, Expr.coupon (S := R.signature) (I.coupon ρ k)⟩ := by
  subst h₁ h₂
  exact sigma_typedImage_coupon I ρ k h

end Cast

end SymPlGH.Paper.StepsDiscs

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.StepsDiscs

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
/-- The permutations of the letters of the table. -/
local notation "𝐬" => tablePerm D DL DR C X.fixed X.finite

/-- The permutation of a letter of the names is its permutation in the table. -/
theorem plusX_σ_mem (y : Letter) (hy : y.1 ∈ (routeKeyData X R).names) : (𝐓𝐋𝐔).σ (plusLo X R ex y) = 𝐬 y := by
  rw [routeLifted_σ_lo_canon (plusTD X R ex) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
    (routePerm X) (plusCore X R ex) y, canonLetter_of_mem X R hy]

/-- A letter of the names at a lift is the letter of the typed datum of its typed letter. -/
theorem plusX_lo_mem (y : Letter) (hy : y.1 ∈ (routeKeyData X R).names) (l : Equiv.Perm (ClassVariant D DL DR C)) :
    (𝐓𝐋𝐔).lo l (plusLo X R ex y) = (plusTD X R ex).lo (typedLetter 𝐬 y l) := by
  rw [plusX_lo_typed]
  show (plusTD X R ex).lo (typedLetter 𝐬 (canonLetter (routeKeyData X R).names y) l) = _
  rw [canonLetter_of_mem X R hy]


set_option linter.constructorNameAsVariable false in
set_option maxHeartbeats 1000000 in
/-- **The typed crossing of a colour with one letter carries the reader of the letter and has a right inverse**
(Lemma 14.51): the crossing `crossWordR` of the colour of a side with an old letter `y`, read at a right lift, is up to
its words the typed crossing coupon of `plusCrossR_laws` between identities, so it carries the reader of `y` at every
slot from its first input letter to its last output letter and has a right inverse at the unit. -/
theorem crossWordOne_typed_laws (s : Bool) (y : Letter) (hy : y.1 ∈ (routeLetters X).oldLetters)
    {ew : OExpr (plusRD X R ex).signature (([y] ++ [colourAt X R s false]).map (plusLo X R ex))
      ((colourAt X R s false :: [y]).map (plusLo X R ex))}
    (hew : crossWordR X R ex s false false [y] = some ew) (κ : Equiv.Perm (ClassVariant D DL DR C))
    (hu : Expr.Untwisted (𝐓𝐋𝐔).σ ew) :
    (∀ n : ℕ, SquareProp (plusTDatum X R ex) (plusTD_laws X R ex) (optPos [some n, none]) (optPos [none, some n])
      _ _ (LiftedLetters.typedImage (plusTypedImage X R ex) κ ew hu)) ∧
      RightInvProp (plusTDatum X R ex) (plusTD_laws X R ex) _ _
        (LiftedLetters.typedImage (plusTypedImage X R ex) κ ew hu) := by
  have hmem : PlusKey.cross s false true false y ∈ plusKeysAt X R ex := by
    by_contra hm
    simp [crossWordR, crossOneR, hm] at hew
  have hyn : y.1 ∈ (routeKeyData X R).names := routeNames_old X R _ hy
  have hAn : (colourAt X R s false).1 ∈ (routeKeyData X R).names := (routeStrand_names X R s).1
  simp only [crossWordR, crossOneR, dite_eq_left_of_eq_true (eq_true hmem), Option.bind_some, Option.map_some, Option.some.injEq] at hew
  subst hew
  obtain ⟨-, hsq, hW⟩ := plusCrossR_laws X R ex s false y hy hmem (leftLift (𝐓𝐋𝐔).σ [] κ)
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
        (plusTD X R ex).lo (typedLetter 𝐬 (colourAt X R s false) (𝐬 y * ((𝐬 y)⁻¹ * leftLift (𝐓𝐋𝐔).σ [] κ)))]) (v₁' := [(plusTD X R ex).lo (typedLetter 𝐬 (colourAt X R s false) ((𝐬 y)⁻¹ * leftLift (𝐓𝐋𝐔).σ [] κ)),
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
  have hsqC : ∀ n : ℕ, SquareProp (plusTDatum X R ex) (plusTD_laws X R ex) (optPos [some n, none])
      (optPos [none, some n]) _ _ _ := fun n =>
    squareProp_comp_idPair (plusTD_laws X R ex) _ _ _ (squareProp_tensor_idNil (plusTD_laws X R ex) _ _ _ (hsq n))
  have hWC := rightInvProp_comp_idPair (plusTD_laws X R ex) _ (rightInvProp_tensor_idNil (plusTD_laws X R ex) _ hW)
  exact ⟨fun n => transfer_sigma _ hsig.symm (hsqC n), transfer_sigma _ hsig.symm hWC⟩

/-- **The value at the unit of a typed read crossing** (Lemma 14.51): at a consistent label, the reader of the output
colour at the slot of the label of its bounded read times the value at the unit of the typed crossing, the component of
the label at the crossing. -/
theorem typedReadCross_decomp (s : Bool) (y : Letter)
    (ew : OExpr (plusRD X R ex).signature (([y] ++ [colourAt X R s false]).map (plusLo X R ex))
      ((colourAt X R s false :: [y]).map (plusLo X R ex))) (κ : Equiv.Perm (ClassVariant D DL DR C))
    (h : Expr.Untwisted (𝐓𝐋𝐔).σ (Expr.comp ew (Expr.tensor (boundedRead (plusLo X R ex (colourAt X R s false)))
      (Expr.id ([y].map (plusLo X R ex))))))
    (ℓ : Expr.Labels (plusTDatum X R ex).Perms (plusTDatum X R ex).readerCount
      (LiftedLetters.typedImage (plusTypedImage X R ex) κ _ h))
    (hc : (plusTDatum X R ex).ConsistentNode (plusTD_laws X R ex)
      (LiftedLetters.typedImage (plusTypedImage X R ex) κ _ h) ℓ) :
    ∃ k : ℕ, (plusTDatum X R ex).unitOf (plusTD_laws X R ex) (LiftedLetters.typedImage (plusTypedImage X R ex) κ _ h) ℓ =
      (plusTDatum X R ex).selAtO (plusTD_laws X R ex)
          ((𝐓𝐋𝐔).word ((colourAt X R s false :: [y]).map (plusLo X R ex))
            (leftLift (𝐓𝐋𝐔).σ ((colourAt X R s false :: [y]).map (plusLo X R ex)) κ)) (optPos [some k, none]) *
        (plusTDatum X R ex).unitOf (plusTD_laws X R ex) (LiftedLetters.typedImage (plusTypedImage X R ex) κ ew h.1)
          ℓ.2.1 := by
  obtain ⟨k, hk⟩ := typedImage_boundedRead_reader (plusTypedImage X R ex) κ _ _ h.2 (plusTD_laws X R ex) ℓ.2.2 hc.2.1
  refine ⟨k, ((plusTDatum X R ex).unitOf_comp (plusTD_laws X R ex)
    (LiftedLetters.typedImage (plusTypedImage X R ex) κ ew h.1)
    (LiftedLetters.typedImage (plusTypedImage X R ex) κ _ h.2) ℓ hc).trans
      (congrArg (fun M => M * (plusTDatum X R ex).unitOf (plusTD_laws X R ex)
        (LiftedLetters.typedImage (plusTypedImage X R ex) κ ew h.1) ℓ.2.1) hk)⟩

/-- **The laws of a typed read crossing of a colour with an old letter** (Lemma 14.51): at a consistent label its
value at the unit is `Sel_colour(k) · UX`, with `UX` the value at the unit of the typed crossing (the component of the
label), which carries the reader of the letter at every slot and has a right inverse at every consistent label (in
particular at the component `ℓ.2.1`). -/
theorem typedReadCross_laws (s : Bool) (y : Letter) (hy : y.1 ∈ (routeLetters X).oldLetters)
    {ew : OExpr (plusRD X R ex).signature (([y] ++ [colourAt X R s false]).map (plusLo X R ex))
      ((colourAt X R s false :: [y]).map (plusLo X R ex))}
    (hew : crossWordR X R ex s false false [y] = some ew) (κ : Equiv.Perm (ClassVariant D DL DR C))
    (h : Expr.Untwisted (𝐓𝐋𝐔).σ (Expr.comp ew (Expr.tensor (boundedRead (plusLo X R ex (colourAt X R s false)))
      (Expr.id ([y].map (plusLo X R ex))))))
    (ℓ : Expr.Labels (plusTDatum X R ex).Perms (plusTDatum X R ex).readerCount
      (LiftedLetters.typedImage (plusTypedImage X R ex) κ _ h))
    (hc : (plusTDatum X R ex).ConsistentNode (plusTD_laws X R ex)
      (LiftedLetters.typedImage (plusTypedImage X R ex) κ _ h) ℓ) :
    ∃ k : ℕ, (plusTDatum X R ex).unitOf (plusTD_laws X R ex) (LiftedLetters.typedImage (plusTypedImage X R ex) κ _ h) ℓ =
      (plusTDatum X R ex).selAtO (plusTD_laws X R ex)
          ((𝐓𝐋𝐔).word ((colourAt X R s false :: [y]).map (plusLo X R ex))
            (leftLift (𝐓𝐋𝐔).σ ((colourAt X R s false :: [y]).map (plusLo X R ex)) κ)) (optPos [some k, none]) *
        (plusTDatum X R ex).unitOf (plusTD_laws X R ex) (LiftedLetters.typedImage (plusTypedImage X R ex) κ ew h.1)
          ℓ.2.1 ∧
      (∀ n : ℕ, SquareProp (plusTDatum X R ex) (plusTD_laws X R ex) (optPos [some n, none]) (optPos [none, some n])
        _ _ (LiftedLetters.typedImage (plusTypedImage X R ex) κ ew h.1)) ∧
      RightInvProp (plusTDatum X R ex) (plusTD_laws X R ex) _ _
        (LiftedLetters.typedImage (plusTypedImage X R ex) κ ew h.1) := by
  obtain ⟨k, hk⟩ := typedReadCross_decomp X R ex s y ew κ h ℓ hc
  obtain ⟨hsq, hW⟩ := crossWordOne_typed_laws X R ex s y hy hew κ h.1
  exact ⟨k, hk, hsq, hW⟩

/-- **The laws of a typed crossing of a colour with an old letter followed by the identity of the colour** (Lemma
14.51, the read crossing with its colour turn summed to the identity): at a consistent label its value at the unit is
the value at the unit `UX` of the typed crossing (the component of the label), which carries the reader of the letter
at every slot and has a right inverse. -/
theorem typedReadCross_laws_id (s : Bool) (y : Letter) (hy : y.1 ∈ (routeLetters X).oldLetters)
    {ew : OExpr (plusRD X R ex).signature (([y] ++ [colourAt X R s false]).map (plusLo X R ex))
      ((colourAt X R s false :: [y]).map (plusLo X R ex))}
    (hew : crossWordR X R ex s false false [y] = some ew) (κ : Equiv.Perm (ClassVariant D DL DR C))
    (h : Expr.Untwisted (𝐓𝐋𝐔).σ (Expr.comp ew (Expr.tensor (Expr.id [plusLo X R ex (colourAt X R s false)])
      (Expr.id [plusLo X R ex y]))))
    (ℓ : Expr.Labels (plusTDatum X R ex).Perms (plusTDatum X R ex).readerCount
      (LiftedLetters.typedImage (plusTypedImage X R ex) κ _ h))
    (hc : (plusTDatum X R ex).ConsistentNode (plusTD_laws X R ex)
      (LiftedLetters.typedImage (plusTypedImage X R ex) κ _ h) ℓ) :
    (plusTDatum X R ex).unitOf (plusTD_laws X R ex) (LiftedLetters.typedImage (plusTypedImage X R ex) κ _ h) ℓ =
        (plusTDatum X R ex).unitOf (plusTD_laws X R ex) (LiftedLetters.typedImage (plusTypedImage X R ex) κ ew h.1)
          ℓ.2.1 ∧
      (∀ n : ℕ, SquareProp (plusTDatum X R ex) (plusTD_laws X R ex) (optPos [some n, none]) (optPos [none, some n])
        _ _ (LiftedLetters.typedImage (plusTypedImage X R ex) κ ew h.1)) ∧
      RightInvProp (plusTDatum X R ex) (plusTD_laws X R ex) _ _
        (LiftedLetters.typedImage (plusTypedImage X R ex) κ ew h.1) := by
  obtain ⟨hsq, hW⟩ := crossWordOne_typed_laws X R ex s y hy hew κ h.1
  refine ⟨((plusTDatum X R ex).unitOf_comp (plusTD_laws X R ex)
    (LiftedLetters.typedImage (plusTypedImage X R ex) κ ew h.1)
    (LiftedLetters.typedImage (plusTypedImage X R ex) κ _ h.2) ℓ hc).trans ?_, hsq, hW⟩
  erw [typedImage_idPair_one (plusTypedImage X R ex) κ _ _ h.2 (plusTD_laws X R ex) ℓ.2.2 hc.2.1, Matrix.one_mul]

end SymPlGH.Paper.Section14Record
