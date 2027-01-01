module

public import SymPlGH.Paper.Section14PlusCrossDualTyped
public import SymPlGH.Paper.Section14PlusColourDrop

/-!
# The dual colour passing a letter, its colour readers replaced, at `D⁺` (Lemma 14.51)

In the proof of Lemma 14.51 (Rule 2) the value of a crossing wrap is `Ω` of the value of the wrapped disc; `Ω` is
injective because the crossings of the letter with the colour wires of the port are unitary and respect the numbered
parts number by number. The colours are summed: every reader of the dual colour passing a letter is a colour reader and
is replaced by an identity. The typed expression is then the bent crossing of the genuine cup and cap of the colour and
the typed crossing, whose value is `1 ⊗ M` with `M` a coisometry (`Section14PlusCrossDualTyped`).

* `dropReads_eq_true`: replacing the readers at every reader slot is replacing all of them;
* `plusCrossDual_drop_laws`: **the typed dual colour passing a letter with its colour readers replaced carries the
  reader of the letter from its last input letter to its first output letter and has a right inverse**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.StepsDiscs
open scoped Kronecker

/-! ## Replacing every reader -/

section DropAll

variable {n : ℕ} {S : CouponSignature n}

/-- **Replacing the readers at every reader slot is replacing all of them.** -/
theorem dropReads_eq_true : ∀ (P : ℕ → Bool) {u v : List (Fin n)} (e : Expr S u v),
    (∀ p ∈ readSlots e, P p = true) → dropReads P e = dropReads (fun _ => true) e
  | _, _, _, .coupon _, _ => rfl
  | _, _, _, .id _, _ => rfl
  | P, _, _, .read a, h => by
      change readOrId (P 1) a = readOrId true a
      rw [h 1 (List.mem_singleton_self _)]
  | P, _, _, .comp f g, h => by
      change Expr.comp (dropReads _ f) (dropReads _ g) = Expr.comp (dropReads _ f) (dropReads _ g)
      rw [dropReads_eq_true (fun i => P (i + 1)) f fun p hp => h _ (by
          simp only [readSlots, List.mem_append, List.mem_map]; exact Or.inl ⟨p, hp, rfl⟩),
        dropReads_eq_true (fun i => P (i + (1 + Expr.arity f))) g fun p hp => h _ (by
          simp only [readSlots, List.mem_append, List.mem_map]; exact Or.inr ⟨p, hp, rfl⟩)]
  | P, _, _, .tensor f g, h => by
      change Expr.tensor (dropReads _ f) (dropReads _ g) = Expr.tensor (dropReads _ f) (dropReads _ g)
      rw [dropReads_eq_true (fun i => P (i + 1)) f fun p hp => h _ (by
          simp only [readSlots, List.mem_append, List.mem_map]; exact Or.inl ⟨p, hp, rfl⟩),
        dropReads_eq_true (fun i => P (i + (1 + Expr.arity f))) g fun p hp => h _ (by
          simp only [readSlots, List.mem_append, List.mem_map]; exact Or.inr ⟨p, hp, rfl⟩)]

/-- **An expression with no reader is kept when its readers are replaced.** -/
theorem dropReads_eq_self_of_nil : ∀ (P : ℕ → Bool) {u v : List (Fin n)} (e : Expr S u v),
    readSlots e = [] → dropReads P e = e
  | _, _, _, .coupon _, _ => rfl
  | _, _, _, .id _, _ => rfl
  | _, _, _, .read _, h => by simp [readSlots] at h
  | P, _, _, .comp f g, h => by
      simp only [readSlots, List.append_eq_nil_iff, List.map_eq_nil_iff] at h
      change Expr.comp (dropReads _ f) (dropReads _ g) = Expr.comp f g
      rw [dropReads_eq_self_of_nil _ f h.1, dropReads_eq_self_of_nil _ g h.2]
  | P, _, _, .tensor f g, h => by
      simp only [readSlots, List.append_eq_nil_iff, List.map_eq_nil_iff] at h
      change Expr.tensor (dropReads _ f) (dropReads _ g) = Expr.tensor f g
      rw [dropReads_eq_self_of_nil _ f h.1, dropReads_eq_self_of_nil _ g h.2]

/-- **An expression with no coupon.** -/
def Expr.CouponFree : ∀ {u v : List (Fin n)}, Expr S u v → Prop
  | _, _, .coupon _ => False
  | _, _, .id _ => True
  | _, _, .read _ => True
  | _, _, .comp f g => Expr.CouponFree f ∧ Expr.CouponFree g
  | _, _, .tensor f g => Expr.CouponFree f ∧ Expr.CouponFree g

/-- **An expression with no coupon, all its readers replaced, is an expression of identities.** -/
theorem idOnly_dropReads_true : ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.CouponFree e →
    Expr.IdOnly (dropReads (fun _ => true) e)
  | _, _, .coupon _, h => h.elim
  | _, _, .id _, _ => trivial
  | _, _, .read _, _ => trivial
  | _, _, .comp f g, h => ⟨idOnly_dropReads_true f h.1, idOnly_dropReads_true g h.2⟩
  | _, _, .tensor f g, h => ⟨idOnly_dropReads_true f h.1, idOnly_dropReads_true g h.2⟩

/-- A cast of the source keeps an expression with no coupon. -/
theorem couponFree_castSource {u u' v : List (Fin n)} (h : u = u') (e : Expr S u v) (he : Expr.CouponFree e) :
    Expr.CouponFree (castSource h e) := by
  subst h; exact he

/-- **The readers of a word have no coupon.** -/
theorem couponFree_readsOn : ∀ w : List (Fin n), Expr.CouponFree (readsOn (S := S) w)
  | [] => trivial
  | _ :: w => couponFree_castSource _ _ ⟨trivial, couponFree_readsOn w⟩

end DropAll

/-! ## Values of layers of identities, at every consistent label -/

section AllLabels

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- A map followed by identities keeps a value given at every consistent label. -/
theorem unitOf_comp_idOnly_right_all {u v w : List (Fin R.letters)} {f : Expr R.signature u v}
    {g : Expr R.signature v w} (hg : Expr.IdOnly g) {α : Type} (M : α)
    (hf : ∀ ℓ, R.ConsistentNode laws f ℓ → HEq (R.unitOf laws f ℓ) M) :
    ∀ ℓ, R.ConsistentNode laws (Expr.comp f g) ℓ → HEq (R.unitOf laws (Expr.comp f g) ℓ) M :=
  fun ℓ hc => (unitOf_comp_idOnly_right laws f g hg ℓ hc).trans (hf _ hc.1)

/-- Identities followed by a map keep a value given at every consistent label. -/
theorem unitOf_comp_idOnly_left_all {u v w : List (Fin R.letters)} {f : Expr R.signature u v}
    {g : Expr R.signature v w} (hf : Expr.IdOnly f) {α : Type} (M : α)
    (hg : ∀ ℓ, R.ConsistentNode laws g ℓ → HEq (R.unitOf laws g ℓ) M) :
    ∀ ℓ, R.ConsistentNode laws (Expr.comp f g) ℓ → HEq (R.unitOf laws (Expr.comp f g) ℓ) M :=
  fun ℓ hc => (unitOf_comp_idOnly_left laws f g hf ℓ hc).trans (hg _ hc.2.1)

/-- A map beside the empty identity on its left keeps a value given at every consistent label. -/
theorem unitOf_tensor_idNil_left_all {u v : List (Fin R.letters)} {g : Expr R.signature u v} {α : Type} (M : α)
    (hg : ∀ ℓ, R.ConsistentNode laws g ℓ → HEq (R.unitOf laws g ℓ) M) :
    ∀ ℓ, R.ConsistentNode laws (Expr.tensor (Expr.id []) g) ℓ →
      HEq (R.unitOf laws (Expr.tensor (Expr.id []) g) ℓ) M :=
  fun ℓ hc => by rw [unitOf_tensor_idNil_left laws g ℓ hc]; exact hg _ hc.2.1

/-- A cast of the words keeps a value given at every consistent label. -/
theorem unitOf_castExpr_all {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v') {e : Expr R.signature u v}
    {α : Type} (M : α) (he : ∀ ℓ, R.ConsistentNode laws e ℓ → HEq (R.unitOf laws e ℓ) M) :
    ∀ ℓ, R.ConsistentNode laws (Bend.castExpr hu hv e) ℓ → HEq (R.unitOf laws (Bend.castExpr hu hv e) ℓ) M := by
  subst hu hv; exact he

/-- A value at every consistent label passes along an equality of expressions with their words. -/
theorem unitOf_all_of_sigma {u v u' v' : List (Fin R.letters)} {e : Expr R.signature u v}
    {e' : Expr R.signature u' v'} (he : (⟨u, v, e⟩ : Σ u v, Expr R.signature u v) = ⟨u', v', e'⟩) {α : Type} (M : α)
    (hP : ∀ ℓ, R.ConsistentNode laws e ℓ → HEq (R.unitOf laws e ℓ) M) :
    ∀ ℓ, R.ConsistentNode laws e' ℓ → HEq (R.unitOf laws e' ℓ) M := by
  cases he; exact hP

end AllLabels

section TypedEq

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K} (I : T.CouponImage mat)
  (laws : R.Laws)

/-- A value of a typed image at every consistent label passes to an equal expression. -/
theorem typedImage_all_of_eq (ρ : H) {u v : List (Fin n)} {e e' : Expr S u v} (he : e = e')
    (h : Expr.Untwisted T.σ e) {α : Type} (M : α)
    (hP : ∀ h' : Expr.Untwisted T.σ e', ∀ ℓ, R.ConsistentNode laws (LiftedLetters.typedImage I ρ e' h') ℓ →
      HEq (R.unitOf laws (LiftedLetters.typedImage I ρ e' h') ℓ) M) :
    ∀ ℓ, R.ConsistentNode laws (LiftedLetters.typedImage I ρ e h) ℓ →
      HEq (R.unitOf laws (LiftedLetters.typedImage I ρ e h) ℓ) M := by
  subst he; exact hP h

end TypedEq

/-! ## At the typed datum of `D⁺` -/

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
/-- The range section of the field of the route. -/
local notation "𝐟" => rangeSection (routeLetters X).K
/-- The conjugation of the field of the route. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
/-- The colour of a side replaced everywhere by identities. -/
local notation "𝐓" => (fun _ : ℕ => true)

/-- The crossing of a colour with a word of old letters has no reader. -/
theorem readSlots_crossWordR_nil (s c inv : Bool) (Y : Word)
    {e : OExpr (plusRD X R ex).signature ((Y ++ [colourAt X R s c]).map (plusLo X R ex))
      ((colourAt X R s c :: Y).map (plusLo X R ex))}
    (he : crossWordR X R ex s c inv Y = some e) : readSlots e = [] := by
  induction Y with
  | nil =>
    rw [crossWordR] at he
    cases he
    rw [readSlots_castSource]
    rfl
  | cons y Y ih =>
    rw [crossWordR] at he
    obtain ⟨e₁, h₁, h⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨e₂, h₂, rfl⟩ := Option.map_eq_some_iff.mp h
    have hy : readSlots e₁ = [] := by
      unfold crossOneR at h₁
      split_ifs at h₁
      cases h₁
      simp only [keyExpr, readSlots_castSource, readSlots_castTarget, readSlots]
    simp only [readSlots_castSource, readSlots_castTarget, readSlots, hy, ih h₂]
    rfl

/-- **The typed colour passing a letter from its right, its colour readers replaced, has the value of the typed
crossing** (Lemma 14.51): at every consistent label, the value `1 ⊗ B` of the typed crossing coupon at the lift `κ`. -/
theorem plusTypedCrossLeft_drop_unitOf_heq (s : Bool) (y : Letter) (hy : y.1 ∈ (routeLetters X).oldLetters)
    (hmem : PlusKey.cross s false true false y ∈ plusKeysAt X R ex)
    {ew : OExpr (plusRD X R ex).signature (([y] ++ [colourAt X R s false]).map (plusLo X R ex))
      ((colourAt X R s false :: [y]).map (plusLo X R ex))}
    (hew : crossWordR X R ex s false false [y] = some ew) (κ : Equiv.Perm (ClassVariant D DL DR C))
    (h : Expr.Untwisted (𝐓𝐋𝐔).σ (dropReads 𝐓 (crossLeftX (a := plusLo X R ex y)
      (c := plusLo X R ex (colourAt X R s false)) (c₁ := plusLo X R ex (colourAt X R s false))
      (Expr.comp ew (Expr.tensor (boundedRead (plusLo X R ex (colourAt X R s false)))
        (Expr.id ([y].map (plusLo X R ex)))))))) :
    ∀ ℓ, (plusTDatum X R ex).ConsistentNode (plusTD_laws X R ex)
        (LiftedLetters.typedImage (plusTypedImage X R ex) κ _ h) ℓ →
      HEq ((plusTDatum X R ex).unitOf (plusTD_laws X R ex) (LiftedLetters.typedImage (plusTypedImage X R ex) κ _ h) ℓ)
        ((1 : Matrix (plusTDatum X R ex).Reg (plusTDatum X R ex).Reg (routeLetters X).K.K) ⊗ₖ
          EvenDatumCore.transportMatL 𝐟 𝐜 ((plusTypedCouponsOf X R ex).num
            (.inl (plusKeyIdx X R ex (.cross s false true false y) hmem, leftLift (𝐓𝐋𝐔).σ [] κ)))
          (plusCrossR_in X R ex s false y (routeNames_old X R _ hy) hmem (leftLift (𝐓𝐋𝐔).σ [] κ))
          (plusCrossR_out X R ex s false y (routeNames_old X R _ hy) hmem (leftLift (𝐓𝐋𝐔).σ [] κ))) := by
  have hs := readSlots_crossWordR_nil X R ex s false false [y] hew
  set M := ((1 : Matrix (plusTDatum X R ex).Reg (plusTDatum X R ex).Reg (routeLetters X).K.K) ⊗ₖ
          EvenDatumCore.transportMatL 𝐟 𝐜 ((plusTypedCouponsOf X R ex).num
            (.inl (plusKeyIdx X R ex (.cross s false true false y) hmem, leftLift (𝐓𝐋𝐔).σ [] κ)))
          (plusCrossR_in X R ex s false y (routeNames_old X R _ hy) hmem (leftLift (𝐓𝐋𝐔).σ [] κ))
          (plusCrossR_out X R ex s false y (routeNames_old X R _ hy) hmem (leftLift (𝐓𝐋𝐔).σ [] κ))) with hM
  have P4 := typedImage_all_of_eq (plusTypedImage X R ex) (plusTD_laws X R ex) κ
    (dropReads_eq_self_of_nil 𝐓 ew hs) h.1.2.1 M
    (fun h' ℓ hc => plusTypedCross_unitOf_heq X R ex s y hy hmem hew κ h' ℓ hc)
  exact unitOf_comp_idOnly_right_all (plusTD_laws X R ex)
    (idOnly_typedImage (plusTypedImage X R ex) κ _ h.2 ⟨trivial, trivial⟩) M
    (unitOf_castExpr_all (plusTD_laws X R ex) _ _ _ (unitOf_tensor_idNil_left_all (plusTD_laws X R ex) _
      (unitOf_comp_idOnly_right_all (plusTD_laws X R ex)
        (idOnly_typedImage (plusTypedImage X R ex) κ _ h.1.2.2 (idOnly_dropReads_true _ ⟨⟨trivial, trivial⟩, trivial⟩))
        M P4)))

/-- **A crossing of the table of `D⁺` with one old letter is a read crossing** (Lemma 14.51): an entry of the table of
the expansion at the words `[x, A] → [A, x]`, `A` the colour of a side and `x` an old letter, is the crossing of the
colour of a side with the same letter with `x`, followed by the bounded read of the colour. -/
theorem plusX_table_crossRead (s : Bool) (x : Letter) (hx : x.1 ∈ (routeLetters X).oldLetters) (l : ℕ)
    {E₂ : OExpr (plusRD X R ex).signature ([x, colourAt X R s false].map (plusLo X R ex))
      ([colourAt X R s false, x].map (plusLo X R ex))}
    (hE₂ : (plusX X R ex).table l [x, colourAt X R s false] [colourAt X R s false, x] = some E₂) :
    ∃ (s' : Bool) (ew : OExpr (plusRD X R ex).signature (([x] ++ [colourAt X R s' false]).map (plusLo X R ex))
        ((colourAt X R s' false :: [x]).map (plusLo X R ex))),
      colourAt X R s' false = colourAt X R s false ∧ crossWordR X R ex s' false false [x] = some ew ∧
      HEq E₂ (Expr.comp ew (Expr.tensor (boundedRead (plusLo X R ex (colourAt X R s' false)))
        (Expr.id ([x].map (plusLo X R ex))))) := by
  have hold : x.1 ∈ (routeTable X R).oldLetters := hx
  have hT : plusTableT X R ex l [x, colourAt X R s false] [colourAt X R s false, x] = some E₂ := hE₂
  have hsome : ∀ s₀ : Bool, (crossTableS X R ex s₀ [x, colourAt X R s₀ false] [colourAt X R s₀ false, x]).isSome := by
    intro s₀
    unfold crossTableS
    rw [dite_eq_left_of_eq_true (eq_true ⟨⟨rfl, rfl⟩, by simpa using hold⟩), Option.isSome_map]
    exact crossReadR_isSome X R ex s₀ [x] (by simpa using routeNames_old X R _ hx)
  rcases (plusTableT_cases X R ex hT).2 with hct | ⟨hnone, -⟩
  · obtain ⟨s', Y, hu, -, -, e', he', hEq⟩ := crossTable_shape X R ex hct
    have hY : Y = [x] ∧ colourAt X R s false = colourAt X R s' false := by
      rcases Y with _ | ⟨y, _ | ⟨z, Y⟩⟩
      · simp at hu
      · simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true] at hu
        exact ⟨by rw [hu.1], hu.2⟩
      · simp at hu
    obtain ⟨rfl, hc⟩ := hY
    unfold crossReadR at he'
    obtain ⟨ew, hew, rfl⟩ := Option.map_eq_some_iff.mp he'
    exact ⟨s', ew, hc.symm, hew, hEq⟩
  · exfalso
    unfold crossTable at hnone
    cases h0 : crossTableS X R ex false [x, colourAt X R s false] [colourAt X R s false, x] with
    | some e0 =>
      rw [h0] at hnone
      cases hnone
    | none =>
      rw [h0] at hnone
      change crossTableS X R ex true [x, colourAt X R s false] [colourAt X R s false, x] = none at hnone
      cases s with
      | false =>
        have h2 := hsome false
        rw [h0] at h2
        exact Bool.false_ne_true h2
      | true =>
        have h2 := hsome true
        rw [hnone] at h2
        exact Bool.false_ne_true h2

/-- The typed letter of a letter at a lift. -/
local notation "𝐭𝐋" => routeTypedLetter (routeKeyData X R).names (routePerm X)
/-- The permutations of the letters of the table. -/
local notation "𝐬" => tablePerm D DL DR C X.fixed X.finite

/-- A colour letter of a side has `q` coordinates at every lift. -/
theorem plus_letterDim_colour_lift (s c : Bool) (l : Equiv.Perm (ClassVariant D DL DR C)) :
    (plusTDatum X R ex).letterDim ((𝐓𝐋𝐔).lo l (plusLo X R ex (colourAt X R s c))) = q := by
  have hn : (colourAt X R s c).1 ∈ (routeKeyData X R).names := (routeStrand_names X R s).1
  rw [plusX_lo_mem X R ex _ hn]
  exact plusTD_dim_colourAt X R ex s c l

/-- The typed letter of the dual of a letter at the lift after the letter is the dual of its typed letter. -/
theorem plusX_lo_dual_lift (a : Letter) (l : Equiv.Perm (ClassVariant D DL DR C)) :
    (𝐓𝐋𝐔).lo ((𝐓𝐋𝐔).σ (plusLo X R ex a) * l) (plusLo X R ex (dualLetter a)) =
      (plusTDatum X R ex).dual ((plusTD X R ex).lo (𝐭𝐋 a l)) := by
  rw [plusX_lo_typed]
  erw [routeTypedLetter_dual (plusTD X R ex) (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex) (tablePerm_dual D DL DR C X.fixed X.finite)]
  exact (plusTD X R ex).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K) _

set_option maxHeartbeats 4000000 in
/-- **The typed dual colour passing a letter, its colour readers replaced, from the read crossing** (Lemma 14.51): as
`plusCrossDual_drop_laws`, the entry of the table being given as the read crossing of the colour with the letter. -/
theorem plusCrossDual_drop_laws_of (s : Bool) (x : Letter) (hx : x.1 ∈ (routeLetters X).oldLetters)
    (A : Letter) (hA : A = colourAt X R s false)
    {ew : OExpr (plusRD X R ex).signature (([x] ++ [colourAt X R s false]).map (plusLo X R ex))
      ((colourAt X R s false :: [x]).map (plusLo X R ex))}
    (hew : crossWordR X R ex s false false [x] = some ew)
    {E₂ : OExpr (plusRD X R ex).signature ([x, A].map (plusLo X R ex)) ([A, x].map (plusLo X R ex))}
    (hE : HEq E₂ (Expr.comp ew (Expr.tensor (boundedRead (plusLo X R ex (colourAt X R s false)))
      (Expr.id ([x].map (plusLo X R ex))))))
    (Q : ℕ → Bool)
    (hQ : ∀ i ∈ readSlots (crossDualX (c' := plusLo X R ex (dualLetter A)) (plusRC X R ex A)
      (crossLeftX (a := plusLo X R ex x) (c := plusLo X R ex A) (c₁ := plusLo X R ex A) E₂) (plusRK X R ex A)),
        Q i = true)
    (κ : Equiv.Perm (ClassVariant D DL DR C))
    (h : Expr.Untwisted (𝐓𝐋𝐔).σ (dropReads Q (crossDualX (c' := plusLo X R ex (dualLetter A)) (plusRC X R ex A)
      (crossLeftX (a := plusLo X R ex x) (c := plusLo X R ex A) (c₁ := plusLo X R ex A) E₂) (plusRK X R ex A)))) :
    (∀ n : ℕ, SquareProp (plusTDatum X R ex) (plusTD_laws X R ex) (optPos [none, some n]) (optPos [some n, none]) _ _
      (LiftedLetters.typedImage (plusTypedImage X R ex) κ _ h)) ∧
      RightInvProp (plusTDatum X R ex) (plusTD_laws X R ex) _ _
        (LiftedLetters.typedImage (plusTypedImage X R ex) κ _ h) := by
  subst hA
  have hE' := eq_of_heq hE
  subst hE'
  have hmem : PlusKey.cross s false true false x ∈ plusKeysAt X R ex := by
    by_contra hm
    simp [crossWordR, crossOneR, hm] at hew
  have hxn : x.1 ∈ (routeKeyData X R).names := routeNames_old X R _ hx
  have hAn : (colourAt X R s false).1 ∈ (routeKeyData X R).names := (routeStrand_names X R s).1
  have hσA : (𝐓𝐋𝐔).σ (plusLo X R ex (colourAt X R s false)) = 1 := plusX_σ_strand X R ex s _ rfl
  have hσx := plusX_σ_mem X R ex x hxn
  have hll : ∀ μ : Equiv.Perm (ClassVariant D DL DR C),
      leftLift (𝐓𝐋𝐔).σ ([colourAt X R s false].map (plusLo X R ex)) μ = μ := fun μ => by
    simp [leftLift, wordPerm_cons, wordPerm_nil, hσA]
  revert h
  rw [dropReads_eq_true Q _ hQ]
  intro h'
  obtain ⟨cAS, LS, kAS, hcA, hLS, hkA, hsig⟩ := exists_sigma_typedImage_crossDualX_plus X R ex x
    (colourAt X R s false) (colourAt X R s false) (colourAt X R s true) s s s rfl rfl rfl
    (dropReads 𝐓 (plusRC X R ex (colourAt X R s false)))
    (dropReads 𝐓 (crossLeftX (a := plusLo X R ex x) (c := plusLo X R ex (colourAt X R s false))
      (c₁ := plusLo X R ex (colourAt X R s false))
      (Expr.comp ew (Expr.tensor (boundedRead (plusLo X R ex (colourAt X R s false)))
        (Expr.id ([x].map (plusLo X R ex)))))))
    (dropReads 𝐓 (plusRK X R ex (colourAt X R s false))) κ h'.1.2.2 h'.2.1.2.1 h'.2.2.1
  refine transfer_sigma (fun u v E => (∀ n : ℕ, SquareProp (plusTDatum X R ex) (plusTD_laws X R ex)
      (optPos [none, some n]) (optPos [some n, none]) u v E) ∧
      RightInvProp (plusTDatum X R ex) (plusTD_laws X R ex) u v E) hsig.symm ?_
  have hcupP := unitOf_all_of_sigma (plusTD_laws X R ex) hcA.symm _
    (fun ℓ hc => plusTypedWordCup_unitOf_heq X R ex (colourAt X R s false) κ _
      (dropReads_eq_self_of_nil 𝐓 _ (readSlots_wordCup_of (readSlots_letterCupOf _ _) _)) _
      (idOnly_dropReads_true _ (couponFree_readsOn _)) h'.1.2.2 ℓ hc)
  have hcapP := unitOf_all_of_sigma (plusTD_laws X R ex) hkA.symm _
    (fun ℓ hc => plusTypedWordCap_unitOf_heq X R ex (colourAt X R s false) (((𝐓𝐋𝐔).σ (plusLo X R ex x))⁻¹ * κ) _
      (dropReads_eq_self_of_nil 𝐓 _ (readSlots_wordCap_of (readSlots_letterCapOf _ _) _)) _
      (idOnly_dropReads_true _ (couponFree_readsOn _)) h'.2.2.1 ℓ hc)
  have hLP := unitOf_all_of_sigma (plusTD_laws X R ex) hLS.symm _
    (plusTypedCrossLeft_drop_unitOf_heq X R ex s x hx hmem hew κ h'.2.1.2.1)
  have hplain := EvenDatumCore.transportCoupon_plain (plusTD_rangeSection X R ex) (routeLetters X).conj_emb
    (plusTD_laws X R ex) _ (plusCrossR_in X R ex s false x hxn hmem (leftLift (𝐓𝐋𝐔).σ [] κ))
    (plusCrossR_out X R ex s false x hxn hmem (leftLift (𝐓𝐋𝐔).σ [] κ))
    (plusTD_codeNatural_crossR X R ex s false x hx hmem (leftLift (𝐓𝐋𝐔).σ [] κ))
    (plusCross_letterCode X R ex s false x hx hmem (leftLift (𝐓𝐋𝐔).σ [] κ))
  have hd1 := plusX_lo_dual_lift X R ex (colourAt X R s false) κ
  rw [hσA, one_mul] at hd1
  have hd0 := plusX_lo_dual_lift X R ex (colourAt X R s false) (((𝐓𝐋𝐔).σ (plusLo X R ex x))⁻¹ * κ)
  rw [hσA, one_mul] at hd0
  refine crossDualGX_laws_of_plain' (plusTD_laws X R ex) ((plusTD X R ex).cupsGenuine (plusTD_rangeSection X R ex))
    ((plusTD X R ex).capsGenuine (plusTD_rangeSection X R ex)) 𝐜 cAS LS kAS _
    (plusX_lo_typed X R ex _ _) hd1 hcupP _ ?_ ?_ hcapP _ _ _ ?_ ?_ ?_ _ hLP hplain.2.1
    ((plus_letterDim_colour_lift X R ex s true _).trans (plus_letterDim_colour_lift X R ex s false _).symm)
    ((plus_letterDim_colour_lift X R ex s true _).trans (plus_letterDim_colour_lift X R ex s false _).symm)
    (plusCrossR_bentLaw X R ex s false x hx hmem (leftLift (𝐓𝐋𝐔).σ [] κ))
  · rw [plusX_lo_typed, hll]
  · rw [hll]; exact hd0
  · rw [plusX_lo_mem X R ex x hxn, hσx, leftLift_nil]
  · rw [plusX_lo_mem X R ex _ hAn, hσx, leftLift_nil]
  · rw [plusX_lo_mem X R ex _ hAn, leftLift_nil, mul_inv_cancel_left]

/-- **The typed dual colour passing a letter, its colour readers replaced, carries the reader of the letter and has a
right inverse** (Lemma 14.51: the crossings are unitary and respect the numbered parts number by number): for the dual
colour passing a letter `x` of the port from its left at `D⁺`, the read cup of the colour `A` of a side, the colour
passing `x` from its right (an entry of the table at `[x, A] → [A, x]`) and the read cap of the colour, with every
reader replaced by an identity, the typed image at every right lift carries the reader of `x` at every slot from its
last input letter to its first output letter and has a right inverse at every consistent label. -/
theorem plusCrossDual_drop_laws (s : Bool) (x : Letter) (hx : x.1 ∈ (routeLetters X).oldLetters) (l : ℕ)
    {E₂ : OExpr (plusRD X R ex).signature ([x, colourAt X R s false].map (plusLo X R ex))
      ([colourAt X R s false, x].map (plusLo X R ex))}
    (hE₂ : (plusX X R ex).table l [x, colourAt X R s false] [colourAt X R s false, x] = some E₂) (Q : ℕ → Bool)
    (hQ : ∀ i ∈ readSlots (crossDualX (c' := plusLo X R ex (colourAt X R s true))
      (plusRC X R ex (colourAt X R s false))
      (crossLeftX (a := plusLo X R ex x) (c := plusLo X R ex (colourAt X R s false))
        (c₁ := plusLo X R ex (colourAt X R s false)) E₂) (plusRK X R ex (colourAt X R s false))), Q i = true)
    (κ : Equiv.Perm (ClassVariant D DL DR C))
    (h : Expr.Untwisted (𝐓𝐋𝐔).σ (dropReads Q (crossDualX (c' := plusLo X R ex (colourAt X R s true))
      (plusRC X R ex (colourAt X R s false))
      (crossLeftX (a := plusLo X R ex x) (c := plusLo X R ex (colourAt X R s false))
        (c₁ := plusLo X R ex (colourAt X R s false)) E₂) (plusRK X R ex (colourAt X R s false))))) :
    (∀ n : ℕ, SquareProp (plusTDatum X R ex) (plusTD_laws X R ex) (optPos [none, some n]) (optPos [some n, none]) _ _
      (LiftedLetters.typedImage (plusTypedImage X R ex) κ _ h)) ∧
      RightInvProp (plusTDatum X R ex) (plusTD_laws X R ex) _ _
        (LiftedLetters.typedImage (plusTypedImage X R ex) κ _ h) := by
  obtain ⟨s', ew, hcol, hew, hEq⟩ := plusX_table_crossRead X R ex s x hx l hE₂
  exact plusCrossDual_drop_laws_of X R ex s' x hx (colourAt X R s false) hcol.symm hew hEq Q hQ κ h

end SymPlGH.Paper.Section14Record
