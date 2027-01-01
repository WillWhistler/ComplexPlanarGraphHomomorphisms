module

public import SymPlGH.Paper.Section14PlusCrossWrapChiLaws
public import SymPlGH.Paper.Section14PlusWrapCrossDropKind
public import SymPlGH.Paper.Section14PlusCrossDualDrop

/-!
# The crossings of a crossing wrap at `D⁺` with their colour readers replaced (Lemma 14.51)

In the proof of Lemma 14.51 (Rule 2) the colours are summed: in the key value of a crossing wrap every reader of a colour
letter is replaced by an identity, the readers of the wrapping letter `x` and of its dual are kept
(`readDropK P`, `P` true at the colour letters). The colour passing `x` from its left becomes the bent crossing of the
read cup of `x`, the crossing of the colour with the dual letter (its bounded read replaced by the identity) and the
read cap of `x`; the dual colour passing `x` loses every reader. Both carry the reader of `x` at a number `j` and factor,
at labels whose readers all read `j`:

* `readLettersOf`: the letters read in an expression; `readDropK_eq_self`, `readDropK_eq_dropReads_true`;
* `plusXR_drop_eq`, `plusXRd_crossXFac`: **the colour passing the letter from its left**;
* `plusXDd_crossXFac`: **the dual colour passing the letter from its left**;
* `idOnly_readDropK`: the identities of the port stay identities.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.StepsDiscs
open SymPlGH.Paper.Section14Composite

section ReadLetters

variable {n : ℕ} {S : CouponSignature n}

/-- **The letters read in an expression**, in the order of its readers. -/
def readLettersOf : ∀ {u v : List (Fin n)}, Expr S u v → List (Fin n)
  | _, _, .coupon _ => []
  | _, _, .id _ => []
  | _, _, .read a => [a]
  | _, _, .comp f g => readLettersOf f ++ readLettersOf g
  | _, _, .tensor f g => readLettersOf f ++ readLettersOf g

theorem readLettersOf_castSource {u u' v : List (Fin n)} (h : u = u') (e : Expr S u v) :
    readLettersOf (castSource h e) = readLettersOf e := by
  subst h; rfl

theorem readLettersOf_castTarget {u v v' : List (Fin n)} (h : v = v') (e : Expr S u v) :
    readLettersOf (SymPlGH.Record.Direct.castTarget h e) = readLettersOf e := by
  subst h; rfl

/-- **An expression reading no letter of `P` is kept when the readers of `P` are replaced.** -/
theorem readDropK_eq_self (P : Fin n → Bool) : ∀ {u v : List (Fin n)} (e : Expr S u v),
    (∀ a ∈ readLettersOf e, P a = false) → readDropK P e = e
  | _, _, .coupon _, _ => rfl
  | _, _, .id _, _ => rfl
  | _, _, .read a, h => by
      change readOrId (P a) a = Expr.read a
      rw [h a (List.mem_singleton_self a)]
      rfl
  | _, _, .comp f g, h => by
      change Expr.comp (readDropK P f) (readDropK P g) = Expr.comp f g
      rw [readDropK_eq_self P f fun a ha => h a (List.mem_append_left _ ha),
        readDropK_eq_self P g fun a ha => h a (List.mem_append_right _ ha)]
  | _, _, .tensor f g, h => by
      change Expr.tensor (readDropK P f) (readDropK P g) = Expr.tensor f g
      rw [readDropK_eq_self P f fun a ha => h a (List.mem_append_left _ ha),
        readDropK_eq_self P g fun a ha => h a (List.mem_append_right _ ha)]

/-- **An expression reading only letters of `P` has all its readers replaced when those of `P` are.** -/
theorem readDropK_eq_dropReads_true (P : Fin n → Bool) : ∀ {u v : List (Fin n)} (e : Expr S u v),
    (∀ a ∈ readLettersOf e, P a = true) → readDropK P e = dropReads (fun _ => true) e
  | _, _, .coupon _, _ => rfl
  | _, _, .id _, _ => rfl
  | _, _, .read a, h => by
      change readOrId (P a) a = readOrId true a
      rw [h a (List.mem_singleton_self a)]
  | _, _, .comp f g, h => by
      rw [dropReads_comp]
      change Expr.comp (readDropK P f) (readDropK P g) = _
      rw [readDropK_eq_dropReads_true P f fun a ha => h a (List.mem_append_left _ ha),
        readDropK_eq_dropReads_true P g fun a ha => h a (List.mem_append_right _ ha)]
  | _, _, .tensor f g, h => by
      rw [dropReads_tensor]
      change Expr.tensor (readDropK P f) (readDropK P g) = _
      rw [readDropK_eq_dropReads_true P f fun a ha => h a (List.mem_append_left _ ha),
        readDropK_eq_dropReads_true P g fun a ha => h a (List.mem_append_right _ ha)]

/-- The letters read by a layer of readers are its letters. -/
theorem readLettersOf_readsOn : ∀ w : List (Fin n), readLettersOf (readsOn (S := S) w) = w
  | [] => rfl
  | a :: w => by
      rw [readsOn, readLettersOf_castSource]
      change [a] ++ readLettersOf (readsOn (S := S) w) = a :: w
      rw [readLettersOf_readsOn w]
      rfl

/-- An expression of identities reads no letter. -/
theorem readLettersOf_of_idOnly : ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.IdOnly e → readLettersOf e = []
  | _, _, .coupon _, h => h.elim
  | _, _, .id _, _ => rfl
  | _, _, .read _, h => h.elim
  | _, _, .comp f g, h => by
      change readLettersOf f ++ readLettersOf g = []
      rw [readLettersOf_of_idOnly f h.1, readLettersOf_of_idOnly g h.2]; rfl
  | _, _, .tensor f g, h => by
      change readLettersOf f ++ readLettersOf g = []
      rw [readLettersOf_of_idOnly f h.1, readLettersOf_of_idOnly g h.2]; rfl

/-- **The identities are kept when readers are replaced by kind.** -/
theorem idOnly_readDropK (P : Fin n → Bool) {u v : List (Fin n)} (e : Expr S u v) (h : Expr.IdOnly e) :
    Expr.IdOnly (readDropK P e) := by
  rw [readDropK_eq_self P e (by rw [readLettersOf_of_idOnly e h]; simp)]
  exact h

/-- Heterogeneously equal expressions between equal words read the same letters. -/
theorem readLettersOf_heq {u v u' v' : List (Fin n)} (e : Expr S u v) (e' : Expr S u' v') (hu : u = u') (hv : v = v')
    (h : HEq e e') : readLettersOf e = readLettersOf e' := by
  subst hu hv; cases h; rfl

theorem readDropK_crossRightX (P : Fin n → Bool) {a c c₁ : Fin n}
    (pinv : OExpr S ([] ++ ([c] ++ [a])) ([a] ++ ([c₁] ++ []))) :
    readDropK P (crossRightX pinv) = crossRightX (readDropK P pinv) := rfl

theorem readDropK_crossPinvX (P : Fin n → Bool) {a a' c c₁ : Fin n} (rc : OExpr S [] [a, a'])
    (E : OExpr S [a', c] [c₁, a']) (rk : OExpr S [a', a] []) :
    readDropK P (crossPinvX rc E rk) = crossPinvX (readDropK P rc) (readDropK P E) (readDropK P rk) := rfl

theorem readLettersOf_crossRightX {a c c₁ : Fin n} (pinv : OExpr S ([] ++ ([c] ++ [a])) ([a] ++ ([c₁] ++ []))) :
    readLettersOf (crossRightX pinv) = readLettersOf pinv := by
  simp [crossRightX, readLettersOf, readLettersOf_castSource]

theorem readLettersOf_crossLeftX {a c c₁ : Fin n} (E : OExpr S [a, c] [c₁, a]) :
    readLettersOf (crossLeftX E) = readLettersOf E := by
  simp [crossLeftX, readLettersOf, readLettersOf_castSource]

theorem readLettersOf_crossDualX {a c c₁ c' : Fin n} (cA : OExpr S [] [c₁, c']) (Lx : OExpr S ([] ++ [a, c₁]) ([c] ++ [a]))
    (kA : OExpr S [c', c] []) :
    readLettersOf (crossDualX cA Lx kA) = readLettersOf cA ++ (readLettersOf Lx ++ readLettersOf kA) := by
  simp [crossDualX, readLettersOf, readLettersOf_castSource]

/-- The letters read by the dual colour passing a letter are those of its cup, its crossing and its cap. -/
theorem readLettersOf_crossDualX_crossLeftX_mem (P : Fin n → Bool) {a c c₁ c' : Fin n} (cA : OExpr S [] [c₁, c'])
    (E : OExpr S [a, c₁] [c, a]) (kA : OExpr S [c', c] []) (hc : ∀ b ∈ readLettersOf cA, P b = true)
    (hE : ∀ b ∈ readLettersOf E, P b = true) (hk : ∀ b ∈ readLettersOf kA, P b = true) :
    ∀ b ∈ readLettersOf (crossDualX cA (crossLeftX E) kA), P b = true := by
  rw [readLettersOf_crossDualX, readLettersOf_crossLeftX]
  intro b hb
  simp only [List.mem_append] at hb
  rcases hb with hb | hb | hb
  · exact hc b hb
  · exact hE b hb
  · exact hk b hb

end ReadLetters

section ReadLettersDatum

variable {L' : PlanarCounting.Statement.ExactFieldPresentation} {R' : RecordDatum L'}
  (lo : Letter → Fin R'.letters) (hdual : ∀ a, lo (dualLetter a) = R'.dual (lo a))

/-- The genuine cup of a letter reads no letter. -/
theorem readLettersOf_letterCupOf (a : Letter) : readLettersOf (letterCupOf lo hdual a) = [] := by
  unfold letterCupOf
  rw [readLettersOf_castTarget, readLettersOf_castSource]
  rfl

/-- The genuine cap of a letter reads no letter. -/
theorem readLettersOf_letterCapOf (a : Letter) : readLettersOf (letterCapOf lo hdual a) = [] := by
  unfold letterCapOf
  rw [readLettersOf_castTarget, readLettersOf_castSource]
  rfl

/-- The genuine cup of a word reads no letter. -/
theorem readLettersOf_wordCup : ∀ w : Word, readLettersOf (wordCup lo (letterCupOf lo hdual) w) = []
  | [] => rfl
  | a :: w => by
      rw [wordCup, readLettersOf_castTarget]
      change readLettersOf (letterCupOf lo hdual a) ++ ((readLettersOf (Expr.id (S := R'.signature) [lo a]) ++
        readLettersOf (wordCup lo (letterCupOf lo hdual) w)) ++ readLettersOf (Expr.id (S := R'.signature)
          [lo (dualLetter a)])) = []
      rw [readLettersOf_letterCupOf, readLettersOf_wordCup w]
      rfl

/-- The genuine cap of a word reads no letter. -/
theorem readLettersOf_wordCap : ∀ w : Word, readLettersOf (wordCap lo (letterCapOf lo hdual) w) = []
  | [] => rfl
  | a :: w => by
      rw [wordCap, readLettersOf_castSource]
      simp only [readLettersOf, readLettersOf_castSource, readLettersOf_letterCapOf, readLettersOf_wordCap w,
        List.append_nil]

/-- The read cup of a word reads the word and its dual. -/
theorem readLettersOf_readCup (w : Word) :
    readLettersOf (readCup lo (letterCupOf lo hdual) w) = (w ++ WordNode.dualWord w).map lo := by
  show readLettersOf (wordCup lo (letterCupOf lo hdual) w) ++ readLettersOf (readsOn _) = _
  rw [readLettersOf_wordCup, readLettersOf_readsOn]
  rfl

/-- The read cap of a word reads the dual word and the word. -/
theorem readLettersOf_readCap (w : Word) :
    readLettersOf (readCap lo (letterCapOf lo hdual) w) = (WordNode.dualWord w ++ w).map lo := by
  show readLettersOf (readsOn _) ++ readLettersOf (wordCap lo (letterCapOf lo hdual) w) = _
  rw [readLettersOf_wordCap, readLettersOf_readsOn, List.append_nil]

end ReadLettersDatum

section Plus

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

/-- The read cup of a letter reads the letter and its dual. -/
theorem readLettersOf_plusRC (x : Letter) :
    readLettersOf (plusRC X R ex x) = [plusLo X R ex x, plusLo X R ex (dualLetter x)] := by
  exact readLettersOf_readCup _ _ [x]

/-- The read cap of a letter reads its dual and the letter. -/
theorem readLettersOf_plusRK (x : Letter) :
    readLettersOf (plusRK X R ex x) = [plusLo X R ex (dualLetter x), plusLo X R ex x] := by
  exact readLettersOf_readCap _ _ [x]

/-- **The read cup of a letter is kept when the readers of other letters are replaced.** -/
theorem readDropK_plusRC (P : Fin (plusRD X R ex).letters → Bool) (x : Letter) (hx : P (plusLo X R ex x) = false)
    (hx' : P (plusLo X R ex (dualLetter x)) = false) : readDropK P (plusRC X R ex x) = plusRC X R ex x :=
  readDropK_eq_self P _ (by
    rw [readLettersOf_plusRC]
    intro a ha
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
    rcases ha with rfl | rfl
    · exact hx
    · exact hx')

/-- **The read cap of a letter is kept when the readers of other letters are replaced.** -/
theorem readDropK_plusRK (P : Fin (plusRD X R ex).letters → Bool) (x : Letter) (hx : P (plusLo X R ex x) = false)
    (hx' : P (plusLo X R ex (dualLetter x)) = false) : readDropK P (plusRK X R ex x) = plusRK X R ex x :=
  readDropK_eq_self P _ (by
    rw [readLettersOf_plusRK]
    intro a ha
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
    rcases ha with rfl | rfl
    · exact hx'
    · exact hx)

/-- **The crossing of a colour with an old letter reads no letter.** -/
theorem readLettersOf_crossWordOne (s : Bool) (y : Letter)
    {ew : OExpr (plusRD X R ex).signature (([y] ++ [colourAt X R s false]).map (plusLo X R ex))
      ((colourAt X R s false :: [y]).map (plusLo X R ex))}
    (hew : crossWordR X R ex s false false [y] = some ew) : readLettersOf ew = [] := by
  have hmem : PlusKey.cross s false true false y ∈ plusKeysAt X R ex := by
    by_contra hm
    simp [crossWordR, crossOneR, hm] at hew
  simp only [crossWordR, crossOneR, dite_eq_left_of_eq_true (eq_true hmem), Option.bind_some, Option.map_some,
    Option.some.injEq] at hew
  subst hew
  simp [readLettersOf, readLettersOf_castSource, readLettersOf_castTarget, keyExpr]

/-- The colour passing a letter from its left, its colour readers replaced, as `plusXR`. -/
theorem plusXR_drop_eq (P : Fin (plusRD X R ex).letters → Bool) (x : Letter) (s : Bool)
    (hPx : P (plusLo X R ex x) = false) (hPx' : P (plusLo X R ex (dualLetter x)) = false)
    (hPA : P (plusLo X R ex (colourAt X R s false)) = true)
    {ew : OExpr (plusRD X R ex).signature (([dualLetter x] ++ [colourAt X R s false]).map (plusLo X R ex))
      ((colourAt X R s false :: [dualLetter x]).map (plusLo X R ex))}
    (hew : crossWordR X R ex s false false [dualLetter x] = some ew) :
    readDropK P (crossRightX (crossPinvX (a := plusLo X R ex x) (a' := plusLo X R ex (dualLetter x))
      (c := plusLo X R ex (colourAt X R s false)) (c₁ := plusLo X R ex (colourAt X R s false)) (plusRC X R ex x)
      (Expr.comp ew (Expr.tensor (boundedRead (plusLo X R ex (colourAt X R s false)))
        (Expr.id ([dualLetter x].map (plusLo X R ex))))) (plusRK X R ex x))) = plusXR X R ex x s ew := by
  have hew' : readDropK P ew = ew :=
    readDropK_eq_self P ew (by rw [readLettersOf_crossWordOne X R ex s _ hew]; simp)
  have hrc := readDropK_plusRC X R ex P x hPx hPx'
  have hrk := readDropK_plusRK X R ex P x hPx hPx'
  change crossRightX (crossPinvX (readDropK P (plusRC X R ex x)) (Expr.comp (readDropK P ew) (Expr.tensor (Expr.comp
    (Expr.id [plusLo X R ex (colourAt X R s false)]) (readOrId (P (plusLo X R ex (colourAt X R s false)))
      (plusLo X R ex (colourAt X R s false)))) (Expr.id ([dualLetter x].map (plusLo X R ex)))))
      (readDropK P (plusRK X R ex x))) = _
  rw [hew', hPA, hrc]
  erw [hrk]
  rfl

set_option maxHeartbeats 4000000 in
/-- **The typed colour passing a letter from its left, its colour readers replaced, carries the reader of the letter
and factors** (Lemma 14.51): for the entry `E₁` of the table at the crossing of the colour `A` of the side `s` with the
dual letter, at every right lift and at labels whose readers all read `j`; the letter and its dual are lines, the dual
letter is old, and `P` replaces the readers of the colour and keeps those of the letter and its dual. -/
theorem plusXRd_crossXFac (x : Letter) (s : Bool) (hy : (dualLetter x).1 ∈ (routeLetters X).oldLetters) (l : ℕ)
    {E₁ : OExpr (plusRD X R ex).signature ([dualLetter x, colourAt X R s false].map (plusLo X R ex))
      ([colourAt X R s false, dualLetter x].map (plusLo X R ex))}
    (hE₁ : (plusX X R ex).table l [dualLetter x, colourAt X R s false] [colourAt X R s false, dualLetter x] = some E₁)
    (P : Fin (plusRD X R ex).letters → Bool) (hPx : P (plusLo X R ex x) = false)
    (hPx' : P (plusLo X R ex (dualLetter x)) = false) (hPA : P (plusLo X R ex (colourAt X R s false)) = true)
    (hx : ∀ l, (plusML X R ex).isLine ((𝐓𝐋𝐔).lo l (plusLo X R ex x)))
    (hx' : ∀ l, (plusML X R ex).isLine ((𝐓𝐋𝐔).lo l (plusLo X R ex (dualLetter x))))
    (κ : Equiv.Perm (ClassVariant D DL DR C))
    (h : Expr.Untwisted (𝐓𝐋𝐔).σ (readDropK P (crossRightX (crossPinvX (a := plusLo X R ex x)
      (a' := plusLo X R ex (dualLetter x)) (c := plusLo X R ex (colourAt X R s false))
      (c₁ := plusLo X R ex (colourAt X R s false)) (plusRC X R ex x) E₁ (plusRK X R ex x))))) (j : ℕ) :
    ∀ ℓ, (𝐓𝐃).ConsistentNode (𝐥𝐰) (LiftedLetters.typedImage (plusTypedImage X R ex) κ _ h) ℓ →
      CrossAllReads j (LiftedLetters.typedImage (plusTypedImage X R ex) κ _ h) ℓ →
      CrossXFac (𝐥𝐰) (optPos [none, some j]) (optPos [some j, none])
        (LiftedLetters.typedImage (plusTypedImage X R ex) κ _ h) ℓ := by
  obtain ⟨s', ew, hcol, hew, hEq⟩ := plusX_table_crossRead X R ex s (dualLetter x) hy l hE₁
  have key : ∀ (A : Letter), A = colourAt X R s' false →
      ∀ (E : OExpr (plusRD X R ex).signature ([dualLetter x, A].map (plusLo X R ex))
        ([A, dualLetter x].map (plusLo X R ex))),
      HEq E (Expr.comp ew (Expr.tensor (boundedRead (plusLo X R ex (colourAt X R s' false)))
        (Expr.id ([dualLetter x].map (plusLo X R ex))))) → P (plusLo X R ex A) = true →
      ∀ (h : Expr.Untwisted (𝐓𝐋𝐔).σ (readDropK P (crossRightX (crossPinvX (a := plusLo X R ex x)
        (a' := plusLo X R ex (dualLetter x)) (c := plusLo X R ex A) (c₁ := plusLo X R ex A) (plusRC X R ex x) E
        (plusRK X R ex x))))),
      ∀ ℓ, (𝐓𝐃).ConsistentNode (𝐥𝐰) (LiftedLetters.typedImage (plusTypedImage X R ex) κ _ h) ℓ →
        CrossAllReads j (LiftedLetters.typedImage (plusTypedImage X R ex) κ _ h) ℓ →
        CrossXFac (𝐥𝐰) (optPos [none, some j]) (optPos [some j, none])
          (LiftedLetters.typedImage (plusTypedImage X R ex) κ _ h) ℓ := by
    intro A hA
    subst hA
    intro E hE hPA'
    obtain rfl := eq_of_heq hE
    rw [plusXR_drop_eq X R ex P x s' hPx hPx' hPA' hew]
    intro h
    exact plusXR_crossXFac X R ex x s' hy hew hx hx' κ h.1.1.2.1.2.1 j
  exact key _ hcol.symm E₁ hEq hPA h

set_option maxHeartbeats 4000000 in
/-- **The typed dual colour passing a letter from its left, its colour readers replaced, carries the reader of the
letter and factors** (Lemma 14.51): for the entry `E₂` of the table at the crossing of the colour `A` of the side `s`
with the letter, at every right lift and every consistent label; `P` replaces the readers of the colour and of its
dual. -/
theorem plusXDd_crossXFac (x : Letter) (s : Bool) (hxo : x.1 ∈ (routeLetters X).oldLetters) (l : ℕ)
    {E₂ : OExpr (plusRD X R ex).signature ([x, colourAt X R s false].map (plusLo X R ex))
      ([colourAt X R s false, x].map (plusLo X R ex))}
    (hE₂ : (plusX X R ex).table l [x, colourAt X R s false] [colourAt X R s false, x] = some E₂)
    (P : Fin (plusRD X R ex).letters → Bool) (hPA : P (plusLo X R ex (colourAt X R s false)) = true)
    (hPA' : P (plusLo X R ex (colourAt X R s true)) = true)
    (κ : Equiv.Perm (ClassVariant D DL DR C))
    (h : Expr.Untwisted (𝐓𝐋𝐔).σ (readDropK P (crossDualX (c' := plusLo X R ex (colourAt X R s true))
      (plusRC X R ex (colourAt X R s false))
      (crossLeftX (a := plusLo X R ex x) (c := plusLo X R ex (colourAt X R s false))
        (c₁ := plusLo X R ex (colourAt X R s false)) E₂) (plusRK X R ex (colourAt X R s false))))) (j : ℕ) :
    ∀ ℓ, (𝐓𝐃).ConsistentNode (𝐥𝐰) (LiftedLetters.typedImage (plusTypedImage X R ex) κ _ h) ℓ →
      CrossAllReads j (LiftedLetters.typedImage (plusTypedImage X R ex) κ _ h) ℓ →
      CrossXFac (𝐥𝐰) (optPos [none, some j]) (optPos [some j, none])
        (LiftedLetters.typedImage (plusTypedImage X R ex) κ _ h) ℓ := by
  obtain ⟨s', ew, hcol, hew, hEq⟩ := plusX_table_crossRead X R ex s x hxo l hE₂
  have hE₂r : readLettersOf E₂ = [plusLo X R ex (colourAt X R s false)] := by
    rw [readLettersOf_heq E₂ _ (by rw [← hcol]; rfl) (by rw [← hcol]; rfl) hEq]
    change readLettersOf ew ++ ((readLettersOf (Expr.id (S := (plusRD X R ex).signature)
      [plusLo X R ex (colourAt X R s' false)]) ++ [plusLo X R ex (colourAt X R s' false)]) ++ []) = _
    rw [readLettersOf_crossWordOne X R ex s' x hew, hcol]
    rfl
  have hd : plusLo X R ex (dualLetter (colourAt X R s false)) = plusLo X R ex (colourAt X R s true) := rfl
  have hcA : ∀ b ∈ readLettersOf (plusRC X R ex (colourAt X R s false)), P b = true := by
    rw [readLettersOf_plusRC]
    intro b hb
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl
    · exact hPA
    · rw [hd]; exact hPA'
  have hkA : ∀ b ∈ readLettersOf (plusRK X R ex (colourAt X R s false)), P b = true := by
    rw [readLettersOf_plusRK]
    intro b hb
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl
    · rw [hd]; exact hPA'
    · exact hPA
  have hEr : ∀ b ∈ readLettersOf E₂, P b = true := by
    rw [hE₂r]
    intro b hb
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
    subst hb
    exact hPA
  have hall := readLettersOf_crossDualX_crossLeftX_mem P (c' := plusLo X R ex (colourAt X R s true))
    (plusRC X R ex (colourAt X R s false)) E₂ (plusRK X R ex (colourAt X R s false)) hcA hEr hkA
  revert h
  rw [readDropK_eq_dropReads_true P _ hall]
  intro h
  obtain ⟨hsq, hW⟩ := plusCrossDual_drop_laws X R ex s x hxo l hE₂ (fun _ => true) (fun _ _ => rfl) κ h
  intro ℓ hc _
  exact crossXFac_of_square (hsq j ℓ hc) (hW ℓ hc)

end Plus

end SymPlGH.Paper.Section14Record
