module

public import SymPlGH.Paper.Section14PlusCrossWrapChiWord
public import SymPlGH.Paper.Section14PlusCrossWordRightInv

/-!
# The typed colour passing a whole string from its left at `D⁺` carries its numbers and factors (Lemma 14.51)

At a crossing wrap of `D⁺` by a string `Z` of old letters the colour `A` of a side passes `Z` from its left by the bent
crossing of the read cup of `Z`, the table entry of the crossing of `A` with `Z^∨` from the right and the read cap of
`Z` (`crossRightXW`, `crossPinvXW`). With the readers of the colour replaced by identities (`readDropK`), at every
right lift and at labels whose readers read the numbers `ns` of the positions of `Z` (`crossReadsPat`), the typed
colour passing `Z` carries the readers of `Z` at `ns` from its input to its output and these readers factor through it
(`plusXRW_crossXFac`).

* `readLettersOf_eq_nil_of_readSlots`, `readDropK_castTarget`, `readDropK_crossRightXW`, `readDropK_crossPinvXW`;
* `sigma_typedImage_plusReadCup`, `sigma_typedImage_plusReadCap`: the typed read cup and read cap of a string;
* `plusXRW_crossXFac`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.StepsDiscs
open SymPlGH.Paper.Section14Composite

section Drop

variable {n : ℕ} {S : CouponSignature n}

/-- An expression with no reader slot reads no letter. -/
theorem readLettersOf_eq_nil_of_readSlots : ∀ {u v : List (Fin n)} (e : Expr S u v), readSlots e = [] →
    readLettersOf e = []
  | _, _, .coupon _, _ => rfl
  | _, _, .id _, _ => rfl
  | _, _, .read _, h => by simp [readSlots] at h
  | _, _, .comp f g, h => by
      simp only [readSlots, List.append_eq_nil_iff, List.map_eq_nil_iff] at h
      show readLettersOf f ++ readLettersOf g = []
      rw [readLettersOf_eq_nil_of_readSlots f h.1, readLettersOf_eq_nil_of_readSlots g h.2]; rfl
  | _, _, .tensor f g, h => by
      simp only [readSlots, List.append_eq_nil_iff, List.map_eq_nil_iff] at h
      show readLettersOf f ++ readLettersOf g = []
      rw [readLettersOf_eq_nil_of_readSlots f h.1, readLettersOf_eq_nil_of_readSlots g h.2]; rfl

/-- The expression with its target cast has its readers replaced by kind as the expression. -/
theorem readDropK_castTarget (P : Fin n → Bool) {u v v' : List (Fin n)} (h : v = v') (e : Expr S u v) :
    readDropK P (Record.Direct.castTarget h e) = Record.Direct.castTarget h (readDropK P e) := by
  subst h
  rfl

/-- The colour passing a whole string from its left has its readers replaced in its bent crossing. -/
theorem readDropK_crossRightXW (P : Fin n → Bool) {Y : List (Fin n)} {c c₁ : Fin n}
    (pinv : OExpr S ([] ++ ([c] ++ Y)) (Y ++ ([c₁] ++ []))) :
    readDropK P (crossRightXW pinv) = crossRightXW (readDropK P pinv) := by
  unfold crossRightXW
  show Expr.comp (readDropK P (Expr.tensor pinv (Expr.id []))) (readDropK P (castSource _ _)) = _
  rw [readDropK_castSource]
  rfl

/-- The bent crossing of a whole string has its readers replaced piece by piece. -/
theorem readDropK_crossPinvXW (P : Fin n → Bool) {Y Yd : List (Fin n)} {c c₁ : Fin n} (rc : OExpr S [] (Y ++ Yd))
    (E : OExpr S (Yd ++ [c]) ([c₁] ++ Yd)) (rk : OExpr S (Yd ++ Y) []) :
    readDropK P (crossPinvXW rc E rk) = crossPinvXW (readDropK P rc) (readDropK P E) (readDropK P rk) := by
  unfold crossPinvXW
  show Expr.comp (readDropK P (Expr.tensor rc (Expr.tensor (Expr.id [c]) (Expr.id Y))))
    (readDropK P (castSource _ _)) = _
  rw [readDropK_castSource]
  show _ = Expr.comp _ (castSource _ (Expr.comp _ (castSource _ _)))
  congr 2

/-- With every reader replaced an expression has no reader slot. -/
theorem readSlots_dropReads_true : ∀ {u v : List (Fin n)} (e : Expr S u v), readSlots (dropReads (fun _ => true) e) = []
  | _, _, .coupon _ => rfl
  | _, _, .id _ => rfl
  | _, _, .read _ => rfl
  | _, _, .comp f g => by
      rw [dropReads_comp]
      simp only [readSlots, readSlots_dropReads_true f, readSlots_dropReads_true g, List.map_nil, List.append_nil]
  | _, _, .tensor f g => by
      rw [dropReads_tensor]
      simp only [readSlots, readSlots_dropReads_true f, readSlots_dropReads_true g, List.map_nil, List.append_nil]

/-- The typed image of an expression with its source and target cast, with its words. -/
theorem sigma_typedImage_castTS {L' : PlanarCounting.Statement.ExactFieldPresentation} {R' : RecordDatum L'}
    {H : Type} [Group H] {T' : LiftedLetters R' n H}
    {mat : ∀ k, Matrix (WordIdx T'.dim (S.output k)) (WordIdx T'.dim (S.input k)) L'.K}
    (I : T'.CouponImage mat) (ρ : H) {u u' v v' : List (Fin n)} (h₁ : u = u') (h₂ : v = v') (e : OExpr S u v)
    (hU : Expr.Untwisted T'.σ (Record.Direct.castTarget h₂ (castSource h₁ e))) (hU' : Expr.Untwisted T'.σ e) :
    (⟨_, _, LiftedLetters.typedImage I ρ (Record.Direct.castTarget h₂ (castSource h₁ e)) hU⟩ : Σ u v, OExpr R'.signature u v) =
      ⟨_, _, LiftedLetters.typedImage I ρ e hU'⟩ := by
  subst h₁ h₂
  rfl

/-- An expression with its source and target cast is untwisted when the expression is. -/
theorem untwisted_of_castTS {H : Type} [Group H] (σ : Fin n → H) {u u' v v' : List (Fin n)} (h₁ : u = u')
    (h₂ : v = v') (e : OExpr S u v) (hU : Expr.Untwisted σ (Record.Direct.castTarget h₂ (castSource h₁ e))) :
    Expr.Untwisted σ e := by
  subst h₁ h₂
  exact hU

/-- Two expressions with the same words equal up to their words are equal. -/
theorem eq_of_sigma_eq' {u v : List (Fin n)} {e e' : OExpr S u v}
    (h : (⟨u, v, e⟩ : Σ u v, OExpr S u v) = ⟨u, v, e'⟩) : e = e' := by
  cases h
  rfl

end Drop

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
/-- The typed letter of a letter of the expansion at a lift. -/
local notation "𝐭𝐋" => routeTypedLetter (routeKeyData X R).names (routePerm X)
/-- The dual law of the letters of the expansion. -/
local notation "𝐡𝐝" => (plusCore X R ex).lo_dual_datum (f := rangeSection (routeLetters X).K)
  (conj := starRingEnd (routeLetters X).K.K)
/-- The dual law of the letters of the typed datum. -/
local notation "𝐭𝐡𝐝" => (plusTD X R ex).lo_dual_datum (f := rangeSection (routeLetters X).K)
  (conj := starRingEnd (routeLetters X).K.K)

/-- **The typed read cup of a string** (Lemma 14.51): at the right lift `ρ`, the read cup of the typed string. -/
theorem sigma_typedImage_plusReadCup (Z : Word) (ρ : Equiv.Perm (ClassVariant D DL DR C))
    (h : Expr.Untwisted (𝐓𝐋𝐔).σ (readCup (plusLo X R ex) (letterCupOf (plusLo X R ex) 𝐡𝐝) Z)) :
    (⟨_, _, LiftedLetters.typedImage (plusTypedImage X R ex) ρ (readCup (plusLo X R ex) (letterCupOf (plusLo X R ex) 𝐡𝐝) Z)
      h⟩ : Σ u v, OExpr (plusTDatum X R ex).signature u v) =
      ⟨_, _, readCup (plusTD X R ex).lo (letterCupOf (R := plusTDatum X R ex) (plusTD X R ex).lo 𝐭𝐡𝐝)
        (typedWordAt (𝐓𝐋𝐔) (plusLo X R ex) 𝐭𝐋 Z ρ)⟩ := by
  kernel_exact typedImage_readCup (fun y l => (plusX_lo_typed X R ex y l).symm) (fun a => plusX_σ_dual' X R ex a)
    (fun y l => routeTypedLetter_dual (plusTD X R ex) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex) (tablePerm_dual D DL DR C X.fixed X.finite) y l)
    (plusTypedImage X R ex) 𝐡𝐝 𝐭𝐡𝐝 (plusX_cup_coupon X R ex) Z ρ h

/-- **The typed read cap of a string** (Lemma 14.51): at the right lift `ρ`, the read cap of the typed string at the
lift before it. -/
theorem sigma_typedImage_plusReadCap (Z : Word) (ρ : Equiv.Perm (ClassVariant D DL DR C))
    (h : Expr.Untwisted (𝐓𝐋𝐔).σ (readCap (plusLo X R ex) (letterCapOf (plusLo X R ex) 𝐡𝐝) Z)) :
    (⟨_, _, LiftedLetters.typedImage (plusTypedImage X R ex) ρ (readCap (plusLo X R ex) (letterCapOf (plusLo X R ex) 𝐡𝐝) Z)
      h⟩ : Σ u v, OExpr (plusTDatum X R ex).signature u v) =
      ⟨_, _, readCap (plusTD X R ex).lo (letterCapOf (R := plusTDatum X R ex) (plusTD X R ex).lo 𝐭𝐡𝐝)
        (typedWordAt (𝐓𝐋𝐔) (plusLo X R ex) 𝐭𝐋 Z (leftLift (𝐓𝐋𝐔).σ (Z.map (plusLo X R ex)) ρ))⟩ := by
  kernel_exact typedImage_readCap (fun y l => (plusX_lo_typed X R ex y l).symm) (fun a => plusX_σ_dual' X R ex a)
    (fun y l => routeTypedLetter_dual (plusTD X R ex) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex) (tablePerm_dual D DL DR C X.fixed X.finite) y l)
    (plusTypedImage X R ex) 𝐡𝐝 𝐭𝐡𝐝 (plusX_cap_coupon X R ex) Z ρ h

/-- The typed datum. -/
local notation "𝐓𝐃" => plusTDatum X R ex
/-- The laws of the typed datum. -/
local notation "𝐥𝐰" => plusTD_laws X R ex
local notation "𝐓" => (fun _ : ℕ => true)
local notation "𝐈" => plusTypedImage X R ex

/-- The colour passing a string `Z` from its left at `D⁺`: the bent crossing of the read cup of `Z`, the table entry
`E₁` of the crossing of the colour `A` with `Z^∨` from the right, and the read cap of `Z`. -/
abbrev plusXRW (A : Letter) (Z : Word)
    (E₁ : OExpr (plusRD X R ex).signature ((WordNode.dualWord Z ++ [A]).map (plusLo X R ex))
      ((A :: WordNode.dualWord Z).map (plusLo X R ex))) :
    OExpr (plusRD X R ex).signature (([] ++ ([plusLo X R ex A] ++ Z.map (plusLo X R ex))) ++ [])
      (Z.map (plusLo X R ex) ++ [plusLo X R ex A]) :=
  crossRightXW (crossPinvXW (Y := Z.map (plusLo X R ex)) (Yd := (WordNode.dualWord Z).map (plusLo X R ex))
    (c := plusLo X R ex A) (c₁ := plusLo X R ex A)
    (Record.Direct.castTarget (List.map_append ..) (readCup (plusLo X R ex) (letterCupOf (plusLo X R ex) 𝐡𝐝) Z))
    (Record.Direct.castTarget (by simp) (castSource (List.map_append ..) E₁))
    (castSource (List.map_append ..) (readCap (plusLo X R ex) (letterCapOf (plusLo X R ex) 𝐡𝐝) Z)))

/-- **The table entry of the crossing of a colour with a string of old letters reads only the colour.** -/
theorem readLettersOf_plusTableRead (s : Bool) (Z : Word) (hZ : ∀ y ∈ Z, y.1 ∈ (routeLetters X).oldLetters)
    (A : Letter) (hA : A = colourAt X R s false) (l : ℕ)
    {E : OExpr (plusRD X R ex).signature ((Z ++ [A]).map (plusLo X R ex)) ((A :: Z).map (plusLo X R ex))}
    (hE : (plusX X R ex).table l (Z ++ [A]) (A :: Z) = some E) : ∀ a ∈ readLettersOf E, a = plusLo X R ex A := by
  subst hA
  obtain ⟨s', ew, hcol, hew, hEq⟩ := plusX_table_crossRead_word X R ex s _ hZ l hE
  have hl := readLettersOf_heq E _ (by rw [hcol]; try simp) (by rw [hcol]; try simp) hEq
  rw [hl]
  intro a ha
  simp only [readLettersOf, readLettersOf_eq_nil_of_readSlots ew
    (readSlots_crossWordR_nil X R ex s' false false _ hew), List.nil_append, boundedRead, List.mem_append,
    List.mem_singleton, List.not_mem_nil, or_false, false_or] at ha
  rw [ha]
  try rw [hcol]

/-- The colour passing a string from its left, its colour readers replaced: the readers of the read cup and the read
cap of the string are kept, the reader of the table entry is replaced. -/
theorem readDropK_plusXRW (P : Fin (plusRD X R ex).letters → Bool) (s : Bool) (Z : Word) (A : Letter) (hA : A = colourAt X R s false)
    (hZ : ∀ y ∈ WordNode.dualWord Z, y.1 ∈ (routeLetters X).oldLetters) (l : ℕ)
    {E₁ : OExpr (plusRD X R ex).signature ((WordNode.dualWord Z ++ [A]).map (plusLo X R ex))
      ((A :: WordNode.dualWord Z).map (plusLo X R ex))}
    (hE₁ : (plusX X R ex).table l (WordNode.dualWord Z ++ [A])
      (A :: WordNode.dualWord Z) = some E₁)
    (hPZ : ∀ a ∈ (Z ++ WordNode.dualWord Z).map (plusLo X R ex), P a = false)
    (hPA : P (plusLo X R ex (A)) = true) :
    readDropK P (plusXRW X R ex (A) Z E₁) =
      crossRightXW (crossPinvXW (Y := Z.map (plusLo X R ex)) (Yd := (WordNode.dualWord Z).map (plusLo X R ex))
        (c := plusLo X R ex (A)) (c₁ := plusLo X R ex (A))
        (Record.Direct.castTarget (List.map_append ..) (readCup (plusLo X R ex) (letterCupOf (plusLo X R ex) 𝐡𝐝) Z))
        (Record.Direct.castTarget (by simp) (castSource (List.map_append ..) (dropReads 𝐓 E₁)))
        (castSource (List.map_append ..) (readCap (plusLo X R ex) (letterCapOf (plusLo X R ex) 𝐡𝐝) Z))) := by
  subst hA
  rw [readDropK_crossRightXW, readDropK_crossPinvXW, readDropK_castTarget, readDropK_castTarget,
    readDropK_castSource, readDropK_castSource]
  have hE : readDropK P E₁ = dropReads 𝐓 E₁ :=
    readDropK_eq_dropReads_true P E₁ (fun a ha => by
      rw [readLettersOf_plusTableRead X R ex s _ hZ _ rfl l hE₁ a ha]; exact hPA)
  have e1 : readLettersOf (readCup (plusLo X R ex) (letterCupOf (plusLo X R ex) 𝐡𝐝) Z) =
      (Z ++ WordNode.dualWord Z).map (plusLo X R ex) := readLettersOf_readCup _ _ Z
  have e2 : readLettersOf (readCap (plusLo X R ex) (letterCapOf (plusLo X R ex) 𝐡𝐝) Z) =
      (WordNode.dualWord Z ++ Z).map (plusLo X R ex) := readLettersOf_readCap _ _ Z
  rw [hE, readDropK_eq_self P _ (by rw [e1]; exact fun a ha => hPZ a ha),
    readDropK_eq_self P _ (by
      rw [e2]
      intro a ha
      refine hPZ a ?_
      simp only [List.map_append, List.mem_append] at ha ⊢
      exact ha.symm)]

/-- The lift before a string at the right lift `κ`. -/
local notation "𝛒" => leftLift (𝐓𝐋𝐔).σ (Z.map (plusLo X R ex)) κ
/-- The typed string at the lift before it. -/
local notation "𝐰𝐙" => typedWordAt (𝐓𝐋𝐔) (plusLo X R ex) 𝐭𝐋 Z 𝛒

set_option maxHeartbeats 16000000 in
/-- **The typed colour passing a string of old letters from its left, its colour readers replaced, carries the numbers
of the string and factors** (Lemma 14.51): at every right lift `κ` and at labels whose readers read the numbers `ns` of
the positions of the string `Z` (`crossReadsPat`), the readers of `Z` at `ns` after the colour pass to the readers of
`Z` at `ns` before the colour and factor through it; the letters of `Z` and their duals are lines, the duals are old,
and `P` replaces the readers of the colour and keeps those of the letters of `Z` and their duals. -/
theorem plusXRW_crossXFac (s : Bool) (Z : Word) (A : Letter) (hA : A = colourAt X R s false) (hZ : ∀ y ∈ WordNode.dualWord Z, y.1 ∈ (routeLetters X).oldLetters)
    (hx : ∀ y ∈ Z, ∀ l, (plusML X R ex).isLine ((𝐓𝐋𝐔).lo l (plusLo X R ex y)))
    (hx' : ∀ y ∈ Z, ∀ l, (plusML X R ex).isLine ((𝐓𝐋𝐔).lo l (plusLo X R ex (dualLetter y)))) (l : ℕ)
    {E₁ : OExpr (plusRD X R ex).signature ((WordNode.dualWord Z ++ [A]).map (plusLo X R ex))
      ((A :: WordNode.dualWord Z).map (plusLo X R ex))}
    (hE₁ : (plusX X R ex).table l (WordNode.dualWord Z ++ [A])
      (A :: WordNode.dualWord Z) = some E₁)
    (P : Fin (plusRD X R ex).letters → Bool) (hPZ : ∀ a ∈ (Z ++ WordNode.dualWord Z).map (plusLo X R ex), P a = false)
    (hPA : P (plusLo X R ex (A)) = true) (κ : Equiv.Perm (ClassVariant D DL DR C))
    (h : Expr.Untwisted (𝐓𝐋𝐔).σ (readDropK P (plusXRW X R ex (A) Z E₁))) (ns : ℕ → ℕ) :
    ∀ ℓ, (𝐓𝐃).ConsistentNode (𝐥𝐰) (LiftedLetters.typedImage 𝐈 κ _ h) ℓ →
      LayerReads (crossReadsPat Z.length ns) (LiftedLetters.typedImage 𝐈 κ _ h) ℓ →
      CrossXFac (𝐥𝐰) (colPos 1 (fun k => some (ns k))) (strPos Z.length (fun k => some (ns k)))
        (LiftedLetters.typedImage 𝐈 κ _ h) ℓ := by
  subst hA
  revert h
  rw [readDropK_plusXRW X R ex P s Z _ rfl hZ l hE₁ hPZ hPA]
  intro h
  have hσA : (𝐓𝐋𝐔).σ (plusLo X R ex (colourAt X R s false)) = 1 := plusX_σ_strand X R ex s _ rfl
  have hY : wordPerm (𝐓𝐋𝐔).σ ((WordNode.dualWord Z).map (plusLo X R ex)) *
      wordPerm (𝐓𝐋𝐔).σ (Z.map (plusLo X R ex)) = 1 :=
    (𝐓𝐋𝐔).wordPerm_dualWord (plusLo X R ex) (fun x => by rw [plusX_σ_dual']; exact inv_mul_cancel _) Z
  have hp := h.1.1
  have hp2' := (untwisted_castSource _ _).mp hp.2
  have hp3' := (untwisted_castSource _ _).mp hp2'.2
  obtain ⟨pinvS, hq1, hq2⟩ := sigma_typedImage_crossRightXW 𝐈 _ κ hσA hσA hp
  obtain ⟨rcS, ES, rkS, h1, h2, h3, h4⟩ := exists_sigma_typedImage_crossPinvXW 𝐈 _ _ _ κ hσA hσA hY hp.1.1
    hp2'.1.2.1 hp3'.2.2
  have hpe : pinvS = crossPinvXW rcS ES rkS := eq_of_sigma_eq' (hq1.trans h4)
  subst hpe
  have hwl : (𝐰𝐙).length = Z.length := length_typedWordAt _ _ _ Z 𝛒
  -- the typed read cup and read cap
  have hrcS : (⟨_, _, rcS⟩ : Σ u v, OExpr (𝐓𝐃).signature u v) =
      ⟨_, _, readCup (plusTD X R ex).lo (letterCupOf (R := plusTDatum X R ex) (plusTD X R ex).lo 𝐭𝐡𝐝) 𝐰𝐙⟩ :=
    h1.trans ((sigma_typedImage_castTgt 𝐈 _ _ _ _).trans (sigma_typedImage_plusReadCup X R ex Z 𝛒 _))
  have hrkS : (⟨_, _, rkS⟩ : Σ u v, OExpr (𝐓𝐃).signature u v) =
      ⟨_, _, readCap (plusTD X R ex).lo (letterCapOf (R := plusTDatum X R ex) (plusTD X R ex).lo 𝐭𝐡𝐝) 𝐰𝐙⟩ :=
    h3.trans ((sigma_typedImage_castSrc 𝐈 _ _ _ _).trans (sigma_typedImage_plusReadCap X R ex Z κ _))
  -- the typed crossing
  have hsE := h2.trans (sigma_typedImage_castTS 𝐈 _ _ _ _ _ (untwisted_of_castTS _ _ _ _ hp2'.1.2.1))
  have hEs : readSlots ES = [] := transfer_sigma (fun _ _ e => readSlots e = []) hsE.symm
    ((readSlots_typedImage (I := 𝐈) _ _ _).trans (readSlots_dropReads_true _))
  have hdl : (WordNode.dualWord Z).length = (𝐰𝐙).length := by rw [hwl, Record.Direct.length_dualWord]
  have hEl := transfer_sigma (fun u v e => ∀ ℓ, (𝐓𝐃).ConsistentNode (𝐥𝐰) e ℓ → (𝐓𝐃).topLabel e ℓ = 1 ∧
      (𝐓𝐃).unitOf (𝐥𝐰) e ℓ * (𝐓𝐃).selAtO (𝐥𝐰) u (appPos (WordNode.dualWord Z).length
        (fun k => some (ns ((𝐰𝐙).length - 1 - k))) fun _ => none) =
        (𝐓𝐃).selAtO (𝐥𝐰) v (appPos 1 (fun _ => none) (fun k => some (ns ((𝐰𝐙).length - 1 - k)))) *
          (𝐓𝐃).unitOf (𝐥𝐰) e ℓ ∧
      ∃ W : Matrix ((𝐓𝐃).Reg × WordIdx (𝐓𝐃).letterDim u) ((𝐓𝐃).Reg × WordIdx (𝐓𝐃).letterDim v) (routeLetters X).K.K,
        (𝐓𝐃).unitOf (𝐥𝐰) e ℓ * W = 1) hsE.symm (fun ℓE hcE =>
      ⟨topOne_of_plainPass (𝐥𝐰) _ (plusTypedTableRead_bent X R ex s _ hZ l hE₁ _ _).1 ℓE hcE,
        plusTypedTableRead_square X R ex s _ hZ l hE₁ (fun k => some (ns ((𝐰𝐙).length - 1 - k))) _ _ ℓE hcE,
        plusTypedTableRead_rightInv X R ex s _ hZ l hE₁ _ _ ℓE hcE⟩)
  have hYl : ((𝐓𝐋𝐔).word (Z.map (plusLo X R ex)) 𝛒).length = (𝐰𝐙).length := by
    rw [LiftedLetters.length_word, List.length_map, hwl]
  have hYdl : ((𝐓𝐋𝐔).word ((WordNode.dualWord Z).map (plusLo X R ex)) κ).length = (𝐰𝐙).length := by
    rw [LiftedLetters.length_word, List.length_map, hdl]
  have key := crossXFac_crossRightXW_datum (plusTD X R ex) (plusTD_rangeSection X R ex) (routeLetters X).conj_emb
    (𝐥𝐰) (plusMLs X R ex) (plusML_row X R ex) 𝐰𝐙
    (fun a ha => by
      obtain ⟨y, hy, l', rfl⟩ := mem_typedWordAt_of (𝐓𝐋𝐔) (plusLo X R ex) _ Z 𝛒 a ha
      exact ⟨plus_isLine_typed X R ex (hx y hy) l', plus_isLine_typed_datumDual X R ex (hx' y hy) l',
        plus_isLine_typed_dual X R ex (hx' y hy) l'⟩)
    rcS ES rkS hrcS hrkS hYl hYdl hEs ns (fun ℓE hcE => by
      obtain ⟨t1, t2, t3⟩ := hEl ℓE hcE
      refine ⟨t1, ?_, t3⟩
      rw [appendPosO_eq_appPos, appendPosO_eq_appPos, LiftedLetters.length_word, List.length_map]
      exact t2)
  refine transfer_sigma (fun u v e => ∀ ℓ, (𝐓𝐃).ConsistentNode (𝐥𝐰) e ℓ →
      LayerReads (crossReadsPat Z.length ns) e ℓ →
      CrossXFac (𝐥𝐰) (colPos 1 (fun k => some (ns k))) (strPos Z.length (fun k => some (ns k))) e ℓ) hq2.symm ?_
  intro ℓ hc hr
  have := key ℓ hc (by rw [hwl]; exact hr)
  rw [LiftedLetters.length_word, List.length_map] at this
  exact this

end SymPlGH.Paper.Section14Record
