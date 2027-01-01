module

public import SymPlGH.Paper.Section14PlusCrossDualWordMiddle
public import SymPlGH.Paper.Section14PlusCrossWordOneRightInv

/-!
# The typed crossing of a colour with a string has a right inverse (Lemma 14.51)

In the proof of Lemma 14.51 the crossings of the letters with the colour wires are unitary. At `D⁺` the typed crossing
of the colour of a side from the right with a string of old letters, at every right lift, has a right inverse at every
consistent label: the typed crossing of the colour with one old letter is a natural crossing coupon with a right inverse,
and a step of the crossing of the colour with a string is a composite of such crossings beside identities
(`plusTypedCrossWord_rightInv`). The table entry of the crossings with its reader replaced has a right inverse too
(`plusTypedTableRead_rightInv`).

* `RightInvAt`: a right inverse at every right lift;
* `rightInvAt_crossChainStep`: a step of the crossing of a colour with a string;
* `plusTypedCrossOne_rightInv`, `plusTypedCrossWord_rightInv`, `plusTypedTableRead_rightInv`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.StepsDiscs
open PlanarCounting.Statement (ExactFieldPresentation)

section Generic

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n} {H : Type} [Group H]
  {T : LiftedLetters R n H} {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  (I : T.CouponImage mat) (laws : R.Laws)

omit I in
theorem rightInvProp_comp_of' {u v w : List (Fin R.letters)} {f : OExpr R.signature u v} {g : OExpr R.signature v w}
    (hf : RightInvProp R laws _ _ f) (hg : RightInvProp R laws _ _ g) :
    RightInvProp R laws _ _ (Expr.comp f g) := fun ℓ hc => by
  obtain ⟨Wf, hWf⟩ := hf _ hc.1
  obtain ⟨Wg, hWg⟩ := hg _ hc.2.1
  refine ⟨Wf * Wg, ?_⟩
  rw [R.unitOf_comp laws f g ℓ hc, Matrix.mul_assoc, ← Matrix.mul_assoc (R.unitOf laws f ℓ.2.1), hWf,
    Matrix.one_mul, hWg]

omit I in
theorem rightInvProp_tensor_of' {u v u' v' : List (Fin R.letters)} {f : OExpr R.signature u v}
    {g : OExpr R.signature u' v'} (hf : RightInvProp R laws _ _ f) (hg : RightInvProp R laws _ _ g) :
    RightInvProp R laws _ _ (Expr.tensor f g) := fun ℓ hc => by
  obtain ⟨Wf, hWf⟩ := hf _ hc.1
  obtain ⟨Wg, hWg⟩ := hg _ hc.2.1
  exact R.unitOf_tensor_rightInv laws f g ℓ hc Wf Wg hWf hWg

omit I in
theorem rightInvProp_of_idOnly' {u v : List (Fin R.letters)} (e : OExpr R.signature u v) (he : Expr.IdOnly e) :
    RightInvProp R laws _ _ e := by
  obtain rfl := Expr.IdOnly.eq e he
  intro ℓ hc
  exact ⟨1, by rw [eq_of_heq (unitOf_idOnly laws e he ℓ hc), Matrix.one_mul]⟩

/-- **A right inverse at every right lift**: the typed images have a right inverse at every consistent label. -/
def RightInvAt {u v : List (Fin n)} (e : OExpr S u v) : Prop :=
  ∀ (κ : H) (h : Expr.Untwisted T.σ e), RightInvProp R laws _ _ (LiftedLetters.typedImage I κ e h)

theorem rightInvAt_sigma {u v u' v' : List (Fin n)} {e : OExpr S u v} {e' : OExpr S u' v'}
    (he : (⟨u, v, e⟩ : Σ u v, OExpr S u v) = ⟨u', v', e'⟩) (hp : RightInvAt I laws e) : RightInvAt I laws e' := by
  cases he
  exact hp

/-- **A step of the crossing of a colour with a string has a right inverse** when the crossing with its first letter
and that with the rest do. -/
theorem rightInvAt_crossChainStep {Y : List (Fin n)} {c y : Fin n}
    (C : OExpr S ([] ++ ([y] ++ [c])) ([c] ++ [y])) (M : OExpr S ([] ++ (Y ++ [c])) ([c] ++ Y))
    (hc : T.σ c = 1) (hpC : RightInvAt I laws C) (hpM : RightInvAt I laws M) :
    RightInvAt I laws (crossChainStep C M) := by
  intro κ h
  have hC : Expr.Untwisted T.σ C := h.2.1
  have hM : Expr.Untwisted T.σ M := h.1.2
  obtain ⟨CS, MS, hCS, hMS, hstep⟩ := exists_sigma_typedImage_crossChainStep I C M κ hc hC hM
  have rC := transfer_sigma (fun u v e => RightInvProp R laws u v e) hCS.symm (hpC _ hC)
  have rM := transfer_sigma (fun u v e => RightInvProp R laws u v e) hMS.symm (hpM _ hM)
  refine transfer_sigma (fun u v e => RightInvProp R laws u v e) hstep.symm ?_
  exact rightInvProp_comp_of' laws (rightInvProp_tensor_of' laws (rightInvProp_of_idOnly' laws _ trivial) rM)
    (rightInvProp_tensor_of' laws rC (rightInvProp_of_idOnly' laws _ trivial))

theorem rightInvAt_chain_of {Y Z : List (Fin n)} {c y : Fin n}
    (C : OExpr S [y, c] [c, y]) (M : OExpr S Z (c :: Y))
    (hZ : Z = Y ++ [c]) (hc : T.σ c = 1) (hpC : RightInvAt I laws C) (hpM : RightInvAt I laws M) :
    RightInvAt I laws (Expr.comp (Expr.tensor (Expr.id [y]) M)
      (SymPlGH.Evaluation.Odd.Record.Expr.tensor (u := [y,c]) (v := [c,y])
        (u' := Y) (v' := Y) C (Expr.id Y))) := by
  subst Z
  exact rightInvAt_crossChainStep I laws (Y := Y) C M hc hpC hpM

/-- An identity has a right inverse at every lift. -/
theorem rightInvAt_id (w : List (Fin n)) : RightInvAt I laws (Expr.id (S := S) w) := fun κ h =>
  rightInvProp_of_idOnly' laws _ (idOnly_typedImage I κ _ h trivial)

end Generic

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.NativeOwner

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

local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)
local notation "𝐟" => rangeSection (routeLetters X).K
local notation "𝐜" => starRingEnd (routeLetters X).K.K
local notation "𝐒" => (plusRD X R ex).signature
local notation "𝐀" => colourAt X R s false
local notation "𝐓" => (fun _ : ℕ => true)
local notation "𝐈" => plusTypedImage X R ex
local notation "𝐥𝐰" => plusTD_laws X R ex

set_option maxHeartbeats 2400000 in
/-- **The typed crossing of the colour of a side from the right with a string of old letters has a right inverse** at
every right lift (Lemma 14.51: the crossings are unitary). -/
theorem plusTypedCrossWord_rightInv (s : Bool) (Y : Word)
    (hY : ∀ y ∈ Y, y.1 ∈ (routeLetters X).oldLetters)
    {ew : OExpr 𝐒 ((Y ++ [𝐀]).map (plusLo X R ex)) ((𝐀 :: Y).map (plusLo X R ex))}
    (hew : crossWordR X R ex s false false Y = some ew) :
    RightInvAt 𝐈 𝐥𝐰 ew := by
  induction Y with
  | nil =>
    rw [crossWordR] at hew
    cases hew
    exact rightInvAt_sigma 𝐈 𝐥𝐰 (SymPlGH.Record.Direct.sigma_castSource _ _).symm (rightInvAt_id 𝐈 𝐥𝐰 _)
  | cons y Y ih =>
    rw [crossWordR] at hew
    obtain ⟨e₁, h₁, e⟩ := Option.bind_eq_some_iff.mp hew
    obtain ⟨e₂, h₂, rfl⟩ := Option.map_eq_some_iff.mp e
    have hp₁ : RightInvAt 𝐈 𝐥𝐰 e₁ := plusTypedCrossOne_rightInv X R ex s y (hY y List.mem_cons_self) h₁
    have hp₂ := ih (fun x hx => hY x (List.mem_cons_of_mem _ hx)) h₂
    have hσ : (𝐓𝐋𝐔).σ (plusLo X R ex 𝐀) = 1 := plusX_σ_strand X R ex s _ rfl
    have hstep := rightInvAt_chain_of 𝐈 𝐥𝐰 (Y := Y.map (plusLo X R ex)) e₁ e₂ (List.map_append ..) hσ hp₁ hp₂
    refine rightInvAt_sigma 𝐈 𝐥𝐰 ?_ hstep
    symm
    refine (SymPlGH.Record.Direct.sigma_castSource _ _).trans
      ((SymPlGH.Record.Direct.sigma_castTarget _ _).trans ?_)
    exact sigma_comp rfl (SymPlGH.Record.Direct.sigma_castSource _ _)

set_option maxHeartbeats 2400000 in
/-- **The table entry of the crossing of the colour of a side with a string of old letters, its reader replaced, has a
right inverse** at every right lift. -/
theorem plusTypedTableRead_rightInv (s : Bool) (Y : Word) (hY : ∀ y ∈ Y, y.1 ∈ (routeLetters X).oldLetters)
    (l : ℕ) {E₂ : OExpr 𝐒 ((Y ++ [𝐀]).map (plusLo X R ex)) ((𝐀 :: Y).map (plusLo X R ex))}
    (hE₂ : (plusX X R ex).table l (Y ++ [𝐀]) (𝐀 :: Y) = some E₂) :
    RightInvAt 𝐈 𝐥𝐰 (dropReads 𝐓 E₂) := by
  obtain ⟨s', ew, heq, hew, hE⟩ := plusX_table_crossRead_word X R ex s Y hY l hE₂
  have he : RightInvAt 𝐈 𝐥𝐰 (dropReads 𝐓 ew) := by
    erw [dropReads_eq_self_of_nil 𝐓 ew (readSlots_crossWordR_nil X R ex s' false false Y hew)]
    exact plusTypedCrossWord_rightInv X R ex s' Y hY hew
  have hc : RightInvAt 𝐈 𝐥𝐰 (dropReads 𝐓 (Expr.comp ew (Expr.tensor (boundedRead (plusLo X R ex (colourAt X R s' false)))
      (Expr.id (Y.map (plusLo X R ex)))))) := fun κ h =>
    rightInvProp_comp_of' 𝐥𝐰 (he κ h.1) (rightInvProp_of_idOnly' 𝐥𝐰 _
      (idOnly_typedImage 𝐈 κ _ h.2 (idOnly_dropReads_true _ ⟨⟨trivial, trivial⟩, trivial⟩)))
  have key : ∀ {u v u' v' : List (Fin (plusRD X R ex).letters)} {e : OExpr 𝐒 u v} {e' : OExpr 𝐒 u' v'},
      u = u' → v = v' → HEq e e' → RightInvAt 𝐈 𝐥𝐰 (dropReads 𝐓 e') → RightInvAt 𝐈 𝐥𝐰 (dropReads 𝐓 e) := by
    intro u v u' v' e e' hu hv h hp
    subst hu hv
    rw [eq_of_heq h]
    exact hp
  refine key ?_ ?_ hE hc
  · rw [heq]
  · simp only [heq, List.map_cons, List.singleton_append]

end SymPlGH.Paper.Section14Record
