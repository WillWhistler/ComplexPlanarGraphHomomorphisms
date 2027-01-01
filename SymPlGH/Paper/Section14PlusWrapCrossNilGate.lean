module

public import SymPlGH.Paper.Section14PlusCrossWrapEmptyGate
public import SymPlGH.Paper.Section14PlusCrossWrapEmptyChi
public import SymPlGH.Paper.Section14PlusWrapCrossNilVal
public import SymPlGH.Paper.Section14PlusWrapCrossGateWord

/-!
# The gate of a crossing wrap by the empty string is the identity (Lemma 14.51 with no letter)

The crossings of the colour wires with the empty string, their colour readers replaced, are identities and colour
snakes (`PlusSnakeShape`). A colour snake at the genuine cup and cap of the colour is the identity (the snake identity).
So the plain value of the typed gate of a crossing wrap by the empty string is the identity matrix (`ValOne`), its value
at the lifts is the identity, and the map of the gate fixes the value of the wrapped disc
(`wrapCrossNilMap_stationRow_eq`, `plus_wrapCrossNil_fix`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs

open Matrix SymPlGH.Evaluation.Odd.Record RecordDatum SymPlGH.Record.Direct
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

section ValOne

variable {L : ExactFieldPresentation} (R : RecordDatum L)

/-- **A plain expression whose value is the identity**: its source and target agree and its plain value is the
identity matrix. -/
def ValOne {u v : List (Fin R.letters)} (e : OExpr R.signature u v) : Prop :=
  Expr.PlainPass R e ∧ ∃ h : u = v, HEq (Expr.value R.letterDim R.signatureMat e)
    (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)

variable {R}

theorem valOne_of_idOnly {u v : List (Fin R.letters)} (e : OExpr R.signature u v) (he : Expr.IdOnly e) :
    ValOne R e :=
  ⟨plainPass_of_idOnly e he, Expr.IdOnly.eq e he, value_idOnly e he⟩

theorem valOne_comp {u v w : List (Fin R.letters)} {f : OExpr R.signature u v} {g : OExpr R.signature v w}
    (hf : ValOne R f) (hg : ValOne R g) : ValOne R (Expr.comp f g) := by
  obtain ⟨pf, ef, vf⟩ := hf
  obtain ⟨pg, eg, vg⟩ := hg
  refine ⟨⟨pf, pg⟩, ef.trans eg, ?_⟩
  subst ef eg
  rw [Expr.value, eq_of_heq vf, eq_of_heq vg, Matrix.mul_one]

theorem valOne_tensor {u v u' v' : List (Fin R.letters)} {f : OExpr R.signature u v} {g : OExpr R.signature u' v'}
    (hf : ValOne R f) (hg : ValOne R g) : ValOne R (Expr.tensor f g) := by
  obtain ⟨pf, ef, vf⟩ := hf
  obtain ⟨pg, eg, vg⟩ := hg
  refine ⟨⟨pf, pg⟩, by rw [ef, eg], ?_⟩
  subst ef eg
  refine heq_of_eq ?_
  rw [Expr.value, eq_of_heq vf, eq_of_heq vg, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

theorem valOne_castSource {u u' v : List (Fin R.letters)} (h : u = u') {e : OExpr R.signature u v}
    (he : ValOne R e) : ValOne R (castSource h e) := by
  subst h; exact he

theorem valOne_of_heq {u v u' v' : List (Fin R.letters)} {e : OExpr R.signature u v} {e' : OExpr R.signature u' v'}
    (h : (⟨u, v, e⟩ : Σ u v, OExpr R.signature u v) = ⟨u', v', e'⟩) (he : ValOne R e) : ValOne R e' :=
  transfer_sigma (fun u v E => ValOne R E) h he

variable (laws : R.Laws)

/-- **The unit value of an expression of value the identity is the identity**, at every consistent label. -/
theorem unitOf_heq_one_of_valOne {u v : List (Fin R.letters)} {e : OExpr R.signature u v} (he : ValOne R e)
    (ℓ : Expr.Labels R.Perms R.readerCount e) (hc : R.ConsistentNode laws e ℓ) :
    HEq (R.unitOf laws e ℓ) (1 : Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim u) L.K) := by
  obtain ⟨hp, huv, hv⟩ := he
  rw [unitOf_eq_one_kron_value laws e hp ℓ hc]
  subst huv
  rw [eq_of_heq hv, Matrix.one_kronecker_one]

end ValOne

section Snake

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **The colour snake is the identity** (the snake identity at the genuine cup and cap): the dual colour passing the
empty string, its crossing with the empty string an expression of identities, has the identity as value when the two
dual colour letters agree. -/
theorem valOne_crossDualXW_nil {c c₁ c'₀ c'₁ : Fin R.letters} (cA : OExpr R.signature [] [c₁, c'₁])
    (Lx : OExpr R.signature ([] ++ ([] ++ [c₁])) ([c] ++ [])) (kA : OExpr R.signature [c'₀, c] [])
    (hcA : Expr.PlainPass R cA) (hL : Expr.IdOnly Lx) (hkA : Expr.PlainPass R kA)
    (hcup : ∀ y o, Expr.value R.letterDim R.signatureMat cA (y, (o, ())) () = if y.val = o.val then 1 else 0)
    (hcap : ∀ i x, Expr.value R.letterDim R.signatureMat kA () (i, (x, ())) = if i.val = x.val then 1 else 0)
    (e₀ : R.letterDim c'₀ = R.letterDim c) (e₁ : R.letterDim c'₁ = R.letterDim c₁) (hc' : c'₀ = c'₁) :
    ValOne R (Section14Record.crossDualXW cA Lx kA) := by
  refine ⟨plainPass_crossDualXW cA Lx kA hcA (plainPass_of_idOnly Lx hL) hkA, by simp [hc'], ?_⟩
  have hLc : c₁ = c := by
    have := Expr.IdOnly.eq Lx hL
    simpa using this
  subst hc' hLc
  refine heq_of_eq ?_
  ext ⟨o, ⟨⟩⟩ ⟨i, ⟨⟩⟩
  have hv := value_crossDualXW_apply_genuine R.letterDim R.signatureMat cA Lx kA hcup hcap e₀ e₁ () o i ()
  have hLv := eq_of_heq (value_idOnly Lx hL)
  have hae : ∀ x : Fin (R.letterDim c₁), (appendEquiv R.letterDim [] [c₁]).symm ((), (x, ())) =
      ((x, ()) : WordIdx R.letterDim ([] ++ [c₁])) := fun x => by simp [appendEquiv]
  erw [hv, hLv, hae]
  simp only [Matrix.one_apply, Prod.mk.injEq, and_true, Fin.ext_iff, Fin.val_cast]
  by_cases h : (i : ℕ) = o
  · simp [h]
  · simp [h, Ne.symm h]

end Snake


section CompOne

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)

/-- **The composite step with an identity local matrix keeps a probe row supported on its word.** -/
theorem compP_lmatM_one (w : List (Fin R.letters)) (G : M.PRow) (hG : ∀ p o q, p.1 ≠ w → G p o q = 0) :
    M.compP w (ML.lmatM (1 : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K)) G = G := by
  funext p o q
  obtain ⟨w', p'⟩ := p
  unfold MoritaLines.compP
  by_cases hw : w' = w
  · subst hw
    have hr : ∀ r, ML.lmatM (1 : Matrix (R.Reg × WordIdx R.letterDim w') (R.Reg × WordIdx R.letterDim w') L.K)
        ⟨w', p'⟩ ⟨w', r⟩ = if p' = r then 1 else 0 := by
      intro r
      rw [ML.lmatM_mk]
      unfold MultLines.basisRow
      rw [Matrix.one_mulVec, ML.basisCoef_basisVec]
    simp only [hr, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  · rw [hG ⟨w', p'⟩ o q hw]
    refine Finset.sum_eq_zero fun r _ => ?_
    unfold MultLines.lmatM
    rw [dite_eq_right hw, mul_zero]

/-- The composite step with a local matrix equal, up to its words, to the identity keeps a probe row supported on the
word. -/
theorem compP_lmatM_heq_one {w w' : List (Fin R.letters)} (hw : w' = w)
    (Γ : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w') L.K)
    (hΓ : HEq Γ (1 : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K))
    (G : M.PRow) (hG : ∀ p o q, p.1 ≠ w → G p o q = 0) : M.compP w (ML.lmatM Γ) G = G := by
  subst hw
  cases hΓ
  exact compP_lmatM_one ML _ G hG

end CompOne

end SymPlGH.Paper.StepsDiscs

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.StepsDiscs

section NilGate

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
local notation "𝐓𝐃" => plusTDatum X R ex
local notation "𝐥𝐰" => plusTD_laws X R ex
local notation "𝐥𝐨" => plusLo X R ex
local notation "𝐭𝐋" => routeTypedLetter (routeKeyData X R).names (routePerm X)
local notation "𝐀" s:max => colourAt X R s false
local notation "𝐀'" s:max => colourAt X R s true
local notation "𝐓" => fun _ : ℕ => true
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X R ex (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a
local notation "𝐫𝐝" => fun a => (plusRD X R ex).readerCount a
local notation "𝐦𝐌" => routeMatM (plusCore X R ex) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
local notation "𝐦" => routeMat (plusCore X R ex) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)

set_option maxHeartbeats 8000000 in
/-- **The typed colour snake is the identity** (the snake identity at the genuine cup and cap of the colour, Lemma
14.51 with no letter): for the dual colour of the side `s` passing the empty string, with every reader replaced, its
typed image at every right lift has the identity as value. -/
theorem plusXD0_valOne (s : Bool)
    (Lx : OExpr (plusRD X R ex).signature ([] ++ ([] ++ [𝐥𝐨 (𝐀 s)])) ([𝐥𝐨 (𝐀 s)] ++ []))
    (hL : Expr.IdOnly (dropReads 𝐓 Lx)) (κ : Equiv.Perm (ClassVariant D DL DR C))
    (h : Expr.Untwisted (𝐓𝐋𝐔).σ (dropReads 𝐓 (crossDualXW (Y := []) (c := 𝐥𝐨 (𝐀 s)) (c₁ := 𝐥𝐨 (𝐀 s))
      (c'₀ := 𝐥𝐨 (𝐀' s)) (c'₁ := 𝐥𝐨 (𝐀' s)) (plusRC X R ex (𝐀 s)) Lx (plusRK X R ex (𝐀 s))))) :
    ValOne (𝐓𝐃) (LiftedLetters.typedImage (plusTypedImage X R ex) κ _ h) := by
  have hσA : (𝐓𝐋𝐔).σ (𝐥𝐨 (𝐀 s)) = 1 := plusX_σ_strand X R ex s _ rfl
  have hσA' : (𝐓𝐋𝐔).σ (𝐥𝐨 (𝐀' s)) = 1 := plusX_σ_strand X R ex s _ rfl
  obtain ⟨cAS, LS, kAS, h1, h2, h3, h4⟩ := exists_sigma_typedImage_crossDualXW (plusTypedImage X R ex)
    (dropReads 𝐓 (plusRC X R ex (𝐀 s))) (dropReads 𝐓 Lx) (dropReads 𝐓 (plusRK X R ex (𝐀 s))) κ hσA hσA hσA' hσA'
    h.1.2.2 h.2.1.2.1 h.2.2.1
  refine valOne_of_heq h4.symm ?_
  have hcupV := plusTypedWordCup_plainValue X R ex (𝐀 s) κ _
    (dropReads_eq_self_of_nil 𝐓 _ (readSlots_wordCup_of (readSlots_letterCupOf _ _) _)) _
    (idOnly_dropReads_true _ (couponFree_readsOn _)) h.1.2.2
  have hcA := transfer_sigma (fun _ _ E => Expr.PlainPass (𝐓𝐃) E ∧
      HEq (Expr.value (𝐓𝐃).letterDim (𝐓𝐃).signatureMat E) (letterCupMat (𝐓𝐃) ((plusTD X R ex).lo (𝐭𝐋 (𝐀 s) κ))))
    h1.symm hcupV
  have hcapV := plusTypedWordCap_plainValue X R ex (𝐀 s) (leftLift (𝐓𝐋𝐔).σ [] κ) _
    (dropReads_eq_self_of_nil 𝐓 _ (readSlots_wordCap_of (readSlots_letterCapOf _ _) _)) _
    (idOnly_dropReads_true _ (couponFree_readsOn _)) h.2.2.1
  have hkA := transfer_sigma (fun _ _ E => Expr.PlainPass (𝐓𝐃) E ∧
      HEq (Expr.value (𝐓𝐃).letterDim (𝐓𝐃).signatureMat E) (letterCapMat (𝐓𝐃) ((plusTD X R ex).lo
        (𝐭𝐋 (𝐀 s) (leftLift (𝐓𝐋𝐔).σ ([𝐀 s].map 𝐥𝐨) (leftLift (𝐓𝐋𝐔).σ [] κ))))))
    h3.symm hcapV
  have hLS : Expr.IdOnly LS := transfer_sigma (fun _ _ E => Expr.IdOnly E) h2.symm
    (typedImage_idOnly (plusTypedImage X R ex) κ _ h.2.1.2.1 hL)
  have hll : leftLift (𝐓𝐋𝐔).σ ([𝐀 s].map 𝐥𝐨) (leftLift (𝐓𝐋𝐔).σ [] κ) = leftLift (𝐓𝐋𝐔).σ [] κ := by
    simp [leftLift, wordPerm_cons, wordPerm_nil, hσA]
  have hd1 := plusX_lo_dual_lift X R ex (𝐀 s) κ
  rw [hσA, one_mul] at hd1
  have hd0 := plusX_lo_dual_lift X R ex (𝐀 s) (leftLift (𝐓𝐋𝐔).σ [] κ)
  rw [hσA, one_mul] at hd0
  have hcl' : (𝐓𝐋𝐔).lo (leftLift (𝐓𝐋𝐔).σ [] κ) (𝐥𝐨 (𝐀' s)) = (𝐓𝐋𝐔).lo κ (𝐥𝐨 (𝐀' s)) := by
    simp [leftLift, wordPerm_nil]
  exact valOne_crossDualXW_nil cAS LS kAS hcA.1 hLS hkA.1
    (cup_apply_of_heq ((plusTD X R ex).cupsGenuine (plusTD_rangeSection X R ex)) (plusX_lo_typed X R ex _ _) hd1 _
      hcA.2)
    (cap_apply_of_heq ((plusTD X R ex).capsGenuine (plusTD_rangeSection X R ex)) (by rw [hll]; exact hd0)
      (by rw [plusX_lo_typed, hll]) _ hkA.2)
    ((plus_letterDim_colour_lift X R ex s true _).trans (plus_letterDim_colour_lift X R ex s false _).symm)
    ((plus_letterDim_colour_lift X R ex s true _).trans (plus_letterDim_colour_lift X R ex s false _).symm)
    hcl'

set_option maxHeartbeats 4000000 in
/-- **Crossings assembled from identities and colour snakes have typed images of value the identity** (Lemma 14.51, the
crossings of a wrap by the empty string). -/
theorem plusSnakeShape_valOne {u v : List (Fin (plusRD X R ex).letters)} {e : OExpr (plusRD X R ex).signature u v}
    (he : PlusSnakeShape X R ex e) :
    ∀ (κ : Equiv.Perm (ClassVariant D DL DR C)) (h : Expr.Untwisted (𝐓𝐋𝐔).σ e),
      ValOne (𝐓𝐃) (LiftedLetters.typedImage (plusTypedImage X R ex) κ e h) := by
  induction he with
  | idOnly e hid => exact fun κ h => valOne_of_idOnly _ (typedImage_idOnly (plusTypedImage X R ex) κ e h hid)
  | snake s Lx hL => exact fun κ h => plusXD0_valOne X R ex s Lx hL κ h
  | comp f g _ _ ihf ihg => exact fun κ h => valOne_comp (ihf κ h.1) (ihg κ h.2)
  | tensor f g _ _ ihf ihg =>
      exact fun κ h => valOne_of_heq (sigma_typedImage_tensor (plusTypedImage X R ex) κ f g h).symm
        (valOne_tensor (ihf _ h.1) (ihg κ h.2))
  | castSource hu e _ ih =>
      exact fun κ h => valOne_of_heq (sigma_typedImage_castSrc (plusTypedImage X R ex) κ hu e h).symm (ih κ _)


set_option maxHeartbeats 16000000 in
/-- **The value at the lifts of the gate of a crossing wrap by the empty string is the identity** (Lemma 14.51 with no
letter): for the parts read with mirrors, the identity `eP` of the port and the cup `cupE` of the empty string being
expressions of identities and the typed crossings `chiE` having the identity as value, at labels of the gate that are
lift-consistent, the value of the gate at the lifts is, up to its words, the identity matrix. -/
theorem plus_wrapCrossNil_gate_one (ρ : Equiv.Perm (ClassVariant D DL DR C))
    {wP up Cw : List (Fin (plusRD X R ex).letters)}
    (eP : OExpr (plusRD X R ex).signature wP wP) (heP : Expr.IdOnly eP)
    (cupE : OExpr (plusRD X R ex).signature [] Cw) (hcup : Expr.IdOnly cupE)
    (chiE : OExpr (plusRD X R ex).signature (wP ++ []) ([] ++ up))
    (h₁ : (wP ++ []) ++ [] = wP ++ Cw) (hchi : Expr.Untwisted (𝐓𝐋𝐔).σ chiE)
    (hχV : ValOne (𝐓𝐃) (LiftedLetters.typedImage (plusTypedImage X R ex) (leftLift (𝐓𝐋𝐔).σ [] ρ) chiE hchi))
    (μG : Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝)
      (wrapYGate ((plusRD X R ex).toMirrors eP) ((plusRD X R ex).toMirrors cupE) (idsE [])
        ((plusRD X R ex).toMirrors chiE) h₁))
    (hc : (𝐓𝐃).LiftConsistentNode (𝐥𝐰) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage (𝐥𝐰)) (𝐦𝐌) (plusTwist X R ex)
      (plusAct X R ex) (𝐫𝐝) ρ
      (wrapYGate ((plusRD X R ex).toMirrors eP) ((plusRD X R ex).toMirrors cupE) (idsE [])
        ((plusRD X R ex).toMirrors chiE) h₁) μG) :
    ∃ hw : (𝐓𝐋𝐔).word (wP ++ []) (leftLift (𝐓𝐋𝐔).σ (wP ++ []) ρ * 1) =
        (𝐓𝐋𝐔).word (([] ++ up) ++ []) (leftLift (𝐓𝐋𝐔).σ (([] ++ up) ++ []) ρ),
      HEq ((𝐓𝐋𝐔).typedVal (𝐥𝐰) (𝐦𝐌) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) (leftLift (𝐓𝐋𝐔).σ (wP ++ []) ρ * 1) ρ
          (wrapYGate ((plusRD X R ex).toMirrors eP) ((plusRD X R ex).toMirrors cupE) (idsE [])
            ((plusRD X R ex).toMirrors chiE) h₁) μG 1 1)
        (1 : Matrix ((𝐓𝐃).Reg × WordIdx (𝐓𝐃).letterDim ((𝐓𝐋𝐔).word (([] ++ up) ++ [])
            (leftLift (𝐓𝐋𝐔).σ (([] ++ up) ++ []) ρ)))
          ((𝐓𝐃).Reg × WordIdx (𝐓𝐃).letterDim ((𝐓𝐋𝐔).word (([] ++ up) ++ [])
            (leftLift (𝐓𝐋𝐔).σ (([] ++ up) ++ []) ρ))) (routeLetters X).K.K) := by
  have hE : (plusRD X R ex).toMirrors (wrapYGate eP cupE (idsE []) chiE h₁) =
      wrapYGate ((plusRD X R ex).toMirrors eP) ((plusRD X R ex).toMirrors cupE) (idsE [])
        ((plusRD X R ex).toMirrors chiE) h₁ :=
    mapSig_wrapYGate _ _ _ eP cupE chiE h₁
  suffices key : ∀ (E : OExpr (plusRD X R ex).withMirrors.signature (wP ++ []) (([] ++ up) ++ []))
      (_ : (plusRD X R ex).toMirrors (wrapYGate eP cupE (idsE []) chiE h₁) = E)
      (μE : Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) E),
      (𝐓𝐃).LiftConsistentNode (𝐥𝐰) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage (𝐥𝐰)) (𝐦𝐌) (plusTwist X R ex)
        (plusAct X R ex) (𝐫𝐝) ρ E μE →
      ∃ hw : (𝐓𝐋𝐔).word (wP ++ []) (leftLift (𝐓𝐋𝐔).σ (wP ++ []) ρ * 1) =
          (𝐓𝐋𝐔).word (([] ++ up) ++ []) (leftLift (𝐓𝐋𝐔).σ (([] ++ up) ++ []) ρ),
        HEq ((𝐓𝐋𝐔).typedVal (𝐥𝐰) (𝐦𝐌) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) (leftLift (𝐓𝐋𝐔).σ (wP ++ []) ρ * 1) ρ
            E μE 1 1)
          (1 : Matrix ((𝐓𝐃).Reg × WordIdx (𝐓𝐃).letterDim ((𝐓𝐋𝐔).word (([] ++ up) ++ [])
              (leftLift (𝐓𝐋𝐔).σ (([] ++ up) ++ []) ρ)))
            ((𝐓𝐃).Reg × WordIdx (𝐓𝐃).letterDim ((𝐓𝐋𝐔).word (([] ++ up) ++ [])
              (leftLift (𝐓𝐋𝐔).σ (([] ++ up) ++ []) ρ))) (routeLetters X).K.K) from key _ hE _ hc
  intro E hE' μE hcE
  subst hE'
  obtain ⟨μP, hμ⟩ := SymPlGH.Evaluation.Odd.Record.Expr.exists_labelsMap (plusRD X R ex).embedIdx
    (plusRD X R ex).input_embedIdx (plusRD X R ex).output_embedIdx (wrapYGate eP cupE (idsE []) chiE h₁) μE
  have hcP := ((𝐓𝐋𝐔).cons_mapSig (plusRD X R ex).embedIdx (plusRD X R ex).input_embedIdx
    (plusRD X R ex).output_embedIdx (mat := 𝐦) (mat' := 𝐦𝐌) (plusRD X R ex).signatureMat_embedIdx (plusTwist X R ex) ρ
    (wrapYGate eP cupE (idsE []) chiE h₁) μP).mp (by rw [hμ]; exact hcE)
  have hval := typedVal_toMirrors (plusTD X R ex) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
    (routePerm X) (𝐥𝐰) (plusCore X R ex) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) (leftLift (𝐓𝐋𝐔).σ (wP ++ []) ρ * 1) ρ
    (wrapYGate eP cupE (idsE []) chiE h₁) μP 1 1
  erw [hμ] at hval
  erw [hval]
  have heP' := untwisted_idOnly (𝐓𝐋𝐔).σ eP heP
  have hcu' := untwisted_idOnly (𝐓𝐋𝐔).σ cupE hcup
  have hI := untwisted_idOnly (S := (plusRD X R ex).signature) (𝐓𝐋𝐔).σ _ (idOnly_idsE [])
  have hG : Expr.Untwisted (𝐓𝐋𝐔).σ (wrapYGate eP cupE (idsE []) chiE h₁) :=
    ⟨⟨heP', hcu'⟩, (untwisted_castSource h₁ _).mpr ⟨hchi, hI⟩⟩
  have hcT := (LiftedLetters.liftConsistentNode_iff_typed (plusTypedImage X R ex) (𝐥𝐰) (𝐫𝐝) (𝐡𝐫) (plusTwist X R ex)
    (plusTwist_lawsAct X R ex).one (plusAct X R ex) (RecordDatum.one_act (𝐥𝐰) (plusTwist_lawsAct X R ex)) ρ _ hG
    μP).mp hcP
  have hT1 : ValOne (𝐓𝐃) (LiftedLetters.typedImage (plusTypedImage X R ex) ρ (Expr.tensor eP cupE) hG.1) :=
    valOne_of_idOnly _ (typedImage_idOnly (plusTypedImage X R ex) ρ _ hG.1 ⟨heP, hcup⟩)
  have hT2a : ValOne (𝐓𝐃) (Expr.tensor
      (LiftedLetters.typedImage (plusTypedImage X R ex) (leftLift (𝐓𝐋𝐔).σ [] ρ) chiE hchi)
      (LiftedLetters.typedImage (plusTypedImage X R ex) ρ (idsE []) hI)) :=
    valOne_tensor hχV (valOne_of_idOnly _ (typedImage_idOnly (plusTypedImage X R ex) ρ _ hI (idOnly_idsE [])))
  have hT2b := valOne_of_heq (sigma_typedImage_tensor (plusTypedImage X R ex) ρ chiE (idsE []) ⟨hchi, hI⟩).symm hT2a
  have hT2 := valOne_of_heq (sigma_typedImage_castSrc (plusTypedImage X R ex) ρ h₁ _ hG.2).symm hT2b
  have hT : ValOne (𝐓𝐃) (LiftedLetters.typedImage (plusTypedImage X R ex) ρ (wrapYGate eP cupE (idsE []) chiE h₁) hG) :=
    valOne_comp hT1 hT2
  have hU := unitOf_heq_one_of_valOne (𝐥𝐰) hT _ hcT
  have e1 := (𝐓𝐋𝐔).typedVal_one_typedImage (laws := 𝐥𝐰) (mat := 𝐦) (readers := 𝐫𝐝) (hreaders := 𝐡𝐫)
    (plusTypedImage X R ex) (plusTwist_lawsAct X R ex) ρ (wrapYGate eP cupE (idsE []) chiE h₁) hG μP
  obtain ⟨-, huv, -⟩ := hT
  have hmul : leftLift (𝐓𝐋𝐔).σ (wP ++ []) ρ * 1 = leftLift (𝐓𝐋𝐔).σ (wP ++ []) ρ := mul_one _
  refine ⟨by rw [hmul]; exact huv, ?_⟩
  have e2 : HEq ((𝐓𝐋𝐔).typedVal (𝐥𝐰) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) (leftLift (𝐓𝐋𝐔).σ (wP ++ []) ρ * 1) ρ
      (wrapYGate eP cupE (idsE []) chiE h₁) μP 1 1)
      ((𝐓𝐋𝐔).typedVal (𝐥𝐰) (𝐦) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) (leftLift (𝐓𝐋𝐔).σ (wP ++ []) ρ) ρ
      (wrapYGate eP cupE (idsE []) chiE h₁) μP 1 1) := by
    clear e1 hU
    revert hmul
    generalize leftLift (𝐓𝐋𝐔).σ (wP ++ []) ρ * 1 = lin
    intro hmul
    subst hmul
    rfl
  refine e2.trans ((heq_of_eq e1).trans (hU.trans ?_))
  revert huv
  generalize (𝐓𝐋𝐔).word (wP ++ []) (leftLift (𝐓𝐋𝐔).σ (wP ++ []) ρ) = a
  intro huv
  subst huv
  rfl

set_option maxHeartbeats 8000000 in
/-- **The map of the gate of a crossing wrap by the empty string fixes every probe row on the source word of the
wrapped disc** (Lemma 14.51 with no letter): under the hypotheses of `plus_wrapCrossNil_gate_one`, at labels of the
expansion whose regrouped gate labels are lift-consistent, `wrapCrossNilMap` is the identity on the probe rows supported
on the typed source word of the wrapped disc. -/
theorem plus_wrapCrossNil_fix (ρ : Equiv.Perm (ClassVariant D DL DR C))
    {wP up Cw vd : List (Fin (plusRD X R ex).letters)}
    (eP : OExpr (plusRD X R ex).signature wP wP) (heP : Expr.IdOnly eP)
    (cupE : OExpr (plusRD X R ex).signature [] Cw) (hcup : Expr.IdOnly cupE)
    (chiE : OExpr (plusRD X R ex).signature (wP ++ []) ([] ++ up)) (ed : OExpr (plusRD X R ex).signature up vd)
    (h₁ : (wP ++ []) ++ [] = wP ++ Cw) (hchi : Expr.Untwisted (𝐓𝐋𝐔).σ chiE)
    (hχV : ValOne (𝐓𝐃) (LiftedLetters.typedImage (plusTypedImage X R ex) (leftLift (𝐓𝐋𝐔).σ [] ρ) chiE hchi))
    (μ : Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝)
      (wrapYE ((plusRD X R ex).toMirrors eP) ((plusRD X R ex).toMirrors cupE) (idsE []) (idsE [])
        ((plusRD X R ex).toMirrors chiE) ((plusRD X R ex).toMirrors ed) h₁))
    (hc : (𝐓𝐃).LiftConsistentNode (𝐥𝐰) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ ((𝐓𝐋𝐔).passage (𝐥𝐰)) (𝐦𝐌) (plusTwist X R ex)
      (plusAct X R ex) (𝐫𝐝) ρ
      (wrapYGate ((plusRD X R ex).toMirrors eP) ((plusRD X R ex).toMirrors cupE) (idsE [])
        ((plusRD X R ex).toMirrors chiE) h₁)
      (assocLabels (𝐓𝐋𝐔) (𝐫𝐝) (plusAct X R ex) ρ
        (Expr.tensor ((plusRD X R ex).toMirrors eP) ((plusRD X R ex).toMirrors cupE))
        (SymPlGH.Record.Direct.castSource h₁ (Expr.tensor ((plusRD X R ex).toMirrors chiE)
          (idsE (S := (plusRD X R ex).withMirrors.signature) [])))
        (SymPlGH.Record.Direct.castSource (List.append_assoc ([] : List (Fin (plusRD X R ex).letters)) up []).symm
          (Expr.tensor (idsE []) (Expr.tensor ((plusRD X R ex).toMirrors ed) (idsE [])) :
            Expr (plusRD X R ex).withMirrors.signature ([] ++ (up ++ [])) ([] ++ (vd ++ []))))
        (μ.1, μ.2.1, castCompLab h₁ _ _ μ.2.2)).2.1)
    (G : (plusML X R ex).PRow)
    (hG : ∀ p o q, p.1 ≠ (𝐓𝐋𝐔).word up (leftLift (𝐓𝐋𝐔).σ up ρ * 1) → G p o q = 0) :
    wrapCrossNilMap (plusMLs X R ex) (𝐓𝐋𝐔) (𝐦𝐌) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) (plusAct X R ex) ρ
      ((plusRD X R ex).toMirrors eP) ((plusRD X R ex).toMirrors cupE) ((plusRD X R ex).toMirrors chiE)
      ((plusRD X R ex).toMirrors ed) h₁ μ G = G := by
  obtain ⟨hw, hΓ⟩ := plus_wrapCrossNil_gate_one X R ex ρ eP heP cupE hcup chiE h₁ hchi hχV _ hc
  unfold wrapCrossNilMap
  rw [compPL_apply]
  refine compP_lmatM_heq_one (plusMLs X R ex) hw _ hΓ G fun p o q hp => hG p o q ?_
  have hword : (𝐓𝐋𝐔).word (([] ++ up) ++ []) (leftLift (𝐓𝐋𝐔).σ (([] ++ up) ++ []) ρ) =
      (𝐓𝐋𝐔).word up (leftLift (𝐓𝐋𝐔).σ up ρ * 1) := by
    simp only [List.nil_append, List.append_nil, mul_one]
  rwa [← hword]

/-- **The station row of a disc is supported on its typed source word.** -/
theorem plus_stationRow_support (ρ : Equiv.Perm (ClassVariant D DL DR C)) {u v : List (Fin (plusRD X R ex).letters)}
    (Y : Expr (plusRD X R ex).withMirrors.signature u v) (ℓ : Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) Y)
    (tw : TSel (𝐫𝐝)) (hw : tw.letters = v) (c : Fin (plusML X R ex).blocks) :
    ∀ p o q, p.1 ≠ (𝐓𝐋𝐔).word u (leftLift (𝐓𝐋𝐔).σ u ρ * 1) →
      stationRow (plusMLs X R ex) (𝐓𝐋𝐔) (𝐦𝐌) (plusTwist X R ex) (𝐫𝐝) (𝐡𝐫) ρ Y ℓ tw hw c p o q = 0 :=
  fun p o q hp => (plusMLs X R ex).mrow_other _ _ _ c p hp o q

end NilGate

end SymPlGH.Paper.Section14Record
