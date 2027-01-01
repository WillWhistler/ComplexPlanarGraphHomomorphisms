module

public import SymPlGH.Paper.Section14PlusDiscC1DecodePlus
public import SymPlGH.Paper.Section14PlusDiscC1ItemsE

/-!
# The local data of a key of Rule 1 at `D⁺` in closed form (Lemma 14.50, with Lemmas 14.47 and 14.55)

On `Inv` the legs of a key of Rule 1 carry consistent labels (a decorated labelling of a juxtaposition of identities is
consistent, `plusDecorated_idCode_lcn`), so the items of the key with their holes erased and its last leg are the
closed forms `c1ItemsE`, `c1TailE` of its code at the numbers of its legs (`c1DecodeHypE_plusLab`): functions of the
code and of the numbers named by the local label alone.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.MovingNames
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Decorations

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  {X : RouteEntrance D DL DR C} [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {R : RouteTyping} {ex : List PlusKey}

set_option quotPrecheck false
set_option hygiene false

/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X R ex (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) l a
/-- The readers of the untyped letters. -/
local notation "𝐫𝐝" => fun a => (plusRD X R ex).readerCount a
/-- The untyped datum. -/
local notation "𝐔" => plusRD X R ex
/-- The tuples of positions of the text. -/
local notation "𝒵" => Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) E
  (CExpr.selectOf (plusX X R ex) ws hE) j) → Fin (plusTDatum X R ex).slotWidth

variable {ws : WordProgram} {c : CExpr (plusRD X R ex).signature} {E : Expr (plusRD X R ex).signature [] []}
  {ps : List ℕ} {hE : CExpr.expandVars (plusX X R ex) ws c = some (⟨[], [], E⟩, ps)} {words : List GroupWordNode}
  {dflt : (s : Fin (plusLayout (le_refl _) (plusX X R ex) ws hE words).starts) →
    Fin (((plusTDatum X R ex).sortFrame (le_refl _) Finset.univ).size
      ((plusLayout (le_refl _) (plusX X R ex) ws hE words).code s))}


variable {S : CouponSignature (𝐔).letters}
  (mat : ∀ k, Matrix (WordIdx (𝐓𝐋𝐔).dim (S.output k)) (WordIdx (𝐓𝐋𝐔).dim (S.input k)) (routeLetters X).K.K)
  (A : Equiv.Perm (ClassVariant D DL DR C) → Matrix (plusTDatum X R ex).Reg (plusTDatum X R ex).Reg
    (routeLetters X).K.K)

/-- **A decorated labelling of a juxtaposition of identities is consistent on `Inv`.** -/
theorem plusDecorated_idCode_lcn : ∀ (r : Equiv.Perm (ClassVariant D DL DR C)) {u v : List (Fin (𝐔).letters)}
    (e : Expr S u v) {wl : List (List (Fin (𝐔).letters))} (_ : idCode e = some wl)
    (lab : 𝒵 → Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) e),
    PlusDecorated ws hE words dflt r e lab → ∀ z, plusInv (le_refl _) (plusX X R ex) ws hE words z →
      (plusTDatum X R ex).LiftConsistentNode (plusTD_laws X R ex) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ
        ((𝐓𝐋𝐔).passage (plusTD_laws X R ex)) mat A (plusAct X R ex) (𝐫𝐝) r e (lab z)
  | _, _, _, .id _, _, _, _, hd, z, hz => hd z hz
  | r, _, _, .tensor (.id _) e₂, _, h, lab, hd, z, hz => by
      simp only [idCode, Option.map_eq_some_iff] at h
      obtain ⟨wl', h', -⟩ := h
      obtain ⟨hd₁, hd₂, htop⟩ := hd
      exact ⟨hd₁ z hz, plusDecorated_idCode_lcn r e₂ h' (fun z => (lab z).2.2) hd₂ z hz, htop z hz⟩
  | _, _, _, .tensor (.coupon _) _, _, h, _, _, _, _ => by simp [idCode] at h
  | _, _, _, .tensor (.read _) _, _, h, _, _, _, _ => by simp [idCode] at h
  | _, _, _, .tensor (.comp _ _) _, _, h, _, _, _, _ => by simp [idCode] at h
  | _, _, _, .tensor (.tensor _ _) _, _, h, _, _, _, _ => by simp [idCode] at h
  | _, _, _, .coupon _, _, h, _, _, _, _ => by simp [idCode] at h
  | _, _, _, .read _, _, h, _, _, _, _ => by simp [idCode] at h
  | _, _, _, .comp _ _, _, h, _, _, _, _ => by simp [idCode] at h

variable {W' A' : Type} (hw : Disc W' A' → List (Fin (𝐔).letters) × List (Fin (𝐔).letters))
  (lw : List W' → List (Fin (𝐔).letters))

/-- **The legs of a body are consistent on `Inv`** at a decorated labelling of its expression with a code. -/
theorem legsLCN_of_plusDecorated : ∀ (r : Equiv.Perm (ClassVariant D DL DR C)) (b : Body W' A')
    {u v : List (Fin (𝐔).letters)} (e : Expr S u v) {a : ArrCode (𝐔).letters}
    (_ : arrOf hw lw b e = some a) (lab : 𝒵 → Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) e),
    PlusDecorated ws hE words dflt r e lab → ∀ z, plusInv (le_refl _) (plusX X R ex) ws hE words z →
      legsLCN (plusTD_laws X R ex) (𝐓𝐋𝐔) mat A (plusAct X R ex) r b e (lab z)
  | r, .nil, _, _, e, _, h, lab, hd, z, hz => by
      simp only [arrOf, Option.map_eq_some_iff] at h
      obtain ⟨wl, hw', -⟩ := h
      have := plusDecorated_idCode_lcn mat A r e hw' lab hd z hz
      cases e <;> exact this
  | r, .disc _ b', _, _, .tensor _ e₂, _, h, lab, hd, z, hz => by
      simp only [arrOf, Option.map_eq_some_iff] at h
      obtain ⟨a', h', -⟩ := h
      exact legsLCN_of_plusDecorated r b' e₂ h' (fun z => (lab z).2.2) hd.2.1 z hz
  | r, .leg _ b', _, _, .tensor e₁ e₂, _, h, lab, hd, z, hz => by
      simp only [arrOf, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨wl, hw₁, a', h', -⟩ := h
      exact ⟨plusDecorated_idCode_lcn mat A _ e₁ hw₁ (fun z => (lab z).2.1) hd.1 z hz,
        legsLCN_of_plusDecorated r b' e₂ h' (fun z => (lab z).2.2) hd.2.1 z hz⟩
  | _, .disc _ _, _, _, .coupon _, _, h, _, _, _, _ => by simp [arrOf] at h
  | _, .disc _ _, _, _, .id _, _, h, _, _, _, _ => by simp [arrOf] at h
  | _, .disc _ _, _, _, .read _, _, h, _, _, _, _ => by simp [arrOf] at h
  | _, .disc _ _, _, _, .comp _ _, _, h, _, _, _, _ => by simp [arrOf] at h
  | _, .leg _ _, _, _, .coupon _, _, h, _, _, _, _ => by simp [arrOf] at h
  | _, .leg _ _, _, _, .id _, _, h, _, _, _, _ => by simp [arrOf] at h
  | _, .leg _ _, _, _, .read _, _, h, _, _, _, _ => by simp [arrOf] at h
  | _, .leg _ _, _, _, .comp _ _, _, h, _, _, _, _ => by simp [arrOf] at h

variable {u w v : List (Fin (𝐔).letters)} {eΛ₀ : Expr (𝐔).signature u w} {eb₀ : Expr (𝐔).signature w v}
  (b : Body W' A') (Q : ℕ → Bool)

set_option maxHeartbeats 4000000 in
/-- **The labels of the local tensor of a key of Rule 1 agree** at two tuples with the same codes at the variables of
the local tensor and the same names at the listed turns, which cover its hidden readers that are not replaced. -/
theorem c1PlusMuLam_eq (hid : 𝒵 → ℕ → Fin (textLabelCount (plusTDatum X R ex)))
    {lab : 𝒵 → Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) (Expr.comp eΛ₀ eb₀)} {p : List Step}
    {W : List (Fin (𝐔).letters)} {o : ℕ} {r' : Equiv.Perm (ClassVariant D DL DR C)}
    (hD : DiscAt (𝐓𝐋𝐔).σ (Expr.comp eΛ₀ eb₀) lab 1 E (plusRootLab ws hE hid) p W o r')
    {a : ArrCode (𝐔).letters} (harr : arrOf hw lw b (c1PlusBody Q eΛ₀ eb₀) = some a) (wc js : List ℕ)
    (hcov : ∀ i < Expr.arity eΛ₀, ¬ DropSlot (fun i => Q (i + 1)) eΛ₀ i →
      (∀ j : Fin ps.length, ps.get j ≠ i + 1 + o) →
      (∃ x, (𝐓𝐋𝐔).kindAt 1 E (i + 1 + o) = .reader x) → ∃ m ∈ js, wc.getD m 0 = i + 1 + o) {z z' : 𝒵}
    (h1 : ∀ j : Fin ps.length, o + 1 ≤ ps.get j → ps.get j < o + 1 + Expr.arity eΛ₀ →
      plusCodes ws hE z j = plusCodes ws hE z' j)
    (h2 : ∀ m ∈ js, hid z (wc.getD m 0) = hid z' (wc.getD m 0)) :
    c1KeyMuLam hw lw b _ _ harr (c1PlusMu Q (lab z)) = c1KeyMuLam hw lw b _ _ harr (c1PlusMu Q (lab z')) := by
  have hΛ : dropLab (fun i => Q (i + 1)) eΛ₀ (lab z).2.1 = dropLab (fun i => Q (i + 1)) eΛ₀ (lab z').2.1 :=
    plusDropLab_left_eq hid hD Q h1 fun i hi hd hnv hrd => by
      obtain ⟨m, hm, he⟩ := hcov i hi hd hnv hrd
      rw [← he]
      exact h2 m hm
  have hΛm : (c1PlusMu Q (lab z)).2.1 = (c1PlusMu Q (lab z')).2.1 := by
    refine cast_comp_labels_fst (toMirrors_dropReads (𝐔) Q (Expr.comp eΛ₀ eb₀)) _ _ ?_
    change (𝐔).labelsToMirrors _ (dropLab (fun i => Q (i + 1)) eΛ₀ (lab z).2.1) =
      (𝐔).labelsToMirrors _ (dropLab (fun i => Q (i + 1)) eΛ₀ (lab z').2.1)
    exact congrArg _ hΛ
  exact congrArg (castOutLab (c1Key_src hw lw b _ harr) _) hΛm

set_option maxHeartbeats 4000000 in
/-- **The local data of a key of Rule 1 at the labels of the text, with the legs in closed form** (the fact
`C1DecodeHyp`; Lemmas 14.47, 14.50, 14.55): as `c1DecodeHyp_plusLab`, with the items and the last leg the closed forms
`c1ItemsE`, `c1TailE` of the code at the numbers `numOf` named by the local label, when these are the numbers of the
front at the positions of the legs. -/
theorem c1DecodeHypE_plusLab (hid : 𝒵 → ℕ → Fin (textLabelCount (plusTDatum X R ex)))
    (hh : PlusHiddenNamed ws hE words dflt hid)
    {lab : 𝒵 → Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) (Expr.comp eΛ₀ eb₀)} {p : List Step}
    {W : List (Fin (𝐔).letters)} {o : ℕ} {r' : Equiv.Perm (ClassVariant D DL DR C)}
    (hD : DiscAt (𝐓𝐋𝐔).σ (Expr.comp eΛ₀ eb₀) lab 1 E (plusRootLab ws hE hid) p W o r')
    {a : ArrCode (𝐔).letters} (harr : arrOf hw lw b (c1PlusBody Q eΛ₀ eb₀) = some a) (fv : List ℕ)
    (wc js : List ℕ)
    (hcov : ∀ i < Expr.arity eΛ₀, ¬ DropSlot (fun i => Q (i + 1)) eΛ₀ i →
      (∀ j : Fin ps.length, ps.get j ≠ i + 1 + o) →
      (∃ x, (𝐓𝐋𝐔).kindAt 1 E (i + 1 + o) = .reader x) → ∃ m ∈ js, wc.getD m 0 = i + 1 + o)
    (μL : (Fin ps.length → Fin (textLabelCount (plusTDatum X R ex))) →
      Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) (Expr.comp (c1PlusLam Q eΛ₀) (c1PlusBody Q eΛ₀ eb₀)))
    (twL : (Fin ps.length → Fin (textLabelCount (plusTDatum X R ex))) → TSel (𝐫𝐝))
    (htwL : ∀ ℓ, (twL ℓ).letters = v)
    (hμL : ∀ z ℓ, plusLab ws hE z = some ℓ → μL ℓ = c1PlusMu Q (lab z))
    (htw : ∀ z ℓ, plusLab ws hE z = some ℓ → twL ℓ = frontOfNums v fun m a => plusPresNum ws hE hid z (fv.getD m 0) a)
    {Λs : Type} (ℓ₀ : Fin ps.length → Fin (textLabelCount (plusTDatum X R ex)))
    (loc : (Fin ps.length → Fin (textLabelCount (plusTDatum X R ex))) → Λs)
    (numOf : Λs → ℕ → ∀ a, Fin ((𝐫𝐝) a))
    (hloc : ∀ z z' ℓ ℓ', plusInv (le_refl _) (plusX X R ex) ws hE words z →
      plusInv (le_refl _) (plusX X R ex) ws hE words z' → plusLab ws hE z = some ℓ → plusLab ws hE z' = some ℓ' →
      loc ℓ = loc ℓ' →
      (∀ j : Fin ps.length, o + 1 ≤ ps.get j → ps.get j < o + 1 + Expr.arity eΛ₀ →
        plusCodes ws hE z j = plusCodes ws hE z' j) ∧
      (∀ m ∈ js, hid z (wc.getD m 0) = hid z' (wc.getD m 0)))
    (hnum : ∀ z ℓ, plusInv (le_refl _) (plusX X R ex) ws hE words z → plusLab ws hE z = some ℓ →
      ∀ m ∈ c1LegPosE a.1 a.2, (fun a => plusPresNum ws hE hid z (fv.getD m 0) a) = numOf (loc ℓ) m) :
    ∃ μΛF : Λs → Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) (c1KeyLam hw lw b _ _ harr),
      C1DecodeHyp (M := plusML X R ex) (𝐓𝐋𝐔) (𝐡𝐫) (PlusLabDom (words := words) (hE := hE)) r' a.1 a.2
        (c1KeyLam hw lw b _ _ harr) (fun ℓ => c1KeyMuLam hw lw b _ _ harr (μL ℓ))
        (fun ℓ => c1KeyLab hw lw b _ _ harr (μL ℓ) (twL ℓ) (htwL ℓ)) loc μΛF
        (fun x => c1ItemsE (M := plusML X R ex) (S := (𝐔).withMirrors.signature) (𝐓𝐋𝐔) a.1 a.2 (numOf x))
        (fun x => c1TailE (R := plusTDatum X R ex) (S := (𝐔).withMirrors.signature) a.1 a.2 (numOf x)) := by
  have hdec : PlusDecorated ws hE words dflt r' (Expr.comp (c1PlusLam Q eΛ₀) (c1PlusBody Q eΛ₀ eb₀))
      (fun z => c1PlusMu Q (lab z)) :=
    plusDecorated_cast r' (toMirrors_dropReads (𝐔) Q (Expr.comp eΛ₀ eb₀)) _
      (plusDecorated_toMirrors r' _ _ (plusDecorated_dropReads Q r' _ _
        (plusDecorated_discAt hD (plusRootLab_decorated hid hh))))
  have hex : ∀ x : Λs, ∃ ℓ, (∃ ℓ', PlusLabDom (words := words) (hE := hE) ℓ' ∧ loc ℓ' = x) →
      PlusLabDom (words := words) (hE := hE) ℓ ∧ loc ℓ = x := fun x => by
    by_cases h : ∃ ℓ', PlusLabDom (words := words) (hE := hE) ℓ' ∧ loc ℓ' = x
    · obtain ⟨ℓ', hℓ', e⟩ := h
      exact ⟨ℓ', fun _ => ⟨hℓ', e⟩⟩
    · exact ⟨ℓ₀, fun h' => absurd h' h⟩
  choose pick hpick using hex
  refine ⟨fun x => c1KeyMuLam hw lw b _ _ harr (μL (pick x)), fun ℓ hℓ => ?_⟩
  obtain ⟨hdp, hlp⟩ := hpick (loc ℓ) ⟨ℓ, hℓ, rfl⟩
  obtain ⟨z, hz, hzℓ⟩ := hℓ
  obtain ⟨z', hz', hzℓ'⟩ := hdp
  obtain ⟨h1, h2⟩ := hloc z z' ℓ _ hz hz' hzℓ hzℓ' hlp.symm
  refine ⟨?_, ?_⟩
  · show c1KeyMuLam hw lw b _ _ harr (μL ℓ) = c1KeyMuLam hw lw b _ _ harr (μL (pick (loc ℓ)))
    rw [hμL z ℓ hzℓ, hμL z' _ hzℓ']
    exact c1PlusMuLam_eq hw lw b Q hid hD harr wc js hcov h1 h2
  · have hl := legsLCN_of_plusDecorated (S := (𝐔).withMirrors.signature) (fun _ => 0) (fun _ => 1) hw lw r' b _
      harr (fun z => (c1PlusMu Q (lab z)).2.2) hdec.2.1 z hz
    obtain ⟨e1, e2⟩ := c1KeyItems_eq_itemsE (M := plusML X R ex) (𝐓𝐋𝐔) (fun _ => 0) (fun _ => 1) (𝐡𝐫)
      (plusAct X R ex) hw lw b _ _ harr (fun t => plusAct_fix_one (X := X) (R := R) (ex := ex) t) r'
      (c1PlusMu Q (lab z)) (fun m a => plusPresNum ws hE hid z (fv.getD m 0) a) hl
      (numOf (loc ℓ)) (hnum z ℓ hz hzℓ)
    show eraseHoles (c1RItems (M := plusML X R ex) (𝐓𝐋𝐔) (𝐡𝐫) r' a.1 a.2
        (c1KeyLab hw lw b _ _ harr (μL ℓ) (twL ℓ) (htwL ℓ))) = _ ∧
      c1RTailOf a.1 a.2 (c1KeyLab hw lw b _ _ harr (μL ℓ) (twL ℓ) (htwL ℓ)) = _
    rw [hμL z ℓ hzℓ, c1KeyLab_congr_tw hw lw b Q harr _ (htw z ℓ hzℓ) (htwL ℓ) (frontOfNums_letters _ _)]
    exact ⟨e1, e2⟩

end SymPlGH.Paper.Section14Record
