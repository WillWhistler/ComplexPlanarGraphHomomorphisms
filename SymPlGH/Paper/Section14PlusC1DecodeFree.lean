module

public import SymPlGH.Paper.Section14PlusC1DecodeOn

/-!
# The local data and the condition of a key of Rule 1 at every tuple (proof of Lemma 14.36)

The facts of a decorated labelling read by the decoding of the local data of a key of Rule 1 and by its condition are
the structural ones: an identity carries `1`, a reader carries the list `1`, and a composite or a tensor product
carries the list its arms force (`C1StructDec`). The completion of a prescription has them at every tuple
(`c1StructDec_fillL`), and they survive replacing readers and reading with mirrors. So the decoding
(`c1DecodeHyp_free`) and the condition (`c1Cond_iff_free`) hold at every tuple of the domain carried to any tuple of
the closed text, without `Inv` of the closed text and without the names of its runs being slots.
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
/-- The number of the codes. -/
local notation "𝐝" => textLabelCount (plusTDatum X R ex)
/-- The tuples of positions of the text. -/
local notation "𝒵" => Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) E
  (CExpr.selectOf (plusX X R ex) ws hE) j) → Fin (plusTDatum X R ex).slotWidth

variable {ws : WordProgram} {c : CExpr (plusRD X R ex).signature} {E : Expr (plusRD X R ex).signature [] []}
  {ps : List ℕ} {hE : CExpr.expandVars (plusX X R ex) ws c = some (⟨[], [], E⟩, ps)} {words : List GroupWordNode}
  {dflt : (s : Fin (plusLayout (le_refl _) (plusX X R ex) ws hE words).starts) →
    Fin (((plusTDatum X R ex).sortFrame (le_refl _) Finset.univ).size
      ((plusLayout (le_refl _) (plusX X R ex) ws hE words).code s))}

variable {u w v : List (Fin (𝐔).letters)} {eΛ₀ : Expr (𝐔).signature u w} {eb₀ : Expr (𝐔).signature w v}
  {W' A' : Type} (hw : Disc W' A' → List (Fin (𝐔).letters) × List (Fin (𝐔).letters))
  (lw : List W' → List (Fin (𝐔).letters)) (b : Body W' A') (Q : ℕ → Bool)


/-! ## The structural facts of a labelling -/

section Struct

variable {S S' : CouponSignature (𝐔).letters}

/-- **The structural facts of a labelling at a right lift** (the clauses of `PlusDecorated` without the tuples): an
identity carries `1`, a reader carries the list `1`, and a composite or a tensor product carries the list its arms
force under the twist of its lift. -/
def C1StructDec : Equiv.Perm (ClassVariant D DL DR C) → ∀ {u v : List (Fin (𝐔).letters)} (e : Expr S u v),
    Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) e → Prop
  | _, _, _, .coupon _, _ => True
  | _, _, _, .id _, l => l = 1
  | _, _, _, .read _, l => l.1 = 1
  | r, _, _, .comp (v := v) (w := w) f g, l =>
      C1StructDec r f l.2.1 ∧ C1StructDec r g l.2.2 ∧
        l.1 = Expr.top g l.2.2 * plusAct X R ex (nodeTwist (𝐓𝐋𝐔).σ v w r) (Expr.top f l.2.1)
  | r, _, _, .tensor (u := u) (v := v) (v' := v') f g, l =>
      C1StructDec (leftLift (𝐓𝐋𝐔).σ v' r) f l.2.1 ∧ C1StructDec r g l.2.2 ∧
        l.1 = Expr.top f l.2.1 * plusAct X R ex (nodeTwist (𝐓𝐋𝐔).σ u v (leftLift (𝐓𝐋𝐔).σ v' r)) (Expr.top g l.2.2)

/-- **The completion of a prescription has the structural facts.** -/
theorem c1StructDec_fillL : ∀ (pres : ℕ → Option (Fin 𝐝)) (r : Equiv.Perm (ClassVariant D DL DR C))
    {u v : List (Fin (𝐔).letters)} (e : Expr S u v),
    C1StructDec r e (SymPlGH.Evaluation.Odd.Record.fillL (𝐓𝐋𝐔).σ (textLabelCode (plusTDatum X R ex))
      (plusRD_readerCount_pos X R ex) (plusAct X R ex) pres r e)
  | _, _, _, _, .coupon _ => trivial
  | _, _, _, _, .id _ => rfl
  | _, _, _, _, .read _ => rfl
  | _, r, _, _, .comp f g =>
      ⟨c1StructDec_fillL _ r f, c1StructDec_fillL _ r g, rfl⟩
  | _, r, _, _, .tensor (v' := v') f g =>
      ⟨c1StructDec_fillL _ _ f, c1StructDec_fillL _ r g, rfl⟩

/-- **Replacing readers by identities keeps the structural facts.** -/
theorem c1StructDec_dropReads : ∀ (P : ℕ → Bool) (r : Equiv.Perm (ClassVariant D DL DR C))
    {u v : List (Fin (𝐔).letters)} (e : Expr S u v) (l : Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) e),
    C1StructDec r e l → C1StructDec r (dropReads P e) (dropLab P e l)
  | _, _, _, _, .coupon _, _, h => h
  | _, _, _, _, .id _, _, h => h
  | P, r, _, _, .read a, l, h => by
      change C1StructDec r (readOrId (S := S) (P 1) a) (readOrIdLab (P 1) a l)
      generalize P 1 = b
      cases b with
      | true => exact h
      | false => exact h
  | P, r, _, _, .comp f g, l, h => by
      obtain ⟨hf, hg, htop⟩ := h
      refine ⟨c1StructDec_dropReads _ r f _ hf, c1StructDec_dropReads _ r g _ hg, ?_⟩
      change l.1 = Expr.top (dropReads _ g) (dropLab _ g l.2.2) *
        plusAct X R ex _ (Expr.top (dropReads _ f) (dropLab _ f l.2.1))
      rw [top_dropLab, top_dropLab]
      exact htop
  | P, r, _, _, .tensor f g, l, h => by
      obtain ⟨hf, hg, htop⟩ := h
      refine ⟨c1StructDec_dropReads _ _ f _ hf, c1StructDec_dropReads _ r g _ hg, ?_⟩
      change l.1 = Expr.top (dropReads _ f) (dropLab _ f l.2.1) *
        plusAct X R ex _ (Expr.top (dropReads _ g) (dropLab _ g l.2.2))
      rw [top_dropLab, top_dropLab]
      exact htop

/-- A retyped coupon has the structural facts. -/
theorem c1StructDec_couponCast (r : Equiv.Perm (ClassVariant D DL DR C)) (k : Fin S.coupons)
    {u v : List (Fin (𝐔).letters)} (hu : S.input k = u) (hv : S.output k = v)
    (l : Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) (Expr.couponCast k hu hv)) :
    C1StructDec r (Expr.couponCast k hu hv) l := by
  subst hu hv
  trivial

/-- **Reading along a map of coupon types keeping their words keeps the structural facts.** -/
theorem c1StructDec_mapSig (f : Fin S.coupons → Fin S'.coupons) (hin : ∀ k, S'.input (f k) = S.input k)
    (hout : ∀ k, S'.output (f k) = S.output k) :
    ∀ (r : Equiv.Perm (ClassVariant D DL DR C)) {u v : List (Fin (𝐔).letters)} (e : Expr S u v)
      (l : Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) e),
      C1StructDec r e l → C1StructDec r (Expr.mapSig f hin hout e) (Expr.labelsMap _ (𝐫𝐝) f hin hout e l)
  | r, _, _, .coupon k, l, _ => c1StructDec_couponCast r (f k) (hin k) (hout k) _
  | _, _, _, .id _, _, h => h
  | _, _, _, .read _, _, h => h
  | r, _, _, .comp f₁ g₁, l, h => by
      obtain ⟨hf, hg, htop⟩ := h
      refine ⟨c1StructDec_mapSig f hin hout r f₁ _ hf, c1StructDec_mapSig f hin hout r g₁ _ hg, ?_⟩
      change l.1 = Expr.top (Expr.mapSig f hin hout g₁) (Expr.labelsMap _ _ f hin hout g₁ l.2.2) *
        plusAct X R ex _ (Expr.top (Expr.mapSig f hin hout f₁) (Expr.labelsMap _ _ f hin hout f₁ l.2.1))
      rw [Expr.top_labelsMap, Expr.top_labelsMap]
      exact htop
  | r, _, _, .tensor f₁ g₁, l, h => by
      obtain ⟨hf, hg, htop⟩ := h
      refine ⟨c1StructDec_mapSig f hin hout _ f₁ _ hf, c1StructDec_mapSig f hin hout r g₁ _ hg, ?_⟩
      change l.1 = Expr.top (Expr.mapSig f hin hout f₁) (Expr.labelsMap _ _ f hin hout f₁ l.2.1) *
        plusAct X R ex _ (Expr.top (Expr.mapSig f hin hout g₁) (Expr.labelsMap _ _ f hin hout g₁ l.2.2))
      rw [Expr.top_labelsMap, Expr.top_labelsMap]
      exact htop

/-- The structural facts carried along an equality of expressions. -/
theorem c1StructDec_cast (r : Equiv.Perm (ClassVariant D DL DR C)) {u v : List (Fin (𝐔).letters)} {e e' : Expr S u v}
    (h : e = e') (l : Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) e) (hl : C1StructDec r e l) :
    C1StructDec r e' (cast (congrArg (Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝)) h) l) := by
  subst h
  exact hl

/-- **The right spine of a labelling with the structural facts carries the lists its arms force.** -/
theorem tensorSpine_of_c1StructDec : ∀ (r : Equiv.Perm (ClassVariant D DL DR C)) {u v : List (Fin (𝐔).letters)}
    (e : Expr S u v) (l : Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) e),
    C1StructDec r e l → tensorSpine (𝐓𝐋𝐔).σ (plusAct X R ex) r e l
  | r, _, _, .tensor _ g, l, h => ⟨h.2.2, tensorSpine_of_c1StructDec r g l.2.2 h.2.1⟩
  | _, _, _, .coupon _, _, _ => trivial
  | _, _, _, .id _, _, _ => trivial
  | _, _, _, .read _, _, _ => trivial
  | _, _, _, .comp _ _, _, _ => trivial

variable (mat : ∀ k, Matrix (WordIdx (𝐓𝐋𝐔).dim (S.output k)) (WordIdx (𝐓𝐋𝐔).dim (S.input k)) (routeLetters X).K.K)
  (A : Equiv.Perm (ClassVariant D DL DR C) → Matrix (plusTDatum X R ex).Reg (plusTDatum X R ex).Reg
    (routeLetters X).K.K)

/-- **A juxtaposition of identities with the structural facts is consistent.** -/
theorem c1StructDec_idCode_lcn : ∀ (r : Equiv.Perm (ClassVariant D DL DR C)) {u v : List (Fin (𝐔).letters)}
    (e : Expr S u v) {wl : List (List (Fin (𝐔).letters))} (_ : idCode e = some wl)
    (l : Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) e), C1StructDec r e l →
      (plusTDatum X R ex).LiftConsistentNode (plusTD_laws X R ex) (𝐓𝐋𝐔).dim (𝐓𝐋𝐔).σ
        ((𝐓𝐋𝐔).passage (plusTD_laws X R ex)) mat A (plusAct X R ex) (𝐫𝐝) r e l
  | _, _, _, .id _, _, _, _, hd => hd
  | r, _, _, .tensor (.id _) e₂, _, h, l, hd => by
      simp only [idCode, Option.map_eq_some_iff] at h
      obtain ⟨wl', h', -⟩ := h
      obtain ⟨hd₁, hd₂, htop⟩ := hd
      exact ⟨hd₁, c1StructDec_idCode_lcn r e₂ h' l.2.2 hd₂, htop⟩
  | _, _, _, .tensor (.coupon _) _, _, h, _, _ => by simp [idCode] at h
  | _, _, _, .tensor (.read _) _, _, h, _, _ => by simp [idCode] at h
  | _, _, _, .tensor (.comp _ _) _, _, h, _, _ => by simp [idCode] at h
  | _, _, _, .tensor (.tensor _ _) _, _, h, _, _ => by simp [idCode] at h
  | _, _, _, .coupon _, _, h, _, _ => by simp [idCode] at h
  | _, _, _, .read _, _, h, _, _ => by simp [idCode] at h
  | _, _, _, .comp _ _, _, h, _, _ => by simp [idCode] at h

variable {W'' A'' : Type} (hw' : Disc W'' A'' → List (Fin (𝐔).letters) × List (Fin (𝐔).letters))
  (lw' : List W'' → List (Fin (𝐔).letters))

/-- **The legs of a body with the structural facts are consistent.** -/
theorem legsLCN_of_c1StructDec : ∀ (r : Equiv.Perm (ClassVariant D DL DR C)) (b : Body W'' A'')
    {u v : List (Fin (𝐔).letters)} (e : Expr S u v) {a : ArrCode (𝐔).letters}
    (_ : arrOf hw' lw' b e = some a) (l : Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) e),
    C1StructDec r e l → legsLCN (plusTD_laws X R ex) (𝐓𝐋𝐔) mat A (plusAct X R ex) r b e l
  | r, .nil, _, _, e, _, h, l, hd => by
      simp only [arrOf, Option.map_eq_some_iff] at h
      obtain ⟨wl, hw'', -⟩ := h
      have := c1StructDec_idCode_lcn mat A r e hw'' l hd
      cases e <;> exact this
  | r, .disc _ b', _, _, .tensor _ e₂, _, h, l, hd => by
      simp only [arrOf, Option.map_eq_some_iff] at h
      obtain ⟨a', h', -⟩ := h
      exact legsLCN_of_c1StructDec r b' e₂ h' l.2.2 hd.2.1
  | r, .leg _ b', _, _, .tensor e₁ e₂, _, h, l, hd => by
      simp only [arrOf, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨wl, hw₁, a', h', -⟩ := h
      exact ⟨c1StructDec_idCode_lcn mat A _ e₁ hw₁ l.2.1 hd.1, legsLCN_of_c1StructDec r b' e₂ h' l.2.2 hd.2.1⟩
  | _, .disc _ _, _, _, .coupon _, _, h, _, _ => by simp [arrOf] at h
  | _, .disc _ _, _, _, .id _, _, h, _, _ => by simp [arrOf] at h
  | _, .disc _ _, _, _, .read _, _, h, _, _ => by simp [arrOf] at h
  | _, .disc _ _, _, _, .comp _ _, _, h, _, _ => by simp [arrOf] at h
  | _, .leg _ _, _, _, .coupon _, _, h, _, _ => by simp [arrOf] at h
  | _, .leg _ _, _, _, .id _, _, h, _, _ => by simp [arrOf] at h
  | _, .leg _ _, _, _, .read _, _, h, _, _ => by simp [arrOf] at h
  | _, .leg _ _, _, _, .comp _ _, _, h, _, _ => by simp [arrOf] at h

end Struct

set_option maxHeartbeats 4000000 in
/-- **The labels of a key of Rule 1 at a disc standing in the closed expression have the structural facts** at every
tuple: they are the completion of the prescription of the root, with the readers at `Q` replaced, read with mirrors. -/
theorem c1PlusMu_structDec (hid : 𝒵 → ℕ → Fin 𝐝)
    {lab : 𝒵 → Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) (Expr.comp eΛ₀ eb₀)} {p : List Step}
    {W : List (Fin (𝐔).letters)} {o : ℕ} {r' : Equiv.Perm (ClassVariant D DL DR C)}
    (hD : DiscAt (𝐓𝐋𝐔).σ (Expr.comp eΛ₀ eb₀) lab 1 E (plusRootLab ws hE hid) p W o r') (y : 𝒵) :
    C1StructDec (S := (𝐔).withMirrors.signature) r' _ (c1PlusMu Q (lab y)) := by
  have hl := hD.fillL (plusRootPres ws hE hid) rfl
  subst hl
  exact c1StructDec_cast r' (toMirrors_dropReads (𝐔) Q (Expr.comp eΛ₀ eb₀)) _
    (c1StructDec_mapSig _ _ _ r' _ _ (c1StructDec_dropReads Q r' _ _ (c1StructDec_fillL _ r' _)))

set_option maxHeartbeats 4000000 in
/-- **The local data of a key of Rule 1 at tuples carried to a closed text are explicit functions of the local label**
(the fact `C1DecodeHyp`; Lemmas 14.47, 14.50, 14.55): let the disc `comp eΛ₀ eb₀` of the key stand in the closed
expression at the offset `o` and the right lift `r'`, with the readers at `Q` replaced and the code `a` of its body,
and carry the tuples of a domain to any tuples `zD z` of the closed text. Where the local label `loc z` gives the
codes at the
variables of the local tensor (`codeF`), the names of the runs at the listed turns `js` covering its hidden readers
that are not replaced (`nmF`) and the numbers of the front `fz z` at the positions of the legs (`numOf`), the labels of
the local tensor are `c1MuLamOf` at the local label, the items with their holes erased `c1ItemsE` and the last leg
`c1TailE` at `numOf (loc z)`. -/
theorem c1DecodeHyp_free (hid : 𝒵 → ℕ → Fin 𝐝)
    {lab : 𝒵 → Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) (Expr.comp eΛ₀ eb₀)} {p : List Step}
    {W : List (Fin (𝐔).letters)} {o : ℕ} {r' : Equiv.Perm (ClassVariant D DL DR C)}
    (hD : DiscAt (𝐓𝐋𝐔).σ (Expr.comp eΛ₀ eb₀) lab 1 E (plusRootLab ws hE hid) p W o r')
    {a : ArrCode (𝐔).letters} (harr : arrOf hw lw b (c1PlusBody Q eΛ₀ eb₀) = some a) (wc js : List ℕ)
    (hcov : ∀ i < Expr.arity eΛ₀, ¬ DropSlot (fun i => Q (i + 1)) eΛ₀ i →
      (∀ j : Fin ps.length, ps.get j ≠ i + 1 + o) →
      (∃ x, (𝐓𝐋𝐔).kindAt 1 E (i + 1 + o) = .reader x) → ∃ m ∈ js, wc.getD m 0 = i + 1 + o)
    {Z : Type} (dom : Z → Prop) (zD : Z → 𝒵)
    (fz : Z → ℕ → ∀ a, Fin ((𝐫𝐝) a)) {Λs : Type} (loc : Z → Λs)
    (codeF : Λs → Fin ps.length → Fin 𝐝) (nmF : Λs → ℕ → Fin 𝐝) (numOf : Λs → ℕ → ∀ a, Fin ((𝐫𝐝) a))
    (hcode : ∀ z, dom z → ∀ j : Fin ps.length, o + 1 ≤ ps.get j → ps.get j < o + 1 + Expr.arity eΛ₀ →
      codeF (loc z) j = plusCodes ws hE (zD z) j)
    (hnm : ∀ z, dom z → ∀ m ∈ js, nmF (loc z) m = hid (zD z) (wc.getD m 0))
    (hnum : ∀ z, dom z → ∀ m ∈ c1LegPosE a.1 a.2, fz z m = numOf (loc z) m) :
    C1DecodeHyp (M := plusML X R ex) (𝐓𝐋𝐔) (𝐡𝐫) dom r' a.1 a.2
      (c1KeyLam hw lw b _ _ harr) (fun z => c1KeyMuLam hw lw b _ _ harr (c1PlusMu Q (lab (zD z))))
      (fun z => c1KeyLab hw lw b _ _ harr (c1PlusMu Q (lab (zD z))) (frontOfNums v (fz z)) (frontOfNums_letters _ _))
      loc (c1MuLamOf E hw lw b Q harr o r' codeF (c1NameOfTurns wc js nmF))
      (fun l => c1ItemsE (M := plusML X R ex) (S := (𝐔).withMirrors.signature) (𝐓𝐋𝐔) a.1 a.2 (numOf l))
      (fun l => c1TailE (R := plusTDatum X R ex) (S := (𝐔).withMirrors.signature) a.1 a.2 (numOf l)) := by
  intro z hz
  refine ⟨(c1MuLamOf_eq_turns hw lw b Q hid hD harr wc js hcov codeF nmF (fun _ => loc z) (zD z)
    (hcode z hz) (hnm z hz)).symm, ?_⟩
  have hl := legsLCN_of_c1StructDec (S := (𝐔).withMirrors.signature) (fun _ => 0) (fun _ => 1) hw lw r' b _
    harr _ (c1PlusMu_structDec Q hid hD (zD z)).2.1
  exact c1KeyItems_eq_itemsE (M := plusML X R ex) (𝐓𝐋𝐔) (fun _ => 0) (fun _ => 1) (𝐡𝐫)
    (plusAct X R ex) hw lw b _ _ harr (fun t => plusAct_fix_one (X := X) (R := R) (ex := ex) t) r'
    (c1PlusMu Q (lab (zD z))) (fz z) hl (numOf (loc z)) (hnum z hz)

set_option maxHeartbeats 4000000 in
/-- **The condition of the map of Rule 1 at tuples carried to a closed text is read off the local label** (the field
`hcond` of `SafeC1Facts`; Lemma 14.50: `Λ_𝐥` is zero where the lists do not compose): for the disc of the key standing
in the closed expression as in `c1DecodeHyp_free`, with any decoding of its local data from the local label `loc z`
(`C1DecodeHyp`) and the list `kk z` the top label of the key, at every tuple of the domain, whatever the rows and the
codes of the discs of the body at their stations, the condition of `rule1Lam` holds exactly where `c1CondOf` holds at
the local label. The tensor products and the list of the disc compose by the structural facts of the completion. -/
theorem c1Cond_iff_free (hid : 𝒵 → ℕ → Fin 𝐝)
    {lab : 𝒵 → Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) (Expr.comp eΛ₀ eb₀)} {p : List Step}
    {W : List (Fin (𝐔).letters)} {o : ℕ} {r' : Equiv.Perm (ClassVariant D DL DR C)}
    (hD : DiscAt (𝐓𝐋𝐔).σ (Expr.comp eΛ₀ eb₀) lab 1 E (plusRootLab ws hE hid) p W o r')
    {a : ArrCode (𝐔).letters} (harr : arrOf hw lw b (c1PlusBody Q eΛ₀ eb₀) = some a)
    (mat : ∀ k, Matrix (WordIdx (𝐓𝐋𝐔).dim ((𝐔).withMirrors.signature.output k))
      (WordIdx (𝐓𝐋𝐔).dim ((𝐔).withMirrors.signature.input k)) (routeLetters X).K.K)
    (A : Equiv.Perm (ClassVariant D DL DR C) → Matrix (plusTDatum X R ex).Reg (plusTDatum X R ex).Reg
      (routeLetters X).K.K)
    (c : Fin (plusML X R ex).blocks)
    {Z : Type} (dom : Z → Prop) (zD : Z → 𝒵)
    (fz : Z → ℕ → ∀ a, Fin ((𝐫𝐝) a)) {Λs : Type} (loc : Z → Λs)
    (μΛF : Λs → Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) (c1KeyLam hw lw b _ _ harr))
    (itemsL : Λs → List (C1RItem (𝐔).withMirrors.signature (plusTDatum X R ex).Perms (𝐫𝐝)
      (Equiv.Perm (ClassVariant D DL DR C)) (plusML X R ex).blocks))
    (tailL : Λs → C1RTail (𝐔).withMirrors.signature (plusTDatum X R ex).Perms (𝐫𝐝))
    (hdec : C1DecodeHyp (M := plusML X R ex) (𝐓𝐋𝐔) (𝐡𝐫) dom r' a.1 a.2
      (c1KeyLam hw lw b _ _ harr) (fun z => c1KeyMuLam hw lw b _ _ harr (c1PlusMu Q (lab (zD z))))
      (fun z => c1KeyLab hw lw b _ _ harr (c1PlusMu Q (lab (zD z))) (frontOfNums v (fz z)) (frontOfNums_letters _ _))
      loc μΛF itemsL tailL)
    (kk : Z → (plusTDatum X R ex).Perms)
    (hkk : ∀ z, dom z → kk z = (c1PlusMu Q (lab (zD z))).1)
    {r : ℕ} (ok : Fin (decodeArr (𝐔).withMirrors.signature a.1 a.2).2.2.holes → Fin (plusML X R ex).blocks → Prop)
    (innerV : Fin (decodeArr (𝐔).withMirrors.signature a.1 a.2).2.2.holes → Fin (plusML X R ex).blocks → Z →
      (plusML X R ex).PRow)
    (code : Fin (decodeArr (𝐔).withMirrors.signature a.1 a.2).2.2.holes → Fin (plusML X R ex).blocks → Z → Fin r) :
    ∀ z, dom z →
      (∀ j, ok j (c1HoleSts (𝐓𝐋𝐔) (𝐡𝐫) r' c a.1 a.2 (c1KeyLab hw lw b _ _ harr (c1PlusMu Q (lab (zD z)))
        (frontOfNums v (fz z)) (frontOfNums_letters _ _)) j)) →
      (∀ j, innerV j (c1HoleSts (𝐓𝐋𝐔) (𝐡𝐫) r' c a.1 a.2 (c1KeyLab hw lw b _ _ harr (c1PlusMu Q (lab (zD z)))
        (frontOfNums v (fz z)) (frontOfNums_letters _ _)) j) z ≠ 0) →
      (c1Cond (laws := plusTD_laws X R ex) (𝐓𝐋𝐔) mat A (plusAct X R ex) r' a.1 a.2 (c1KeyLam hw lw b _ _ harr)
          (fun z => c1KeyMuLam hw lw b _ _ harr (c1PlusMu Q (lab (zD z))))
          kk
          (fun z => c1KeyLab hw lw b _ _ harr (c1PlusMu Q (lab (zD z))) (frontOfNums v (fz z))
            (frontOfNums_letters _ _)) z ↔
        (fun l (_ : Fin (decodeArr (𝐔).withMirrors.signature a.1 a.2).2.2.holes → Fin r) =>
          c1CondOf (plusTD_laws X R ex) (𝐓𝐋𝐔) mat A (plusAct X R ex) r' a.1 a.2 (c1KeyLam hw lw b _ _ harr)
            μΛF itemsL tailL l) (loc z)
          (fun j => code j (c1HoleSts (𝐓𝐋𝐔) (𝐡𝐫) r' c a.1 a.2 (c1KeyLab hw lw b _ _ harr
            (c1PlusMu Q (lab (zD z))) (frontOfNums v (fz z)) (frontOfNums_letters _ _)) j) z)) := by
  intro z hz _ _
  refine c1Cond_iff_of_decode (𝐓𝐋𝐔) mat A (𝐡𝐫) (plusAct X R ex) dom r' a.1 a.2 _ _ _ _ loc μΛF itemsL tailL hdec
    (fun y hy => ?_) (fun y hy => ?_) z hz
  · exact c1TensorsAgree_c1KeyLab (𝐓𝐋𝐔) (plusAct X R ex) hw lw b _ _ harr r' _ _ _
      (tensorSpine_of_c1StructDec r' _ _ (c1PlusMu_structDec Q hid hD (zD y)).2.1)
  · rw [hkk y hy]
    exact c1KeyTop_eq (𝐓𝐋𝐔) (plusAct X R ex) hw lw b _ _ harr r' _ _ _ (c1PlusMu_structDec Q hid hD (zD y)).2.2

end SymPlGH.Paper.Section14Record
