module

public import SymPlGH.Paper.Section14PlusC1DecodeFree

/-!
# The local data and the condition of a disc of Rule 1 without a local tensor (proof of Lemma 14.36)

A disc (C1) with no local tensor is a key of Rule 1 at the identity local tensor with the labels `1`: its arrangement
is that of its body on its whole expression, carried to the decoded arrangement of its code (`c1NoneLab`,
`c1NoneFill`). Its local data are explicit functions of the local label at every tuple (`c1DecodeHyp_none`), and the
condition of `rule1Lam` is read off the local label, the list of the disc being the top label of its expression
(`c1Cond_iff_none`).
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


variable {W' A' : Type} (hw : Disc W' A' → List (Fin (𝐔).letters) × List (Fin (𝐔).letters))
  (lw : List W' → List (Fin (𝐔).letters)) (b : Body W' A')

/-- **The local labels of the decoded arrangement of a disc without a local tensor**: the local labels of the
arrangement of its body on its whole expression, carried to the decoded arrangement of its code. -/
def c1NoneLab {w v : List (Fin (𝐔).letters)} (eb : Expr (𝐔).withMirrors.signature w v) {a : ArrCode (𝐔).letters}
    (harr : arrOf hw lw b eb = some a) (μ : Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) eb) (tw : TSel (𝐫𝐝))
    (htw : tw.letters = v) : (decodeArr (𝐔).withMirrors.signature a.1 a.2).2.2.Local (𝐫𝐝) (plusTDatum X R ex).Perms :=
  cast (congrArg (fun p : Σ u v : List (Fin (𝐔).letters), C1Front (𝐔).withMirrors.signature u v =>
    p.2.2.Local (𝐫𝐝) (plusTDatum X R ex).Perms) (arrOf_decode hw lw b eb harr).symm) (c1LocalOf b eb μ tw htw)

/-- **The filling of the decoded arrangement of a disc without a local tensor.** -/
def c1NoneFill {w v : List (Fin (𝐔).letters)} (eb : Expr (𝐔).withMirrors.signature w v) {a : ArrCode (𝐔).letters}
    (harr : arrOf hw lw b eb = some a) (μ : Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) eb) :
    (decodeArr (𝐔).withMirrors.signature a.1 a.2).2.2.Filling (𝐫𝐝) (plusTDatum X R ex).Perms :=
  cast (congrArg (fun p : Σ u v : List (Fin (𝐔).letters), C1Front (𝐔).withMirrors.signature u v =>
    p.2.2.Filling (𝐫𝐝) (plusTDatum X R ex).Perms) (arrOf_decode hw lw b eb harr).symm) (c1FillingOf b eb μ)

theorem c1NoneTop_aux {w v : List (Fin (𝐔).letters)} (eb : Expr (𝐔).withMirrors.signature w v)
    (μ : Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) eb) (tw : TSel (𝐫𝐝)) (htw : tw.letters = v)
    (q : Σ u v : List (Fin (𝐔).letters), C1Front (𝐔).withMirrors.signature u v)
    (hq : (⟨w, v, c1FrontOf b eb⟩ : Σ u v : List (Fin (𝐔).letters), C1Front (𝐔).withMirrors.signature u v) = q) :
    q.2.2.topList (cast (congrArg (fun p : Σ u v : List (Fin (𝐔).letters), C1Front (𝐔).withMirrors.signature u v =>
      p.2.2.Local (𝐫𝐝) (plusTDatum X R ex).Perms) hq) (c1LocalOf b eb μ tw htw)) = Expr.top eb μ := by
  subst hq
  exact topList_c1LocalOf b eb μ tw htw

/-- **The list at the top of the decoded arrangement of a disc without a local tensor is the top label of its
expression.** -/
theorem c1NoneLab_topList {w v : List (Fin (𝐔).letters)} (eb : Expr (𝐔).withMirrors.signature w v)
    {a : ArrCode (𝐔).letters} (harr : arrOf hw lw b eb = some a) (μ : Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) eb)
    (tw : TSel (𝐫𝐝)) (htw : tw.letters = v) :
    (decodeArr (𝐔).withMirrors.signature a.1 a.2).2.2.topList (c1NoneLab hw lw b eb harr μ tw htw) = Expr.top eb μ :=
  c1NoneTop_aux b eb μ tw htw _ (arrOf_decode hw lw b eb harr).symm

/-- **The items of a disc without a local tensor are read off its code and the numbers of its legs** (the legs at
consistent labels). -/
theorem c1NoneItems_eq_itemsE {w v : List (Fin (𝐔).letters)} (eb : Expr (𝐔).withMirrors.signature w v)
    {a : ArrCode (𝐔).letters} (harr : arrOf hw lw b eb = some a) (ρ : Equiv.Perm (ClassVariant D DL DR C))
    (μ : Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) eb) (f : ℕ → ∀ a, Fin ((𝐫𝐝) a))
    (hl : legsLCN (plusTD_laws X R ex) (𝐓𝐋𝐔) (fun _ => 0) (fun _ => 1) (plusAct X R ex) ρ b eb μ)
    (g : ℕ → ∀ a, Fin ((𝐫𝐝) a)) (hfg : ∀ m ∈ c1LegPosE a.1 a.2, f m = g m) :
    eraseHoles (c1RItems (M := plusML X R ex) (𝐓𝐋𝐔) (𝐡𝐫) ρ a.1 a.2
        (c1NoneLab hw lw b eb harr μ (frontOfNums v f) (frontOfNums_letters _ _))) =
        c1ItemsE (M := plusML X R ex) (S := (𝐔).withMirrors.signature) (𝐓𝐋𝐔) a.1 a.2 g ∧
      c1RTailOf a.1 a.2 (c1NoneLab hw lw b eb harr μ (frontOfNums v f) (frontOfNums_letters _ _)) =
        c1TailE (R := plusTDatum X R ex) (S := (𝐔).withMirrors.signature) a.1 a.2 g := by
  have hsrc := arrOf_decode hw lw b eb harr
  have hv : (decodeArr (𝐔).withMirrors.signature a.1 a.2).2.1 = v := congrArg (fun p => p.2.1) hsrc
  have hla : c1LegsAgree (plusTD_laws X R ex) (𝐓𝐋𝐔) (fun _ => 0) (fun _ => 1) (plusAct X R ex) ρ
      (decodeArr (𝐔).withMirrors.signature a.1 a.2).2.2
      (c1NoneLab hw lw b eb harr μ (frontOfNums v f) (frontOfNums_letters _ _)) :=
    (c1LegsAgree_cast (𝐓𝐋𝐔) _ _ (plusAct X R ex) ρ hsrc.symm _).mpr
      (c1LegsAgree_c1LocalOf (𝐓𝐋𝐔) _ _ (plusAct X R ex) ρ b eb μ _ _ hl)
  have hts : (decodeArr (𝐔).withMirrors.signature a.1 a.2).2.2.tsel
      (c1NoneLab hw lw b eb harr μ (frontOfNums v f) (frontOfNums_letters _ _)) =
        frontOfNums (decodeArr (𝐔).withMirrors.signature a.1 a.2).2.1 f :=
    ((tsel_cast hsrc.symm _).trans (tsel_c1LocalOf b eb μ _ _)).trans (by rw [hv]; rfl)
  obtain ⟨e1, e2⟩ := c1Items_eq_itemsE (M := plusML X R ex) (𝐓𝐋𝐔) (fun _ => 0) (fun _ => 1) (𝐡𝐫) (plusAct X R ex)
    (fun t => plusAct_fix_one (X := X) (R := R) (ex := ex) t) ρ a.1 a.2 _ f hla hts
  obtain ⟨c1, c2⟩ := c1ItemsE_congr (M := plusML X R ex) (S := (𝐔).withMirrors.signature) (𝐓𝐋𝐔) a.1 a.2 f g hfg
  exact ⟨e1.trans c1, e2.trans c2⟩

set_option maxHeartbeats 4000000 in
/-- **The labels of a disc without a local tensor standing in the closed expression have the structural facts** at
every tuple, with the readers at `Q` replaced and read with mirrors. -/
theorem c1NoneMu_structDec (hid : 𝒵 → ℕ → Fin 𝐝) {w v : List (Fin (𝐔).letters)} {eb₀ : Expr (𝐔).signature w v}
    (Q : ℕ → Bool) {lab : 𝒵 → Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) eb₀} {p : List Step}
    {W : List (Fin (𝐔).letters)} {o : ℕ} {r' : Equiv.Perm (ClassVariant D DL DR C)}
    (hD : DiscAt (𝐓𝐋𝐔).σ eb₀ lab 1 E (plusRootLab ws hE hid) p W o r') (y : 𝒵) :
    C1StructDec (S := (𝐔).withMirrors.signature) r' _ (dropMirrorLab (𝐔) Q eb₀ (dropLab Q eb₀ (lab y))) := by
  have hl := hD.fillL (plusRootPres ws hE hid) rfl
  subst hl
  exact c1StructDec_cast r' (toMirrors_dropReads (𝐔) Q eb₀) _
    (c1StructDec_mapSig _ _ _ r' _ _ (c1StructDec_dropReads Q r' _ _ (c1StructDec_fillL _ r' _)))

set_option maxHeartbeats 4000000 in
/-- **The local data of a disc of Rule 1 without a local tensor are explicit functions of the local label** (the fact
`C1DecodeHyp` at the identity local tensor with the labels `1`; Lemmas 14.50, 14.55): for a disc whose expansion `eb₀`
stands in the closed expression at the right lift `r'`, with the readers at `Q` replaced, the code `a` of its body on
`eb₀`, the labels `μ z` of the disc at the tuples `zD z` and numbers `fz z` of the front agreeing with `numOf (loc z)`
at the positions of the legs, the items with their holes erased are `c1ItemsE` and the last leg `c1TailE` at
`numOf (loc z)`. -/
theorem c1DecodeHyp_none (hid : 𝒵 → ℕ → Fin 𝐝) {w v : List (Fin (𝐔).letters)} {eb₀ : Expr (𝐔).signature w v}
    (Q : ℕ → Bool) {lab : 𝒵 → Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) eb₀} {p : List Step}
    {W : List (Fin (𝐔).letters)} {o : ℕ} {r' : Equiv.Perm (ClassVariant D DL DR C)}
    (hD : DiscAt (𝐓𝐋𝐔).σ eb₀ lab 1 E (plusRootLab ws hE hid) p W o r')
    {a : ArrCode (𝐔).letters} (harr : arrOf hw lw b (dropReads Q ((𝐔).toMirrors eb₀)) = some a)
    {Z : Type} (dom : Z → Prop) (zD : Z → 𝒵)
    (μ : Z → Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) (dropReads Q ((𝐔).toMirrors eb₀)))
    (hμ : ∀ z, dom z → μ z = dropMirrorLab (𝐔) Q eb₀ (dropLab Q eb₀ (lab (zD z))))
    (fz : Z → ℕ → ∀ a, Fin ((𝐫𝐝) a)) {Λs : Type} (loc : Z → Λs) (numOf : Λs → ℕ → ∀ a, Fin ((𝐫𝐝) a))
    (hnum : ∀ z, dom z → ∀ m ∈ c1LegPosE a.1 a.2, fz z m = numOf (loc z) m) :
    C1DecodeHyp (M := plusML X R ex) (𝐓𝐋𝐔) (𝐡𝐫) dom r' a.1 a.2
      (Expr.id (decodeArr (𝐔).withMirrors.signature a.1 a.2).1) (fun _ => (1 : (plusTDatum X R ex).Perms))
      (fun z => c1NoneLab hw lw b _ harr (μ z) (frontOfNums v (fz z)) (frontOfNums_letters _ _))
      loc (fun _ => (1 : (plusTDatum X R ex).Perms))
      (fun l => c1ItemsE (M := plusML X R ex) (S := (𝐔).withMirrors.signature) (𝐓𝐋𝐔) a.1 a.2 (numOf l))
      (fun l => c1TailE (R := plusTDatum X R ex) (S := (𝐔).withMirrors.signature) a.1 a.2 (numOf l)) := by
  intro z hz
  have hs := c1NoneMu_structDec hid Q hD (zD z)
  rw [← hμ z hz] at hs
  have hl := legsLCN_of_c1StructDec (S := (𝐔).withMirrors.signature) (fun _ => 0) (fun _ => 1) hw lw r' b _
    harr _ hs
  exact ⟨rfl, c1NoneItems_eq_itemsE hw lw b _ harr r' (μ z) (fz z) hl (numOf (loc z)) (hnum z hz)⟩

set_option maxHeartbeats 4000000 in
/-- **The condition of the map of Rule 1 at a disc without a local tensor is read off the local label** (the field
`hcond` of `SafeC1Facts` at the identity local tensor with the labels `1`; Lemma 14.50): for the disc as in
`c1DecodeHyp_none`, with any decoding of its local data from the local label and the list `kk z` the top label of its
expression, at every tuple of the domain, the condition of `rule1Lam` holds exactly where `c1CondOf` holds at the local
label. -/
theorem c1Cond_iff_none (hid : 𝒵 → ℕ → Fin 𝐝) {w v : List (Fin (𝐔).letters)} {eb₀ : Expr (𝐔).signature w v}
    (Q : ℕ → Bool) {lab : 𝒵 → Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) eb₀} {p : List Step}
    {W : List (Fin (𝐔).letters)} {o : ℕ} {r' : Equiv.Perm (ClassVariant D DL DR C)}
    (hD : DiscAt (𝐓𝐋𝐔).σ eb₀ lab 1 E (plusRootLab ws hE hid) p W o r')
    {a : ArrCode (𝐔).letters} (harr : arrOf hw lw b (dropReads Q ((𝐔).toMirrors eb₀)) = some a)
    (mat : ∀ k, Matrix (WordIdx (𝐓𝐋𝐔).dim ((𝐔).withMirrors.signature.output k))
      (WordIdx (𝐓𝐋𝐔).dim ((𝐔).withMirrors.signature.input k)) (routeLetters X).K.K)
    (A : Equiv.Perm (ClassVariant D DL DR C) → Matrix (plusTDatum X R ex).Reg (plusTDatum X R ex).Reg
      (routeLetters X).K.K)
    (c : Fin (plusML X R ex).blocks)
    {Z : Type} (dom : Z → Prop) (zD : Z → 𝒵)
    (μ : Z → Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) (dropReads Q ((𝐔).toMirrors eb₀)))
    (hμ : ∀ z, dom z → μ z = dropMirrorLab (𝐔) Q eb₀ (dropLab Q eb₀ (lab (zD z))))
    (fz : Z → ℕ → ∀ a, Fin ((𝐫𝐝) a)) {Λs : Type} (loc : Z → Λs)
    (itemsL : Λs → List (C1RItem (𝐔).withMirrors.signature (plusTDatum X R ex).Perms (𝐫𝐝)
      (Equiv.Perm (ClassVariant D DL DR C)) (plusML X R ex).blocks))
    (tailL : Λs → C1RTail (𝐔).withMirrors.signature (plusTDatum X R ex).Perms (𝐫𝐝))
    (hdec : C1DecodeHyp (M := plusML X R ex) (𝐓𝐋𝐔) (𝐡𝐫) dom r' a.1 a.2
      (Expr.id (decodeArr (𝐔).withMirrors.signature a.1 a.2).1) (fun _ => (1 : (plusTDatum X R ex).Perms))
      (fun z => c1NoneLab hw lw b _ harr (μ z) (frontOfNums v (fz z)) (frontOfNums_letters _ _))
      loc (fun _ => (1 : (plusTDatum X R ex).Perms)) itemsL tailL)
    (kk : Z → (plusTDatum X R ex).Perms)
    (hkk : ∀ z, dom z → kk z = Expr.top (dropReads Q ((𝐔).toMirrors eb₀)) (μ z))
    {r : ℕ} (ok : Fin (decodeArr (𝐔).withMirrors.signature a.1 a.2).2.2.holes → Fin (plusML X R ex).blocks → Prop)
    (innerV : Fin (decodeArr (𝐔).withMirrors.signature a.1 a.2).2.2.holes → Fin (plusML X R ex).blocks → Z →
      (plusML X R ex).PRow)
    (code : Fin (decodeArr (𝐔).withMirrors.signature a.1 a.2).2.2.holes → Fin (plusML X R ex).blocks → Z → Fin r) :
    ∀ z, dom z →
      (∀ j, ok j (c1HoleSts (𝐓𝐋𝐔) (𝐡𝐫) r' c a.1 a.2
        (c1NoneLab hw lw b _ harr (μ z) (frontOfNums v (fz z)) (frontOfNums_letters _ _)) j)) →
      (∀ j, innerV j (c1HoleSts (𝐓𝐋𝐔) (𝐡𝐫) r' c a.1 a.2
        (c1NoneLab hw lw b _ harr (μ z) (frontOfNums v (fz z)) (frontOfNums_letters _ _)) j) z ≠ 0) →
      (c1Cond (laws := plusTD_laws X R ex) (𝐓𝐋𝐔) mat A (plusAct X R ex) r' a.1 a.2
          (Expr.id (decodeArr (𝐔).withMirrors.signature a.1 a.2).1) (fun _ => (1 : (plusTDatum X R ex).Perms)) kk
          (fun z => c1NoneLab hw lw b _ harr (μ z) (frontOfNums v (fz z)) (frontOfNums_letters _ _)) z ↔
        (fun l (_ : Fin (decodeArr (𝐔).withMirrors.signature a.1 a.2).2.2.holes → Fin r) =>
          c1CondOf (plusTD_laws X R ex) (𝐓𝐋𝐔) mat A (plusAct X R ex) r' a.1 a.2
            (Expr.id (decodeArr (𝐔).withMirrors.signature a.1 a.2).1) (fun _ => (1 : (plusTDatum X R ex).Perms))
            itemsL tailL l) (loc z)
          (fun j => code j (c1HoleSts (𝐓𝐋𝐔) (𝐡𝐫) r' c a.1 a.2
            (c1NoneLab hw lw b _ harr (μ z) (frontOfNums v (fz z)) (frontOfNums_letters _ _)) j) z)) := by
  intro z hz _ _
  refine c1Cond_iff_of_decode (𝐓𝐋𝐔) mat A (𝐡𝐫) (plusAct X R ex) dom r' a.1 a.2 _ _ _ _ loc _ itemsL tailL hdec
    (fun y hy => ?_) (fun y hy => ?_) z hz
  · have hs := c1NoneMu_structDec hid Q hD (zD y)
    rw [← hμ y hy] at hs
    exact (c1TensorsAgree_cast (𝐓𝐋𝐔) (plusAct X R ex) r' (arrOf_decode hw lw b _ harr).symm _).mpr
      (c1TensorsAgree_c1LocalOf (𝐓𝐋𝐔) (plusAct X R ex) r' b _ (μ y) _ _ (tensorSpine_of_c1StructDec r' _ _ hs))
  · rw [hkk y hy]
    exact (mul_one _).symm.trans (congrArg₂ (· * ·)
      (c1NoneLab_topList hw lw b _ harr (μ y) (frontOfNums v (fz y)) (frontOfNums_letters _ _)).symm
      (plusAct_fix_one (X := X) (R := R) (ex := ex) _).symm)

end SymPlGH.Paper.Section14Record
