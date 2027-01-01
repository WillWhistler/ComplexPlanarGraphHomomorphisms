module

public import SymPlGH.Paper.Section14PlusDiscC1DecodePlus
public import SymPlGH.Paper.Section14PlusDiscC1ItemsPlus
public import SymPlGH.Paper.Section14PlusDiscC1MuExplicit
public import SymPlGH.Paper.Section14PlusDiscC1Decorated

/-!
# The local data and the condition of a key of Rule 1 at tuples carried to a closed text (proof of Lemma 14.36)

The tuples `z` of a domain are carried to tuples `zD z` of `Inv` of a closed text (the text of the disc of the root
with seams), in which the disc `comp eΛ₀ eb₀` of the key stands. When a local label `loc z` determines the codes at the
variables of the local tensor, the names of the runs at the listed turns covering its hidden readers and the numbers
of the front at the positions of the legs, the local data of the key are explicit functions of the local label
(`c1DecodeHyp_carried`, the fact `C1DecodeHyp`): the labels of the local tensor the completion of the prescription read
off the local label (`c1MuLamOf`), the items and the last leg the closed forms `c1ItemsE`, `c1TailE`. The condition
of `rule1Lam` is then `c1CondOf` at the local label (`c1Cond_iff_carried`, the field `hcond`).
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

set_option maxHeartbeats 4000000 in
/-- **The local data of a key of Rule 1 at tuples carried to a closed text are explicit functions of the local label**
(the fact `C1DecodeHyp`; Lemmas 14.47, 14.50, 14.55): let the disc `comp eΛ₀ eb₀` of the key stand in the closed
expression at the offset `o` and the right lift `r'`, with the readers at `Q` replaced and the code `a` of its body,
and carry the tuples of a domain to tuples `zD z` of `Inv`. Where the local label `loc z` gives the codes at the
variables of the local tensor (`codeF`), the names of the runs at the listed turns `js` covering its hidden readers
that are not replaced (`nmF`) and the numbers of the front `fz z` at the positions of the legs (`numOf`), the labels of
the local tensor are `c1MuLamOf` at the local label, the items with their holes erased `c1ItemsE` and the last leg
`c1TailE` at `numOf (loc z)`. -/
theorem c1DecodeHyp_carried (hid : 𝒵 → ℕ → Fin 𝐝) (hh : PlusHiddenNamed ws hE words dflt hid)
    {lab : 𝒵 → Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) (Expr.comp eΛ₀ eb₀)} {p : List Step}
    {W : List (Fin (𝐔).letters)} {o : ℕ} {r' : Equiv.Perm (ClassVariant D DL DR C)}
    (hD : DiscAt (𝐓𝐋𝐔).σ (Expr.comp eΛ₀ eb₀) lab 1 E (plusRootLab ws hE hid) p W o r')
    {a : ArrCode (𝐔).letters} (harr : arrOf hw lw b (c1PlusBody Q eΛ₀ eb₀) = some a) (wc js : List ℕ)
    (hcov : ∀ i < Expr.arity eΛ₀, ¬ DropSlot (fun i => Q (i + 1)) eΛ₀ i →
      (∀ j : Fin ps.length, ps.get j ≠ i + 1 + o) →
      (∃ x, (𝐓𝐋𝐔).kindAt 1 E (i + 1 + o) = .reader x) → ∃ m ∈ js, wc.getD m 0 = i + 1 + o)
    {Z : Type} (dom : Z → Prop) (zD : Z → 𝒵)
    (hinv : ∀ z, dom z → plusInv (le_refl _) (plusX X R ex) ws hE words (zD z))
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
  have hdec : PlusDecorated ws hE words dflt r' (Expr.comp (c1PlusLam Q eΛ₀) (c1PlusBody Q eΛ₀ eb₀))
      (fun z => c1PlusMu Q (lab z)) :=
    plusDecorated_cast r' (toMirrors_dropReads (𝐔) Q (Expr.comp eΛ₀ eb₀)) _
      (plusDecorated_toMirrors r' _ _ (plusDecorated_dropReads Q r' _ _
        (plusDecorated_discAt hD (plusRootLab_decorated hid hh))))
  intro z hz
  refine ⟨(c1MuLamOf_eq_turns hw lw b Q hid hD harr wc js hcov codeF nmF (fun _ => loc z) (zD z)
    (hcode z hz) (hnm z hz)).symm, ?_⟩
  have hl := legsLCN_of_plusDecorated (S := (𝐔).withMirrors.signature) (fun _ => 0) (fun _ => 1) hw lw r' b _
    harr (fun z => (c1PlusMu Q (lab z)).2.2) hdec.2.1 (zD z) (hinv z hz)
  exact c1KeyItems_eq_itemsE (M := plusML X R ex) (𝐓𝐋𝐔) (fun _ => 0) (fun _ => 1) (𝐡𝐫)
    (plusAct X R ex) hw lw b _ _ harr (fun t => plusAct_fix_one (X := X) (R := R) (ex := ex) t) r'
    (c1PlusMu Q (lab (zD z))) (fz z) hl (numOf (loc z)) (hnum z hz)

set_option maxHeartbeats 4000000 in
/-- **The condition of the map of Rule 1 at tuples carried to a closed text is read off the local label** (the field
`hcond` of `SafeC1Facts`; Lemma 14.50: `Λ_𝐥` is zero where the lists do not compose): for the disc of the key standing
in the closed expression as in `c1DecodeHyp_carried`, with any decoding of its local data from the local label `loc z`
(`C1DecodeHyp`) and the list `kk z` the top label of the key, at every tuple of the domain, whatever the rows and the
codes of the discs of the body at their stations, the condition of `rule1Lam` holds exactly where `c1CondOf` holds at
the local label. The tensor products and the list of the disc compose by the decoration on `Inv`. -/
theorem c1Cond_iff_carried (hid : 𝒵 → ℕ → Fin 𝐝) (hh : PlusHiddenNamed ws hE words dflt hid)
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
    (hinv : ∀ z, dom z → plusInv (le_refl _) (plusX X R ex) ws hE words (zD z))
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
  have hdc : PlusDecorated ws hE words dflt r' (Expr.comp (c1PlusLam Q eΛ₀) (c1PlusBody Q eΛ₀ eb₀))
      (fun z => c1PlusMu Q (lab z)) :=
    plusDecorated_cast r' (toMirrors_dropReads (𝐔) Q (Expr.comp eΛ₀ eb₀)) _
      (plusDecorated_toMirrors r' _ _ (plusDecorated_dropReads Q r' _ _
        (plusDecorated_discAt hD (plusRootLab_decorated hid hh))))
  intro z hz _ _
  refine c1Cond_iff_of_decode (𝐓𝐋𝐔) mat A (𝐡𝐫) (plusAct X R ex) dom r' a.1 a.2 _ _ _ _ loc μΛF itemsL tailL hdec
    (fun y hy => ?_) (fun y hy => ?_) z hz
  · exact c1TensorsAgree_c1KeyLab (𝐓𝐋𝐔) (plusAct X R ex) hw lw b _ _ harr r' _ _ _
      (tensorSpine_of_plusDecorated r' _ (fun z => (c1PlusMu Q (lab z)).2.2) hdc.2.1 (zD y) (hinv y hy))
  · rw [hkk y hy]
    exact c1KeyTop_eq (𝐓𝐋𝐔) (plusAct X R ex) hw lw b _ _ harr r' _ _ _ (hdc.2.2 (zD y) (hinv y hy))

end SymPlGH.Paper.Section14Record
