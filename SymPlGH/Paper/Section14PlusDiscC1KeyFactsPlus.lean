module

public import SymPlGH.Paper.Section14PlusDiscC1KeyFacts
public import SymPlGH.Paper.Section14PlusDiscC1Decorated

/-!
# The legs of a key of Rule 1 at decorated labels (Lemma 14.50, with Lemma 14.55)

The legs of the arrangement of the body of a disc of Rule 1 are juxtapositions of identities. On `Inv` a decorated
labelling carries `1` at an identity and the forced list at a tensor product, so its labels at a juxtaposition of
identities do not depend on the tuple (`plusDecorated_idCode_eq`), and two tuples of `Inv` give the body the same
labels at its legs (`legLabsEq_of_plusDecorated`): the legs of the local data of the key are fixed on `Inv`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.MovingNames
open SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation SymPlGH.Paper.StepsDiscs SymPlGH.Paper.StepsRing
open SymPlGH.Paper.Section14Composite (Body Disc)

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
/-- The readers of the untyped letters. -/
local notation "𝐫𝐝" => fun a => (plusRD X R ex).readerCount a

variable {ws : WordProgram} {c : CExpr (plusRD X R ex).signature} {E : Expr (plusRD X R ex).signature [] []}
  {ps : List ℕ} {hE : CExpr.expandVars (plusX X R ex) ws c = some (⟨[], [], E⟩, ps)} {words : List GroupWordNode}
  {dflt : (s : Fin (plusLayout (le_refl _) (plusX X R ex) ws hE words).starts) →
    Fin (((plusTDatum X R ex).sortFrame (le_refl _) Finset.univ).size
      ((plusLayout (le_refl _) (plusX X R ex) ws hE words).code s))}
  {S : CouponSignature (plusRD X R ex).letters}

/-- The tuples of the text. -/
local notation "𝒵" => Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X R ex) (le_refl _) E
  (CExpr.selectOf (plusX X R ex) ws hE) j) →
  Fin (plusTDatum X R ex).slotWidth

/-- **A decorated labelling of a juxtaposition of identities does not depend on the tuple on `Inv`.** -/
theorem plusDecorated_idCode_eq : ∀ (r : Equiv.Perm (ClassVariant D DL DR C)) {u v : List (Fin (plusRD X R ex).letters)}
    (e : Expr S u v) {wl : List (List (Fin (plusRD X R ex).letters))} (_ : idCode e = some wl)
    (lab : 𝒵 → Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) e),
    PlusDecorated ws hE words dflt r e lab → ∀ z z', plusInv (le_refl _) (plusX X R ex) ws hE words z →
      plusInv (le_refl _) (plusX X R ex) ws hE words z' → lab z = lab z'
  | _, _, _, .id _, _, _, _, hd, z, z', hz, hz' => (hd z hz).trans (hd z' hz').symm
  | r, _, _, .tensor (.id _) e₂, _, h, lab, hd, z, z', hz, hz' => by
      simp only [idCode, Option.map_eq_some_iff] at h
      obtain ⟨wl', h', -⟩ := h
      obtain ⟨hd₁, hd₂, htop⟩ := hd
      have e1 : (lab z).2.1 = (lab z').2.1 := (hd₁ z hz).trans (hd₁ z' hz').symm
      have e2 : (lab z).2.2 = (lab z').2.2 :=
        plusDecorated_idCode_eq r e₂ h' (fun z => (lab z).2.2) hd₂ z z' hz hz'
      have e0 : (lab z).1 = (lab z').1 := by rw [htop z hz, htop z' hz', e1, e2]
      exact Prod.ext e0 (Prod.ext e1 e2)
  | _, _, _, .tensor (.coupon _) _, _, h, _, _, _, _, _, _ => by simp [idCode] at h
  | _, _, _, .tensor (.read _) _, _, h, _, _, _, _, _, _ => by simp [idCode] at h
  | _, _, _, .tensor (.comp _ _) _, _, h, _, _, _, _, _, _ => by simp [idCode] at h
  | _, _, _, .tensor (.tensor _ _) _, _, h, _, _, _, _, _, _ => by simp [idCode] at h
  | _, _, _, .coupon _, _, h, _, _, _, _, _, _ => by simp [idCode] at h
  | _, _, _, .read _, _, h, _, _, _, _, _, _ => by simp [idCode] at h
  | _, _, _, .comp _ _, _, h, _, _, _, _, _, _ => by simp [idCode] at h

variable {W A : Type} (hw : Disc W A → List (Fin (plusRD X R ex).letters) × List (Fin (plusRD X R ex).letters))
  (lw : List W → List (Fin (plusRD X R ex).letters))

/-- **Two tuples of `Inv` give a body the same labels at its legs** at a decorated labelling of its expression with a
code. -/
theorem legLabsEq_of_plusDecorated : ∀ (r : Equiv.Perm (ClassVariant D DL DR C)) (b : Body W A)
    {u v : List (Fin (plusRD X R ex).letters)} (e : Expr S u v) {a : ArrCode (plusRD X R ex).letters}
    (_ : arrOf hw lw b e = some a) (lab : 𝒵 → Expr.Labels (plusTDatum X R ex).Perms (𝐫𝐝) e),
    PlusDecorated ws hE words dflt r e lab → ∀ z z', plusInv (le_refl _) (plusX X R ex) ws hE words z →
      plusInv (le_refl _) (plusX X R ex) ws hE words z' → legLabsEq b e (lab z) (lab z')
  | r, .nil, _, _, e, _, h, lab, hd, z, z', hz, hz' => by
      simp only [arrOf, Option.map_eq_some_iff] at h
      obtain ⟨wl, hw', -⟩ := h
      have := plusDecorated_idCode_eq r e hw' lab hd z z' hz hz'
      cases e <;> exact this
  | r, .disc _ b', _, _, .tensor _ e₂, _, h, lab, hd, z, z', hz, hz' => by
      simp only [arrOf, Option.map_eq_some_iff] at h
      obtain ⟨a', h', -⟩ := h
      exact legLabsEq_of_plusDecorated r b' e₂ h' (fun z => (lab z).2.2) hd.2.1 z z' hz hz'
  | r, .leg _ b', _, _, .tensor e₁ e₂, _, h, lab, hd, z, z', hz, hz' => by
      simp only [arrOf, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨wl, hw₁, a', h', -⟩ := h
      exact ⟨plusDecorated_idCode_eq _ e₁ hw₁ (fun z => (lab z).2.1) hd.1 z z' hz hz',
        legLabsEq_of_plusDecorated r b' e₂ h' (fun z => (lab z).2.2) hd.2.1 z z' hz hz'⟩
  | _, .disc _ _, _, _, .coupon _, _, h, _, _, _, _, _, _ => by simp [arrOf] at h
  | _, .disc _ _, _, _, .id _, _, h, _, _, _, _, _, _ => by simp [arrOf] at h
  | _, .disc _ _, _, _, .read _, _, h, _, _, _, _, _, _ => by simp [arrOf] at h
  | _, .disc _ _, _, _, .comp _ _, _, h, _, _, _, _, _, _ => by simp [arrOf] at h
  | _, .leg _ _, _, _, .coupon _, _, h, _, _, _, _, _, _ => by simp [arrOf] at h
  | _, .leg _ _, _, _, .id _, _, h, _, _, _, _, _, _ => by simp [arrOf] at h
  | _, .leg _ _, _, _, .read _, _, h, _, _, _, _, _, _ => by simp [arrOf] at h
  | _, .leg _ _, _, _, .comp _ _, _, h, _, _, _, _, _, _ => by simp [arrOf] at h

end SymPlGH.Paper.Section14Record
