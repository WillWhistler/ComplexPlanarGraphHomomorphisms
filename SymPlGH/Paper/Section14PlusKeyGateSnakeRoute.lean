module

public import SymPlGH.Paper.Section14PlusKeyGateSnake
public import SymPlGH.Paper.Section14PlusCrossDualDrop
public import SymPlGH.Paper.Section14PlusCrossWrapChiDrop
public import SymPlGH.Paper.Section14PlusCrossDualWordId
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkIslandsNat
public import SymPlGH.Paper.Section14RecordPlusEntryOldValues
public import SymPlGH.Even.Direct.Route.RouteCouponLeaves
public import SymPlGH.Even.Direct.Route.RouteLoopCaps
public import SymPlGH.Even.Direct.Route.RouteDualLines

/-! # Lifted snakes for the colour gates of the expansion with mirrors -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs
open SymPlGH SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.Section14Record
open SymPlGH.NativeOwner
open PlanarCounting.Statement (ExactFieldPresentation)

namespace GateValue

private theorem idOnly_forced {n : ℕ} {S : CouponSignature n} (good : Fin S.coupons → Prop) :
    ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.IdOnly e → ForcedBy good e
  | _, _, .coupon _, h => h.elim
  | _, _, .id _, _ => trivial
  | _, _, .read _, h => h.elim
  | _, _, .comp f g, h => ⟨idOnly_forced good f h.1, idOnly_forced good g h.2⟩
  | _, _, .tensor f g, h => ⟨idOnly_forced good f h.1, idOnly_forced good g h.2⟩

variable {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ} {dimOf : ℕ → ℕ}
  (D : EvenDatumCore K' e names dimOf) {L : ExactFieldPresentation} (f : ℂ → L.K) (conj : L.K →+* L.K)

local notation "𝐑" => D.datum f conj
local notation "𝐃" => RecordDatum.withMirrors (𝐑)
local notation "𝐝" => D.lo_dual_datum (f := f) (conj := conj)
local notation "𝐓" => (fun _ : ℕ => true)
local notation "𝐂" x:max => dropReads 𝐓 (readCup D.lo (letterCupOf (R := 𝐑) D.lo (𝐝)) [x])
local notation "𝐊" x:max => dropReads 𝐓 (readCap D.lo (letterCapOf (R := 𝐑) D.lo (𝐝)) [x])

section Components

variable (laws : (D.datum f conj).Laws) (good : Fin (D.datum f conj).withMirrors.signature.coupons → Prop)

include laws in
private theorem droppedCup (hc : ∀ a, good ((𝐑).embedIdx (SymPlGH.Record.Direct.datumCup (𝐑) a))) (x : Letter) :
    ForcedBy good ((𝐑).toMirrors (𝐂 x)) ∧
    HEq (Expr.value (𝐑).letterDim (𝐃).signatureMat ((𝐑).toMirrors (𝐂 x))) (letterCupMat (𝐑) (D.lo x)) := by
  unfold RecordDatum.toMirrors readCup
  erw [forcedBy_mapSig (S := (𝐑).signature) (S' := (𝐃).signature) good (𝐑).embedIdx (𝐑).input_embedIdx (𝐑).output_embedIdx]
  erw [value_mapSig_of_heq (S := (𝐑).signature) (S' := (𝐃).signature) (𝐑).letterDim (𝐑).embedIdx (𝐑).input_embedIdx
    (𝐑).output_embedIdx (𝐑).signatureMat (𝐃).signatureMat (𝐑).signatureMat_embedIdx]
  erw [dropReads_comp, dropReads_eq_self_of_nil _ _ (readSlots_wordCup_of (readSlots_letterCupOf (R := 𝐑) D.lo (𝐝)) [x])]
  have hi := idOnly_dropReads_true _ (couponFree_readsOn (S := (𝐑).signature)
    (([x] ++ WordNode.dualWord [x]).map D.lo))
  have hv := plainValue_wordCup_single_heq D laws x
  exact ⟨⟨forcedBy_wordCup_of (forcedBy_letterCupOf (R := 𝐑) (good := fun k => good ((𝐑).embedIdx k))
      D.lo (𝐝) hc) [x], idOnly_forced _ _ hi⟩,
    (plainValue_comp_idOnly_right _ _ hi hv.1).2.trans hv.2⟩

include laws in
private theorem droppedCap (hc : ∀ a, good ((𝐑).embedIdx (SymPlGH.Record.Direct.datumCap (𝐑) a))) (x : Letter) :
    ForcedBy good ((𝐑).toMirrors (𝐊 x)) ∧
    HEq (Expr.value (𝐑).letterDim (𝐃).signatureMat ((𝐑).toMirrors (𝐊 x))) (letterCapMat (𝐑) (D.lo x)) := by
  unfold RecordDatum.toMirrors readCap
  erw [forcedBy_mapSig (S := (𝐑).signature) (S' := (𝐃).signature) good (𝐑).embedIdx (𝐑).input_embedIdx (𝐑).output_embedIdx]
  erw [value_mapSig_of_heq (S := (𝐑).signature) (S' := (𝐃).signature) (𝐑).letterDim (𝐑).embedIdx (𝐑).input_embedIdx
    (𝐑).output_embedIdx (𝐑).signatureMat (𝐃).signatureMat (𝐑).signatureMat_embedIdx]
  erw [dropReads_comp, dropReads_eq_self_of_nil _ _ (readSlots_wordCap_of (readSlots_letterCapOf (R := 𝐑) D.lo (𝐝)) [x])]
  have hi := idOnly_dropReads_true _ (couponFree_readsOn (S := (𝐑).signature)
    ((WordNode.dualWord [x] ++ [x]).map D.lo))
  have hv := plainValue_wordCap_single_heq D laws x
  exact ⟨⟨idOnly_forced _ _ hi, forcedBy_wordCap_of (forcedBy_letterCapOf (R := 𝐑) (good := fun k => good ((𝐑).embedIdx k))
      D.lo (𝐝) hc) [x]⟩,
    (plainValue_comp_idOnly_left _ _ hi hv.1).2.trans hv.2⟩

end Components

variable {V : Type} [Fintype V] [DecidableEq V]
  (TD : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf))
  (s : Letter → Equiv.Perm V) (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)
local notation "𝐉" => routeLiftedU TD f conj s D
local notation "𝐑𝐓" => TD.datum f conj

include mate in
set_option maxHeartbeats 800000 in
/-- The genuine colour cup and cap after erasing the colour readers and
passing to the mirrored signature satisfy both snake equations. -/
theorem eval_snake_route (C : GateData (𝐉) (routeSignatureM D f conj)) (hmat : C.mat = routeMatM D f conj)
    (laws : (𝐑).Laws)
    (hf : ∀ z ∈ D.complexData.entries, L.complexEmbedding (f z) = z)
    (hfT : ∀ z ∈ TD.complexData.entries, L.complexEmbedding (f z) = z) (x : Letter)
    (ℓη : Expr.Labels (𝐑𝐓).Perms C.readers ((𝐑).toMirrors (𝐂 x)))
    (ℓε : Expr.Labels (𝐑𝐓).Perms C.readers ((𝐑).toMirrors (𝐊 x)))
    (hη : LabOne _ ℓη) (hε : LabOne _ ℓε)
    (pη : wordPerm (𝐉).σ [] = wordPerm (𝐉).σ [D.lo x, D.lo (dualLetter x)])
    (pε : wordPerm (𝐉).σ [D.lo (dualLetter x), D.lo x] = wordPerm (𝐉).σ []) :
    let i := ids C [D.lo x]
    let j := ids C [D.lo (dualLetter x)]
    let η := eval C ((𝐑).toMirrors (𝐂 x)) ℓη hη pη
    let ε := eval C ((𝐑).toMirrors (𝐊 x)) ℓε hε pε
    (η ⊠ₗ i ≫ₗ i ⊠ₗ ε) = i ∧ (j ⊠ₗ η ≫ₗ ε ⊠ₗ j) = j := by
  let good := fun k => ∀ ρ,
    (𝐑𝐓).LiftNatural C.laws (𝐉).dim (𝐉).σ ((𝐉).passage C.laws) (routeMatM D f conj) C.A ρ k
  have hc := droppedCup D f conj laws good (routeLiftNaturalM_cup TD D f conj s C.laws C.A mate C.ha.one hf hfT) x
  have hk := droppedCap D f conj laws good (routeLiftNaturalM_cap TD D f conj s C.laws C.A mate C.ha.one hf hfT) x
  refine eval_snake (D := 𝐑) C (D.datum_snake hf) rfl (D.lo x) (D.lo (dualLetter x)) (𝐝 x)
    ((𝐑).toMirrors (𝐂 x)) ((𝐑).toMirrors (𝐊 x)) ℓη ℓε hη hε pη pε ?_ ?_ ?_ ?_
  · rw [hmat]; exact hc.1
  · rw [hmat]; exact hk.1
  · rw [hmat]; exact hc.2
  · rw [hmat]; exact hk.2

include mate in
theorem route_snake_perms (x : Letter) :
    wordPerm (𝐉).σ [] = wordPerm (𝐉).σ [D.lo x, D.lo (dualLetter x)] ∧
    wordPerm (𝐉).σ [D.lo (dualLetter x), D.lo x] = wordPerm (𝐉).σ [] := by
  simp only [wordPerm_nil, D.lo_dual]
  exact ⟨(routeLifted_σ_dualAt_mul TD f conj s mate (D.lo x)).symm,
    routeLifted_σ_mul_dualAt TD f conj s mate (D.lo x)⟩

local notation "𝐂𝐏" p:max x:max => readDropK p (readCup D.lo (letterCupOf (R := 𝐑) D.lo (𝐝)) [x])
local notation "𝐊𝐏" p:max x:max => readDropK p (readCap D.lo (letterCapOf (R := 𝐑) D.lo (𝐝)) [x])

include mate in
set_option maxHeartbeats 800000 in
/-- The form in the expanded crossing. Only the two colour legs need their
reads erased. All other letters may keep their readers. -/
theorem eval_snake_route_kind (C : GateData (𝐉) (routeSignatureM D f conj)) (hmat : C.mat = routeMatM D f conj)
    (laws : (𝐑).Laws)
    (hf : ∀ z ∈ D.complexData.entries, L.complexEmbedding (f z) = z)
    (hfT : ∀ z ∈ TD.complexData.entries, L.complexEmbedding (f z) = z) (x : Letter)
    (P : Fin (𝐑).letters → Bool) (hx : P (D.lo x) = true) (hd : P (D.lo (dualLetter x)) = true)
    (ℓη : Expr.Labels (𝐑𝐓).Perms C.readers ((𝐑).toMirrors (𝐂𝐏 P x)))
    (ℓε : Expr.Labels (𝐑𝐓).Perms C.readers ((𝐑).toMirrors (𝐊𝐏 P x)))
    (hη : LabOne _ ℓη) (hε : LabOne _ ℓε)
    (pη : wordPerm (𝐉).σ [] = wordPerm (𝐉).σ [D.lo x, D.lo (dualLetter x)])
    (pε : wordPerm (𝐉).σ [D.lo (dualLetter x), D.lo x] = wordPerm (𝐉).σ []) :
    let i := ids C [D.lo x]
    let j := ids C [D.lo (dualLetter x)]
    let η := eval C ((𝐑).toMirrors (𝐂𝐏 P x)) ℓη hη pη
    let ε := eval C ((𝐑).toMirrors (𝐊𝐏 P x)) ℓε hε pε
    (η ⊠ₗ i ≫ₗ i ⊠ₗ ε) = i ∧ (j ⊠ₗ η ≫ₗ ε ⊠ₗ j) = j := by
  have hcup : 𝐂𝐏 P x = 𝐂 x := by
    refine readDropK_eq_dropReads_true _ _ ?_
    erw [readLettersOf_readCup (R' := 𝐑) D.lo (𝐝) [x]]
    change ∀ a ∈ [D.lo x, D.lo (dualLetter x)], P a = true
    simp [hx, hd]
  have hcap : 𝐊𝐏 P x = 𝐊 x := by
    refine readDropK_eq_dropReads_true _ _ ?_
    erw [readLettersOf_readCap (R' := 𝐑) D.lo (𝐝) [x]]
    change ∀ a ∈ [D.lo (dualLetter x), D.lo x], P a = true
    simp [hx, hd]
  revert ℓη ℓε
  rw [hcup, hcap]
  exact fun ℓη ℓε hη hε => eval_snake_route D f conj TD s mate C hmat laws hf hfT x ℓη ℓε hη hε pη pε


end GateValue
end SymPlGH.Paper.StepsDiscs
