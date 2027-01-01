module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivDecoTurns
public import SymPlGH.Even.Direct.RouteStrip.RouteStripPremises
public import SymPlGH.Even.Direct.Route.RouteIslandLabels

/-!
# The letters read by the island entries of the table of the route (Section 14.10)

The unit, the split and the closures of the island cores read no letter; the enlarged strip on the target
`Y [Aᵛ, Aᵛ, A] Yᵛ` reads `Y` and then `Yᵛ` (`readLetters_slEntry`, its strip gates reading nothing); the enlarged leaf
on the target `Z` reads `y yᵛ yᵛ y` for every letter `y` of `Z` (`readLetters_dlEntry`). So every entry of the table
of the route side at a label of an island core reads these letters (`routeSideTable_readLetters`), and so does every
entry of the table of the route at such a label (`routeTableSide_readLetters`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.CopyPartition SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle

/-- **The letters read by an island core entry of the label `l`** on the target `v`: `Y Yᵛ` at a strip, `y yᵛ yᵛ y`
for every letter of the target at a leaf, nothing otherwise. -/
def coreReads {n : ℕ} (lo : Letter → Fin n) (coreOf : ℕ → Option CoreKind) (l : ℕ) (v : Word) : List (Fin n) :=
  if coreStripL coreOf l = true then (stripWord v ++ WordNode.dualWord (stripWord v)).map lo
  else if coreLeafL coreOf l = true then (v.flatMap fun y => [y, dualLetter y, dualLetter y, y]).map lo
  else []

section Entries

variable {L : ExactFieldPresentation} [StarRing L.K] {κ : RouteKeyData (K := L.K)} {dimOf : ℕ → ℕ}
  (C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf) (f : ℂ → L.K) (conj : L.K →+* L.K)

/-- **The enlarged leaf reads `y yᵛ yᵛ y` for every letter `y` of its target.** -/
theorem readLetters_dlEntry (T : ReplayTable L.K) (s : Bool) (rotIdx : Letter → Fin C.coupons)
    (rotIn : ∀ z, (C.couponWords (rotIdx z)).1.map C.lo = [C.lo z, C.lo (T.L.strand s, true)])
    (rotOut : ∀ z, (C.couponWords (rotIdx z)).2.map C.lo = [C.lo (T.L.strand s, true), C.lo z]) (Z : Word) :
    Expr.readLetters (dlEntry C f conj T s rotIdx rotIn rotOut Z) =
      (Z.flatMap fun y => [y, dualLetter y, dualLetter y, y]).map (loD C f conj) := by
  have hrot : ∀ z, readSlots (rotC C f conj T s rotIdx rotIn rotOut z) = [] := fun z => by
    rw [rotC, readSlots_castTarget, readSlots_castSource]
    rfl
  have hrail : readSlots (capL C f conj (T.L.strand s, false)) = [] :=
    readSlots_letterCapOf (R := C.datum f conj) (loD C f conj) (loD_dualLetter C f conj) (T.L.strand s, false)
  unfold dlEntry
  rw [readLetters_castSource, readLetters_leafFold f conj (loD C f conj) (T.L.strand s) _ _ _ _
    (readLetters_cupLR f conj) (readLetters_capLR f conj) (fun z => readLetters_eq_nil (hrot z))
    (readLetters_eq_nil hrail) Z, List.map_flatMap]
  rfl

variable (nodup : κ.names.Nodup) (T : ReplayTable L.K) (rotIdx : Bool → Letter → Fin C.coupons)
  (rotIn : ∀ s z, (C.couponWords (rotIdx s z)).1.map C.lo = [C.lo z, C.lo (T.L.strand s, true)])
  (rotOut : ∀ s z, (C.couponWords (rotIdx s z)).2.map C.lo = [C.lo (T.L.strand s, true), C.lo z])
  (line : Fin (C.datum f conj).letters → Bool) (ℓ₀ : Fin (C.datum f conj).letters)

/-- **The enlarged strip on `Y` reads `Y` and then `Yᵛ`**, its strip gates reading nothing. -/
theorem readLetters_slEntry
    (hgR : ∀ a Q, readSlots (stripGate C f conj nodup T rotIdx rotIn rotOut line ℓ₀ a Q) = []) (s : Bool) (Y : Word)
    (hY : ∀ y ∈ Y, line (loD C f conj y) = true) :
    Expr.readLetters (slEntry C f conj nodup T rotIdx rotIn rotOut line ℓ₀ s Y hY) =
      (Y ++ WordNode.dualWord Y).map (loD C f conj) := by
  unfold slEntry
  rw [readLetters_castTarget, readLetters_readFold _ _ _ _ hgR]
  have e₁ : (Y.map (loD C f conj)).map (farOf line ℓ₀) = Y.map (loD C f conj) := by
    rw [List.map_map]
    exact List.map_congr_left fun y hy => farOf_of_line (hY y hy)
  have e₂ : (Y.map (loD C f conj)).map (dualOf (C.datum f conj) line ℓ₀) = Y.map (loD C f conj ∘ dualLetter) := by
    rw [List.map_map]
    refine List.map_congr_left fun y hy => ?_
    simp only [Function.comp_apply, dualOf, farOf_of_line (hY y hy), loD_dualLetter]
  rw [e₁, e₂]
  simp [WordNode.dualWord, List.map_reverse, dualLetter]

end Entries

section RouteSide

variable {L : ExactFieldPresentation} [StarRing L.K] {T : ReplayTable L.K} {κ : RouteKeyData (K := L.K)}
  {dimOf : ℕ → ℕ} {C : EvenDatumCore L.K L.complexEmbedding κ.names dimOf} (H : RouteCoupons κ (T := T) C)
  (f : ℂ → L.K) (conj : L.K →+* L.K) (nodup : κ.names.Nodup) (rotIdx : Bool → Letter → Fin C.coupons)
  (rotIn : ∀ s z, (C.couponWords (rotIdx s z)).1.map C.lo = [C.lo z, C.lo (T.L.strand s, true)])
  (rotOut : ∀ s z, (C.couponWords (rotIdx s z)).2.map C.lo = [C.lo (T.L.strand s, true), C.lo z])
  (line : Fin (C.datum f conj).letters → Bool) (ℓ₀ : Fin (C.datum f conj).letters)
  (chartAt : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)))
  (rail : Letter → Bool)
  (stripAt : Bool → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)))

/-- **Every island core entry of its kind reads `coreReads`** of its target: the unit, the
split and the closures nothing, a strip `Y Yᵛ`, a leaf `y yᵛ yᵛ y` for every letter of its target. -/
theorem coreAt_readLetters (coreOf : ℕ → Option CoreKind) {l : ℕ} {k : CoreKind} (hk : coreOf l = some k)
    {u v : Word} {e : OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)}
    (he : H.coreAt f conj nodup (slAtOf C f conj nodup T rotIdx rotIn rotOut line ℓ₀)
      (dlAtOf C f conj T rotIdx rotIn rotOut) (H.clAtOf f conj T.islandLabel) k u v = some e) :
    Expr.readLetters e = coreReads (loD C f conj) coreOf l v := by
  have hgR : ∀ a Q, readSlots (stripGate C f conj nodup T rotIdx rotIn rotOut line ℓ₀ a Q) = [] := fun a Q =>
    readSlots_of_forcedBy _ (forcedBy_stripGate (good := fun _ => True) (fun _ => trivial) (fun _ => trivial)
      (fun _ _ => trivial) a Q)
  unfold coreReads
  cases k with
  | cu s =>
      have hs : coreStripL coreOf l = false := by simp [coreStripL, hk]
      have hd : coreLeafL coreOf l = false := by simp [coreLeafL, hk]
      rw [hs, hd]
      simp only [RouteCoupons.coreAt] at he
      split_ifs at he with h1 h2
      cases he
      refine (readLetters_castSource _ _).trans ((readLetters_castTarget _ _).trans ?_)
      have h3 := readSlots_legOne f conj H nodup _ h2
      exact readLetters_eq_nil (by simp [RouteCoupons.cuEntry, readSlots, h3])
  | dp s =>
      have hs : coreStripL coreOf l = false := by simp [coreStripL, hk]
      have hd : coreLeafL coreOf l = false := by simp [coreLeafL, hk]
      rw [hs, hd]
      simp only [RouteCoupons.coreAt] at he
      split_ifs at he with h1 h2
      cases he
      refine (readLetters_castSource _ _).trans ((readLetters_castTarget _ _).trans ?_)
      have h3 := readSlots_legDup f conj H nodup _ h2
      have h0 := readSlots_letterCupOf (R := C.datum f conj) C.lo (C.lo_dualLetter (f := f) (conj := conj))
        (T.L.strand s, false)
      exact readLetters_eq_nil (by simp [RouteCoupons.dpEntry, readSlots, h3, h0])
  | cl s ch =>
      have hs : coreStripL coreOf l = false := by simp [coreStripL, hk]
      have hd : coreLeafL coreOf l = false := by simp [coreLeafL, hk]
      rw [hs, hd]
      exact readLetters_eq_nil (H.readSlots_clAtOf he)
  | sl s =>
      have hs : coreStripL coreOf l = true := by simp [coreStripL, hk]
      rw [if_pos hs]
      simp only [RouteCoupons.coreAt] at he
      split_ifs at he with h
      obtain ⟨e₀, he₀, rfl⟩ := Option.map_eq_some_iff.mp he
      obtain ⟨hY, rfl⟩ := slAtOf_eq he₀
      refine (readLetters_castSource _ _).trans ((readLetters_castTarget _ _).trans ?_)
      exact readLetters_slEntry C f conj nodup T rotIdx rotIn rotOut line ℓ₀ hgR s _ hY.2
  | dl s =>
      have hs : coreStripL coreOf l = false := by simp [coreStripL, hk]
      have hd : coreLeafL coreOf l = true := by simp [coreLeafL, hk]
      rw [hs, hd]
      simp only [Bool.false_eq_true, ↓reduceIte]
      simp only [RouteCoupons.coreAt] at he
      split_ifs at he with h
      obtain ⟨e₀, he₀, rfl⟩ := Option.map_eq_some_iff.mp he
      obtain ⟨-, rfl⟩ := dlAtOf_eq he₀
      refine (readLetters_castSource _ _).trans ?_
      exact readLetters_dlEntry C f conj T s (rotIdx s) (rotIn s) (rotOut s) v

/-- **Every entry of the table of the route side at a label of an island core reads `coreReads`** of its target. -/
theorem routeSideTable_readLetters {l : ℕ} {k : CoreKind} (hk : routeCoreOf T T.islandLabel l = some k)
    {u v : Word} {e : OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)}
    (he : routeSideTable H f conj nodup rotIdx rotIn rotOut line ℓ₀ chartAt rail stripAt l u v = some e) :
    Expr.readLetters e = coreReads (loD C f conj) (routeCoreOf T T.islandLabel) l v := by
  unfold routeSideTable at he
  rw [H.routeCoreTable_of_some f conj nodup _ _ _ _ rail T.transportLabel stripAt _ hk] at he
  exact coreAt_readLetters H f conj nodup rotIdx rotIn rotOut line ℓ₀ _ hk he

end RouteSide

section Route

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **Every entry of the table of the route at a label of an island core reads `coreReads`** of its target. -/
theorem routeTableSide_readLetters {l : ℕ} {k : CoreKind}
    (hk : routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel l = some k)
    {u v : Word} {e : OExpr (routeRd X).signature (u.map (routeDatumAt X (routeTyping X)).lo)
      (v.map (routeDatumAt X (routeTyping X)).lo)}
    (he : (routeTableSide X).table l u v = some e) :
    Expr.readLetters e = coreReads (loD (routeDatumAt X (routeTyping X)) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K)) (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) l v :=
  routeSideTable_readLetters (routeCouponsAt X (routeTyping X)) (rangeSection (routeLetters X).K)
    (starRingEnd (routeLetters X).K.K) (routeNames_nodup X (routeTyping X)) (routeRotIdx X (routeTyping X))
    (route_rot_in X (routeTyping X)) (route_rot_out X (routeTyping X)) (routeLine X (routeTyping X))
    ((routeDatumAt X (routeTyping X)).lo ((routeTable X (routeTyping X)).L.host, false))
    (routeChartAt X (routeTyping X) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))
    (routeRail X) (routeStripAt X (routeTyping X) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K))
    hk he

end Route

end SymPlGH.Paper.Section14Record
