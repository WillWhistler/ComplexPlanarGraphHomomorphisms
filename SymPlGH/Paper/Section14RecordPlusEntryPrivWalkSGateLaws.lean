module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkSGates
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkIslandsNat
public import SymPlGH.Paper.Section14RecordPlusEntryEvalLift
public import SymPlGH.Paper.Section14RecordPlusEntryTablesLines
public import SymPlGH.Even.Direct.Route.RouteTypedClosure
public import SymPlGH.Even.Direct.Route.RouteNodeTurns
public import SymPlGH.Even.Direct.Route.RouteRailGates

/-!
# The gate family of the strips of `D⁺` and its laws at the lifts (Section 14.10; Lemma 14.37)

The gate family of the enlarged strips of `D⁺` is the gate family of the route over the datum of `D⁺`, at the rail
coupons of the route (`plusStripGate`; `plusRotIdx`). Its laws at the lifts of the typed datum of `D⁺` are those of
every gate family of the enlarged strips (`plusGateLaws`): the old letters are lines of `D⁺` (`plusML_lineOld`). The
rail coupons of the route are natural at the typed datum of `D⁺` at every lift (`plusRot_liftNat`), as are its genuine
cups and caps, so the gates are forced there (`plusStripGate_forced`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)

set_option hygiene false in
local notation "𝐟" => rangeSection (routeLetters X).K
set_option hygiene false in
local notation "𝐜" => starRingEnd (routeLetters X).K.K
set_option hygiene false in
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
  (routePerm X) (plusCore X R ex)

/-! ## The gate family -/

/-- **The rail coupons of `D⁺`**: the rail coupons of the route. -/
abbrev plusRotIdx : Bool → Letter → Fin (plusCore X R ex).coupons :=
  EvenDatumCore'.oldRotIdx (routeDatumAt X R) (plusKeysAt X R ex) (plusWords (routeTable X R) (routeKeyData X R))
    (plusTable (routeTable X R) (routeKeyData X R)) (routeRotIdx X R)

theorem plusRotIn (s : Bool) (z : Letter) :
    ((plusCore X R ex).couponWords (plusRotIdx X R ex s z)).1.map (plusCore X R ex).lo =
      [(plusCore X R ex).lo z, (plusCore X R ex).lo ((routeTable X R).L.strand s, true)] :=
  EvenDatumCore'.oldRotIn _ _ _ _ (routeTable X R) _ (route_rot_in X R) s z

theorem plusRotOut (s : Bool) (z : Letter) :
    ((plusCore X R ex).couponWords (plusRotIdx X R ex s z)).2.map (plusCore X R ex).lo =
      [(plusCore X R ex).lo ((routeTable X R).L.strand s, true), (plusCore X R ex).lo z] :=
  EvenDatumCore'.oldRotOut _ _ _ _ (routeTable X R) _ (route_rot_out X R) s z

/-- The far letter of the gates off the line letters. -/
abbrev plusGateL₀ : Fin (2 * (routeKeyData X R).names.length) := (routeDatumAt X R).lo ((routeTable X R).L.host, false)

/-- **The gate family of the enlarged strips of `D⁺`**: the gates of the route over the datum of `D⁺`. -/
abbrev plusStripGate (a : Fin (plusRD X R ex).letters) (Q : List (Fin (plusRD X R ex).letters)) :=
  stripGate (plusCore X R ex) 𝐟 𝐜 (routeNames_nodup X R) (routeTable X R) (plusRotIdx X R ex) (plusRotIn X R ex)
    (plusRotOut X R ex) (routeLine X R) (plusGateL₀ X R) a Q

/-! ## The laws at the lifts -/

/-- The typed letter of a letter of a name of `D⁺` is a letter of its typed name. -/
theorem plusTD_name_lo (s : Letter → Equiv.Perm (ClassVariant D DL DR C)) (x : Letter)
    (hx : x.1 ∈ (routeKeyData X R).names) (l : Equiv.Perm (ClassVariant D DL DR C)) :
    (Nat.unpair (typedNames (ClassVariant D DL DR C) (routeKeyData X R).names)[nameOf
      ((plusTD X R ex).lo (typedLetter s x l))]).1 = x.1 := by
  have hm : (typedLetter s x l).1 ∈ typedNames (ClassVariant D DL DR C) (routeKeyData X R).names :=
    typedName_mem (ClassVariant D DL DR C) hx _
  have h : (typedNames (ClassVariant D DL DR C) (routeKeyData X R).names).idxOf (typedLetter s x l).1 <
      (typedNames (ClassVariant D DL DR C) (routeKeyData X R).names).length := List.idxOf_lt_length_iff.mpr hm
  have hi : (plusTD X R ex).nameIdx (typedLetter s x l).1 = ⟨_, h⟩ := by
    simp [EvenDatumCore.nameIdx, h]
  have e : (typedNames (ClassVariant D DL DR C) (routeKeyData X R).names)[nameOf
      ((plusTD X R ex).lo (typedLetter s x l))] = (typedLetter s x l).1 := by
    simp only [EvenDatumCore.lo, nameOf_nameLetter, hi]
    exact List.getElem_idxOf h
  rw [e]
  exact typedName_name (ClassVariant D DL DR C) x.1 _

/-- **The typed old letters are lines of `D⁺`** at every lift. -/
theorem plusML_lineOld (l : Equiv.Perm (ClassVariant D DL DR C)) (a : Fin (2 * (routeKeyData X R).names.length))
    (ha : coreGood (routeTable X R) a) : lineTest (plusML X R ex) ((𝐓𝐋𝐔).lo l a) = true := by
  have hx : (untypedLetter a).1 ∈ (routeKeyData X R).names := List.getElem_mem _
  have key : EvenDatumCore.nameIsLine (typedNameCarriers (fun n => tablePerm D DL DR C X.fixed X.finite (n, false))
      (routeNameSort X) (routeLabelledName X R)) ((plusTD X R ex).lo (typedLetter (routePerm X) (untypedLetter a) l)) := by
    rw [routeTD_isLine_iff, plusTD_name_lo X R ex (routePerm X) _ hx]
    exact ha
  rw [lineTest_eq_true, plusML_isLine]
  exact ⟨key, routeTD_isLine_dual X R _ key⟩

/-- **The laws of the gate family of the strips of `D⁺` at the lifts**. -/
theorem plusGateLaws :
    TypedGateLaws (R₀ := plusRD X R ex) (𝐓𝐋𝐔) (fun P => P ∈ SymPlGH.Record.Direct.legPorts (plusCore X R ex) 𝐟 𝐜 (routeTable X R))
      (coreGood (routeTable X R)) (lineTest (plusML X R ex)) (farOf (routeLine X R) (plusGateL₀ X R))
      (dualOf (plusRD X R ex) (routeLine X R) (plusGateL₀ X R))
      (portNext (plusRD X R ex) (routeLine X R) (plusGateL₀ X R) (SymPlGH.Record.Direct.legPorts (plusCore X R ex) 𝐟 𝐜 (routeTable X R)))
      (plusStripGate X R ex) :=
  routeGateLaws (TD := plusTD X R ex) (laws := plusTD_laws X R ex) (routeNames_nodup X R) (plusRotIdx X R ex)
    (plusRotIn X R ex) (plusRotOut X R ex) (routeLine X R) (plusGateL₀ X R) (plusML X R ex)
    (fun sh => (routeStrand_names X R sh).1) (routeLine_old X R) (tablePerm_dual D DL DR C X.fixed X.finite)
    (fun sh => tablePerm_of_not_old X (routeStrand_names X R sh).2 true) (plusML_lineOld X R ex)

/-! ## The gates are forced at the lifts -/

/-- The genuine cups of `D⁺` are natural at the typed datum at every lift. -/
theorem plusCup_liftNatural (b : Fin (2 * (routeKeyData X R).names.length)) :
    RouteLiftNatural (κ := routeKeyData X R) (plusTD X R ex) (plusCore X R ex) 𝐟 𝐜 (routePerm X)
      (plusTD_laws X R ex) (plusTwist X R ex) (datumCup (plusRD X R ex) b) :=
  routeLiftNatural_datumCup (tablePerm_dual D DL DR C X.fixed X.finite) (plusTwist_unit X R ex)
    (plusCore_rangeSection X R ex) (plusTD_rangeSection X R ex) b

/-- The genuine caps of `D⁺` are natural at the typed datum at every lift. -/
theorem plusCap_liftNatural (b : Fin (2 * (routeKeyData X R).names.length)) :
    RouteLiftNatural (κ := routeKeyData X R) (plusTD X R ex) (plusCore X R ex) 𝐟 𝐜 (routePerm X)
      (plusTD_laws X R ex) (plusTwist X R ex) (datumCap (plusRD X R ex) b) :=
  routeLiftNatural_datumCap (tablePerm_dual D DL DR C X.fixed X.finite) (plusTwist_unit X R ex)
    (plusCore_rangeSection X R ex) (plusTD_rangeSection X R ex) b

/-- **The gates of the strips of `D⁺` are forced at its typed datum**. -/
theorem plusStripGate_forced (a : Fin (plusRD X R ex).letters) (Q : List (Fin (plusRD X R ex).letters)) :
    ForcedBy (RouteLiftNat (plusCore X R ex) (plusTD X R ex) 𝐟 𝐜 (routePerm X) (plusTD_laws X R ex)
      (plusTwist X R ex)) (plusStripGate X R ex a Q) :=
  forcedBy_stripGate (good := RouteLiftNat (plusCore X R ex) (plusTD X R ex) 𝐟 𝐜 (routePerm X) (plusTD_laws X R ex)
    (plusTwist X R ex)) (plusCup_liftNatural X R ex) (plusCap_liftNatural X R ex) (plusRot_liftNat X R ex) a Q

/-- **A strip label is no transport label.** -/
theorem plusStripL_ne_trLabel (l : ℕ)
    (hl : coreStripL (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel) l = true) :
    l ≠ plusTrLabel X (routeTyping X) := by
  rintro rfl
  unfold coreStripL at hl
  rw [routeCoreOf_transportLabel X] at hl
  exact Bool.false_ne_true hl

end SymPlGH.Paper.Section14Record
